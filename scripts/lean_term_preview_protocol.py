"""Map Lean diagnostics back to immutable editor buffer revisions."""
from __future__ import annotations

from dataclasses import dataclass

from check_term_import_cycles import PreviewBuffer


def offset_at_utf16(text: str, line: int, character: int) -> int:
    """Translate the editor protocol's UTF-16 position without splitting a character."""
    rows = text.split("\n")
    if not 0 <= line < len(rows) or character < 0:
        raise ValueError("Invalid editor position")
    offset = sum(len(s) + 1 for s in rows[:line])
    visible = rows[line].removesuffix("\r")
    units = 0
    for i, ch in enumerate(visible):
        if units == character:
            return offset + i
        units += 2 if ord(ch) > 0xFFFF else 1
        if units > character:
            raise ValueError("Editor position splits a UTF-16 surrogate pair")
    if units != character:
        raise ValueError("Editor column is beyond the source line")
    return offset + len(visible)


def apply_editor_changes(text: str, changes: list[dict]) -> str:
    """Apply incremental changes in the order sent by the editor."""
    for change in changes:
        if "range" not in change:
            text = change["text"]
            continue
        left, right = change["range"]["start"], change["range"]["end"]
        start = offset_at_utf16(text, left["line"], left["character"])
        stop = offset_at_utf16(text, right["line"], right["character"])
        if stop < start:
            raise ValueError("Reversed editor range")
        text = text[:start] + change["text"] + text[stop:]
    return text


@dataclass(frozen=True)
class CheckedVersion:
    editor_version: int
    lean_version: int
    overlay: PreviewBuffer

    def lean_position(self, position: dict) -> dict:
        return {**position, "line": self.overlay.lean_line(position["line"])}

    def editor_range(self, span: dict) -> dict | None:
        start, end = span["start"], span["end"]
        first = self.overlay.source_line(start["line"])
        last = self.overlay.source_line(end["line"])
        if first is None or last is None:
            return None
        return {"start": {**start, "line": first}, "end": {**end, "line": last}}

    def remap_diagnostics(self, params: dict) -> dict | None:
        """Ignore obsolete versions, but never hide failures in generated imports."""
        if params.get("version") != self.lean_version:
            return None
        at = {"line": self.overlay.insertion_line, "character": 0}
        anchor = {"start": at, "end": at}
        mapped = []
        for diagnostic in params["diagnostics"]:
            item = dict(diagnostic)
            span = self.editor_range(item["range"])
            item["range"] = span if span is not None else anchor
            if span is None:
                item["message"] = "[术语导入] " + item["message"]
            if "fullRange" in item:
                item["fullRange"] = self.editor_range(item["fullRange"]) or item["range"]
            if "relatedInformation" in item and "uri" in params:
                item["relatedInformation"] = [
                    {**info, "location": {**loc, "range": self.editor_range(loc["range"]) or anchor}}
                    if (loc := info["location"])["uri"] == params["uri"] else info
                    for info in item["relatedInformation"]
                ]
            mapped.append(item)
        return {**params, "version": self.editor_version, "diagnostics": mapped}
