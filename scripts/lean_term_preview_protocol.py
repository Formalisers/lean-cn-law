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
        return {**params, "version": self.editor_version,
                "diagnostics": self.editor_diagnostics(params["diagnostics"], params.get("uri"))}

    def editor_diagnostics(self, diagnostics: list[dict], uri: str | None) -> list[dict]:
        """Keep InfoView's structured message and opaque RPC references intact."""
        at = {"line": self.overlay.insertion_line, "character": 0}
        anchor = {"start": at, "end": at}
        mapped = []
        for diagnostic in diagnostics:
            item = dict(diagnostic)
            span = self.editor_range(item["range"])
            item["range"] = span if span is not None else anchor
            if span is None and isinstance(item["message"], str):
                item["message"] = "[术语导入] " + item["message"]
            if "fullRange" in item:
                item["fullRange"] = self.editor_range(item["fullRange"]) or item["range"]
            if "relatedInformation" in item and uri is not None:
                item["relatedInformation"] = [
                    {**info, "location": {**loc, "range": self.editor_range(loc["range"]) or anchor}}
                    if (loc := info["location"])["uri"] == uri else info
                    for info in item["relatedInformation"]
                ]
            mapped.append(item)
        return mapped


_POSITION_REQUESTS = frozenset({
    "textDocument/hover", "textDocument/definition", "textDocument/declaration",
    "textDocument/typeDefinition", "textDocument/implementation", "textDocument/references",
})


@dataclass(frozen=True)
class NavigationRequest:
    """Translate these request schemas only; other methods need their own mapping."""

    method: str
    uri: str
    source: CheckedVersion

    @classmethod
    def prepare(cls, method: str, params: dict, checked: dict[str, CheckedVersion]
                ) -> tuple[NavigationRequest | None, dict]:
        if method not in _POSITION_REQUESTS:
            return None, params
        uri = params["textDocument"]["uri"]
        source = checked.get(uri)
        if source is None:
            return None, params
        return cls(method, uri, source), {
            **params, "position": source.lean_position(params["position"]),
        }

    def restore(self, result: dict | list | None, submitted: dict[str, CheckedVersion],
                current: dict[str, CheckedVersion]) -> dict | list | None:
        """Never use the coordinates of a newer buffer for an older answer."""
        if current.get(self.uri) != self.source or result is None:
            return None
        if self.method == "textDocument/hover":
            if "range" not in result:
                return result
            span = self.source.editor_range(result["range"])
            return {**result, "range": span} if span is not None else None

        def location(item: dict) -> dict | None:
            uri = item.get("targetUri", item.get("uri"))
            state = submitted.get(uri)
            if current.get(uri) != state:
                return None
            item = dict(item)
            if state is not None:
                for key in ("range", "targetRange", "targetSelectionRange"):
                    if key in item:
                        span = state.editor_range(item[key])
                        if span is None:
                            return None
                        item[key] = span
            if "originSelectionRange" in item:
                origin = self.source.editor_range(item["originSelectionRange"])
                if origin is None:
                    return None
                item["originSelectionRange"] = origin
            return item

        if isinstance(result, list):
            return [value for item in result if (value := location(item)) is not None]
        return location(result)


@dataclass(frozen=True)
class InfoViewRequest:
    """Map selected built-in InfoView RPCs by their exact Lean schemas."""

    method: str
    uri: str
    source: CheckedVersion

    @classmethod
    def prepare(cls, params: dict, state: CheckedVersion
                ) -> tuple[InfoViewRequest | None, dict]:
        method = params["method"]
        uri = params["textDocument"]["uri"]
        inner = params["params"]
        if method in {"Lean.Widget.getInteractiveGoals", "Lean.Widget.getInteractiveTermGoal"}:
            if inner["textDocument"]["uri"] != uri:
                return None, params
            inner = {**inner, "position": state.lean_position(inner["position"])}
        elif method == "Lean.Widget.getInteractiveDiagnostics":
            if (span := inner.get("lineRange")) is not None:
                inner = {**inner, "lineRange": {
                    "start": state.overlay.lean_line(span["start"]),
                    "end": state.overlay.lean_line(span["end"]),
                }}
        elif method not in {
            "Lean.Widget.getGoToLocation",
            "Lean.Widget.InteractiveDiagnostics.infoToInteractive",
            "Lean.Widget.InteractiveDiagnostics.msgToInteractive",
            "Lean.Widget.lazyTraceChildrenToInteractive",
        }:
            return None, params
        return cls(method, uri, state), {
            **params, "position": state.lean_position(params["position"]), "params": inner,
        }

    def restore(self, result: dict | list | None, submitted: dict[str, CheckedVersion],
                current: dict[str, CheckedVersion]) -> dict | list | None:
        if current.get(self.uri) != self.source or result is None:
            return None
        if self.method == "Lean.Widget.getInteractiveDiagnostics":
            return self.source.editor_diagnostics(result, self.uri)
        if self.method == "Lean.Widget.getGoToLocation":
            return NavigationRequest("textDocument/definition", self.uri, self.source).restore(
                result, submitted, current)
        if self.method in {"Lean.Widget.getInteractiveTermGoal", "$/lean/plainTermGoal"}:
            span = self.source.editor_range(result["range"])
            return {**result, "range": span} if span is not None else None
        return result
