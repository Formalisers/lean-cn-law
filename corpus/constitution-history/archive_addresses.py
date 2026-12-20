"""Printed Constitution addresses from the independent, manifest-pinned archive."""

import re

from reconstruct import article_evidence


def plain_sentences(text):
    segments = text.split("。")
    plain = (segments[-1] == "" and all(segments[:-1]) and
             not any(token in text for token in ("！", "？", "“", "”", "「", "」")))
    return [body + "。" for body in segments[:-1]] if plain else []


_ITEM_HEADING = re.compile(r"^[（(][〇零一二三四五六七八九十百两0-9]+[）)]")


_CONGRESS_LISTS = {
    62: ("全国人民代表大会行使下列职权：", 15),
    63: ("全国人民代表大会有权罢免下列人员：", 5),
    67: ("全国人民代表大会常务委员会行使下列职权：", 21),
}


def _item_marker(ordinal):
    digits = "〇一二三四五六七八九"
    tens, units = divmod(ordinal, 10)
    prefix = (digits[tens] if tens > 1 else "") + ("十" if tens else "")
    return "（" + prefix + (digits[units] if units else "") + "）"


def _numbered_congress_segments(paragraphs, edition, article):
    """Locate the printed list by its item markers, preserving internal punctuation."""
    intro, base_count = _CONGRESS_LISTS[article]
    if not paragraphs or paragraphs[0] != intro:
        raise ValueError(f"article {article} list introduction missing")
    items = paragraphs[1:]
    # The 2018 amendment inserted one supervisory-commission item in each list.
    expected = base_count + (edition == "2018-03-11")
    if len(items) != expected:
        raise ValueError(f"article {article} item coverage incomplete")
    for ordinal, text in enumerate(items, 1):
        marker = _item_marker(ordinal)
        tail = "。" if ordinal == len(items) else "；"
        if not text.startswith(marker) or not text.endswith(tail):
            raise ValueError(f"article {article} malformed printed item {ordinal}")
        if re.search(_ITEM_HEADING.pattern.removeprefix("^"), text[len(marker):]):
            raise ValueError(f"article {article} combined printed item {ordinal}")
    return paragraphs[0], items


def addressable_editions(article):
    rows = article_evidence(article)["editions"]
    for row in rows:
        paragraphs = row["paragraphs"] or []
        if article in _CONGRESS_LISTS:
            head, printed = _numbered_congress_segments(paragraphs, row["edition"], article)
            row["printed_items"] = printed
            row["paragraphs"] = [head + "".join(printed)]
            continue
        if article == 65:
            # The four unnumbered office lines complete the colon-led sentence.
            # Preserve all original punctuation; do not invent statutory items.
            if (len(paragraphs) != 8 or
                paragraphs[0] != "全国人民代表大会常务委员会由下列人员组成：" or
                [part[-1:] for part in paragraphs[1:5]] != ["，", "，", "，", "。"] or
                not all(part.endswith("。") for part in paragraphs[5:])):
                raise ValueError(f"article 65 malformed composition list in {row['edition']}")
            row["paragraphs"] = ["".join(paragraphs[:5]), *paragraphs[5:]]
            continue
        items = [text for text in paragraphs if _ITEM_HEADING.match(text.lstrip())]
        if not items:
            continue
        # The archive stores Art. 30's three printed items as lines. They are
        # source segments of the first paragraph, not its own legal paragraphs.
        expected = ["（一）", "（二）", "（三）"]
        if (article == 30 and len(paragraphs) == 6 and len(items) == 3 and
                paragraphs[0].endswith("如下：") and
                all(part.startswith(mark) for part, mark in zip(paragraphs[1:4], expected)) and
                [part[-1:] for part in paragraphs[1:4]] == ["；", "；", "。"]):
            row["paragraphs"] = ["".join(paragraphs[:4]), *paragraphs[4:]]
        else:
            raise ValueError(
                f"article {article} has printed items in {row['edition']}; "
                "the paragraph-only renderer cannot derive item addresses"
            )
    return rows


def sentence_source_evidence(article):
    """Expose independently addressed sentences to the shared source checker."""
    for row in addressable_editions(int(article)):
        groups = []
        if items := row.get("printed_items"):
            groups.append({"paragraph": "1", "sentence": 1, "items": items})
        yield {
            "edition": row["edition"],
            "paragraphs": [{"address": str(number), "sentences": plain_sentences(text)}
                           for number, text in enumerate(row["paragraphs"], 1)],
            "numbered_groups": groups,
        }
