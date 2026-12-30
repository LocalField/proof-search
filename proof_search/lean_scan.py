"""Reading Lean source with its structure: comments, strings and bracket depth.

Plain patterns are not enough. `:=` also occurs in a named argument, `f (n := n)`, and words such as `namespace` also occur in
the prose of a docstring.
"""
from __future__ import annotations

OPENERS = "([{⟨⦃"
CLOSERS = ")]}⟩⦄"


def scan(src: str):
    """Yield (index, char, depth, in_comment, in_string) for each char."""
    i, n = 0, len(src)
    depth, cdepth, in_str = 0, 0, False
    while i < n:
        c = src[i]
        if in_str:
            if c == "\\":
                yield i, c, depth, False, True
                if i + 1 < n:
                    yield i + 1, src[i + 1], depth, False, True
                i += 2
                continue
            if c == '"':
                in_str = False
            yield i, c, depth, False, True
            i += 1
            continue
        if cdepth == 0 and src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                yield k, src[k], depth, True, False
            i = j
            continue
        if src.startswith("/-", i):
            cdepth += 1
            yield i, c, depth, True, False
            yield i + 1, src[i + 1], depth, True, False
            i += 2
            continue
        if cdepth > 0 and src.startswith("-/", i):
            cdepth -= 1
            yield i, c, depth, True, False
            yield i + 1, src[i + 1], depth, True, False
            i += 2
            continue
        if cdepth > 0:
            yield i, c, depth, True, False
            i += 1
            continue
        if c == '"':
            in_str = True
            yield i, c, depth, False, True
            i += 1
            continue
        if c in OPENERS:
            yield i, c, depth, False, False
            depth += 1
            i += 1
            continue
        if c in CLOSERS:
            depth = max(0, depth - 1)
            yield i, c, depth, False, False
            i += 1
            continue
        yield i, c, depth, False, False
        i += 1


def split_decl(seg: str) -> tuple[str, str] | None:
    """Split a declaration into (statement, proof). Returns None if it cannot be split.

    * `:= <proof>`: split at the first `:=` outside brackets, so `(n := n)` and `{ f := e }` are skipped.
    * `| pat => <proof>`: a declaration by equations has no `:=` of its own. A `|` that starts a line outside brackets ends
      the statement when it comes first.
    * `where <fields>`: returned as `(statement, "where …")`. Code that rebuilds the source must not put `:=` before it.
    * `let x := v` or `have` inside the statement: each one owns the next `:=` outside brackets, which is skipped.
    """
    assign = None
    where_at = None
    pending_binders = 0
    bars: list[int] = []
    arrows: set[int] = set()
    line_start = True

    def word_at(i: int, w: str) -> bool:
        if not seg.startswith(w, i):
            return False
        before = seg[i - 1] if i > 0 else " "
        after = seg[i + len(w)] if i + len(w) < len(seg) else " "
        return not (before.isalnum() or before in "_.'") and not (after.isalnum() or after in "_'")

    for i, c, depth, in_c, in_s in scan(seg):
        if not in_c and not in_s and depth == 0:
            if assign is None and where_at is None:
                if word_at(i, "let") or word_at(i, "have"):
                    pending_binders += 1
                elif word_at(i, "where"):
                    where_at = i
            if assign is None and where_at is None and c == ":" and seg.startswith(":=", i):
                if pending_binders:
                    pending_binders -= 1
                else:
                    assign = i
            elif c == "|" and line_start:
                bars.append(i)
            elif c == "=" and seg.startswith("=>", i):
                arrows.add(i)
        if c == "\n":
            line_start = True
        elif not c.isspace():
            line_start = False

    # A `|` at the start of a line begins an equation only if a `=>` follows on that line. Otherwise it can be an absolute
    # value, as in `|x| ≤ M`.
    alt = None
    for b in bars:
        eol = seg.find("\n", b)
        eol = len(seg) if eol < 0 else eol
        if any(b < a < eol for a in arrows):
            alt = b
            break

    if where_at is not None and (alt is None or where_at < alt):
        return seg[:where_at].rstrip(), seg[where_at:].strip()
    if assign is not None and (alt is None or assign < alt):
        return seg[:assign].rstrip(), seg[assign + 2:].strip()
    if alt is not None:
        return seg[:alt].rstrip(), seg[alt:].strip()
    return None


def strip_comments_text(src: str) -> str:
    """Blank out comment and string content, preserving offsets and line structure."""
    out = list(src)
    for i, c, depth, in_c, in_s in scan(src):
        if (in_c or in_s) and c != "\n":
            out[i] = " "
    return "".join(out)


def open_scopes(prefix: str) -> list[str | None]:
    """Stack of unclosed scopes in a prefix, outermost first; `None` = anonymous section.

    A count is not enough: Lean requires `end Foo` for a named scope and bare `end` for
    an anonymous `section`. Note `namespace A.B` opens ONE scope closed by `end A.B`.
    """
    stack: list[str | None] = []
    for line in strip_comments_text(prefix).splitlines():
        toks = line.split()
        # `noncomputable section` opens an anonymous scope, closed by a bare `end`.
        while toks and toks[0] in MODIFIERS:
            toks = toks[1:]
        if not toks:
            continue
        if toks[0] == "namespace" and len(toks) > 1:
            stack.append(toks[1])
        elif toks[0] == "section":
            stack.append(toks[1] if len(toks) > 1 else None)
        elif toks[0] == "end":
            if stack:
                stack.pop()
    return stack


def close_scopes(stack: list[str | None]) -> str:
    """Lean source closing every scope in `stack`, innermost first."""
    return "".join(f"\nend {n}\n" if n else "\nend\n" for n in reversed(stack))


MODIFIERS = {
    "private", "protected", "noncomputable", "partial", "unsafe", "scoped", "local",
    "nonrec",
}
DECL_KINDS = {
    "theorem", "lemma", "def", "abbrev", "instance", "example", "structure", "class",
    "inductive", "axiom", "opaque",
}
# Commands that can stand before a declaration as `<command> ... in`.
PREFIX_COMMANDS = {
    "open", "set_option", "attribute", "variable", "universe", "suppress_compilation",
    "local", "scoped", "namespace", "omit", "include",
}


def _skip_comment(src: str, start: int) -> int | None:
    """Index just past the block comment beginning at `start`, or None if unterminated."""
    depth = 0
    i, n = start, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif src.startswith("-/", i):
            depth -= 1
            i += 2
            if depth == 0:
                return i
        else:
            i += 1
    return None


def _find_in_token(src: str, start: int) -> int | None:
    """Index just past the next standalone `in` token at bracket depth 0, or None."""
    buf, tok_start = "", None
    for i, c, depth, in_c, in_s in scan(src[start:]):
        if in_c or in_s or depth > 0:
            buf, tok_start = "", None
            continue
        if c.isspace():
            if buf == "in":
                return start + tok_start + 2
            buf, tok_start = "", None
        else:
            if tok_start is None:
                tok_start = i
            buf += c
    return None


def _first_decl_keyword(src: str, start: int) -> int | None:
    """Index of the first `theorem`/`lemma`/`def`/… token at depth 0 outside comments."""
    buf, tok_start = "", None
    for i, c, depth, in_c, in_s in scan(src[start:]):
        if in_c or in_s or depth > 0:
            buf, tok_start = "", None
            continue
        if c.isalpha() or c == "_":
            if tok_start is None:
                tok_start = i
            buf += c
        else:
            if buf in DECL_KINDS:
                return start + tok_start
            buf, tok_start = "", None
    return start + tok_start if buf in DECL_KINDS and tok_start is not None else None


def decl_head(decl: str) -> tuple[str, str] | None:
    """`(kind, short_name)` for a declaration whose leading doc comment is stripped.

    Skips `@[...]` attribute blocks and modifier keywords. Returns None for anything
    that is not a declaration (a `variable`/`open`/`namespace` command, say).
    """
    i, n = 0, len(decl)
    while i < n:
        while i < n and decl[i].isspace():
            i += 1
        if i < n and decl.startswith("/-", i):
            # A doc comment can stand between `open ... in` and the declaration, where `strip_doc` does not reach it.
            end = _skip_comment(decl, i)
            if end is None:
                return None
            i = end
            continue
        if i < n and decl.startswith("@[", i):          # attribute block
            depth = 0
            for j, c, d, in_c, in_s in scan(decl[i:]):
                if in_c or in_s:
                    continue
                if c == "[":
                    depth += 1
                elif c == "]":
                    depth -= 1
                    if depth == 0:
                        i += j + 1
                        break
            else:
                return None
            continue
        # `open Foo in` / `set_option x y in` / `attribute [a] b in` before a declaration:
        # step past the terminating `in` and re-run the whole head scan after it, so an
        # attribute block or modifier following the `in` is still handled.
        word = decl[i:].split(None, 1)[0] if decl[i:].split() else ""
        if word in PREFIX_COMMANDS:
            j = _find_in_token(decl, i)
            if j is None:
                # No `in`: not a prefix. `local` and `scoped` can also be modifiers (`scoped instance foo`), so carry on. A
                # bare command such as `open Foo` fails the DECL_KINDS test below.
                break
            i = j
            continue
        break
    rest = decl[i:].split()
    while rest and rest[0] in MODIFIERS:
        rest = rest[1:]
    if not rest or rest[0] not in DECL_KINDS:
        # A prefix command that is not in PREFIX_COMMANDS: take the first declaration keyword outside brackets, comments and
        # strings.
        kw = _first_decl_keyword(decl, i)
        if kw is None:
            return None
        rest = decl[kw:].split()
        while rest and rest[0] in MODIFIERS:
            rest = rest[1:]
        if not rest or rest[0] not in DECL_KINDS:
            return None
    kind = rest[0]
    if len(rest) < 2:
        return (kind, "") if kind == "example" else None
    name = rest[1]
    # `theorem foo(x : T)` and `theorem foo{x}` have no space before the binder
    for stop in "(){}[]⟨:":
        name = name.split(stop)[0]
    return kind, name


def strip_doc(seg: str) -> tuple[str, str]:
    """Split a leading `/-- ... -/` or `/-! ... -/` doc comment off a declaration."""
    s = seg.lstrip()
    off = len(seg) - len(s)
    if not s.startswith("/-"):
        return "", seg
    for i, c, depth, in_c, in_s in scan(s):
        if in_c and s.startswith("-/", i):
            return seg[:off + i + 2], seg[off + i + 2:].lstrip("\n")
    return "", seg
