#!/usr/bin/env python3
"""Scan the sources of the library for constructs the trust policy excludes.

Usage, from the root of the repository:
    python3 scripts/check_sources.py

The trust policy (TrustPolicy.lean) runs inside Lean, after the library has been
elaborated. A library file that runs a program of its own during elaboration (a
macro, an elaborator, `run_cmd`, an initializer, an option that switches off a
check) could interfere with it. This script reads the text of the files under
LeanAxiomatic/ without running Lean and fails if any of them contains such a
construct. It also checks the imports and the uses of `native_decide`.

It is a list of forbidden words, applied to the code with comments and string
literals removed. It does not parse Lean and it is not complete; it is one of
three checks, with TrustPolicy.lean and the kernel replay (leanchecker). See
"What the trust policy guarantees" in README.md.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIBRARY = ROOT / "LeanAxiomatic"

# The only file that may use `native_decide`, and how many times.
NATIVE_FILE = "LeanAxiomatic/Examples/NonIrreducible.lean"
NATIVE_COUNT = 6

# The only options the library may set.
ALLOWED_OPTIONS = {"linter.style.native", "quotPrecheck"}

# Imports must be modules of the library or of Mathlib.
ALLOWED_IMPORT = re.compile(r"^(LeanAxiomatic|Mathlib)(\.[A-Za-z0-9_]+)*$")

# Words that may not occur in the code of the library, with the reason.
FORBIDDEN = {
    # assumptions
    "axiom": "declares an axiom",
    "sorry": "leaves a proof open",
    "admit": "leaves a proof open",
    # compiled code that differs from the definitions
    "unsafe": "is not checked by the kernel",
    "partial": "is not checked by the kernel",
    "opaque": "hides a value from the kernel",
    "implemented_by": "replaces a definition in compiled code",
    "extern": "replaces a definition in compiled code",
    "export": "names a symbol of compiled code",
    "csimp": "replaces a definition in compiled code",
    "initialize": "runs code when a module is loaded",
    "builtin_initialize": "runs code when a module is loaded",
    # other uses of compiled evaluation
    "bv_decide": "uses compiled evaluation",
    "ofReduceBool": "uses compiled evaluation",
    "reduceBool": "uses compiled evaluation",
    "trustCompiler": "uses compiled evaluation",
    # programs run during elaboration
    "macro": "defines a macro",
    "macro_rules": "defines a macro",
    "elab": "defines an elaborator",
    "elab_rules": "defines an elaborator",
    "syntax": "defines syntax",
    "declare_syntax_cat": "defines syntax",
    "run_cmd": "runs a program during elaboration",
    "run_elab": "runs a program during elaboration",
    "run_meta": "runs a program during elaboration",
    "attribute": "changes attributes of existing declarations",
    "unseal": "changes attributes of existing declarations",
    "add_decl_doc": "changes existing declarations",
}

# Patterns that may not occur in the code of the library, with the reason.
FORBIDDEN_PATTERNS = [
    (re.compile(r"#(eval|exit|reduce|print|check|synth)\b"), "is a command for interactive use"),
    (re.compile(r"@\[[^\]]*\b(init|builtin_init)\b"), "sets a compiled value by an initializer"),
    (re.compile(r"\b(open|import)\s+Lean\b"), "uses Lean's metaprogramming library"),
    (re.compile(r"\bLean\.(Elab|Meta|Parser|Environment|Macro|Compiler)\b"),
     "uses Lean's metaprogramming library"),
    (re.compile(r"\bdecide\s*\+native\b"), "uses compiled evaluation outside `native_decide`"),
]

WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")


def strip(text):
    """Replace comments (nested block comments, line comments) and string literals
    by spaces, keeping line breaks, so that positions are preserved."""
    out = []
    i, n, depth = 0, len(text), 0
    in_string = False
    while i < n:
        c = text[i]
        two = text[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif in_string:
            if c == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            else:
                if c == '"':
                    in_string = False
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif two == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif two == "--":
            j = text.find("\n", i)
            j = n if j == -1 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def main():
    problems = []
    native = {}
    files = sorted(LIBRARY.rglob("*.lean"))
    if not files:
        sys.exit("check_sources: no Lean file found under LeanAxiomatic/")
    for path in files:
        rel = path.relative_to(ROOT).as_posix()
        code = strip(path.read_text(encoding="utf-8"))
        for number, line in enumerate(code.split("\n"), 1):
            where = f"{rel}:{number}"
            m = re.match(r"\s*(?:public\s+|private\s+|meta\s+)*import\s+(.*)$", line)
            if m:
                for module in m.group(1).split():
                    if not ALLOWED_IMPORT.match(module):
                        problems.append(f"{where}: imports {module}, outside the library and Mathlib")
                continue
            for word in WORD.findall(line):
                if word in FORBIDDEN:
                    problems.append(f"{where}: `{word}` {FORBIDDEN[word]}")
            for pattern, reason in FORBIDDEN_PATTERNS:
                for m in pattern.finditer(line):
                    problems.append(f"{where}: `{m.group(0)}` {reason}")
            for m in re.finditer(r"\bset_option\s+(\S+)", line):
                if m.group(1) not in ALLOWED_OPTIONS:
                    problems.append(f"{where}: sets the option {m.group(1)}")
            count = len(re.findall(r"\bnative_decide\b", line))
            if count:
                native[rel] = native.get(rel, 0) + count
    if native != {NATIVE_FILE: NATIVE_COUNT}:
        problems.append(
            f"`native_decide` must occur exactly {NATIVE_COUNT} times, in {NATIVE_FILE} only; "
            f"found {native}")
    if problems:
        print("check_sources: the library's sources contain excluded constructs:")
        for problem in problems:
            print("  " + problem)
        sys.exit(1)
    print(f"check_sources: {len(files)} files under LeanAxiomatic/ scanned; no excluded construct; "
          f"`native_decide` occurs {NATIVE_COUNT} times, in {NATIVE_FILE} only")


if __name__ == "__main__":
    main()
