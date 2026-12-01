#!/usr/bin/env python3
"""Concatenate the KrawDev modules behind one theorem into a single step-proof file.

Usage (from the repository root):
  python3 -I dev/kraw/assemble.py --target KrawDev.GenFamily \\
      --import OMAReductions.R_oeis_a397445_R1_H1_R1_H1_R1_H3_R1 \\
      --step oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H1 --doc dev/kraw/step_gen.md \\
      --solution dev/kraw/step_gen_solution.lean \\
      -o proofs/oeis-a397445.R1.H1.R1.H1.R1.H3.R1.H1.lean

What it does:
* walks the `import KrawDev.X` lines from --target (one or more modules) and orders the files so every
  module comes after its imports;
* drops every `import` line; non-KrawDev imports must be reachable from the single --import header
  (they are listed on stderr so you can check);
* refuses duplicate declaration names across files (private names collide too once the files share
  one module) and any `sorry` / `native_decide` (use --allow-sorry for a trial build);
* writes the header (import, step and credit comments, optional doc), the files, then --solution.
Check the result with `cd .oma/formal-conjectures && lake env lean ../../<output>` and tools/lint.py.
"""
import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "dev" / "kraw" / "KrawDev"
IMPORT = re.compile(r"^import\s+(\S+)\s*$")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|structure|inductive)\s+([^\s:({\[]+)")


def module_file(mod: str) -> Path:
    assert mod.startswith("KrawDev."), mod
    return SRC / (mod.split(".", 1)[1].replace(".", "/") + ".lean")


def ordered(targets):
    order, state, external = [], {}, set()

    def visit(mod, stack):
        if state.get(mod) == "done":
            return
        if state.get(mod) == "active":
            sys.exit(f"assemble: import cycle {' -> '.join(stack + [mod])}")
        state[mod] = "active"
        path = module_file(mod)
        if not path.exists():
            sys.exit(f"assemble: no file for {mod} ({path})")
        for line in path.read_text().splitlines():
            m = IMPORT.match(line)
            if not m:
                continue
            dep = m.group(1)
            if dep.startswith("KrawDev."):
                visit(dep, stack + [mod])
            else:
                external.add(dep)
        state[mod] = "done"
        order.append(mod)

    for t in targets:
        visit(t, [])
    return order, external


def namespaces_of(lines):
    """Track `namespace X` / `end X` so declaration names are compared fully qualified."""
    stack, out = [], []
    for line in lines:
        s = line.strip()
        if s.startswith("namespace "):
            stack.append(s.split()[1])
        elif s.startswith("end ") and stack and s.split()[1] == stack[-1]:
            stack.pop()
        out.append(".".join(stack))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", nargs="+", required=True, help="KrawDev modules the solution needs")
    ap.add_argument("--import", dest="header", required=True, help="the one import of the output")
    ap.add_argument("--step", required=True, help="step id, e.g. oeis-a397445.R1.H1.R1.H1.R1.H1")
    ap.add_argument("--credit", default="@brightburrow")
    ap.add_argument("--doc", help="file whose text becomes the leading /-! ... -/ block")
    ap.add_argument("--solution", required=True, help="Lean file with `theorem OMA.solution ...`")
    ap.add_argument("--allow-sorry", action="store_true", help="trial build: keep sorry'd lemmas")
    ap.add_argument("-o", "--output", required=True)
    args = ap.parse_args()

    order, external = ordered(args.target)
    print("assemble: modules in order: " + ", ".join(order), file=sys.stderr)
    if external:
        print("assemble: external imports (must be reachable from "
              f"{args.header}): " + ", ".join(sorted(external)), file=sys.stderr)

    m = re.match(r"^(.*)\.(R\d+)\.(H\d+)$", args.step)
    if not m:
        sys.exit("assemble: --step must end in .R<n>.H<k>")
    parent, hyp = f"{m.group(1)}.{m.group(2)}", m.group(3)
    parts = [f"import {args.header}", "",
             f"-- Step {args.step}: hypothesis {hyp} of reduction {parent}",
             f"-- Credit: {args.credit}", ""]
    if args.doc:
        parts += ["/-!", Path(args.doc).read_text().rstrip(), "-/", ""]

    seen, problems = {}, []
    for mod in order:
        text = module_file(mod).read_text()
        lines = [l for l in text.splitlines() if not IMPORT.match(l)]
        while lines and not lines[0].strip():
            lines.pop(0)
        for line, ns in zip(lines, namespaces_of(lines)):
            d = DECL.match(line)
            if d:
                name = f"{ns}.{d.group(1)}" if ns else d.group(1)
                if name in seen:
                    problems.append(f"duplicate {name}: {seen[name]} and {mod}")
                seen.setdefault(name, mod)
            code = line.split("--", 1)[0]
            if re.search(r"\bnative_decide\b", code):
                problems.append(f"native_decide in {mod}")
            if re.search(r"\bsorry\b", code) and not args.allow_sorry:
                problems.append(f"sorry in {mod}: {line.strip()}")
        parts += lines + [""]

    sol = Path(args.solution).read_text().rstrip()
    if "OMA.solution" not in sol and "OMA.disproof" not in sol:
        problems.append("--solution has no OMA.solution / OMA.disproof")
    parts.append(sol)
    if problems:
        sys.exit("assemble: refusing:\n  " + "\n  ".join(problems))
    Path(args.output).write_text("\n".join(parts) + "\n")
    print(f"assemble: wrote {args.output} ({len(parts)} lines)", file=sys.stderr)


if __name__ == "__main__":
    main()
