#!/usr/bin/env python3
"""Prints every axiom that the function proofs depend on (Print Assumptions).

usage: axioms.py BUILD_DIR WORK_DIR FILE...
BUILD_DIR is dune's build directory (after `refinedc check`), WORK_DIR receives
the generated Rocq scripts, and FILE is e.g. `list` for src/lib/list.c."""
import pathlib, re, subprocess, sys

build, work = pathlib.Path(sys.argv[1]) / 'default', pathlib.Path(sys.argv[2])
proofs = build / 'src/lib/proofs'
paths = ['-Q', str(build / 'common'), 'contiki.common']
for d in sorted(proofs.iterdir()):
    if d.is_dir():
        paths += ['-Q', str(d), f'contiki.lib.src.lib.{d.name}']

failed = False
for name in sys.argv[3:]:
    # Only functions with a specification have a typing lemma.
    funs = sorted(m.group(1) for v in (proofs / name).glob('generated_proof_*.v')
                  for m in re.finditer(r'^\s*Lemma type_(\w+)', v.read_text(), flags=re.M))
    script = work / f'axioms_{name}.v'
    script.write_text(
        ''.join(f'From contiki.lib.src.lib.{name} Require generated_proof_{f}.\n' for f in funs) +
        ''.join(f'Print Assumptions generated_proof_{f}.type_{f}.\n' for f in funs))
    res = subprocess.run(['coqc', '-w', 'none', *paths, str(script)], capture_output=True, text=True)
    failed |= res.returncode != 0
    axioms = sorted(set(re.findall(r'^([\w.]+)(?= *:|$)', res.stdout, flags=re.M)) - {'Axioms'})
    print(f'{name}.c: {len(funs)} functions ({", ".join(funs)})')
    print('  axioms:', ', '.join(axioms) if axioms else 'none')
    if res.returncode:
        print(res.stderr)
sys.exit(failed)
