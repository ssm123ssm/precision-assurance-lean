#!/bin/sh
# Build the proofs and check the axioms of every public theorem.
set -e
cd "$(dirname "$0")"
lake build

audit_log=$(mktemp "${TMPDIR:-/tmp}/assurancebound-axioms.XXXXXX")
trap 'rm -f "$audit_log"' 0
trap 'exit 1' 1 2 15
lake env lean AxiomAudit.lean > "$audit_log"

python3 - "$audit_log" <<'PY'
from collections import Counter
from pathlib import Path
import re
import sys

expected = Counter()
for path, namespace in [('AssuranceBound/Theorems.lean', 'AssuranceBound.')]:
    source = Path(path).read_text()
    expected.update(namespace + name
                    for name in re.findall(r'^theorem (\w+)\b', source, re.MULTILINE))
listed = Counter(re.findall(
    r'^#print axioms (\S+)', Path('AxiomAudit.lean').read_text(), re.MULTILINE
))
if not expected or any(count != 1 for count in expected.values()) or listed != expected:
    raise SystemExit('The public theorem list and AxiomAudit.lean do not match.')

output = Path(sys.argv[1]).read_text()
records = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", output)
records += [
    (name, '') for name in re.findall(r"'([^'\n]+)' does not depend on any axioms", output)
]
if Counter(name for name, _ in records) != expected:
    raise SystemExit('The Lean output does not contain exactly one audit for every public theorem.')

permitted = {'propext', 'Classical.choice', 'Quot.sound'}
used = set()
for name, axioms in records:
    dependencies = {axiom.strip() for axiom in axioms.split(',') if axiom.strip()}
    forbidden = dependencies - permitted
    if forbidden:
        raise SystemExit(f'Unapproved axioms in {name}\n' + ', '.join(sorted(forbidden)))
    used.update(dependencies)

print(f'Axiom audit passed for all {sum(expected.values())} public theorems.')
print('Axioms used ' + ', '.join(sorted(used)))
PY
