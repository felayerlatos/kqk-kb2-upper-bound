"""Compare a freshly built final theorem with the released statement and axiom list."""
import argparse
import re
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument("root_log", type=Path)
args = ap.parse_args()
root = Path(__file__).resolve().parent
expected = (root / "evidence" / "lean-root-audit.txt").read_text(encoding="utf-8-sig")
actual = args.root_log.read_text(encoding="utf-8-sig")
targets = ("kb2_all_six_orig_unconditional", "kb2_all_six_orig_unconditional_2t1")
space = lambda s: " ".join(s.split())

def extract(text, name):
    stmt = re.search(r"(?m)^@" + name + r"\s*:\s*([\s\S]*?)(?=^[@']|\Z)", text)
    ax = re.findall(
        r"(?m)^'OMA\.S_oeis_a225551\.Round11FullOrigClock\." + name
        + r"' depends on axioms: \[([^\]]+)\]", text
    )
    if not stmt or len(ax) != 1:
        raise SystemExit(f"Missing or ambiguous check for {name}")
    return space(stmt[1]), set(x.strip() for x in ax[0].split(","))

if re.search(r"(?m)^.*: error:|(?i:\bsorryAx\b|declaration uses .sorry.)", actual):
    raise SystemExit("Final root log contains an error or a sorry marker")
for name in targets:
    es, ea = extract(expected, name)
    acs, aca = extract(actual, name)
    if acs != es or aca != ea:
        raise SystemExit(f"{name}: statement unchanged={acs == es}; added axioms={aca-ea}; missing axioms={ea-aca}")
    print(f"{name}: statement unchanged, identical set of {len(aca)} axioms")

