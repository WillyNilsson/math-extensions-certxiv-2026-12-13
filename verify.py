"""Offline numerical replay for certXiv and readers, with no writes or external packages."""
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from tools.diagnostics import calculate, canonical, replace_table


def verify(report):
    encoded = canonical(report).encode("utf-8")
    if (ROOT / "research/expected.json").read_bytes() != encoded:
        raise ValueError("A recomputed result differs from the published numerical record")
    registry = json.loads((ROOT / "research/registry.json").read_bytes())["papers"]
    if set(report) != set(registry):
        raise ValueError("Mismatch between papers and diagnostics")
    for topic in sorted(report, key=lambda x: registry[x]["issue"]):
        data = report[topic]
        manuscript = (ROOT / "notes" / (topic + ".tex")).read_text(encoding="utf-8")
        if replace_table(manuscript, topic, report) != manuscript:
            raise ValueError("The published table differs from the computation in " + topic)
        print(f'{registry[topic]["issue"]:02d} {registry[topic]["title"]}', flush=True)
        for k, v in data.items():
            if isinstance(v, (int, float, str)) or (isinstance(v, dict) and len(str(v)) < 240):
                print(" ", k, v)
        if topic == "ports":
            for case in data["exhaustive"]:
                print(" ", case["terminals"], "terminals,", case["instances"], "inventories,",
                      case["positive_instance_k_p_triples"], "feasible triples")
        if topic == "tree":
            print("  offsets", data["gaussian_offsets_rounded"])
        if topic == "dispersion":
            print("  centered second moments at the largest dimension",
                  data["asymptotics"]["centered_second_moments"][-1])
    print("Recomputed all diagnostics and matched each numerical table.")
    print("Numerical record SHA-256", hashlib.sha256(encoded).hexdigest())
    print("These checks reproduce examples. Theorem scope is recorded separately in docs/theorems.md.")


if __name__ == "__main__":
    verify(calculate())
