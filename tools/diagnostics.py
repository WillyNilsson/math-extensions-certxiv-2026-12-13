"""Replay all deterministic diagnostics and check the tables embedded in TeX."""
import argparse
import importlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
GOLD = ROOT / "research/expected.json"


def rows(note, report):
    r = report[note]
    if note == "assistance":
        return [[r"$n$", r"$\Pr(3J\ge n)$", r"$\Pr(3(J_1+J_2)\ge 2n)$"]] + r["fluctuations"]
    if note == "tree":
        table = [[r"$n$", "Equal labels", "Independent", r"One optimal $(a,b)$"]]
        for a in r["rows"]:
            if a["n"] in (8, 32, 128, 512, 2048, 4096):
                table.append([a["n"], a["equal"], a["independent"], r"$(%s,%s)$" % tuple(a["split"])])
        return table
    if note == "relay":
        return [[r"$|T|$", "Maximum copies per pair", "Graphs", "Feasible triples"]] + [
            [x["terminals"], x["max_multiplicity"], x["graphs"], x["positive_graph_k_p_triples"]]
            for x in r["cases"]] + [[r"\midrule" + "\n", "Total", r["graphs"], r["positive_graph_k_p_triples"]]]
    if note == "ports":
        return [[r"$|T|$", "Inventories", "Admitting a tree", r"Positive $(\text{inventory},k,p)$"]] + [
            [x["terminals"], x["instances"], x["connected"], x["positive_instance_k_p_triples"]]
            for x in r["exhaustive"]]
    if note == "advantage":
        return [[r"$b$ per helper", "Key bits per copy", "GHZ bits per copy"]] + [
            ["$"+value+"$" for value in row] for row in r["split"]["grid"]]
    if note == "coherent":
        return [["Case", r"$|Q|$", "Masks", "Products", "Kept", "Gain"]] + [
            [x[k] for k in ("case","entries","masks","rank_one","kept","best_gain")]
            for x in r["paths"]]
    if note == "rectangles":
        return [["Field size", "Order", "Matrices", "Shapes", "Weighted cases"]] + [
            [x["field_size"], x["order"], x["matrices"], x["shapes"], x["matrices"]*x["shapes"]]
            for x in r["compressed"]]
    if note == "arrays":
        return [["Alphabet", "Seeds", "Columns", "Pairs tested"]] + [
            [x["q"], x["rows"], x["columns"], x["pairs"]] for x in r["arrays"]]
    if note == "entropy":
        c = r["bernoulli"]["classes"]
        return [["Bernoulli class", "Count"], ["Fair", c["fair"]],
                ["Constant variance family", c["constant_variance"]],
                ["Quadratic relation family", c["quadratic_relation"]],
                ["Rank two", c["rank_two"]]]
    if note == "dispersion":
        a = r["asymptotics"]
        fields = ("classical", "pure", "mixed", "joint")
        data = [[x["m"], *(x[k] for k in fields)] for x in a["centered_second_moments"]]
        return [[r"$\log_2 d$", "Classical", "Pure", "Mixed", "Joint"]] + data + [
            [r"\midrule" + "\n" + "Limit", *(a["predictions"][k] for k in fields)]]
    if note == "fields":
        return [[r"$d$", r"$N$", "Systems", "Monomials", "Columns", "Rows"]] + [
            [x[k] for k in ("degree","common_N","systems","monomials","columns_before_split","corners")]
            for x in r["systems"]]
    if note == "laws":
        return [[r"$2^C$", "Inputs", "Outputs", "All positive", r"$V_{\min}$", r"$V_{\max}$"]] + [
            ["$"+x["B"]+"$", x["inputs"], x["outputs"], "Yes" if x["positive"] else "No",
             "$"+x["minimum"]+"$", "$"+x["maximum"]+"$"] for x in r["examples"]]
    raise ValueError(f"No table for {note}")


def table_for(note, report):
    table = rows(note, report)
    def line(values):
        return " & ".join(f"{x:,}" if isinstance(x, int) else x for x in values) + r"\\"
    return "\n".join([r"\begin{center}", r"\begin{tabular}{" + "r"*len(table[0]) + "}", r"\toprule",
                       line(table[0]), r"\midrule", *map(line, table[1:]),
                       r"\bottomrule", r"\end{tabular}", r"\end{center}"])


def replace_table(text, note, report):
    left, right = "% BEGIN CHECKED TABLE " + note, "% END CHECKED TABLE " + note
    if text.count(left) != 1 or text.count(right) != 1:
        raise ValueError("Missing or repeated table markers")
    prefix, end = text.split(left)
    _, tail = end.split(right)
    rendered = prefix + left + "\n" + table_for(note, report) + "\n" + right + tail
    if note == "tree":
        a, b = "% BEGIN ANTI ROWS", "% END ANTI ROWS"
        if rendered.count(a) != 1 or rendered.count(b) != 1:
            raise ValueError("Missing or repeated negative-correlation rows")
        lines = []
        for r in report["tree"]["anticorrelated"]:
            if (r["lower"]!=r["partial_upper"] or r["structural"]!=r["splits"]
                    or sum(r["split"])!=r["lower"]):
                raise ValueError("Incomplete negative-correlation price certificate")
            x, y = r["split"]
            values = [r["n"],r["independent_exact"],r["lower"],f"$({x},{y})$",r["splits"]]
            lines.append(" & ".join(map(str,values))+r"\\")
        rendered = rendered.split(a)[0] + a + "\n" + "\n".join(lines) + "\n" + b + rendered.split(b)[1]
    if note == "relay":
        a, b = "% BEGIN RATE ROWS", "% END RATE ROWS"
        if rendered.count(a) != 1 or rendered.count(b) != 1:
            raise ValueError("Missing or repeated rate rows")
        rates = report["relay"]["rates"]
        lines = [" & ".join(map(str,row)) + r"\\" for row in rates["type_scores"]]
        lines.append(r"\midrule")
        lines.append("Limit & " + " & ".join(rates["limit"]) + r"\\")
        rendered = rendered.split(a)[0] + a + "\n" + "\n".join(lines) + "\n" + b + rendered.split(b)[1]
    if note == "ports":
        a, b = "% BEGIN TWO HELPERS", "% END TWO HELPERS"
        if rendered.count(a)!=1 or rendered.count(b)!=1:
            raise ValueError("Missing or repeated two-helper table")
        lines = [r"\begin{center}",r"\begin{tabular}{rrrrr}",r"\toprule",
                 r"Terminals & Types & Inventories & Admitting a tree & Positive demands\\",r"\midrule"]
        for x in report[note]["two_full"]["direct"]:
            values = [x["terminals"],len(x["labels"]),x["inventories"],x["connected"],x["positive_demands"]]
            lines.append(" & ".join(f"{z:,}" for z in values) + r"\\")
        lines += [r"\bottomrule",r"\end{tabular}",r"\end{center}"]
        rendered = rendered.split(a)[0] + a + "\n" + "\n".join(lines) + "\n" + b + rendered.split(b)[1]
    if note == "advantage":
        a, b = "% BEGIN MESH ROWS", "% END MESH ROWS"
        if rendered.count(a)!=1 or rendered.count(b)!=1:
            raise ValueError("Missing or repeated grid table")
        lines = [r"\begin{center}",r"\begin{tabular}{rrrrrr}",r"\toprule",
                 r"$m$ & Sites & Bell pairs & Private-bit rate & GHZ bits & Gain\\",r"\midrule"]
        for x in report[note]["triangles"]:
            if x["budget"]!=x["used"] or x["rank"]!=3*x["GHZ"]:
                raise ValueError("Unexpected grid consumption or rank")
            row = [x["m"],x["sites"],x["budget"],"$"+x["private"]+"$",x["GHZ"],"$"+x["ratio"]+"$"]
            lines.append(" & ".join(map(str,row))+r"\\")
        lines += [r"\bottomrule",r"\end{tabular}",r"\end{center}"]
        rendered = rendered.split(a)[0] + a + "\n" + "\n".join(lines) + "\n" + b + rendered.split(b)[1]
    return rendered


def canonical(obj):
    return json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False) + "\n"


def calculate():
    result = {}
    for path in sorted((ROOT / "diagnostics").glob("[a-z]*.py")):
        print("Checking", path.stem, flush=True)
        result[path.stem] = importlib.import_module("diagnostics." + path.stem).run()
    if not result:
        raise ValueError("Empty diagnostics directory")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", action="store_true", help="explicitly refresh reviewed fixtures")
    opt = parser.parse_args()
    report = calculate()
    path = ROOT / "build/numbers.json"
    path.parent.mkdir(exist_ok=True)
    path.write_text(canonical(report), encoding="utf-8", newline="\n")
    for topic in sorted(report):
        source = ROOT / "notes" / (topic + ".tex")
        old = source.read_text(encoding="utf-8")
        new = replace_table(old, topic, report)
        if opt.update and new != old:
            source.write_text(new, encoding="utf-8", newline="\n")
        elif new != old:
            raise SystemExit(f"Stale table in {source.name}")
    if opt.update:
        GOLD.parent.mkdir(exist_ok=True)
        GOLD.write_text(canonical(report), encoding="utf-8", newline="\n")
    if GOLD.read_text(encoding="utf-8") != canonical(report):
        raise SystemExit("Results differ. Inspect the diff against build/numbers.json.")
    print("All recorded numerical checks and generated tables agree.")


if __name__ == "__main__":
    main()
