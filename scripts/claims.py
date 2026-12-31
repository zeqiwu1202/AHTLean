#!/usr/bin/env python3
"""Check the proof index and dependency paths against the output of Audit.lean."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def declarations():
    path = ROOT / ".lake/aht-declarations.jsonl"
    require(path.is_file(), "Run lake env lean scripts/Audit.lean first.")
    records = {}
    with path.open(encoding="utf-8") as stream:
        for data in map(json.loads, stream):
            name = data["declaration"]
            # The same generated equation lemma may occur in several modules.
            prior = records.get(name)
            if prior is not None:
                fields = ("uses", "parameterUses", "conclusionUses", "bodyUses")
                require(prior["arity"] == data["arity"] and prior["theorem"] == data["theorem"] and all(
                    set(prior[k]) == set(data[k]) for k in fields
                ), "Conflicting declarations for " + name)
            records[name] = data
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts)
               for p in (ROOT / "AHT").rglob("*.lean")}
    imports = (ROOT / "AHT.lean").read_text(encoding="utf-8").splitlines()
    require(sorted(imports) == sorted("import " + m for m in modules),
            "AHT.lean must import each proof module once.")
    require({r["module"] for r in records.values()} == modules,
            "The declaration export does not match the proof library.")
    return records


def reachable(decl, roots, field="uses"):
    pending, seen = list(roots), set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(decl[name][field])
    return seen


def check_index(index, decl):
    expected = {"Theorem 3.1", "Theorem 3.2", "Proposition A.1", "Proposition C.1"}
    expected.update(f"Lemma A.{i}" for i in range(1, 6))
    expected.update(f"Lemma B.{i}" for i in range(1, 18))
    require(set(index["claims"]) == expected, "Unexpected set of numbered results.")
    groups = [*index["claims"].values(), *index["passages"].values()]
    require(all(g["lean"] for g in groups), "Every result needs a proof.")
    records = [row for group in groups for row in group["lean"]]
    roots = {row["declaration"] for row in records}
    inputs = set(index["literature"])
    require(len(inputs) == 11, "Check the list of published results.")
    for name, ref in index["literature"].items():
        item = decl[name]
        require(not item["theorem"] and (ROOT / ref["note"]).is_file()
                and all(item[k] == ref[k] for k in ("module", "lines")),
                "Check the statement of " + name)
    for row in records:
        name = row["declaration"]
        item = decl[name]
        require(item["theorem"] and item["lines"] and
                all(item[k] == row[k] for k in ("module", "lines")),
                "Check the source location for " + name)
        seen = reachable(decl, [name])
        require(sorted((roots & seen) - {name}) == row["indexed_dependencies"],
                "Check the indexed dependencies of " + name)
        for field, names in literature_usage(decl, [name], inputs, seen).items():
            require(row[field] == names, "Check " + field + " for " + name)
    seen = reachable(decl, roots)
    require(inputs <= seen, "Unreferenced literature input.")
    require({decl[name]["module"] for name in seen} == {r["module"] for r in decl.values()},
            "A library module is missing from the proof index.")
    for group in index["assumptions"].values():
        for item in group:
            name = item["declaration"]
            require(name in seen and decl[name]["module"] == item["module"],
                    "Check the assumption " + name)
    print(f"Checked {len(expected)} results, {len(index['passages'])} supporting passages, "
          f"{len(roots)} distinct theorems and {len(inputs)} literature inputs.")


def check_paths(index, decl):
    count = 0
    main = index["claims"]["Theorem 3.2"]["lean"][0]["declaration"]
    for section in ("AppendixAC", "AppendixB"):
        groups = read_json(DOCS / section / "paths.json")
        for label, paths in groups.items():
            require(paths, "Missing paths for " + label)
            if label in index["claims"]:
                starts = {r["declaration"] for r in index["claims"][label]["lean"]}
                if section == "AppendixB":
                    starts.add(main)
                require(all(p[0] in starts for p in paths), "Check the proof roots for " + label)
            for path in paths:
                require(len(path) >= 2, "Empty dependency path for " + label)
                for parent, child in zip(path, path[1:]):
                    require(child in decl[parent]["bodyUses"],
                            f"{label} has no proof dependency from {parent} to {child}")
                count += 1
    require(count == 881, "Incomplete list of proof paths.")
    print(f"Checked {count} paths through declaration bodies.")


def literature_usage(decl, roots, published, reachable):
    """Classify named inputs using theorem parameters and their definitions.

    Follow definitions and constructors to include fields of bundled
    assumptions such as Raw.Published. Do not follow proofs when interpreting
    the parameters. The full dependency graph still records other references.
    """
    pending = [name for root in roots for name in decl[root]["parameterUses"]]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        if name not in published and not decl[name]["theorem"]:
            pending.extend(decl[name]["uses"])
    inputs = published & seen
    if not inputs <= reachable:
        raise SystemExit(f"Missing parameter dependencies for {roots}")
    return dict(literature_inputs=sorted(inputs),
                indirect_literature_references=sorted((published & reachable) - inputs))


def check_routes(decl):
    """Follow proof terms through the literature reductions and applications."""
    def check(prefix, root, targets):
        found, pending = set(), [prefix + root]
        while pending:
            name = pending.pop()
            if name not in found:
                found.add(name)
                pending.extend(decl[name]['bodyUses'])
        for result in targets.split():
            require(prefix + result in found, root + ' missing proof of ' + result)
    check('AHT.Empirical.', 'han_rough', 'han_entropy')
    check('AHT.Empirical.', 'han_smooth',
          'han_two entropy_two scalar_process positive_control bracketBound.negClass')
    check('AHT.Common.Approximation.', 'cubeApprox',
          'dyadic_error Rychkov.extension to_dyadic to_bessel zero_extension restriction_zero')
    require('AHT.Size.Marginal.standardNormal' in decl['AHT.Size.Graph.Dobler']['bodyUses'],
            'The comparison must use the standard Gaussian CDF')
    require('AHT.Empirical.HanTwo' not in decl['AHT.Empirical.han_two']['parameterUses'] and
            'AHT.Empirical.VanDerVaartWellner' in decl['AHT.Empirical.han_two']['parameterUses'],
            'Expected a derivation of the entropy integral from Lemma 2.14.3')
    check('AHT.Smoothness.', 'matched_powers', 'finite_gap dense_split')
    check('AHT.Smoothness.', 'limiting_powers', 'infinite_gap dense_split')
    check('AHT.Applications.Engel.Quantile.', 'spline_penalty',
          'penalty_coordinates Affine.best centered_norm')
    check('AHT.', 'Consequences.test_of_sobolev_ball',
          'LowerBound.FourierSpace.slack Raw.test_of_sieve_bounds')
    check('AHT.', 'Raw.test_of_sieve_bounds',
          'Raw.ProjectionBound.retained Raw.bounded_entropy Raw.bounded_cover Raw.conditional_moment_power_any')
    check('AHT.', 'Guided.average_gain',
          'Spectral.sphere_criterion Guided.prefix_criterion Raw.Grams.maximal')
    check('AHT.', 'Guided.Direct.conditional_moment_power_selected',
          'Guided.Direct.retains Guided.Direct.sample_span Covariance.EmpiricalPair.fixed_span '
          'NPQIV.exact_selected_fit NPQIV.Sieves.exact_size NPQIV.Sieves.miss')
    check('AHT.Consequences.', 'moment_ball_of_pair', 'ball_sub moment_ball')
    check('AHT.Guided.', 'rejection_iff',
          'objectives prefix_inner instrument_rotation orthogonal_coordinates '
          'same_projector selection_eq retained_prefix cross_prefix')
    check('AHT.Applications.Engel.Quantile.', 'annual_certificate',
          'annual_eq annual_scaling penalized_pvalue_lower certifiedTail_eq '
          'penalized_upper criterion_comparison annual_lower Cover.bound_le '
          'Year.npqiv_le Year.qr_le Year.qrPlane_le Year.penalty_plane '
          'Year.moment_plane Year.cap_le Year.enumerate_le Year.realized '
          'Year.qFloor_le Year.dFloor_le Year.penaltyFloor_le')
    check('AHT.Applications.Engel.', 'Selection.measurable_choice',
          'Selection.RationalBox.points Selection.minimum Selection.compact_choice')
    check('AHT.Applications.Engel.', 'Quantile.annual_certificate', 'Quantile.Year.clipped_plane_le')
    print('Literature reductions, rates, instrument equivalence and annual Engel proof paths verified.')


# The four groups are independent of the index used for navigation.
ASSUMPTIONS = {
    "Assumption 3.1": {"Design.ConditionalDensity", "Raw.Conditions.density"},
    "Assumption 3.2": {
        "LowerBound.StructuralDomain", "LowerBound.FourierSpace.Ball",
        "LowerBound.FourierSpace.Primitives", "LowerBound.FourierSpace.Local",
        "LowerBound.FourierSpace.Instruments",
    },
    "Assumption 3.3": {
        "RES.Scan", "Raw.System", "Raw.Geometry.guided", "Raw.Geometry.singular",
        "Raw.Conditions.retained",
    },
    "Assumption 3.4": {
        "Raw.Grams", "Raw.Geometry.structural", "Raw.Geometry.instrument", "Smoothness",
        "Empirical.sieveEntropy", "Raw.ProjectionBound", "Regularization.BoundedEntropy",
        "Power.PointwiseMeasurable", "Raw.Conditions.approximation", "Size.Comparator.Sieves",
    },
}

# Lean counts both implicit and explicit parameters. Each public statement
# must call its proof in the library, with the probability translation where needed.
STATEMENTS = {
    "theorem31_finite": (32, "LowerBound.FourierSpace.marginal_minimax_finite"),
    "theorem31_infinite": (27, "LowerBound.FourierSpace.marginal_minimax_infinite"),
    "theorem32": (29, "Raw.conditional_moment_power_any"),
    "theorem32_exists": (25, "Raw.conditional_moment_power"),
    "propositionA1": (43, "Common.Support.minimax_common_class_indices"),
    "propositionA1_rectangles": (47, "Common.Support.minimax_rectangles_indices"),
    "propositionC1": (36, "Raw.mixed_volume_selected"),
}

# A change to a field in a structure can leave the number of arguments
# of its callers unchanged. Check the constructors as well.
CONSTRUCTORS = {
    "Design.ConditionalDensity": 16, "LowerBound.StructuralDomain": 17,
    "LowerBound.FourierSpace.Ball": 13, "LowerBound.FourierSpace.Primitives": 21,
    "LowerBound.FourierSpace.Local": 18, "LowerBound.FourierSpace.Instruments": 6,
    "RES.Scan": 23, "Raw.System": 14, "Raw.Grams": 14, "Smoothness": 5,
    "Size.Comparator.Sieves": 17, "Raw.Conditions": 33, "Raw.Geometry": 19,
    "Raw.Published": 13, "Common.Support.SieveFit": 10,
}


def compare_names(label, expected, actual):
    missing, extra = expected - actual, actual - expected
    require(not missing and not extra,
            f"{label}: missing {sorted(missing)}, unexpected {sorted(extra)}")


def expected_roles():
    """Specify the role of each definition separately for each theorem family."""
    lower = ASSUMPTIONS["Assumption 3.2"]
    density = {"Design.ConditionalDensity"}
    upper = {"RES.Scan", "Raw.System", "Raw.Grams", "Smoothness", "Size.Comparator.Sieves"}
    geometry = {"Raw.Geometry.guided", "Raw.Geometry.singular"}
    entropy = {"Empirical.sieveEntropy"}
    measurable = {"Power.PointwiseMeasurable"}
    bounded = {"Regularization.BoundedEntropy"}
    matrices = {"Raw.Geometry.structural", "Raw.Geometry.instrument"}
    fields = {"Raw.Conditions.density", "Raw.Conditions.retained", "Raw.Conditions.approximation"}
    return {
        "finite": dict(parameters=lower, conclusion=density),
        "infinite": dict(parameters=lower - {"LowerBound.FourierSpace.Local"}, conclusion=density),
        "common": dict(
            parameters=lower | entropy | measurable | {"Smoothness"},
            conclusion=density,
            proof=geometry | matrices | bounded | {"RES.Scan", "Raw.System", "Raw.Grams"}),
        "test": dict(
            parameters=upper,
            definitions=density | geometry | bounded | measurable,
            proof=fields | matrices | entropy),
        "sieves": dict(
            parameters=upper | density | entropy | measurable | {"Raw.ProjectionBound"},
            proof=fields | geometry | matrices | bounded),
    }


def assumption_roles(decl, theorem, tracked):
    """Classify references in order, keeping proofs out of the signature."""
    def definitions(roots):
        pending, seen = list(roots), set()
        while pending:
            name = pending.pop()
            if name not in seen:
                seen.add(name)
                if not decl[name]["theorem"]:
                    pending.extend(decl[name]["uses"])
        return seen

    item = decl[theorem]
    direct = set(item["parameterUses"])
    inputs = definitions(direct)
    result = definitions(item["conclusionUses"])
    proof = reachable(decl, item["bodyUses"])
    return dict(parameters=tracked & direct,
                definitions=tracked & (inputs - direct),
                conclusion=tracked & (result - inputs),
                proof=tracked & (proof - inputs - result))


def check_assumptions(index, decl):
    groups = index["assumptions"]
    compare_names("Assumption groups", set(ASSUMPTIONS), set(groups))
    tracked = set()
    for label, expected in ASSUMPTIONS.items():
        names = [row["declaration"] for row in groups[label]]
        require(len(names) == len(set(names)), "Duplicate declaration in " + label)
        compare_names(label, {"AHT." + s for s in expected}, set(names))
        tracked.update(names)
    for name, count in CONSTRUCTORS.items():
        require(decl["AHT." + name + ".mk"]["arity"] == count, "Check the fields of " + name)
    for name, (count, source) in STATEMENTS.items():
        item = decl["AHT." + name]
        require(item["module"] == "AHT.Statements" and item["theorem"]
                and item["arity"] == count, "Check the signature of " + name)
        targets = {"AHT." + source}
        if name in {"theorem32", "theorem32_exists", "propositionC1"}:
            targets.add("AHT.probability_translation")
        require(targets <= set(item["bodyUses"]), "Check the proof of " + name)

    profiles = expected_roles()
    routes = {"AHT.Raw.test_of_sieve_bounds": "sieves",
              "AHT.Guided.Direct.conditional_moment_power_selected": "test"}
    for label, count, profile in (("Theorem 3.1", 6, "finite"), ("Theorem 3.2", 6, "test"),
                                  ("Proposition A.1", 6, "common"), ("Proposition C.1", 13, "test")):
        rows = index["claims"][label]["lean"]
        require(len(rows) == count, "Check the proof entries for " + label)
        for row in rows:
            name = row["declaration"]
            require(name not in routes, "Duplicate proof entry " + name)
            routes[name] = "infinite" if name.endswith("_infinite") else profile
    require({"AHT." + name for name in STATEMENTS} <= set(routes), "Missing public statement.")
    for name, profile in routes.items():
        expected = profiles[profile]
        for role, actual in assumption_roles(decl, name, tracked).items():
            compare_names(f"{name} ({role})",
                          {"AHT." + s for s in expected.get(role, ())}, actual)
    print(f"Checked {len(tracked)} assumption declarations across {len(routes)} theorems "
          f"and the signatures of {len(CONSTRUCTORS)} constructors.")


def main():
    index = read_json(DOCS / "proofs.json")
    decl = declarations()
    check_index(index, decl)
    check_assumptions(index, decl)
    check_paths(index, decl)
    check_routes(decl)


if __name__ == "__main__":
    main()
