"""Exercise the assumption checks on the declarations exported by Lean."""
import unittest
from copy import deepcopy

import claims


class AssumptionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = claims.read_json(claims.DOCS / "proofs.json")
        cls.decl = claims.declarations()

    def test_every_definition_is_required(self):
        for label, rows in self.index["assumptions"].items():
            for i, row in enumerate(rows):
                with self.subTest(name=row["declaration"]):
                    index = deepcopy(self.index)
                    index["assumptions"][label].pop(i)
                    with self.assertRaisesRegex(SystemExit, "missing"):
                        claims.check_assumptions(index, self.decl)

    def test_one_definition_per_group_is_insufficient(self):
        index = deepcopy(self.index)
        for rows in index["assumptions"].values():
            del rows[1:]
        with self.assertRaisesRegex(SystemExit, "Assumption 3.1"):
            claims.check_assumptions(index, self.decl)

    def test_groups_cannot_exchange_definitions(self):
        groups = deepcopy(self.index["assumptions"])
        a, b = groups["Assumption 3.3"], groups["Assumption 3.4"]
        a[0], b[0] = b[0], a[0]
        with self.assertRaisesRegex(SystemExit, "Assumption 3.3"):
            claims.check_assumptions(dict(self.index, assumptions=groups), self.decl)

    def test_proof_reference_cannot_replace_a_parameter(self):
        name = "AHT.theorem32"
        item = self.decl[name]
        params = set(item["parameterUses"]) - {"AHT.Size.Comparator.Sieves"}
        decl = {**self.decl, name: dict(item, parameterUses=params)}
        with self.assertRaisesRegex(SystemExit, "theorem32 .*parameters"):
            claims.check_assumptions(self.index, decl)

    def test_extra_parameter_or_field(self):
        for name in ("AHT.theorem31_infinite", "AHT.Raw.Conditions.mk"):
            with self.subTest(name=name):
                item = self.decl[name]
                decl = {**self.decl, name: dict(item, arity=item["arity"] + 1)}
                with self.assertRaisesRegex(SystemExit, "signature|fields"):
                    claims.check_assumptions(self.index, decl)

    def test_finite_smoothness_is_not_required_at_infinity(self):
        name = "AHT.theorem31_infinite"
        item = self.decl[name]
        params = [*item["parameterUses"], "AHT.LowerBound.FourierSpace.Local"]
        decl = {**self.decl, name: dict(item, parameterUses=params)}
        with self.assertRaisesRegex(SystemExit, "unexpected .*FourierSpace.Local"):
            claims.check_assumptions(self.index, decl)

    def test_probability_translation_is_used(self):
        name = "AHT.propositionC1"
        item = self.decl[name]
        body = set(item["bodyUses"]) - {"AHT.probability_translation"}
        decl = {**self.decl, name: dict(item, bodyUses=body)}
        with self.assertRaisesRegex(SystemExit, "proof of propositionC1"):
            claims.check_assumptions(self.index, decl)


if __name__ == "__main__":
    unittest.main()
