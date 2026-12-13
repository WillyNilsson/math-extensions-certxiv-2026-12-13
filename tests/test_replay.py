"""Fail before publication if the external checker would see a different project."""
from pathlib import Path
import unittest
from unittest.mock import patch
from tools import evidence as e
import verify


class Replay(unittest.TestCase):
    def test_sandbox_entry_points(self):
        plan = e.readj(e.ROOT/"certxiv.json")
        self.assertEqual(plan, {"checks": [{"run":"verify.py","timeout_seconds":180}]})
        self.assertEqual((e.ROOT/"verify.py").resolve(), Path(verify.__file__).resolve())
        e.pins()
        for suite in ("primes", "logarithms"):
            base = e.ROOT/"bridges"/suite
            for name in ("lean-toolchain", "lakefile.toml"):
                self.assertFalse((base/name).exists())
                self.assertTrue((base/(name+".in")).is_file())

    def test_stale_results_rejected(self):
        numbers = e.readj(e.ROOT/"research/expected.json")
        numbers["tree"]["target"] = "modified"
        with self.assertRaisesRegex(ValueError, "differs"):
            verify.verify(numbers)

    def test_tables_checked_even_with_matching_numbers(self):
        numbers = e.readj(e.ROOT/"research/expected.json")
        with patch.object(verify,"replace_table",return_value="stale"), patch("builtins.print"):
            with self.assertRaisesRegex(ValueError,"table"):
                verify.verify(numbers)
