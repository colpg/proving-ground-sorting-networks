import tempfile
import unittest
from pathlib import Path

from generate import children, crossing, decode, read_source


class TestInputs(unittest.TestCase):
    def test_changed_archive_is_not_opened(self):
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "archive"
            bad.write_bytes(b"not an archive")
            with self.assertRaisesRegex(ValueError, "archive size"):
                read_source(bad)

    def test_no_noncanonical_count(self):
        with self.assertRaisesRegex(ValueError, "base-128"):
            next(decode(bytes([206, 0, 0, 0])))

    def test_effective_gate_sorts_bits_towards_higher_wire(self):
        self.assertEqual(list(children(2, 2, {1, 2})), [((0, 1), {2})])
        self.assertEqual(list(children(2, 2, {0, 1})), [])

    def test_negative_pruning_reflects_the_slot_but_not_the_row(self):
        # 110 is the single-zero extremum for physical wire 0.
        self.assertEqual(list(children(3, 1, {0, 2, 6})), [((2,), {0, 1, 3})])

    def test_crossing_or_zero(self):
        u, v, i, j = crossing({1, 2})
        self.assertTrue((u >> i & 1) and not (v >> i & 1))
        self.assertTrue((v >> j & 1) and not (u >> j & 1))
        self.assertEqual(crossing({0, 2, 3}), (0, 0, 0, 0))


if __name__ == "__main__":
    unittest.main()
