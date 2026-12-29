"""Boundary tests for native CI bundle publication."""
from pathlib import Path
import tempfile
import unittest

from qpainleve_bundle import bundle_objects, Stop


class BundleTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.archive = self.root / '0123456789abcdef.ltar'
        self.archive.write_bytes(b'archive')
        self.manifest = self.root / 'outputs.jsonl'
        self.manifest.write_text('"2026-03-17"\n["1234567890abcdef","0123456789abcdef.ltar"]\n')

    def objects(self):
        return bundle_objects(self.root, 'leanprover/lean4:v4.38.0-rc2', 'a' * 40)

    def test_namespace_and_map_last(self):
        archive, revision = self.objects()
        self.assertEqual(archive[0], 'artifacts/q-painleve-lean/QPainleve/0123456789abcdef.art')
        self.assertEqual(revision[0], 'revisions/q-painleve-lean/QPainleve/tc/leanprover--lean4---v4.38.0-rc2/'
                         + 'a' * 40 + '.jsonl')

    def test_missing_extra_or_symlink(self):
        extra = self.root / 'other'
        extra.write_bytes(b'unexpected')
        with self.assertRaises(Stop):
            self.objects()
        self.archive.unlink()
        extra.unlink()
        with self.assertRaises(Stop):
            self.objects()
        self.archive.symlink_to(self.manifest)
        with self.assertRaises(Stop):
            self.objects()

    def test_duplicate_input(self):
        self.manifest.write_text(self.manifest.read_text() + self.manifest.read_text().splitlines(True)[1])
        with self.assertRaises(Stop):
            self.objects()
