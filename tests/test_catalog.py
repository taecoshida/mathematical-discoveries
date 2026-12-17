import copy
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
from check_catalog import validate, source_url

class CatalogTests(unittest.TestCase):
    def setUp(self):
        self.doc = json.loads((ROOT/"catalog.json").read_text(encoding="utf-8"))

    def test_catalog(self):
        self.assertGreater(validate(self.doc), 0)

    def test_pinned_url(self):
        entry = self.doc["entries"][0]
        self.assertIn("/blob/"+entry["commit"]+"/", source_url(entry))

    def test_duplicate(self):
        self.doc["entries"].append(copy.deepcopy(self.doc["entries"][0]))
        with self.assertRaises(ValueError): validate(self.doc)

    def test_branch_not_commit(self):
        self.doc["entries"][0]["commit"] = "main"
        with self.assertRaises(ValueError): validate(self.doc)

    def test_path_traversal(self):
        self.doc["entries"][0]["path"] = "../private"
        with self.assertRaises(ValueError): validate(self.doc)

    def test_bad_status(self):
        self.doc["entries"][0]["review"] = "verified_by_ai_as_peer_reviewed"
        with self.assertRaises(ValueError): validate(self.doc)

    def test_missing_evidence(self):
        del self.doc["entries"][0]["evidence_scope"]
        with self.assertRaises(ValueError): validate(self.doc)

if __name__ == "__main__":
    unittest.main()
