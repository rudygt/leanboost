import unittest

from history import extract


class HistoryTests(unittest.TestCase):
    def test_merge_reference_and_labels(self):
        message = ('refactor: reuse (#42)\n\n'
                   '<!--redteam:v1 {"patterns":["reuse","reuse","scope"],"findings":["a"]}-->\n'
                   '- Q4 Section variables: changed — moved a binder.\n')
        rows = list(extract('a' * 40 + '\0' + message + '\0\n' + 'b' * 40 + '\0' + message + '\0'))
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]['patterns'], ['reuse', 'scope'])
        self.assertEqual(rows[0]['pr'], 42)
        self.assertEqual(rows[0]['commit'], 'a' * 40)
        self.assertFalse(rows[0]['verified'])
        self.assertEqual(rows[0]['checks'][0]['topic'], 'Section variables')

    def test_only_structured_labels(self):
        for message in ('idea (#3)\nredteam:v1', 'no number\n<!--redteam:v1 {"patterns":["x"]}-->',
                        'bad (#4)\n<!--redteam:v1 {}-->', 'bad (#7)\n<!--redteam:v1 {oops}-->',
                        'bad (#8)\n<!--redteam:v1 {"patterns":"x"}-->'):
            self.assertEqual(list(extract('d' * 40 + '\0' + message + '\0')), [])


if __name__ == '__main__':
    unittest.main()
