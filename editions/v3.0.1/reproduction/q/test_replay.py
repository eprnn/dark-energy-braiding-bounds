"""Small, download-free checks of the public accounting rules."""

from fractions import Fraction as F
from hashlib import sha256
from io import BytesIO
import unittest

import numpy as np

from replay import ballot_bounds, closure, diff, intersect
from verify_inputs import check_stream


class Accounting(unittest.TestCase):
    def test_uncertain_phase(self):
        self.assertEqual(ballot_bounds([2,3,5,7,11,13]),(F(1,17),F(27,30)))
        self.assertIsNone(ballot_bounds([0]*6))

    def test_intersection_and_difference(self):
        p=intersect((F(1,4),F(3,4)),(F(1,2),F(9,10)))
        self.assertEqual(p,(F(1,2),F(3,4)))
        self.assertEqual(diff(p,(F(1,3),F(2,3))),(F(-1,6),F(5,12)))
        with self.assertRaises(ValueError):
            intersect((F(0),F(1,4)),(F(1,2),F(1)))

    def test_sign_dominance_and_conflict(self):
        status=np.zeros((6,1),dtype=np.int8)
        status[1,0]=1
        self.assertEqual(closure(status)[:,0].tolist(),[1,1,0,1,0,0])
        status[3,0]=-1
        with self.assertRaises(ValueError):
            closure(status)

    def test_source_hash_rejects_same_size_corruption(self):
        r={"path":"fixture","bytes":3,"sha256":sha256(b"abc").hexdigest()}
        check_stream(BytesIO(b"abc"),r)
        with self.assertRaises(ValueError):
            check_stream(BytesIO(b"abd"),r)


if __name__=="__main__":
    unittest.main()
