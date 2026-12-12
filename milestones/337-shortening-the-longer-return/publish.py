"""Rebuild the 34-edge return formulas and verify the compact proofs."""
from rebuild34 import HERE, M, formula
import sys

sys.path.insert(0,str(M/'335-changing-the-short-return'))
from refutations import main

if __name__=='__main__':
    main(HERE,formula)
