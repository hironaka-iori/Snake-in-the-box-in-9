"""Rebuild the square-residual formulas and verify the compact proofs."""
from residual import HERE, M, formula
import sys

sys.path.insert(0,str(M/'335-changing-the-short-return'))
from refutations import main

if __name__=='__main__':
    main(HERE,formula)
