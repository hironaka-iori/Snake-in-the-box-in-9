"""Recover each placement group and replay its compact proof."""
from crossing import HERE,rebuild34
import sys

sys.path.insert(0,str(HERE.parent/'335-changing-the-short-return'))
from refutations import main

if __name__=='__main__':
    main(HERE,rebuild34.formula)
