"""Shared data and shape routines for the round 305 bridge enumerators."""
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
MILESTONES=HERE.parents[1]
sys.path.insert(0,str(MILESTONES/"304-missing-windows/three"))
from free_bridge import name,old,origin,save,steps
