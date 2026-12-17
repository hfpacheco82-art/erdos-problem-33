#!/usr/bin/env python3
"""Audit declaration ownership and the axiom closure of all project constants."""
import os
from pathlib import Path
import subprocess
import sys

source = Path(__file__).with_name("CheckCorrespondence.lean").resolve()
mathlib, objects = (Path(s).resolve() for s in sys.argv[1:])
raw = subprocess.check_output(
    ["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib, text=True
).strip()
paths = [str((mathlib / p).resolve()) for p in raw.split(os.pathsep) if p]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(objects), *paths]), LEAN_NUM_THREADS="2")
sys.exit(subprocess.run(["lean", "-j1", source.name], cwd=source.parent, env=env).returncode)
