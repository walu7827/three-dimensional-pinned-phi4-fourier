"""Measure the signed square in the true slab with all equal axial masses
marked. Training and held-out paths retain the original nonlinear force."""
import json
from check_marked_heat_paths import run

if __name__ == '__main__':
    print(json.dumps([run(3,m,141340+m,S=256,train=4096,by_mass=True)
                      for m in (4,5)],indent=2))
