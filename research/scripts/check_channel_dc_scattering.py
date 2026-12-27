"""Signed coefficient of lambda^2 with the fixed slab DC limit already taken.
No replacement of the interacting DC at lambda=1 by its Taylor polynomial."""
import json
from pathlib import Path
from check_dc_heat_coefficient import calc

if __name__ == '__main__':
    previous = {(r["n"], r["M"]):r for r in
                json.loads(Path(__file__).with_name("round136_dc_heat_coefficient.json").read_text())}
    results = []
    for n,m in [(2,2),(3,2),(4,3),(4,4),(3,5)]:
        a = calc(n,m,ages=(),channels=True)
        if (n,m) in previous:
            old = previous[n,m]
            assert abs(a["all_channel_total"]-old["coupling_base"]**2*old["total_per_h2"])<2e-10
        results.append(a)
    print(json.dumps(results,indent=2))
