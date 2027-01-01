"""Claude: negative controls of mid_switch.py (each must come out True); writes mid_switch_controls.json."""
import json

import mid_switch as S

if __name__ == "__main__":
    o = S.controls()
    json.dump(o, open("mid_switch_controls.json", "w"), indent=1, default=str)
    print(o)
    raise SystemExit(0 if all(v is True for v in o.values()) else 1)
