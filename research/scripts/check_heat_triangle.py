"""R116. Physical triangle weight over two exterior times of a fixed return."""
import json
from check_shared_wave_returns import board
if __name__=='__main__':
    print(json.dumps([board(n,m,1.,triangle=True) for n,m in ((1,3),(2,3),(2,4))],indent=2))
