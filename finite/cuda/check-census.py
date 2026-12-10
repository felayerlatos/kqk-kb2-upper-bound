import json, sys
from pathlib import Path
for n in map(int,sys.argv[1:]):
    got=json.loads(Path(f'gpu-n{n}.json').read_text())
    size=n*n
    dirs=[(i,j) for i in (-1,0,1) for j in (-1,0,1) if i or j]
    def neighborhood(x,y):
        return {(u,v) for u in range(max(0,x-1),min(n,x+2))
                      for v in range(max(0,y-1),min(n,y+2))}
    legalW=legalB=capture=0
    for x in range(n):
        for y in range(n):
            close=neighborhood(x,y)
            kings=size-len(close)
            lengths=[min(x if dx<0 else n-1-x if dx>0 else n,
                         y if dy<0 else n-1-y if dy>0 else n) for dx,dy in dirs]
            legalW+=kings*(size-2-sum(lengths))+sum(l*(l-1)//2 for l in lengths)
            legalB+=kings*(size-2)
            capture+=sum(size-len(close|neighborhood(u,v))
                         for u,v in close if (u,v)!=(x,y))
    assert got['census']['white_wins']==legalW,(n,legalW,got['census'])
    black_draw=legalB-got['census']['black_losses']
    assert black_draw>=capture,(n,black_draw,capture)
    print(f'{n}: white legal placements={legalW} exactly match GPU wins; black legal={legalB}; capture draws analytically={capture}; black other draws by difference={black_draw-capture}')
