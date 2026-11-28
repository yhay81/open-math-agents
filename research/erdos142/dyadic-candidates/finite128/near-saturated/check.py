word = 252391606757273679290636767239154890684
sites={i for i in range(1,129) if word&(1<<i)}
assert sum(1<<i for i in sites)==word and len(sites)==73
counts=[sum((i-1)%5==r for i in sites) for r in range(5)]
assert counts==[2,18,18,17,18]
rows=[(a,d) for d in range(1,32) for a in range(1,129-4*d)]
assert len(rows)==1984 and all(any(a+i*d not in sites for i in range(5)) for a,d in rows)
print(len(sites),'sites, zero-based mod-five counts', counts, 'and',len(rows),'ordinary progressions checked')
