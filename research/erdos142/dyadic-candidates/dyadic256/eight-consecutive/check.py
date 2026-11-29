"""Verify the finite consequences of the complete 99-in-128 catalogue."""
CATALOGUE = (318344869274097583060233471983290924927,
             338942672562976917386382997308844171199)
LOWER_128 = 297412147386926470482043100743701880767


def legal(mask, n):
    assert not mask >> n
    for d in range(1, (n-1)//7+1):
        starts = mask
        for j in range(1, 8):
            starts &= mask >> (d*j)
        if starts:
            return False
    return True


def main():
    masks = list(CATALOGUE) + [int(format(x,'0128b')[::-1],2) for x in CATALOGUE]
    assert len(set(masks)) == 4
    for m in masks:
        assert m.bit_count() == 99 and legal(m,128)
        assert not legal(m | (1 << 128),129)
        assert max(m.bit_count()+end.bit_count() for end in range(1<<8)
                   if legal(m | (end<<128),136)) <= 105
    for n in range(129,134):
        witness = LOWER_128 | (((1 << (n-128))-1) << 128)
        assert witness.bit_count() == n-30 and legal(witness,n)
        print(n,n-30)
    witness134 = 21692331044029256060700829928278498197375
    assert witness134.bit_count() == 104 and legal(witness134,134)
    print(134,104)
    for n in range(136,140):
        witness = sum(1<<i for i in range(n) if i%7<6 and i//7%7<6)
        assert witness.bit_count() == n-31 and legal(witness,n)
        print(n,n-31)


if __name__=='__main__':
    main()
