"""Check two 256-site witnesses and their Fourier bounds using integers only."""
from fractions import Fraction
from math import comb, isqrt

N = 256
SIZE = 55
WITNESSES = {
    154: 15407141122033975223593599342521193748770425477372902383787251097612589240578,
    155: 101771295277966613643960037273595477970325426035853057749455124945142756294662,
}

def count(mask, length):
    total = 0
    for d in range(1, (N - 1) // (length - 1) + 1):
        starts = mask
        for j in range(1, length):
            starts &= mask >> (j * d)
        total += starts.bit_count()
    return total

def check_frequency_bound(mask):
    # Rational points ((1-t^2)/(1+t^2), 2t/(1+t^2)), 0<=t<=1.
    # Their angular derivative is <=2, so the nearest node in t gives
    # chord distance <=1/mesh. Signs and conjugates cover the whole circle.
    mesh = 24576
    scale = 1 << 50
    weights = [N * ((mask >> x) & 1) - SIZE for x in range(N)]
    mass = sum(map(abs, weights))
    variation = sum(abs(w * (x - N//2)) for x, w in enumerate(weights))
    maximum = 0
    for j in range(mesh + 1):
        den = mesh**2 + j*j
        u = scale * (mesh**2 - j*j) // den
        v = scale * (2*mesh*j) // den
        for sign in (-1, 1):
            real = imag = 0
            c, s = sign*u, sign*v
            for w in reversed(weights):
                real, imag = (
                    (c*real - s*imag)//scale + w*scale,
                    (s*real + c*imag)//scale,
                )
            maximum = max(maximum, real*real + imag*imag)
    # Truncating the rational node toward zero leaves its norm <=1 and
    # introduces <2/scale complex error. Exact Horner partial sums have
    # norm <=mass. Each step adds <2*(mass+1)/scale error including rounding.
    grid_bound = Fraction(isqrt(maximum) + 1 + 2*N*(mass + 1), scale)
    # Centering exponents at N/2 preserves the modulus and integer powers
    # are |exponent|-Lipschitz on the unit circle.
    continuous_bound = (grid_bound + Fraction(variation, mesh))/(N*SIZE)
    assert continuous_bound < Fraction(1,4)
    return (100000 * continuous_bound.numerator + continuous_bound.denominator - 1)//continuous_bound.denominator

def main():
    interval = (1<<N)-1
    mean = Fraction(count(interval,3)*comb(SIZE,3), comb(N,3))
    assert mean == Fraction(5247, 34)
    for triples, mask in WITNESSES.items():
        assert mask.bit_length() <= N and mask.bit_count() == SIZE
        assert count(mask,4) == 0 and count(mask,3) == triples
        bound = check_frequency_bound(mask)
        print(f'{SIZE} sites, T3={triples}, T4=0, mean={mean}, all real frequencies <= {bound}/100000 times the size.')

if __name__ == '__main__':
    main()
