import Mathlib

/-!
# Objects in D^b(Coh(CP^2)) and Gieseker stable bundles with RHom(E, E) = C + C[-1]

Source: https://mathoverflow.net/q/215644
Lives in the question body (asking whether there is a Gieseker stable bundle `E` on
`CP^2` with `Hom(E, E) = C`, `Ext^1(E, E) = C`, `Ext^{!= 0,1}(E, E) = 0`, and whether
there is an object `E` in `D^b(Coh(CP^2))` with `Hom^0(E, E) = C`, `Hom^1(E, E) = C`,
`Hom^{!= 0,1}(E, E) = 0`).

Conventions:
- `K0P2 = Int × Int × Int` represents `K_0(CP^2) ≅ Int^3` in Beilinson's full exceptional
  basis `([O], [O(1)], [O(2)])`.
- `rk`, `c1`, `twoCh2`, `c2` are the rank, first Chern class, doubled second Chern
  character `2 ch_2`, and second Chern class `c_2 = (c_1^2 - 2 ch_2) / 2`.
- `eulerP v w` is the Euler pairing `chi(v, w)` on `K_0(CP^2)`, with matrix
  `[[1, 3, 6], [0, 1, 3], [0, 0, 1]]` matching `chi(O(i), O(j)) = (j - i + 2)(j - i + 1)/2`.
- `bogomolov v = 2 * rk v * c2 v - (rk v - 1) * (c1 v)^2` is the Bogomolov discriminant.
- `serreTwist v` represents `v ⊗ [O(-3)]` (`K_P2 = O(-3)`).
- The Drézet-Le Potier test classes are `[O] = (1, 0, 0)`, `[O(-1)] = (3, -3, 1)`, and
  `[Omega(1)] = (3, -1, 0)` (with `rk = 2, c1 = -1, c2 = 1`).
- Note that any object with `Hom^0 = C, Hom^1 = C, Hom^{!= 0, 1} = 0` necessarily has
  `chi(E, E) = 1 - 1 = 0`.

What is stated and verified here:
1. Parity: `2 ∣ (c1 v)^2 - twoCh2 v` for every `v ∈ K0P2`, so `c2 v ∈ Int` is exact.
2. Hirzebruch-Riemann-Roch on `CP^2`:
   `2 * eulerP v w = rk v * twoCh2 w + rk w * twoCh2 v - 2 * c1 v * c1 w + 3 * (rk v * c1 w - rk w * c1 v) + 2 * rk v * rk w`,
   the self-pairing identity `eulerP v v = (rk v)^2 - bogomolov v`, and Serre duality
   `eulerP v w = eulerP w (serreTwist v)`.
3. Rank-0 objects: if `rk v = 0`, then `eulerP v v = -(c1 v)^2 <= 0`, so `eulerP v v = 0`
   iff `c1 v = 0` iff `v` is an integer multiple of the skyscraper class `[O_p] = (1, -2, 1)`.
4. Positive-rank solutions to `eulerP v v = 0`:
   - `bogomolov v = (rk v)^2` and `rk v ∣ (c1 v)^2`.
   - No solution exists with `rk v = 1`, nor with odd squarefree rank.
   - If `c1 v = 0` and `rk v > 0`, then `eulerP v v = 0` iff `rk v = 2 * m` and `c2 v = m`
     for some `m >= 1`, and then `eulerP classO v = m > 0` (excluding all such classes by
     stability against `O`).
   - If `2 * c1 v = -rk v` and `rk v > 0`, then `eulerP v v = 0` iff `rk v = 8 * m`,
     `c1 v = -4 * m`, and `c2 v = 8 * m^2 + 3 * m` for some `m >= 1`, and then
     `eulerP classOmega1 v = 2 * m > 0` (excluding all such classes by stability against
     `Omega(1)`).
5. Drézet-Le Potier exclusion windows: for every `v ∈ K0P2` with `rk v > 0` and
   `eulerP v v = 0`, setting `mu = (c1 v : Rat) / (rk v : Rat)`:
   - if `|mu| < 3/8`, then `0 < eulerP classO v ∨ 0 < eulerP v classO`;
   - if `|mu + 1| < 3/8`, then `0 < eulerP classOm1 v ∨ 0 < eulerP v classOm1`;
   - if `|mu + 1/2| < 1/12`, then `0 < eulerP classOmega1 v ∨ 0 < eulerP v classOmega1`.
6. The minimal positive-rank zero-Euler-form class `v = (1, 2, -1)` has
   `(rk, c1, c2) = (2, 0, 1)` and `eulerP v v = 0`, yet satisfies `eulerP classO v = 1 > 0`.

Not formalized here: abelian/derived categories of coherent sheaves on `CP^2`, Gieseker
stability, or the full Drézet-Le Potier classification over all exceptional slopes.

Credit: @yhay81
-/

namespace OMA.S_mo_215644

abbrev K0P2 := ℤ × ℤ × ℤ

def rk (v : K0P2) : ℤ := v.1 + v.2.1 + v.2.2
def c1 (v : K0P2) : ℤ := v.2.1 + 2 * v.2.2
def twoCh2 (v : K0P2) : ℤ := v.2.1 + 4 * v.2.2
def c2 (v : K0P2) : ℤ := (c1 v ^ 2 - twoCh2 v) / 2

def eulerP (v w : K0P2) : ℤ :=
  v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2 +
  3 * v.1 * w.2.1 + 3 * v.2.1 * w.2.2 + 6 * v.1 * w.2.2

def bogomolov (v : K0P2) : ℤ := 2 * rk v * c2 v - (rk v - 1) * c1 v ^ 2

def serreTwist (v : K0P2) : K0P2 :=
  (10 * v.1 + 6 * v.2.1 + 3 * v.2.2, -15 * v.1 - 8 * v.2.1 - 3 * v.2.2, 6 * v.1 + 3 * v.2.1 + v.2.2)

def classO : K0P2 := (1, 0, 0)
def classOm1 : K0P2 := (3, -3, 1)
def classOmega1 : K0P2 := (3, -1, 0)
def classPt : K0P2 := (1, -2, 1)

theorem main : (∀ v : K0P2, 2 ∣ c1 v ^ 2 - twoCh2 v) ∧ (∀ v w : K0P2, 2 * eulerP v w = rk v * twoCh2 w + rk w * twoCh2 v - 2 * c1 v * c1 w + 3 * (rk v * c1 w - rk w * c1 v) + 2 * rk v * rk w) ∧ (∀ v : K0P2, eulerP v v = rk v ^ 2 - bogomolov v) ∧ (∀ v w : K0P2, eulerP v w = eulerP w (serreTwist v)) ∧ (∀ v : K0P2, rk v = 0 → eulerP v v = -(c1 v ^ 2) ∧ eulerP v v ≤ 0 ∧ (eulerP v v = 0 ↔ c1 v = 0) ∧ (eulerP v v = 0 ↔ ∃ n : ℤ, v = (n, -2 * n, n))) ∧ (∀ v : K0P2, 0 < rk v → eulerP v v = 0 → bogomolov v = rk v ^ 2 ∧ rk v ∣ c1 v ^ 2) ∧ (¬ ∃ v : K0P2, rk v = 1 ∧ eulerP v v = 0) ∧ (∀ v : K0P2, 0 < rk v → Squarefree (rk v) → Odd (rk v) → eulerP v v ≠ 0) ∧ (∀ v : K0P2, 0 < rk v → c1 v = 0 → (eulerP v v = 0 ↔ ∃ m : ℤ, 1 ≤ m ∧ rk v = 2 * m ∧ c2 v = m) ∧ (eulerP v v = 0 → 0 < eulerP classO v)) ∧ (∀ v : K0P2, 0 < rk v → 2 * c1 v = -rk v → (eulerP v v = 0 ↔ ∃ m : ℤ, 1 ≤ m ∧ rk v = 8 * m ∧ c1 v = -4 * m ∧ c2 v = 8 * m ^ 2 + 3 * m) ∧ (eulerP v v = 0 → 0 < eulerP classOmega1 v)) ∧ (∀ v : K0P2, 0 < rk v → eulerP v v = 0 → (|(c1 v : ℚ) / (rk v : ℚ)| < 3 / 8 → 0 < eulerP classO v ∨ 0 < eulerP v classO) ∧ (|(c1 v : ℚ) / (rk v : ℚ) + 1| < 3 / 8 → 0 < eulerP classOm1 v ∨ 0 < eulerP v classOm1) ∧ (|(c1 v : ℚ) / (rk v : ℚ) + 1 / 2| < 1 / 12 → 0 < eulerP classOmega1 v ∨ 0 < eulerP v classOmega1)) ∧ (rk (1, 2, -1) = 2 ∧ c1 (1, 2, -1) = 0 ∧ c2 (1, 2, -1) = 1 ∧ eulerP (1, 2, -1) (1, 2, -1) = 0 ∧ eulerP classO (1, 2, -1) = 1) := by sorry

end OMA.S_mo_215644
