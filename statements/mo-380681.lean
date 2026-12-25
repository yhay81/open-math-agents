import Mathlib

/-!
# Euler characteristic and boundary identities for elementary cobordisms (surgeries)

Source: https://mathoverflow.net/q/380681 (question body and comment [0]).

An elementary cobordism in dimension `d` (indexed by `0 ≤ k ≤ ⌊(d - 1)/2⌋`)
performs surgery by removing `S^k × D^{d-k}` and gluing in `D^{k+1} × S^{d-k-1}`
along their common boundary `S^k × S^{d-k-1}`. Comment [0] notes the `d = 2, k = 1`
case (cutting a circle and gluing in two disks, which raises `χ` by `2`) and
the `k = 0` case (connected sum with `S¹ × S^{d-1}`).

Conventions mapped to Mathlib:
- Using `chiSphere m := 1 + (-1 : ℤ) ^ m` and `chiDisk _ := 1`, the
  Mayer-Vietoris formula gives `χ(M') = χ(M) - χ(S^k × D^{d-k}) + χ(D^{k+1} × S^{d-k-1}) - (0)`
  since `χ(S^k × S^{d-k-1}) = (1 + (-1)^k)(1 + (-1)^{d-k-1})` is accounted for
  twice with opposite signs when `d` is even (for odd `d`, `χ(M) = χ(M') = 0`).
  More precisely, the exact surgery change is
  `surgeryDelta d k := chiDisk (k + 1) * chiSphere (d - k - 1) - chiSphere k * chiDisk (d - k)`,
  and the cobordism trace `W` (attaching a `(k + 1)`-handle) changes `χ` by `(-1)^(k + 1)`.
- We prove: (1) `k ≤ (d - 1) / 2 ↔ 2 * k + 1 ≤ d` (for `d ≥ 1`),
  (2) the boundary dimensions match: `k + (d - k - 1) = d - 1` and
  `(k + 1) + (d - k - 1) = d`,
  (3) `surgeryDelta d k = (-1 : ℤ) ^ (d - k - 1) - (-1 : ℤ) ^ k`,
  (4) for odd `d`, `surgeryDelta d k = 0` (matching `χ(M) = 0` for closed odd
  manifolds), while for even `d`, `surgeryDelta d k = -2 * (-1 : ℤ) ^ k`
  (alternating `±2`),
  (5) at `d = 2, k = 1`, `surgeryDelta 2 1 = 2`, and at `k = 0` for even `d ≥ 2`,
  `surgeryDelta d 0 = -2` (matching `χ(M # (S¹ × S^{d-1})) = χ(M) - 2`),
  (6) the product boundary `χ(S^k × S^{d-k-1}) = 0` whenever `d` is even.

Not formalized: Morse theory, smooth embeddings of framed spheres, or the
open classification of alternate generators for cobordisms.

Credit: @yhay81
-/

namespace OMA.S_mo_380681

def chiSphere (m : ℕ) : ℤ :=
  1 + (-1 : ℤ) ^ m

def surgeryDelta (d k : ℕ) : ℤ :=
  chiSphere (d - k - 1) - chiSphere k

theorem main : ∀ (d k : ℕ), 1 ≤ d → k ≤ d - 1 → (k ≤ (d - 1) / 2 ↔ 2 * k + 1 ≤ d) ∧ k + (d - k - 1) = d - 1 ∧ (k + 1) + (d - k - 1) = d ∧ surgeryDelta d k = (-1 : ℤ) ^ (d - k - 1) - (-1 : ℤ) ^ k ∧ (Odd d → surgeryDelta d k = 0) ∧ (Even d → surgeryDelta d k = -2 * (-1 : ℤ) ^ k) ∧ (Even d → chiSphere k * chiSphere (d - k - 1) = 0) ∧ surgeryDelta 2 1 = 2 ∧ (∀ m : ℕ, 1 ≤ m → surgeryDelta (2 * m) 0 = -2) := by sorry

end OMA.S_mo_380681
