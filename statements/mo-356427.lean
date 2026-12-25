import Mathlib

/-!
# The Jacquet Module V_N = V / V(N): Descent, Frobenius Reciprocity, Exactness, and GL_2 Example

Source: https://mathoverflow.net/q/356427
The question defines the Jacquet module `V_N = V / V(N)` of a representation `(π, V)` of a group
with parabolic subgroup `P = M N`, where `V(N)` is the linear span of `{ v - π(n) v | v ∈ V, n ∈ N }`,
and notes that `V(N)` is `M`-invariant so `M` acts on `V_N`.

This formalization establishes the fundamental algebraic properties of `V_N`:
1. `V(N)` is both `N`-invariant and `M`-invariant whenever `M` normalizes `N`, so `π` descends to
   a canonical `M`-representation `π_N` on `V_N = V ⧸ V(N)` (and to `P` with trivial `N`-action).
2. Frobenius reciprocity: for any `M`-representation `(σ, W)` (inflated trivially on `N` to `P = M N`),
   `M`-equivariant maps `V_N →ₗ[k] W` correspond linearly and bijectively to `P`-equivariant maps
   `V →ₗ[k] W`.
3. For a finite subgroup `N` with `(|N| : k) ≠ 0`, the averaging projector `e_N = |N|⁻¹ ∑_{n ∈ N} π(n)`
   satisfies `e_N^2 = e_N` and `ker e_N = V(N)`, yields a canonical isomorphism `V^N ≃ₗ[k] V_N`,
   and makes the Jacquet functor exact on short exact sequences `0 → U → V → W → 0`.
4. Explicit computation for the Borel subgroup `B = T ⋊ N` of `GL_2(k)` acting on `k^2`:
   `V(N) = span { e_0 }`, `V_N ≃ₗ[k] k`, and `diag(t_1, t_2)` acts on `V_N` by multiplication by `t_2`.
5. For any nontrivial `1`-dimensional character `χ : N →* kˣ` (`χ ≠ 1`), the Jacquet module vanishes
   (`Subsingleton V_N`).

Not formalized: Harish-Chandra weak constant term, tempered quotients, and Knapp-Stein R-groups
for reductive `p`-adic groups.

Credit: @yhay81
-/

namespace OMA.S_mo_356427

/-- The Jacquet subspace `V(N) = span { v - π(n) v | v ∈ V, n ∈ N }`. -/
def jacquetSub (k : Type) [CommRing k] {P V : Type} [Group P] [AddCommGroup V] [Module k V]
    (N : Subgroup P) (π : P →* (V →ₗ[k] V)) : Submodule k V :=
  Submodule.span k { w : V | ∃ v : V, ∃ n : N, w = v - π n.val v }

/-- The Jacquet module (coinvariant quotient) `V_N = V ⧸ V(N)`. -/
abbrev Jacquet (k : Type) [CommRing k] {P V : Type} [Group P] [AddCommGroup V] [Module k V]
    (N : Subgroup P) (π : P →* (V →ₗ[k] V)) : Type :=
  V ⧸ jacquetSub k N π

/-- The `N`-invariant subspace `V^N = { w ∈ V | ∀ n ∈ N, π(n) w = w }`. -/
def invSub (k : Type) [CommRing k] {P V : Type} [Group P] [AddCommGroup V] [Module k V]
    (N : Subgroup P) (π : P →* (V →ₗ[k] V)) : Submodule k V where
  carrier := { w : V | ∀ n : N, π n.val w = w }
  add_mem' ha hb n := by rw [map_add, ha n, hb n]
  zero_mem' _ := map_zero _
  smul_mem' r _ ha n := by rw [map_smul, ha n]

/-- Diagonal torus matrix `diag(t1, t2)` in `M_2(k)`. -/
def borelDiag (k : Type) [Field k] (t1 t2 : k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun r s => match r, s with | 0, 0 => t1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => t2

/-- Upper unipotent matrix `[[1, u], [0, 1]]` in `M_2(k)`. -/
def borelUnip (k : Type) [Field k] (u : k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun r s => match r, s with | 0, 0 => 1 | 0, 1 => u | 1, 0 => 0 | 1, 1 => 1

theorem main : (∀ (k P V : Type) [Field k] [Group P] [AddCommGroup V] [Module k V] (M N : Subgroup P) (π : P →* (V →ₗ[k] V)), (∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N) → (∀ n : N, ∀ w ∈ jacquetSub k N π, π n.val w ∈ jacquetSub k N π) ∧ (∀ m : M, ∀ w ∈ jacquetSub k N π, π m.val w ∈ jacquetSub k N π) ∧ (∃ πN : M →* (Jacquet k N π →ₗ[k] Jacquet k N π), (∀ m : M, ∀ v : V, πN m (Submodule.Quotient.mk v) = Submodule.Quotient.mk (π m.val v)) ∧ (∀ (W : Type) [AddCommGroup W] [Module k W] (σ : M →* (W →ₗ[k] W)), (∀ f : V →ₗ[k] W, (∀ n : N, ∀ v : V, f (π n.val v) = f v) → (∀ m : M, ∀ v : V, f (π m.val v) = σ m (f v)) → ∃! fbar : Jacquet k N π →ₗ[k] W, (∀ v : V, fbar (Submodule.Quotient.mk v) = f v) ∧ (∀ m : M, ∀ x : Jacquet k N π, fbar (πN m x) = σ m (fbar x)))))) ∧ (∀ (k P V : Type) [Field k] [Group P] [AddCommGroup V] [Module k V] (N : Subgroup P) [Fintype N] (π : P →* (V →ₗ[k] V)), (Fintype.card N : k) ≠ 0 → (∃ e : V →ₗ[k] V, e.comp e = e ∧ LinearMap.ker e = jacquetSub k N π ∧ (∀ v : V, e v ∈ invSub k N π) ∧ (∀ w : V, (∀ n : N, π n.val w = w) → e w = w) ∧ Nonempty (invSub k N π ≃ₗ[k] Jacquet k N π)) ∧ (∀ (U W : Type) [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W] (πU : P →* (U →ₗ[k] U)) (πW : P →* (W →ₗ[k] W)) (ι : U →ₗ[k] V) (ρ : V →ₗ[k] W), Function.Injective ι → Function.Surjective ρ → LinearMap.range ι = LinearMap.ker ρ → (∀ n : N, ∀ u : U, ι (πU n.val u) = π n.val (ι u)) → (∀ n : N, ∀ v : V, ρ (π n.val v) = πW n.val (ρ v)) → ∃ (ιbar : Jacquet k N πU →ₗ[k] Jacquet k N π) (ρbar : Jacquet k N π →ₗ[k] Jacquet k N πW), (∀ u : U, ιbar (Submodule.Quotient.mk u) = Submodule.Quotient.mk (ι u)) ∧ (∀ v : V, ρbar (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ v)) ∧ Function.Injective ιbar ∧ Function.Surjective ρbar ∧ LinearMap.range ιbar = LinearMap.ker ρbar)) ∧ (∀ (k : Type) [Field k] (U : Submodule k (Fin 2 → k)), U = Submodule.span k { w : Fin 2 → k | ∃ (v : Fin 2 → k) (u : k), w = v - Matrix.mulVec (borelUnip k u) v } → (∀ v : Fin 2 → k, v ∈ U ↔ v 1 = 0) ∧ (∃ q : ((Fin 2 → k) ⧸ U) ≃ₗ[k] k, ∀ (v : Fin 2 → k), q (Submodule.Quotient.mk v) = v 1) ∧ (∀ (t1 t2 : k) (v : Fin 2 → k), (Matrix.mulVec (borelDiag k t1 t2) v) 1 = t2 * v 1)) ∧ (∀ (k P : Type) [Field k] [Group P] (N : Subgroup P) (π : P →* (k →ₗ[k] k)), (∃ n : N, π n.val 1 ≠ 1) → Subsingleton (Jacquet k N π)) := by sorry

end OMA.S_mo_356427
