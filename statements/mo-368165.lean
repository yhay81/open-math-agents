import Mathlib

/-!
# Gabber l'-alterations vs de Jong alterations in integral and mod-p cohomology

Source: https://mathoverflow.net/q/368165 (comments C2 and C3, on how de Jong alterations give
cohomology results modulo `p`-torsion when `p` divides the alteration degree, and whether
Gabber-type `ℓ'`-alterations for all primes `ℓ` suffice for cohomological applications).

Formalized faithfully (pure algebraic mechanism of trace/pushforward-pullback `π_* ∘ π^* = d • id`):
1. Single `ℓ'`-alteration splitting: if `π^* : H →ₗ[R] H'` and `π_* : H' →ₗ[R] H` satisfy
   `π_* ∘ π^* = (d : R) • id` and `IsUnit (d : R)` (e.g. `R = ℚ` with `d ≥ 1`, or `R = ZMod ℓ`
   with `Nat.Coprime d ℓ`), then `π^*` has a left inverse `r : H' →ₗ[R] H`, is injective,
   and `e = π^* ∘ r` is an idempotent projecting `H'` onto `LinearMap.range π^*`, giving a
   direct-sum decomposition `H' = LinearMap.range π^* ⊔ LinearMap.ker r` with disjoint summands.
2. Failure modulo `p`-torsion when `p ∣ d`: for every prime `p` and `d` with `p ∣ d`, there exist
   `ZMod p`-modules `H = ZMod p`, `H' = PUnit` and maps `π^*`, `π_*` satisfying
   `π_* ∘ π^* = (d : ZMod p) • id` where `π^*` is NOT injective.
3. All-primes `ℓ'`-alteration family (C3): if `H` is an abelian group (`ℤ`-module) and for every
   prime `ℓ` there is an integer degree `d_ℓ` coprime to `ℓ` and maps `p_ℓ : H →+ H_ℓ`,
   `q_ℓ : H_ℓ →+ H` with `q_ℓ ∘ p_ℓ = d_ℓ • id`, then:
   - the joint map `x ↦ (fun ℓ => p_ℓ x)` is **injective** integrally on `H`, and
   - there exists a finite set `S` of primes and integer weights `c : S → ℤ` such that
     `∑ ℓ ∈ S, c ℓ • (q_ℓ ∘ p_ℓ) = id` (an integral **split injection** into `∏_{ℓ ∈ S} H_ℓ`!).

Not formalized: existence of de Jong / Gabber alterations or étale / motivic sheaf theory.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_368165

theorem main :
    (∀ {R : Type u} [CommRing R] {H : Type v} {H' : Type w} [AddCommGroup H] [AddCommGroup H']
        [Module R H] [Module R H'] (pull : H →ₗ[R] H') (push : H' →ₗ[R] H) (d : ℕ),
        IsUnit (d : R) →
        push.comp pull = (d : R) • LinearMap.id →
        ∃ r : H' →ₗ[R] H,
          r.comp pull = LinearMap.id ∧
          Function.Injective pull ∧
          IsCompl (LinearMap.range pull) (LinearMap.ker r)) ∧
    (∀ (p d : ℕ) [Fact p.Prime], p ∣ d →
      ∃ (pull : ZMod p →ₗ[ZMod p] PUnit) (push : PUnit →ₗ[ZMod p] ZMod p),
        push.comp pull = (d : ZMod p) • LinearMap.id ∧ ¬ Function.Injective pull) ∧
    (∀ {H : Type u} [AddCommGroup H]
        (H' : {ℓ : ℕ // ℓ.Prime} → Type v) [∀ ℓ, AddCommGroup (H' ℓ)]
        (d : {ℓ : ℕ // ℓ.Prime} → ℕ)
        (pull : ∀ ℓ, H →+ H' ℓ)
        (push : ∀ ℓ, H' ℓ →+ H),
        (∀ ℓ, Nat.Coprime (d ℓ) ℓ.1) →
        (∀ ℓ, (push ℓ).comp (pull ℓ) = (d ℓ : ℤ) • AddMonoidHom.id H) →
        (∀ x : H, (∀ ℓ, pull ℓ x = 0) → x = 0) ∧
        ∃ (S : Finset {ℓ : ℕ // ℓ.Prime}) (c : {ℓ : ℕ // ℓ.Prime} → ℤ),
          ∀ x : H, ∑ ℓ ∈ S, c ℓ • push ℓ (pull ℓ x) = x) := by sorry

end OMA.S_mo_368165
