import Mathlib

/-!
# Tannakian Galois correspondence for finite-group representations

Source: https://mathoverflow.net/q/385572 (first comment on the question:
"In any Tannakian category, including the conjectural Tannakian category of
motives, there is a Galois correspondence between subcategories stable under
subobjects, quotients, duals, sums, and tensor products (I might be missing a
condition there) and normal subgroups.")

Conventions:
- For any finite group `G` in `Type`, we model the neutral Tannakian category
  `Rep_ℂ(G)` via finite-dimensional complex matrix representations `FinMatRep G`
  (`dim : ℕ`, `rep : G →* Matrix (Fin dim) (Fin dim) ℂ`).
- `IsEquiv`, `IsSubrep`, and `IsQuotrep` are defined using `ℂ`-linear
  bijections, injections, and surjections intertwining the `mulVec` actions.
  (Closure under subobjects implies repleteness, i.e., closure under
  isomorphism.)
- `IsTannakianSubcat C` records the full closure conditions mentioned in the
  comment together with the missing unit condition (`trivial G ∈ C`,
  equivalently containing a nonzero object given duals, tensors, and
  quotients): closed under subobjects, quotients, duals, binary direct sums,
  and binary tensor products.
- `toNormal C` sends `C` to the common kernel `{g : G | ∀ V ∈ C, V.rep g = 1}`
  (a normal subgroup of `G`), and `toSubcat N` sends a normal subgroup `N` to
  the full subcategory `{V | ∀ n ∈ N, V.rep n = 1}` of representations factoring
  through `G ⧸ N`.
- The theorem proves that `toSubcat` and `toNormal` are mutually inverse,
  order-reversing bijections between normal subgroups of `G` and Tannakian
  subcategories of `FinMatRep G`.

What is not stated: general pro-algebraic group schemes, fiber functors, or
the conjectural Tannakian category of motives (the statement proves the
finite-group neutral Tannakian case `Rep_ℂ(G)` unconditionally).

Credit: @yhay81
-/

namespace OMA.S_mo_385572

structure FinMatRep (G : Type) [Group G] where
  dim : ℕ
  rep : G →* Matrix (Fin dim) (Fin dim) ℂ

def IsSubrep {G : Type} [Group G] (U V : FinMatRep G) : Prop :=
  ∃ f : (Fin U.dim → ℂ) →ₗ[ℂ] (Fin V.dim → ℂ),
    Function.Injective f ∧ ∀ g v, f (Matrix.mulVec (U.rep g) v) = Matrix.mulVec (V.rep g) (f v)

def IsQuotrep {G : Type} [Group G] (Q V : FinMatRep G) : Prop :=
  ∃ f : (Fin V.dim → ℂ) →ₗ[ℂ] (Fin Q.dim → ℂ),
    Function.Surjective f ∧ ∀ g v, f (Matrix.mulVec (V.rep g) v) = Matrix.mulVec (Q.rep g) (f v)

def trivialRep (G : Type) [Group G] : FinMatRep G where
  dim := 1
  rep := 1

def dualRep {G : Type} [Group G] (V : FinMatRep G) : FinMatRep G where
  dim := V.dim
  rep :=
    { toFun := fun g => (V.rep g⁻¹).transpose
      map_one' := by simp
      map_mul' := fun g h => by
        rw [mul_inv_rev, map_mul, Matrix.transpose_mul] }

def directSumRep {G : Type} [Group G] (V W : FinMatRep G) : FinMatRep G where
  dim := V.dim + W.dim
  rep :=
    { toFun := fun g =>
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (V.rep g) 0 0 (W.rep g))
      map_one' := by
        simp [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
      map_mul' := fun g h => by
        rw [map_mul, map_mul, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
        have hfb :
            Matrix.fromBlocks (V.rep g * V.rep h) 0 0 (W.rep g * W.rep h) =
              Matrix.fromBlocks (V.rep g) 0 0 (W.rep g) *
                Matrix.fromBlocks (V.rep h) 0 0 (W.rep h) := by
          simp [Matrix.fromBlocks_multiply]
        rw [hfb, Matrix.submatrix_mul_equiv] }

def tensorRep {G : Type} [Group G] (V W : FinMatRep G) : FinMatRep G where
  dim := V.dim * W.dim
  rep :=
    { toFun := fun g =>
        Matrix.reindex finProdFinEquiv finProdFinEquiv
          (Matrix.kroneckerMap (· * ·) (V.rep g) (W.rep g))
      map_one' := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
          map_one, Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp
        · rw [if_neg h]
          have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
            fun he => h (finProdFinEquiv.symm.injective he)
          by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
          · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 :=
              fun he => hne (Prod.ext h1 he)
            rw [if_pos h1, if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
      map_mul' := fun g h => by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.kroneckerMap_apply, map_mul]
        rw [← Equiv.sum_comp finProdFinEquiv]
        simp only [Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type]
        calc
          (∑ a : Fin V.dim, V.rep g (finProdFinEquiv.symm i).1 a *
              V.rep h a (finProdFinEquiv.symm j).1) *
            (∑ b : Fin W.dim, W.rep g (finProdFinEquiv.symm i).2 b *
              W.rep h b (finProdFinEquiv.symm j).2)
              = ∑ a : Fin V.dim, ∑ b : Fin W.dim,
                  (V.rep g (finProdFinEquiv.symm i).1 a *
                    V.rep h a (finProdFinEquiv.symm j).1) *
                  (W.rep g (finProdFinEquiv.symm i).2 b *
                    W.rep h b (finProdFinEquiv.symm j).2) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
          _ = ∑ a : Fin V.dim, ∑ b : Fin W.dim,
                  (V.rep g (finProdFinEquiv.symm i).1 a *
                    W.rep g (finProdFinEquiv.symm i).2 b) *
                  (V.rep h a (finProdFinEquiv.symm j).1 *
                    W.rep h b (finProdFinEquiv.symm j).2) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                ring }

def IsTannakianSubcat {G : Type} [Group G] (C : Set (FinMatRep G)) : Prop :=
  trivialRep G ∈ C ∧
  (∀ U V, V ∈ C → IsSubrep U V → U ∈ C) ∧
  (∀ Q V, V ∈ C → IsQuotrep Q V → Q ∈ C) ∧
  (∀ V, V ∈ C → dualRep V ∈ C) ∧
  (∀ V W, V ∈ C → W ∈ C → directSumRep V W ∈ C) ∧
  (∀ V W, V ∈ C → W ∈ C → tensorRep V W ∈ C)

def toNormal {G : Type} [Group G] (C : Set (FinMatRep G)) : { N : Subgroup G // N.Normal } :=
  ⟨{ carrier := { g : G | ∀ V ∈ C, V.rep g = 1 }
     one_mem' := fun V _ => V.rep.map_one
     mul_mem' := fun {a b} ha hb V hV => by
       rw [map_mul, ha V hV, hb V hV, mul_one]
     inv_mem' := fun {a} ha V hV => by
       have hmul : V.rep a * V.rep a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
       rw [ha V hV, one_mul] at hmul
       exact hmul },
   { conj_mem := fun g hg h V hV => by
       rw [map_mul, map_mul, hg V hV, mul_one, ← map_mul, mul_inv_cancel, map_one] }⟩

def toSubcat {G : Type} [Group G] (N : { N : Subgroup G // N.Normal }) :
    { C : Set (FinMatRep G) // IsTannakianSubcat C } :=
  ⟨{ V : FinMatRep G | ∀ n ∈ N.1, V.rep n = 1 },
   ⟨fun _ _ => rfl,
    fun U V hV ⟨f, hf_inj, hf_eq⟩ n hn => by
      apply Matrix.ext_of_mulVec_single
      intro i
      apply hf_inj
      rw [hf_eq, hV n hn, Matrix.one_mulVec, Matrix.one_mulVec],
    fun Q V hV ⟨f, hf_surj, hf_eq⟩ n hn => by
      apply Matrix.ext_of_mulVec_single
      intro i
      obtain ⟨v, hv⟩ := hf_surj (Pi.single i 1)
      rw [← hv, ← hf_eq, hV n hn, Matrix.one_mulVec, Matrix.one_mulVec],
    fun V hV n hn => by
      change (V.rep n⁻¹).transpose = 1
      rw [hV n⁻¹ (N.1.inv_mem hn), Matrix.transpose_one],
    fun V W hV hW n hn => by
      change Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (V.rep n) 0 0 (W.rep n)) = 1
      rw [hV n hn, hW n hn, Matrix.fromBlocks_one, Matrix.reindex_apply,
        Matrix.submatrix_one_equiv],
    fun V W hV hW n hn => by
      change Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) (V.rep n) (W.rep n)) = 1
      rw [hV n hn, hW n hn]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h]
        have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
          fun he => h (finProdFinEquiv.symm.injective he)
        by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
        · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 :=
            fun he => hne (Prod.ext h1 he)
          rw [if_pos h1, if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]⟩⟩

theorem main : ∀ (G : Type) [Group G] [Fintype G], (∀ N : { N : Subgroup G // N.Normal }, toNormal (toSubcat N).1 = N) ∧ (∀ C : { C : Set (FinMatRep G) // IsTannakianSubcat C }, toSubcat (toNormal C.1) = C) ∧ (∀ N₁ N₂ : { N : Subgroup G // N.Normal }, N₁.1 ≤ N₂.1 ↔ (toSubcat N₂).1 ⊆ (toSubcat N₁).1) := by sorry

end OMA.S_mo_385572
