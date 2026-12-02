import OMAStatements.S_mo_441200

/-!
Proof: realise so_6 as skew-symmetric matrices with basis L a b = E_ab - E_ba indexed by
oriented edges of K_6; the 20 triples are the 20 triangles, with orientations chosen so that
each triangle is a cyclic so_3 triple, and disjoint edges commute.
-/

namespace OMA.P_mo_441200

open Matrix

def L (a b : Fin 6) : Matrix (Fin 6) (Fin 6) ℂ := single a b 1 - single b a 1

def ea : ℕ → Fin 6
  | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 1 | 5 => 3 | 6 => 4 | 7 => 4 | 8 => 0
  | 9 => 1 | 10 => 4 | 11 => 2 | 12 => 2 | 13 => 4 | 14 => 3 | 15 => 3 | _ => 0

def eb : ℕ → Fin 6
  | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 3 | 5 => 0 | 6 => 0 | 7 => 1 | 8 => 5
  | 9 => 5 | 10 => 2 | 11 => 5 | 12 => 3 | 13 => 5 | 14 => 4 | 15 => 5 | _ => 0

def x (i : ℕ) : Matrix (Fin 6) (Fin 6) ℂ := L (ea i) (eb i)

lemma ss (a b c d : Fin 6) :
    single a b (1 : ℂ) * single c d 1 = if b = c then single a d 1 else 0 := by
  split_ifs with h
  · subst h; simp [single_mul_single_same]
  · simp [h]

lemma brk (a b c d : Fin 6) : L a b * L c d - L c d * L a b =
    ((if b = c then single a d 1 else 0) - (if b = d then single a c 1 else 0)
      - (if a = c then single b d 1 else 0) + (if a = d then single b c 1 else 0))
    - ((if d = a then single c b 1 else 0) - (if d = b then single c a 1 else 0)
      - (if c = a then single d b 1 else 0) + (if c = b then single d a 1 else 0)) := by
  simp only [L, sub_mul, mul_sub, ss]
  abel

def res (a b c d : Fin 6) : Fin 6 × Fin 6 :=
  if b = c then (a, d) else if a = c then (d, b) else if b = d then (c, a) else (b, c)

lemma shared (a b c d : Fin 6) (h1 : a ≠ b) (h2 : c ≠ d) (h3 : ¬(a = c ∧ b = d))
    (h4 : ¬(a = d ∧ b = c)) (h5 : b = c ∨ a = c ∨ b = d ∨ a = d) :
    L a b * L c d - L c d * L a b = L (res a b c d).1 (res a b c d).2 := by
  rw [brk]
  rcases h5 with rfl | rfl | rfl | rfl
  · have e1 : a ≠ d := fun h => h4 ⟨h, rfl⟩
    simp [res, L, h1, h2, h1.symm, h2.symm, e1, e1.symm]
  · have e1 : b ≠ d := fun h => h3 ⟨rfl, h⟩
    simp [res, L, h1, h2, h1.symm, h2.symm, e1, e1.symm]
    all_goals abel
  · have e1 : a ≠ c := fun h => h3 ⟨h, rfl⟩
    simp [res, L, h1, h2, h1.symm, h2.symm, e1, e1.symm]
    all_goals abel
  · have e1 : b ≠ c := fun h => h4 ⟨rfl, h⟩
    simp [res, L, h1, h2, h1.symm, h2.symm, e1, e1.symm]

def Qb (i j k : ℕ) : Bool :=
  decide (ea i ≠ eb i ∧ ea j ≠ eb j ∧ ¬(ea i = ea j ∧ eb i = eb j) ∧
    ¬(ea i = eb j ∧ eb i = ea j) ∧
    (eb i = ea j ∨ ea i = ea j ∨ eb i = eb j ∨ ea i = eb j) ∧
    res (ea i) (eb i) (ea j) (eb j) = (ea k, eb k))

lemma of_Qb (i j k : ℕ) (h : Qb i j k = true) : x i * x j - x j * x i = x k := by
  simp only [Qb, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [x, x, x, shared _ _ _ _ h1 h2 h3 h4 h5, h6]

def Db (i j : ℕ) : Bool :=
  decide (ea i ≠ ea j ∧ ea i ≠ eb j ∧ eb i ≠ ea j ∧ eb i ≠ eb j)

lemma of_Db (i j : ℕ) (h : Db i j = true) : x i * x j - x j * x i = 0 := by
  simp only [Db, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [x, x, brk]
  simp [h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm]

def Tb (i j : ℕ) : Bool :=
  OMA.S_mo_441200.triples.any fun t =>
    decide ((i = t.1 ∨ i = t.2.1 ∨ i = t.2.2) ∧ (j = t.1 ∨ j = t.2.1 ∨ j = t.2.2))

lemma of_Tb (i j : ℕ) (h : Tb i j = true) : OMA.S_mo_441200.together i j := by
  simp only [Tb, List.any_eq_true, decide_eq_true_eq] at h
  exact h

lemma tr (a b : Fin 6) : (L a b).transpose = -L a b := by
  simp [L, transpose_sub, transpose_single]

lemma Lentry (a b r c : Fin 6) :
    L a b r c = (if a = r ∧ b = c then 1 else 0) - (if b = r ∧ a = c then 1 else 0) := by
  simp [L, single_apply]

lemma hval : ∀ i j : Fin 15,
    ((ea (j.val + 1) = ea (i.val + 1) ∧ eb (j.val + 1) = eb (i.val + 1)) ↔ j = i) ∧
    ¬(eb (j.val + 1) = ea (i.val + 1) ∧ ea (j.val + 1) = eb (i.val + 1)) := by
  decide

lemma triples_ok : ∀ t ∈ OMA.S_mo_441200.triples,
    Qb t.1 t.2.1 t.2.2 = true ∧ Qb t.2.1 t.2.2 t.1 = true ∧ Qb t.2.2 t.1 t.2.1 = true := by
  decide

lemma pairs_ok : ∀ i < 16, ∀ j < 16, Tb i j = true ∨ Db i j = true ∨ i = 0 ∨ j = 0 := by
  decide

lemma key : ∃ x : ℕ → Matrix (Fin 6) (Fin 6) ℂ,
    (∀ i ∈ Finset.Icc 1 15, (x i).transpose = -(x i)) ∧
    LinearIndependent ℂ (fun i : Fin 15 => x (i.val + 1)) ∧
    (∀ t ∈ OMA.S_mo_441200.triples,
      x t.1 * x t.2.1 - x t.2.1 * x t.1 = x t.2.2 ∧
      x t.2.1 * x t.2.2 - x t.2.2 * x t.2.1 = x t.1 ∧
      x t.2.2 * x t.1 - x t.1 * x t.2.2 = x t.2.1) ∧
    (∀ i ∈ Finset.Icc 1 15, ∀ j ∈ Finset.Icc 1 15, ¬ OMA.S_mo_441200.together i j →
      x i * x j - x j * x i = 0) := by
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro i _; exact tr _ _
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congr_fun (congr_fun hg (ea (i.val + 1))) (eb (i.val + 1))
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, x, Lentry] at this
    have e : ∀ j : Fin 15, g j • ((if ea (j.val + 1) = ea (i.val + 1) ∧
        eb (j.val + 1) = eb (i.val + 1) then (1 : ℂ) else 0) -
        (if eb (j.val + 1) = ea (i.val + 1) ∧ ea (j.val + 1) = eb (i.val + 1) then 1 else 0))
        = if j = i then g j else 0 := by
      intro j
      rw [if_neg (hval i j).2]
      by_cases hj : j = i
      · rw [if_pos ((hval i j).1.2 hj), if_pos hj]; simp
      · rw [if_neg (fun h => hj ((hval i j).1.1 h)), if_neg hj]; simp
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := triples_ok t ht
    exact ⟨of_Qb _ _ _ h1, of_Qb _ _ _ h2, of_Qb _ _ _ h3⟩
  · intro i hi j hj h
    simp only [Finset.mem_Icc] at hi hj
    rcases pairs_ok i (by omega) j (by omega) with h' | h' | h' | h'
    · exact absurd (of_Tb _ _ h') h
    · exact of_Db _ _ h'
    · omega
    · omega

end OMA.P_mo_441200

theorem OMA.solution : type_of% @OMA.S_mo_441200.main := OMA.P_mo_441200.key
