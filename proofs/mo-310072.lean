import OMAStatements.S_mo_310072
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

theorem OMA.solution : type_of% @OMA.S_mo_310072.main := by
  intro V _ _ G _ g b hgb hdeg h3 h1
  let s3 : Finset V := Finset.univ.filter (fun v : V => G.degree v = 3)
  let s1 : Finset V := Finset.univ.filter (fun v : V => G.degree v = 1)
  have hdisj : Disjoint s3 s1 := by
    rw [Finset.disjoint_left]
    intro v hv3 hv1
    simp only [s3, s1, Finset.mem_filter, Finset.mem_univ, true_and] at hv3 hv1
    omega
  have hunion : s3 ∪ s1 = Finset.univ := by
    ext v
    simp only [s3, s1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hdeg v
  have hV : Fintype.card V = 2 * g + 2 * b - 2 := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at hc
    have hs3 : s3.card = 2 * g + b - 2 := h3
    have hs1 : s1.card = b := h1
    omega
  have hsum : ∑ v : V, G.degree v = 3 * (2 * g + b - 2) + b := by
    rw [← hunion, Finset.sum_union hdisj]
    have hsum3 : ∑ v ∈ s3, G.degree v = 3 * s3.card := by
      calc ∑ v ∈ s3, G.degree v = ∑ _ ∈ s3, 3 :=
            Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = s3.card * 3 := by simp
        _ = 3 * s3.card := mul_comm _ _
    have hsum1 : ∑ v ∈ s1, G.degree v = s1.card := by
      calc ∑ v ∈ s1, G.degree v = ∑ _ ∈ s1, 1 :=
            Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = s1.card := by simp
    rw [hsum3, hsum1, h3, h1]
  have hhandshake : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hE : G.edgeFinset.card = 3 * g + 2 * b - 3 := by
    omega
  exact ⟨hV, hE, by omega⟩
