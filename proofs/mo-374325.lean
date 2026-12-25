import OMAStatements.S_mo_374325
import Mathlib

open OMA.S_mo_374325

theorem OMA.solution : type_of% @OMA.S_mo_374325.main := by
  intro G R _ _ _ _ _ _ ρ T h2 hlim
  have htr_one : ∀ n : ℕ, ((ρ n 1 : Matrix (Fin 2) (Fin 2) R)).trace = 2 := by
    intro n
    rw [map_one]
    simp [Matrix.trace]
  have htr_comm : ∀ (n : ℕ) (g h : G),
      ((ρ n (g * h) : Matrix (Fin 2) (Fin 2) R)).trace =
        ((ρ n (h * g) : Matrix (Fin 2) (Fin 2) R)).trace := by
    intro n g h
    simp only [map_mul, Units.val_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hch : ∀ (A B C : Matrix (Fin 2) (Fin 2) R),
      A.trace * B.trace * C.trace - A.trace * (B * C).trace - B.trace * (A * C).trace -
        C.trace * (A * B).trace + (A * B * C).trace + (A * C * B).trace = 0 := by
    intro A B C
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hdet_tr : ∀ A : Matrix (Fin 2) (Fin 2) R,
      A.det = (A.trace ^ 2 - (A * A).trace) / 2 := by
    intro A
    simp only [Matrix.det_fin_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [h2]
    ring
  have hT1 : T 1 = 2 :=
    tendsto_nhds_unique (hlim 1) (by simpa [htr_one] using tendsto_const_nhds (x := (2 : R)))
  have hTcomm : ∀ g h : G, T (g * h) = T (h * g) := fun g h =>
    tendsto_nhds_unique (hlim (g * h)) ((hlim (h * g)).congr fun n => (htr_comm n g h).symm)
  have hTch : ∀ g h k : G, T g * T h * T k - T g * T (h * k) - T h * T (g * k) - T k * T (g * h) +
      T (g * h * k) + T (g * k * h) = 0 := by
    intro g h k
    have hL := (((((hlim g).mul (hlim h)).mul (hlim k)).sub ((hlim g).mul (hlim (h * k)))).sub
      ((hlim h).mul (hlim (g * k)))).sub ((hlim k).mul (hlim (g * h)))
      |>.add (hlim (g * h * k)) |>.add (hlim (g * k * h))
    have hzero : ∀ n : ℕ,
        ((ρ n g : Matrix (Fin 2) (Fin 2) R)).trace * ((ρ n h : Matrix (Fin 2) (Fin 2) R)).trace *
          ((ρ n k : Matrix (Fin 2) (Fin 2) R)).trace -
        ((ρ n g : Matrix (Fin 2) (Fin 2) R)).trace * ((ρ n (h * k) : Matrix (Fin 2) (Fin 2) R)).trace -
        ((ρ n h : Matrix (Fin 2) (Fin 2) R)).trace * ((ρ n (g * k) : Matrix (Fin 2) (Fin 2) R)).trace -
        ((ρ n k : Matrix (Fin 2) (Fin 2) R)).trace * ((ρ n (g * h) : Matrix (Fin 2) (Fin 2) R)).trace +
        ((ρ n (g * h * k) : Matrix (Fin 2) (Fin 2) R)).trace +
        ((ρ n (g * k * h) : Matrix (Fin 2) (Fin 2) R)).trace = 0 := fun n => by
      simpa [map_mul, Units.val_mul] using hch (ρ n g) (ρ n h) (ρ n k)
    exact tendsto_nhds_unique (hL.congr hzero) tendsto_const_nhds
  have hdet_lim : ∀ g : G, Filter.Tendsto (fun n => ((ρ n g : Matrix (Fin 2) (Fin 2) R)).det)
      Filter.atTop (nhds (detOf T g)) := by
    intro g
    have h := (((hlim g).pow 2).sub (hlim (g * g))).div_const (2 : R)
    refine h.congr fun n => ?_
    simpa [map_mul, Units.val_mul] using (hdet_tr (ρ n g)).symm
  refine ⟨⟨hT1, hTcomm, hTch⟩, hdet_lim, ?_, ?_, ?_⟩
  · have h1 : ∀ n : ℕ, ((ρ n 1 : Matrix (Fin 2) (Fin 2) R)).det = 1 := fun n => by
      rw [map_one]; simp
    exact tendsto_nhds_unique (hdet_lim 1) (by simpa [h1] using tendsto_const_nhds (x := (1 : R)))
  · intro g h
    have hmul : ∀ n : ℕ, ((ρ n (g * h) : Matrix (Fin 2) (Fin 2) R)).det =
        ((ρ n g : Matrix (Fin 2) (Fin 2) R)).det * ((ρ n h : Matrix (Fin 2) (Fin 2) R)).det :=
      fun n => by rw [map_mul, Units.val_mul, Matrix.det_mul]
    exact tendsto_nhds_unique (hdet_lim (g * h))
      (by simpa [hmul] using (hdet_lim g).mul (hdet_lim h))
  · intro hcont hunif
    refine hunif.continuous (Filter.Eventually.of_forall fun n => ?_).frequently
    have hval : Continuous (fun g : G => (ρ n g : Matrix (Fin 2) (Fin 2) R)) :=
      Units.continuous_val.comp (hcont n)
    have htr : Continuous (fun M : Matrix (Fin 2) (Fin 2) R => M.trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      have h00 : Continuous fun M : Matrix (Fin 2) (Fin 2) R => M 0 0 :=
        (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
      have h11 : Continuous fun M : Matrix (Fin 2) (Fin 2) R => M 1 1 :=
        (continuous_apply (1 : Fin 2)).comp (continuous_apply (1 : Fin 2))
      exact h00.add h11
    exact htr.comp hval
