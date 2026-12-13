import OMAStatements.S_mo_420651
import Mathlib.Tactic.FinCases

open OMA.S_mo_420651 Matrix

private lemma cornerEmbed_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    cornerEmbed (A * B) = cornerEmbed A * cornerEmbed B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

private lemma cornerEmbed_one : cornerEmbed 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerEmbed]

private lemma cornerEmbed_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (cornerEmbed A)ᴴ = cornerEmbed Aᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerEmbed, Matrix.conjTranspose_apply]

theorem OMA.solution : type_of% @OMA.S_mo_420651.main := by
  constructor
  · let φ : Matrix.unitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin 3) ℂ :=
      { toFun := fun U =>
          ⟨cornerEmbed U.1, by
            rw [Matrix.mem_unitaryGroup_iff']
            change (cornerEmbed U.1)ᴴ * cornerEmbed U.1 = 1
            rw [cornerEmbed_conjTranspose, ← cornerEmbed_mul]
            have hU : U.1ᴴ * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
            rw [hU, cornerEmbed_one]⟩
        map_one' := by
          apply Subtype.ext
          exact cornerEmbed_one
        map_mul' := fun U V => by
          apply Subtype.ext
          exact cornerEmbed_mul U.1 V.1 }
    refine ⟨φ, fun _ => rfl, ?_⟩
    intro U V hUV
    have hmat : cornerEmbed U.1 = cornerEmbed V.1 := congrArg Subtype.val hUV
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [cornerEmbed] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) hmat
    · simpa [cornerEmbed] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 2) hmat
    · simpa [cornerEmbed] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 2 0) hmat
    · simpa [cornerEmbed] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 2 2) hmat
  · intro H V W _ _ _ _ _ ρV ρW hirr T hT0 hequiv
    have hinv : ∀ h : H, ∀ w ∈ LinearMap.range T, ρW h w ∈ LinearMap.range T := by
      rintro h _ ⟨v, rfl⟩
      exact ⟨ρV h v, hequiv h v⟩
    rcases hirr (LinearMap.range T) hinv with hbot | htop
    · exfalso
      apply hT0
      ext v
      have hv : T v ∈ (⊥ : Submodule ℂ W) := hbot ▸ ⟨v, rfl⟩
      exact (Submodule.mem_bot ℂ).mp hv
    · intro w
      have hw : w ∈ LinearMap.range T := htop.symm ▸ Submodule.mem_top
      exact hw
