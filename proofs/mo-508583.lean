import OMAStatements.S_mo_508583

theorem OMA.solution : type_of% @OMA.S_mo_508583.main := by
  intro L _ _
  let S : CommSemiring L :=
    { add := (· ⊔ ·)
      add_assoc := sup_assoc
      zero := ⊥
      zero_add := fun a => sup_of_le_right bot_le
      add_zero := fun a => sup_of_le_left bot_le
      nsmul := fun n a => if n = 0 then ⊥ else a
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun n a => by
        cases n with
        | zero => exact (sup_of_le_right bot_le).symm
        | succ _ => exact (sup_idem a).symm
      add_comm := sup_comm
      mul := (· ⊓ ·)
      mul_assoc := inf_assoc
      one := ⊤
      one_mul := fun a => inf_of_le_right le_top
      mul_one := fun a => inf_of_le_left le_top
      zero_mul := fun a => inf_of_le_left bot_le
      mul_zero := fun a => inf_of_le_right bot_le
      left_distrib := inf_sup_left
      right_distrib := inf_sup_right
      mul_comm := inf_comm }
  exact ⟨S, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, sup_idem, inf_idem⟩
