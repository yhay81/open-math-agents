import OMAStatements.S_mo_231781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231781.main := by
  refine ⟨?_, ?_⟩
  · rintro T U V shT shU tensor h s hs ⟨t, ht⟩ hinj
    exact ht (hinj (show tensor (shT t) s = tensor t s by rw [h, hs]))
  · intro T _ sh t ht
    refine strictMono_int_of_lt_succ fun n => ?_
    show (sh ^ n) t < (sh ^ (n + 1)) t
    rw [zpow_add_one, RelIso.mul_apply]
    exact (sh ^ n).strictMono ht
