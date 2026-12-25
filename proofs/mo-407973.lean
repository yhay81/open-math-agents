import OMAStatements.S_mo_407973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407973.main := by
  intro A _ s d a hss hds hder hdd hsa hMC x
  have h1 : d (d x + a * x - s x * a) =
      d a * x + s a * d x - (d (s x) * a + s (s x) * d a) := by
    rw [map_sub, map_add, hdd, zero_add, hder, hder]
  have h2 : d (s x) = -s (d x) := hds x
  have h3 : s (s x) = x := hss x
  have h4 : s (d x + a * x - s x * a) = s (d x) + s a * s x - s (s x) * s a := by
    rw [map_sub, map_add, map_mul, map_mul]
  rw [h1, h2, h3, h4, h3, hsa]
  have hda : d a = -(a * a) := eq_neg_of_add_eq_zero_left hMC
  rw [hda]
  noncomm_ring
