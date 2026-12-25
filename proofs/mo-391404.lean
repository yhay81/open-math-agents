import OMAStatements.S_mo_391404
import Mathlib

open EuclideanGeometry

theorem OMA.solution : type_of% @OMA.S_mo_391404.main := by
  have hkey : ∀ P Q R S : EuclideanSpace ℝ (Fin 2),
      dist P Q * dist S P * Real.sin (∠ S P Q / 2) ^ 2 +
        dist Q R * dist R S * Real.cos (∠ Q R S / 2) ^ 2 =
      ((dist P Q + dist Q R + dist R S + dist S P) / 2 - dist P Q) *
        ((dist P Q + dist Q R + dist R S + dist S P) / 2 - dist S P) := by
    intro P Q R S
    have hsin : Real.sin (∠ S P Q / 2) ^ 2 = (1 - Real.cos (∠ S P Q)) / 2 := by
      have := Real.cos_two_mul (∠ S P Q / 2)
      rw [show 2 * (∠ S P Q / 2) = ∠ S P Q by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (∠ S P Q / 2)
      linarith
    have hcos : Real.cos (∠ Q R S / 2) ^ 2 = (1 + Real.cos (∠ Q R S)) / 2 := by
      have := Real.cos_two_mul (∠ Q R S / 2)
      rw [show 2 * (∠ Q R S / 2) = ∠ Q R S by ring] at this
      linarith
    have hlaw1 : dist S Q * dist S Q =
        dist S P * dist S P + dist Q P * dist Q P - 2 * dist S P * dist Q P * Real.cos (∠ S P Q) :=
      dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle S P Q
    have hlaw2 : dist Q S * dist Q S =
        dist Q R * dist Q R + dist S R * dist S R - 2 * dist Q R * dist S R * Real.cos (∠ Q R S) :=
      dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle Q R S
    rw [dist_comm Q P] at hlaw1
    rw [dist_comm S R] at hlaw2
    rw [dist_comm S Q] at hlaw1
    rw [hsin, hcos]
    linarith
  intro A B C D
  refine ⟨hkey A B C D, ?_⟩
  have h := hkey C D A B
  rw [dist_comm C D, dist_comm D A, dist_comm A B, dist_comm B C, angle_comm B C D, angle_comm D A B] at h
  rw [dist_comm C D, dist_comm B C, dist_comm A B, dist_comm D A, angle_comm B C D, angle_comm D A B]
  linarith
