import OMAStatements.S_mo_475632
import Mathlib

open OMA.S_mo_475632

theorem OMA.solution : type_of% @OMA.S_mo_475632.main := by
  intro A B C D _ _ _ _ m n o d e f g r h k l hgd hcomp1 hcomp2
  constructor
  · intro x y
    change g (f (m x y)) - o (g (f x)) (g (f y)) = e (g (h x y) + k (f x) (f y))
    have h1 : g (f (m x y)) - g (n (f x) (f y)) = e (g (h x y)) := by
      rw [← map_sub, hcomp1 x y, hgd]
    have h2 : g (n (f x) (f y)) - o (g (f x)) (g (f y)) = e (k (f x) (f y)) := hcomp2 (f x) (f y)
    rw [map_add, ← h1, ← h2]
    abel
  · funext x y
    change r (g (h x y) + k (f x) (f y)) + l (g (f x)) (g (f y)) =
      r (g (h x y)) + (r (k (f x) (f y)) + l (g (f x)) (g (f y)))
    rw [map_add, add_assoc]
