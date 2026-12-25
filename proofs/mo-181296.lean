import OMAStatements.S_mo_181296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181296.main := by
  constructor
  · intro k V _ _ _ _ pbar hne
    have hq := Submodule.finrank_quotient_add_finrank (Submodule.span k {pbar})
    rw [finrank_span_singleton hne] at hq
    exact hq
  · intro R _ p hp
    constructor
    · intro hdom
      have hpr : (Ideal.span {p}).IsPrime :=
        (Ideal.Quotient.isDomain_iff_prime (Ideal.span {p})).mp hdom
      exact (Ideal.span_singleton_prime hp).mp hpr
    · intro hprime
      have hpr : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp).mpr hprime
      exact (Ideal.Quotient.isDomain_iff_prime (Ideal.span {p})).mpr hpr
