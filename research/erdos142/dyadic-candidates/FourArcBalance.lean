import Mathlib
/-! The differential obstruction of a balanced family of four-term progressions. -/

namespace Erdos142FourBalance
open Finset
/-- A balanced family has zero total signed evaluation on every site function.
When a nonnegative signed energy vanishes on all its rows, differentiating with
respect to the base and step gives the two relations below. All derivatives
on each row then coincide. -/
theorem derivative_collapse {R V : Type*} [Fintype R]
    (p₀ p₁ p₂ p₃ : R → V) (g : V → ℝ)
    (balance : ∀ f : V → ℝ,
      ∑ i, (f (p₀ i)+f (p₃ i)-f (p₁ i)-f (p₂ i))=0)
    (base : ∀ i, g (p₀ i)+g (p₃ i)-g (p₁ i)-g (p₂ i)=0)
    (step : ∀ i, 3*g (p₃ i)-g (p₁ i)-2*g (p₂ i)=0) :
    ∀ i, g (p₀ i)=g (p₁ i) ∧ g (p₁ i)=g (p₂ i) ∧ g (p₂ i)=g (p₃ i) := by
  classical
  have row (i) : -9*(g (p₀ i)^2+g (p₃ i)^2-g (p₁ i)^2-g (p₂ i)^2) =
      4*(g (p₁ i)-g (p₂ i))^2 := by
    have h₀ : g (p₀ i)=(2*g (p₁ i)+g (p₂ i))/3 := by linarith [base i,step i]
    have h₃ : g (p₃ i)=(g (p₁ i)+2*g (p₂ i))/3 := by linarith [step i]
    rw [h₀,h₃]
    ring
  have zero : ∑ i, 4*(g (p₁ i)-g (p₂ i))^2=0 := by
    simp_rw [←row]
    rw [←mul_sum,balance (fun x => g x^2),mul_zero]
  intro i
  have hterm := single_le_sum (s:=univ) (f:=fun j => 4*(g (p₁ j)-g (p₂ j))^2)
    (fun j _ => by positivity) (mem_univ i)
  rw [zero] at hterm
  have h : g (p₁ i)=g (p₂ i) := by nlinarith [sq_nonneg (g (p₁ i)-g (p₂ i))]
  exact ⟨by linarith [base i,step i],h,by linarith [step i]⟩

end Erdos142FourBalance
#print axioms Erdos142FourBalance.derivative_collapse
