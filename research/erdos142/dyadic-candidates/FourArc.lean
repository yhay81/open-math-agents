import Mathlib

/-! Curvature of four consecutive circle points in two arcs, in period-nine coordinates. -/

namespace Erdos142FourArc

def cell (b : Bool) (x : ℝ) : Prop := if b then 4<x ∧ x<7 else 0<x ∧ x<2

def energy (b : Bool) (x : ℝ) : ℝ :=
  if b then (2*x-9)^2-405 else (2*x)^2

set_option maxHeartbeats 6500000 in
/-- The wraps and the four arc memberships have only five possibilities. -/
theorem words {a d : ℝ} (_hd : 0 < d) (hmax : 2*d < 9)
    (b₀ b₁ b₂ b₃ : Bool) (i j k : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 2)
    (h₀ : cell b₀ a) (h₁ : cell b₁ (a+d-9*i))
    (h₂ : cell b₂ (a+2*d-9*j)) (h₃ : cell b₃ (a+3*d-9*k)) :
    (b₀=false ∧ b₁=false ∧ b₂=false ∧ b₃=false ∧ i=0 ∧ j=0 ∧ k=0) ∨
    (b₀=true ∧ b₁=true ∧ b₂=true ∧ b₃=true ∧ i=0 ∧ j=0 ∧ k=0) ∨
    (b₀=false ∧ b₁=true ∧ b₂=false ∧ b₃=true ∧ i=0 ∧ j=1 ∧ k=1) ∨
    (b₀=true ∧ b₁=false ∧ b₂=true ∧ b₃=false ∧ i=1 ∧ j=1 ∧ k=2) ∨
    (b₀=false ∧ b₁=true ∧ b₂=true ∧ b₃=false ∧ i=0 ∧ j=0 ∧ k=1) := by
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    norm_num [cell] at h₀ h₁ h₂ h₃ ⊢ <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,_hd,hmax]

theorem curvature {a d : ℝ} (hd : 0 < d) (hmax : 2*d < 9)
    (b₀ b₁ b₂ b₃ : Bool) (i j k : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 2)
    (h₀ : cell b₀ a) (h₁ : cell b₁ (a+d-9*i))
    (h₂ : cell b₂ (a+2*d-9*j)) (h₃ : cell b₃ (a+3*d-9*k)) :
    4 * min ((2*d)^2) ((2*d-9)^2) ≤ energy b₀ a + energy b₃ (a+3*d-9*k) -
      energy b₁ (a+d-9*i) - energy b₂ (a+2*d-9*j) := by
  have w := words hd hmax b₀ b₁ b₂ b₃ i j k hi hj hk h₀ h₁ h₂ h₃
  rcases w with v|v|v|v|v <;> rcases v with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;>
    norm_num [energy] <;>
    first | nlinarith only [min_le_left ((2*d)^2) ((2*d-9)^2),hmax] |
            nlinarith only [min_le_right ((2*d)^2) ((2*d-9)^2),hmax]

end Erdos142FourArc
#print axioms Erdos142FourArc.curvature
