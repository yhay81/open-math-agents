import CyclicFiberPowers
import Mathlib

/-! A finite exponential-moment bound for independent, bounded test
values and an arbitrary nonnegative alteration cost. -/
namespace Erdos142FlatSampling
open Finset
open scoped BigOperators Classical
variable {I Ω J : Type*} [Fintype I] [Fintype Ω] [Nonempty Ω] [Fintype J]

theorem coordinate (f : Ω→ℝ) (mean : (𝔼 v : Ω, f v)=0) (bound : ∀ v, abs (f v)  ≤  1)
    {scale : ℝ} (hl : 0 ≤ scale) (hu : scale ≤ 1) :
    (𝔼 v : Ω,  Real.exp (scale*f v)) ≤ Real.exp (scale^2) := by
  have one (v:Ω) : Real.exp (scale*f v) ≤ 1+scale*f v+scale^2 := by
    have b : abs (scale*f v)  ≤  scale := by
      rw [abs_mul,abs_of_nonneg hl]
      simpa using mul_le_mul_of_nonneg_left (bound v) hl
    have small := Real.abs_exp_sub_one_sub_id_le (b.trans hu)
    have sq : (scale*f v)^2 ≤ scale^2 :=
      (sq_le_sq.mpr (by simpa [abs_of_nonneg hl] using b))
    linarith [(abs_le.mp small).2]
  calc
    _  ≤  𝔼 v : Ω,  (1+scale*f v+scale^2) := expect_le_expect fun v _ => one v
    _ = 1+scale^2 := by simp [Finset.expect_add_distrib,←Finset.mul_expect,mean]
    _  ≤  _ := by linarith [Real.add_one_le_exp (scale^2)]

theorem laplace (f : I→Ω→ℝ) (mean : ∀ i, (𝔼 v : Ω, f i v)=0)
    (bound : ∀ i v, abs (f i v)  ≤  1) {scale : ℝ} (hl : 0 ≤ scale) (hu : scale ≤ 1) :
    (𝔼 u : I→Ω,  Real.exp (scale*∑ i,f i (u i))) ≤ Real.exp (Fintype.card I*scale^2) := by
  calc
    _ = ∏ i:I, 𝔼 v : Ω,  Real.exp (scale*f i v) := by
      simp only [Finset.mul_sum,Real.exp_sum]
      exact Erdos142FiberSampling.independent_product (fun (i:I) (v:Ω) => Real.exp (scale*f i v))
    _  ≤  ∏ _i:I, Real.exp (scale^2) := Finset.prod_le_prod (fun _ _ => expect_nonneg
        (fun _ _ => (Real.exp_pos _).le)) (fun i _ => coordinate (f i) (mean i) (bound i) hl hu)
    _ = _ := by simp [Real.exp_nat_mul]

/-- Each signed test is one member of J. Tests may be dependent on each
other, and the alteration cost may depend on the full assignment. -/
theorem simultaneous (f : J→I→Ω→ℝ) (mean : ∀ j i, (𝔼 v : Ω, f j i v)=0)
    (bound : ∀ j i v, abs (f j i v)  ≤  1) (penalty : (I→Ω)→ℝ) (pos : ∀ u, 0 ≤ penalty u)
    {scale D : ℝ} (hl : 0<scale) (hu : scale ≤ 1)
    (budget : (𝔼 u : I→Ω,  penalty u)+Fintype.card J*Real.exp (Fintype.card I*scale^2-scale*D)<1) :
    ∃ u:I→Ω, penalty u<1 ∧ ∀ j, ∑ i,f j i (u i)<D := by
  classical
  let W (j:J) (u:I→Ω) := Real.exp (-scale*D) * Real.exp (scale*∑ i,f j i (u i))
  have ew (j:J) : (𝔼 u : I→Ω,  W j u) ≤ Real.exp (Fintype.card I*scale^2-scale*D) := by
    dsimp [W]
    rw [←Finset.mul_expect]
    calc
      _  ≤  Real.exp (-scale*D) * Real.exp (Fintype.card I*scale^2) :=
        mul_le_mul_of_nonneg_left (laplace (f j) (mean j) (bound j) hl.le hu) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have eall : (𝔼 u : I→Ω,  (penalty u+∑ j,W j u))<1 := by
    rw [expect_add_distrib,expect_sum_comm]
    apply lt_of_le_of_lt _ budget
    apply add_le_add_right
    simpa using (sum_le_sum (fun j (_ : j∈(univ : Finset J)) => ew j))
  obtain ⟨u,_,h⟩ := exists_lt_of_expect_lt univ_nonempty eall
  have nonneg (j:J) : 0 ≤ W j u := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  refine ⟨u,by linarith [sum_nonneg fun j (_ : j∈(univ : Finset J)) => nonneg j],?_⟩
  intro j
  have single := single_le_sum (fun j (_ : j∈(univ : Finset J)) => nonneg j) (mem_univ j)
  have b : W j u<Real.exp 0 := by rw [Real.exp_zero]; linarith [pos u]
  have e : -scale*D+scale*(∑ i, f j i (u i))<0 := by
    apply Real.exp_lt_exp.mp
    simpa [W,Real.exp_add] using b
  nlinarith

end Erdos142FlatSampling
#print axioms Erdos142FlatSampling.simultaneous
