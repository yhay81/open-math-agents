import PrimeFiber
import CyclicFiberPowers

/-! The second finite stage at the original interval density. -/
namespace Erdos142PopularScale
open Erdos142 Erdos142FiberCRT Erdos142DigitPower Erdos142PrimeFiber

/-- Round a desired sample count up to a digit power, losing at most one base. -/
theorem power_cover {R X : ℝ} (hR : 1<R) (hX : 1≤X) :
    ∃ t : ℕ, X≤R^t ∧ R^t≤R*X := by
  have existsT : ∃ t : ℕ, X≤R^t :=
    ((tendsto_pow_atTop_atTop_of_one_lt hR).eventually_ge_atTop X).exists
  let t := Nat.find existsT
  refine ⟨t,Nat.find_spec existsT,?_⟩
  cases ht : t with
  | zero =>
    simp only [pow_zero]
    exact hX.trans (le_mul_of_one_le_left (by linarith) hR.le)
  | succ j =>
    have he : j < Nat.find existsT := by change j<t; omega
    have bound : R^j < X := lt_of_not_ge (Nat.find_min existsT he)
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left bound.le (by linarith)

/-- If the base modulus is at most R^(1+η), the fraction of label
representations remaining after t digits loses at most (R X)^η. -/
theorem digit_loss {B R X η : ℝ} (hB : 0<B) (hr : 1<R) (hX : 1≤X)
    (heta : 0<η) (base : Real.log B≤(1+η)*Real.log R) :
    ∃ t : ℕ, X≤R^t ∧ R^t≤R*X ∧
      B^t≤(R*X)^(1+η) ∧ B^t≤R^t*(R*X)^η := by
  obtain ⟨t,lo,hi⟩ := power_cover hr hX
  have hr0 : 0<R := by linarith
  have hbr : B≤R^(1+η) := by
    rw [Real.rpow_def_of_pos hr0,←Real.log_le_iff_le_exp hB]
    linarith
  have pb : B^t≤(R^t:ℝ)^(1+η) := by
    have h := pow_le_pow_left₀ hB.le hbr t
    simpa only [←Real.rpow_natCast,←Real.rpow_mul hr0.le,mul_comm (1+η) (t:ℝ)] using h
  have pbr : (R^t:ℝ)^(1+η)=R^t*(R^t:ℝ)^η := by
    rw [Real.rpow_add (by positivity),Real.rpow_one]
  refine ⟨t,lo,hi,pb.trans (Real.rpow_le_rpow (by positivity) hi (by positivity)),?_⟩
  rw [pbr] at pb
  exact pb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hi heta.le) (by positivity))

/-- From explicit scale and digit inequalities to a cyclic anchor retaining
the actual interval extremal density. -/
theorem cyclic_at_interval {n K b R t : ℕ} [NeZero b]
    (T : Finset (ZMod b)) (hT : free 4 T) (rich : ∀ e, R≤(starts T T e).card)
    (hK : 0<K) (hn : 4*K*b^t*max (b^t) 32≤n) (_hn₁ : 1<n)
    (hsmall : 512*Real.log (n:ℝ) < ((R^t:ℕ):ℝ)*((r 4 n:ℝ)/n))
    :
    ∃ M : ℕ, ∃ U : Finset (ZMod M), 0<M ∧ 2*K*M≤n ∧ n≤16*K*M ∧
      free 4 U ∧ ∀ h, ((R^t:ℕ):ℝ)*M*((r 4 n:ℝ)/n)^2/
        (8192*((b^t:ℕ):ℝ)) ≤ ((starts U U h).card:ℝ) := by
  have bpos : 0<b^t := pow_pos (NeZero.pos b) _
  obtain ⟨p,hp,hcop,hp32,lower,upper⟩ := bertrand_scale n K (b^t) hK bpos hn
  let : Fact p.Prime := ⟨hp⟩
  have pn : p≤n := by
    have hh : p ≤ 2*K*(b^t*p) := by
      calc
        p ≤ b^t*p := Nat.le_mul_of_pos_left _ bpos
        _ ≤ 2*K*(b^t*p) := Nat.le_mul_of_pos_left _ (by positivity)
    exact hh.trans lower
  obtain ⟨S,stwo,hf,cap⟩ := prime_fiber_large n p (by omega) pn
  have posn : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have posp : 0<(p:ℝ) := by positivity
  have nc : (p:ℝ)*(r 4 n:ℝ) ≤ 16*(n:ℝ)*S.card := by exact_mod_cast cap
  have dens : ((r 4 n : ℝ)/n)*(p:ℝ) ≤ 16*S.card := by
    apply (mul_le_mul_iff_left₀ posn).mp
    field_simp
    linarith
  have hpRM : (b^t*p : ℕ)≤n := (Nat.le_mul_of_pos_left _ (by positivity : 0<2*K)).trans lower
  have hbudget : Real.log (n:ℝ) < ((R^t:ℕ):ℝ)*S.card/(32*p) := by
    apply (lt_div_iff₀ (by positivity : 0<32*(p:ℝ))).mpr
    have a := mul_lt_mul_of_pos_right hsmall posp
    have b := mul_le_mul_of_nonneg_left dens (show 0≤((R^t:ℕ):ℝ) by positivity)
    nlinarith only [a,b]
  have budget : ((b^t:ℕ):ℝ)*p*Real.exp (-(((R^t:ℕ):ℝ)*S.card/(32*p)))<1 := by
    have h := Real.exp_lt_exp.mpr (neg_lt_neg hbudget)
    rw [Real.exp_neg (Real.log _), Real.exp_log posn] at h
    have hh : ((b^t:ℕ):ℝ)*p≤n := by exact_mod_cast hpRM
    calc
      _ ≤ (n:ℝ)*Real.exp (-(((R^t:ℕ):ℝ)*S.card/(32*p))) :=
        mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)
      _ < (n:ℝ)*(n:ℝ)⁻¹ := mul_lt_mul_of_pos_left h posn
      _ = 1 := mul_inv_cancel₀ posn.ne'
  obtain ⟨U,hU,mass⟩ := Erdos142AffineCyclicStep.cyclic_step hcop (powerAlphabet T t)
    (power_free hT t) S hf stwo (R^t:ℕ) (by positivity)
    (fun e => by exact_mod_cast power_count rich t e) budget
  refine ⟨b^t*p,U,by positivity,lower,upper,hU,?_⟩
  intro h
  apply le_trans _ (mass h)
  have sq := pow_le_pow_left₀ (show 0≤((r 4 n:ℝ)/n)*(p:ℝ) by positivity) dens 2
  have a := mul_le_mul_of_nonneg_left sq (show 0≤((R^t:ℕ):ℝ) by positivity)
  have bp : (((b^t:ℕ):ℝ)) ≠ 0 := by exact_mod_cast bpos.ne'
  have simpLeft : ((R^t:ℕ):ℝ)*((b^t*p:ℕ):ℝ)*((r 4 n:ℝ)/n)^2/(8192*((b^t:ℕ):ℝ)) =
      ((R^t:ℕ):ℝ)*(p:ℝ)*((r 4 n:ℝ)/n)^2/8192 := by
    rw [Nat.cast_mul]
    field_simp [bp]
  rw [simpLeft]
  apply (le_div_iff₀ (by positivity : 0<32*(p:ℝ))).mpr
  nlinarith only [a]

end Erdos142PopularScale
