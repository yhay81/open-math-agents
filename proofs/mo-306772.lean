import OMAStatements.S_mo_306772
import Mathlib

open OMA.S_mo_306772

private def compEnv {D : Type} {Γ Δ : Tys} (ρ : Env D Δ) (r : Ren Γ Δ) : Env D Γ :=
  fun t x => ρ t (r t x)

private lemma args_val_ren {D : Type} {Γ Δ : Tys} (ρ : Env D Δ) (r : Ren Γ Δ) :
    ∀ {ts : Tys} (a : Args Γ ts), (a.ren r).val ρ = a.val (compEnv ρ r)
  | _, .nil => rfl
  | _, .cons x a => by simp [Args.ren, Args.val, compEnv, args_val_ren ρ r a]; rfl

private lemma compEnv_lift_push {D : Type} {Γ Δ : Tys} (ρ : Env D Δ) (r : Ren Γ Δ)
    {s : Ty} (d : Dom D s) :
    compEnv (ρ.push d) (r.lift s) = (compEnv ρ r).push d := by
  funext t x
  cases x <;> rfl

private lemma holds_ren {D : Type} {Γ Δ : Tys} (ρ : Env D Δ) (r : Ren Γ Δ) (φ : Fml Γ) :
    (φ.ren r).Holds ρ ↔ φ.Holds (compEnv ρ r) := by
  induction φ generalizing Δ with
  | app R a =>
    simp only [Fml.ren, Fml.Holds, args_val_ren]
    rfl
  | bot => rfl
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ ρ r) (ihψ ρ r)
  | all t φ ih =>
    refine forall_congr' fun d => ?_
    rw [ih (ρ.push d) (r.lift t), compEnv_lift_push]

private lemma compEnv_up_push {D : Type} {Γ : Tys} {s : Ty} (ρ : Env D Γ) (d : Dom D s) :
    compEnv (ρ.push d) (up Γ s) = ρ := by
  funext t x; rfl

private lemma compEnv_point {D : Type} {Γ : Tys} {s : Ty} (ρ : Env D Γ) (y : Var Γ s) :
    compEnv ρ (point y) = ρ.push (ρ s y) := by
  funext t x
  cases x <;> rfl

private lemma holds_neg {D : Type} {Γ : Tys} {φ : Fml Γ} {ρ : Env D Γ} :
    φ.neg.Holds ρ ↔ ¬ φ.Holds ρ := Iff.rfl

private lemma holds_and {D : Type} {Γ : Tys} {φ ψ : Fml Γ} {ρ : Env D Γ} :
    (φ.and ψ).Holds ρ ↔ φ.Holds ρ ∧ ψ.Holds ρ := by
  simp only [Fml.and, Fml.neg, Fml.Holds]; tauto

private lemma holds_iff {D : Type} {Γ : Tys} {φ ψ : Fml Γ} {ρ : Env D Γ} :
    (φ.iff ψ).Holds ρ ↔ (φ.Holds ρ ↔ ψ.Holds ρ) := by
  simp only [Fml.iff, holds_and, Fml.Holds]; tauto

private lemma holds_ex {D : Type} {Γ : Tys} {t : Ty} {φ : Fml (.cons t Γ)} {ρ : Env D Γ} :
    (φ.ex t).Holds ρ ↔ ∃ d, φ.Holds (ρ.push d) := by
  simp only [Fml.ex, Fml.neg, Fml.Holds]
  constructor
  · intro h; by_contra hno; exact h fun d hd => hno ⟨d, hd⟩
  · rintro ⟨d, hd⟩ h; exact h d hd

private def pushArgs {D : Type} {Γ : Tys} (ρ : Env D Γ) : {ts : Tys} → Doms D ts → Env D (extend ts Γ)
  | .nil, _ => ρ
  | .cons _ _, (d, ds) => (pushArgs ρ ds).push d

private lemma holds_alls {D : Type} {Γ : Tys} :
    ∀ (ts : Tys) (φ : Fml (extend ts Γ)) (ρ : Env D Γ),
      (alls ts φ).Holds ρ ↔ ∀ ds : Doms D ts, φ.Holds (pushArgs ρ ds)
  | .nil, φ, ρ => ⟨fun h _ => h, fun h => h ()⟩
  | .cons t ts, φ, ρ => by
    change (alls ts (.all t φ)).Holds ρ ↔ ∀ p : Dom D t × Doms D ts, φ.Holds ((pushArgs ρ p.2).push p.1)
    rw [holds_alls ts (.all t φ) ρ]
    exact ⟨fun h ⟨d, ds⟩ => h ds d, fun h ds d => h (d, ds)⟩

private lemma pushArgs_upN_zero {D : Type} {Γ : Tys} {s : Ty} (ρ : Env D Γ) (d : Dom D s) :
    ∀ (ts : Tys) (ds : Doms D ts), pushArgs (ρ.push d) ds s (upN ts s .zero) = d
  | .nil, _ => rfl
  | .cons _ ts, (_, ds) => pushArgs_upN_zero ρ d ts ds

private lemma args_val_vars {D : Type} {Γ : Tys} (ρ : Env D Γ) :
    ∀ (ts : Tys) (ds : Doms D ts), (vars ts).val (pushArgs ρ ds) = ds
  | .nil, () => rfl
  | .cons t ts, (d, ds) => by
    change ((pushArgs ρ ds).push d t .zero, ((vars ts).ren (up _ t)).val ((pushArgs ρ ds).push d)) = (d, ds)
    rw [args_val_ren, compEnv_up_push, args_val_vars ρ ts ds]
    rfl

private lemma compEnv_liftN_up {D : Type} {Γ : Tys} {s : Ty} (ρ : Env D Γ) (d : Dom D s) :
    ∀ (ts : Tys) (ds : Doms D ts),
      compEnv (pushArgs (ρ.push d) ds) (liftN (up Γ s) ts) = pushArgs ρ ds
  | .nil, _ => compEnv_up_push ρ d
  | .cons _ ts, (x, ds) => by
    change compEnv ((pushArgs (ρ.push d) ds).push x) ((liftN (up Γ s) ts).lift _) = (pushArgs ρ ds).push x
    rw [compEnv_lift_push, compEnv_liftN_up ρ d ts ds]

private lemma prf_sound {Γ : Tys} {T : Set (Fml Γ)} {φ : Fml Γ} (h : Prf T φ) :
    ∀ (D : Type) [Nonempty D] (ρ : Env D Γ), (∀ ψ ∈ T, ψ.Holds ρ) → φ.Holds ρ := by
  induction h with
  | hyp hmem => intro D _ ρ hρ; exact hρ _ hmem
  | impI _ ih =>
    intro D _ ρ hρ hφ
    refine ih D ρ ?_
    rintro ψ (rfl | hψ)
    · exact hφ
    · exact hρ ψ hψ
  | impE _ _ ih1 ih2 => intro D _ ρ hρ; exact (ih1 D ρ hρ) (ih2 D ρ hρ)
  | dne _ ih =>
    intro D _ ρ hρ
    exact Classical.not_not.mp (ih D ρ hρ)
  | allI _ ih =>
    intro D _ ρ hρ d
    refine ih D (ρ.push d) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [holds_ren, compEnv_up_push]
    exact hρ ψ hψ
  | allE y _ ih =>
    intro D _ ρ hρ
    rw [holds_ren, compEnv_point]
    exact ih D ρ hρ (ρ _ y)
  | nonempty _ ih =>
    intro D hne ρ hρ
    let hd : Dom D .i := Classical.choice hne
    have hsat := ih D (ρ.push hd) (by
      rintro _ ⟨ψ, hψ, rfl⟩
      rw [holds_ren, compEnv_up_push]
      exact hρ ψ hψ)
    rwa [holds_ren, compEnv_up_push] at hsat
  | comp ts φ =>
    intro D _ ρ _
    rw [comprehension, holds_ex]
    let R : Dom D (.rel ts) := fun ds => φ.Holds (pushArgs ρ ds)
    refine ⟨R, ?_⟩
    rw [holds_alls]
    intro ds
    rw [holds_iff]
    change (show Doms D ts → Prop from pushArgs (ρ.push R) ds (.rel ts)
        (upN ts (.rel ts) .zero)) ((vars ts).val (pushArgs (ρ.push R) ds)) ↔
      (φ.ren (liftN (up _ _) ts)).Holds (pushArgs (ρ.push R) ds)
    rw [pushArgs_upN_zero, args_val_vars, holds_ren, compEnv_liftN_up]

mutual
private lemma finite_dom_unit : ∀ t : Ty, Finite (Dom Unit t)
  | .i => inferInstanceAs (Finite Unit)
  | .rel ts => by
    have : Finite (Doms Unit ts) := finite_doms_unit ts
    exact inferInstanceAs (Finite (Doms Unit ts → Prop))

private lemma finite_doms_unit : ∀ ts : Tys, Finite (Doms Unit ts)
  | .nil => inferInstanceAs (Finite Unit)
  | .cons t ts => by
    have : Finite (Dom Unit t) := finite_dom_unit t
    have : Finite (Doms Unit ts) := finite_doms_unit ts
    exact inferInstanceAs (Finite (Dom Unit t × Doms Unit ts))
end

private def mkRel {Γ : Tys} (R : Var Γ (.rel (.cons .i (.cons .i .nil)))) (x y : Var Γ .i) : Fml Γ :=
  .app R (.cons x (.cons y .nil))

private def axIrrefl : Fml binary :=
  .all .i (mkRel (.succ .zero) .zero .zero).neg

private def axTrans : Fml binary :=
  .all .i (.all .i (.all .i
    (.imp (mkRel (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero))
      (.imp (mkRel (.succ (.succ (.succ .zero))) (.succ .zero) .zero)
        (mkRel (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) .zero)))))

private def axSerial : Fml binary :=
  .all .i (.ex .i (mkRel (.succ (.succ .zero)) (.succ .zero) .zero))

private def axInf : Fml binary := axIrrefl.and (axTrans.and axSerial)

theorem OMA.solution : type_of% @OMA.S_mo_306772.main := by
  refine ⟨fun T φ h D _ ρ hρ => prf_sound h D ρ hρ, ⟨?_, finite_dom_unit⟩, ?_⟩
  · intro hbot
    exact prf_sound hbot Unit (fun _ x => by cases x) (fun _ h => h.elim)
  · refine ⟨axInf, ?_, ?_, ?_⟩
    · simp [axInf, axIrrefl, axTrans, axSerial, mkRel, Fml.and, Fml.ex, Fml.neg, Fml.FirstOrder]
    · intro D hne ρ hholds
      rw [axInf, holds_and, holds_and] at hholds
      obtain ⟨hirr, htrans, hser⟩ := hholds
      let R : D → D → Prop := fun x y => (show Doms D (.cons .i (.cons .i .nil)) → Prop from
        ρ _ .zero) (x, y, ())
      have hR_irr : ∀ x : D, ¬ R x x := fun x => hirr x
      have hR_trans : ∀ x y z : D, R x y → R y z → R x z := fun x y z => htrans x y z
      have hR_ser : ∀ x : D, ∃ y : D, R x y := fun x => by
        obtain ⟨y, hy⟩ := holds_ex.mp (hser x)
        exact ⟨y, hy⟩
      let f : ℕ → D := Nat.rec (Classical.choice hne) (fun _ x => Classical.choose (hR_ser x))
      have hf_step : ∀ n, R (f n) (f (n + 1)) := fun n => Classical.choose_spec (hR_ser (f n))
      have hf_lt : ∀ i j, i < j → R (f i) (f j) := by
        intro i j hij
        induction j with
        | zero => omega
        | succ k ih =>
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
          · exact hR_trans _ _ _ (ih hlt) (hf_step k)
          · exact hf_step i
      have hf_inj : Function.Injective f := fun i j heq => by
        rcases lt_trichotomy i j with h | h | h
        · exact (hR_irr (f i) (heq ▸ hf_lt i j h)).elim
        · exact h
        · exact (hR_irr (f j) (heq.symm ▸ hf_lt j i h)).elim
      exact Infinite.of_injective f hf_inj
    · intro hbot
      let ltRel : Dom ℕ (.rel (.cons .i (.cons .i .nil))) := fun p =>
        (show ℕ from p.1) < (show ℕ from p.2.1)
      let ρNat : Env ℕ binary := fun _ x => match x with
        | .zero => ltRel
      refine prf_sound hbot ℕ ρNat ?_
      rintro ψ rfl
      rw [axInf, holds_and, holds_and]
      refine ⟨fun (x : ℕ) => Nat.lt_irrefl x, fun (_ _ _ : ℕ) => Nat.lt_trans, fun (x : ℕ) => ?_⟩
      exact holds_ex.mpr ⟨(x + 1 : ℕ), Nat.lt_succ_self x⟩
