import OMAStatements.S_mo_324444
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324444.main := by
  refine ⟨?_, ?_⟩
  · intro p n hp hn
    have hpr : p.Prime := hp.out
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hpr hn]
  · intro X t
    dsimp only
    constructor
    · intro Z f hf
      refine ⟨fun z ↦ ⟨fun n ↦ f n z, fun n ↦ hf n z⟩, fun _ _ ↦ rfl, ?_⟩
      intro u hu
      funext z
      apply Subtype.ext
      funext n
      exact hu n z
    · intro hsurj n x
      let build : ∀ k : ℕ, X (n + k) := fun k ↦
        Nat.rec x (fun j prev ↦ Classical.choose (hsurj (n + j) prev)) k
      have hbuild : ∀ k : ℕ, t (n + k) (build (k + 1)) = build k := fun k ↦
        Classical.choose_spec (hsurj (n + k) (build k))
      let down : ∀ j : ℕ, X (n - j) := fun j ↦
        Nat.rec x (fun i prev ↦
          if hi : i < n then
            t (n - (i + 1)) (cast (congrArg X (by omega : n - i = n - (i + 1) + 1)) prev)
          else
            cast (congrArg X (by omega : n - i = n - (i + 1))) prev) j
      have hdown_step : ∀ (i : ℕ) (hi : i < n),
          down (i + 1) = t (n - (i + 1)) (cast (congrArg X (by omega : n - i = n - (i + 1) + 1)) (down i)) :=
        fun i hi ↦ dif_pos hi
      let s : ∀ m : ℕ, X m := fun m ↦
        if hm : m < n then
          cast (congrArg X (by omega : n - (n - m) = m)) (down (n - m))
        else
          cast (congrArg X (by omega : n + (m - n) = m)) (build (m - n))
      have hcast_t : ∀ (a b : ℕ) (hab : a = b) (h1 : a + 1 = b + 1) (z : X (a + 1)),
          cast (congrArg X hab) (t a z) = t b (cast (congrArg X h1) z) := by
        intro a b hab h1 z; subst hab; rfl
      have hcast_trans : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (z : X a),
          cast (congrArg X h2) (cast (congrArg X h1) z) = cast (congrArg X (h1.trans h2)) z := by
        intro a b c h1 h2 z; subst h1; subst h2; rfl
      have hcast_idx : ∀ (f : ℕ → ℕ) (m k1 k2 : ℕ) (hk : k1 = k2) (h1 : f k1 = m) (h2 : f k2 = m),
          ∀ (F : ∀ k, X (f k)), cast (congrArg X h1) (F k1) = cast (congrArg X h2) (F k2) := by
        intro _ _ _ _ hk _ _ _; subst hk; rfl
      refine ⟨⟨s, ?_⟩, ?_⟩
      · intro m
        by_cases hlt : m + 1 < n
        · have hm : m < n := by omega
          simp only [s, dif_pos hlt, dif_pos hm]
          have hi : n - (m + 1) < n := by omega
          have hstep : n - m = n - (m + 1) + 1 := by omega
          rw [hcast_idx (fun k ↦ n - k) m (n - m) (n - (m + 1) + 1) hstep (by omega) (by omega) down]
          rw [hdown_step (n - (m + 1)) hi]
          rw [hcast_t (n - (n - (m + 1) + 1)) m (by omega) (by omega)]
          congr 1
          exact (hcast_trans (n - (n - (m + 1))) (n - (n - (m + 1) + 1) + 1) (m + 1) (by omega) (by omega) (down (n - (m + 1)))).symm
        · by_cases heq : m + 1 = n
          · have hm : m < n := by omega
            simp only [s, dif_pos hm, dif_neg hlt]
            have hstep : n - m = 1 := by omega
            have h0 : m + 1 - n = 0 := by omega
            rw [hcast_idx (fun k ↦ n - k) m (n - m) 1 hstep (by omega) (by omega) down]
            have hd1 : down 1 = t (n - 1) (cast (congrArg X (by omega : n - 0 = n - 1 + 1)) (down 0)) := hdown_step 0 (by omega)
            rw [hd1]
            rw [hcast_t (n - 1) m (by omega) (by omega)]
            rw [hcast_idx (fun k ↦ n + k) (m + 1) (m + 1 - n) 0 h0 (by omega) (by omega) build]
            congr 1
            rw [hcast_trans (n - 0) (n - 1 + 1) (m + 1) (by omega) (by omega) (down 0)]
            rfl
          · have hm : ¬ m < n := by omega
            simp only [s, dif_neg hm, dif_neg hlt]
            have hstep : m + 1 - n = (m - n) + 1 := by omega
            rw [hcast_idx (fun k ↦ n + k) (m + 1) (m + 1 - n) ((m - n) + 1) hstep (by omega) (by omega) build]
            rw [← hcast_t (n + (m - n)) m (by omega) (by omega), hbuild (m - n)]
      · simp only [s, lt_irrefl, ↓reduceDIte]
        rw [hcast_idx (fun k ↦ n + k) n (n - n) 0 (by omega) (by omega) (by omega) build]
        rfl
