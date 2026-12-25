import OMAStatements.S_mo_473933
import Mathlib

open Filter Topology OMA.S_mo_473933

theorem OMA.solution : type_of% @OMA.S_mo_473933.main := by
  intro H w q a b c k s
  dsimp only
  have hWC : ∀ n,
      w (a n) * ∑ i ∈ s n, k n i * second w q (b n i) (c n i) -
        ∑ i ∈ s n, k n i * (q (a n) (b n i) * w (c n i) + q (a n) (c n i) * w (b n i)) =
      ∑ i ∈ s n, k n i * third w q (a n) (b n i) (c n i) := by
    intro n
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold second third
    ring
  refine ⟨hWC, fun u hJ => ?_⟩
  have hJ' : Tendsto
      (fun n => w (a n) * ∑ i ∈ s n, k n i * second w q (b n i) (c n i) -
        ∑ i ∈ s n, k n i * (q (a n) (b n i) * w (c n i) + q (a n) (c n i) * w (b n i)))
      atTop (𝓝 u) := by
    simpa [hWC] using hJ
  refine ⟨hJ', fun v => ?_⟩
  constructor
  · intro hW
    have hsub := hW.sub hJ'
    have heq : (fun n =>
        w (a n) * ∑ i ∈ s n, k n i * second w q (b n i) (c n i) -
          (w (a n) * ∑ i ∈ s n, k n i * second w q (b n i) (c n i) -
            ∑ i ∈ s n, k n i * (q (a n) (b n i) * w (c n i) + q (a n) (c n i) * w (b n i)))) =
        (fun n =>
          ∑ i ∈ s n, k n i * (q (a n) (b n i) * w (c n i) + q (a n) (c n i) * w (b n i))) := by
      funext n; ring
    rw [heq] at hsub
    simpa [show u + v - u = v by ring] using hsub
  · intro hC
    have hadd := hJ'.add hC
    have heq : (fun n =>
        (w (a n) * ∑ i ∈ s n, k n i * second w q (b n i) (c n i) -
          ∑ i ∈ s n, k n i * (q (a n) (b n i) * w (c n i) + q (a n) (c n i) * w (b n i))) +
        ∑ i ∈ s n, k n i * (q (a n) (b n i) * w (c n i) + q (a n) (c n i) * w (b n i))) =
        (fun n => w (a n) * ∑ i ∈ s n, k n i * second w q (b n i) (c n i)) := by
      funext n; ring
    rw [heq] at hadd
    exact hadd
