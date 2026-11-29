import Mathlib

/-! A choice of spacing for each displacement makes the two short triples
disjoint and avoids any four-term progression. -/
namespace Erdos142SixShapes

def spacing (d : ℕ) : ℕ := if d = 3 then 4 else if d ≤ 4 then 3 else 1

def shape (d s : ℕ) : Finset ℕ := {0,s,2*s,d,d+s,d+2*s}

theorem bounds (d : ℕ) : 1 ≤ spacing d ∧ spacing d ≤ 4 := by
  unfold spacing
  split_ifs <;> omega

theorem size {d : ℕ} (hd : 0 < d) : (shape d (spacing d)).card = 6 := by
  by_cases h : d ≤ 4
  · interval_cases d <;> decide
  · simp only [spacing, show d ≠ 3 by omega,h,if_false]
    simp [shape,show d ≠ 1 by omega,
      show d ≠ 0 by omega,show 2 ≠ d by omega,show 1 ≠ d by omega,show 0 ≠ d by omega]

theorem free {d a h : ℕ} (hd : 0 < d) (hh : 0 < h) :
    ¬ ∀ i < 4, a+i*h ∈ shape d (spacing d) := by
  intro bad
  have h0 := bad 0 (by decide)
  have h1 := bad 1 (by decide)
  have h2 := bad 2 (by decide)
  have h3 := bad 3 (by decide)
  by_cases hd4 : d ≤ 4
  · interval_cases d <;> norm_num [shape,spacing] at h0 h1 h2 h3 <;> omega
  · have sch : spacing d=1 := by simp [spacing,show d ≠ 3 by omega,hd4]
    simp only [sch,shape,Finset.mem_insert,Finset.mem_singleton,zero_mul,one_mul,
      add_zero,mul_one] at h0 h1 h2 h3
    omega

end Erdos142SixShapes
#print axioms Erdos142SixShapes.size
#print axioms Erdos142SixShapes.free
