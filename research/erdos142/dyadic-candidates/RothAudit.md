# Kernel axiom audit

Lean 4.33.1 checked all three declarations with warnings treated as errors.

```text
'Erdos142DyadicDensity.r_three_square_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142DyadicDensity.r_three_product_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142DyadicDensity.r_three_coprime_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
```
