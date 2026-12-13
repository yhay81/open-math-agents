import OMAStatements.S_mo_356848

open CategoryTheory MonoidalCategory BraidedCategory OMA.S_mo_356848

theorem OMA.solution : type_of% @OMA.S_mo_356848.main := by
  intro C _ _ _ _ _
  constructor
  · intro X _ f g
    simp [catTrace, MonoidalPreadditive.add_whiskerRight]
  · intro X Y _ _ f g
    calc catTrace (f ≫ g)
        = (η_ X (Xᘁ) ≫ f ▷ (Xᘁ)) ≫ g ▷ (Xᘁ) ≫ (β_ X (Xᘁ)).hom ≫ ε_ X (Xᘁ) := by
            simp [catTrace, comp_whiskerRight, Category.assoc]
      _ = (η_ Y (Yᘁ) ≫ Y ◁ (fᘁ)) ≫ g ▷ (Xᘁ) ≫ (β_ X (Xᘁ)).hom ≫ ε_ X (Xᘁ) := by
            rw [coevaluation_comp_rightAdjointMate]
      _ = η_ Y (Yᘁ) ≫ g ▷ (Yᘁ) ≫ X ◁ (fᘁ) ≫ (β_ X (Xᘁ)).hom ≫ ε_ X (Xᘁ) := by
            rw [Category.assoc, whisker_exchange_assoc]
      _ = η_ Y (Yᘁ) ≫ g ▷ (Yᘁ) ≫ (β_ X (Yᘁ)).hom ≫ ((fᘁ) ▷ X ≫ ε_ X (Xᘁ)) := by
            rw [braiding_naturality_right_assoc]
      _ = η_ Y (Yᘁ) ≫ g ▷ (Yᘁ) ≫ (β_ X (Yᘁ)).hom ≫ ((Yᘁ) ◁ f ≫ ε_ Y (Yᘁ)) := by
            rw [rightAdjointMate_comp_evaluation]
      _ = η_ Y (Yᘁ) ≫ g ▷ (Yᘁ) ≫ f ▷ (Yᘁ) ≫ (β_ Y (Yᘁ)).hom ≫ ε_ Y (Yᘁ) := by
            rw [← braiding_naturality_left_assoc]
      _ = catTrace (g ≫ f) := by
            simp [catTrace, comp_whiskerRight, Category.assoc]
