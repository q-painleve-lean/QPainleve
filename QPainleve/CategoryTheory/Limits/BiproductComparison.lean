/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Component formulas for additive functors on biproduct comparisons -/

public section

open CategoryTheory.Limits CategoryTheory.Preadditive

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {I : Type*} {M : I → C} {W : C}
    [HasBiproduct M] [HasBiproduct fun _ : I ↦ W] [HasBinaryBiproduct (⨁ M) W]
    (F : C ⥤ D) [F.Additive]
    {ρ : ∀ i, M i ⟶ W}
    {Δ : (⨁ M) ⊞ W ⟶ ⨁ fun _ : I ↦ W}
    (hl : biprod.inl ≫ Δ = biproduct.map ρ)
    (hr : ∀ i, biprod.inr ≫ Δ ≫ biproduct.π _ i = -𝟙 W)

local notation "p" => F.map (biprod.snd : (⨁ M) ⊞ W ⟶ W)
local notation "q" i:arg => F.map (biprod.fst : (⨁ M) ⊞ W ⟶ ⨁ M) ≫ F.map (biproduct.π M i)

include hl hr in
/-- Each component of the mapped comparison subtracts the ambient projection from the
corresponding component followed by its map to the ambient object. -/
theorem comparison_component (i : I) :
    F.map Δ ≫ F.map (biproduct.π _ i) = ((q i) ≫ F.map (ρ i)) - p := by
  have he : Δ ≫ biproduct.π _ i =
      (biprod.fst ≫ biproduct.π M i ≫ ρ i) - biprod.snd := by
    apply biprod.hom_ext'
    · rw [← Category.assoc, hl, biproduct.map_π]
      simp [comp_sub]
    · simp [hr, comp_sub]
  rw [← F.map_comp, he, F.map_sub, F.map_comp, F.map_comp, Category.assoc]

include hl hr in
/-- Each component agrees with the ambient projection on any arrow killed by
the comparison, even when the functor does not preserve the product. -/
theorem comparison_component_of_comp_eq_zero {A : D} {a : A ⟶ F.obj ((⨁ M) ⊞ W)}
    (h : a ≫ F.map Δ = 0) (i : I) : (a ≫ (q i)) ≫ F.map (ρ i) = a ≫ p := by
  rw [← sub_eq_zero, Category.assoc, ← comp_sub, ← F.comparison_component hl hr,
    ← Category.assoc, h, zero_comp]

include hl hr in
/-- A morphism annihilates the mapped comparison exactly when every component maps
to the same ambient projection. -/
theorem comp_comparison_eq_zero_iff [PreservesLimit (Discrete.functor fun _ : I ↦ W) F]
    {A : D} (a : A ⟶ F.obj ((⨁ M) ⊞ W)) :
    a ≫ F.map Δ = 0 ↔ ∀ i, (a ≫ (q i)) ≫ F.map (ρ i) = a ≫ p := by
  constructor
  · exact F.comparison_component_of_comp_eq_zero hl hr
  · intro h
    refine Fan.IsLimit.hom_ext
      (isLimitFanMkObjOfIsLimit F _ _ (biproduct.isLimit (fun _ : I ↦ W))) _ _ ?_
    intro i
    change (_ ≫ F.map Δ) ≫ F.map (biproduct.π _ i) = 0 ≫ _
    rw [Category.assoc, F.comparison_component hl hr, comp_sub, ← Category.assoc, h, sub_self,
      zero_comp]

end CategoryTheory.Functor
