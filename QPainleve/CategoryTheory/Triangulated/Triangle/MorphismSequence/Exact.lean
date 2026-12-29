/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Triangle.MorphismSequence.Maps
import TauCeti.CategoryTheory.Triangulated.HomExact
import TauCeti.CategoryTheory.Triangulated.Triangle.Map

/-! # Exactness of the morphism sequence under one shifted vanishing -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.Triangle

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]

variable (T : Triangle C) (R : Type*) [Semiring R] [Linear R C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear R]

variable [HasZeroObject C] [Pretriangulated C] {U : Triangle C}
    (hT : T ∈ distTriang _) (hU : U ∈ distTriang _)
    (ho : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ U.obj₃, g = 0)

include ho in
/-- Only the shifted vanishing is needed to describe all maps zero on both ends. -/
theorem exact_crossMap_outerComponents :
    Function.Exact (crossMap T R hT hU) (outerComponents T R U) := by
  intro f
  constructor
  · intro hf
    rw [outerComponents_apply, ← Prod.mk_zero_zero, Prod.mk.injEq] at hf
    obtain ⟨h₁, h₃⟩ := hf
    obtain ⟨b, hb⟩ := T.yoneda_exact₂ hT f.hom₂ (by simp [f.comm₁, h₁])
    have hz : b ≫ U.mor₂ = 0 := by
      apply T.mor₂_comp_injective hT ho
      dsimp only
      rw [← Category.assoc, ← hb, ← f.comm₂, h₃, comp_zero]
    obtain ⟨c, hc⟩ := U.coyoneda_exact₂ hU b hz
    exact ⟨c, triangle_map_ext hT hU ho (by rw [crossMap_apply_hom₂, hb, hc])⟩
  · rintro ⟨c, rfl⟩
    simp

include ho in
/-- Two cross terms give the same map precisely modulo the preceding
connecting relation. -/
theorem exact_connectingRelation_crossMap :
    Function.Exact (connectingRelation T R U) (crossMap T R hT hU) := by
  intro c
  constructor
  · intro hc
    have hz : T.mor₂ ≫ c ≫ U.mor₁ = 0 :=
      by simpa using congrArg (fun f : T ⟶ U ↦ f.hom₂) hc
    obtain ⟨v, hv⟩ := T.yoneda_exact₃ hT (c ≫ U.mor₁) hz
    obtain ⟨a, ha⟩ := U.coyoneda_exact₂ hU v (ho _)
    have he : (c - T.mor₃ ≫ a) ≫ U.mor₁ = 0 := by
      rw [Preadditive.sub_comp, hv, ha, Category.assoc, sub_self]
    obtain ⟨b, hb⟩ := U.invRotate.coyoneda_exact₂ (inv_rot_of_distTriang U hU) _ he
    refine ⟨(a, b), ?_⟩
    rw [connectingRelation_apply]
    exact (eq_add_of_sub_eq' hb).symm
  · rintro ⟨⟨a, b⟩, rfl⟩
    apply triangle_map_ext hT hU ho
    have hz := comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang U hU)
    rw [invRotate_mor₂] at hz
    simp only [crossMap_apply_hom₂, connectingRelation_apply, Preadditive.add_comp,
      zero_comp, Category.assoc, hz, comp_zero, add_zero,
      comp_distTriang_mor_zero₂₃_assoc T hT]
    rfl

end CategoryTheory.Pretriangulated.Triangle
