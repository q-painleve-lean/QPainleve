/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Triangle.Automorphism
public import QPainleve.CategoryTheory.Triangulated.Triangle.MorphismSequence.Exact
public import QPainleve.CategoryTheory.Triangulated.Triangle.MorphismSequence.SquareZero
public import QPainleve.LinearAlgebra.Exact.QuotRange
import QPainleve.CategoryTheory.Triangulated.Triangle.MorphismSequence.Lifts

/-! # Automorphisms inducing the identity on the outer vertices

These automorphisms form an additive group. Under a single shifted
vanishing the parameter space is the cokernel of the connecting relation.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.Triangle

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]

variable (T : Triangle C) (R : Type*) [Semiring R] [Linear R C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear R]

variable [HasZeroObject C] [Pretriangulated C]
    (hT : T ∈ distTriang _) (ho : ∀ g : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃, g = 0)

include hT in
private theorem comp_of_mem_ker (a b : LinearMap.ker (outerComponents T R T)) :
    a.val ≫ b.val = 0 :=
  comp_eq_zero_of_hom₃_eq_zero_of_hom₁_eq_zero hT
    ((outerComponents_eq_zero_iff T R T _).mp a.property).2
    ((outerComponents_eq_zero_iff T R T _).mp b.property).1

/-- Add the identity to an endomorphism trivial on the ends. -/
def kerOuterComponentsEquivKerOuterAut :
    Multiplicative (LinearMap.ker (outerComponents T R T)) ≃* (outerAut T).ker where
  toFun x := ⟨Aut.of {
    hom := 𝟙 T + x.toAdd.val
    inv := 𝟙 T - x.toAdd.val
    hom_inv_id := by
      simp only [Category.comp_id, Category.id_comp, Preadditive.add_comp, Preadditive.comp_sub,
        comp_of_mem_ker T R hT]
      abel
    inv_hom_id := by
      simp only [Category.comp_id, Category.id_comp, Preadditive.sub_comp, Preadditive.comp_add,
        comp_of_mem_ker T R hT]
      abel },
      by
        rw [mem_ker_outerAut_iff]
        have h := (outerComponents_eq_zero_iff T R T _).mp x.toAdd.property
        simp [h.1, h.2]⟩
  invFun u := Multiplicative.ofAdd ⟨u.val.asIso.hom - 𝟙 T, by
    obtain ⟨h₁, h₃⟩ := (mem_ker_outerAut_iff _).mp u.property
    simp [h₁, h₃]⟩
  left_inv x := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change 𝟙 T + x.toAdd.val - 𝟙 T = x.toAdd.val
    abel
  right_inv u := by
    apply Subtype.ext
    apply Aut.ext
    apply Iso.ext
    change 𝟙 T + (u.val.asIso.hom - 𝟙 T) = u.val.asIso.hom
    abel
  map_mul' x y := by
    apply Subtype.ext
    apply Aut.ext
    apply Iso.ext
    change 𝟙 T + (x.toAdd.val + y.toAdd.val) = (𝟙 T + y.toAdd.val) ≫ (𝟙 T + x.toAdd.val)
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.comp_id, Category.id_comp,
      comp_of_mem_ker T R hT]
    abel

@[simp] theorem kerOuterComponentsEquivKerOuterAut_apply
    (x : Multiplicative (LinearMap.ker (outerComponents T R T))) :
    (kerOuterComponentsEquivKerOuterAut T R hT x).val.asIso.hom = 𝟙 T + x.toAdd.val := by rfl

@[simp] theorem kerOuterComponentsEquivKerOuterAut_symm_apply (u : (outerAut T).ker) :
    ((kerOuterComponentsEquivKerOuterAut T R hT).symm u).toAdd.val =
      u.val.asIso.hom - 𝟙 T := by rfl

include hT ho in
/-- The two end actions detect automorphisms precisely when every cross term
comes from the connecting relation. -/
theorem outerAut_injective_iff_connectingRelation_surjective :
    Function.Injective (outerAut T) ↔ Function.Surjective (connectingRelation T R T) := by
  rw [← outerComponents_injective_iff_connectingRelation_surjective T R hT hT ho,
    ← MonoidHom.ker_eq_bot_iff]
  change _ ↔ Function.Injective (outerComponents T R T).toAddMonoidHom
  rw [← AddMonoidHom.ker_eq_bot_iff, ← not_iff_not, ← ne_eq, ← ne_eq,
    ← Subgroup.nontrivial_iff_ne_bot,
    ← AddSubgroup.nontrivial_iff_ne_bot]
  exact (Multiplicative.ofAdd.trans
    (kerOuterComponentsEquivKerOuterAut T R hT).toEquiv).nontrivial_congr.symm

section

variable (A : Type*) [Ring A] [Linear A C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Linear A]

/-- The kernel of the action on the ends is the additive group of cross
terms modulo the two connecting relations. -/
def quotRangeConnectingRelationEquivKerOuterAut :
    Multiplicative ((T.obj₃ ⟶ T.obj₁) ⧸ LinearMap.range (connectingRelation T A T)) ≃*
      (outerAut T).ker :=
  (AddEquiv.toMultiplicative
    ((exact_connectingRelation_crossMap T A hT hT ho).quotRangeEquivKer
      (exact_crossMap_outerComponents T A hT hT ho)).toAddEquiv).trans
        (kerOuterComponentsEquivKerOuterAut T A hT)

@[simp] theorem quotRangeConnectingRelationEquivKerOuterAut_mk (a : T.obj₃ ⟶ T.obj₁) :
    (quotRangeConnectingRelationEquivKerOuterAut T hT ho A
      (Multiplicative.ofAdd (Submodule.Quotient.mk a))).val.asIso.hom =
        𝟙 T + crossMap T A hT hT a := by
  rw [quotRangeConnectingRelationEquivKerOuterAut, MulEquiv.trans_apply,
    kerOuterComponentsEquivKerOuterAut_apply]
  congr 1
  exact Function.Exact.quotRangeEquivKer_mk (exact_connectingRelation_crossMap T A hT hT ho)
    (exact_crossMap_outerComponents T A hT hT ho) a

/-- Conjugation on the additive kernel uses only the induced actions on
the outer vertices. A different lift of the same pair acts identically. -/
theorem conj_quotRangeConnectingRelationEquivKerOuterAut_mk (u : Aut T)
    (a : T.obj₃ ⟶ T.obj₁) :
    let k := fun b : T.obj₃ ⟶ T.obj₁ ↦ (quotRangeConnectingRelationEquivKerOuterAut T hT ho A
      (Multiplicative.ofAdd (Submodule.Quotient.mk b))).val
    u * k a * u⁻¹ = k (u.asIso.inv.hom₃ ≫ a ≫ u.asIso.hom.hom₁) := by
  intro k
  apply Aut.ext
  apply Iso.ext
  change u.asIso.inv ≫ (k a).asIso.hom ≫ u.asIso.hom = _
  dsimp only [k]
  rw [quotRangeConnectingRelationEquivKerOuterAut_mk,
    quotRangeConnectingRelationEquivKerOuterAut_mk, Preadditive.add_comp, Preadditive.comp_add,
    Category.id_comp, Iso.inv_hom_id, crossMap_comp T A hT hT hT, comp_crossMap T A hT hT hT]

end

end CategoryTheory.Pretriangulated.Triangle
