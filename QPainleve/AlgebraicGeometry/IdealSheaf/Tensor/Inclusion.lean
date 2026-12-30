/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.CanonicalSection
public import TauCeti.AlgebraicGeometry.IdealSheaf.QuotientSequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Sequence

/-!
# Inclusion of the ideal-sheaf twist

Tensoring the ideal inclusion with a module gives the morphism from its ideal-sheaf
twist. For a line bundle, this morphism is the kernel of restriction to the closed
subscheme, expressed as a factorization criterion for maps into the line bundle.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}}

/-- A morphism into a line bundle restricts to zero on a closed subscheme exactly
when it factors through the ideal-sheaf twist of its target. -/
theorem pullback_map_eq_zero_iff_exists_comp_tensorSheafι
    (I : X.IdealSheafData) {M : X.Modules} (N : InvertibleSheaf X) (b : M ⟶ N.obj) :
    (Scheme.Modules.pullback I.subschemeι).map b = 0 ↔
      ∃ a : M ⟶ N.obj ⊗ I.sheaf, b = a ≫ I.tensorSheafι N.obj := by
  let S := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft N.obj)
  have hS : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme N.obj
  have hIso : IsIso (I.tensorPushforwardSubschemeHom N.obj) :=
    I.isIso_tensorPushforwardSubschemeHom ((InvertibleSheaf.toFiniteLocallyFree _).obj N)
  have hunit : b ≫ (pullbackPushforwardAdjunction I.subschemeι).unit.app N.obj =
      (b ≫ (ρ_ N.obj).inv ≫ S.g) ≫ I.tensorPushforwardSubschemeHom N.obj := by
    rw [← I.tensorPushforwardSubschemeHom_unit N.obj]
    simp only [Category.assoc]
    rfl
  have hzero : (Scheme.Modules.pullback I.subschemeι).map b = 0 ↔
      (b ≫ (ρ_ N.obj).inv) ≫ S.g = 0 := by
    let adj := pullbackPushforwardAdjunction I.subschemeι
    rw [← (adj.homEquiv M ((Scheme.Modules.pullback I.subschemeι).obj N.obj)).injective.eq_iff]
    simp only [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    have hn := adj.unit.naturality b
    simp only [Functor.id_map, Functor.comp_map] at hn
    rw [← hn, hunit, ← cancel_mono (I.tensorPushforwardSubschemeHom N.obj), zero_comp]
    simp only [Category.assoc]
  rw [hzero]
  constructor
  · intro h
    let a := hS.fIsKernel.lift (KernelFork.ofι (b ≫ (ρ_ N.obj).inv) h)
    have ha : a ≫ S.f = b ≫ (ρ_ N.obj).inv :=
      hS.fIsKernel.fac (KernelFork.ofι (b ≫ (ρ_ N.obj).inv) h) WalkingParallelPair.zero
    refine ⟨a, ?_⟩
    rw [tensorSheafι_def]
    exact (by rw [← Category.assoc, ha, Category.assoc, Iso.inv_hom_id, Category.comp_id] :
      a ≫ S.f ≫ (ρ_ N.obj).hom = b).symm
  · rintro ⟨a, rfl⟩
    calc
      (a ≫ I.tensorSheafι N.obj ≫ (ρ_ N.obj).inv) ≫ S.g = a ≫ S.f ≫ S.g := by
        simp only [tensorSheafι_def, Category.assoc, Iso.hom_inv_id_assoc]
        rfl
      _ = 0 := by simp only [S.zero, comp_zero]

/-- On the double twist, the two maps dropping one ideal factor agree,
even when tensoring the inclusion with the original module is not monic. -/
theorem tensorSheafι_whiskerRight {I : X.IdealSheafData} (N : X.Modules) :
    I.tensorSheafι N ▷ I.sheaf = I.tensorSheafι (N ⊗ I.sheaf) := by
  have h : I.sheafιUnit ▷ I.sheaf ≫ (λ_ I.sheaf).hom = I.tensorSheafι I.sheaf := by
    apply (cancel_mono I.sheafιUnit).mp
    rw [Category.assoc, ← I.tensorSheafι_naturality, tensorSheafι_eq_whiskerLeft_sheafιUnit,
      ← unitors_equal, leftUnitor_naturality]
  rw [tensorSheafι_tensor, ← h]
  simp [tensorSheafι_eq_whiskerLeft_sheafιUnit]

open CategoryTheory.MonoidalClosed

local notation "dualIdeal " J:arg =>
  Functor.obj (ihom (C := Scheme.Modules X) (sheaf J)) (𝟙_ (Scheme.Modules X))

/-- Evaluation of the canonical section on the ideal is its inclusion. -/
theorem tensorWithSection_dualSheafSection_comp_evaluation (I : X.IdealSheafData) :
    Modules.tensorWithSection (L := dualIdeal I) I.sheaf I.dualSheafSection ≫
      (ihom.ev (C := X.Modules) I.sheaf).app (𝟙_ X.Modules) = I.sheafι := by
  ext U m
  erw [Modules.Hom.comp_app, ConcreteCategory.comp_apply, Modules.tensorWithSection_app_apply,
    Modules.tmulRight_apply]
  refine (SheafOfModules.ihom_ev_app_tmul (R := X.sheaf) I.sheaf (𝟙_ _) U m
    ((dualIdeal I).presheaf.map U.leTop.op I.dualSheafSection)).trans ?_
  refine (I.sheaf.ihomObjEquiv_map_app (SheafOfModules.unit X.ringCatSheaf)
    I.dualSheafSection U.leTop (𝟙 U) m).trans ?_
  rw [I.ihomObjEquiv_dualSheafSection]
  rfl

end AlgebraicGeometry.Scheme.IdealSheafData
