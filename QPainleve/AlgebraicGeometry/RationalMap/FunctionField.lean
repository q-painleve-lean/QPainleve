/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.FunctionField.Basic

import TauCeti.AlgebraicGeometry.Morphisms.Epi

/-!
# Function fields and pullback along dominant rational maps

For an affine scheme presented as the spectrum of a domain, the function field is
identified with the fraction ring of that domain.

Generic points detect dominance, and a dominant rational map of integral schemes can be
cancelled using Tau Ceti's function-field pullback.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

/-- If a scheme is presented as the spectrum of a domain, its generic stalk is isomorphic
to the fraction ring of that domain. -/
def specFractionRingEquiv {X : Scheme.{u}} [IrreducibleSpace X]
    (R : CommRingCat.{u}) [IsDomain R] (h : X = Spec R) :
    FractionRing R ≃+* X.functionField := by
  subst X
  letI : Algebra R (Spec R).functionField :=
    (StructureSheaf.toStalk R (genericPoint (Spec R))).hom.toAlgebra
  letI : IsFractionRing R (Spec R).functionField := functionField_isFractionRing_of_affine R
  exact (FractionRing.algEquiv R (Spec R).functionField).toRingEquiv

/-- For a scheme presented as the spectrum of a domain, the generic-stalk morphism
corresponds to the inclusion of the domain into its fraction ring. -/
theorem preimage_fromSpecStalk_comp {X : Scheme.{u}} [IrreducibleSpace X]
    (R : CommRingCat.{u}) [IsDomain R] (h : X = Spec R) :
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ eqToHom h)).hom =
      (specFractionRingEquiv R h).toRingHom.comp (algebraMap R (FractionRing R)) := by
  subst X
  let s : R ⟶ (Spec R).functionField :=
    StructureSheaf.toStalk R (genericPoint (Spec R))
  have hs : (Spec R).fromSpecStalk (genericPoint (Spec R)) = Spec.map s :=
    Spec.fromSpecStalk_eq' R _
  rw [eqToHom_refl, Category.comp_id, hs, Spec.preimage_map]
  let : Algebra R (Spec R).functionField := s.hom.toAlgebra
  let : IsFractionRing R (Spec R).functionField := functionField_isFractionRing_of_affine R
  exact RingHom.ext fun x ↦ ((FractionRing.algEquiv R (Spec R).functionField).commutes x).symm

/-- The generic value of a morphism is its value at the generic point of the source. -/
theorem Hom.fromFunctionField_toRationalMap_apply_closedPoint {X Y : Scheme.{u}}
    [IrreducibleSpace X] (f : X ⟶ Y) :
    f.toRationalMap.fromFunctionField
      (IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X))) = f (genericPoint X) := by
  rw [Hom.toRationalMap, RationalMap.fromFunctionField_toRationalMap,
    PartialMap.fromFunctionField_closedPoint_eq_hom]
  -- The whole-source representative uses the top-open inclusion at the generic point.
  exact congrArg f rfl

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.RationalMap

variable {X Y : Scheme}

/-- A generic morphism factors through any open containing its value. -/
theorem exists_lift_fromFunctionField [IrreducibleSpace X] (f : X ⤏ Y) (U : Y.Opens)
    (h : f.fromFunctionField (IsLocalRing.closedPoint X.functionField) ∈ U) :
    ∃ l : Spec X.functionField ⟶ U.toScheme, l ≫ U.ι = f.fromFunctionField := by
  have hrange : Set.range f.fromFunctionField ⊆ Set.range U.ι := by
    rw [Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact f.fromFunctionField.mem_preimage.mp
      ((preimage_eq_top_of_closedPoint_mem f.fromFunctionField h).ge trivial)
  exact ⟨IsOpenImmersion.lift U.ι f.fromFunctionField hrange, IsOpenImmersion.lift_fac ..⟩

/-- The generic-point restriction of a dominant rational map is dominant. -/
instance [IrreducibleSpace X] (f : X ⤏ Y) [f.IsDominant] : IsDominant f.fromFunctionField := by
  obtain ⟨p, rfl⟩ := f.exists_rep
  have : IsDominant p.hom := p.isDominant_toRationalMap_iff.mp inferInstance
  rw [fromFunctionField_toRationalMap]
  dsimp only [PartialMap.fromFunctionField, PartialMap.fromSpecStalkOfMem]
  have h : IsDominant (p.domain.fromSpecStalkOfMem (genericPoint X)
      ((genericPoint_specializes _).mem_open p.domain.isOpen p.dense_domain.nonempty.choose_spec) ≫
        p.domain.ι) := by
    rw [Opens.fromSpecStalkOfMem_ι]
    infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion _ _ (H := h)
  infer_instance

/-- Dominance of the generic-point restriction detects dominance of a rational map. -/
theorem isDominant_fromFunctionField_iff [IrreducibleSpace X] (f : X ⤏ Y) :
    IsDominant f.fromFunctionField ↔ f.IsDominant := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨p, rfl⟩ := f.exists_rep
  rw [p.isDominant_toRationalMap_iff]
  exact IsDominant.of_comp _ p.hom (H := h)

/-- A dominant morphism defines a dominant rational map. -/
instance (f : X ⟶ Y) [IsDominant f] : f.toRationalMap.IsDominant := by
  rw [Hom.toRationalMap, PartialMap.isDominant_toRationalMap_iff, Hom.toPartialMap_hom]
  have : IsDominant X.topIso.hom := inferInstance
  exact (IsDominant.comp_iff X.topIso.hom f).mpr ‹IsDominant f›

variable [IsIntegral X] [IrreducibleSpace Y]

section Composition

variable {Z : Scheme}

/-- Pulling a rational map back along a dominant rational map leaves its generic value
as a point of the target unchanged. -/
theorem fromFunctionField_comp_apply_closedPoint [IsIntegral Y]
    (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z) :
    (f.comp g).fromFunctionField (IsLocalRing.closedPoint X.functionField) =
      g.fromFunctionField (IsLocalRing.closedPoint Y.functionField) := by
  let : Subsingleton (Spec Y.functionField) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum Y.functionField))
  let x : Spec X.functionField := IsLocalRing.closedPoint X.functionField
  rw [fromFunctionField_comp]
  exact (Hom.comp_apply _ _ x).trans (congrArg g.fromFunctionField (Subsingleton.elim _ _))

/-- A dominant rational map of integral schemes can be cancelled on the left of a
composition. The two maps out of its target may be arbitrary rational maps. -/
theorem comp_left_injective [IsIntegral Y] (f : X ⤏ Y) [f.IsDominant] :
    Function.Injective (fun g : Y ⤏ Z ↦ f.comp g) := by
  have : Epi (Spec.map f.functionFieldMap) :=
    inferInstanceAs (Epi (Spec.map (CommRingCat.ofHom f.functionFieldMap.hom)))
  intro g₁ g₂ h
  apply g₁.eq_of_fromFunctionField_eq
  apply (cancel_epi (Spec.map f.functionFieldMap)).mp
  simpa only [fromFunctionField_comp] using congrArg RationalMap.fromFunctionField h

end Composition

end AlgebraicGeometry.Scheme.RationalMap
