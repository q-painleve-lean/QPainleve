/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Translation.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision.Basic

/-!
# Torus translations on fan subdivisions

The map of toric schemes induced by a subdivision commutes with translations
by a point of the common dense torus.
-/

public section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

namespace TauCeti.Toric.Fan.IsSubdivision

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Δ Ψ : Fan i}

/-- A torus translation before a subdivision morphism agrees with translation
by the same torus point after that morphism. -/
@[reassoc]
theorem torusTranslationIso_hom_comp_schemeMap (H : Δ.IsSubdivision Ψ)
    (χ : Multiplicative (N →+ ℤ) →* Rˣ) :
    (Δ.torusTranslationIso R χ).hom ≫ H.toFanHom.schemeMap R =
      H.toFanHom.schemeMap R ≫ (Ψ.torusTranslationIso R χ).hom := by
  apply Δ.finiteFanScheme_hom_ext R
  intro σ
  let f := H.toFanHom
  let τ : Ψ.cones := ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩
  have hmaps : Set.MapsTo f.realMap (σ.val : Set V) (τ.val : Set V) :=
    fun x hx ↦ f.map_le_leastCone σ.property ⟨x, hx, rfl⟩
  change Δ.affineChartι R σ ≫ (Δ.torusTranslationIso R χ).hom ≫ f.schemeMap R =
    Δ.affineChartι R σ ≫ f.schemeMap R ≫ (Ψ.torusTranslationIso R χ).hom
  rw [Δ.affineChartι_comp_torusTranslationIso_hom_assoc R χ σ,
    f.affineChartι_comp_schemeMap_of_mapsTo R σ τ hmaps,
    reassoc_of% (f.affineChartι_comp_schemeMap_of_mapsTo R σ τ hmaps),
    Ψ.affineChartι_comp_torusTranslationIso_hom R χ τ, coneChartMap_def,
    IsIntegralLattice.affineChartTranslationIso_hom,
    IsIntegralLattice.affineChartTranslationIso_hom,
    ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg CommRingCat.ofHom
  let a := coneChartRingMap R Δ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hmaps
  have ha : a = mapDomainAlgHom R R (dualSemigroupMap Δ.lattice Ψ.lattice
      f.latticeMap f.realMap f.map_lattice hmaps) :=
    AlgHom.toRingHom_injective (coneChartRingMap_toRingHom R Δ.lattice Ψ.lattice
      f.latticeMap f.realMap f.map_lattice hmaps)
  let tσ := (charTwist (χ.comp (dualSemigroup Δ.lattice σ.val).subtype.toMultiplicative)).toAlgHom
  let tτ := (charTwist (χ.comp (dualSemigroup Ψ.lattice τ.val).subtype.toMultiplicative)).toAlgHom
  change (tσ.comp a).toRingHom = (a.comp tτ).toRingHom
  apply congrArg AlgHom.toRingHom
  unfold tσ tτ
  rw [charTwist_toAlgHom, charTwist_toAlgHom, ha]
  rw [← mapDomainAlgHom_comp_charTwistAlgHom]
  congr 2
  ext x
  simp [f]

end TauCeti.Toric.Fan.IsSubdivision
