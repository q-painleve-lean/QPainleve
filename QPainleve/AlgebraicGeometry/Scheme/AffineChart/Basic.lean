/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.OpenImmersion.Image
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-! # The coordinate action on sections over an affine chart -/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X : Scheme.{u}} {A : Type u} [CommRing A] (j : Spec (.of A) ⟶ X)
    [IsOpenImmersion j]

/-- View the coordinate ring of an affine chart as the functions on its image. -/
def chartRingEquiv : A ≃+* Γ(X, j ''ᵁ ⊤) :=
  ((j.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm

theorem chartRingEquiv_apply (a : A) :
    j.chartRingEquiv a = (j.appIso ⊤).inv ((Scheme.ΓSpecIso (.of A)).inv a) := by
  rw [chartRingEquiv]
  rfl

theorem chartRingEquiv_symm_apply (a : Γ(X, j ''ᵁ ⊤)) :
    j.chartRingEquiv.symm a = (Scheme.ΓSpecIso (.of A)).hom ((j.appIso ⊤).hom a) := by
  rw [chartRingEquiv]
  rfl

variable {R : Type u} [CommRing R] [Algebra R A] [X.Over (Spec (.of R))]
    (hj : j ≫ (X ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom (algebraMap R A)))

include hj in
/-- Coordinates from the base act by the structure morphism. -/
theorem chartRingEquiv_algebraMap (r : R) :
    j.chartRingEquiv (algebraMap R A r) =
      (X.baseRingToStructurePresheaf R).app (Opposite.op (j ''ᵁ ⊤)) r := by
  apply j.chartRingEquiv.symm.injective
  rw [RingEquiv.symm_apply_apply, chartRingEquiv_symm_apply,
    Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply,
    Scheme.ΓSpecIso_appIso_hom_appLE _ _ _ hj, Iso.inv_hom_id_apply]
  rfl

include hj in
/-- The chart action on module sections extends their given base-ring action. -/
theorem isScalarTower_sections_chartRingEquiv (M : X.Modules) :
    letI := Scheme.Modules.sectionsBaseModule R M (j ''ᵁ ⊤)
    letI := Module.compHom Γ(M, j ''ᵁ ⊤) j.chartRingEquiv.toRingHom
    IsScalarTower R A Γ(M, j ''ᵁ ⊤) := by
  let := Scheme.Modules.sectionsBaseModule R M (j ''ᵁ ⊤)
  let := Module.compHom Γ(M, j ''ᵁ ⊤) j.chartRingEquiv.toRingHom
  refine IsScalarTower.of_algebraMap_smul fun r x ↦ ?_
  exact congrArg (· • x) (j.chartRingEquiv_algebraMap hj r)

end AlgebraicGeometry.Scheme.Hom
