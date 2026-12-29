/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage

/-! # Graph lines over a field via finite support and Euler characteristic -/

public section

universe u

open CategoryTheory Limits TopologicalSpace Order TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (M : X.Modules)

variable [LocallyOfFiniteType (X ↘ Spec (.of k))] [M.IsQuasicoherent] [M.IsFiniteType]

/-- Over a field a coherent sheaf is the direct image of a line on a
rational point exactly when it has finite support and Euler characteristic one. -/
theorem graphLineProperty_iff_finite_stalkSupport_and_eulerCharBelow_eq_one (n : ℕ) :
    (X ↘ Spec (.of k)).graphLineProperty (Core.mk M) ↔
      M.stalkSupport.Finite ∧ eulerCharBelow k X M (n + 1) = 1 := by
  let f := X ↘ Spec (.of k)
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  let hM := fun U : X.affineOpens ↦ M.finite_sections_of_isAffineOpen _ U.property
  constructor
  · intro hg
    have := hg.isIso_support hM
    let i := (M.annihilator hM).subschemeι
    have : Finite (M.annihilator hM).subscheme := Finite.of_injective (i ≫ f)
      (asIso (i ≫ f)).hom.homeomorph.injective
    have h : M.stalkSupport.Finite := by
      rw [← M.range_subschemeι_annihilator hM]
      exact Set.finite_range _
    exact ⟨h, (M.isInvertible_pushforward_iff_eulerCharBelow_eq_one k h n).mp
      hg.isInvertible_pushforward⟩
  · rintro ⟨h, hχ⟩
    have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
    have := M.isFinite_subschemeι_annihilator_comp hM f
      (h.subset fun _ hx ↦ mem_stalkSupport.mpr hx)
    exact (f.graphLineProperty_iff _).mpr ⟨inferInstance, hM, inferInstance,
      (M.isInvertible_pushforward_iff_eulerCharBelow_eq_one k h n).mpr hχ⟩


end AlgebraicGeometry.Scheme.Modules
