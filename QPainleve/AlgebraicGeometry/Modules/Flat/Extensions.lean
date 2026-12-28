/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.RingTheory.Flat.Extensions

/-! # Extension closure of relative flatness -/

public section

open CategoryTheory CategoryTheory.Limits

open scoped ZeroObject

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (π : X ⟶ S)

/-- Relative flatness as an object property, for use with extensions
and finite (co)products of module sheaves. -/
abbrev flatOver : ObjectProperty X.Modules := fun M ↦ M.IsFlatOver π

instance : (flatOver π).ContainsZero where
  exists_zero := by
    refine ⟨0, isZero_zero _, isFlatOver_iff.mpr fun x ↦ ?_⟩
    have := (isZero_iff_forall_subsingleton_stalk (0 : X.Modules)).mp (isZero_zero _) x
    infer_instance

instance : (flatOver π).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {K} hK h₁ h₃ := by
    apply isFlatOver_iff.mpr
    intro x
    let R := S.presheaf.stalk (π x)
    let A := X.presheaf.stalk x
    let : Algebra R A := (π.stalkMap x).hom.toAlgebra
    let (N : X.Modules) : Module R (N.presheaf.stalk x) := Module.compHom _ (π.stalkMap x).hom
    have (N : X.Modules) : IsScalarTower R A (N.presheaf.stalk x) :=
      IsScalarTower.of_compHom _ _ _
    have := isFlatOver_iff.mp h₁ x
    have := isFlatOver_iff.mp h₃ x
    have := hK.mono_f
    have := hK.epi_g
    have h : Function.Exact ((K.f.stalkₗ x).restrictScalars R)
        ((K.g.stalkₗ x).restrictScalars R) := exact_stalkₗ_of_exact hK.exact x
    exact h.flat_of_injective_of_surjective (K.f.stalkₗ_injective_of_mono x)
      (K.g.stalkₗ_surjective_of_epi x)

instance : (flatOver π).IsClosedUnderIsomorphisms :=
  (flatOver π).isClosedUnderIsomorphisms_of_isClosedUnderExtensions

end AlgebraicGeometry.Scheme.Modules
