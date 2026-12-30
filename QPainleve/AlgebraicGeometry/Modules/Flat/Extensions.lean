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

/-! # Stalkwise and relative flatness in short exact sequences -/

public section

open CategoryTheory CategoryTheory.Limits

open scoped ZeroObject

universe u

open AlgebraicGeometry Scheme.Modules

namespace CategoryTheory.ShortComplex.ShortExact

variable {Y : Scheme.{u}}

/-- The kernel in a short exact sequence is flat wherever the last
two terms are flat. -/
theorem flat_stalk_X₁_of_shortExact {S : ShortComplex Y.Modules} (h : S.ShortExact)
    (x : Y) (h₂ : Module.Flat (Y.presheaf.stalk x) (S.X₂.presheaf.stalk x))
    (h₃ : Module.Flat (Y.presheaf.stalk x) (S.X₃.presheaf.stalk x)) :
    Module.Flat (Y.presheaf.stalk x) (S.X₁.presheaf.stalk x) := by
  have := h.mono_f
  have := h.epi_g
  exact (exact_stalkₗ_of_exact h.exact x).flat_left_of_injective_of_surjective
    (S.f.stalkₗ_injective_of_mono x) (S.g.stalkₗ_surjective_of_epi x)

/-- With relatively flat quotient, relative flatness of the middle term
is equivalent to relative flatness of the kernel. No quasi-coherence is needed. -/
theorem isFlatOver_X₂_iff_of_isFlatOver_X₃ {T : Scheme.{u}} {π : Y ⟶ T}
    {K : ShortComplex Y.Modules} (hK : K.ShortExact) (h₃ : K.X₃.IsFlatOver π) :
    K.X₂.IsFlatOver π ↔ K.X₁.IsFlatOver π := by
  rw [isFlatOver_iff, isFlatOver_iff]
  apply forall_congr'
  intro x
  let R := T.presheaf.stalk (π x)
  let A := Y.presheaf.stalk x
  let : Algebra R A := (π.stalkMap x).hom.toAlgebra
  let (N : Y.Modules) : Module R (N.presheaf.stalk x) := Module.compHom _ (π.stalkMap x).hom
  have (N : Y.Modules) : IsScalarTower R A (N.presheaf.stalk x) :=
    IsScalarTower.of_compHom _ _ _
  have := isFlatOver_iff.mp h₃ x
  have := hK.mono_f
  have := hK.epi_g
  have h : Function.Exact ((K.f.stalkₗ x).restrictScalars R)
      ((K.g.stalkₗ x).restrictScalars R) := exact_stalkₗ_of_exact hK.exact x
  have hi := K.f.stalkₗ_injective_of_mono x
  have hs := K.g.stalkₗ_surjective_of_epi x
  exact ⟨fun _ ↦ h.flat_left_of_injective_of_surjective hi hs,
    fun _ ↦ h.flat_of_injective_of_surjective hi hs⟩

end CategoryTheory.ShortComplex.ShortExact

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
  prop_X₂_of_shortExact hK h₁ h₃ := (hK.isFlatOver_X₂_iff_of_isFlatOver_X₃ h₃).mpr h₁

instance : (flatOver π).IsClosedUnderIsomorphisms :=
  (flatOver π).isClosedUnderIsomorphisms_of_isClosedUnderExtensions

end AlgebraicGeometry.Scheme.Modules
