/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# Testing generation after a jointly surjective family of pullbacks

The zeroth Fitting ideal detects whether a finite-type quasi-coherent module
vanishes, hence whether a presentation is surjective. A unit ideal after
pullback is equivalent to missing the support, so the test works without
flatness of the family, including over a nonreduced base.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A finite-type quasi-coherent module vanishes precisely when its zeroth
Fitting ideal is the unit ideal. -/
theorem fittingIdeal_zero_eq_top_iff (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    M.fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 0 = ⊤ ↔
      IsZero M := by
  constructor
  · intro h
    refine (isZero_iff_subsingleton_sections M).mpr fun V ↦ ⟨fun s t ↦ ?_⟩
    refine sections_ext_of_isAffineOpen fun U hU _ ↦ ?_
    have := finite_sections_of_isAffineOpen M U hU
    have hu := M.fittingIdeal_ideal (fun W ↦ finite_sections_of_isAffineOpen _ W.val W.property)
      0 ⟨U, hU⟩
    rw [h, IdealSheafData.ideal_top, Pi.top_apply, eq_comm,
      TauCeti.fittingIdeal_zero_eq_top_iff] at hu
    exact hu.elim _ _
  · intro h
    apply IdealSheafData.ext
    funext U
    have := finite_sections_of_isAffineOpen M U.val U.property
    rw [fittingIdeal_ideal, IdealSheafData.ideal_top, Pi.top_apply,
      TauCeti.fittingIdeal_zero_eq_top_iff]
    exact (isZero_iff_subsingleton_sections M).mp h _

variable {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] [N.IsFiniteType]

/-- The cokernel's zeroth Fitting ideal detects surjectivity of a sheaf map. -/
theorem Hom.fittingIdeal_cokernel_zero_eq_top_iff (φ : M ⟶ N) :
    (cokernel φ).fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 0 =
      ⊤ ↔ Epi φ := by
  rw [fittingIdeal_zero_eq_top_iff]
  exact ⟨fun h ↦ Abelian.epi_of_cokernel_π_eq_zero φ (h.eq_of_tgt _ _),
    fun _ ↦ IsZero.of_epi_eq_zero _ (cokernel.π_of_epi φ)⟩

/-- Generation of a finite-type quasi-coherent sheaf can be tested after
any jointly surjective family of pullbacks. Neither flatness nor finiteness
of the cover is needed. -/
theorem Hom.epi_of_forall_epi_pullback_of_jointlySurjective (φ : M ⟶ N)
    {ι : Type*} {Y : ι → Scheme.{u}} (p : ∀ i, Y i ⟶ X)
    (hp : ∀ x : X, ∃ i, ∃ y : Y i, p i y = x)
    (h : ∀ i, Epi ((pullback (p i)).map φ)) : Epi φ := by
  rw [← φ.fittingIdeal_cokernel_zero_eq_top_iff, ← IdealSheafData.support_eq_bot_iff]
  apply bot_unique
  intro x hx
  obtain ⟨i, y, rfl⟩ := hp x
  have he := (Hom.fittingIdeal_cokernel_zero_eq_top_iff _).mpr (h i)
  rw [fittingIdeal_cokernel_pullback, IdealSheafData.comap_eq_top_iff] at he
  exact (show _ from (congrArg (fun U : (Y i).Opens ↦ y ∈ U) he).mpr trivial) hx

end AlgebraicGeometry.Scheme.Modules
