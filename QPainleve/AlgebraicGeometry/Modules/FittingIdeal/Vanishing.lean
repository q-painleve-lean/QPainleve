/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.FiberRank
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# Testing generation after a jointly surjective family of pullbacks

The zeroth Fitting ideal detects whether a finite-type quasi-coherent module
vanishes, hence whether a presentation is surjective. A unit ideal after
pullback is equivalent to missing the support, so the test works without
flatness of the family, including over a nonreduced base.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A finite-type quasi-coherent module vanishes precisely when its zeroth
Fitting ideal is the unit ideal. -/
@[simp]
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

variable {Y T : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N)
    [(cokernel φ).IsQuasicoherent] [(cokernel φ).IsFiniteType]

/-- The cokernel's zeroth Fitting ideal detects surjectivity of a sheaf map. -/
@[simp high]
theorem Hom.fittingIdeal_cokernel_zero_eq_top_iff :
    (cokernel φ).fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 0 =
      ⊤ ↔ Epi φ :=
  (fittingIdeal_zero_eq_top_iff _).trans (Preadditive.epi_iff_isZero_cokernel φ).symm

/-- The open where a map is epic. Only the cokernel must be quasicoherent
of finite type. Neither term of the map has to be finite. -/
def Hom.epiLocus : Y.Opens :=
  (cokernel φ).fiberRankLELocus 0

/-- The epic locus is the open of fibres with zero-dimensional cokernel. -/
theorem Hom.epiLocus_eq_fiberRankLELocus :
    φ.epiLocus = (cokernel φ).fiberRankLELocus 0 := by rfl

/-- The epic locus is the complement of the support of the zeroth Fitting ideal. -/
theorem Hom.epiLocus_def :
    φ.epiLocus = ((cokernel φ).fittingIdeal
      (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 0).support.compl := by
  rw [epiLocus_eq_fiberRankLELocus, fiberRankLELocus_def]

/-- Any presentation of the pulled obstruction defines the same open.
The maps presenting it may have different sources and targets. -/
theorem Hom.epiLocus_eq_preimage (g : T ⟶ Y) {M' N' : T.Modules} (ψ : M' ⟶ N')
    [(cokernel ψ).IsQuasicoherent] [(cokernel ψ).IsFiniteType]
    (e : (pullback g).obj (cokernel φ) ≅ cokernel ψ) :
    ψ.epiLocus = g ⁻¹ᵁ φ.epiLocus := by
  rw [epiLocus_eq_fiberRankLELocus, epiLocus_eq_fiberRankLELocus]
  exact fiberRankLELocus_eq_preimage _ 0 g e

/-- An arbitrary test scheme lands in the open exactly when the
pullback of the map is surjective. -/
theorem Hom.epi_pullback_iff (g : T ⟶ Y) :
    Epi ((pullback g).map φ) ↔ Set.range g ⊆ φ.epiLocus := by
  rw [epiLocus_def, Preadditive.epi_iff_isZero_cokernel,
    ← (PreservesCokernel.iso (pullback g) φ).isZero_iff,
    ← fittingIdeal_zero_eq_top_iff, fittingIdeal_pullback, IdealSheafData.comap_eq_top_iff,
    Scheme.Hom.preimage_eq_top_iff_range_subset]

/-- At a point, membership is equivalent to surjectivity on the residue field fibre. -/
theorem Hom.mem_epiLocus_iff (y : Y) :
    y ∈ φ.epiLocus ↔ Epi ((pullback (Y.fromSpecResidueField y)).map φ) := by
  rw [epi_pullback_iff, Scheme.range_fromSpecResidueField, Set.singleton_subset_iff]
  rfl

/-- The locus is the whole scheme precisely when the original map is epic. -/
@[simp] theorem Hom.epiLocus_eq_top_iff : φ.epiLocus = ⊤ ↔ Epi φ := by
  let I := (cokernel φ).fittingIdeal
    (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 0
  have h := I.comap_eq_top_iff (𝟙 Y)
  rw [IdealSheafData.comap_id, Scheme.Hom.id_preimage] at h
  rw [epiLocus_def]
  exact h.symm.trans (Hom.fittingIdeal_cokernel_zero_eq_top_iff φ)

/-- A family whose images contain a specialization of each point
detects epimorphy when the cokernel is quasicoherent of finite type. -/
theorem Hom.epi_of_forall_epi_pullback_of_specializes
    {ι : Type*} {Z : ι → Scheme.{u}} (p : ∀ i, Z i ⟶ Y)
    (hp : ∀ y : Y, ∃ i, ∃ z : Z i, y ⤳ p i z)
    (h : ∀ i, Epi ((pullback (p i)).map φ)) : Epi φ := by
  rw [← epiLocus_eq_top_iff]
  refine top_le_iff.mp fun y _ ↦ ?_
  obtain ⟨i, z, hz⟩ := hp y
  exact hz.mem_open φ.epiLocus.isOpen ((epi_pullback_iff φ (p i)).mp (h i) ⟨z, rfl⟩)

/-- A jointly surjective family detects epimorphy when the cokernel
is quasicoherent of finite type. The testing maps need not be flat. -/
theorem Hom.epi_of_forall_epi_pullback_of_jointlySurjective
    {ι : Type*} {Z : ι → Scheme.{u}} (p : ∀ i, Z i ⟶ Y)
    (hp : ∀ y : Y, ∃ i, ∃ z : Z i, p i z = y)
    (h : ∀ i, Epi ((pullback (p i)).map φ)) : Epi φ := by
  refine epi_of_forall_epi_pullback_of_specializes φ p (fun y ↦ ?_) h
  obtain ⟨i, z, rfl⟩ := hp y
  exact ⟨i, z, specializes_refl _⟩

end AlgebraicGeometry.Scheme.Modules
