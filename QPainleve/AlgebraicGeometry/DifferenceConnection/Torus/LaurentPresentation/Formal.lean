/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.LaurentPresentation.Equivalence
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Algebraization.Basic

/-! # Prescribing formal lattices on the Laurent sections of a relative connection -/

public noncomputable section

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open QPainleve.AlgebraicGeometry.projectiveLine

namespace QPainleve.AlgebraicGeometry.projectiveLine.LaurentPresentation

universe u

variable {R : Type u} [CommRing R] {q : Rˣ}

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "aff" => IsAffineOpen.inf (isAffineOpen_basicOpen_coord R 0)
  (isAffineOpen_basicOpen_coord R 1)

attribute [local instance] Scheme.algebraOfOver

variable {I : (projectiveLine R).IdealSheafData} (hI : I.support.compl =
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))
    (E : RelativeDifferenceConnection (qShift R q).hom I)

open scoped TorusAtZero

local notation "M" => E.sheaf.obj
local notation "H" => Γ(M, U)
local notation "orig" => Functor.obj (restriction q hI) E

local instance : Module.Finite Γ(P, U) H :=
  have := E.sheaf.property.2
  ((M).isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.sheaf.property U aff).1

local instance : Module.Projective Γ(P, U) H :=
  have := E.sheaf.property.2
  ((M).isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.sheaf.property U aff).2

section Formal

variable (K : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (torusExpansionModule R E.sheaf.obj i))

local notation "poly" => Equiv.symm (formalLatticeEquiv R M) K

/-- Keep the Laurent shift of the connection and prescribe its two formal lattices. -/
@[expose] def formalPresentation : LaurentPresentation.{u, u} q :=
  { orig with lattices := (formalLatticeEquiv R M).symm K }

local notation "Y₀" => formalPresentation hI E K

@[simp] theorem formalPresentation_lattices : (Y₀).lattices = poly := by rfl

@[simp] theorem formalPresentation_shift : (Y₀).shift = (orig).shift := by rfl

/-- The identity on Laurent sections extends uniquely to a horizontal isomorphism
precisely when the prescribed formal lattices are the charts of the connection. -/
theorem existsUnique_iso_glue_formalPresentation_app_eq_iff :
    (∃! φ : glue q hI Y₀ ≅ E, ∀ x, φ.hom.hom.hom.hom.app U x =
      PolynomialLattices.gluedLaurentEquiv poly x) ↔
      ∀ i, formalChart R M i = (K i).toSubmodule := by
  have := E.sheaf.property.2
  have h := existsUnique_iso_glue_app_eq_iff q hI (X := Y₀) E (LinearEquiv.refl R[T;T⁻¹] H)
  refine h.trans ((and_iff_right (show Function.Semiconj (LinearEquiv.refl R[T;T⁻¹] H)
    (Y₀).shift (orig).shift from fun _ ↦ rfl)).trans ?_)
  refine forall_congr' fun i ↦ ?_
  change id '' ((poly).chart i : Set H) = chartRange R M i ↔ _
  rw [Set.image_id]
  constructor
  · intro he
    have hc := toSubmodule_formalLatticeEquiv R M poly i
    rw [Equiv.apply_symm_apply, he, ← formalChart_eq_span] at hc
    exact hc.symm
  · intro he
    ext x
    rw [SetLike.mem_coe, mem_formalLatticeEquiv_symm_chart, ← torusExpansion_mem_formalChart_iff,
      he, ProjectiveLattice.mem_toSubmodule]

end Formal

end QPainleve.AlgebraicGeometry.projectiveLine.LaurentPresentation
