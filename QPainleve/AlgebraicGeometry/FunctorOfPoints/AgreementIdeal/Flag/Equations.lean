/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Flag.Basic
import QPainleve.LinearAlgebra.Dual.FinitePresentation

/-! # Finite presentations of agreement with flags -/

public section

open CategoryTheory Module Function

universe u v w

namespace LinearMap.PresentsFlaggedAgreement

variable {R : Type u} [CommRing R] {F : CommAlgCat.{v} R ⥤ Type w}
    {A : CommAlgCat.{v} R} {x y : F.obj A}
    {M N X Y ι : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    {V W : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module A (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]
    {d : M →ₗ[A] N} {a : M →ₗ[A] X →ₗ[A] Y} {b : ∀ i, M →ₗ[A] V i →ₗ[A] W i}
    {P : ∀ i, Submodule A (V i)} {Q : ∀ i, Submodule A (W i)}
    [Projective A N] [∀ i, Projective A (W i ⧸ Q i)]
    (h : d.PresentsFlaggedAgreement a b P Q x y)

local notation "D" => range d.dualMap ⊔ ⨆ i, inclusionRelations (b i) (P i) (Q i)

include h

/-- A projective presentation of the combined relation module encodes
the flagged agreement test by a single system of equations. -/
theorem presentsAgreement_of_range_dualMap_eq
    {N' : Type*} [AddCommGroup N'] [Module A N'] [Projective A N'] {e : M →ₗ[A] N'}
    (he : range e.dualMap = D) : e.PresentsAgreement a x y := by
  rw [presentsAgreement_iff]
  intro B f
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  dsimp only
  rw [(presentsFlaggedAgreement_iff _ _ _ _ _).mp h f]
  simp_rw [d.mem_ker_baseChange_iff_of_range_dualMap_eq_sup_inclusionRelations b P Q he,
    and_assoc, and_comm (a := ∀ i : ι, _)]

/-- With finitely generated relations the flags can be absorbed into
finite free equations. Their kernel remains a subspace of the original
kernel after every base change. -/
theorem exists_presentsAgreement_of_fg (hf : (D).FG) :
    ∃ (n : ℕ) (e : M →ₗ[A] Fin n → A), e.PresentsAgreement a x y ∧
      ∀ (T : Type v) [CommRing T] [Algebra A T], ker (e.baseChange T) ≤ ker (d.baseChange T) := by
  obtain ⟨n, e, he⟩ := hf.exists_range_dualMap_eq
  refine ⟨n, e, h.presentsAgreement_of_range_dualMap_eq he, fun T _ _ t ht ↦ ?_⟩
  exact ((d.mem_ker_baseChange_iff_of_range_dualMap_eq_sup_inclusionRelations b P Q he t).mp ht).1

/-- Finite generation of the stages suffices for finitely many flags
on a finite parameter module. The targets of the original equations
and the stage quotients need only be projective. -/
theorem exists_presentsAgreement [Finite ι] [Module.Finite A M] (hp : ∀ i, (P i).FG) :
    ∃ (n : ℕ) (e : M →ₗ[A] Fin n → A), e.PresentsAgreement a x y ∧
      ∀ (T : Type v) [CommRing T] [Algebra A T], ker (e.baseChange T) ≤ ker (d.baseChange T) := by
  apply h.exists_presentsAgreement_of_fg
  exact d.fg_range_dualMap.sup (Submodule.fg_iSup _ fun i ↦
    (b i).fg_inclusionRelations_of_projective _ _ (hp i) fun _ _ ↦ inferInstance)

end LinearMap.PresentsFlaggedAgreement
