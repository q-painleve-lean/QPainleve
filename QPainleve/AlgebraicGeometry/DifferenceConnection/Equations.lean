/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Sections
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Regular
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.Intertwiner
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import QPainleve.RingTheory.TensorProduct.CentralBaseChange.FiniteEquations
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-! # Equations for regular horizontal maps on a pair of opens

We compare the two paths around the square of restrictions and shifts.
Scalar extension below concerns these spaces of sections and the given
parameters. It does not identify a bundle Hom after geometric base change.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct LinearMap

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf Scheme.Modules

universe u v

attribute [local instance] Scheme.Modules.sectionsBaseModule Scheme.algebraOfOver
  Scheme.Modules.isScalarTower_sectionsBaseModule

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [σ.hom.IsOver (Spec (.of R))]
    (A B : RationalDifferenceConnection σ) {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ σ.hom ⁻¹ᵁ U)
    (hA : ∀ x ∈ V, Set.MapsTo A.toFrobeniusModule.obj.frobenius
      (A.bundle.localLattice (σ.hom x)) (A.bundle.localLattice x))
    (hB : ∀ x ∈ V, Set.MapsTo B.toFrobeniusModule.obj.frobenius
      (B.bundle.localLattice (σ.hom x)) (B.bundle.localLattice x))

/-- The difference between shifting after a bundle map and applying
the bundle map after shifting. -/
def horizontalDefect :
    (A.bundle.obj ⟶ B.bundle.obj) →ₗ[R] Γ(A.bundle.obj, U) →ₗ[R] Γ(B.bundle.obj, V) :=
  (appBaseLinearMap R U).compr₂ (B.frobeniusSectionsₗ h hB R) -
    (appBaseLinearMap R V).compl₁₂ LinearMap.id (A.frobeniusSectionsₗ h hA R)

@[simp]
theorem horizontalDefect_apply (f : A.bundle.obj ⟶ B.bundle.obj) (s : Γ(A.bundle.obj, U)) :
    horizontalDefect R A B h hA hB f s =
      B.frobeniusSections h hB (f.app U s) - f.app V (A.frobeniusSections h hA s) := by
  simp [horizontalDefect]

/-- The defect is semilinear in the section, with the same twist for all bundle maps. -/
theorem horizontalDefect_smul (f : A.bundle.obj ⟶ B.bundle.obj) (a : Γ(X, U))
    (s : Γ(A.bundle.obj, U)) :
    horizontalDefect R A B h hA hB f (a • s) =
      σ.hom.appLE U V h a • horizontalDefect R A B h hA hB f s := by
  simp only [horizontalDefect_apply, ← Scheme.Modules.Hom.appₗ_apply, map_smulₛₗ, smul_sub]
  rfl

/-- The kernel does not depend on either open. -/
theorem ker_horizontalDefect
    (hs : Submodule.span X.functionField (Set.range (A.bundle.sectionsToGenericFiber U)) = ⊤) :
    ker (horizontalDefect R A B h hA hB) = horizontalMaps R A B := by
  refine Submodule.ext fun f ↦ ?_
  rw [mem_ker, mem_horizontalMaps_iff_semiconj, LinearMap.ext_iff,
    semiconj_genericFiber_map_iff (ObjectProperty.homMk f : A.bundle ⟶ B.bundle) hs
      (A.sectionsToGenericFiber_frobeniusSections h hA)
      (B.sectionsToGenericFiber_frobeniusSections h hB)]
  refine forall_congr' fun s ↦ ?_
  rw [horizontalDefect_apply, LinearMap.zero_apply, sub_eq_zero]
  exact eq_comm

variable {P : Type*} [AddCommGroup P] [Module R P] (e : P →ₗ[R] (A.bundle.obj ⟶ B.bundle.obj))

/-- For an extended parameter the defect vanishes precisely when the
two extended section maps form a commuting square with the shifts. -/
theorem baseChange₂_horizontalDefect_eq_zero_iff
    (S : Type*) [CommRing S] [Algebra R S] (z : S ⊗[R] P) :
    ((horizontalDefect R A B h hA hB).comp e).baseChange₂ S z = 0 ↔
      ((B.frobeniusSectionsₗ h hB R).baseChange S).comp
        (((appBaseLinearMap R U).comp e).baseChange₂ S z) =
      (((appBaseLinearMap R V).comp e).baseChange₂ S z).comp
        ((A.frobeniusSectionsₗ h hA R).baseChange S) := by
  simp only [horizontalDefect, baseChange₂_comp, baseChange₂_sub, baseChange₂_compr₂,
    baseChange₂_compl₁₂, baseChange_id, LinearMap.comp_apply]
  let : AddCommGroup (S ⊗[R] Γ(A.bundle.obj, U) →ₗ[S] S ⊗[R] Γ(B.bundle.obj, V)) :=
    inferInstance
  apply sub_eq_zero

/-- After flat extension the solutions are the extension of the horizontal
parameters, even for an infinite parameter module. -/
theorem ker_baseChange₂_horizontalDefect
    [Module.Finite Γ(X, U) Γ(A.bundle.obj, U)]
    (hs : Submodule.span X.functionField (Set.range (A.bundle.sectionsToGenericFiber U)) = ⊤)
    (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S] :
    ker (((horizontalDefect R A B h hA hB).comp e).baseChange₂ S) =
      ((horizontalMaps R A B).comap e).baseChange S := by
  let : Algebra Γ(X, U) Γ(X, V) := (σ.hom.appLE U V h).hom.toAlgebra
  have := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R σ.hom U V h
  let ρ := IsScalarTower.toAlgHom R Γ(X, U) Γ(X, V)
  rw [ker_baseChange₂_of_flat_of_semilinear S _ (σ := ρ)
    (fun p ↦ horizontalDefect_smul R A B h hA hB (e p)), ker_comp,
    ker_horizontalDefect R A B h hA hB hs]

/-- Flat base change of the horizontal kernel on an affine source. -/
theorem ker_baseChange₂_horizontalDefect_of_isAffineOpen (hU : IsAffineOpen U)
    (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S] :
    ker (((horizontalDefect R A B h hA hB).comp e).baseChange₂ S) =
      ((horizontalMaps R A B).comap e).baseChange S := by
  have := A.bundle.obj.finite_sections_of_isAffineOpen U hU
  exact ker_baseChange₂_horizontalDefect R A B h hA hB e
    (A.bundle.span_range_sectionsToGenericFiber_eq_top U hU) S

/-- A single finite list of scalar equations detects the commuting square
over every test algebra, without assuming that the test algebra is flat.
Only the image of the defects must be finite over the base ring. -/
theorem exists_baseChange_apply_eq_zero_iff_horizontal
    [Module.Finite Γ(X, U) Γ(A.bundle.obj, U)]
    [Module.Projective R Γ(B.bundle.obj, V)]
    [Module.Finite R ((horizontalDefect R A B h hA hB).comp e).range] :
    ∃ (n : ℕ) (d : P →ₗ[R] Fin n → R), ∀ (S : Type v) [CommRing S] [Algebra R S]
      (z : S ⊗[R] P), d.baseChange S z = 0 ↔
      ((B.frobeniusSectionsₗ h hB R).baseChange S).comp
        (((appBaseLinearMap R U).comp e).baseChange₂ S z) =
      (((appBaseLinearMap R V).comp e).baseChange₂ S z).comp
        ((A.frobeniusSectionsₗ h hA R).baseChange S) := by
  let : Algebra Γ(X, U) Γ(X, V) := (σ.hom.appLE U V h).hom.toAlgebra
  have := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R σ.hom U V h
  let ρ := IsScalarTower.toAlgHom R Γ(X, U) Γ(X, V)
  obtain ⟨n, d, hd⟩ :=
    ((horizontalDefect R A B h hA hB).comp e).exists_baseChange_apply_eq_zero_iff_of_semilinear
      (σ := ρ) (fun p ↦ horizontalDefect_smul R A B h hA hB (e p))
  exact ⟨n, d, fun S _ _ z ↦ (hd S z).trans
    (baseChange₂_horizontalDefect_eq_zero_iff R A B h hA hB e S z)⟩

/-- Over a flat test algebra any presentation of the original kernel
detects the same square, independently of the opens used to obtain it. -/
theorem baseChange_apply_eq_zero_iff_horizontal_of_flat
    [Module.Finite Γ(X, U) Γ(A.bundle.obj, U)]
    (hs : Submodule.span X.functionField (Set.range (A.bundle.sectionsToGenericFiber U)) = ⊤)
    {Q : Type*} [AddCommGroup Q] [Module R Q] (d : P →ₗ[R] Q)
    (hd : ker d = (horizontalMaps R A B).comap e)
    (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S] (z : S ⊗[R] P) :
    d.baseChange S z = 0 ↔
      ((B.frobeniusSectionsₗ h hB R).baseChange S).comp
        (((appBaseLinearMap R U).comp e).baseChange₂ S z) =
      (((appBaseLinearMap R V).comp e).baseChange₂ S z).comp
        ((A.frobeniusSectionsₗ h hA R).baseChange S) := by
  rw [← baseChange₂_horizontalDefect_eq_zero_iff, ← mem_ker, ← mem_ker,
    ker_baseChange_of_flat, hd, ker_baseChange₂_horizontalDefect R A B h hA hB e hs]

/-- On an affine source any kernel presentation detects the square after flat base change. -/
theorem baseChange_apply_eq_zero_iff_horizontal_of_flat_of_isAffineOpen (hU : IsAffineOpen U)
    {Q : Type*} [AddCommGroup Q] [Module R Q] (d : P →ₗ[R] Q)
    (hd : ker d = (horizontalMaps R A B).comap e)
    (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S] (z : S ⊗[R] P) :
    d.baseChange S z = 0 ↔
      ((B.frobeniusSectionsₗ h hB R).baseChange S).comp
        (((appBaseLinearMap R U).comp e).baseChange₂ S z) =
      (((appBaseLinearMap R V).comp e).baseChange₂ S z).comp
        ((A.frobeniusSectionsₗ h hA R).baseChange S) := by
  have := A.bundle.obj.finite_sections_of_isAffineOpen U hU
  exact baseChange_apply_eq_zero_iff_horizontal_of_flat R A B h hA hB e
    (A.bundle.span_range_sectionsToGenericFiber_eq_top U hU) d hd S z

section Proper

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [σ.hom.IsOver (Spec (.of k))]

/-- When horizontal maps have finite codimension, a single independent system of scalar
equations works over every test algebra and every admissible pair of opens whose
source sections are finite over the coordinate ring and span the generic fiber. -/
theorem exists_surjective_ker_eq_horizontalMaps_of_finite_quotient
    [Module.Finite k ((A.bundle.obj ⟶ B.bundle.obj) ⧸ horizontalMaps k A B)] :
    ∃ (n : ℕ) (d : (A.bundle.obj ⟶ B.bundle.obj) →ₗ[k] Fin n → k),
      Function.Surjective d ∧ ker d = horizontalMaps k A B ∧
      ∀ (U V : X.Opens) [Nonempty U] [Nonempty V]
        [Module.Finite Γ(X, U) Γ(A.bundle.obj, U)],
        Submodule.span X.functionField (Set.range (A.bundle.sectionsToGenericFiber U)) = ⊤ →
        ∀ (h : V ≤ σ.hom ⁻¹ᵁ U)
          (hA : ∀ x ∈ V, Set.MapsTo A.toFrobeniusModule.obj.frobenius
            (A.bundle.localLattice (σ.hom x)) (A.bundle.localLattice x))
          (hB : ∀ x ∈ V, Set.MapsTo B.toFrobeniusModule.obj.frobenius
            (B.bundle.localLattice (σ.hom x)) (B.bundle.localLattice x))
          (S : Type v) [CommRing S] [Algebra k S] (z : S ⊗[k] (A.bundle.obj ⟶ B.bundle.obj)),
        d.baseChange S z = 0 ↔
          ((B.frobeniusSectionsₗ h hB k).baseChange S).comp
            ((appBaseLinearMap k U).baseChange₂ S z) =
          ((appBaseLinearMap k V).baseChange₂ S z).comp
            ((A.frobeniusSectionsₗ h hA k).baseChange S) := by
  let L := horizontalMaps k A B
  let b := (Module.finBasis k ((A.bundle.obj ⟶ B.bundle.obj) ⧸ L)).equivFun
  let d := b.toLinearMap.comp L.mkQ
  have hd : ker d = L := by
    unfold d
    rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
  refine ⟨_, d, b.surjective.comp L.mkQ_surjective, hd, ?_⟩
  intro U V _ _ _ hs h hA hB S _ _ z
  simpa only [LinearMap.comp_id] using
    baseChange_apply_eq_zero_iff_horizontal_of_flat k A B h hA hB LinearMap.id hs d
      (by rw [Submodule.comap_id, hd]) S z

/-- On a proper scheme over a field a single independent system of scalar
equations on all regular bundle maps works on every pair of admissible opens
and over every test algebra. Its size is the codimension of the horizontal maps.
The opens can in particular be chosen by avoiding both singular supports. -/
theorem exists_surjective_ker_eq_horizontalMaps_of_isProper
    [IsProper (X ↘ Spec (.of k))] :
    ∃ (n : ℕ) (d : (A.bundle.obj ⟶ B.bundle.obj) →ₗ[k] Fin n → k),
      Function.Surjective d ∧ ker d = horizontalMaps k A B ∧
      ∀ (U V : X.Opens) [Nonempty U] [Nonempty V], IsAffineOpen U →
        ∀ (h : V ≤ σ.hom ⁻¹ᵁ U)
          (hA : ∀ x ∈ V, Set.MapsTo A.toFrobeniusModule.obj.frobenius
            (A.bundle.localLattice (σ.hom x)) (A.bundle.localLattice x))
          (hB : ∀ x ∈ V, Set.MapsTo B.toFrobeniusModule.obj.frobenius
            (B.bundle.localLattice (σ.hom x)) (B.bundle.localLattice x))
          (S : Type v) [CommRing S] [Algebra k S] (z : S ⊗[k] (A.bundle.obj ⟶ B.bundle.obj)),
        d.baseChange S z = 0 ↔
          ((B.frobeniusSectionsₗ h hB k).baseChange S).comp
            ((appBaseLinearMap k U).baseChange₂ S z) =
          ((appBaseLinearMap k V).baseChange₂ S z).comp
            ((A.frobeniusSectionsₗ h hA k).baseChange S) := by
  have := Scheme.Modules.moduleFinite_hom_of_isProper k A.bundle.obj B.bundle.obj
  obtain ⟨n, d, hd, hk, he⟩ :=
    exists_surjective_ker_eq_horizontalMaps_of_finite_quotient.{u, v} A B k
  refine ⟨n, d, hd, hk, ?_⟩
  intro U V _ _ hU
  have := A.bundle.obj.finite_sections_of_isAffineOpen U hU
  exact he U V (A.bundle.span_range_sectionsToGenericFiber_eq_top U hU)

end Proper

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
