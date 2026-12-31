/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear

/-! # Two-open covers with no sections on the overlap -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}

/-- If there are no sections on the overlap, every pair of sections on
the two opens comes from a unique degree-zero cohomology class. -/
theorem bijective_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv
    (hUV : U ⊔ V = ⊤) (h : Subsingleton Γ(M, U ⊓ V)) :
    Function.Bijective ((mayerVietorisSectionsRestrictionLinear M U V).comp
      M.cohomologyZeroLinearEquiv.toLinearMap) :=
  ⟨mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective M U V hUV,
    fun x ↦ (exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv
      M U V hUV x).mp (h.elim ..)⟩

/-- Restriction identifies degree-zero cohomology with the product of the
two section modules, linearly over global functions. -/
noncomputable def cohomologyZeroProdEquivOfSubsingletonInf (hUV : U ⊔ V = ⊤)
    (h : Subsingleton Γ(M, U ⊓ V)) :
    Cohomology M 0 ≃ₗ[Γ(X, ⊤)] Γ(M, U) × Γ(M, V) :=
  LinearEquiv.ofBijective _
    (bijective_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv
      M hUV h)

/-- The two coordinates are the restrictions of the corresponding global section. -/
@[simp] theorem cohomologyZeroProdEquivOfSubsingletonInf_apply
    (hUV : U ⊔ V = ⊤) (h : Subsingleton Γ(M, U ⊓ V)) (x : Cohomology M 0) :
    cohomologyZeroProdEquivOfSubsingletonInf M hUV h x =
      (M.presheaf.map U.leTop.op (cohomologyZeroEquiv M x),
        M.presheaf.map V.leTop.op (cohomologyZeroEquiv M x)) := by
  rw [← cohomologyZeroLinearEquiv_apply]
  exact mayerVietorisSectionsRestrictionLinear_apply M U V _

/-- Restricting the glued section to `U` recovers the first component. -/
@[simp] theorem cohomologyZeroProdEquivOfSubsingletonInf_symm_left
    (hUV : U ⊔ V = ⊤) (h : Subsingleton Γ(M, U ⊓ V)) (p : Γ(M, U) × Γ(M, V)) :
    M.presheaf.map U.leTop.op (cohomologyZeroEquiv M
      ((cohomologyZeroProdEquivOfSubsingletonInf M hUV h).symm p)) = p.1 := by
  simpa only [cohomologyZeroProdEquivOfSubsingletonInf_apply]
    using! congrArg Prod.fst ((cohomologyZeroProdEquivOfSubsingletonInf M hUV h).apply_symm_apply p)

/-- Restricting the glued section to `V` recovers the second component. -/
@[simp] theorem cohomologyZeroProdEquivOfSubsingletonInf_symm_right
    (hUV : U ⊔ V = ⊤) (h : Subsingleton Γ(M, U ⊓ V)) (p : Γ(M, U) × Γ(M, V)) :
    M.presheaf.map V.leTop.op (cohomologyZeroEquiv M
      ((cohomologyZeroProdEquivOfSubsingletonInf M hUV h).symm p)) = p.2 := by
  simpa only [cohomologyZeroProdEquivOfSubsingletonInf_apply]
    using! congrArg Prod.snd ((cohomologyZeroProdEquivOfSubsingletonInf M hUV h).apply_symm_apply p)

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- Over `Spec R`, restriction identifies degree-zero cohomology with the
product of the two section modules as an `R`-module. -/
noncomputable def cohomologyZeroBaseProdEquivOfSubsingletonInf (hUV : U ⊔ V = ⊤)
    (h : Subsingleton Γ(M, U ⊓ V)) :
    Cohomology M 0 ≃ₗ[R]
      ((sectionsBasePresheafFunctor R).obj M).obj (op U) ×
      ((sectionsBasePresheafFunctor R).obj M).obj (op V) := by
  let : ∀ W, Algebra R Γ(X, W) := X.algebraOfOver R
  let : ∀ W, Module R Γ(M, W) := sectionsBaseModule R M
  have := isScalarTower_sections R M
  have := isScalarTower_cohomology R X M 0
  exact (M.cohomologyZeroProdEquivOfSubsingletonInf hUV h).restrictScalars R

/-- The two coordinates are the restrictions of the corresponding global section. -/
@[simp] theorem cohomologyZeroBaseProdEquivOfSubsingletonInf_apply
    (hUV : U ⊔ V = ⊤) (h : Subsingleton Γ(M, U ⊓ V)) (x : Cohomology M 0) :
    cohomologyZeroBaseProdEquivOfSubsingletonInf M R hUV h x =
      (M.presheaf.map U.leTop.op (cohomologyZeroEquiv M x),
        M.presheaf.map V.leTop.op (cohomologyZeroEquiv M x)) :=
  M.cohomologyZeroProdEquivOfSubsingletonInf_apply hUV h x

/-- Restricting the glued section to `U` recovers the first component. -/
@[simp] theorem cohomologyZeroBaseProdEquivOfSubsingletonInf_symm_left
    (hUV : U ⊔ V = ⊤) (h : Subsingleton Γ(M, U ⊓ V)) (p : Γ(M, U) × Γ(M, V)) :
    M.presheaf.map U.leTop.op (cohomologyZeroEquiv M
      ((cohomologyZeroBaseProdEquivOfSubsingletonInf M R hUV h).symm p)) = p.1 :=
  M.cohomologyZeroProdEquivOfSubsingletonInf_symm_left hUV h p

/-- Restricting the glued section to `V` recovers the second component. -/
@[simp] theorem cohomologyZeroBaseProdEquivOfSubsingletonInf_symm_right
    (hUV : U ⊔ V = ⊤) (h : Subsingleton Γ(M, U ⊓ V)) (p : Γ(M, U) × Γ(M, V)) :
    M.presheaf.map V.leTop.op (cohomologyZeroEquiv M
      ((cohomologyZeroBaseProdEquivOfSubsingletonInf M R hUV h).symm p)) = p.2 :=
  M.cohomologyZeroProdEquivOfSubsingletonInf_symm_right hUV h p

end AlgebraicGeometry.Scheme.Modules
