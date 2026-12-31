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
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
universe u

namespace TauCeti.AlgebraicGeometry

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

/-- If the two pieces have no first cohomology and their intersection
has no sections, first cohomology vanishes on the whole scheme. -/
theorem subsingleton_cohomology_one_of_subsingleton_inf
    (hUV : U ⊔ V = ⊤) (h : Subsingleton Γ(M, U ⊓ V))
    (hU : Subsingleton (cohomologyOn M 1 U)) (hV : Subsingleton (cohomologyOn M 1 V)) :
    Subsingleton (Cohomology M 1) :=
  (mayerVietorisBoundaryLinear_surjective M U V hUV hU hV).subsingleton

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- The two restriction maps identify degree-zero cohomology over the
base ring with the product of the sections on the two opens. -/
noncomputable def cohomologyZeroProdEquivOfSubsingletonInf (hUV : U ⊔ V = ⊤)
    (h : Subsingleton Γ(M, U ⊓ V)) :
    Cohomology M 0 ≃ₗ[R] (((sectionsBasePresheafFunctor R).obj M).obj (op U)) ×
      (((sectionsBasePresheafFunctor R).obj M).obj (op V)) := by
  let : ∀ W, Algebra R Γ(X, W) := X.algebraOfOver R
  let : ∀ W, Module R Γ(M, W) := sectionsBaseModule R M
  have := isScalarTower_sections R M
  have := isScalarTower_cohomology R X M 0
  exact (LinearEquiv.ofBijective _
    (bijective_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv
      M hUV h)).restrictScalars R

/-- The two coordinates are the restrictions of the corresponding global section. -/
@[simp] theorem cohomologyZeroProdEquivOfSubsingletonInf_apply
    (hUV : U ⊔ V = ⊤) (h : Subsingleton Γ(M, U ⊓ V)) (x : Cohomology M 0) :
    cohomologyZeroProdEquivOfSubsingletonInf M R hUV h x =
      (M.presheaf.map U.leTop.op (M.cohomologyZeroLinearEquiv x),
        M.presheaf.map V.leTop.op (M.cohomologyZeroLinearEquiv x)) := by
  exact mayerVietorisSectionsRestrictionLinear_apply M U V _

/-- Gluing recovers the first section on restriction to the first open. -/
@[simp] theorem cohomologyZeroProdEquivOfSubsingletonInf_symm_left
    (hUV : U ⊔ V = ⊤) (h : Subsingleton Γ(M, U ⊓ V))
    (p : (((sectionsBasePresheafFunctor R).obj M).obj (op U)) ×
      (((sectionsBasePresheafFunctor R).obj M).obj (op V))) :
    M.presheaf.map U.leTop.op (cohomologyZeroEquiv M
      ((cohomologyZeroProdEquivOfSubsingletonInf M R hUV h).symm p)) = p.1 := by
  simpa only [cohomologyZeroProdEquivOfSubsingletonInf_apply, cohomologyZeroLinearEquiv_apply]
    using! congrArg Prod.fst
      ((cohomologyZeroProdEquivOfSubsingletonInf M R hUV h).apply_symm_apply p)

/-- Gluing recovers the second section on restriction to the second open. -/
@[simp] theorem cohomologyZeroProdEquivOfSubsingletonInf_symm_right
    (hUV : U ⊔ V = ⊤) (h : Subsingleton Γ(M, U ⊓ V))
    (p : (((sectionsBasePresheafFunctor R).obj M).obj (op U)) ×
      (((sectionsBasePresheafFunctor R).obj M).obj (op V))) :
    M.presheaf.map V.leTop.op (cohomologyZeroEquiv M
      ((cohomologyZeroProdEquivOfSubsingletonInf M R hUV h).symm p)) = p.2 := by
  simpa only [cohomologyZeroProdEquivOfSubsingletonInf_apply, cohomologyZeroLinearEquiv_apply]
    using! congrArg Prod.snd
      ((cohomologyZeroProdEquivOfSubsingletonInf M R hUV h).apply_symm_apply p)

end TauCeti.AlgebraicGeometry
