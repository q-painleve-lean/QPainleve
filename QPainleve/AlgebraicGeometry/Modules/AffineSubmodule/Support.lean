/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.Restriction
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Affine
import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.Extension

/-! # Extending submodules without changing the quotient support

The support of the affine quotient must have closure inside the open.
This condition is also sufficient and makes the extension unique.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

variable {X : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent]
    (D : M.AffineSubmoduleData) (U : X.affineOpens)

/-- The points on the chart where the subsheaf differs from the ambient
module are exactly the support of the quotient of their sections. -/
theorem inter_stalkSupport_quotient :
    (U.val : Set X) ∩ D.quotient.stalkSupport =
      U.property.fromSpec '' Module.support Γ(X, U) (Γ(M, U) ⧸ D.submodule U) := by
  rw [D.quotient.inter_stalkSupport_eq_image_support U.property,
    (D.sectionsQuotientEquiv U).support_eq]

variable (S : Submodule Γ(X, U) Γ(M, U))

/-- A submodule on an affine chart extends uniquely with the closure of
its quotient support contained in the chart if and only if the original
support has closure there. The quotient need not have finite length. -/
theorem existsUnique_submodule_eq_and_closure_stalkSupport_subset_iff [QuasiCompact U.val.ι] :
    (∃! D : M.AffineSubmoduleData, D.submodule U = S ∧
      closure D.quotient.stalkSupport ⊆ U.val) ↔
    closure (U.property.fromSpec '' Module.support Γ(X, U) (Γ(M, U) ⧸ S)) ⊆ U.val := by
  constructor
  · rintro ⟨D, ⟨rfl, h⟩, -⟩
    rw [← D.inter_stalkSupport_quotient U]
    exact (closure_mono Set.inter_subset_right).trans h
  · intro hs
    obtain ⟨N, _, i, _, hi, hq⟩ := M.exists_mono_range_appₗ_eq_of_isAffineOpen S U.property
    let D := i.affineRange
    have hD : D.submodule U = S := (i.affineRange_submodule U).trans hi
    have h : closure D.quotient.stalkSupport ⊆ U.val := by
      rw [← hD, ← D.inter_stalkSupport_quotient] at hs
      have e := i.affineRangeQuotientIso (h := cokernel.condition i) (cokernelIsCokernel i)
      rw [← stalkSupport_eq_of_iso e] at hq
      exact (closure_minimal hq isClosed_closure).trans hs
    refine ⟨D, ⟨hD, h⟩, ?_⟩
    rintro E ⟨he, hE⟩
    have heq := he.trans hD.symm
    apply AffineSubmoduleData.ext
    funext V
    exact le_antisymm
      ((E.forall_submodule_le_iff_of_closure_stalkSupport_subset D U h).mpr heq.le V)
      ((D.forall_submodule_le_iff_of_closure_stalkSupport_subset E U hE).mpr heq.ge V)

/-- Finite colength on an affine chart of a Jacobson scheme determines
a unique extension which is unchanged off the chart. -/
theorem existsUnique_submodule_eq_and_stalkSupport_subset_of_isFiniteLength
    [JacobsonSpace X] [QuasiCompact U.val.ι] (hS : IsFiniteLength Γ(X, U) (Γ(M, U) ⧸ S)) :
    ∃! D : M.AffineSubmoduleData, D.submodule U = S ∧ D.quotient.stalkSupport ⊆ U.val := by
  have hc := U.property.isClosed_image_support_of_isFiniteLength hS
  have h : closure (U.property.fromSpec '' Module.support Γ(X, U) (Γ(M, U) ⧸ S)) ⊆ U.val := by
    rw [hc.closure_eq]
    exact (Set.image_subset_range _ _).trans U.property.range_fromSpec.le
  obtain ⟨D, ⟨hd, hD⟩, hu⟩ :=
    (existsUnique_submodule_eq_and_closure_stalkSupport_subset_iff U S).mpr h
  refine ⟨D, ⟨hd, subset_closure.trans hD⟩, ?_⟩
  rintro E ⟨he, hE⟩
  rw [← he, ← E.inter_stalkSupport_quotient, Set.inter_eq_self_of_subset_right hE] at h
  exact hu E ⟨he, h⟩

variable (h : D.quotient.stalkSupport ⊆ U.val)
    (hf : IsFiniteLength Γ(X, U) (Γ(M, U) ⧸ D.submodule U))

include h hf in
/-- Neither the ambient module nor its subsheaf needs to be of finite
type for a modification of finite colength to have finite support. -/
theorem finite_stalkSupport_quotient : D.quotient.stalkSupport.Finite :=
  D.quotient.finite_stalkSupport_of_isFiniteLength U.property h
    ((D.sectionsQuotientEquiv U).symm.isFiniteLength hf)

include h hf in
/-- A quotient of finite length on an affine chart and zero outside is
of finite type on a Jacobson scheme. -/
theorem isFiniteType_quotient [JacobsonSpace X] : D.quotient.IsFiniteType := by
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    ((D.sectionsQuotientEquiv U).symm.isFiniteLength hf)).1
  apply D.quotient.isFiniteType_of_closure_stalkSupport_subset U.property
  have hc := U.property.isClosed_image_support_of_isFiniteLength hf
  rw [← D.inter_stalkSupport_quotient, Set.inter_eq_self_of_subset_right h] at hc
  rwa [hc.closure_eq]

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
