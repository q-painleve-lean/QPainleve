/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Specialization
public import QPainleve.RingTheory.Length.Support
import Mathlib.RingTheory.Spectrum.Prime.Module
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.Topology.JacobsonSpace

/-! # Stalk support on an affine open -/

public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}

/-- The support of a finite length module on an affine chart is closed
in the ambient Jacobson scheme, even if the chart is not closed. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.isClosed_image_support_of_isFiniteLength
    [JacobsonSpace X] (hU : IsAffineOpen U) {N : Type*} [AddCommGroup N] [Module Γ(X, U) N]
    (hN : IsFiniteLength Γ(X, U) N) :
    IsClosed (hU.fromSpec '' Module.support Γ(X, U) N) := by
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hN).1
  refine IsLocallyClosed.isClosed_of_finite ?_ (hN.finite_support.image _)
  exact Module.isClosed_support.isLocallyClosed.image hU.fromSpec.isOpenEmbedding.isInducing
    (by erw [hU.range_fromSpec]; exact U.isOpen.isLocallyClosed)

/-- The support on an affine chart is the image of the prime support of
the module of sections, viewed as a subset of the ambient scheme. -/
theorem inter_stalkSupport_eq_image_support (hU : IsAffineOpen U) :
    (U : Set X) ∩ M.stalkSupport = hU.fromSpec '' Module.support Γ(X, U) Γ(M, U) := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨_, (M.mem_stalkSupport_iff_primeIdealOf_mem_support hU ⟨x, hx⟩).mp h,
      hU.fromSpec_primeIdealOf ⟨x, hx⟩⟩
  · rintro ⟨p, hp, rfl⟩
    have hu := hU.fromSpec_mem p
    refine ⟨hu, (M.mem_stalkSupport_iff_primeIdealOf_mem_support hU ⟨_, hu⟩).mpr ?_⟩
    erw [hU.primeIdealOf_fromSpec p hu]
    exact hp

/-- A module carried by an affine chart is of finite type as soon as
its sections on that chart are finitely generated. -/
theorem isFiniteType_of_closure_stalkSupport_subset (hU : IsAffineOpen U)
    (h : closure M.stalkSupport ⊆ U) [Module.Finite Γ(X, U) Γ(M, U)] : M.IsFiniteType := by
  apply M.isFiniteType_of_forall_exists_finite_sections
  intro x
  by_cases hx : x ∈ U
  · exact ⟨U, hU, hx, inferInstance⟩
  let V : X.Opens := ⟨(closure M.stalkSupport)ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨W, hW, hxW, hw⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ V from fun hm ↦ hx (h hm))
  have hz : CategoryTheory.Limits.IsZero (M.restrict V.ι) := by
    rw [V.ι.isZero_restrict_iff_disjoint_stalkSupport, Scheme.Opens.range_ι]
    exact Set.disjoint_left.mpr fun _ hy hy' ↦ hy (subset_closure hy')
  have := (isZero_restrict_iff M V).mp hz W hw
  exact ⟨W, hW, hxW, inferInstance⟩

/-- Finite length on a chart containing the support implies finite support. -/
theorem finite_stalkSupport_of_isFiniteLength (hU : IsAffineOpen U)
    (h : M.stalkSupport ⊆ U) (hf : IsFiniteLength Γ(X, U) Γ(M, U)) : M.stalkSupport.Finite := by
  have he := M.inter_stalkSupport_eq_image_support hU
  rw [Set.inter_eq_self_of_subset_right h] at he
  rw [he]
  exact hf.finite_support.image _

end AlgebraicGeometry.Scheme.Modules
