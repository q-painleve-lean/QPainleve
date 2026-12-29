/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
import Mathlib.RingTheory.Spectrum.Prime.Module
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-! # Detecting quasi-coherent modules at closed points -/

public section

universe u

open CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]

/-- On an affine open, the stalk support is the support of the module of sections. -/
theorem mem_stalkSupport_iff_primeIdealOf_mem_support {U : X.Opens} (hU : IsAffineOpen U)
    (x : U) : (x : X) ∈ M.stalkSupport ↔ hU.primeIdealOf x ∈ Module.support Γ(X, U) Γ(M, U) := by
  let := X.presheaf.algebra_section_stalk x
  have := hU.isLocalization_stalk x
  have := M.isLocalizedModule_germₗ x hU
  rw [mem_stalkSupport, Module.mem_support_iff]
  exact (IsLocalizedModule.iso _ (M.germₗ x)).toEquiv.nontrivial_congr.symm

/-- The stalk support of any quasi-coherent module is stable under specialization. -/
theorem stableUnderSpecialization_stalkSupport : StableUnderSpecialization M.stalkSupport := by
  intro x y hxy hx
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
  have hxU := hxy.mem_open U.isOpen hyU
  have hpq : hU.primeIdealOf ⟨x, hxU⟩ ⤳ hU.primeIdealOf ⟨y, hyU⟩ :=
    hU.fromSpec.isEmbedding.isInducing.specializes_iff.mp
      (by simpa only [hU.fromSpec_primeIdealOf] using hxy)
  exact (M.mem_stalkSupport_iff_primeIdealOf_mem_support hU ⟨y, hyU⟩).mpr
    (Module.stableUnderSpecialization_support hpq
      ((M.mem_stalkSupport_iff_primeIdealOf_mem_support hU ⟨x, hxU⟩).mp hx))

/-- On a quasi-compact scheme, vanishing of a quasi-coherent module can be tested at
closed points. -/
theorem isZero_iff_forall_subsingleton_stalk_of_isClosed [CompactSpace X] :
    IsZero M ↔ ∀ x : X, IsClosed ({x} : Set X) → Subsingleton (M.presheaf.stalk x) := by
  rw [isZero_iff_forall_subsingleton_stalk]
  refine ⟨fun h x _ ↦ h x, fun h x ↦ not_nontrivial_iff_subsingleton.mp fun hx ↦ ?_⟩
  obtain ⟨y, hxy, hy⟩ := isClosed_closure.exists_closed_singleton (Set.singleton_nonempty x).closure
  exact not_nontrivial_iff_subsingleton.mpr (h y hy)
    (mem_stalkSupport.mp (M.stableUnderSpecialization_stalkSupport
      (specializes_iff_mem_closure.mpr hxy) (mem_stalkSupport.mpr hx)))

end AlgebraicGeometry.Scheme.Modules
