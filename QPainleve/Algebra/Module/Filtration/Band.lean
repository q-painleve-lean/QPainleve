/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Powers
public import QPainleve.Algebra.Module.Filtration.Polynomial.Presentation
import QPainleve.Algebra.Module.Filtration.ExhaustiveShift
import QPainleve.Algebra.Module.Submodule.Directed.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker

/-! # Presentations and flatness from a single band of simultaneous lifts

Intersect polynomial submodules with an increasing filtration over the
coefficient ring. On the intersection the shift law relates consecutive
filtration bounds. It suffices to lift the first-order classes inside the initial
band. No splitting or choice of representatives enters the conclusions.
-/

public section

open scoped Pointwise
open Polynomial LinearMap

namespace Submodule

variable {R A M ι : Type*} [CommRing R] [CommRing A] [SMul R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {P : ι → Submodule A M} {V : ℕ → Submodule R M} {z : A}

local notation "E" => (⨅ i, P i)
local notation "D" => (Subquotient.restriction P (fun i ↦ z • P i))

variable (hv : Monotone V)
    (hs : ∀ k (x : ↥(⨅ i, P i)), z • x.val ∈ V (k + 1) ↔ x.val ∈ V k)
    (hz : Function.Injective fun x : M ↦ z • x)
    (he : Nonempty ι ∨ Function.Surjective fun x : M ↦ z • x)
    (hl : ∀ y : ∀ i, P i, ∃ x ∈ V 0, ∀ i, x - (y i).val ∈ z • P i)

include hv hs hz he hl in
/-- Flatness over the coefficient ring follows from flatness of one band
and the product of first-order quotients. -/
theorem flat_iInf_of_band [Module.Flat R ↥((V 0).comap ((E).subtype.restrictScalars R))]
    [Module.Flat R (∀ i, (P i).Subquotient (z • P i))]
    (hex : (E).restrictScalars R ≤ ⨆ k, V k) : Module.Flat R ↥E := by
  apply Module.Flat.of_exhaustive_shift (T := (LinearMap.lsmul A ↥E z).restrictScalars R)
    (f := (D).restrictScalars R) (W := fun k ↦ (V k).comap ((E).subtype.restrictScalars R))
    (fun _ _ h ↦ comap_mono (hv h))
  · rw [← comap_iSup_of_directed _ hv.directed_le]
    exact eq_top_iff'.mpr fun x ↦ hex x.prop
  · exact fun i ↦ Submodule.ext fun x ↦ hs i x
  · exact LinearMap.injective_restrict (p := (E).restrictScalars R)
      (q := (E).restrictScalars R) (f := (LinearMap.lsmul A M z).restrictScalars R) hz
      (fun _ hx ↦ (E).smul_mem z hx)
  · exact Subquotient.exact_smul_restriction P z hz he
  · exact (surjective_restriction_comp_subtype_iff P _ _
      (fun _ ↦ smul_le_self_of_tower _ _)).mpr hl

section Polynomial

variable [Module R[X] M] [IsScalarTower R R[X] M] {P : ι → Submodule R[X] M}

local notation "L" => (⨅ i, P i)

include hv in
/-- Finite presentation of the polynomial intersection is equivalent to finite
presentation of the product of first-order quotients once the initial band
is finitely presented and lifts these quotients. -/
theorem finitePresentation_iInf_iff_of_band
    [Module.FinitePresentation R ↥((V 0).comap ((L).subtype.restrictScalars R))]
    (hex : (L).restrictScalars R ≤ ⨆ k, V k)
    (hs : ∀ k (x : ↥L), (X : R[X]) • x.val ∈ V (k + 1) → x.val ∈ V k)
    (hz : Function.Injective fun x : M ↦ (X : R[X]) • x)
    (he : Nonempty ι ∨ Function.Surjective fun x : M ↦ (X : R[X]) • x)
    (hl : ∀ y : ∀ i, P i, ∃ x ∈ V 0, ∀ i, x - (y i).val ∈ (X : R[X]) • P i) :
    Module.FinitePresentation R[X] ↥L ↔
      Module.FinitePresentation R (∀ i, (P i).Subquotient ((X : R[X]) • P i)) := by
  apply finitePresentation_iff_of_exhaustive_shift
    (W := fun k ↦ (V k).comap ((L).subtype.restrictScalars R))
    (f := (Subquotient.restriction P (fun i ↦ (X : R[X]) • P i)).restrictScalars R)
    (fun k ↦ comap_mono (hv (Nat.zero_le k)))
  · rw [← comap_iSup_of_directed _ hv.directed_le]
    exact eq_top_iff'.mpr fun x ↦ hex x.prop
  · exact hs
  · exact Subquotient.exact_smul_restriction P X hz he
  · exact (surjective_restriction_comp_subtype_iff P _ _
      (fun _ ↦ smul_le_self_of_tower _ _)).mpr hl
  · exact LinearMap.injective_restrict (p := (L).restrictScalars R)
      (q := (L).restrictScalars R) (f := Algebra.lsmul R R M (X : R[X])) hz
      (fun _ hx ↦ (L).smul_mem (X : R[X]) hx)

end Polynomial

end Submodule
