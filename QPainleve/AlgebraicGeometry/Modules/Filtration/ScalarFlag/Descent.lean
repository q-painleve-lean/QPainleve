/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Ordered
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

/-! # Effective descent of scalar flags inside a fixed module -/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) [∀ j, Flat (f j)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {M : Y.Modules} [M.IsQuasicoherent] {n : ℕ}
    (b : M ⟶ M) (t : Fin n → Γ(Y, ⊤)) (d : Fin n → ℕ)
    (U V : Subobject M) [(U : Y.Modules).IsQuasicoherent]

omit [M.IsQuasicoherent] in
private theorem quasi_pulled (j : J) : (pulled (f j) U : (T j).Modules).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (T j).ringCatSheaf).prop_of_iso
    (pulledIso (f j) U inferInstance) (isQuasicoherent_pullback (f j) _)

include hf

/-- Detect a scalar flag on a flat fpqc family. Only the bottom step needs
to be known to be quasicoherent in advance. -/
theorem isScalarFlag_iff_forall_pulled (L : Fin (n + 1) → Subobject M) :
    IsScalarFlag b t d U V L ↔ ∀ j, IsScalarFlag ((pullback (f j)).map b)
      (fun i ↦ (f j).appTop (t i)) d (pulled (f j) U) (pulled (f j) V)
      (pulled (f j) ∘ L) := by
  refine ⟨fun h j ↦ h.baseChange (f j) inferInstance, fun h ↦ ?_⟩
  have hq (i) : (L i : Y.Modules).IsQuasicoherent :=
    isQuasicoherent_of_pulled f hf _ fun j ↦ (h j).quasi (quasi_pulled f U j) i
  have hm : Monotone L := by
    intro i k e
    apply le_of_pulled_le f hf
    intro j
    simpa only [Function.comp_apply, pulled_eq_imageSubobject] using (h j).mono e
  refine ⟨eq_of_pulled_eq f hf ?_, eq_of_pulled_eq f hf ?_, hm, ?_, ?_⟩
  · intro j
    simpa only [Function.comp_apply, pulled_eq_imageSubobject] using (h j).first
  · intro j
    simpa only [Function.comp_apply, pulled_eq_imageSubobject] using (h j).last
  · intro i
    let a := Subobject.ofLE _ _ (hm i.castSucc_le_succ)
    have : (cokernel a).IsQuasicoherent := isQuasicoherent_cokernel a
    apply (isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology f hf _ _).mpr
    intro j
    exact (isVectorBundleOfRank (T j) (d i)).prop_of_iso
      (pulledCokernelIso (f j) (hm i.castSucc_le_succ) inferInstance inferInstance).symm
      ((h j).rank i)
  · intro i
    rw [factors_iff_pulled f hf]
    intro j
    rw [Functor.map_sub, pullback_map_globalSectionsSmul]
    exact (h j).scalar i

/-- A matching family of flags comes from exactly one flag. The overlap
condition concerns the actual subobjects, even when adjacent scalars agree. -/
theorem existsUnique_scalarFlag_iff
    (K : ∀ j, Fin (n + 1) → Subobject ((pullback (f j)).obj M))
    (hK : ∀ j, IsScalarFlag ((pullback (f j)).map b) (fun i ↦ (f j).appTop (t i)) d
      (pulled (f j) U) (pulled (f j) V) (K j)) :
    (∃! L, IsScalarFlag b t d U V L ∧ ∀ j, pulled (f j) ∘ L = K j) ↔
      ∀ i, SubobjectsAgree f (fun j ↦ K j i) := by
  constructor
  · rintro ⟨L, ⟨_, he⟩, _⟩ i
    simp only [← he, Function.comp_apply, pulled_eq_imageSubobject]
    exact subobjectsAgree_pulled f (L i)
  · intro h
    let R : Fin (n + 1) → MatchingSubobjects f M := fun i ↦
      ⟨fun j ↦ K j i, fun j ↦ (hK j).quasi (quasi_pulled f U j) i, h i⟩
    let L := fun i ↦ ((subobjectDescent f hf M).symm (R i)).val
    have he (j) : pulled (f j) ∘ L = K j := by
      funext i
      rw [Function.comp_apply, pulled_eq_imageSubobject]
      exact subobjectDescent_symm_apply f hf M (R i) j
    refine ⟨L, ⟨(isScalarFlag_iff_forall_pulled f hf b t d U V L).mpr ?_, he⟩, ?_⟩
    · intro j
      rw [he]
      exact hK j
    · rintro L' ⟨_, he'⟩
      funext i
      apply eq_of_pulled_eq f hf
      intro j
      simpa only [Function.comp_apply, pulled_eq_imageSubobject] using
        congrFun ((he' j).trans (he j).symm) i

end AlgebraicGeometry.Scheme.Modules.Filtration
