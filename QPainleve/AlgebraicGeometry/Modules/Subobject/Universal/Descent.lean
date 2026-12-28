/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Rank
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Ordered

/-!
# Descending filtrations with universal conditions

These tests apply directly to matching families, before choosing a global
representative. The index for the steps need not be finite or totally ordered.
The intersections used for rank tests need not be steps of the filtration.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

local notation "img(" f ", " U ")" =>
  imageSubobject (CategoryTheory.Functor.map (pullback f) (Subobject.arrow U))

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) [∀ j, Flat (f j)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    (M : Y.Modules) [M.IsQuasicoherent] {I : Type*} (U : I → MatchingSubobjects f M)

local notation "A" => fun i ↦ Subtype.val ((OrderIso.symm (subobjectDescent f hf M)) (U i))
local notation "B " j:arg => fun i ↦ Subtype.val (U i) j

/-- Descending a decreasing filtration preserves and reflects injectivity of every
base change of each step, universal exhaustion and universal separation. -/
theorem universal_filtration_subobjectDescent_symm_iff [Preorder I] :
    (Antitone A ∧
      (∀ i {S : Scheme.{u}} (g : S ⟶ Y), Mono ((pullback g).map ((A) i).arrow)) ∧
      (∀ {S : Scheme.{u}} (g : S ⟶ Y), (⨆ i, img(g, (A) i)) = ⊤) ∧
      (∀ {S : Scheme.{u}} (g : S ⟶ Y), (⨅ i, img(g, (A) i)) = ⊥)) ↔
      ∀ j, Antitone (B j) ∧
        (∀ i {Z : Scheme.{u}} (b : Z ⟶ T j), Mono ((pullback b).map ((B j) i).arrow)) ∧
        (∀ {Z : Scheme.{u}} (b : Z ⟶ T j), (⨆ i, img(b, (B j) i)) = ⊤) ∧
        (∀ {Z : Scheme.{u}} (b : Z ⟶ T j), (⨅ i, img(b, (B j) i)) = ⊥) := by
  rw [antitone_subobjectDescent_symm_iff, forall_iSup_pullback_eq_top_iff f hf,
    forall_iInf_pullback_eq_bot_iff f hf]
  have hm := fun i ↦ forall_mono_pullback_arrow_iff f hf ((A) i)
  simp only [hm, forall_and]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · rw [forall_comm]
    refine forall_congr' fun j ↦ forall_congr' fun i ↦ ?_
    rw [subobjectDescent_symm_apply]
  · refine forall_congr' fun j ↦ forall_congr' fun Z ↦ forall_congr' fun b ↦ ?_
    apply iff_of_eq
    congr 1
    refine iSup_congr fun i ↦ ?_
    rw [subobjectDescent_symm_apply]
  · refine forall_congr' fun j ↦ forall_congr' fun Z ↦ forall_congr' fun b ↦ ?_
    apply iff_of_eq
    congr 1
    refine iInf_congr fun i ↦ ?_
    rw [subobjectDescent_symm_apply]

/-- Detect universal comparison, injectivity, and rank of the intersection of
descended subobjects directly on the matching families. -/
theorem universal_iInf_rank_subobjectDescent_symm_iff (n : ℕ) :
    (PreservesIntersection (A) ∧
      (∀ {S : Scheme.{u}} (g : S ⟶ Y), Mono ((pullback g).map (⨅ i, (A) i).arrow)) ∧
        isVectorBundleOfRank Y n (⨅ i, (A) i : Subobject M)) ↔
      ∀ j, PreservesIntersection (B j) ∧
        (∀ {Z : Scheme.{u}} (b : Z ⟶ T j), Mono ((pullback b).map (⨅ i, (B j) i).arrow)) ∧
          isVectorBundleOfRank (T j) n (⨅ i, (B j) i : Subobject _) := by
  rw [universal_iInf_rank_iff f hf]
  refine forall_congr' fun j ↦ ?_
  have h : (fun i ↦ img(f j, (A) i)) = (B j) := funext fun i ↦
    subobjectDescent_symm_apply f hf M (U i) j
  rw [h]

end AlgebraicGeometry.Scheme.Modules
