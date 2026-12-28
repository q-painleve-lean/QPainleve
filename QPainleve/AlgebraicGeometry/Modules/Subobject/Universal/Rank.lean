/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Intersection
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Monomorphism

/-!
# Descent of intersections of prescribed rank

Rank, injectivity, and the equality of subobjects are separate tests.
For an infinite family there is no a priori comparison isomorphism,
even for a flat change of base. The local rank condition supplies the
quasi-coherence needed to descend the intersection itself.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

local notation "img(" f ", " U ")" =>
  imageSubobject (CategoryTheory.Functor.map (pullback f) (Subobject.arrow U))

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {M : Y.Modules} {I : Type*} (U : I → Subobject M)

local notation "V " j:arg => fun i ↦ img(f j, U i)
local notation "W" => (⨅ i, U i : Subobject M)

include hf

/-- Detect universal monicity of the inclusion of an intersection on the
recomputed intersections, given comparison on this cover. -/
theorem forall_mono_pullback_iInf_iff_of_pulled_eq
    [∀ j, Mono ((pullback (f j)).map (W).arrow)]
    (h : ∀ j, img(f j, W) = ⨅ i, (V j) i) :
    (∀ {S : Scheme.{u}} (g : S ⟶ Y), Mono ((pullback g).map (W).arrow)) ↔
      ∀ j {Z : Scheme.{u}} (b : Z ⟶ T j), Mono ((pullback b).map (⨅ i, (V j) i).arrow) := by
  rw [forall_mono_pullback_arrow_iff f hf]
  exact forall_congr' fun j ↦ by rw [h]

/-- Comparison and injectivity on the covering family suffice for detecting
the rank of a quasi-coherent intersection. -/
theorem isVectorBundleOfRank_iInf_iff_of_pulled_eq
    [∀ j, Mono ((pullback (f j)).map (W).arrow)] [(W : Y.Modules).IsQuasicoherent]
    (h : ∀ j, img(f j, W) = ⨅ i, (V j) i) (n : ℕ) :
    isVectorBundleOfRank Y n W ↔
      ∀ j, isVectorBundleOfRank (T j) n (⨅ i, (V j) i : Subobject _) := by
  rw [isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology f hf]
  refine forall_congr' fun j ↦ ?_
  rw [← h, imageSubobject_mono]
  exact (isVectorBundleOfRank (T j) n).prop_iff_of_iso
    (Subobject.underlyingIso ((pullback (f j)).map (W).arrow)).symm

/-- Universal comparison with injective inclusion and prescribed rank descends
along any flat fpqc family. No finiteness of the index, flatness of the ambient
module, or quasi-coherence of the individual subobjects is required. -/
theorem universal_iInf_rank_iff [M.IsQuasicoherent] [∀ j, Flat (f j)] (n : ℕ) :
    (PreservesIntersection U ∧
      (∀ {S : Scheme.{u}} (g : S ⟶ Y), Mono ((pullback g).map (W).arrow)) ∧
        isVectorBundleOfRank Y n W) ↔
      ∀ j, PreservesIntersection (V j) ∧
        (∀ {Z : Scheme.{u}} (b : Z ⟶ T j), Mono ((pullback b).map (⨅ i, (V j) i).arrow)) ∧
          isVectorBundleOfRank (T j) n (⨅ i, (V j) i : Subobject _) := by
  constructor
  · rintro ⟨h, hm, hr⟩ j
    have := isQuasicoherent_of_isFiniteLocallyFree (W : Y.Modules)
      (isVectorBundleOfRank_iff.mp hr).choose
    have he := fun j ↦ (preservesIntersection_iff U).mp h (f j)
    exact ⟨(preservesIntersection_iff_of_pulled_eq f hf U he).mp h j,
      (forall_mono_pullback_iInf_iff_of_pulled_eq f hf U he).mp hm j,
      (isVectorBundleOfRank_iInf_iff_of_pulled_eq f hf U he n).mp hr j⟩
  · intro h
    obtain ⟨hq, hc⟩ := preservesIntersection_of_pulled f hf U
      (fun j ↦ isQuasicoherent_of_isFiniteLocallyFree _
        (isVectorBundleOfRank_iff.mp (h j).2.2).choose) fun j ↦ (h j).1
    have he := fun j ↦ (preservesIntersection_iff U).mp hc (f j)
    exact ⟨hc, (forall_mono_pullback_iInf_iff_of_pulled_eq f hf U he).mpr fun j ↦ (h j).2.1,
      (isVectorBundleOfRank_iInf_iff_of_pulled_eq f hf U he n).mpr fun j ↦ (h j).2.2⟩

end AlgebraicGeometry.Scheme.Modules
