/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Basic
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Rank

/-!
# Detecting the numerical windows on a flat fpqc family

The nonzero windows are tested after all further changes of base.
Neither the family of subobjects nor the intersection needs to be
quasi-coherent in advance. No condition is imposed at zero.
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) [∀ j, Flat (f j)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {M : Y.Modules} [M.IsQuasicoherent] {I : Type*}

include hf

/-- All four window tests are local on the base, even for an infinite family. -/
theorem window_iff_forall_pulled (k : ℤ) (U : I → Subobject M) :
    Window k U ↔ ∀ j, Window k (fun i ↦ pulled (f j) (U i)) := by
  constructor
  · intro h j
    exact Window.baseChange h (f j)
  intro h
  simp only [pulled_eq_imageSubobject] at h
  have hp (hk : 0 < k) := by
    refine (universal_iInf_rank_iff f hf U k.toNat).mpr ?_
    intro j
    refine ⟨?_, (h j).injective hk, (h j).fixedRank hk⟩
    rw [preservesIntersection_iff]
    intro Z g
    simpa only [pulled_eq_imageSubobject] using (h j).comparison hk g
  refine ⟨fun hk ↦ (hp hk).2.2, fun hk _ g ↦ (hp hk).2.1 g, ?_, ?_⟩
  · intro hk S g
    simpa only [pulled_eq_imageSubobject] using (preservesIntersection_iff U).mp (hp hk).1 g
  · intro hk
    simp only [pulled_eq_imageSubobject]
    apply (forall_iInf_pullback_eq_bot_iff f hf U).mpr
    intro j Z g
    simpa only [pulled_eq_imageSubobject] using (h j).vanish hk g

/-- All numerical conditions are local at once for any Euler constant. -/
theorem allWindows_iff_forall_pulled [Fintype I] (e : ℤ) (d : I → ℤ)
    (U : I → ℤ → Subobject M) :
    AllWindows e d U ↔ ∀ j, AllWindows e d (fun i n ↦ pulled (f j) (U i n)) := by
  refine ⟨fun h j ↦ h.baseChange (f j), fun h ↦ allWindows_iff.mpr fun t ↦ ?_⟩
  apply (window_iff_forall_pulled f hf _ (fun i ↦ U i (t i))).mpr
  exact fun j ↦ allWindows_iff.mp (h j) t

end AlgebraicGeometry.Scheme.Modules.Filtration
