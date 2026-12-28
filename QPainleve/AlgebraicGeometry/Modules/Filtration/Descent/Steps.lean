/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Step
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Descent
import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Monomorphism
import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Family

/-!
# Detecting universal filtrations on flat fpqc families

Quasi-coherence of a step is recovered by descent as a subobject of the
fixed quasi-coherent module. After arbitrary further base change, the
cover still detects exhaustion and separation.
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) [∀ j, Flat (f j)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {M : Y.Modules} [M.IsQuasicoherent] {I : Type*}

include hf

/-- Detect quasi-coherence of a subobject inside a quasi-coherent sheaf. -/
theorem isQuasicoherent_of_pulled (U : Subobject M)
    (h : ∀ j, (pulled (f j) U : (T j).Modules).IsQuasicoherent) :
    (U : Y.Modules).IsQuasicoherent := by
  simp only [pulled_eq_imageSubobject] at h
  obtain ⟨V, ⟨hv, he⟩, _⟩ := existsUnique_subobject_of_subobjectsAgree f hf _ h
    (subobjectsAgree_pulled f U)
  rwa [eq_of_pulled_eq f hf he] at hv

namespace Filtration

/-- All step conditions can be tested on a flat fpqc family. -/
theorem stepConditions_iff_forall_pulled (U : I → ℤ → Subobject M) :
    StepConditions U ↔ ∀ j, StepConditions (fun i n ↦ pulled (f j) (U i n)) := by
  refine ⟨fun h j ↦ h.baseChange (f j), fun h ↦ ?_⟩
  refine ⟨fun i n ↦ isQuasicoherent_of_pulled f hf _ fun j ↦ (h j).quasi i n, ?_, ?_, ?_, ?_⟩
  · intro i n m hnm
    apply le_of_pulled_le f hf
    intro j
    simpa only [pulled_eq_imageSubobject] using (h j).antitone i hnm
  · intro S g i n
    simp only [pulled_eq_imageSubobject] at h
    apply (forall_mono_pullback_arrow_iff f hf (U i n)).mpr _ g
    intro j Z b
    exact (h j).injective b i n
  · intro S g i
    simp only [pulled_eq_imageSubobject]
    apply (forall_iSup_pullback_eq_top_iff f hf (U i)).mpr _ g
    intro j Z b
    simpa only [pulled_eq_imageSubobject] using (h j).exhaustive b i
  · intro S g i
    simp only [pulled_eq_imageSubobject]
    apply (forall_iInf_pullback_eq_bot_iff f hf (U i)).mpr _ g
    intro j Z b
    simpa only [pulled_eq_imageSubobject] using (h j).separated b i

end Filtration

end AlgebraicGeometry.Scheme.Modules
