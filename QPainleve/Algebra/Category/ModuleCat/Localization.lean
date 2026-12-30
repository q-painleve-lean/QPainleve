/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.LocalProperties.Submodule

/-! # Detecting zero objects of the module category at maximal ideals -/

public section

open CategoryTheory.Limits

universe u v

namespace ModuleCat

/-- A module is zero exactly when its localizations at maximal ideals are
trivial. Finite generation is not needed. -/
theorem isZero_iff_forall_subsingleton_localizedModule {R : Type u} [CommRing R]
    (M : ModuleCat.{v} R) :
    IsZero M ↔ ∀ (I : Ideal R) [I.IsMaximal], Subsingleton (LocalizedModule I.primeCompl M) := by
  rw [isZero_iff_subsingleton]
  refine ⟨fun h I _ ↦ ?_, Module.subsingleton_of_localization_maximal (R := R)
    (fun I _ ↦ LocalizedModule I.primeCompl M)
    (fun I _ ↦ LocalizedModule.mkLinearMap I.primeCompl M)⟩
  infer_instance

end ModuleCat
