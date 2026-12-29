/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Testing containment in a locus on geometric points -/

public section

universe u v

namespace PrimeSpectrum

variable {R : Type v} {S : Type u} [CommRing R] [CommRing S]

/-- A pointwise criterion for a subset of the spectrum over fields can
be tested on algebraically closed fields after an arbitrary base change. -/
theorem range_comap_subset_iff_forall_geometric (f : R →+* S) (U : Set (PrimeSpectrum R))
    (P : ∀ (F : Type u) [Field F] [IsAlgClosed F], (R →+* F) → Prop)
    (test : ∀ (F : Type u) [Field F] [IsAlgClosed F] (g : R →+* F) (p : PrimeSpectrum R),
      p.asIdeal = RingHom.ker g → (p ∈ U ↔ P F g)) :
    Set.range (comap f) ⊆ U ↔
      ∀ (F : Type u) [Field F] [IsAlgClosed F] (g : S →+* F), P F (g.comp f) := by
  constructor
  · intro h F _ _ g
    let p : PrimeSpectrum S := comap g ⟨⊥, Ideal.isPrime_bot⟩
    exact (test F _ (comap f p) rfl).mp (h (Set.mem_range_self p))
  · rintro h _ ⟨p, rfl⟩
    let F := AlgebraicClosure p.asIdeal.ResidueField
    let a := algebraMap p.asIdeal.ResidueField F
    let g := a.comp (algebraMap S p.asIdeal.ResidueField)
    have hg : RingHom.ker g = p.asIdeal :=
      (RingHom.ker_comp_of_injective _ a.injective).trans p.asIdeal.ker_algebraMap_residueField
    refine (test F (g.comp f) _ ?_).mpr (h F g)
    exact congrArg (Ideal.comap f) hg.symm

end PrimeSpectrum
