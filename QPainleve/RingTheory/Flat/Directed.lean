/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.Submodule.Quotient
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.Flat.FiniteSubset
import TauCeti.Algebra.Module.Submodule.Finite

/-! # Flatness of quotients from a directed family of flat subquotients -/

public section

open Module

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A directed family of flat submodules covering the ambient module
exhibits its flatness. -/
theorem Module.Flat.of_directed_iSup_eq_top {P : ι → Submodule R M}
    (hd : Directed (· ≤ ·) P) (he : ⨆ i, P i = ⊤)
    (hf : ∀ i, Module.Flat R (P i)) : Module.Flat R M := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    rw [iSup_of_empty, subsingleton_iff_bot_eq_top, Submodule.subsingleton_iff] at he
    infer_instance
  | inr h =>
    refine Module.Flat.of_forall_finset_subset fun s ↦ ?_
    obtain ⟨i, hi⟩ := (Submodule.fg_span (R := R) s.finite_toSet).exists_le_of_le_iSup hd
      (by rw [he]; exact le_top)
    exact ⟨P i, hf i, Submodule.span_le.mp hi⟩

namespace Submodule

/-- Flatness of the quotient follows from flatness of its pieces on
a directed cover. The denominator need not lie in the covering submodules. -/
theorem flat_quotient_of_directed {A : Type*} [Ring A] [SMul R A] [Module A M]
    [IsScalarTower R A M] {P : ι → Submodule A M} (Q : Submodule A M)
    (hd : Directed (· ≤ ·) P) (he : ⨆ i, P i = ⊤)
    (hf : ∀ i, Module.Flat R ((P i).Subquotient Q)) : Module.Flat R (M ⧸ Q) := by
  refine Module.Flat.of_directed_iSup_eq_top
    (P := fun i ↦ ((P i).map Q.mkQ).restrictScalars R)
    (hd.mono_comp (· ≤ ·) (show Monotone (fun U : Submodule A M ↦
      (U.map Q.mkQ).restrictScalars R) from fun _ _ h ↦ map_mono h)) ?_ fun i ↦ ?_
  · rw [← restrictScalars_iSup, restrictScalars_eq_top_iff, ← map_iSup, he, map_top, range_mkQ]
  · exact Module.Flat.of_linearEquiv
      (((P i).quotientComapSubtypeEquivMapMkQ Q).restrictScalars R).symm

end Submodule
