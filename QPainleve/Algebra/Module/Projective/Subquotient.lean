/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.LinearAlgebra.Exact
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Finite projectivity of successive subquotients

A nested pair gives a short exact sequence that splits over the ground ring
when its last term is projective.
-/

public section

namespace Submodule

open Subquotient

variable {R A M : Type*} [Ring R] [Ring A] [SMul R A] [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] {L N : Submodule A M}

/-- Finite projectivity of two successive relative quotients gives finite projectivity
of the full quotient. The two quotients split over the base. -/
theorem finite_projective_subquotient_trans {U : Submodule A M} (h : L ≤ U) (hn : N ≤ L)
    [Module.Finite R (U ⧸ L.comap U.subtype)] [Module.Projective R (U ⧸ L.comap U.subtype)]
    [Module.Finite R (L ⧸ N.comap L.subtype)] [Module.Projective R (L ⧸ N.comap L.subtype)] :
    Module.Finite R (U ⧸ N.comap U.subtype) ∧ Module.Projective R (U ⧸ N.comap U.subtype) := by
  let f := Subquotient.map (p := L) (q := N) (p' := U) (q' := N) LinearMap.id h le_rfl
  let g := Subquotient.map (p := U) (q := N) (p' := U) (q' := L) LinearMap.id le_rfl hn
  have hi : Function.Injective f := (map_injective_iff ..).2 (by simp)
  have hs : Function.Surjective g := (map_surjective_iff ..).2 (by simp)
  have he : Function.Exact (f.restrictScalars R) (g.restrictScalars R) :=
    exact_map_id_map_id h hn
  obtain ⟨e, _, _⟩ := he.exists_linearEquiv_prod_of_projective hi hs
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

/-- The total quotient of a finite descending flag with finite projective
successive quotients is finite projective over the ground ring. -/
theorem finite_projective_subquotient_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (hf : ∀ i < d, Module.Finite R (L i ⧸ (L (i + 1)).comap (L i).subtype))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    L d ≤ L 0 ∧ Module.Finite R (L 0 ⧸ (L d).comap (L 0).subtype) ∧
      Module.Projective R (L 0 ⧸ (L d).comap (L 0).subtype) := by
  induction d with
  | zero =>
    rw [comap_subtype_self]
    exact ⟨le_rfl, inferInstance, inferInstance⟩
  | succ d ih =>
    have hd := Nat.lt_succ_self d
    obtain ⟨hl, hf', hp'⟩ := ih (fun i hi ↦ hle i (hi.trans hd))
      (fun i hi ↦ hf i (hi.trans hd)) (fun i hi ↦ hp i (hi.trans hd))
    let := hf d hd
    let := hp d hd
    exact ⟨(hle d hd).trans hl, finite_projective_subquotient_trans hl (hle d hd)⟩

end Submodule
