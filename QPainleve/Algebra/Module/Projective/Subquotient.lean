/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.RingTheory.Flat.Extensions

/-!
# Finiteness, projectivity and flatness of successive subquotients

A nested pair gives a short exact sequence that splits over the ground ring
when its last term is projective.
-/

public section

namespace Submodule

open Subquotient

variable {R A M : Type*} [Ring R] [Ring A] [SMul R A] [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M] {L N : Submodule A M}

/-- Finiteness of two consecutive subquotients gives finiteness of the total quotient. -/
theorem finite_subquotient_trans {U : Submodule A M} (h : L ≤ U) (hn : N ≤ L)
    [Module.Finite R (U ⧸ L.comap U.subtype)] [Module.Finite R (L ⧸ N.comap L.subtype)] :
    Module.Finite R (U ⧸ N.comap U.subtype) := by
  let f := Subquotient.map (p := L) (q := N) (p' := U) (q' := N) LinearMap.id h le_rfl
  let g := Subquotient.map (p := U) (q := N) (p' := U) (q' := L) LinearMap.id le_rfl hn
  have hs : Function.Surjective g := (map_surjective_iff ..).2 (by simp)
  have he : Function.Exact (f.restrictScalars R) (g.restrictScalars R) :=
    exact_map_id_map_id h hn
  exact Module.Finite.of_exact he hs

/-- Two consecutive projective subquotients give a projective total quotient
by splitting the sequence over the ground ring. -/
theorem projective_subquotient_trans {U : Submodule A M} (h : L ≤ U) (hn : N ≤ L)
    [Module.Projective R (U ⧸ L.comap U.subtype)]
    [Module.Projective R (L ⧸ N.comap L.subtype)] :
    Module.Projective R (U ⧸ N.comap U.subtype) := by
  let f := Subquotient.map (p := L) (q := N) (p' := U) (q' := N) LinearMap.id h le_rfl
  let g := Subquotient.map (p := U) (q := N) (p' := U) (q' := L) LinearMap.id le_rfl hn
  have hs : Function.Surjective g := (map_surjective_iff ..).2 (by simp)
  have he : Function.Exact (f.restrictScalars R) (g.restrictScalars R) :=
    exact_map_id_map_id h hn
  have hi : Function.Injective f := (map_injective_iff ..).2 (by simp)
  obtain ⟨e, _, _⟩ := he.exists_linearEquiv_prod_of_projective hi hs
  exact Module.Projective.of_equiv e.symm

private theorem subquotient_flag_induction {P : Submodule A M → Submodule A M → Prop}
    (init : ∀ U, P U U)
    (step : ∀ {U L N}, L ≤ U → N ≤ L → P U L → P L N → P U N)
    (L : ℕ → Submodule A M) (d : ℕ) (hle : ∀ i < d, L (i + 1) ≤ L i)
    (hp : ∀ i < d, P (L i) (L (i + 1))) :
    L d ≤ L 0 ∧ P (L 0) (L d) := by
  induction d with
  | zero => exact ⟨le_rfl, init _⟩
  | succ d ih =>
    have hd := Nat.lt_succ_self d
    obtain ⟨hl, hp'⟩ := ih (fun i hi ↦ hle i (hi.trans hd)) (fun i hi ↦ hp i (hi.trans hd))
    exact ⟨(hle d hd).trans hl, step hl (hle d hd) hp' (hp d hd)⟩

/-- If the successive quotients of a descending flag are finitely generated over the base,
then so is the total quotient. -/
theorem finite_subquotient_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (hp : ∀ i < d, Module.Finite R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    L d ≤ L 0 ∧ Module.Finite R (L 0 ⧸ (L d).comap (L 0).subtype) :=
  subquotient_flag_induction (P := fun U N ↦ Module.Finite R (U ⧸ N.comap U.subtype))
    (fun U ↦ by rw [comap_subtype_self]; infer_instance)
    (fun h hn _ _ ↦ finite_subquotient_trans h hn) L d hle hp

/-- If the successive quotients of a descending flag are projective over the base,
then so is the total quotient. -/
theorem projective_subquotient_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    L d ≤ L 0 ∧ Module.Projective R (L 0 ⧸ (L d).comap (L 0).subtype) :=
  subquotient_flag_induction (P := fun U N ↦ Module.Projective R (U ⧸ N.comap U.subtype))
    (fun U ↦ by rw [comap_subtype_self]; infer_instance)
    (fun h hn _ _ ↦ projective_subquotient_trans h hn) L d hle hp

section Flat

variable {R : Type*} [CommRing R] [SMul R A] [Module R M] [IsScalarTower R A M]

/-- Two consecutive flat subquotients give a flat total quotient over the base. -/
theorem flat_subquotient_trans {U : Submodule A M} (h : L ≤ U) (hn : N ≤ L)
    [Module.Flat R (U ⧸ L.comap U.subtype)] [Module.Flat R (L ⧸ N.comap L.subtype)] :
    Module.Flat R (U ⧸ N.comap U.subtype) := by
  let f := Subquotient.map (p := L) (q := N) (p' := U) (q' := N) LinearMap.id h le_rfl
  let g := Subquotient.map (p := U) (q := N) (p' := U) (q' := L) LinearMap.id le_rfl hn
  have he : Function.Exact (f.restrictScalars R) (g.restrictScalars R) :=
    exact_map_id_map_id h hn
  have hi : Function.Injective f := (map_injective_iff ..).2 (by simp)
  have hs : Function.Surjective g := (map_surjective_iff ..).2 (by simp)
  exact he.flat_of_injective_of_surjective hi hs

/-- If the successive quotients of a descending flag are flat over the base,
then so is the total quotient. -/
theorem flat_subquotient_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (hp : ∀ i < d, Module.Flat R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    L d ≤ L 0 ∧ Module.Flat R (L 0 ⧸ (L d).comap (L 0).subtype) :=
  subquotient_flag_induction (P := fun U N ↦ Module.Flat R (U ⧸ N.comap U.subtype))
    (fun U ↦ by rw [comap_subtype_self]; infer_instance)
    (fun h hn _ _ ↦ flat_subquotient_trans h hn) L d hle hp

end Flat

end Submodule
