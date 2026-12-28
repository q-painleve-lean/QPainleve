/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Pure.Subquotient
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Increasing flags with scalar action on the successive quotients

The two endpoints may be any pair of submodules. Multiplicities and
scalar values need not be distinct. The scalar identities are imposed
over the base ring, including its nilpotents.
-/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

/-- An increasing chain from Q to P with finite projective successive
quotients of prescribed ranks, on each of which T acts by the given
scalar. A flag is specified by the chain F together with this predicate. -/
structure IsScalarFlag (T : Module.End R M) (c : Fin n → R) (d : Fin n → ℕ)
    (Q P : Submodule R M) (F : Fin (n + 1) → Submodule R M) : Prop where
  first : F 0 = Q
  last : F (Fin.last n) = P
  monotone : Monotone F
  finite : ∀ i : Fin n, Module.Finite R ((F i.succ).Subquotient (F i.castSucc))
  projective : ∀ i : Fin n, Module.Projective R ((F i.succ).Subquotient (F i.castSucc))
  rank : ∀ (i : Fin n) (p : PrimeSpectrum R),
    Module.rankAtStalk ((F i.succ).Subquotient (F i.castSucc)) p = d i
  scalar : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc

/-- A scalar identity on a subquotient can be checked on its representatives. -/
theorem Subquotient.map_eq_smul_id_iff {T : Module.End R M} {P Q : Submodule R M}
    (hp : P ≤ P.comap T) (hq : Q ≤ Q.comap T) (a : R) :
    Subquotient.map T hp hq = a • LinearMap.id ↔ ∀ x ∈ P, T x - a • x ∈ Q := by
  rw [LinearMap.ext_iff, (Q.comap P.subtype).mkQ_surjective.forall]
  simp only [mkQ_apply, Subquotient.map_mk, LinearMap.smul_apply, LinearMap.id_apply,
    ← Quotient.mk_smul, Subquotient.mk_eq_mk_iff, Submodule.coe_smul_of_tower, Subtype.forall]

namespace IsScalarFlag

variable {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} (H : IsScalarFlag T c d Q P F)

include H

/-- Every stage is between the specified endpoints. -/
theorem mem_Icc (j : Fin (n + 1)) : F j ∈ Set.Icc Q P :=
  ⟨H.first ▸ H.monotone (Fin.zero_le j), H.last ▸ H.monotone (Fin.le_last j)⟩

/-- Every stage is invariant if the bottom endpoint is invariant. -/
theorem invariant (hQ : Q ≤ Q.comap T) (j : Fin (n + 1)) : F j ≤ (F j).comap T := by
  cases j using Fin.cases with
  | zero => rwa [H.first]
  | succ i =>
    intro x hx
    have hl := H.monotone (Fin.castSucc_le_succ i)
    exact (F i.succ).sub_mem_iff_left ((F i.succ).smul_mem (c i) hx) |>.mp
      (hl (H.scalar i x hx))

/-- The induced action on each graded piece is the specified scalar. -/
theorem map_eq_smul_id (hQ : Q ≤ Q.comap T) (i : Fin n) :
    Subquotient.map T (H.invariant hQ i.succ) (H.invariant hQ i.castSucc) = c i • LinearMap.id :=
  (Subquotient.map_eq_smul_id_iff _ _ _).mpr (H.scalar i)

/-- If the top endpoint remains embedded after tensoring, every
intermediate stage does as well. -/
theorem isPure (hp : P.subtype.IsPure) (j : Fin (n + 1)) : (F j).subtype.IsPure := by
  induction j using Fin.reverseInduction with
  | last => rwa [H.last]
  | cast i ih =>
    have := H.projective i
    exact isPure_subtype_of_flat_subquotient (H.monotone (Fin.castSucc_le_succ i)) ih

/-- Transport the bundle and rank tests along equivalences of the
successive quotients. The scalar identities can be checked directly on
representatives in the target. -/
theorem of_gradeEquiv {N : Type*} [AddCommGroup N] [Module R N] {T' : Module.End R N}
    {c' : Fin n → R} {Q' P' : Submodule R N} {G : Fin (n + 1) → Submodule R N}
    (h₀ : G 0 = Q') (h₁ : G (Fin.last n) = P') (hm : Monotone G)
    (e : ∀ i : Fin n, (F i.succ).Subquotient (F i.castSucc) ≃ₗ[R]
      (G i.succ).Subquotient (G i.castSucc))
    (hs : ∀ (i : Fin n) (x : N), x ∈ G i.succ → T' x - c' i • x ∈ G i.castSucc) :
    IsScalarFlag T' c' d Q' P' G where
  first := h₀
  last := h₁
  monotone := hm
  finite i := by
    have := H.finite i
    exact .equiv (e i)
  projective i := by
    have := H.projective i
    exact .of_equiv' (e i)
  rank i p := (congrFun (Module.rankAtStalk_eq_of_equiv (e i).symm) p).trans (H.rank i p)
  scalar := hs

end IsScalarFlag

end Submodule
