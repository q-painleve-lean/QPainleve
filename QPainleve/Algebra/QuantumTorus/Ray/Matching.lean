/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
import QPainleve.Algebra.MonoidAlgebra.Twisted.Invariant
import QPainleve.Order.MatchingIntersections
import Mathlib.Order.SuccPred.Int

/-! # Invariant submodules generated on opposite rows -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {u : N} {P Q : ℤ → Submodule R M} (hp : IsRayEquivariant a u P)
    (hq : IsRayEquivariant a (-u) Q)
    {T : Submodule R M} (ht : ∀ l, T ∈ (a l).invtSubmodule)

/-- The submodule generated inside `T` by intersections at matching opposite cuts. -/
noncomputable def matchingIntersections (P Q : ℤ → Submodule R M) (T : Submodule R M) :
    Submodule R M :=
  ⨆ j : ℤ, (P j ⊓ Q (-j)) ⊓ T

theorem matchingIntersections_def (P Q : ℤ → Submodule R M) (T : Submodule R M) :
    matchingIntersections P Q T = ⨆ j : ℤ, (P j ⊓ Q (-j)) ⊓ T := (rfl)

local notation "J" => matchingIntersections P Q T

/-- Each matching cut contributes to the generated submodule. -/
theorem inf_le_matchingIntersections (j : ℤ) : (P j ⊓ Q (-j)) ⊓ T ≤ (J) :=
  le_iSup (fun i ↦ (P i ⊓ Q (-i)) ⊓ T) j

/-- The generated submodule lies inside the ambient submodule. -/
theorem matchingIntersections_le : (J) ≤ T :=
  iSup_le fun _ ↦ inf_le_right

/-- Enlarging the ambient submodule enlarges the generated submodule. -/
theorem matchingIntersections_mono {T' : Submodule R M} (h : T ≤ T') :
    (J) ≤ matchingIntersections P Q T' :=
  iSup_mono fun _ ↦ inf_le_inf_left _ h

include hp hq ht

/-- All the matching intersections together generate an invariant submodule,
even without a degree-one character or an exhaustion assumption. -/
theorem matchingIntersections_mem_invtSubmodule (l : OrientedTorus o h q) :
    (J) ∈ (a l).invtSubmodule := by
  apply forall_mem_invtSubmodule_iff_of.mpr _ l
  intro b
  let m := b.toAdd
  rw [End.mem_invtSubmodule_iff_map_le, matchingIntersections_def, Submodule.map_iSup]
  refine iSup_le fun j ↦ le_iSup_of_le (j + m u) ?_
  apply le_inf
  · refine le_inf ((map_mono (inf_le_left.trans inf_le_left)).trans ?_)
      ((map_mono (inf_le_left.trans inf_le_right)).trans ?_)
    · exact ((isRayEquivariant_def _ _ _).mp hp m j).le
    · rw [neg_add, ← map_neg]
      exact ((isRayEquivariant_def _ _ _).mp hq m (-j)).le
  · exact (map_mono inf_le_right).trans ((End.mem_invtSubmodule_iff_map_le _).mp (ht _))

variable {m : Dual ℤ N} (hm : m u = 1)

include hm

omit ht in
private theorem exists_opposite_shift (j : ℤ) :
    ∃ e : M ≃ₗ[R] M, (∀ i, (P i).map e.toLinearMap = P (i + j)) ∧
      (∀ i, (Q i).map e.toLinearMap = Q (i - j)) ∧
      ∀ S : Submodule R M, (∀ l, S ∈ (a l).invtSubmodule) → S.map e.toLinearMap = S := by
  let v (b : Bool) := cond b u (-u)
  let F (b : Bool) := cond b P Q
  have he (b) : IsRayEquivariant a (v b) (F b) := by
    cases b
    · exact hq
    · exact hp
  obtain ⟨e, he', hs⟩ := exists_ray_shift he (j • m)
  exact ⟨e, by simpa [F, v, hm] using he' true,
    by simpa [F, v, hm, sub_eq_add_neg] using he' false, hs⟩

/-- Among invariant submodules, the translates generate the smallest one
containing the part of the central intersection in T. -/
theorem isLeast_matchingIntersections :
    IsLeast {S : Submodule R M | (∀ l, S ∈ (a l).invtSubmodule) ∧ (P 0 ⊓ Q 0) ⊓ T ≤ S}
      (J) := by
  refine ⟨⟨matchingIntersections_mem_invtSubmodule hp hq ht, ?_⟩, ?_⟩
  · simpa only [neg_zero] using inf_le_matchingIntersections (P := P) (Q := Q) (T := T) 0
  rintro S ⟨hs, hle⟩
  refine iSup_le fun j ↦ ?_
  obtain ⟨e, hP, hQ, hE⟩ := exists_opposite_shift hp hq hm j
  have h := map_mono (f := e.toLinearMap) hle
  rwa [Submodule.map_inf _ e.injective, Submodule.map_inf _ e.injective,
    hP, hQ, hE T ht, hE S hs, zero_add, zero_sub] at h

/-- For an invariant submodule the adjacent covering test is independent
of the cut, including when one of the two rows is constant. -/
theorem forall_inf_sup_inf_opposite_eq_iff :
    (∀ i, (P (i + 1) ⊓ T) ⊔ (Q (-i) ⊓ T) = T) ↔
      (P 1 ⊓ T) ⊔ (Q 0 ⊓ T) = T := by
  refine ⟨fun h ↦ by simpa using h 0, fun hs i ↦ ?_⟩
  obtain ⟨e, hP, hQ, hE⟩ := exists_opposite_shift hp hq hm i
  have h := congrArg (Submodule.map e.toLinearMap) hs
  rwa [Submodule.map_sup, Submodule.map_inf _ e.injective, Submodule.map_inf _ e.injective,
    hP, hQ, hE T ht, add_comm 1, zero_sub] at h

variable (ha : Antitone P) (hb : Antitone Q)

include ha hb in
/-- The matching intersections give the least invariant submodule of T
containing its entire central intersection and covered by the two zero
steps. This works even for nonexhaustive filtrations. -/
theorem isLeast_iSup_inf_opposite_with_sup_eq :
    IsLeast {S : Submodule R M | (∀ l, S ∈ (a l).invtSubmodule) ∧ S ≤ T ∧
      (P 0 ⊓ Q 0) ⊓ T ≤ S ∧ (P 0 ⊓ S) ⊔ (Q 0 ⊓ S) = S} (J) := by
  have H := isLeast_matchingIntersections hp hq ht hm
  refine ⟨⟨H.1.1, matchingIntersections_le, H.1.2, ?_⟩,
    fun S hS ↦ H.2 ⟨hS.1, hS.2.2.1⟩⟩
  have hq' : Monotone fun j ↦ Q (-j) := fun _ _ h ↦ hb (neg_le_neg h)
  have hc := ha.inf_sup_inf_iSup_eq hq' T 0
  rw [neg_zero] at hc
  exact le_antisymm (sup_le inf_le_right inf_le_right)
    (hc.ge.trans (sup_le_sup (inf_le_inf_right _ (ha (Order.le_succ 0))) le_rfl))

variable [IsModularLattice (Submodule R M)] (hex : T ≤ ⨆ j, P j) (hex' : T ≤ ⨆ j, Q j)

include ha hb hex hex'

/-- The same invariant submodule is the largest one inside T for which
the induced steps cover across a single adjacent cut. -/
theorem isGreatest_matchingIntersections :
    IsGreatest {S : Submodule R M | S ≤ T ∧ (∀ l, S ∈ (a l).invtSubmodule) ∧
      (P 1 ⊓ S) ⊔ (Q 0 ⊓ S) = S} (J) := by
  have hq' : Monotone fun j ↦ Q (-j) := fun _ _ h ↦ hb (neg_le_neg h)
  have he : T ≤ ⨆ j, Q (-j) := by
    exact hex'.trans (iSup_le fun i ↦ le_iSup_of_le (-i) (by rw [neg_neg]))
  have H := ha.isGreatest_iSup_inf_inf hq' hex he
  simp only [Order.succ_eq_add_one] at H
  have hi := matchingIntersections_mem_invtSubmodule hp hq ht
  refine ⟨⟨H.1.1, hi, (forall_inf_sup_inf_opposite_eq_iff hp hq hi hm).mp H.1.2⟩, ?_⟩
  rintro S ⟨hle, hs, hc⟩
  exact H.2 ⟨hle, (forall_inf_sup_inf_opposite_eq_iff hp hq hs hm).mpr hc⟩

/-- In a submodule with adjacent covering, containment in any other
invariant submodule is detected on the central intersection. In particular
this tests equality to the ambient module when it has adjacent covering. -/
theorem le_iff_inf_opposite_zero_le
    (hc : (P 1 ⊓ T) ⊔ (Q 0 ⊓ T) = T)
    {S : Submodule R M} (hs : ∀ l, S ∈ (a l).invtSubmodule) :
    T ≤ S ↔ (P 0 ⊓ Q 0) ⊓ T ≤ S := by
  refine ⟨fun h ↦ inf_le_right.trans h, fun h ↦ ?_⟩
  have H := isGreatest_matchingIntersections hp hq ht hm ha hb hex hex'
  exact (H.2 ⟨le_rfl, ht, hc⟩).trans ((isLeast_matchingIntersections hp hq ht hm).2 ⟨hs, h⟩)

end QPainleve.IntegralTorus
