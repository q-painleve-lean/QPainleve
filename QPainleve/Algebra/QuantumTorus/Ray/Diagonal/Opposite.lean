/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
public import QPainleve.Algebra.QuantumTorus.Ray.Denominator
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace

/-! # Principal parts on the two open half-spaces after opposite cuts -/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} {u : N} {x : Dual ℤ N}
    {D : Submodule R M} (hd : ∀ l, D ∈ (a l).invtSubmodule)
    (pos : Option {i // v i = u}) (neg : Option {i // v i = -u})
    (hv : ∀ i, i ∈ pos.map Subtype.val ∨ i ∈ neg.map Subtype.val →
      IsRayEquivariant a (v i) (P i) ∧ Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hx : x u = 0)
    (hn : ∀ i, x (v i) ≠ 0 → IsRayEquivariant a (v i) (P i) ∧
      Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R
        (((P i 0).comap D.subtype).Subquotient ((P i 1).comap D.subtype)))
    (hinj : Set.InjOn v {i | x (v i) ≠ 0})

local notation "κ" => {i // x (v i) ≠ 0}

include hd hn hinj in
/-- Denominators on the invariant submodule for both signs of the character
suffice for surjectivity on each open half-space. -/
theorem surjective_pi_mkQ_inf_of_opposite_denominators [Finite κ] {H : Submodule R M}
    (hh : ∀ m : Dual ℤ N, m = x ∨ m = -x →
      (H.comap D.subtype).HasPolynomialDenominators ((a (of (ofAdd m))).restrict (hd _)))
    (c : κ → ℤ) :
    let T := H ⊓ D
    let B (i : κ) := (P i.val (c i)).comap T.subtype
    Surjective (LinearMap.pi fun i : {i : κ // 0 < x (v i.val)} ↦ (B i).mkQ) ∧
    Surjective (LinearMap.pi fun i : {i : κ // ¬0 < x (v i.val)} ↦ (B i).mkQ) := by
  intro T B
  have side (p : κ → Prop) (m : Dual ℤ N) (hm : m = x ∨ m = -x)
      (hp : ∀ i : Subtype p, 0 < m (v i.val.val)) :
      Surjective (LinearMap.pi fun i : Subtype p ↦ (B i).mkQ) := by
    have hg (i : Subtype p) := (hn _ i.val.property).2
    refine surjective_pi_mkQ_inf_of_halfSpace (fun i : Subtype p ↦ (hn _ i.val.property).1) hd
      (fun i ↦ (hg i).1) (fun i ↦ (hg i).2.1) (fun i ↦ (hg i).2.2.2) ?_
      (fun i ↦ (hg i).2.2.1) hp (hh m hm)
      (fun i ↦ c i.val)
    exact fun i j h ↦ Subtype.ext (Subtype.ext (hinj i.val.property j.val.property h))
  refine ⟨side _ x (.inl rfl) (fun i ↦ i.property), side _ (-x) (.inr rfl) (fun i ↦ ?_)⟩
  rw [LinearMap.neg_apply, neg_pos]
  exact lt_of_le_of_ne (le_of_not_gt i.property) i.val.property

local notation "F₊" => Option.elim pos (⊤ : ℤ → Submodule R M) (fun i ↦ P (Subtype.val i))
local notation "F₋" => Option.elim neg (⊤ : ℤ → Submodule R M) (fun i ↦ P (Subtype.val i))

include hd hv hx hn hinj in
/-- Each of the two diagonals, restricted to an invariant submodule and
cut by both opposite rows, is onto. Neither vertical ray need be present.
Each vertical row is selected explicitly. A missing row contributes
the whole module, and unselected vertical rows require no hypotheses. -/
theorem surjective_pi_mkQ_inf_opposite [Finite κ] (r s : ℤ) (c : κ → ℤ) :
    let T := (F₊ r ⊓ F₋ s) ⊓ D
    let B (i : κ) := (P i.val (c i)).comap T.subtype
    Surjective (LinearMap.pi fun i : {i : κ // 0 < x (v i.val)} ↦ (B i).mkQ) ∧
    Surjective (LinearMap.pi fun i : {i : κ // ¬0 < x (v i.val)} ↦ (B i).mkQ) := by
  refine surjective_pi_mkQ_inf_of_opposite_denominators hd hn hinj
    (H := F₊ r ⊓ F₋ s) (fun m hm ↦ ?_) c
  have h : m u = 0 := by rcases hm with rfl | rfl <;> simp [hx]
  exact (hasPolynomialDenominators_inf_selected pos neg hv h r s).comap rfl

end QPainleve.IntegralTorus
