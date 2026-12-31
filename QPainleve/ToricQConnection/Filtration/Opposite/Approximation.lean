/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace
import QPainleve.ToricQConnection.Filtration.Opposite.Jets

/-! # Principal parts on the two open half-spaces after opposite cuts -/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} {u : N} {x : Dual ℤ N}
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    {D : Submodule R M} (hd : ∀ l, D ∈ (a l).invtSubmodule)
    (hv : ∀ i, v i = u ∨ v i = -u → Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hx : x u = 0)
    (hn : ∀ i, x (v i) ≠ 0 → Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ IsNoetherian R
        (((P i 0).comap D.subtype).Subquotient ((P i 1).comap D.subtype)))
    (hinj : Set.InjOn v {i | x (v i) ≠ 0})

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "κ" => {i // x (v i) ≠ 0}

include he hd hv hx hn hinj in
/-- Each of the two diagonals, restricted to an invariant submodule and
cut by both opposite rows, is onto. Neither vertical ray need be present.
No assumption on a row outside these directions is needed. -/
theorem surjective_pi_mkQ_inf_opposite [Finite κ] (r s : ℤ) (c : κ → ℤ) :
    let T := (F u r ⊓ F (-u) s) ⊓ D
    let B (i : κ) := (P i.val (c i)).comap T.subtype
    Surjective (LinearMap.pi fun i : {i : κ // 0 < x (v i.val)} ↦ (B i).mkQ) ∧
    Surjective (LinearMap.pi fun i : {i : κ // ¬0 < x (v i.val)} ↦ (B i).mkQ) := by
  intro T B
  have side (p : κ → Prop) (m : Dual ℤ N) (hm : m u = 0)
      (hp : ∀ i : Subtype p, 0 < m (v i.val.val)) :
      Surjective (LinearMap.pi fun i : Subtype p ↦ (B i).mkQ) := by
    have hg (i : Subtype p) := hn _ i.val.property
    refine surjective_pi_mkQ_inf_of_halfSpace (fun i : Subtype p ↦ he i.val.val) hd
      (fun i ↦ (hg i).1) (fun i ↦ (hg i).2.1) (fun i ↦ (hg i).2.2.2) ?_
      (fun i ↦ (hg i).2.2.1) hp (hasPolynomialDenominators_inf_opposite he hv hm r s)
      (fun i ↦ c i.val)
    exact fun i j h ↦ Subtype.ext (Subtype.ext (hinj i.val.property j.val.property h))
  refine ⟨side _ x hx (fun i ↦ i.property), side _ (-x) (by simp [hx]) (fun i ↦ ?_)⟩
  rw [LinearMap.neg_apply, neg_pos]
  exact lt_of_le_of_ne (le_of_not_gt i.property) i.val.property

end QPainleve.IntegralTorus
