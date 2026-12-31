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
    {D : Submodule R M} (hd : ∀ l, D ∈ (a l).invtSubmodule)
    (pos : Option {i // v i = u}) (neg : Option {i // v i = -u})
    (hv : ∀ i, i ∈ pos.map Subtype.val ∨ i ∈ neg.map Subtype.val →
      IsRayEquivariant a (v i) (P i) ∧ Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hx : x u = 0)
    (hn : ∀ i, x (v i) ≠ 0 → IsRayEquivariant a (v i) (P i) ∧
      Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ IsNoetherian R
        (((P i 0).comap D.subtype).Subquotient ((P i 1).comap D.subtype)))
    (hinj : Set.InjOn v {i | x (v i) ≠ 0})

local notation "F₊" => Option.elim pos (⊤ : ℤ → Submodule R M) (fun i ↦ P (Subtype.val i))
local notation "F₋" => Option.elim neg (⊤ : ℤ → Submodule R M) (fun i ↦ P (Subtype.val i))
local notation "κ" => {i // x (v i) ≠ 0}

private theorem denominators_selected {z : N} (k : Option {i // v i = z})
    (hk : ∀ i, i ∈ k.map Subtype.val → IsRayEquivariant a (v i) (P i) ∧
      Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R ((P i 0).Subquotient (P i 1)))
    (m : Dual ℤ N) (hm : m z = 0) (t : ℤ) :
    let U := k.elim (⊤ : ℤ → Submodule R M) (fun i ↦ P i.val) t
    U.HasPolynomialDenominators (a (of (ofAdd m))) ∧ U ≤ U.comap (a (of (ofAdd m))) := by
  cases k with
  | none => exact ⟨hasPolynomialDenominators_top _, by simp⟩
  | some i =>
    obtain ⟨he, ha, he', hd', hf⟩ := hk i.val rfl
    have h : m (v i.val) = 0 := by rw [i.property, hm]
    refine ⟨he.hasPolynomialDenominators h ha he' hd' hf t, ?_⟩
    exact map_le_iff_le_comap.mp (((isRayEquivariant_def _ _ _).mp he m t).le.trans
      (by rw [h, add_zero]; exact le_rfl))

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
  intro T B
  have side (p : κ → Prop) (m : Dual ℤ N) (hm : m u = 0)
      (hp : ∀ i : Subtype p, 0 < m (v i.val.val)) :
      Surjective (LinearMap.pi fun i : Subtype p ↦ (B i).mkQ) := by
    have hg (i : Subtype p) := (hn _ i.val.property).2
    obtain ⟨hpos, hmap⟩ := denominators_selected (a := a) (P := P) pos
      (fun i h ↦ hv i (.inl h)) m hm r
    have hneg := denominators_selected (a := a) (P := P) neg
      (fun i h ↦ hv i (.inr h)) m (by simp [hm]) s
    refine surjective_pi_mkQ_inf_of_halfSpace (fun i : Subtype p ↦ (hn _ i.val.property).1) hd
      (fun i ↦ (hg i).1) (fun i ↦ (hg i).2.1) (fun i ↦ (hg i).2.2.2) ?_
      (fun i ↦ (hg i).2.2.1) hp (hpos.inf hneg.1 hmap)
      (fun i ↦ c i.val)
    exact fun i j h ↦ Subtype.ext (Subtype.ext (hinj i.val.property j.val.property h))
  refine ⟨side _ x hx (fun i ↦ i.property), side _ (-x) (by simp [hx]) (fun i ↦ ?_)⟩
  rw [LinearMap.neg_apply, neg_pos]
  exact lt_of_le_of_ne (le_of_not_gt i.property) i.val.property

end QPainleve.IntegralTorus
