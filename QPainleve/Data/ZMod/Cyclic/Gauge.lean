/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import TauCeti.Data.ZMod.Torsor

/-!
# Diagonal changes of basis on a cycle

For unit step `a`, weights on the arrows `i → i + a` are equivalent under a
vertex rescaling exactly when their products agree.
-/

public section

namespace ZMod

variable {m : ℕ} [NeZero m] {G : Type*} [CommGroup G]

/-- A vertex rescaling preserves the product, for any translation step. -/
theorem prod_eq_of_cyclicGauge {a : ZMod m} {u v g : ZMod m → G}
    (hg : ∀ i, g (i + a) * u i = v i * g i) : ∏ i, u i = ∏ i, v i := by
  have h := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hg i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    show ∏ i, g (i + a) = ∏ i, g i from Equiv.prod_comp (Equiv.addRight a) g,
    mul_comm (∏ i, v i)] at h
  exact mul_left_cancel h

/-- Rescaling between two systems of arrow weights exists and is unique with a prescribed
value at a base vertex precisely when the two products agree. -/
theorem existsUnique_cyclicGauge_iff {a : ZMod m} (ha : IsUnit a)
    (u v : ZMod m → G) (b : ZMod m) (t : G) :
    (∃! g : ZMod m → G, g b = t ∧ ∀ i, g (i + a) * u i = v i * g i) ↔
      ∏ i, u i = ∏ i, v i := by
  constructor
  · rintro ⟨g, ⟨_, hg⟩, -⟩
    exact prod_eq_of_cyclicGauge hg
  let e := ha.unit.mulRight
  have he (j : ZMod m) : e (1 + j) = e j + a := by
    simp [e, add_mul, add_comm]
  intro h
  have hs : ∑ j, Additive.ofMul (v (e j) / u (e j)) = 0 := by
    rw [← ofMul_prod, Finset.prod_div_distrib, Equiv.prod_comp e v, Equiv.prod_comp e u,
      h, div_self']
    rfl
  obtain ⟨z, hz⟩ := TauCeti.exists_forall_vadd_one_eq_add (n := m) hs
  let g (i : ZMod m) := (z (e.symm i)).toMul / (z (e.symm b)).toMul * t
  have hg (i : ZMod m) : g (i + a) * u i = v i * g i := by
    obtain ⟨j, rfl⟩ := e.surjective i
    have hz' : (z (1 + j)).toMul = (z j).toMul * (v (e j) / u (e j)) := hz j
    simp only [g, ← he, Equiv.symm_apply_apply, hz']
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_right_comm _ t, mul_assoc _ (_ / _) _,
      div_mul_cancel]
    simp only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  have hb : g b = t := by simp [g]
  refine ⟨g, ⟨hb, hg⟩, ?_⟩
  rintro f ⟨hfb, hf⟩
  have hinv (j : ZMod m) : f (e (1 + j)) / g (e (1 + j)) = f (e j) / g (e j) := by
    rw [he, ← mul_div_mul_right_eq_div _ _ (u (e j)), hf, hg, mul_div_mul_left_eq_div]
  funext i
  have hfg := TauCeti.eq_of_forall_vadd_one_eq (n := m)
    (f := fun j ↦ f (e j) / g (e j)) hinv (e.symm b) (e.symm i)
  simpa [hb, hfb, div_eq_one] using hfg

/-- For a generating step the product is the only obstruction to a vertex rescaling. -/
theorem exists_cyclicGauge_iff {a : ZMod m} (ha : IsUnit a) (u v : ZMod m → G) :
    (∃ g : ZMod m → G, ∀ i, g (i + a) * u i = v i * g i) ↔
      ∏ i, u i = ∏ i, v i := by
  constructor
  · rintro ⟨g, hg⟩
    exact prod_eq_of_cyclicGauge hg
  · intro h
    obtain ⟨g, ⟨-, hg⟩, -⟩ := (existsUnique_cyclicGauge_iff ha u v 0 1).mpr h
    exact ⟨g, hg⟩

end ZMod
