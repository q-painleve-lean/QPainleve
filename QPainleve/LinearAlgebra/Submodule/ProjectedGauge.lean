/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.FilteredPerturbation
import Mathlib.Tactic.Abel

/-!
# Gauge correction leaving a prescribed summand

Write the correction variable as the sum of its projected part and its
complement. The former gives the change of basis and the latter records
the error that remains. We only invert the linearized equation on the
part to be removed.
-/

public section

namespace TauCeti.IsCompleteFiltration

variable {R A : Type*} [Ring R] [Ring A] [Module R A]
    {F G : ℕ → Submodule R A} {P T : A →+ A} {e : A}

/-- The nonlinear part of the projected gauge equation raises precision
on differences, including when the linear part loses precision. -/
private theorem sub_mem_projected_gauge_error
    (hle : ∀ n, F n ≤ G n)
    (hl : ∀ n, ∀ x ∈ F 0, ∀ y ∈ F n, x * y ∈ F (n + 1))
    (hr : ∀ n, ∀ x ∈ F n, ∀ y ∈ F 0, x * y ∈ F (n + 1))
    (hp : ∀ n, Set.MapsTo P (F n) (F n))
    (hT : ∀ n, Set.MapsTo (fun x ↦ x - T (P x)) (F n) (G n))
    (hm : ∀ n, ∀ y ∈ G n, e * y ∈ G (n + 1))
    (n : ℕ) (x : A) (hx : x ∈ F 0) (y : A) (hy : y ∈ F 0) (hxy : x - y ∈ F n) :
    (e * T (P x) - P x * (x - P x)) - (e * T (P y) - P y * (y - P y)) ∈ G (n + 1) := by
  have ht : T (P (x - y)) ∈ G n := by
    simpa using (G n).sub_mem (hle n hxy) (hT n hxy)
  have hc := (F n).sub_mem hxy (hp n hxy)
  have hd := (F 0).sub_mem hy (hp 0 hy)
  have h := (G (n + 1)).sub_mem (hm n _ ht) (hle _ ((F (n + 1)).add_mem
    (hl n _ (hp 0 hx) _ hc) (hr n _ (hp n hxy) _ hd)))
  rw [map_sub, map_sub] at h
  convert h using 1
  simp only [sub_mul, mul_sub]
  abel

private theorem projected_gauge_iff (P T : A →+ A) (e x : A) :
    x - T (P x) - (e * T (P x) - P x * (x - P x)) = e ↔
      (1 + P x) * (1 + (x - P x)) = (1 + e) * (1 + T (P x)) := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := (1 + P x) * _)]
  apply iff_of_eq
  congr 1
  simp only [mul_add, add_mul, one_mul, mul_one]
  abel

/-- A near-identity factorization relative to a projection. The change
of basis lies in the image of the projection. The remaining error lies
in its kernel. Both factors are uniquely determined within the filtration. -/
theorem existsUnique_projected_gauge_correction
    (hF : IsCompleteFiltration F)
    (hle : ∀ n, F n ≤ G n)
    (hl : ∀ n, ∀ x ∈ F 0, ∀ y ∈ F n, x * y ∈ F (n + 1))
    (hr : ∀ n, ∀ x ∈ F n, ∀ y ∈ F 0, x * y ∈ F (n + 1))
    (hp : ∀ n, Set.MapsTo P (F n) (F n))
    (hid : ∀ x ∈ F 0, P (P x) = P x)
    (hT : ∀ n, Set.BijOn (fun x ↦ x - T (P x)) (F n) (G n))
    (he : e ∈ G 0) (hm : ∀ n, ∀ y ∈ G n, e * y ∈ G (n + 1)) :
    ∃! p : A × A, p.1 ∈ F 0 ∧ p.2 ∈ F 0 ∧ P p.1 = p.1 ∧ P p.2 = 0 ∧
      IsUnit (1 + p.1) ∧ IsUnit (1 + p.2) ∧
      (1 + p.1) * (1 + p.2) = (1 + e) * (1 + T p.1) := by
  let f := AddMonoidHom.id A - T.comp P
  let g (x : A) := e * T (P x) - P x * (x - P x)
  have hb := hF.bijOn_sub_of_bijOn_of_sub_mem (f := f) (g := g) (G := G) hT
    (by simp [g]) (sub_mem_projected_gauge_error hle hl hr hp (fun n ↦ (hT n).mapsTo) hm)
  have hu (z : A) (hz : z ∈ F 0) : IsUnit (1 + z) :=
    hF.isUnit_one_add_of_mul_mem hz (fun n ↦ hl n z hz)
      fun y hy ↦ hF.antitone (Nat.zero_le 1) (hl 0 y hy z hz)
  obtain ⟨x, hx, hxe⟩ := hb.surjOn he
  have hp' := hp 0 hx
  have hc := (F 0).sub_mem hx hp'
  refine ⟨(P x, x - P x), ⟨hp', hc, hid _ hx, by simp [hid _ hx], hu _ hp',
    hu _ hc, (projected_gauge_iff P T e x).mp hxe⟩, ?_⟩
  rintro ⟨v, w⟩ ⟨hv, hw, hv', hw', -, -, h⟩
  change P v = v at hv'
  change P w = 0 at hw'
  have ha : P (v + w) = v := by rw [map_add, hv', hw', add_zero]
  have hc' : v + w - P (v + w) = w := by rw [ha, add_sub_cancel_left]
  have h' : f (v + w) - g (v + w) = e := by
    apply (projected_gauge_iff P T e (v + w)).mpr
    rwa [hc', ha]
  have heq : v + w = x := hb.injOn ((F 0).add_mem hv hw) hx (h'.trans hxe.symm)
  rw [← heq, hc', ha]

end TauCeti.IsCompleteFiltration
