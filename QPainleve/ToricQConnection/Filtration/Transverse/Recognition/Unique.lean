/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Recognition.Basic
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Morphism

/-! # Uniqueness of the integral ray filtrations in transverse coordinates -/

public section

open Module Submodule TauCeti
open scoped Pointwise

namespace QPainleve.IntegralTorus

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    {B : Operators q (Module.End R M)} {c : ι → ℤ}
    {L : Fin 2 → Set M} {P Q : ι → ℤ → Submodule R M}
variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {v : ι → N} {x y : Dual ℤ N}
    (hy : y (o.transverse h x) = 1)

namespace IsTransverseFiltration

variable [Finite ι] (hu : ∀ i, IsPrimitive (v i)) (hv : Function.Injective v)
    (hb : ∀ i, x (v i) ≠ 0)

include hy hu hv hb

/-- Containment of both chart images for the same operators forces
containment at every step, relative to the two respective cuts. -/
theorem le_of_subset {L' : Fin 2 → Set M} {c' : ι → ℤ}
    (H : IsTransverseFiltration B (x ∘ v) (y ∘ v) c L P)
    (K : IsTransverseFiltration B (x ∘ v) (y ∘ v) c' L' Q)
    (hl : ∀ i, L i ⊆ L' i) (j : ι) (n : ℤ) :
    P j (c j + n) ≤ Q j (c' j + n) := by
  obtain ⟨w, hw, he⟩ := o.exists_apply_eq_one_and_intersectionForm_eq h hy
  let A := (rayOperatorEquiv o h q hw).symm B
  have hid (z) : Function.Semiconj (LinearMap.id : M →ₗ[R] M) (A z) (A z) := fun _ ↦ rfl
  have aux (l : Dual ℤ N) := mapsTo_halfSpace_iff hid l hv.injOn
    (fun i _ ↦ hu i) (fun i _ ↦ H.equivariant hw he i) (fun i _ ↦ K.equivariant hw he i)
    (fun i _ ↦ H.antitone i) (fun i _ ↦ K.antitone i) (fun i _ ↦ H.exhaustive i)
    (fun i _ ↦ H.finite i) c c'
  rcases lt_or_gt_of_ne (hb j) with hj | hj
  · have hn := aux (-x)
    simp only [LinearMap.neg_apply, neg_pos] at hn
    have h₁ := hl 1
    rw [H.chart, K.chart, ite_eq_right one_ne_zero, ite_eq_right one_ne_zero] at h₁
    exact hn.mp (fun _ hz ↦ h₁ hz) j hj n
  · have h₀ := hl 0
    rw [H.chart, K.chart, ite_eq_left rfl, ite_eq_left rfl] at h₀
    exact (aux x).mp (fun _ hz ↦ h₀ hz) j hj n

/-- For distinct primitive directions the two end charts determine every
integral step at a fixed cut. No infinite-order hypothesis is needed. -/
theorem eq (H : IsTransverseFiltration B (x ∘ v) (y ∘ v) c L P)
    (K : IsTransverseFiltration B (x ∘ v) (y ∘ v) c L Q) : P = Q := by
  funext j n
  simpa only [add_sub_cancel] using le_antisymm
    (H.le_of_subset hy hu hv hb K (fun _ ↦ Set.Subset.rfl) j (n - c j))
    (K.le_of_subset hy hu hv hb H (fun _ ↦ Set.Subset.rfl) j (n - c j))

end IsTransverseFiltration

end QPainleve.IntegralTorus
