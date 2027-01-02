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

include hy

/-- Containment of the chart containing a ray forces containment at every
step of that ray, relative to the two respective cuts. Only rays on the
same side of the transverse coordinate enter the hypotheses. -/
theorem le_of_subset {L' : Fin 2 → Set M} {c' : ι → ℤ}
    (H : IsTransverseFiltration B (x ∘ v) (y ∘ v) c L P)
    (K : IsTransverseFiltration B (x ∘ v) (y ∘ v) c' L' Q)
    {j : ι} (hj : x (v j) ≠ 0)
    (hfin : {i | 0 < x (v j) * x (v i)}.Finite)
    (hu : ∀ i, 0 < x (v j) * x (v i) → IsPrimitive (v i))
    (hv : Set.InjOn v {i | 0 < x (v j) * x (v i)})
    (hl : L (if 0 < x (v j) then 0 else 1) ⊆ L' (if 0 < x (v j) then 0 else 1)) (n : ℤ) :
    P j (c j + n) ≤ Q j (c' j + n) := by
  let A := (rayOperatorEquiv o h q ((o.apply_intersectionFormEquiv_symm h x y).trans hy)).symm B
  have hid (z) : Function.Semiconj (LinearMap.id : M →ₗ[R] M) (A z) (A z) := fun _ ↦ rfl
  have aux (l : Dual ℤ N) (hs : ∀ i, 0 < l (v i) ↔ 0 < x (v j) * x (v i)) :=
    have hset : {i | 0 < l (v i)} = {i | 0 < x (v j) * x (v i)} := Set.ext hs
    haveI : Finite {i // 0 < l (v i)} := (hset.symm ▸ hfin).to_subtype
    mapsTo_halfSpace_iff hid l (hset.symm ▸ hv) (fun i hi ↦ hu i ((hs i).mp hi))
      (fun i _ ↦ H.equivariant hy i) (fun i _ ↦ K.equivariant hy i)
      (fun i _ ↦ H.antitone i) (fun i _ ↦ K.antitone i) (fun i _ ↦ H.exhaustive i)
      (fun i _ ↦ H.finite i) c c'
  rcases lt_or_gt_of_ne hj with hj | hj
  · have hn := aux (-x) fun i ↦ by
      rw [LinearMap.neg_apply, neg_pos, ← neg_mul_neg, mul_pos_iff_of_pos_left (neg_pos.mpr hj),
        neg_pos]
    simp only [LinearMap.neg_apply, neg_pos] at hn
    rw [ite_eq_right (lt_asymm hj), H.chart, K.chart, ite_eq_right one_ne_zero,
      ite_eq_right one_ne_zero] at hl
    exact hn.mp (fun _ hz ↦ hl hz) j hj n
  · have hp := aux x fun i ↦ (mul_pos_iff_of_pos_left hj).symm
    rw [ite_eq_left hj, H.chart, K.chart, ite_eq_left rfl, ite_eq_left rfl] at hl
    exact hp.mp (fun _ hz ↦ hl hz) j hj n

/-- For distinct primitive directions the two end charts determine every
integral step at a fixed cut. No infinite-order hypothesis is needed. -/
theorem eq [Finite ι] (hu : ∀ i, IsPrimitive (v i)) (hv : Function.Injective v)
    (hb : ∀ i, x (v i) ≠ 0)
    (H : IsTransverseFiltration B (x ∘ v) (y ∘ v) c L P)
    (K : IsTransverseFiltration B (x ∘ v) (y ∘ v) c L Q) : P = Q := by
  funext j n
  simpa only [add_sub_cancel] using le_antisymm
    (H.le_of_subset hy K (hb j) (Set.toFinite _) (fun i _ ↦ hu i) hv.injOn Set.Subset.rfl
      (n - c j))
    (K.le_of_subset hy H (hb j) (Set.toFinite _) (fun i _ ↦ hu i) hv.injOn Set.Subset.rfl
      (n - c j))

end IsTransverseFiltration

end QPainleve.IntegralTorus
