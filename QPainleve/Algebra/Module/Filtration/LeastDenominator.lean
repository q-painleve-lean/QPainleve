/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection.Basic
public import QPainleve.Algebra.Module.Filtration.Denominator.Basic
import QPainleve.Algebra.Module.Filtration.Grade.Restriction
import TauCeti.LinearAlgebra.Submodule.Filtration

/-! # Least denominators for changes of filtration bounds -/

public section

open Polynomial Submodule Submodule.IntersectionStep

namespace Module.End

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {D : Module.End R M} {T : N →ₗ[R] M}
  {H : Submodule R N} {P : ι → ℤ → Submodule R M} {h k : ι → ℤ}

/-- A pole is necessary at every rising bound when the image fills that grade
and the grade detects scalars. No hypothesis on the other grades is needed. -/
theorem mapsTo_intersectionStep_iff_prod_dvd [Fintype ι] {e : ι → R}
    (hp : ∀ i, Antitone (P i)) (hk : ∀ i, k i ≤ h i + 1)
    (ht : H.map T = intersectionStep P h)
    (hd : ∀ i, k i ≤ h i → D ∈ (P i (k i)).endPreserving R)
    (hc : ∀ i, h i < k i → ∀ x ∈ P i (h i), D x - e i • x ∈ P i (h i + 1))
    (hl : ∀ i, h i < k i → Function.Surjective (toGrade P (h := h) (j := i) rfl))
    (hf : ∀ i, h i < k i → FaithfulSMul R ((P i (h i)).Subquotient (P i (h i + 1))))
    (he : {i | h i < k i}.Pairwise fun i j ↦ IsRegular (e i - e j)) (p : R[X]) :
    Set.MapsTo (aeval D p ∘ₗ T) H (intersectionStep P k) ↔
      (∏ i with h i < k i, (X - C (e i))) ∣ p := by
  have hm {x} (hx : x ∈ H) : T x ∈ intersectionStep P h :=
    ht ▸ (show T x ∈ H.map T from ⟨x, hx, rfl⟩)
  rw [intersectionStep_def]
  apply mapsTo_aeval_iff_prod_dvd (U := fun i ↦ P i (h i)) (V := fun i ↦ P i (k i))
  · simpa using fun i (hi : h i < k i) ↦ hp i hi.le
  · simpa using hd
  · exact fun i hi x hx ↦ hp i (hk i) (hc i (Finset.mem_filter.mp hi).2 x hx)
  · exact fun i _ _ hx ↦ intersectionStep_le P i (hm hx)
  · exact fun i hi _ hx ↦ hp i (by simpa using hi) (intersectionStep_le P i (hm hx))
  · intro i hi r hr
    have hi' := (Finset.mem_filter.mp hi).2
    have := hf i hi'
    apply FaithfulSMul.eq_of_smul_eq_smul (α := (P i (h i)).Subquotient (P i (h i + 1)))
    intro y
    obtain ⟨x, rfl⟩ := hl i hi' y
    obtain ⟨z, hz, heq⟩ := show x.val ∈ H.map T from ht.symm ▸ x.property
    rw [zero_smul, ← map_smul, toGrade_apply, Subquotient.mk_eq_zero_iff]
    change r • x.val ∈ P i (h i + 1)
    rw [← heq]
    exact hp i (Int.add_one_le_of_lt hi') (hr z hz)
  · simpa using he

/-- For exhaustive filtrations, separation from the other lower grades
provides the required lifts. Only the rising grades must detect scalars. -/
theorem mapsTo_iff_prod_dvd [Fintype ι] {e : ι → ℤ → R}
    (hp : ∀ i, Antitone (P i)) (hx : ∀ i, ⨆ n, P i n = ⊤)
    (ht : H.map T = intersectionStep P h) (hk : ∀ i, k i ≤ h i + 1)
    (hc : ∀ i n, ∀ x ∈ P i n, D x - e i n • x ∈ P i (n + 1))
    (hs : ∀ i, h i < k i → ∀ j, j ≠ i → ∀ m < h j, IsUnit (e j m - e i (h i)))
    (hr : {i | h i < k i}.Pairwise fun i j ↦ IsRegular (e i (h i) - e j (h j)))
    (hf : ∀ i, h i < k i → FaithfulSMul R ((P i (h i)).Subquotient (P i (h i + 1)))) (p : R[X]) :
    Set.MapsTo (aeval D p ∘ₗ T) H (intersectionStep P k) ↔
      (∏ i with h i < k i, (X - C (e i (h i)))) ∣ p := by
  refine mapsTo_intersectionStep_iff_prod_dvd hp hk ht ?_ (fun i _ ↦ hc i (h i)) ?_ hf hr p
  · intro i _
    exact (mem_endPreserving R).mpr fun _ hx ↦
      D.le_comap_of_scalar (hp i (by omega : k i ≤ k i + 1)) _ (hc i (k i)) hx
  · intro i hi y
    obtain ⟨x, hxy, _⟩ := exists_toGrade_eq hp hx hc h h i (fun _ _ ↦ le_rfl) (hs i hi) y
    exact ⟨x, hxy⟩

end Module.End
