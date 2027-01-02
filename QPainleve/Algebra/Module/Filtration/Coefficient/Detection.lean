/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection.Basic
public import QPainleve.Algebra.Module.Filtration.Coefficient.Basic

/-! # Detection of intersections by equivariant coefficients -/

public section

namespace Submodule

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {l r : ι → ℤ}
  (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
  {C : ι → Module.End R M} {c : ι → ℤ → R}
  (hc : ∀ i, ∀ n < r i, ∀ x ∈ F i n, C i x - c i n • x ∈ F i (n + 1))
  (hs : ∀ i, ∀ s ∈ Set.Ico (l i) (r i), ∀ n < s, IsUnit (c i s - c i n))

/-- Vanishing of the indicated coefficient ranges detects the upper
intersection, independently of any rank condition. -/
theorem mem_intersectionStep_iff_coeff_eq_zero {x : M} (hx : x ∈ intersectionStep F l) :
    x ∈ intersectionStep F r ↔ ∀ i, ∀ s : Set.Ico (l i) (r i),
      Module.End.filtrationCoeff (ha i) (hex i)
        (fun n hn ↦ hc i n (hn.trans_lt s.property.2)) (hs i s s.property) x = 0 := by
  rw [mem_intersectionStep]
  refine forall_congr' fun i ↦ ?_
  rw [Module.End.mem_iff_forall_filtrationCoeff_eq_zero (ha i) (hex i) (hc i) (hs i)
    ((mem_intersectionStep F).mp hx i), Subtype.forall]

end Submodule
