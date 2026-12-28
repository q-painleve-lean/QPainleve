/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic

/-! # Lifting simultaneous quotient classes with an extra bound -/

public section

namespace Submodule

variable {R A M ι : Type*} [Semiring R] [Ring A] [SMul R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

open LinearMap

/-- Bounded simultaneous restriction is onto precisely when the bounded
diagonal and the product of the denominators span the full product. -/
theorem surjective_restriction_comp_subtype_iff_sup (P Q : ι → Submodule A M)
    (U : Submodule R M) :
    Function.Surjective (((Subquotient.restriction P Q).restrictScalars R).comp
      (U.comap ((⨅ i, P i).subtype.restrictScalars R)).subtype) ↔
      LinearMap.range (((LinearMap.pi fun i ↦ inclusion (iInf_le P i)).restrictScalars R).comp
        (U.comap ((⨅ i, P i).subtype.restrictScalars R)).subtype) ⊔
      (Submodule.pi Set.univ fun i ↦ (Q i).comap (P i).subtype).restrictScalars R = ⊤ := by
  let D := LinearMap.pi fun i ↦ inclusion (iInf_le P i)
  let q := LinearMap.piMap fun i ↦ ((Q i).comap (P i).subtype).mkQ
  have hq : Function.Surjective q := Function.Surjective.piMap fun _ ↦ mkQ_surjective _
  have hqr : Function.Surjective (q.restrictScalars R) := hq
  have he : Subquotient.restriction P Q = q.comp D := by
    refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    exact Subquotient.restriction_apply P Q x i
  rw [he, restrictScalars_comp, comp_assoc, ← range_eq_top, range_comp,
    LinearMap.map_eq_top_iff (range_eq_top.mpr hqr), ker_restrictScalars]
  simp only [q, D, ker_piMap, ker_mkQ]

/-- The initial band surjects onto the first-order product exactly when
representatives can be taken simultaneously subject to the extra bound. -/
theorem surjective_restriction_comp_subtype_iff (P : ι → Submodule A M)
    (Q : ι → Submodule A M) (U : Submodule R M) (h : Q ≤ P) :
    Function.Surjective (((Subquotient.restriction P Q).restrictScalars R).comp
      (U.comap ((⨅ i, P i).subtype.restrictScalars R)).subtype) ↔
      ∀ y : ∀ i, P i, ∃ x ∈ U, ∀ i, x - (y i).val ∈ Q i := by
  rw [surjective_restriction_comp_subtype_iff_sup, eq_top_iff']
  refine forall_congr' fun y ↦ ?_
  rw [mem_sup]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, w, hw, hw'⟩
    refine ⟨x.val.val, x.prop, fun i ↦ ?_⟩
    rw [← hw', Pi.add_apply, Submodule.coe_add]
    change x.val.val - (x.val.val + (w i).val) ∈ Q i
    rw [sub_add_cancel_left]
    exact (Q i).neg_mem (hw i (Set.mem_univ _))
  · rintro ⟨x, hx, hq⟩
    have hp : x ∈ ⨅ i, P i := (mem_iInf _).mpr fun i ↦
      ((P i).sub_mem_iff_left (y i).prop).mp (h i (hq i))
    let v : ↥(⨅ i, P i) := ⟨x, hp⟩
    let u : ∀ i, P i := fun i ↦ inclusion (iInf_le P i) v
    refine ⟨u, ⟨⟨v, hx⟩, rfl⟩, y - u, ?_, add_sub_cancel ..⟩
    intro i _
    change (y i).val - x ∈ Q i
    rw [← neg_sub]
    exact (Q i).neg_mem (hq i)

end Submodule
