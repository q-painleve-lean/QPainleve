/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Orientation.IntersectionForm
public import QPainleve.Algebra.Module.LinearMap.LeftInverse
public import QPainleve.Algebra.Module.Filtration.GeometricSeparation

/-!
# Joint separation from the action of entire weight lines

At a field-valued point, products with the opposite weight span
the identity. This supplies injective operators without choosing a
compatible trivialization of the system of lines.
-/

public section

open Module TauCeti Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {hN : finrank ℤ N = 2}

variable {ι K M : Type*} [Field K] {q : Kˣ} [AddCommGroup M] [Module K M]
    {F : ι → ℤ → Submodule K M} {v : ι → N}
    {L : Dual ℤ N → Type*} [∀ m, AddCommGroup (L m)] [∀ m, Module K (L m)]
    (A : ∀ m, L m →ₗ[K] Module.End K M)

include hN in
/-- The intrinsic weight action gives joint separation over a field.
Only the boundary commutation law, the identity in opposite products
and the forward action on steps are needed from the torus. -/
theorem iInf_iInf_eq_bot_of_weight_lines (hq : ¬ IsOfFinOrder q)
    (hd : ∀ m, finrank K (L m) = 1)
    (hi : ∀ m, 1 ∈ (A (-m)).range * (A m).range)
    (hc : ∀ w m (x : L (o.intersectionForm w)) (y : L m),
      A _ x * A _ y = ((q ^ m w : Kˣ) : K) • (A _ y * A _ x))
    (hF : ∀ m i j, map₂ (A m) ⊤ (F i j) ≤ F i (j + m (v i)))
    (l : ι → ℤ) [Module.Finite K (intersectionStep F l)] :
    (⨅ i, ⨅ j, F i j) = ⊥ := by
  have step (m : Dual ℤ N) : ∃ z, Function.Injective (A m z) ∧
      ∀ i j, (F i j).map (A m z) ≤ F i (j + m (v i)) := by
    obtain ⟨z, _, hz⟩ := finrank_eq_one_iff'.mp (hd m)
    have he : span K {z} = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ mem_span_singleton.mpr (hz x)
    obtain ⟨B, _, hB⟩ := LinearMap.exists_mul_eq_one_of_span_singleton (hi m) he
    refine ⟨z, LinearMap.injective_of_comp_eq_id _ _ hB, fun i j ↦ ?_⟩
    rw [← map₂_span_singleton_eq_map, he]
    exact hF m i j
  have := Module.finite_of_finrank_eq_succ hN
  let e := finBasisOfFinrankEq ℤ N hN
  obtain ⟨x, hx, hX⟩ := step (o.intersectionForm (e 0))
  obtain ⟨y, hy, hY⟩ := step (e.coord 0)
  have he := hc (e 0) (e.coord 0) x y
  simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, zpow_one] at he
  exact iInf_iInf_eq_bot_of_injective_twisted_shifts
    (b := fun i ↦ o.intersectionForm (e 0) (v i)) (u := fun i ↦ e.coord 0 (v i))
    (Units.isOfFinOrder_val.not.mpr hq) hx hy (fun z ↦ DFunLike.congr_fun he z) hX hY l

end QPainleve.IntegralTorus
