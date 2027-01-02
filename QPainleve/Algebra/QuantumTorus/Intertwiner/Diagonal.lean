/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Intertwiner.Restriction
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Diagonal.Translates

/-!
# Intertwining on the overlaps of a generating cut

The coordinate need not preserve the cut. It suffices that the part
carried back into the cut still generates under the other operator.
-/

public section

open scoped Pointwise
open Module Submodule Function LinearMap.GeneralLinearGroup

namespace QPainleve.IntegralTorus.Operators

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {q : Rˣ}
    (p : Operators q (End R M)) (r : Operators q (End R N))

variable [Finite ι] {P : ι → ℤ → Submodule R M} {b c d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (ht : ∀ i n, p.F • P i n = P i (n + b i)) (hb : ∀ i, b i ≠ 0)
    (hs : Surjective (filtrationDiagonal P d))

local notation "U" => intersectionStep P c

include ha he ht hb hs

/-- A map on a cut extends uniquely to a torus intertwiner exactly when
it commutes with each operator wherever the two arguments belong to the
cut. The tighter cut at `e` can be any generating submodule of this form
on which the coordinate stays within the original bounds. -/
theorem existsUnique_semiconj_lift_of_surjective_filtrationDiagonal_iff
    {e : ι → ℤ} (hc : c ≤ e) (hd : e ⊔ (e + b) ≤ d)
    (hX : (intersectionStep P e).map p.X.val ≤ U) (f : U →ₗ[R] N) :
    (∃! g : M →ₗ[R] N, (∀ x : U, g x.val = f x) ∧ ∀ z, Semiconj g (p.lift z) (r.lift z)) ↔
      (∀ x y : U, p.X • x.val = y.val → f y = r.X • f x) ∧
        ∀ x y : U, p.F • x.val = y.val → f y = r.F • f x := by
  have ht' : ∀ i n, (P i n).map (toLinearEquiv p.F).toLinearMap = P i (n + b i) := ht
  have hl := (sup_le_sup hc (add_le_add_left hc b)).trans hd
  have hgen : ⨆ j : ℤ, p.F ^ j • intersectionStep P e = ⊤ := by
    change (⨆ j : ℤ, generalLinearEquiv R M (p.F ^ j) • intersectionStep P e) = ⊤
    simp_rw [map_zpow]
    exact iSup_zpow_smul_intersectionStep_eq_top_of_surjective ha ht' hb hd hs he
  rw [p.existsUnique_semiconj_lift_iff_of_iSup_zpow_smul_eq_top r
    (antitone_intersectionStep P ha hc) hX hgen]
  exact and_congr_right' (existsUnique_semiconj_of_surjective_filtrationDiagonal_iff
    ha ht' hb hl hs he (toLinearEquiv r.F) f)

end QPainleve.IntegralTorus.Operators
