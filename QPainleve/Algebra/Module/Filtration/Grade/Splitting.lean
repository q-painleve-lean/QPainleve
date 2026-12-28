/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Grade.Interval
import Mathlib.Algebra.Order.Interval.Set.SuccPred
import Mathlib.Order.SuccPred.Int

/-! # Splitting finite filtration intervals over a coefficient ring -/

public section

namespace Submodule

open Module

variable {R A M : Type*} [Semiring R] [Ring A] [SMul R A] [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower R A M]
    {F : ℤ → Submodule A M} {l r : ℤ}

/-- The interval is a product of the grades, without separation of
eigenvalues or any need to split the filtration in the ambient module.
The last grade need not be projective. -/
theorem nonempty_filtrationIntervalEquiv_pi
    (ha : ∀ i, l ≤ i → i < r → F (i + 1) ≤ F i)
    (hp : ∀ i, l ≤ i → i + 1 < r → Projective R ((F i).Subquotient (F (i + 1))))
    (h : l ≤ r) :
    Nonempty ((F l).Subquotient (F r) ≃ₗ[R]
      ∀ j : Set.Ico l r, (F j).Subquotient (F (j + 1))) := by
  induction r using Int.inductionOn' (b := l) with
  | pred r hr => omega
  | zero =>
    have : Subsingleton ((F l).Subquotient (F l)) :=
      Subquotient.subsingleton_iff.mpr le_rfl
    rw [Set.Ico_self]
    exact ⟨LinearEquiv.ofSubsingleton ..⟩
  | succ r hr ih =>
    obtain ⟨e⟩ := ih (fun i hi hi' ↦ ha i hi (by omega))
      (fun i hi hi' ↦ hp i hi (by omega)) hr
    have hl : F r ≤ F l := by
      have hm : AntitoneOn F (Set.Icc l r) := by
        apply antitoneOn_of_succ_le Set.ordConnected_Icc
        intro i _ hi hj
        have h' : i + 1 ≤ r := hj.2
        exact ha i hi.1 (by omega)
      exact hm (Set.left_mem_Icc.mpr hr) (Set.right_mem_Icc.mpr hr) hr
    have := projective_filtrationInterval (R := R) (F := F)
      (fun i hi hi' ↦ ha i hi (by omega)) hr (fun i hi hi' ↦ hp i hi (by omega))
    obtain ⟨he, hi, hs⟩ := Subquotient.shortExact_restrictScalars R hl (ha r hr (by omega))
    obtain ⟨g, -, -⟩ := he.exists_linearEquiv_prod_of_projective hi hs
    rw [← Set.insert_Ico_right_eq_Ico_add_one hr]
    let B (i : ℤ) := (F i).Subquotient (F (i + 1))
    let j := (Set.subtypeInsertEquivOption (show r ∉ Set.Ico l r by simp)).symm
    let T := LinearEquiv.piCongrLeft R (fun i : ↥(insert r (Set.Ico l r)) ↦ B i) j
    exact ⟨g.trans ((LinearEquiv.prodCongr (LinearEquiv.refl R _) e).trans
      ((LinearEquiv.piOptionEquivProd R (M := fun i ↦ B (j i))).symm.trans T))⟩

end Submodule
