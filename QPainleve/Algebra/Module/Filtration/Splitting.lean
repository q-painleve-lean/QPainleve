/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Map
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Complement
public import Mathlib.Algebra.DirectSum.Module
import QPainleve.Order.SuccessiveComplements

/-!
# Splitting a countable exhaustive filtration

Successive projective quotients split simultaneously. The internal
decomposition recovers every stage as an initial partial sum. Its
existence is independent of any finite generation assumptions.
-/

public section

namespace Submodule

open Module DirectSum

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : ℕ → Submodule R M}

/-- A filtration starting from zero with projective grades admits an
internal splitting compatible with every stage. -/
theorem exists_isInternal_of_projective_grades (hm : Monotone P)
    (h0 : P 0 = ⊥) (he : ⨆ n, P n = ⊤)
    (hp : ∀ n, Projective R ((P (n + 1)).Subquotient (P n))) :
    ∃ G : ℕ → Submodule R M, DirectSum.IsInternal G ∧
      (∀ n, P n = ⨆ j < n, G j) ∧
      ∀ n, Nonempty ((P (n + 1)).Subquotient (P n) ≃ₗ[R] G n) := by
  choose G hs hd hg using fun n ↦
    exists_disjoint_sup_of_projective_subquotient (hm (Nat.le_succ n))
  have hP (n : ℕ) : P n = ⨆ j < n, G j := by
    rw [eq_sup_iSup_lt_of_succ_eq_sup hs n, h0, bot_sup_eq]
  refine ⟨G, isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_of_succ_eq_sup hs hd) ?_, hP, hg⟩
  apply eq_top_iff.mpr
  rw [← he]
  exact iSup_le fun n ↦ (hP n).le.trans (iSup_le fun j ↦ iSup_le fun _ ↦ le_iSup G j)

/-- Removing the initial stage of an exhaustive filtration with
projective grades gives the direct sum of the grades. -/
theorem nonempty_quotient_equiv_directSum (hm : Monotone P)
    (he : ⨆ n, P n = ⊤)
    (hp : ∀ n, Projective R ((P (n + 1)).Subquotient (P n))) :
    Nonempty ((M ⧸ P 0) ≃ₗ[R] ⨁ n, (P (n + 1)).Subquotient (P n)) := by
  let F (n : ℕ) := (P n).map (P 0).mkQ
  let e (n : ℕ) : (P (n + 1)).Subquotient (P n) ≃ₗ[R] (F (n + 1)).Subquotient (F n) :=
    Subquotient.mapEquivOfKerLe _ _ (by rw [ker_mkQ]; exact hm (Nat.zero_le n))
  have h0 : F 0 = ⊥ := by simp [F]
  have hF : ⨆ n, F n = ⊤ := by
    simp only [F, ← map_iSup, he, map_top, range_mkQ]
  obtain ⟨G, hi, _, hg⟩ := exists_isInternal_of_projective_grades
    (show Monotone F from fun _ _ h ↦ map_mono (hm h)) h0 hF
    (fun n ↦ Projective.of_equiv (e n))
  exact ⟨((congrLinearEquiv fun n ↦ (e n).trans (hg n).some).trans
    (LinearEquiv.ofBijective (coeLinearMap G) hi)).symm⟩

end Submodule
