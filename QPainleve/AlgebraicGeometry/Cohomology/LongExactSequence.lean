/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-!
# Cohomology of a sequence with acyclic quotient

Vanishing for the quotient in two consecutive degrees makes the first arrow of a
short exact sequence an isomorphism on cohomology in the higher degree.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- The first arrow of a short exact sequence induces a bijection in degree `q`
if the quotient has zero cohomology in degree `q` and, when `q > 0`, in degree `q - 1`. -/
theorem bijective_cohomologyMap_of_subsingleton_quotient {X : Scheme.{u}}
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ)
    (h₃ : Subsingleton (Cohomology S.X₃ q))
    (hprev : q ≠ 0 → Subsingleton (Cohomology S.X₃ (q - 1))) :
    Function.Bijective (cohomologyMap S.f q) := by
  cases q with
  | zero =>
    have := hS.mono_f
    exact ⟨cohomologyMap_injective S.f,
      fun y ↦ (exact_cohomologyMap_cohomologyMap hS 0 y).mp (h₃.elim _ _)⟩
  | succ q => exact cohomologyMap_f_bijective hS q (q + 1) rfl (hprev q.succ_ne_zero) h₃

/-- Surjectivity in degree zero gives surjectivity on global sections. -/
theorem Hom.surjective_app_top_of_surjective_cohomologyMap {X : Scheme.{u}}
    {M N : X.Modules} (f : M ⟶ N)
    (hs : Function.Surjective (cohomologyMap f 0)) : Function.Surjective (f.app ⊤) := by
  intro y
  obtain ⟨x, hx⟩ := hs ((cohomologyZeroEquiv _).symm y)
  refine ⟨cohomologyZeroEquiv _ x, ?_⟩
  rw [← cohomologyZeroEquiv_cohomologyMap, hx, AddEquiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Modules
