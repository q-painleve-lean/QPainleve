/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Eigenfunctionals vanishing on a finite codimension invariant subspace -/

public section

open Module

namespace LinearMap

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]

/-- A proper invariant subspace of finite codimension is annihilated by
an eigenfunctional. The eigenvalue is a unit if the operator is onto. -/
theorem exists_eigenfunctional_of_finite_quotient {X : V →ₗ[K] V} (hs : Function.Surjective X)
    {P : Submodule K V} [FiniteDimensional K (V ⧸ P)] (hp : P ≠ ⊤)
    (hx : P ≤ P.comap X) :
    ∃ (a : Kˣ) (l : Dual K V), l ≠ 0 ∧ P ≤ ker l ∧ ∀ x, l (X x) = (a : K) * l x := by
  let T := P.mapQ P X hx
  have : Nontrivial (Dual K (V ⧸ P)) :=
    (nontrivial_dual_iff K).mpr (Submodule.Quotient.nontrivial_iff.mpr hp)
  obtain ⟨c, hc⟩ := End.exists_eigenvalue T.dualMap
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  let l := P.mkQ.dualMap u
  have hl : l ≠ 0 := by
    rw [show l = P.mkQ.dualMap u from rfl, ← map_zero P.mkQ.dualMap]
    exact (dualMap_injective_of_surjective P.mkQ_surjective).ne hu.2
  have he (x : V) : l (X x) = c * l x :=
    LinearMap.congr_fun hu.apply_eq_smul (P.mkQ x)
  have hc' : c ≠ 0 := by
    intro hz
    apply hl
    ext x
    obtain ⟨y, rfl⟩ := hs x
    rw [he, hz, zero_mul]
    rfl
  refine ⟨Units.mk0 c hc', l, hl, ?_, he⟩
  intro x hx'
  change u (P.mkQ x) = 0
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx', map_zero]

end LinearMap
