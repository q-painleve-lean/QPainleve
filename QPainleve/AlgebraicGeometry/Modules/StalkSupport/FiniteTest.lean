/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.FiniteLocus
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-! # Testing finiteness of proper support after base change -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] (f : X ⟶ S)
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    [IsProper ((M.annihilator hM).subschemeι ≫ f)]

/-- To prove finiteness of the scheme-theoretic support, test each point
on a cartesian square above it. The support on the test scheme need only
be finite in the chosen fibre. -/
theorem isFinite_annihilator_comp_of_exists
    (h : ∀ s : S, ∃ (T Y : Scheme.{u}) (g : T ⟶ S) (p : Y ⟶ X) (q : Y ⟶ T) (t : T),
      g t = s ∧ IsPullback p q f g ∧ t ∈ ((pullback p).obj M).finiteSupportLocus q) :
    IsFinite ((M.annihilator hM).subschemeι ≫ f) := by
  have := M.isFiniteType_of_finite_sections fun U hU ↦ hM ⟨U, hU⟩
  rw [M.isFinite_annihilator_comp_iff f hM, Set.eq_univ_iff_forall]
  intro s
  obtain ⟨T, Y, g, p, q, t, rfl, H, ht⟩ := h s
  rw [M.finiteSupportLocus_of_isPullback f H _ (M.range_subschemeι_annihilator hM)] at ht
  exact ht

end AlgebraicGeometry.Scheme.Modules
