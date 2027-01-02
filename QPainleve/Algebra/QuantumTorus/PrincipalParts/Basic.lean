/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Intertwiner
public import QPainleve.Algebra.QuantumTorus.Laurent.Expansion
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion
public import QPainleve.RingTheory.LaurentSeries.ScalarTower

/-! # Principal parts of torus submodules at one end

An expansion at zero can use the coordinate operator, and one at
infinity its inverse. The result concerns a single end. The
submodule need not have finite rank or carry a chosen Laurent basis.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open Submodule TauCeti.LaurentSeries QPainleve.LaurentSeries

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.IntegralTorus.Operators

variable {R : Type*} [CommRing R] {q : Rˣ}

open LinearMap.GeneralLinearGroup in
/-- Every ordered translate of a Laurent-spanning lattice allows approximation
by a spanning intertwiner with coordinate-stable range. -/
theorem smul_restrictScalars_sup_range_eq_top_of_span_eq_top
    {M : Type*} [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {W : Type*} [AddCommMonoid W] [Module R W] {f : W →ₗ[R] M}
    {B : Operators q (Module.End R W)} {A : Operators q (Module.End R M)}
    (hf : f ∈ B.intertwiners A) (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hsp : span R⸨X⸩ (Set.range f) = ⊤) {L : Submodule R⟦X⟧ M}
    (hL : span R⸨X⸩ (L : Set M) = ⊤) (b c : ℤ) :
    (toLinearEquiv A.X ^ b * toLinearEquiv A.F ^ c) • L.restrictScalars R ⊔ f.range = ⊤ := by
  have he : (toLinearEquiv A.X ^ b * toLinearEquiv A.F ^ c) • f.range = f.range := by
    simpa only [zpow_one] using ordered_zpow_smul_range hf b c 1
  exact LinearMap.smul_restrictScalars_sup_range_eq_top_of_span_eq_top hz hsp hL he.le

/-- A spanning intertwiner for either local coordinate approximates any
Laurent-spanning power series submodule modulo any ordered monomial translate. -/
theorem smul_restrictScalars_sup_range_eq_top_ofRescale
    {M : Type*} [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {W : Type*} [AddCommMonoid W] [Module R W] {f : W →ₗ[R] M}
    {B : Operators q (Module.End R W)} {p : Rˣ} {s : ℤ} {F : M ≃ₗ[R] M}
    {hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x} {hp : p ^ s = q}
    (hf : f ∈ B.intertwiners (ofRescale hF hp)) (hs : s * s = 1)
    (hsp : span R⸨X⸩ (Set.range f) = ⊤) {L : Submodule R⟦X⟧ M}
    (hL : span R⸨X⸩ (L : Set M) = ⊤) (u v : ℤ) :
    (coordinate R M ^ u * F ^ v) • L.restrictScalars R ⊔ f.range = ⊤ := by
  have h := smul_restrictScalars_sup_range_eq_top_of_span_eq_top hf
    (unitX_smul_range_of_mem_intertwiners hf hs) hsp hL (s * u) v
  rwa [toLinearEquiv_ofRescale_X, toLinearEquiv_ofRescale_F,
    ← zpow_mul, ← mul_assoc, hs, one_mul] at h

end QPainleve.IntegralTorus.Operators
