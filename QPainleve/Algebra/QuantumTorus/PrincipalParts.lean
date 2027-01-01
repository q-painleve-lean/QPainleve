/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Intertwiner
public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.PrincipalParts

/-! # Principal parts of torus submodules at one end

An expansion at zero can use the coordinate operator, and one at
infinity its inverse. The result concerns a single end. The
submodule need not have finite rank or carry a chosen Laurent basis.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open LinearMap Function Submodule TauCeti.LaurentSeries

namespace QPainleve.IntegralTorus.Operators

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {q : Rˣ} (p : Operators q (Module.End R W)) {S : Submodule R W}
    (hS : ∀ a, Set.MapsTo (p.lift a) S S)

open LinearMap.GeneralLinearGroup in
/-- Every ordered translate of a Laurent-spanning lattice allows approximation
by a spanning intertwiner with coordinate-stable range. -/
theorem le_sup_range_of_span_eq_top {M : Type*} [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {W : Type*} [AddCommMonoid W] [Module R W] {f : W →ₗ[R] M}
    {B : Operators q (Module.End R W)} {A : Operators q (Module.End R M)}
    (hf : f ∈ B.intertwiners A) (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hsp : span R⸨X⸩ (Set.range f) = ⊤) {L : Submodule R⟦X⟧ M}
    (hL : span R⸨X⸩ (L : Set M) = ⊤) (b c : ℤ) :
    L.restrictScalars R ≤
      (toLinearEquiv A.X ^ b * toLinearEquiv A.F ^ c) • L.restrictScalars R ⊔ f.range := by
  have he : (toLinearEquiv A.X ^ b * toLinearEquiv A.F ^ c) • f.range = f.range := by
    simpa only [zpow_one] using ordered_zpow_smul_range hf b c 1
  rw [LinearMap.smul_restrictScalars_sup_range_eq_top_of_span_eq_top hz hsp hL he]
  exact le_top

variable [IsNoetherianRing R]
    {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R⸨X⸩ (M i)] [∀ i, Module R⟦X⟧ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    [∀ i, Module R (M i)] [∀ i, IsScalarTower R R⸨X⸩ (M i)]
    {P : ι → Submodule R W} {L : ∀ i, Submodule R⟦X⟧ (M i)}
    {f : W →ₗ[R] ∀ i, M i} {k : ℤ}
    (hx : ∀ w ∈ S, f ((p.X ^ k).val w) = (unitX : R⸨X⸩ˣ) • f w)
    (hL : ∀ i, ∀ w ∈ S, f w i ∈ span R⸨X⸩ (L i : Set (M i)))

local notation "A" => (fun i ↦ Submodule.comap (Submodule.subtype S) (P i))

include hS hx hL in
/-- Simultaneous one-end approximation for every torus submodule, with
no choice of a basis and no invariance hypothesis on a completed span.
Distinct slopes are required only among the factors at this end. -/
theorem surjective_pi_mkQ_of_distinct_slopes
    {σ : R⸨X⸩ →+* R⸨X⸩} {G : ∀ i, M i →ₛₗ[σ] M i} {s : ι → ℚ} {m : ℤ}
    (hs : ∀ i, QPainleve.LaurentSeries.HasLatticeSlope R (G i) (s i))
    (hne : Injective s)
    (he : ∀ w ∈ S, ∀ i, f ((p.F ^ m).val w) i = G i (f w i))
    (hp : ∀ i, ∀ w ∈ S, f w i ∈ L i → w ∈ P i) :
    Surjective (LinearMap.pi fun i ↦ Submodule.mkQ (A i)) := by
  obtain ⟨hX, hF⟩ := (p.mapsTo_lift_iff S).mp hS
  refine QPainleve.LaurentSeries.HasLatticeSlope.surjective_pi_mkQ_of_mapsTo_range
    (f := f.domRestrict S) hs hne ?_ ?_ (fun i w ↦ hL i w w.property)
    (fun i w ↦ hp i w w.property)
  · rintro _ ⟨w, rfl⟩
    exact subset_span ⟨⟨(p.F ^ m).val w, hF m w.property⟩, funext (he w w.property)⟩
  · have hs : (S : Set W) ⊆ p.X ^ k • (S : Set W) := by
      rw [Set.subset_smul_set_iff, ← zpow_neg]
      exact (hX (-k)).image_subset
    have hg := (hX k).restrict_surjective_iff.mpr hs
    rw [Set.smul_set_range]
    exact (congrArg Set.range (funext fun w : S ↦ (hx w w.property).symm)).trans
      (hg.range_comp (f.domRestrict S))

end QPainleve.IntegralTorus.Operators
