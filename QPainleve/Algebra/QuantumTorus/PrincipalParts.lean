/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.OperatorAction
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Criterion
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Slopes

/-! # Principal parts of torus submodules at one end

An expansion at zero can use the coordinate operator, and one at
infinity its inverse. Each statement concerns a single end. The
submodule need not have finite rank or carry a chosen Laurent basis.
-/

public section

open scoped LaurentSeries PowerSeries Pointwise
open LinearMap Function Submodule TauCeti.LaurentSeries

namespace QPainleve.IntegralTorus.Operators

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {q : Rˣ} (p : Operators q (Module.End R W)) {S : Submodule R W}
    (hS : ∀ a, Set.MapsTo (p.lift a) S S)

private theorem surjOn_of_mapsTo_neg {k : ℤ} {u : (Module.End R W)ˣ}
    (h : Set.MapsTo (u ^ (-k)).val S S) : Set.SurjOn (u ^ k).val S S := by
  refine Set.RightInvOn.surjOn ?_ h
  intro w _
  change u ^ k • (u ^ (-k) • w) = w
  rw [zpow_neg, smul_inv_smul]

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
local notation "V" => (span R⸨X⸩ (f '' (S : Set W)))

include hS hx hL

/-- Finiteness of the obstruction for the induced rows is equivalent to
splitting the series span. No difference equation on the factors is needed. -/
theorem finite_cokernel_pi_mkQ_iff_span_image_eq_pi
    (hfg : ∀ i, (L i).FG) (hp : ∀ i, ∀ w ∈ S, w ∈ P i ↔ f w i ∈ L i) :
    Module.Finite R ((∀ i, S ⧸ A i) ⧸
      LinearMap.range (LinearMap.pi fun i ↦ Submodule.mkQ (A i))) ↔
      V = Submodule.pi Set.univ (fun i ↦ Submodule.map (proj i) V) := by
  have hX := ((p.mapsTo_lift_iff S).mp hS).1
  have hm := hX k
  have hg : Surjective ((p.X ^ k).val.restrict (p := S) hm) :=
    hm.restrict_surjective_iff.mpr (surjOn_of_mapsTo_neg (hX (-k)))
  rw [Set.image_eq_range]
  exact finite_cokernel_pi_mkQ_iff_span_eq_pi_map_proj (f := f.domRestrict S)
    hfg (fun i w ↦ hp i w w.property) (fun i w ↦ hL i w w.property) hg
    (fun w ↦ hx w w.property)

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
  · have hg := (hX k).restrict_surjective_iff.mpr (surjOn_of_mapsTo_neg (hX (-k)))
    rw [Set.smul_set_range]
    exact (congrArg Set.range (funext fun w : S ↦ (hx w w.property).symm)).trans
      (hg.range_comp (f.domRestrict S))

end QPainleve.IntegralTorus.Operators
