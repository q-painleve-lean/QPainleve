/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import QPainleve.Algebra.Homology.ModuleCat.FreeLocus
import QPainleve.AlgebraicGeometry.Cohomology.Cech.Comparison

/-!
# Free Čech models on a basic open

Choose a neighborhood before choosing a test ring. The terms of a fixed
complex over the original ring become finite free there and the comparison
is to the ordered Čech complex on the test scheme itself.
-/

public section

open CategoryTheory Limits AlgebraicGeometry ComplexShape
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens)
  (M : X.Modules) [M.IsQuasicoherent]
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hc : ⨆ i, U i = ⊤)

include hU hc in
/-- Over a Noetherian ring, flat coefficients with finite cohomology admit
one bounded projective complex. Around each prime the same complex gives
finite free models of the ordered Čech complexes on all affine base changes,
with the length controlled by the size of the cover. -/
theorem exists_finite_projective_complex_free_near_orderedCechComplex
    [IsNoetherianRing R] (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n : ℕ, Module.Finite R (Cohomology M n)) :
    ∃ P : CochainComplex (ModuleCat.{u} R) ℤ,
      P.IsStrictlyGE 0 ∧ P.IsStrictlyLE (Nat.card ι - 1) ∧
      (∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i)) ∧
      ∀ p : PrimeSpectrum R, ∃ r ∉ p.asIdeal,
      ∀ (S : Type u) [CommRing S] [Algebra R S], IsUnit (algebraMap R S r) →
        let Q := ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).obj P
        (∀ i, Module.Finite S (Q.X i) ∧ Module.Free S (Q.X i)) ∧
        ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of S))] {g : Y ⟶ X},
          IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R S))) →
          ∀ {V : ι → Y.Opens}, (∀ i, g ⁻¹ᵁ U i = V i) →
            ∀ {N : Y.Modules}, ((Scheme.Modules.pullback g).obj M ≅ N) →
              ∃ φ : Q ⟶ orderedCechComplex S V N, QuasiIso φ := by
  obtain ⟨P, ψ, h₀, h₁, hP, _, hψ, _⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hc hM hfin
  refine ⟨P, h₀, h₁, hP, fun p ↦ ?_⟩
  obtain ⟨r, hr, h⟩ := P.exists_forall_free_extendScalars 0 (Nat.card ι - 1) p fun i ↦ by
    have := (hP i).1
    have := (hP i).2
    exact ⟨Module.finitePresentation_of_projective _ _, by simp [Module.freeLocus_eq_univ]⟩
  refine ⟨r, hr, fun S _ _ hu ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · have := (hP i).1
    exact ⟨ModuleCat.finite_extendScalars_obj _ _, h S hu i⟩
  · intro Y _ g H V hV N e
    have := hψ S (algebraMap R S)
    exact H.exists_quasiIso_extendScalars_orderedCechComplex U M hU ψ hV e

end TauCeti.AlgebraicGeometry
