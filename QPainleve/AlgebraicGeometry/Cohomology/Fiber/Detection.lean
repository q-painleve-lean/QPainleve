/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Ordered
import TauCeti.RingTheory.LocalProperties.Fiber

/-! # Detecting top cohomology on closed fibres -/

public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {ι : Type*} [Finite ι] (U : ι → X.Opens)
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hc : ⨆ i, U i = ⊤)
  (M : X.Modules) [M.IsQuasicoherent]

include hU hc in
/-- At or above the top degree of a finite affine-intersection cover,
finite cohomology vanishes if it does so on affine base changes whose
images contain all closed points. No flatness is required. -/
theorem subsingleton_cohomology_of_card_le_of_forall_pullback
    {q : ℕ} (hq : Nat.card ι ≤ q + 1) [Module.Finite R (Cohomology M q)]
    {J : Type*} (A : J → Type u) [∀ j, CommRing (A j)] [∀ j, Algebra R (A j)]
    (ha : ∀ x : PrimeSpectrum R, x.asIdeal.IsMaximal →
      ∃ j, ∃ y : PrimeSpectrum (A j), y.comap (algebraMap R (A j)) = x)
    {Y : J → Scheme.{u}} [∀ j, (Y j).Over (Spec (.of (A j)))]
    (g : ∀ j, Y j ⟶ X)
    (H : ∀ j, IsPullback (g j) (Y j ↘ Spec (.of (A j))) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (A j)))))
    (ht : ∀ j, Subsingleton (Cohomology ((Scheme.Modules.pullback (g j)).obj M) q)) :
    Subsingleton (Cohomology M q) := by
  refine (Module.subsingleton_iff_forall_subsingleton_tensorProduct (R := R) (P := A) ?_).mpr ?_
  · intro m hm
    obtain ⟨j, y, he⟩ := ha ⟨m, hm.isPrime⟩ hm
    refine ⟨j, ?_⟩
    rw [Ideal.smul_top_eq_map, ne_eq, Submodule.restrictScalars_eq_top_iff]
    exact ne_top_of_le_ne_top y.isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mpr (congrArg PrimeSpectrum.asIdeal he).ge)
  · intro j
    have := ht j
    exact (bijective_cohomologyBaseChange_of_card_le (H j) U M hU hc hq).injective.subsingleton

end TauCeti.AlgebraicGeometry
