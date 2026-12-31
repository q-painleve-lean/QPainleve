/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Uniform
public import QPainleve.AlgebraicGeometry.VectorBundle.TwistedSections
import QPainleve.AlgebraicGeometry.Cohomology.Twist.Detection
import QPainleve.AlgebraicGeometry.Modules.Pullback.Generators
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalGeneration
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Testing bundle maps on high twists on the relative projective line

The same twist and the same two finite projective modules work over all
test algebras. The action detects equality of arbitrary bundle maps on
the new line, and detects isomorphisms by surjectivity when ranks permit.
-/

public section

open CategoryTheory CategoryTheory.CommSq MonoidalCategory AlgebraicGeometry Filter
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n

/-- All sufficiently high twists give a faithful linear representation
of maps after arbitrary base change on the scalar extensions of fixed
finite projective modules. If the source rank is at most the target rank,
a map is invertible exactly when its action is surjective. -/
theorem eventually_injective_pullbackTwistedCohomologyMap_and_isIso_iff
    (E F : FiniteLocallyFreeSheaf P) :
    ∀ᶠ n : ℤ in atTop,
      let M := (E.obj ⊗ 𝒪(n) : (P).Modules)
      let N := (F.obj ⊗ 𝒪(n) : (P).Modules)
      Module.Finite R (Cohomology M 0) ∧ Module.Projective R (Cohomology M 0) ∧
      Module.Finite R (Cohomology N 0) ∧ Module.Projective R (Cohomology N 0) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        let g := baseChangeProjection R S
        let H := (isPullback_baseChangeProjection R S).toCommSq
        Function.Bijective (cohomologyBaseChange H M 0) ∧
          ∃ (hF : Function.Bijective (cohomologyBaseChange H N 0)),
            let a := pullbackTwistedCohomologyMap (M := E.obj) H 𝒪(n) 0 hF
            Function.Injective a ∧
              ((∀ y, E.rank (g y) ≤ F.rank (g y)) →
                ∀ f, IsIso f ↔ Function.Surjective (a f)) := by
  rw [← Nat.map_cast_int_atTop, eventually_map]
  filter_upwards [
    (eventually_finite_projective_cohomology_zero_and_baseChange R E).natCast_atTop,
    (eventually_finite_projective_cohomology_zero_and_baseChange R F).natCast_atTop,
    Proj.eventually_exists_generatingSections_tensor_twistingSheaf
      (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R) E.obj,
    Proj.eventually_exists_generatingSections_tensor_twistingSheaf
      (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R) F.obj] with n he hf hσ hτ
  obtain ⟨σ, _⟩ := hσ
  obtain ⟨τ, _⟩ := hτ
  refine ⟨he.1, he.2.1, hf.1, hf.2.1, fun S _ _ ↦ ?_⟩
  let g := baseChangeProjection R S
  let H := (isPullback_baseChangeProjection R S).toCommSq
  let L : InvertibleSheaf (projectiveLine S) :=
    ⟨(Scheme.Modules.pullback g).obj 𝒪(n), inferInstance⟩
  have : (tensorRight ((Scheme.Modules.pullback g).obj 𝒪(n))).IsEquivalence :=
    inferInstanceAs (tensorRight L.obj).IsEquivalence
  have hE := (he.2.2.2 S).1
  have hF := (hf.2.2.2 S).1
  exact ⟨hE, hF, injective_pullbackTwistedCohomologyMap_zero H 𝒪(n) hF σ,
    isIso_iff_surjective_pullbackTwistedCohomologyMap_zero H 𝒪(n) E F hE.surjective hF
      (SheafOfModules.GeneratingSections.equivOfIso
        (Functor.Monoidal.μIso (Scheme.Modules.pullback g) F.obj 𝒪(n)).symm
        (g.generatingSectionsPullback τ))⟩

end TauCeti.AlgebraicGeometry.projectiveLine
