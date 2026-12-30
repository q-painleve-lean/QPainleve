/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Section
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Generation

/-! # Consecutive twists on a projective spectrum -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CategoryTheory.MonoidalCategory DerivedCategory TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Proj

open Scheme.Modules

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] [HasDerivedCategory.{w} (Proj 𝒜).Modules]
    {ι : Type v} [Fintype ι] (f : ι → A) (hf : ∀ i, f i ∈ 𝒜 1)
    (hcover : ⨆ i, basicOpen 𝒜 (f i) = ⊤)

include hf hcover in
/-- As many consecutive twists as there are charts in a finite degree-one cover
generate all twists, in any fixed cohomological degree. -/
theorem prop_singleFunctor_twistingSheaf_of_degreeOne_cover
    (P : ObjectProperty (DerivedCategory (Proj 𝒜).Modules))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (j a : ℤ)
    (h : ∀ m : ℤ, a ≤ m → m < a + Fintype.card ι →
      P ((singleFunctor _ j).obj (twistingSheaf 𝒜 m))) (b : ℤ) :
    P ((singleFunctor _ j).obj (twistingSheaf 𝒜 b)) := by
  have := isInvertible_twistingSheaf_of_degreeOne_cover f hf hcover 1
  have : PreservesLimits (tensorLeft (twistingSheaf 𝒜 1)) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree (twistingSheaf 𝒜 1)
  exact prop_singleFunctor_of_consecutive_twists P (twistingSheaf 𝒜 1)
    (fun i ↦ degreeOneSection (𝒜 := 𝒜) ⟨f i, hf i⟩) (twistingSheaf 𝒜)
    (fun m ↦ twistingSheaf.tensorObjIso f hf hcover 1 m ≪≫
      eqToIso (congrArg (twistingSheaf 𝒜) (add_comm 1 m)))
    (fun _ x _ ↦ exists_isIso_linearStalkFunctor_map_degreeOneSection f hf hcover x) j a h b

end AlgebraicGeometry.Proj
