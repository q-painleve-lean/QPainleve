/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.LineBundle
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Twist

/-! # Derived maps from the normal line of an effective Cartier divisor

Use the resolution `𝒪 → 𝒪(J) → 𝒪_J(J)`. Against a sheaf with zero cohomology,
the last two terms give the same shifted Hom spaces.
-/

public section

open CategoryTheory CategoryTheory.Abelian DerivedCategory MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [HasDerivedCategory.{v} X.Modules] {M : X.Modules} {d : ℕ}

local notation "F" => (singleFunctor X.Modules (0 : ℤ))

/-- Compute maps from a dual line to an arbitrary sheaf by twisting the sheaf. -/
theorem hasHomInDegreeZero_dual (B : InvertibleSheaf X)
    (h : HasCohomologyInDegreeZero k (B.obj ⊗ M) d) :
    HasHomInDegreeZero k ((F).obj B.dual.obj) ((F).obj M) d := by
  exact (h.hasHomInDegreeZero B.dual).of_iso (Iso.refl _)
    ((F).mapIso ((α_ _ _ _).symm ≪≫ ((β_ _ _ ≪≫ B.evaluationDualIso) ▷ᵢ M) ≪≫ λ_ M))

/-- If `M` is acyclic in all degrees, maps from the normal line on `J` to `M`
are computed by the cohomology of `M(-J)`. -/
theorem hasHomInDegreeZero_normal {J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hz : HasCohomologyInDegreeZero k M 0)
    (h : HasCohomologyInDegreeZero k (hJ.toInvertibleSheaf.obj ⊗ M) d) :
    HasHomInDegreeZero k
      ((F).obj (hJ.toInvertibleSheaf.dual.obj ⊗ J.pushforwardSubscheme)) ((F).obj M) d := by
  let B := hJ.toInvertibleSheaf
  have hs := J.shortExact_tensor_toPushforwardSubscheme B.dual.obj
  refine HasHomInDegreeZero.of_distTriang ?_ hs.singleTriangle_distinguished ?_
  · exact (h.hasHomInDegreeZero_dual B).of_iso ((F).mapIso (ρ_ B.dual.obj).symm) (Iso.refl _)
  · exact (hz.hasHomInDegreeZero_unit.of_iso ((F).mapIso hJ.dualTensorIdealIso.symm)
      (Iso.refl _)).subsingleton

end AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero
