/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.LineBundle
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Twist
import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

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

open CategoryTheory.ObjectProperty

/-- Precomposition by the Cartier quotient induces a bijection in every shift
when the target is acyclic. -/
theorem bijective_precomp_normal {J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hz : HasCohomologyInDegreeZero k M 0) (n : ℤ) :
    Function.Bijective (fun g : (F).obj (hJ.toInvertibleSheaf.dual.obj ⊗
      J.pushforwardSubscheme) ⟶ ((F).obj M)⟦n⟧ ↦
        (F).map (hJ.toInvertibleSheaf.dual.obj ◁ J.toPushforwardSubscheme) ≫ g) := by
  have hs := J.shortExact_tensor_toPushforwardSubscheme hJ.toInvertibleSheaf.dual.obj
  refine (leftOrthogonal_obj₁_iff_bijective_precomp hs.singleTriangle_distinguished
    ((F).obj M)).mp ?_ n
  rw [leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff]
  have hv := hz.hasHomInDegreeZero_unit.of_iso ((F).mapIso hJ.dualTensorIdealIso.symm)
    (Iso.refl _)
  exact fun j f ↦ (hv.subsingleton j).elim f 0

/-- If `M` is acyclic in all degrees, maps from the normal line on `J` to `M`
are computed by the cohomology of `M(-J)`. -/
theorem hasHomInDegreeZero_normal {J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hz : HasCohomologyInDegreeZero k M 0)
    (h : HasCohomologyInDegreeZero k (hJ.toInvertibleSheaf.obj ⊗ M) d) :
    HasHomInDegreeZero k
      ((F).obj (hJ.toInvertibleSheaf.dual.obj ⊗ J.pushforwardSubscheme)) ((F).obj M) d := by
  let B := hJ.toInvertibleSheaf
  exact ((h.hasHomInDegreeZero_dual B).of_iso ((F).mapIso (ρ_ B.dual.obj).symm)
    (Iso.refl _)).of_bijective_precomp _ (hz.bijective_precomp_normal hJ)

end AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero
