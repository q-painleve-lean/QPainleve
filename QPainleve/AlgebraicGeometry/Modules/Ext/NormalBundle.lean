/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.LineBundle
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Twist
import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
import QPainleve.AlgebraicGeometry.Modules.Ext.Cohomology
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Stalk

/-! # Derived maps from the normal line of an effective Cartier divisor

Use the resolution `𝒪 → 𝒪(J) → 𝒪_J(J)`. Against a sheaf with zero cohomology,
the last two terms give the same shifted Hom spaces.
-/

public section

open CategoryTheory CategoryTheory.Abelian DerivedCategory MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero

variable {X : Scheme.{u}} {k : Type u} [CommRing k] [X.Over (Spec (.of k))]
    [HasDerivedCategory.{v} X.Modules] {M : X.Modules} {d : ℕ}

local notation "F" => (singleFunctor X.Modules (0 : ℤ))

open CategoryTheory.ObjectProperty TauCeti.AlgebraicGeometry.Scheme.Modules

/-- Precomposition by the Cartier quotient induces a bijection in every shift
when the target is acyclic. -/
theorem bijective_precomp_normal {J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hz : ∀ q : ℕ, Subsingleton (Cohomology M q)) (n : ℤ) :
    Function.Bijective (fun g : (F).obj (hJ.toInvertibleSheaf.dual.obj ⊗
      J.pushforwardSubscheme) ⟶ ((F).obj M)⟦n⟧ ↦
        (F).map (hJ.toInvertibleSheaf.dual.obj ◁ J.toPushforwardSubscheme) ≫ g) := by
  have hs := J.shortExact_tensor_toPushforwardSubscheme hJ.toInvertibleSheaf.dual.obj
  refine (leftOrthogonal_obj₁_iff_bijective_precomp hs.singleTriangle_distinguished
    ((F).obj M)).mp ?_ n
  have hv (q : ℕ) : Subsingleton (Ext.{u} (𝟙_ X.Modules) M q) := by
    obtain ⟨e⟩ := nonempty_extUnitAddEquivCohomology M q
    exact e.toEquiv.subsingleton_congr.mpr (hz q)
  apply leftOrthogonal_of_subsingleton
  intro j
  apply (((F).mapIso hJ.dualTensorIdealIso.symm).homCongr (Iso.refl _)).subsingleton_congr.mp
  by_cases hj : j = 0
  · subst j
    exact (Ext.homEquiv.{v, u} (n := 0)).subsingleton_congr.mp (hv 0)
  exact (subsingleton_singleFunctor_shift_iff.{_, _, u, v} _ _).mpr (fun i ↦ hv (i + 1)) j hj

/-- If `M` is acyclic in all degrees, maps from the normal line on `J` to `M`
are computed by the cohomology of `M(-J)`. -/
theorem hasHomInDegreeZero_normal {J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hz : ∀ q : ℕ, Subsingleton (Cohomology M q))
    (h : HasCohomologyInDegreeZero k (hJ.toInvertibleSheaf.obj ⊗ M) d) :
    HasHomInDegreeZero k
      ((F).obj (hJ.toInvertibleSheaf.dual.obj ⊗ J.pushforwardSubscheme)) ((F).obj M) d := by
  let B := hJ.toInvertibleSheaf
  exact ((h.hasHomInDegreeZero_dual B).of_iso ((F).mapIso (ρ_ B.dual.obj).symm)
    (Iso.refl _)).of_bijective_precomp _ (bijective_precomp_normal hJ hz)

end AlgebraicGeometry.Scheme.Modules.HasCohomologyInDegreeZero
