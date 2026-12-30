/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.LineBundle
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Twist
import TauCeti.CategoryTheory.Triangulated.HomExact
import QPainleve.AlgebraicGeometry.Modules.Ext.Cohomology
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-! # Derived maps from the normal line of an effective Cartier divisor

Use the resolution `𝒪 → 𝒪(J) → 𝒪_J(J)`. Against a sheaf with zero cohomology,
the last two terms give the same shifted Hom spaces.
-/

public section

open CategoryTheory CategoryTheory.Abelian DerivedCategory MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {k : Type u} [CommRing k] [X.Over (Spec (.of k))]
    [HasDerivedCategory.{v} X.Modules] {M : X.Modules} {d : ℕ}

local notation "F" => (singleFunctor X.Modules (0 : ℤ))

open CategoryTheory.Pretriangulated TauCeti.AlgebraicGeometry.Scheme.Modules

/-- Precomposition by the Cartier quotient induces a bijection in shift `n`
when the target has zero cohomology in degrees `n` and `n - 1`. -/
theorem IdealSheafData.IsEffectiveCartier.bijective_precomp_normal
    {J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (n : ℤ) (hz : ∀ q : ℕ, (q : ℤ) = n ∨ (q : ℤ) = n - 1 → Subsingleton (Cohomology M q)) :
    Function.Bijective (fun g : (F).obj (hJ.toInvertibleSheaf.dual.obj ⊗
      J.pushforwardSubscheme) ⟶ ((F).obj M)⟦n⟧ ↦
        (F).map (hJ.toInvertibleSheaf.dual.obj ◁ J.toPushforwardSubscheme) ≫ g) := by
  have hs := J.shortExact_tensor_toPushforwardSubscheme hJ.toInvertibleSheaf.dual.obj
  have hT := hs.singleTriangle_distinguished
  let A := (F).obj (hJ.toInvertibleSheaf.dual.obj ⊗ J.sheaf)
  let Y := (F).obj M
  have hv (j : ℤ) (hj : j = n ∨ j = n - 1) : Subsingleton (A ⟶ Y⟦j⟧) := by
    apply (((F).mapIso hJ.dualTensorIdealIso.symm).homCongr (Iso.refl _)).subsingleton_congr.mp
    obtain hneg | hpos := lt_or_ge j 0
    · have := TStructure.t.isGE_shift Y 0 j (-j)
      exact ⟨fun f g ↦ (TStructure.t.zero f 0 (-j)).trans (TStructure.t.zero g 0 (-j)).symm⟩
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    obtain ⟨e⟩ := nonempty_extUnitAddEquivCohomology M q
    exact (Ext.homEquiv.{v, u} (n := q)).subsingleton_congr.mp
      (e.toEquiv.subsingleton_congr.mpr (hz q hj))
  constructor
  · have := hv (n - 1) (.inr rfl)
    have : Subsingleton (A⟦(1 : ℤ)⟧ ⟶ Y⟦n⟧) :=
      ((shiftEquiv _ (1 : ℤ)).toAdjunction.homEquiv A (Y⟦n⟧)).subsingleton_congr.mpr
        (((shiftFunctorAdd _ n (-1)).app Y).homToEquiv.subsingleton_congr.mp this)
    exact Triangle.mor₂_comp_injective _ hT fun _ ↦ this.elim _ _
  · have := hv n (.inl rfl)
    intro f
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT f (this.elim _ _)
    exact ⟨g, hg.symm⟩

/-- If `M` is acyclic in all degrees, maps from the normal line on `J` to `M`
are computed by the cohomology of `M(-J)`. -/
theorem Modules.HasCohomologyInDegreeZero.hasHomInDegreeZero_normal
    {J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
    (hz : ∀ q : ℕ, Subsingleton (Cohomology M q))
    (h : HasCohomologyInDegreeZero k (hJ.toInvertibleSheaf.obj ⊗ M) d) :
    HasHomInDegreeZero k
      ((F).obj (hJ.toInvertibleSheaf.dual.obj ⊗ J.pushforwardSubscheme)) ((F).obj M) d := by
  let B := hJ.toInvertibleSheaf
  exact ((h.hasHomInDegreeZero_dual B).of_iso ((F).mapIso (ρ_ B.dual.obj).symm)
    (Iso.refl _)).of_bijective_precomp _
      (fun n ↦ hJ.bijective_precomp_normal n fun q _ ↦ hz q)

end AlgebraicGeometry.Scheme
