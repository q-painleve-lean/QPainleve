/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Normal
public import QPainleve.AlgebraicGeometry.IdealSheaf.Pullback.Cartier
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Single
public import QPainleve.AlgebraicGeometry.IdealSheaf.Pullback.Quotient
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual

/-! # Derived pullback of a vector bundle restricted to a Cartier subscheme -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} {I : Y.IdealSheafData} (f : X ⟶ Y)

local notation "F" => Scheme.Modules.pullback f

open TauCeti.AlgebraicGeometry

variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    (hI : I.IsEffectiveCartier) (hJ : (I.comap f).IsEffectiveCartier)
    (M : Y.Modules) [M.IsLocallyFree] [M.IsFiniteType] (n : ℤ)

include hI hJ in
/-- The Cartier resolution of a restricted vector bundle has no higher Tor
if the inverse image divisor is Cartier. -/
theorem isIso_derivedPullbackSingleHom_app_tensor_pushforwardSubscheme :
    IsIso ((f.derivedPullbackSingleHom n).app (M ⊗ I.pushforwardSubscheme)) := by
  let S := (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (tensorLeft M)
  have he : S.ShortExact := I.shortExact_tensor_toPushforwardSubscheme M
  have : PreservesLimits (tensorLeft M) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree M
  have : PreservesLimits (tensorLeft I.sheaf) := by
    rw [← hI.toInvertibleSheaf_obj]
    exact SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree hI.toInvertibleSheaf.obj
  have : PreservesLimits (tensorLeft S.X₁) :=
    preservesLimits_of_natIso (tensorLeftTensor M I.sheaf).symm
  have : PreservesLimits (tensorLeft S.X₂) :=
    preservesLimits_of_natIso ((tensoringLeft Y.Modules).mapIso (ρ_ M).symm)
  exact f.isIso_derivedPullbackSingleHom_app_of_shortExact he
    (shortExact_map_pullback_tensor_toPushforwardSubscheme f hI hJ M) n

local notation "s" X:arg => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- After derived pullback, a restricted vector bundle is the restriction
of its ordinary pullback to the scheme-theoretic inverse image divisor. -/
def derivedPullbackTensorPushforwardSubschemeIso :
    f.derivedPullback.obj ((s Y).obj (M ⊗ I.pushforwardSubscheme)) ≅
      (s X).obj ((F).obj M ⊗ (I.comap f).pushforwardSubscheme) :=
  have := isIso_derivedPullbackSingleHom_app_tensor_pushforwardSubscheme f hI hJ M n
  asIso ((f.derivedPullbackSingleHom n).app (M ⊗ I.pushforwardSubscheme)) ≪≫
    (s X).mapIso ((Functor.Monoidal.μIso (F) M I.pushforwardSubscheme).symm ≪≫
      ((F).obj M ◁ᵢ I.pullbackPushforwardSubschemeIso f))

@[reassoc] theorem derivedPullbackTensorPushforwardSubschemeIso_hom :
    (derivedPullbackTensorPushforwardSubschemeIso f hI hJ M n).hom =
      (f.derivedPullbackSingleHom n).app (M ⊗ I.pushforwardSubscheme) ≫
        (s X).map ((Functor.Monoidal.μIso (F) M I.pushforwardSubscheme).inv ≫
          ((F).obj M ◁ (I.pullbackPushforwardSubschemeIso f).hom)) := (rfl)

/-- The comparison is natural in the ambient bundle. -/
@[reassoc]
theorem derivedPullbackTensorPushforwardSubschemeIso_hom_naturality
    {N : Y.Modules} [N.IsLocallyFree] [N.IsFiniteType] (g : M ⟶ N) :
    f.derivedPullback.map ((s Y).map (g ▷ I.pushforwardSubscheme)) ≫
        (derivedPullbackTensorPushforwardSubschemeIso f hI hJ N n).hom =
      (derivedPullbackTensorPushforwardSubschemeIso f hI hJ M n).hom ≫
        (s X).map ((F).map g ▷ (I.comap f).pushforwardSubscheme) := by
  have hn := (f.derivedPullbackSingleHom n).naturality (g ▷ I.pushforwardSubscheme)
  simp only [Functor.comp_map] at hn
  simp only [derivedPullbackTensorPushforwardSubschemeIso_hom, ← Category.assoc, hn]
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  simp only [Category.assoc, whisker_exchange,
    Functor.Monoidal.μIso_inv, Functor.OplaxMonoidal.δ_natural_left_assoc]

/-- The normal line viewed on the ambient scheme pulls back to the normal
line of the inverse image divisor. -/
def derivedPullbackNormalIso :
    f.derivedPullback.obj ((s Y).obj hI.normalPushforward) ≅
    (s X).obj hJ.normalPushforward :=
  let L := hI.toInvertibleSheaf
  let e : (F).obj L.dual.obj ≅ hJ.toInvertibleSheaf.dual.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj f L.dual).symm ≪≫
      (ObjectProperty.ι _).mapIso (InvertibleSheaf.pullbackDualIso f L) ≪≫
      InvertibleSheaf.dualCongrIso (hI.pullbackToInvertibleSheafIso hJ)
  derivedPullbackTensorPushforwardSubschemeIso f hI hJ L.dual.obj n ≪≫
    (s X).mapIso (e ▷ᵢ (I.comap f).pushforwardSubscheme)

@[reassoc] theorem derivedPullbackNormalIso_hom :
    (derivedPullbackNormalIso f hI hJ n).hom =
      (derivedPullbackTensorPushforwardSubschemeIso f hI hJ hI.toInvertibleSheaf.dual.obj n).hom ≫
        (s X).map ((eqToHom (InvertibleSheaf.pullback_obj_obj f hI.toInvertibleSheaf.dual).symm ≫
          (ObjectProperty.ι _).map (InvertibleSheaf.pullbackDualIso f hI.toInvertibleSheaf).hom ≫
          (InvertibleSheaf.dualCongrIso (hI.pullbackToInvertibleSheafIso hJ)).hom) ▷
            (I.comap f).pushforwardSubscheme) := (rfl)

/-- Identify the inverse image with a specified Cartier divisor. -/
def derivedPullbackNormalIsoOfEq {J : X.IdealSheafData}
    (h : J.IsEffectiveCartier) (e : I.comap f = J) :
    f.derivedPullback.obj ((s Y).obj hI.normalPushforward) ≅ (s X).obj h.normalPushforward := by
  subst J
  exact derivedPullbackNormalIso f hI h n

@[simp] theorem derivedPullbackNormalIsoOfEq_rfl :
    derivedPullbackNormalIsoOfEq f hI n hJ rfl = derivedPullbackNormalIso f hI hJ n := (rfl)

/-- For an identified inverse image divisor, only the target of the normal-line
comparison changes by transport. -/
@[reassoc] theorem derivedPullbackNormalIsoOfEq_hom {J : X.IdealSheafData}
    (h : J.IsEffectiveCartier) (e : I.comap f = J) :
    (derivedPullbackNormalIsoOfEq f hI n h e).hom =
      (derivedPullbackNormalIso f hI (e.symm ▸ h) n).hom ≫
        eqToHom (by subst J; rfl) := by
  subst J
  simp

end AlgebraicGeometry.Scheme.IdealSheafData
