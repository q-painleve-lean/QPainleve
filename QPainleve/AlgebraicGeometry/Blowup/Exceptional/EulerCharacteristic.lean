/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Restriction
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Class
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology.Restriction
import TauCeti.AlgebraicGeometry.Blowup.Point.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.NegativeTwist
import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-!
# Euler characteristics of exceptional twists at a point blowup

The restriction of `π*L(mE)` to the exceptional line is a twist of degree `-m`, which computes the
first cohomology of the exceptional Cartier quotient. The Euler characteristic of `π*L(mE)` over a
center of residue degree one is the case of Tau Ceti's
`two_mul_eulerCharBelow_pointBlowup_exceptional_twist_sub_base` used for Riemann–Roch on surfaces.
-/

public section

open CategoryTheory Limits TopologicalSpace MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} (p : X)

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)
local notation "Y" => blowup Iₚ
local notation "π" => blowupToBase Iₚ
local notation "E" => comap Iₚ π
local notation "ι" => subschemeι E
local notation "𝒥" =>
  IsEffectiveCartier.toInvertibleSheaf (isEffectiveCartier_comap_blowupToBase Iₚ)
local notation:max "twist[" a ", " m "]" =>
  (LineBundleClass.pullback π a * (LineBundleClass.mk 𝒥) ^ (-m : ℤ))

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

private noncomputable local instance : Scheme.Over Y (Spec (.of k)) := ⟨π ≫ X ↘ Spec (.of k)⟩

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "𝒪" => Proj.twistingSheaf 𝒜

/-- The Cartier quotient of the exceptional twist has the cohomology of `𝒪(-m)` on the
exceptional projective line, as vector spaces over the base field. -/
theorem nonempty_cohomologyLinearEquiv_pointBlowup_exceptional_quotient
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (hrat : IsIso (X.fromSpecResidueField p ≫ (X ↘ Spec (.of k))))
    (a : LineBundleClass X) (m : ℤ) (M : InvertibleSheaf Y)
    (hM : LineBundleClass.mk M = twist[a, m]) (q : ℕ) :
    let : Scheme.Over Y (Spec (.of k)) := ⟨π ≫ X ↘ Spec (.of k)⟩
    Nonempty (Cohomology (M.obj ⊗ (E).pushforwardSubscheme) q ≃ₗ[k]
      Cohomology (𝒪 (-m)) q) := by
  obtain ⟨e, he, htwist⟩ :=
    exists_iso_projectiveLine_pullback_pointBlowup_exceptional_twist p k hp hdim hrat
  let : e.hom.IsOver (Spec (.of k)) := ⟨he⟩
  have hdegree : LineBundleClass.intersectionNumber k (e.hom ≫ ι) (LineBundleClass.mk M) = -m := by
    rw [LineBundleClass.intersectionNumber_mk]
    exact (projectiveLine.nonempty_iso_twistingSheaf_iff k _ (-m)).mp (htwist a m M hM)
  exact ⟨((E).cohomologyTensorPushforwardSubschemeEquivTwistingSheaf e M q).trans
    (LinearEquiv.cast (M := fun d : ℤ ↦ Cohomology (𝒪 d) q) hdegree)⟩

/-- The first cohomology of the exceptional Cartier quotient has dimension
`max (m - 1) 0`. In particular, the source of the connecting map into surface
second cohomology vanishes for `m ≤ 1`. -/
theorem finrank_cohomology_one_pointBlowup_exceptional_quotient
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (hrat : IsIso (X.fromSpecResidueField p ≫ (X ↘ Spec (.of k))))
    (a : LineBundleClass X) (m : ℤ) (M : InvertibleSheaf Y)
    (hM : LineBundleClass.mk M = twist[a, m]) :
    let : Scheme.Over Y (Spec (.of k)) := ⟨π ≫ X ↘ Spec (.of k)⟩
    Module.finrank k (Cohomology (M.obj ⊗ (E).pushforwardSubscheme) 1) = (m - 1).toNat := by
  dsimp only
  obtain ⟨e⟩ := nonempty_cohomologyLinearEquiv_pointBlowup_exceptional_quotient
    p k hp hdim hrat a m M hM 1
  by_cases hm : m ≤ 1
  · have hvan := (Pi.basisFun k (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
      (m := -m) (q := 1) (by simp only [Fintype.card_fin]; omega) (by decide)
    have := @Function.Injective.subsingleton _ _ _ e.injective hvan
    rw [Module.finrank_zero_of_subsingleton]
    omega
  · have hfin := projectiveLine.finrank_cohomology_one_twistingSheaf k (n := -m) (by omega)
    rw [e.finrank_eq]
    omega

/-- At a closed point of residue degree one, twice the change of the Euler characteristic under the
exceptional twist by `mE` is `m * (1 - m)`. -/
theorem two_mul_eulerCharBelow_sub_pointBlowup_exceptional_twist [IsProper (X ↘ Spec (.of k))]
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (hrat : (X ↘ Spec (.of k)).residueDegree p = 1) (a : LineBundleClass X) (m : ℤ) :
    let : Scheme.Over Y (Spec (.of k)) := ⟨π ≫ X ↘ Spec (.of k)⟩
    2 * (LineBundleClass.eulerCharBelow k (twist[a, m]) 3 -
      LineBundleClass.eulerCharBelow k a 3) = m * (1 - m) := by
  rw [X.ker_fromSpecResidueField_eq_vanishingIdeal p]
  let J := vanishingIdeal (X := X) ⟨closure {p}, isClosed_closure⟩
  let : J.blowup.Over (Spec (.of k)) := ⟨J.blowupToBase ≫ X ↘ Spec (.of k)⟩
  let : J.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  simpa only [hrat, Nat.cast_one, one_mul] using
    two_mul_eulerCharBelow_pointBlowup_exceptional_twist_sub_base p k hp hdim a m le_rfl

local notation "Jₚ" =>
  vanishingIdeal (Closeds.mk (closure (Set.singleton p)) isClosed_closure)

/-- The exceptional twist formula for the center given by the vanishing ideal of the
closed point, in terms of the Picard class of its exceptional divisor. -/
theorem eulerCharBelow_pointBlowup_exceptional_twist_vanishingIdeal
    [IsProper (X ↘ Spec (.of k))] [IsAlgClosed k] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    (hp : IsClosed ({p} : Set X)) (a : LineBundleClass X) (m : ℤ) :
    letI : Scheme.Over (Jₚ).blowup (Spec (.of k)) := ⟨(Jₚ).blowupToBase ≫ X ↘ Spec (.of k)⟩
    LineBundleClass.eulerCharBelow k
      (LineBundleClass.pullback (Jₚ).blowupToBase a * (Jₚ).blowupExceptionalClass ^ m) 3 =
      LineBundleClass.eulerCharBelow k a 3 + m * (1 - m) / 2 := by
  let : Scheme.Over (Jₚ).blowup (Spec (.of k)) := ⟨(Jₚ).blowupToBase ≫ X ↘ Spec (.of k)⟩
  let : (Jₚ).blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  have := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k)) p
  have h := two_mul_eulerCharBelow_pointBlowup_exceptional_twist_sub_base p k hp
    (((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq (X ↘ Spec (.of k)) 2).mp
      inferInstance).2 p hp) a m le_rfl
  rw [(X ↘ Spec (.of k)).residueDegree_eq_one_of_isClosed hp, Nat.cast_one, one_mul, zpow_neg,
    ← inv_zpow, ← blowupExceptionalClass_def] at h
  -- The two spellings of the singleton center are definitionally equal.
  change 2 * (LineBundleClass.eulerCharBelow k
    (LineBundleClass.pullback (Jₚ).blowupToBase a * (Jₚ).blowupExceptionalClass ^ m) 3 - _) = _ at h
  omega

end AlgebraicGeometry.Scheme.IdealSheafData
