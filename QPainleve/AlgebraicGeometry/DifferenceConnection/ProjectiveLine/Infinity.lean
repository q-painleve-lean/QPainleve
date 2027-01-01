/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Rational.PoleFree
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Shift
public import QPainleve.AlgebraicGeometry.DifferenceConnection.LineTwist
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Regular
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic

/-!
# Twisting a difference connection at infinity

Use the frame that is regular and nonvanishing away from infinity. The
connection is the inverse of the normalized linearization. In this frame
the Frobenius fixes the generator and shifts the Laurent variable by `q`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules Proj.twistingSheaf

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R] (q : Rˣ) (n : ℤ)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "L" => Proj.twistingSheaf 𝒜 n
local notation "σ" => Iso.hom (qShift R q)
local notation "e(" i ")" =>
  chartGenerator n (coord R i) (coord_mem R i) U (inf_basicOpen_coord_le R i)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

open FiniteLocallyFreeSheaf RelativeDifferenceConnection MonoidalCategory

local notation "E" => (ObjectProperty.FullSubcategory.mk L
  (Scheme.isInvertible_le_isFiniteLocallyFree _ _ inferInstance) : FiniteLocallyFreeSheaf P)
local notation "A" => qShiftTwistingSheafIso R q n

/-- The normalized line with divisor `n[∞]` as a pole-free connection. -/
@[expose] def infinityLine :
    RelativeDifferenceConnection σ (⊤ : (P).IdealSheafData) :=
  ofGlobalIso E (ObjectProperty.isoMk _
    ((A).symm ≪≫ eqToIso (pullback_obj_obj σ E).symm))

local notation "J" => infinityLine R q n

@[simp] theorem infinityLine_sheaf : (J).sheaf = E := by rfl

@[simp] theorem infinityLine_globalIso_hom :
    (J).globalIso.hom.hom =
      (A).inv ≫ eqToHom (pullback_obj_obj σ E).symm := by
  unfold infinityLine
  erw [globalIso_ofGlobalIso]
  rfl

@[simp] theorem infinityLine_globalIso_inv :
    (J).globalIso.inv.hom =
      eqToHom (pullback_obj_obj σ E) ≫ (A).hom := by
  unfold infinityLine
  erw [globalIso_ofGlobalIso]
  rfl

@[simp↓] theorem rank_infinityLine (x : P) : (J).sheaf.rank x = 1 :=
  (isInvertible_iff_forall_rank_eq_one E).mp inferInstance x

section Domain

variable [IsDomain R]

/-- The corresponding rational difference connection over a domain. -/
@[expose] def rationalInfinityLine : RationalDifferenceConnection (qShift R q) :=
  (toRational (qShift R q) ⊤).obj J

local notation "B" => rationalInfinityLine R q n

@[simp] theorem rationalInfinityLine_bundle : (B).bundle = E := by rfl

@[simp↓] theorem rank_rationalInfinityLine (x : P) : (B).bundle.rank x = 1 :=
  rank_infinityLine R q n x

@[simp] theorem singularSupport_rationalInfinityLine : (B).singularSupport = ∅ :=
  singularSupport_toRational _ _

@[simp] theorem rationalInfinityLine_connectionIso :
    (B).connectionIso = (genericFiber P).mapIso (J).globalIso :=
  (toRational_obj_connectionIso _ _ J).trans (rationalIso_eq_mapIso_globalIso J)

/-- The generic action on sections over any two compatible opens. -/
theorem rationalInfinityLine_frobenius_sectionsToGenericFiber
    {W V : (P).Opens} [Nonempty W] [Nonempty V] (h : V ≤ σ ⁻¹ᵁ W) (s : Γ(L, W)) :
    (B).toFrobeniusModule.obj.frobenius (sectionsToGenericFiber E W s) =
      sectionsToGenericFiber E V ((A).hom.app V ((σ).pullbackSectionsLE L W V h s)) := by
  have he := frobenius_toRational_sectionsToGenericFiber (qShift R q) J h s
  have hi : eqToHom (pullback_obj_obj σ (J).sheaf).symm ≫ (J).globalIso.inv.hom = (A).hom := by
    erw [infinityLine_globalIso_inv, eqToHom_trans_assoc]
    exact Category.id_comp _
  erw [← ConcreteCategory.comp_apply, ← Hom.comp_app, hi] at he
  exact he

@[simp] theorem rationalInfinityLine_frobenius_laurent (p : R[T;T⁻¹]) :
    (B).toFrobeniusModule.obj.frobenius (sectionsToGenericFiber E U (p • e(0))) =
      sectionsToGenericFiber E U (rescale R q p • e(0)) := by
  rw [rationalInfinityLine_frobenius_sectionsToGenericFiber R q n
    (qShift_preimage_inf_basicOpen_coord R q).ge,
    ← qShiftTorusSections_apply, qShiftTwistingSheafIso_hom_app_laurent]

@[simp] theorem rationalInfinityLine_frobenius_zero :
    (B).toFrobeniusModule.obj.frobenius (sectionsToGenericFiber E U e(0)) =
      sectionsToGenericFiber E U e(0) := by
  rw [rationalInfinityLine_frobenius_sectionsToGenericFiber R q n
    (qShift_preimage_inf_basicOpen_coord R q).ge,
    ← qShiftTorusSections_apply, qShiftTwistingSheafIso_hom_app_zero]

local notation "K" => Scheme.functionField P
local notation "G" => genericFiber P

/-- The nonvanishing torus generator, viewed as an element of the generic fiber. -/
theorem sectionsToGenericFiber_chartGenerator_ne_zero (i : Fin 2) :
    sectionsToGenericFiber E U e(i) ≠ 0 := by
  apply (map_ne_zero_iff _ (sectionsToGenericFiber_injective E U)).mpr
  have he := (chartSectionsLinearEquiv n _ (coord_mem R i) U
    (inf_basicOpen_coord_le R i)).map_ne_zero_iff.mpr (one_ne_zero : (1 : Γ(P, U)) ≠ 0)
  rwa [chartSectionsLinearEquiv_apply, one_smul] at he

/-- The rational frame of the infinity line whose coordinate at zero is one. -/
def rationalInfinityFrame : K ≃ₗ[K] ((G).obj (B).bundle).obj := by
  let v : ((G).obj (B).bundle).obj := sectionsToGenericFiber E U e(0)
  let f := LinearMap.toSpanSingleton K _ v
  have hi : Function.Injective f := smul_left_injective K
    (show v ≠ 0 from sectionsToGenericFiber_chartGenerator_ne_zero R n 0)
  have he : Module.finrank K K = Module.finrank K ((G).obj (B).bundle).obj := by
    rw [Module.finrank_self, finrank_genericFiber, rank_rationalInfinityLine]
  exact LinearEquiv.ofBijective f
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩

@[simp] theorem rationalInfinityFrame_apply (c : K) :
    rationalInfinityFrame R q n c = c • sectionsToGenericFiber E U e(0) := by
  rfl

theorem frobenius_rationalInfinityFrame (c : K) :
    (B).toFrobeniusModule.obj.frobenius (rationalInfinityFrame R q n c) =
      rationalInfinityFrame R q n ((σ).functionFieldMap.hom c) := by
  erw [rationalInfinityFrame_apply, map_smulₛₗ, rationalInfinityLine_frobenius_zero,
    rationalInfinityFrame_apply]
  rfl

/-- A linear frame is the normalized one precisely when it takes one to the
generator on the torus in the chart at zero. -/
theorem eq_rationalInfinityFrame_iff (d : K ≃ₗ[K] ((G).obj (B).bundle).obj) :
    d = rationalInfinityFrame R q n ↔ d 1 = sectionsToGenericFiber E U e(0) := by
  constructor
  · rintro rfl
    rw [rationalInfinityFrame_apply, one_smul]
  · intro h
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext_ring
    change d 1 = rationalInfinityFrame R q n 1
    rw [rationalInfinityFrame_apply, one_smul, h]

/-- The rational frame is horizontal for all integral twists. -/
theorem frobenius_rationalInfinityFrame_one :
    (B).toFrobeniusModule.obj.frobenius (rationalInfinityFrame R q n 1) =
      rationalInfinityFrame R q n 1 := by
  rw [frobenius_rationalInfinityFrame, map_one]

open RationalDifferenceConnection in
/-- The infinity twist preserves the rational difference module naturally
in all rational horizontal maps. Its component inserts the frame at zero. -/
abbrev rationalInfinityTwistIso :
    𝟭 (WithRationalHom (qShift R q)) ≅ tensorLeft ((toWithRationalHom _).obj B) :=
  tensorLeftIsoOfFrame B (rationalInfinityFrame R q n) (frobenius_rationalInfinityFrame_one R q n)

end Domain

/-- The infinity line realizes every integral degree. -/
@[simp↓] theorem degree_rationalInfinityLine (k : Type u) [Field k] (u : kˣ) :
    degree k (rationalInfinityLine k u n).bundle = n := by
  rw [degree_def, rank_rationalInfinityLine, Nat.cast_one, one_mul]
  have h := eulerDegree_twistingSheaf k n
  rw [InvertibleSheaf.eulerDegree_def] at h
  exact h

section Field

variable {k : Type u} [Field k] {u : kˣ} (D : RationalDifferenceConnection (qShift k u))

local notation "hP" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine k) k)

/-- Twisting at infinity adds the rank times the twist to the degree. -/
theorem degree_rationalInfinityLine_tensor :
    degree k (rationalInfinityLine k u n ⊗ D).bundle =
      degree k D.bundle + D.bundle.rank (genericPoint (projectiveLine k)) * n := by
  rw [RationalDifferenceConnection.tensorObj_bundle, degree_tensor k hP,
    degree_rationalInfinityLine, rank_rationalInfinityLine, Nat.cast_one, one_mul, add_comm]

/-- The invariant degree condition for the twist, measured entirely on
the original bundle. At `n = 1` this is the Euler characteristic test. -/
theorem hasNonpositiveInvariantDegrees_rationalInfinityLine_tensor_iff :
    (rationalInfinityLine k u n ⊗ D).HasNonpositiveInvariantDegrees k hP ↔
      ∀ W : Submodule (projectiveLine k).functionField
          ((genericFiber (projectiveLine k)).obj D.bundle).obj,
        Set.MapsTo D.toFrobeniusModule.obj.frobenius W W → W ≠ ⊥ → W ≠ ⊤ →
          degree k (D.bundle.saturatedSubbundle W hP) +
            Module.finrank (projectiveLine k).functionField W * n ≤ 0 := by
  rw [RationalDifferenceConnection.hasNonpositiveInvariantDegrees_tensor_iff _ D
    (rank_rationalInfinityLine k u n _) k hP, degree_rationalInfinityLine]

end Field

end TauCeti.AlgebraicGeometry.projectiveLine
