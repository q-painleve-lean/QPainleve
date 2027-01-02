/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Rational.PoleFree
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Twist
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Shift.Compatibility
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.GenericFiber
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
def infinityLine :
    RelativeDifferenceConnection σ (⊤ : (P).IdealSheafData) :=
  ofGlobalIso E (ObjectProperty.isoMk _
    ((A).symm ≪≫ eqToIso (pullback_obj_obj σ E).symm))

local notation "J" => infinityLine R q n

theorem infinityLine_def :
    J = ofGlobalIso E (ObjectProperty.isoMk _
      ((A).symm ≪≫ eqToIso (pullback_obj_obj σ E).symm)) := by rfl

@[simp] theorem infinityLine_sheaf : (J).sheaf = E := by rfl

@[simp] theorem infinityLine_globalIso_hom :
    (J).globalIso.hom.hom =
      (infinityLine_sheaf R q n).symm ▸ ((A).inv ≫ eqToHom (pullback_obj_obj σ E).symm) := by
  unfold infinityLine
  erw [globalIso_ofGlobalIso]
  rfl

@[simp] theorem infinityLine_globalIso_inv :
    (J).globalIso.inv.hom =
      (infinityLine_sheaf R q n).symm ▸ (eqToHom (pullback_obj_obj σ E) ≫ (A).hom) := by
  unfold infinityLine
  erw [globalIso_ofGlobalIso]
  rfl

@[simp↓] theorem rank_infinityLine (x : P) : (J).sheaf.rank x = 1 :=
  (isInvertible_iff_forall_rank_eq_one E).mp inferInstance x

section Domain

variable [IsDomain R]

/-- The corresponding rational difference connection over a domain. -/
def rationalInfinityLine : RationalDifferenceConnection (qShift R q) :=
  (toRational (qShift R q) ⊤).obj J

local notation "B" => rationalInfinityLine R q n

theorem rationalInfinityLine_def :
    B = (toRational (qShift R q) ⊤).obj J := by rfl

@[simp] theorem rationalInfinityLine_bundle : (B).bundle = E := by rfl

@[simp↓] theorem rank_rationalInfinityLine (x : P) : (B).bundle.rank x = 1 :=
  rank_infinityLine R q n x

@[simp] theorem singularSupport_rationalInfinityLine : (B).singularSupport = ∅ :=
  singularSupport_toRational _ _

@[simp] theorem rationalInfinityLine_connectionIso :
    (B).connectionIso = (rationalInfinityLine_def R q n).symm ▸
      (genericFiber P).mapIso (J).globalIso :=
  (toRational_obj_connectionIso _ _ J).trans (rationalIso_eq_mapIso_globalIso J)

local notation "g(" W ")" => cast (congrArg (fun D : FiniteLocallyFreeSheaf P ↦
  Γ(L, W) →ₛₗ[CommRingCat.Hom.hom (Scheme.germToFunctionField P W)]
    ModuleCat.carrier (ObjectProperty.FullSubcategory.obj (Functor.obj (genericFiber P) D)))
  (Eq.symm (rationalInfinityLine_bundle R q n))) (sectionsToGenericFiber E W)

/-- The generic action on sections over any two compatible opens. -/
theorem rationalInfinityLine_frobenius_sectionsToGenericFiber
    {W V : (P).Opens} [Nonempty W] [Nonempty V] (h : V ≤ σ ⁻¹ᵁ W) (s : Γ(L, W)) :
    (B).toFrobeniusModule.obj.frobenius (g(W) s) =
      g(V) ((A).hom.app V ((σ).pullbackSectionsLE L W V h s)) := by
  have he := frobenius_toRational_sectionsToGenericFiber (qShift R q) J h s
  have hi : eqToHom (pullback_obj_obj σ (J).sheaf).symm ≫ (J).globalIso.inv.hom = (A).hom := by
    erw [infinityLine_globalIso_inv, eqToHom_trans_assoc]
    exact Category.id_comp _
  erw [← ConcreteCategory.comp_apply, ← Hom.comp_app, hi] at he
  exact he

@[simp] theorem rationalInfinityLine_frobenius_laurent (p : R[T;T⁻¹]) :
    (B).toFrobeniusModule.obj.frobenius (g(U) (p • e(0))) =
      g(U) (rescale R q p • e(0)) := by
  rw [rationalInfinityLine_frobenius_sectionsToGenericFiber R q n
    (qShift_preimage_inf_basicOpen_coord R q).ge,
    ← qShiftTorusSections_apply, qShiftTwistingSheafIso_hom_app_laurent]

@[simp] theorem rationalInfinityLine_frobenius_zero :
    (B).toFrobeniusModule.obj.frobenius (g(U) e(0)) =
      g(U) e(0) := by
  simpa only [map_one, one_smul] using rationalInfinityLine_frobenius_laurent R q n 1

local notation "K" => Scheme.functionField P
local notation "G" => genericFiber P

/-- The rational frame of the infinity line whose coordinate at zero is one. -/
def rationalInfinityFrame : K ≃ₗ[K] ((G).obj (B).bundle).obj := by
  let v : ((G).obj (B).bundle).obj := g(U) e(0)
  let f := LinearMap.toSpanSingleton K _ v
  have hi : Function.Injective f := smul_left_injective K
    (show v ≠ 0 from sectionsToGenericFiber_chartGenerator_ne_zero R n 0 inf_le_left)
  have he : Module.finrank K K = Module.finrank K ((G).obj (B).bundle).obj := by
    rw [Module.finrank_self, finrank_genericFiber, rank_rationalInfinityLine]
  exact LinearEquiv.ofInjectiveOfFinrankEq f hi he

@[simp] theorem rationalInfinityFrame_apply (c : K) :
    rationalInfinityFrame R q n c = c • g(U) e(0) := by
  rfl

theorem frobenius_rationalInfinityFrame (c : K) :
    (B).toFrobeniusModule.obj.frobenius (rationalInfinityFrame R q n c) =
      rationalInfinityFrame R q n ((σ).functionFieldMap.hom c) := by
  erw [rationalInfinityFrame_apply, map_smulₛₗ, rationalInfinityLine_frobenius_zero,
    rationalInfinityFrame_apply]

/-- A linear frame is the normalized one precisely when it takes one to the
generator on the torus in the chart at zero. -/
theorem eq_rationalInfinityFrame_iff (d : K ≃ₗ[K] ((G).obj (B).bundle).obj) :
    d = rationalInfinityFrame R q n ↔ d 1 = g(U) e(0) := by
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

open RationalDifferenceConnection

/-- The infinity twist preserves the rational difference module naturally
in all rational horizontal maps. Its component inserts the frame at zero. -/
def rationalInfinityTwistIso :
    𝟭 (WithRationalHom (qShift R q)) ≅ tensorLeft ((toWithRationalHom _).obj B) :=
  tensorLeftIsoOfFrame B (rationalInfinityFrame R q n) (frobenius_rationalInfinityFrame_one R q n)

@[simp] theorem rationalInfinityTwistIso_hom_app (D : WithRationalHom (qShift R q)) :
    (rationalInfinityTwistIso R q n).hom.app D =
      (tensorIsoOfFrame B D (rationalInfinityFrame R q n)
        (frobenius_rationalInfinityFrame_one R q n)).hom := by
  rw [rationalInfinityTwistIso, tensorLeftIsoOfFrame_hom_app]

@[simp] theorem rationalInfinityTwistIso_inv_app (D : WithRationalHom (qShift R q)) :
    (rationalInfinityTwistIso R q n).inv.app D =
      (tensorIsoOfFrame B D (rationalInfinityFrame R q n)
        (frobenius_rationalInfinityFrame_one R q n)).inv := by
  rw [rationalInfinityTwistIso, tensorLeftIsoOfFrame_inv_app]

section Torus

variable (V : FiniteLocallyFreeSheaf (projectiveLine R))

/-- Write the tensor by the infinity line as a right twist of the bundle. -/
def rationalInfinityTensorIso : (B).bundle ⊗ V ≅ V ⊗ E := by
  exact ObjectProperty.isoMk _ (β_ L V.obj)

@[simp] theorem rationalInfinityTensorIso_hom_hom :
    (rationalInfinityTensorIso R q n V).hom.hom =
      (eqToHom (congrArg (fun M : FiniteLocallyFreeSheaf P ↦ (M ⊗ V).obj)
        (rationalInfinityLine_bundle R q n))) ≫ (β_ L V.obj).hom := by
  exact (Category.id_comp (β_ L V.obj).hom).symm

@[simp] theorem rationalInfinityTensorIso_inv_hom :
    (rationalInfinityTensorIso R q n V).inv.hom =
      (β_ L V.obj).inv ≫ eqToHom (congrArg (fun M : FiniteLocallyFreeSheaf P ↦ (M ⊗ V).obj)
        (rationalInfinityLine_bundle R q n).symm) := by
  exact (Category.comp_id (β_ L V.obj).inv).symm

/-- On torus sections, inserting the horizontal frame and moving it to
the right realizes the inverse of the infinity trivialization. -/
@[simp↓] theorem genericFiber_map_rationalInfinityTensorIso_hom (z : Γ(V.obj, U)) :
    ((G).map (rationalInfinityTensorIso R q (0 + n) V).hom).hom.hom
        (genericFiberTensorEquiv (rationalInfinityFrame R q (0 + n)) V
          (V.sectionsToGenericFiber U z)) =
      (V ⊗ (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 (0 + n))
        (Scheme.isInvertible_le_isFiniteLocallyFree _ _ inferInstance) :
          FiniteLocallyFreeSheaf P)).sectionsToGenericFiber U
        ((untwistOnTorus R V.obj 0 n).symm z) := by
  have he := (eq_rationalInfinityFrame_iff R q (0 + n) (rationalInfinityFrame R q (0 + n))).mp rfl
  rw [genericFiberTensorEquiv_apply, he]
  erw [genericFiber_μ_sectionsToGenericFiber_tmul, untwistOnTorus_symm_apply,
    zpow_zero, one_smul]
  refine (sectionsToGenericFiber_naturality
    (rationalInfinityTensorIso R q (0 + n) V).hom U _).symm.trans ?_
  exact congrArg _ (braiding_hom_app_tmulRight (Proj.twistingSheaf 𝒜 (0 + n)) z _)

@[simp↓] theorem genericFiber_map_rationalInfinityTensorIso_inv
    (z : Γ(V.obj ⊗ Proj.twistingSheaf 𝒜 (0 + n), U)) :
    ((G).map (rationalInfinityTensorIso R q (0 + n) V).inv).hom.hom
        ((V ⊗ (ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 (0 + n))
          (Scheme.isInvertible_le_isFiniteLocallyFree _ _ inferInstance) :
            FiniteLocallyFreeSheaf P)).sectionsToGenericFiber U z) =
      genericFiberTensorEquiv (rationalInfinityFrame R q (0 + n)) V
        (V.sectionsToGenericFiber U (untwistOnTorus R V.obj 0 n z)) := by
  have h := genericFiber_map_rationalInfinityTensorIso_hom R q n V
    (untwistOnTorus R V.obj 0 n z)
  rw [LinearEquiv.symm_apply_apply] at h
  rw [← h]
  exact ModuleCat.inv_hom_apply
    ((finiteProjectiveModules K).ι.mapIso
      ((G).mapIso (rationalInfinityTensorIso R q (0 + n) V))) _

end Torus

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
@[simp↓] theorem degree_rationalInfinityLine_tensor :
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
