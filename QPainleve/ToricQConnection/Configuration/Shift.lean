/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.PeriodAction
public import QPainleve.Geometry.Toric.CharacterTorus.Period.Shift

/-!
# Integral shifts of periodic configurations

The shift uses the normal period of the tuple itself. Orthogonality to the
normal class preserves this period, so shifts compose by addition. They are
equivariant for the translation action of the configuration torus and thus
act on configurations without any choice of origin.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open TauCeti DiagonalizableGroup QPainleve.CharacterTorus.Period
open CategoryTheory.Sheaf.MulActionSheaf

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    {h : I → ℤ} (hd : h ⬝ᵥ d.val = 0)

local notation "B" => Spec (CommRingCat.of k)
local notation "Ω" => configurationAction k o v d roots

section Sheaf

local notation "t" => sectionCoordinates k o v d roots

/-- The shift is a morphism of sheaves equivariant for the configuration torus. -/
def shiftAction : Ω ⟶ Ω :=
  periodShiftAction k o v d roots d h (fun u ↦ (admissible_shiftCenters_iff hd u).mpr)

/-- The equivariant shift on sections multiplies coordinates by powers of their own period. -/
@[simp] theorem sectionCoordinates_shiftAction (U : (Over B)ᵒᵖ) (x : (Ω).sheaf.obj.obj U) :
    (t U ((shiftAction k o v d roots hd).hom.hom.app U x)).val =
      SplitTorus.shiftCenters (SplitTorus.periodMap v (t U x).val (ofAdd d)) h (t U x).val :=
  sectionCoordinates_periodShiftAction k o v d roots d h
    (fun u ↦ (admissible_shiftCenters_iff hd u).mpr) U x

/-- Shifting by zero acts as the identity on the configuration sheaf. -/
@[simp] theorem shiftAction_zero :
    shiftAction k o v d roots (h := 0) (by simp) = 𝟙 Ω := by
  ext U x
  apply (t U).injective
  apply Subtype.ext
  change (t U ((shiftAction k o v d roots (h := 0) (by simp)).hom.hom.app U x)).val = (t U x).val
  rw [sectionCoordinates_shiftAction, SplitTorus.shiftCenters_zero]

/-- Successive shifts of the configuration sheaf add their exponents. -/
theorem shiftAction_add {l : I → ℤ} (ld : l ⬝ᵥ d.val = 0) :
    shiftAction k o v d roots hd ≫ shiftAction k o v d roots ld =
      shiftAction k o v d roots (h := h + l) (by rw [add_dotProduct, hd, ld, add_zero]) := by
  ext U x
  apply (t U).injective
  apply Subtype.ext
  change (t U ((shiftAction k o v d roots ld).hom.hom.app U
    ((shiftAction k o v d roots hd).hom.hom.app U x))).val =
    (t U ((shiftAction k o v d roots
      (h := h + l) (by simp [add_dotProduct, hd, ld])).hom.hom.app U x)).val
  rw [sectionCoordinates_shiftAction, sectionCoordinates_shiftAction,
    sectionCoordinates_shiftAction, SplitTorus.periodMap_shiftCenters_of_orthogonal _ _ _ _ _ hd,
    SplitTorus.shiftCenters_add, add_comm l h]

/-- The inverse equivariant shift uses the opposite exponents. -/
def shiftActionIso : Ω ≅ Ω where
  hom := shiftAction k o v d roots hd
  inv := shiftAction k o v d roots (h := -h) (by rw [neg_dotProduct, hd, neg_zero])
  hom_inv_id := by
    rw [shiftAction_add]
    simp
  inv_hom_id := by
    rw [shiftAction_add]
    simp

/-- The forward map is the shift by the given exponents. -/
@[simp] theorem shiftActionIso_hom :
    (shiftActionIso k o v d roots hd).hom = shiftAction k o v d roots hd := by rfl

/-- The inverse map shifts by the negative exponents. -/
@[simp] theorem shiftActionIso_inv :
    (shiftActionIso k o v d roots hd).inv =
      shiftAction k o v d roots (h := -h) (by rw [neg_dotProduct, hd, neg_zero]) := by rfl

end Sheaf

variable {U : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U)

/-- Shift the center map of a configuration, leaving the torsor and its morphisms unchanged.
The definition is exposed so that the old and new evaluations have definitionally equal
weight lines. -/
@[expose]
def shiftConfiguration (U : Over B) : TorsorWithMap Ω U ⥤ TorsorWithMap Ω U :=
  TorsorWithMap.postcomp (shiftAction k o v d roots hd) U

/-- The shift is an equivalence with inverse obtained by negating the exponents. -/
def shiftEquivalence (U : Over B) : TorsorWithMap Ω U ≌ TorsorWithMap Ω U :=
  CostructuredArrow.mapIso ((overFunctor U).mapIso (shiftActionIso k o v d roots hd))

/-- The forward functor in the equivalence is the specified shift. -/
@[simp] theorem shiftEquivalence_functor :
    (shiftEquivalence k o v d roots hd U).functor = shiftConfiguration k o v d roots hd U := by
  rfl

/-- The inverse functor shifts by the negative vector. -/
@[simp] theorem shiftEquivalence_inverse :
    (shiftEquivalence k o v d roots hd U).inverse =
      shiftConfiguration k o v d roots (h := -h) (by rw [neg_dotProduct, hd, neg_zero]) U := by
  rfl

/-- The zero shift fixes the configuration category. -/
@[simp] theorem shiftConfiguration_zero (U : Over B) :
    shiftConfiguration k o v d roots (h := 0) (by simp) U = 𝟭 _ := by
  unfold shiftConfiguration
  rw [shiftAction_zero, TorsorWithMap.postcomp_id]

/-- Composition of shifts of configurations agrees with addition of exponents. -/
theorem shiftConfiguration_add {l : I → ℤ} (ld : l ⬝ᵥ d.val = 0) (U : Over B) :
    shiftConfiguration k o v d roots hd U ⋙ shiftConfiguration k o v d roots ld U =
      shiftConfiguration k o v d roots (h := h + l)
        (by rw [add_dotProduct, hd, ld, add_zero]) U := by
  unfold shiftConfiguration
  rw [← shiftAction_add k o v d roots hd ld, TorsorWithMap.postcomp_comp]

local notation "A'" => Functor.obj (shiftConfiguration k o v d roots hd U) A

/-- The shift leaves the underlying torsor unchanged. -/
@[simp] theorem shift_obj_left : (A').left = A.left := rfl

/-- Shifting postcomposes the center map with the restricted shift action. -/
@[simp] theorem shift_obj_hom :
    (A').hom = A.hom ≫ (overFunctor U).map (shiftAction k o v d roots hd) := by rfl

/-- The shift does not change the underlying map of torsors. -/
@[simp] theorem shift_map_left {A C : TorsorWithMap Ω U} (f : A ⟶ C) :
    ((shiftConfiguration k o v d roots hd U).map f).left = f.left := rfl

/-- Shifting then pulling back agrees with pulling back then shifting. -/
theorem shift_overMapPullback {V : Over B} (a : V ⟶ U) :
    shiftConfiguration k o v d roots hd U ⋙ TorsorWithMap.overMapPullback a =
      TorsorWithMap.overMapPullback a ⋙ shiftConfiguration k o v d roots hd V := by
  rfl

local notation "P" => A.left.restrict (fppfTopology.over U.left) U.iteratedSliceBackward
local notation "q" => normalPeriod k o v d roots A

/-- At every local origin the shift multiplies each coordinate by the indicated
power of the normal period. -/
theorem centerTuple_shift (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    (centerTuple k o v d roots A' T p).val =
      SplitTorus.shiftCenters (Units.map T.hom.appTop.hom.toMonoidHom q) h
        (centerTuple k o v d roots A T p).val :=
  centerTuple_periodShift k o v d roots d h (fun u ↦ (admissible_shiftCenters_iff hd u).mpr) A T p

/-- The period of a relation acquires the negative pairing with the shift. -/
theorem periods_shift (x : (Fintype.linearCombination ℤ v).ker) :
    periods k o v d roots A' (ofAdd x) =
      periods k o v d roots A (ofAdd x) * q ^ (-(h ⬝ᵥ x.val)) :=
  periods_periodShift k o v d roots d h (fun u ↦ (admissible_shiftCenters_iff hd u).mpr) A x

/-- The normal period survives a shift orthogonal to the normal class. -/
@[simp] theorem normalPeriod_shift : normalPeriod k o v d roots A' = q := by
  unfold normalPeriod
  rw [periods_shift, hd, neg_zero, zpow_zero, mul_one]

/-- Shifting multiplies the evaluation at a label by the corresponding power of
the original normal period. -/
@[reassoc]
theorem boundaryEvaluation_shift (i : I) :
    (boundaryEvaluation k o v d roots A' i).hom =
      (boundaryEvaluation k o v d roots A i).hom ≫
        globalSectionsSmul (𝟙_ U.left.Modules) ↑(q ^ h i) :=
  boundaryEvaluation_periodShift k o v d roots d h
    (fun u ↦ (admissible_shiftCenters_iff hd u).mpr) A i

/-- The normalized section scales by the inverse power of the normal period. -/
@[reassoc]
theorem boundaryEvaluation_inv_shift (i : I) :
    (boundaryEvaluation k o v d roots A' i).inv =
      globalSectionsSmul (𝟙_ U.left.Modules) ↑(q ^ (-(h i))) ≫
        (boundaryEvaluation k o v d roots A i).inv := by
  apply (cancel_mono (boundaryEvaluation k o v d roots A' i).hom).mp
  erw [Iso.inv_hom_id, boundaryEvaluation_shift, Category.assoc, Iso.inv_hom_id_assoc, zpow_neg,
    globalSectionsSmul_units_inv_comp]

end QPainleve.ToricQConnection.configurationStack
