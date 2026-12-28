/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Period.Action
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

local notation "a" => periodShiftAction k o v d roots d
local notation "F" => periodShiftConfiguration k o v d roots d
local notation "pres" hp:arg => (fun u ↦ Iff.mpr (admissible_shiftCenters_iff hp u))

section Sheaf

local notation "t" => sectionCoordinates k o v d roots

/-- Shifting by zero acts as the identity on the configuration sheaf. -/
@[simp] theorem shiftAction_zero :
    a 0 (pres (show (0 : I → ℤ) ⬝ᵥ d.val = 0 by simp)) = 𝟙 Ω := by
  ext U x
  apply (t U).injective
  apply Subtype.ext
  change (t U ((a 0 (pres (show (0 : I → ℤ) ⬝ᵥ d.val = 0 by simp))).hom.hom.app U x)).val =
    (t U x).val
  rw [sectionCoordinates_periodShiftAction, SplitTorus.shiftCenters_zero]

/-- Successive shifts of the configuration sheaf add their exponents. -/
theorem shiftAction_add {l : I → ℤ} (ld : l ⬝ᵥ d.val = 0) :
    a h (pres hd) ≫ a l (pres ld) =
      a (h + l) (pres (by rw [add_dotProduct, hd, ld, add_zero])) := by
  ext U x
  apply (t U).injective
  apply Subtype.ext
  change (t U ((a l (pres ld)).hom.hom.app U
    ((a h (pres hd)).hom.hom.app U x))).val =
    (t U ((a (h + l)
      (pres (by simp [add_dotProduct, hd, ld]))).hom.hom.app U x)).val
  rw [sectionCoordinates_periodShiftAction, sectionCoordinates_periodShiftAction,
    sectionCoordinates_periodShiftAction,
    SplitTorus.periodMap_shiftCenters_of_orthogonal _ _ _ _ _ hd,
    SplitTorus.shiftCenters_add, add_comm l h]

/-- The inverse equivariant shift uses the opposite exponents. -/
def shiftActionIso : Ω ≅ Ω where
  hom := a h (pres hd)
  inv := a (-h) (pres (by rw [neg_dotProduct, hd, neg_zero]))
  hom_inv_id := by
    rw [shiftAction_add k o v d roots hd (by rw [neg_dotProduct, hd, neg_zero])]
    simp
  inv_hom_id := by
    rw [shiftAction_add k o v d roots (by rw [neg_dotProduct, hd, neg_zero]) hd]
    simp

/-- The forward map is the shift by the given exponents. -/
@[simp] theorem shiftActionIso_hom :
    (shiftActionIso k o v d roots hd).hom = a h (pres hd) := by rfl

/-- The inverse map shifts by the negative exponents. -/
@[simp] theorem shiftActionIso_inv :
    (shiftActionIso k o v d roots hd).inv =
      a (-h) (pres (by rw [neg_dotProduct, hd, neg_zero])) := by rfl

end Sheaf

variable {U : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U)

/-- The shift is an equivalence with inverse obtained by negating the exponents. -/
def shiftEquivalence (U : Over B) : TorsorWithMap Ω U ≌ TorsorWithMap Ω U :=
  CostructuredArrow.mapIso ((overFunctor U).mapIso (shiftActionIso k o v d roots hd))

/-- The forward functor in the equivalence is the specified shift. -/
@[simp] theorem shiftEquivalence_functor :
    (shiftEquivalence k o v d roots hd U).functor = F h (pres hd) U := by
  rw [periodShiftConfiguration_eq_postcomp]
  rfl

/-- The inverse functor shifts by the negative vector. -/
@[simp] theorem shiftEquivalence_inverse :
    (shiftEquivalence k o v d roots hd U).inverse =
      F (-h) (pres (by rw [neg_dotProduct, hd, neg_zero])) U := by
  rw [periodShiftConfiguration_eq_postcomp]
  rfl

/-- The zero shift fixes the configuration category. -/
@[simp] theorem shiftConfiguration_zero (U : Over B) :
    F 0 (pres (show (0 : I → ℤ) ⬝ᵥ d.val = 0 by simp)) U = 𝟭 _ := by
  rw [periodShiftConfiguration_eq_postcomp, shiftAction_zero,
    TorsorWithMap.postcomp_id]

/-- Composition of shifts of configurations agrees with addition of exponents. -/
theorem shiftConfiguration_add {l : I → ℤ} (ld : l ⬝ᵥ d.val = 0) (U : Over B) :
    F h (pres hd) U ⋙ F l (pres ld) U =
      F (h + l) (pres (by rw [add_dotProduct, hd, ld, add_zero])) U := by
  simp only [periodShiftConfiguration_eq_postcomp]
  rw [← shiftAction_add k o v d roots hd ld, TorsorWithMap.postcomp_comp]

local notation "A'" => Functor.obj (F h (pres hd) U) A

local notation "q" => normalPeriod k o v d roots A

/-- The normal period survives a shift orthogonal to the normal class. -/
@[simp] theorem normalPeriod_shift : normalPeriod k o v d roots A' = q := by
  unfold normalPeriod
  rw [periods_periodShift, hd, neg_zero, zpow_zero, mul_one]

end QPainleve.ToricQConnection.configurationStack
