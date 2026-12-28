/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Period.Reflection
public import QPainleve.ToricQConnection.Configuration.Period.Action

/-! # Reflections of the configuration groupoids

Use a lift of the negative intersection row to multiply the centers by
powers of a root period. The induced map on periods does not depend on
the lift. It fixes the normal period and acts on an invariant exclusion
set, including the empty set and the full set of roots.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open TauCeti SplitTorus QPainleve.CharacterTorus.Period QPainleve.Toric
open CategoryTheory.Sheaf.MulActionSheaf

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) {v : I → N}
    {d α : (Fintype.linearCombination ℤ v).ker} {roots : Set (Fintype.linearCombination ℤ v).ker}
    {b : Module.Basis (Fin 2) ℤ N} {l : I → ℤ}
    (hα : α ∈ relationRoots v) (hd : relationReflection v hα d = d)
    (hl : IsCorootLift v b α l) (hr : relationReflection v hα '' roots = roots)

local notation "B" => Spec (CommRingCat.of k)
local notation "Ω" => configurationAction k o v d roots
local notation "t" => sectionCoordinates k o v d roots

include hα hd hl hr in
theorem admissible_reflection {R : Type*} [CommRing R] (z : I → Rˣ)
    (hz : Admissible d roots (periodMap v z)) :
    Admissible d roots (periodMap v (shiftCenters (periodMap v z (ofAdd α)) l z)) := by
  rwa [hl.admissible_iff hα z hd, hr]

local notation "pres" => admissible_reflection hα hd hl hr
local notation "f" => periodShiftAction k o v d roots α l (pres)

theorem reflectionAction_comp : (f) ≫ (f) = 𝟙 Ω := by
  ext U x
  apply (t U).injective
  apply Subtype.ext
  change (t U ((f).hom.hom.app U ((f).hom.hom.app U x))).val = (t U x).val
  rw [sectionCoordinates_periodShiftAction, sectionCoordinates_periodShiftAction]
  exact hl.involutive hα _

/-- The lifted reflection on the equivariant sheaf of centers is its own inverse. -/
def reflectionActionIso : Ω ≅ Ω where
  hom := f
  inv := f
  hom_inv_id := reflectionAction_comp k o hα hd hl hr
  inv_hom_id := reflectionAction_comp k o hα hd hl hr

@[simp] theorem reflectionActionIso_hom :
    (reflectionActionIso k o hα hd hl hr).hom = f := by rfl

@[simp] theorem reflectionActionIso_inv :
    (reflectionActionIso k o hα hd hl hr).inv = f := by rfl

/-- Reflection of configurations, without a section of the torsor. -/
def reflectionEquivalence (U : Over B) : TorsorWithMap Ω U ≌ TorsorWithMap Ω U :=
  CostructuredArrow.mapIso ((overFunctor U).mapIso (reflectionActionIso k o hα hd hl hr))

local notation "E" => reflectionEquivalence k o hα hd hl hr

@[simp] theorem reflectionEquivalence_functor (U : Over B) :
    (E U).functor = periodShiftConfiguration k o v d roots α l (pres) U := by
  rw [periodShiftConfiguration_eq_postcomp]
  rfl

@[simp] theorem reflectionEquivalence_inverse (U : Over B) :
    (E U).inverse = periodShiftConfiguration k o v d roots α l (pres) U := by
  rw [periodShiftConfiguration_eq_postcomp]
  rfl

variable {U : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U)

/-- Signed periods transform by the reflection of relations itself,
regardless of the choice of lift. -/
theorem periods_reflection (x : (Fintype.linearCombination ℤ v).ker) :
    periods k o v d roots ((E U).functor.obj A) (ofAdd x) =
      periods k o v d roots A (ofAdd (relationReflection v hα x)) := by
  rw [reflectionEquivalence_functor, periods_periodShift,
    (isCorootLift_iff v b).mp hl, neg_neg, relationReflection_apply v hα b,
    ofAdd_add, map_mul, ofAdd_zsmul, map_zpow]

@[simp↓] theorem normalPeriod_reflection :
    normalPeriod k o v d roots ((E U).functor.obj A) = normalPeriod k o v d roots A := by
  unfold normalPeriod
  rw [periods_reflection, hd]

end QPainleve.ToricQConnection.configurationStack
