/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import QPainleve.Geometry.Toric.BaseChange.Fan.Map

import QPainleve.Geometry.Toric.BaseChange.Fan.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-!
# Density of the zero-cone chart

The zero-cone chart of a nonempty fan is the dense torus. Injectivity of the pullback
on characters implies dominance of the induced toric morphism.
-/

public section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

namespace TauCeti.Toric

/-- A coefficient-one monomial on the zero-cone chart is a unit. -/
theorem isUnit_single_bot {R N V : Type*} [CommSemiring R] [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) (m : dualSemigroup hi ⊥) :
    IsUnit (single m (1 : R)) := by
  refine IsUnit.of_mul_eq_one (single ⟨-(m : N →+ ℤ), by simp⟩ 1) ?_
  rw [single_mul_single, mul_one]
  change single _ (1 : R) = single 0 (1 : R)
  exact congrArg (fun a ↦ single a (1 : R)) (Subtype.ext (add_neg_cancel (m : N →+ ℤ)))

universe u

variable (R : Type u) [CommRing R]
  {N N' : Type u} {V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'}
  {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'}

/-- The zero-cone chart is schematically dense over any coefficient ring: on each
affine chart restriction is induced by the inclusion of its monomial exponents. -/
instance Fan.isSchemeTheoreticallyDominant_affineChartι_bot (Φ : Fan i)
    (hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones) :
    IsSchemeTheoreticallyDominant (Φ.affineChartι R ⟨⊥, hbot⟩) := by
  rw [isSchemeTheoreticallyDominant_iff, eq_bot_iff, ← Scheme.Hom.ker_eq_bot_of_isIso (𝟙 _)]
  refine (Scheme.Hom.le_ker_iff_of_openCover _ _ (Φ.affineChartOpenCover R)).2 fun j ↦ ?_
  let σ : Φ.cones := j
  let hface := (Φ.isToricCone σ.property).salient.bot_isFaceOf
  -- The open cover source is definitionally the affine chart after identifying its cone index.
  change _ ≤ (Φ.affineChartι R σ ≫ 𝟙 _).ker
  rw [Category.comp_id, ← Φ.faceAffineChartMap_comp_affineChartι R
    (τ := ⟨⊥, hbot⟩) (σ := σ) hface,
    Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant]

instance (Φ : Fan i) [Nonempty Φ.cones] : QuasiCompact (Φ.zeroConeChartι R) := by
  rw [Φ.zeroConeChartι_def R (Φ.bot_mem (Nonempty.some (α := Φ.cones) inferInstance).property)]
  infer_instance

instance (Φ : Fan i) [Nonempty Φ.cones] : IsSchemeTheoreticallyDominant (Φ.zeroConeChartι R) := by
  rw [Φ.zeroConeChartι_def R (Φ.bot_mem (Nonempty.some (α := Φ.cones) inferInstance).property)]
  infer_instance

/-- A morphism from a nonempty fan is dominant if pullback is injective on the character
lattice of the target. -/
theorem FanHom.isDominant_finiteFanSchemeHom_of_injective_dualMap {Φ : Fan i} {Ψ : Fan i'}
    (f : FanHom Φ Ψ) (hΦ : Nonempty Φ.cones)
    (hf : Function.Injective fun m : N' →+ ℤ ↦ m.comp f.latticeMap) :
    IsDominant (f.finiteFanSchemeHom R) := by
  let : Nonempty Φ.cones := hΦ
  let : Nonempty Ψ.cones := ⟨⟨_, f.leastCone_mem hΦ.some.property⟩⟩
  let hmaps := f.realMap.mapsTo_bot_pointedCone
  have hchart : IsSchemeTheoreticallyDominant
      (affineChartMap R Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hmaps) := by
    apply isSchemeTheoreticallyDominant_affineChartMap
    intro _ _ hm
    refine Subtype.ext (hf ?_)
    simpa only [coe_dualSemigroupMap] using congrArg Subtype.val hm
  have : IsDominant (Φ.zeroConeChartι R ≫ f.finiteFanSchemeHom R) := by
    rw [f.zeroConeChartι_comp_finiteFanSchemeHom R]
    infer_instance
  exact IsDominant.of_comp (Φ.zeroConeChartι R) _

end TauCeti.Toric
