/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Map
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Basic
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

/-- Injectivity on dual semigroups makes an affine chart morphism schematically dominant. -/
theorem isSchemeTheoreticallyDominant_affineChartMap
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i')
    (f : N →+ N') (g : V →ₗ[ℝ] V') (hfg : ∀ n, g (i n) = i' (f n))
    (hmaps : Set.MapsTo g σ τ) (hf : Function.Injective (dualSemigroupMap hi hi' f g hfg hmaps)) :
    IsSchemeTheoreticallyDominant (affineChartMap R hi hi' f g hfg hmaps) := by
  rw [affineChartMap_def, isSchemeTheoreticallyDominant_SpecMap_iff]
  exact mapDomain_injective hf

/-- The map of affine toric charts induced by a face inclusion is schematically dominant. -/
instance isSchemeTheoreticallyDominant_faceAffineChartMap (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (h : σ.IsFaceOf τ) :
    IsSchemeTheoreticallyDominant (faceAffineChartMap R hi h) := by
  rw [faceAffineChartMap_eq_affineChartMap]
  refine isSchemeTheoreticallyDominant_affineChartMap R hi hi _ _ _ _ fun _ _ hm ↦ Subtype.ext ?_
  simpa using congrArg Subtype.val hm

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

/-- The dense open immersion of the zero-cone chart into a nonempty fan scheme. -/
noncomputable def Fan.zeroConeChartι (Φ : Fan i) [Nonempty Φ.cones] :
    affineChart R Φ.lattice (⊥ : PointedCone ℝ V) ⟶ Φ.finiteFanScheme R :=
  Φ.affineChartι R ⟨⊥, Φ.bot_mem (Nonempty.some (α := Φ.cones) inferInstance).property⟩

theorem Fan.zeroConeChartι_def (Φ : Fan i) [Nonempty Φ.cones]
    (hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones) :
    Φ.zeroConeChartι R = Φ.affineChartι R ⟨⊥, hbot⟩ := by
  unfold Fan.zeroConeChartι
  rfl

/-- The zero-cone face map followed by an affine chart inclusion is the dense torus inclusion. -/
@[reassoc (attr := simp)]
theorem Fan.faceAffineChartMap_bot_comp_affineChartι (Φ : Fan i) [Nonempty Φ.cones] (σ : Φ.cones) :
    faceAffineChartMap R Φ.lattice (Φ.isToricCone σ.property).salient.bot_isFaceOf ≫
      Φ.affineChartι R σ = Φ.zeroConeChartι R := by
  rw [Φ.zeroConeChartι_def R (Φ.bot_mem σ.property)]
  exact Φ.faceAffineChartMap_comp_affineChartι R (τ := ⟨⊥, Φ.bot_mem σ.property⟩) _

instance (Φ : Fan i) [Nonempty Φ.cones] : IsOpenImmersion (Φ.zeroConeChartι R) := by
  unfold Fan.zeroConeChartι
  infer_instance

instance (Φ : Fan i) [Nonempty Φ.cones] : QuasiCompact (Φ.zeroConeChartι R) := by
  unfold Fan.zeroConeChartι
  infer_instance

instance (Φ : Fan i) [Nonempty Φ.cones] : IsSchemeTheoreticallyDominant (Φ.zeroConeChartι R) := by
  unfold Fan.zeroConeChartι
  infer_instance

/-- On the dense torus the fan structure map is the structure map of its monoid algebra. -/
@[reassoc (attr := simp)]
theorem Fan.zeroConeChartι_finiteFanSchemeToSpec (Φ : Fan i) [Nonempty Φ.cones] :
    Φ.zeroConeChartι R ≫ Φ.finiteFanSchemeToSpec R =
      Spec.algebraMap R (affineChartRing R Φ.lattice (⊥ : PointedCone ℝ V)) :=
  Φ.affineChartι_finiteFanSchemeToSpec R _

instance (Φ : Fan i) [Nonempty Φ.cones] : (Φ.zeroConeChartι R).IsOver (Spec (.of R)) := by
  rw [Φ.zeroConeChartι_def R (Φ.bot_mem (Nonempty.some (α := Φ.cones) inferInstance).property)]
  infer_instance

/-- A morphism from a nonempty fan is dominant if pullback is injective on the character
lattice of the target. -/
theorem FanHom.isDominant_finiteFanSchemeHom_of_injective_dualMap {Φ : Fan i} {Ψ : Fan i'}
    (f : FanHom Φ Ψ) (hΦ : Nonempty Φ.cones)
    (hf : Function.Injective fun m : N' →+ ℤ ↦ m.comp f.latticeMap) :
    IsDominant (f.finiteFanSchemeHom R) := by
  have hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones := Φ.bot_mem hΦ.some.property
  have hbot' : (⊥ : PointedCone ℝ V') ∈ Ψ.cones :=
    Ψ.bot_mem (f.leastCone_mem hΦ.some.property)
  have hmaps : Set.MapsTo f.realMap ((⊥ : PointedCone ℝ V) : Set V)
      ((⊥ : PointedCone ℝ V') : Set V') := by simp [Set.MapsTo]
  have hchart : IsSchemeTheoreticallyDominant
      (affineChartMap R Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hmaps) := by
    apply isSchemeTheoreticallyDominant_affineChartMap
    intro _ _ hm
    refine Subtype.ext (hf ?_)
    simpa only [coe_dualSemigroupMap] using congrArg Subtype.val hm
  have : IsDominant (Φ.affineChartι R ⟨⊥, hbot⟩ ≫ f.finiteFanSchemeHom R) := by
    rw [affineChartι_comp_finiteFanSchemeHom R f ⟨⊥, hbot⟩ ⟨⊥, hbot'⟩ hmaps]
    infer_instance
  exact IsDominant.of_comp (Φ.affineChartι R ⟨⊥, hbot⟩) _

end TauCeti.Toric
