/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.FunctionField
public import QPainleve.AlgebraicGeometry.OrderOfVanishing.Base
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Integral
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.FiniteType
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.FieldFibres

import QPainleve.AlgebraicGeometry.Scheme.FunctionField
import QPainleve.AlgebraicGeometry.Scheme.Factorial
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Basic
import QPainleve.Geometry.Toric.Algebraic.RegularChart
import QPainleve.LinearAlgebra.Determinant.Dual.Basic
import TauCeti.Algebra.Group.UniqueProds.Submonoid
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.Module.Torsion.Hom
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.AlgebraicGeometry.Scheme.Regular

/-!
# Rational characters of toric schemes over a domain

The dense zero-cone chart identifies the function field of a nonempty toric fan scheme
with that of its torus. Monomials on the torus give rational characters on the fan scheme.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)
open TauCeti.AlgebraicGeometry.Scheme
  (exists_unit_germToFunctionField_eq_of_ord_eq_zero_of_isIntegrallyClosed)

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] [IsDomain R]
  {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i)

variable [hΦ : Nonempty Φ.cones]

local notation "torusChart" => Φ.zeroConeChartι R
local notation "B" => (CommRingCat.of (affineChartRing R Φ.lattice (⊥ : PointedCone ℝ V)))

/-- The coefficient domain embeds into the function field of a nonempty toric fan. -/
theorem algebraMap_finiteFanScheme_functionField_injective :
    Function.Injective (algebraMap R (Φ.finiteFanScheme R).functionField) := by
  let j : Spec B ⟶ Φ.finiteFanScheme R := torusChart
  intro a b hab
  have h := congrArg j.functionFieldMap hab
  rw [j.functionFieldMap_algebraMap R, j.functionFieldMap_algebraMap R,
    Scheme.Spec.algebraMap_functionField_base, Scheme.Spec.algebraMap_functionField_base] at h
  exact FaithfulSMul.algebraMap_injective R B
    ((Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv.injective
      ((Spec B).germToFunctionField_injective ⊤ h))

private def zeroChartExponent : (N →+ ℤ) →+ dualSemigroup Φ.lattice (⊥ : PointedCone ℝ V) where
  toFun m := ⟨m, by simp⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- On the torus, the rational character is the monomial of the corresponding exponent. -/
@[simp]
theorem functionFieldMap_zeroConeChartι_character (m : N →+ ℤ) :
    letI : Algebra B (Spec B).functionField := instAlgebraCarrierFunctionFieldSpec B
    (Φ.zeroConeChartι R).functionFieldMap (Φ.functionFieldCharacter R (ofAdd m)) =
      algebraMap B (Spec B).functionField (AddMonoidAlgebra.single
        ⟨m, by simp⟩ 1) := by
  have hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones := Φ.bot_mem hΦ.some.property
  rw [Scheme.Hom.functionFieldMap_congr (Φ.zeroConeChartι_def R hbot)]
  simpa only [denseTorusDualEquiv_symm_apply] using
    Φ.functionFieldMap_affineChartι_bot_functionFieldCharacter R hbot m

/-- A binomial with constant term one and a nontrivial character is nonzero. -/
theorem one_add_mul_functionFieldCharacter_ne_zero (c : R) {m : N →+ ℤ} (hm : m ≠ 0) :
    1 + algebraMap R (Φ.finiteFanScheme R).functionField c *
      Φ.functionFieldCharacter R (ofAdd m) ≠ 0 := by
  let j : Spec B ⟶ Φ.finiteFanScheme R := torusChart
  let : Algebra B (Spec B).functionField := instAlgebraCarrierFunctionFieldSpec B
  let g := ((Scheme.ΓSpecIso B).inv ≫ (Spec B).germToFunctionField ⊤).hom
  let a : dualSemigroup Φ.lattice (⊥ : PointedCone ℝ V) := ⟨m, by simp⟩
  have ha : a ≠ 0 := fun h ↦ hm (congrArg Subtype.val h)
  have hbase : algebraMap R (Spec B).functionField c = g (algebraMap R B c) := by
    rw [Scheme.Spec.algebraMap_functionField_base]
  have hchar : j.functionFieldMap (Φ.functionFieldCharacter R (ofAdd m)) =
      g (AddMonoidAlgebra.single a 1) :=
    Φ.functionFieldMap_zeroConeChartι_character R m
  intro h
  have he := congrArg j.functionFieldMap h
  rw [map_add, map_one, map_mul, j.functionFieldMap_algebraMap R, hchar, hbase,
    map_zero, ← map_mul, ← map_one g, ← map_add, ← map_zero g] at he
  have hg : Function.Injective g :=
    ((Spec B).germToFunctionField_injective ⊤).comp
      (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv.injective
  have hz := hg he
  have hc := congrArg (fun f : affineChartRing R Φ.lattice ⊥ ↦ f.coeff 0) hz
  change (1 + AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single a 1).coeff 0 = 0 at hc
  simp [AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_mul_single, ha] at hc

/-- Swapping the basis vectors inverts the determinant character. -/
theorem functionFieldCharacter_detDualEquiv_reindex_swap
    (b : Module.Basis (Fin 2) ℤ N) (v : N) :
    Φ.functionFieldCharacter R
        (ofAdd ((b.reindex (Equiv.swap 0 1)).detDualEquiv v).toAddMonoidHom) =
      (Φ.functionFieldCharacter R (ofAdd (b.detDualEquiv v).toAddMonoidHom))⁻¹ := by
  have h : ((b.reindex (Equiv.swap 0 1)).detDualEquiv v).toAddMonoidHom =
      -(b.detDualEquiv v).toAddMonoidHom := by
    ext x
    simp
  rw [h, ofAdd_neg, map_inv]

/-- An algebra homomorphism out of the toric function field is determined by its values
on the lattice characters. -/
theorem functionFieldCharacter_algHom_ext {K : Type*} [Semiring K] [Algebra R K]
    {f g : (Φ.finiteFanScheme R).functionField →ₐ[R] K}
    (h : ∀ m, f (Φ.functionFieldCharacter R m) = g (Φ.functionFieldCharacter R m)) :
    f = g := by
  let j : Spec B ⟶ Φ.finiteFanScheme R := torusChart
  let e := AlgEquiv.ofBijective (j.functionFieldAlgHom R) (by
    have he : ⇑(j.functionFieldAlgHom R) =
        ⇑(asIso j.functionFieldMap).commRingCatIsoToRingEquiv := by
      funext x
      rw [Scheme.Hom.functionFieldAlgHom_apply]
      rfl
    rw [he]
    exact (asIso j.functionFieldMap).commRingCatIsoToRingEquiv.bijective)
  let : Algebra B (Spec B).functionField := instAlgebraCarrierFunctionFieldSpec B
  have hgerm (r : B) : algebraMap B (Spec B).functionField r =
      ((Scheme.ΓSpecIso B).inv ≫ (Spec B).germToFunctionField ⊤) r := by
    rw [Scheme.ΓSpecIso_inv]
    rfl
  let : IsScalarTower R B (Spec B).functionField := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [hgerm, Scheme.Spec.algebraMap_functionField_base]
  let f' := f.comp e.symm.toAlgHom
  let g' := g.comp e.symm.toAlgHom
  have he : f' = g' := by
    let a := Algebra.algHom R B (Spec B).functionField
    have : IsFractionRing B (Spec B).functionField := functionField_isFractionRing_of_affine B
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (nonZeroDivisors B)
    suffices hcomp : f'.comp a = g'.comp a from congrArg AlgHom.toRingHom hcomp
    apply AddMonoidAlgebra.algHom_ext
    · intro m
      have hm : e.symm (algebraMap B (Spec B).functionField (AddMonoidAlgebra.single m 1)) =
          Φ.functionFieldCharacter R (ofAdd m.val) := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        simpa only [e, AlgEquiv.ofBijective_apply, Scheme.Hom.functionFieldAlgHom_apply, j] using
          (Φ.functionFieldMap_zeroConeChartι_character R m.val).symm
      exact (congrArg f hm).trans ((h _).trans (congrArg g hm).symm)
    · exact Subsingleton.elim _ _
  apply AlgHom.ext
  intro x
  simpa only [f', g', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
    congrArg (fun a : (Spec B).functionField →ₐ[R] K ↦ a (e x)) he

end TauCeti.Toric.Fan

namespace TauCeti.Toric.FanHom

universe u

variable (R : Type u) [CommRing R] [IsDomain R]
  {N N' : Type u} {V V' : Type*} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'}
  [Nonempty Φ.cones] [Nonempty Ψ.cones]

/-- A dominant toric morphism pulls back rational characters by its lattice map. -/
@[simp]
theorem functionFieldMap_finiteFanSchemeHom_character (f : FanHom Φ Ψ)
    [IsDominant (f.finiteFanSchemeHom R)] (m : N' →+ ℤ) :
    (f.finiteFanSchemeHom R).functionFieldMap (Ψ.functionFieldCharacter R (ofAdd m)) =
      Φ.functionFieldCharacter R (ofAdd (m.comp f.latticeMap)) := by
  let hσ := Φ.bot_mem (inferInstance : Nonempty Φ.cones).some.property
  let hτ := Ψ.bot_mem (inferInstance : Nonempty Ψ.cones).some.property
  let σ : Φ.cones := ⟨⊥, hσ⟩
  let τ : Ψ.cones := ⟨⊥, hτ⟩
  let hmaps : Set.MapsTo f.realMap (σ.val : Set V) (τ.val : Set V') := by
    simp [σ, τ, Set.MapsTo]
  let d := dualSemigroupMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hmaps
  let a := CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom R R d).toRingHom
  have hcomp : Φ.zeroConeChartι R ≫ f.finiteFanSchemeHom R =
      Spec.map a ≫ Ψ.zeroConeChartι R := by
    rw [Φ.zeroConeChartι_def R hσ, Ψ.zeroConeChartι_def R hτ,
      f.affineChartι_comp_finiteFanSchemeHom R σ τ hmaps, affineChartMap_def]
  have : IsDominant (Spec.map a) := by
    have : IsDominant (Spec.map a ≫ Ψ.zeroConeChartι R) := hcomp ▸ inferInstanceAs
      (IsDominant (Φ.zeroConeChartι R ≫ f.finiteFanSchemeHom R))
    exact IsDominant.of_comp_of_isOpenImmersion (Spec.map a) (Ψ.zeroConeChartι R)
  apply (Φ.zeroConeChartι R).functionFieldMap.hom.injective
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
    Scheme.Hom.functionFieldMap_congr hcomp, Scheme.Hom.functionFieldMap_comp,
    CommRingCat.comp_apply, Ψ.functionFieldMap_zeroConeChartι_character R m,
    Φ.functionFieldMap_zeroConeChartι_character R (m.comp f.latticeMap),
    TauCeti.functionFieldMap_specMap_algebraMap]
  congr 1
  simp only [AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
  exact congrArg (fun t ↦ AddMonoidAlgebra.single t (1 : R))
    (Subtype.ext (coe_dualSemigroupMap Φ.lattice Ψ.lattice _ _ _ hmaps _))

end TauCeti.Toric.FanHom
