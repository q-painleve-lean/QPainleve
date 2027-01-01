/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.Translation
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Internal.Center

import TauCeti.Algebra.Algebra.Hom.Ker
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Translating toric boundary centers

Torus translation preserves the scheme-theoretic boundary and rescales the coordinate
of each binomial point by the value of its primitive character. The parameter of that point
therefore transforms by the inverse character value. This gives the ideal-sheaf
comparison used to transport ordered internal blowups, as in Gross, Hacking and Keel,
*Moduli of surfaces with an anti-canonical cycle*, Proposition 2.9.

The affine calculation uses the effect of `AddMonoidAlgebra.charTwist` on each monomial.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra Multiplicative
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

namespace Ray

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}
  (ρ : Φ.Ray) {m : N →+ ℤ}

local notation "Chars" => (Multiplicative (N →+ ℤ) →* kˣ)

private theorem binomialCenterEval_comp_charTwist (χ : Chars)
    (hdim : Module.finrank ℤ N = 2) (hm : m ρ.primitiveGenerator = 0)
    (hprim : Function.Surjective m) (c : kˣ) :
    (ρ.binomialCenterEval k hdim hm hprim c).comp (AddMonoidAlgebra.charTwist
      (χ.comp (dualSemigroup Φ.lattice ρ.toCone.val).subtype.toMultiplicative)).toAlgHom =
      ρ.binomialCenterEval k hdim hm hprim (c / χ (ofAdd m)) := by
  let R := affineChartRing k Φ.lattice ρ.toCone.val
  let e := ρ.binomialCenterEval k hdim hm hprim c
  let dst := ρ.binomialCenterEval k hdim hm hprim (c / χ (ofAdd m))
  let twist := AddMonoidAlgebra.charTwist
    (χ.comp (dualSemigroup Φ.lattice ρ.toCone.val).subtype.toMultiplicative)
  let src := e.comp twist.toAlgHom
  have hmon (a : dualSemigroup Φ.lattice ρ.toCone.val) :
      src (single a 1) = (χ (ofAdd a.val) : k) * e (single a 1) := by
    dsimp only [src, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, twist]
    rw [AddMonoidAlgebra.charTwist_single, ← AddMonoidAlgebra.smul_single', map_smul]
    rfl
  have hker : RingHom.ker (RingHomClass.toRingHom dst) ≤
      RingHom.ker (RingHomClass.toRingHom src) := by
    dsimp only [dst]
    rw [ρ.ker_binomialCenterEval k, sup_le_iff]
    constructor
    · apply (rayChartIdeal_le_iff _ _ _ _ _).mpr
      intro a ha
      have hle : rayChartIdeal Φ.lattice (Φ.isToricCone ρ.toCone.property)
          k (Ray.toToricRay Φ ρ ρ.toCone le_rfl) ≤
            RingHom.ker (RingHomClass.toRingHom e) := by
        dsimp only [e]
        rw [ρ.ker_binomialCenterEval k]
        exact le_sup_left
      have hz := RingHom.mem_ker.mp ((rayChartIdeal_le_iff _ _ _ _ _).mp hle a ha)
      exact RingHom.mem_ker.mpr ((hmon a).trans (by rw [← RingHom.coe_coe e, hz, mul_zero]))
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      apply RingHom.mem_ker.mpr
      rw [RingHom.coe_coe, map_add, map_one, map_mul, src.commutes, hmon, ρ.coe_chartCharacter]
      rw [ρ.binomialCenterEval_character]
      have hprod : (c / χ (ofAdd m)) * (χ (ofAdd m) * c⁻¹) = 1 := by
        rw [← mul_assoc, div_mul_cancel, mul_inv_cancel]
      rw [Algebra.algebraMap_self_apply, mul_neg, mul_neg, ← Units.val_mul, ← Units.val_mul,
        hprod, Units.val_one, add_neg_cancel]
  -- Both kernels are maximal, and a homomorphism to the base field is determined by its kernel.
  have hmax : (RingHom.ker (RingHomClass.toRingHom dst)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨algebraMap k _ a, dst.commutes a⟩
  exact (AlgHom.ker_injective_of_surjective Function.surjective_id
    (hmax.eq_of_le (RingHom.ker_ne_top _) hker)).symm

/-- Translation on the fan scheme carries the binomial point with parameter `c` to the
point with parameter `c / χ(m)`. -/
@[reassoc]
theorem binomialCenter_comp_torusTranslation_hom (χ : Chars)
    (hdim : Module.finrank ℤ N = 2) (hm : m ρ.primitiveGenerator = 0)
    (hprim : Function.Surjective m) (c : kˣ) :
    ρ.binomialCenter k hdim hm hprim c ≫ (Φ.torusTranslationIso k χ).hom =
      ρ.binomialCenter k hdim hm hprim (c / χ (ofAdd m)) := by
  have heq := ρ.binomialCenterEval_comp_charTwist k χ hdim hm hprim c
  rw [binomialCenter_def, Category.assoc, Φ.affineChartι_comp_torusTranslationIso_hom k,
    IsIntegralLattice.affineChartTranslationIso_hom,
    ← Category.assoc, ← Spec.map_comp, ρ.binomialCenter_def]
  congr 2
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom heq)

/-- The actual boundary ideal of an internal center pulls back along translation to the
center with the original parameter. -/
theorem comap_internalCenter_boundaryTranslation_hom (b : Module.Basis (Fin 2) ℤ N)
    (χ : Chars) (c : kˣ) :
    (ρ.internalCenter k b
      (c / χ (ofAdd (b.detDualEquiv ρ.primitiveGenerator).toAddMonoidHom))).val.comap
        (boundaryTranslation k (Φ := Φ) χ).hom = (ρ.internalCenter k b c).val := by
  let hdim := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)
  let m := (b.detDualEquiv ρ.primitiveGenerator).toAddMonoidHom
  have hm : m ρ.primitiveGenerator = 0 := b.detDualEquiv_self _
  let hprim := ρ.surjective_detCharacter b
  let d := c / χ (ofAdd (b.detDualEquiv ρ.primitiveGenerator).toAddMonoidHom)
  have h : ρ.binomialCenterOnBoundary k hdim hm hprim c ≫ (boundaryTranslation k χ).hom =
      ρ.binomialCenterOnBoundary k hdim hm hprim d := by
    apply (cancel_mono (Φ.boundaryIdealSheaf k).subschemeι).mp
    rw [Category.assoc, boundaryTranslation_hom_subschemeι, ← Category.assoc,
      ρ.binomialCenterOnBoundary_comp_subschemeι k hdim hm hprim c,
      ρ.binomialCenterOnBoundary_comp_subschemeι k hdim hm hprim d]
    exact ρ.binomialCenter_comp_torusTranslation_hom k χ hdim hm hprim c
  rw [internalCenter_val, internalCenter_val]
  exact (congrArg (fun f ↦ f.ker.comap (boundaryTranslation k χ).hom) h).symm.trans
    (Scheme.Hom.comap_ker_comp_of_isClosedImmersion _ _)

end Ray

end TauCeti.Toric.Fan
