/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import QPainleve.AlgebraicGeometry.Scheme.CharacterTwist
public import QPainleve.Geometry.Toric.BaseChange.FunctionField

import QPainleve.AlgebraicGeometry.Scheme.FunctionField

/-!
# Torus translations over a coefficient ring

A unit-valued character twists the monomials of every affine cone chart.
The twists commute with face localization and glue to an automorphism of the fan scheme.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra Multiplicative

universe u

namespace TauCeti.Toric

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

local notation "Chars" => (Multiplicative (N →+ ℤ) →* Rˣ)

local notation "coneTwist[" L "," χ "," σ "]" => AddMonoidAlgebra.charTwist
  (MonoidHom.comp χ (AddMonoidHom.toMultiplicative
    (AddSubmonoid.subtype (dualSemigroup L σ))))

namespace IsIntegralLattice

variable (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)

/-- Translation on the affine chart of a cone, given by twisting its monomials. -/
def affineChartTranslationIso (χ : Chars) : affineChart R hi σ ≅ affineChart R hi σ :=
  Scheme.Spec.mapIso (coneTwist[hi, χ, σ]).toRingEquiv.toCommRingCatIso.op

/-- On each cone chart translation is the spectrum map of the character twist. -/
theorem affineChartTranslationIso_hom (χ : Chars) :
    (hi.affineChartTranslationIso R σ χ).hom =
      Spec.map (CommRingCat.ofHom (coneTwist[hi, χ, σ]).toAlgHom.toRingHom) := by
  rfl

@[simp]
theorem affineChartTranslationIso_one :
    hi.affineChartTranslationIso R σ 1 = Iso.refl (affineChart R hi σ) := by
  apply Iso.ext
  simpa only [affineChartTranslationIso, AddMonoidAlgebra.charTwist_one, MonoidHom.one_comp,
    Scheme.Spec.mapIso_hom] using! Spec.map_id (CommRingCat.of (affineChartRing R hi σ))

/-- Composing translations on a cone chart multiplies their characters. -/
theorem affineChartTranslationIso_trans (χ ψ : Chars) :
    hi.affineChartTranslationIso R σ χ ≪≫ hi.affineChartTranslationIso R σ ψ =
      hi.affineChartTranslationIso R σ (χ * ψ) := by
  apply Iso.ext
  rw [Iso.trans_hom, affineChartTranslationIso_hom, affineChartTranslationIso_hom,
    affineChartTranslationIso_hom, specMap_charTwist_comp]

/-- The inverse translation on a cone chart uses the inverse character. -/
@[simp]
theorem affineChartTranslationIso_symm (χ : Chars) :
    (hi.affineChartTranslationIso R σ χ).symm = hi.affineChartTranslationIso R σ χ⁻¹ := by
  apply Iso.ext
  rw [Iso.symm_hom, affineChartTranslationIso_hom]
  change Spec.map (CommRingCat.ofHom (coneTwist[hi, χ, σ]).symm.toAlgHom.toRingHom) = _
  rw [charTwist_symm, ← MonoidHom.inv_comp]

instance isOver_affineChartTranslationIso_hom (χ : Chars) :
    (hi.affineChartTranslationIso R σ χ).hom.IsOver (Spec (.of R)) := by
  rw [affineChartTranslationIso_hom]
  infer_instance

/-- Face inclusions commute with translation by any common character. -/
@[reassoc]
theorem faceAffineChartMap_comp_affineChartTranslationIso_hom (χ : Chars)
    {τ σ : PointedCone ℝ V}
    (h : τ.IsFaceOf σ) :
    faceAffineChartMap R hi h ≫ (hi.affineChartTranslationIso R σ χ).hom =
      (hi.affineChartTranslationIso R τ χ).hom ≫ faceAffineChartMap R hi h := by
  rw [affineChartTranslationIso_hom, affineChartTranslationIso_hom, faceAffineChartMap_def,
    ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  change ((faceAffineChartRingMap R hi h).comp
      (coneTwist[hi, χ, σ]).toAlgHom).toRingHom =
    ((coneTwist[hi, χ, τ]).toAlgHom.comp (faceAffineChartRingMap R hi h)).toRingHom
  apply congrArg AlgHom.toRingHom
  have hmap : faceAffineChartRingMap R hi h =
      mapDomainAlgHom R R (AddSubmonoid.inclusion (dualSemigroup_anti hi h.le)) :=
    AlgHom.toRingHom_injective (faceAffineChartRingMap_toRingHom R hi h)
  rw [hmap, charTwist_toAlgHom, charTwist_toAlgHom]
  exact AddMonoidAlgebra.mapDomainAlgHom_comp_charTwistAlgHom
    (AddSubmonoid.inclusion (dualSemigroup_anti hi h.le))
    ((Units.coeHom R).comp (χ.comp (dualSemigroup hi τ).subtype.toMultiplicative))

/-- The scheme automorphism of the marked torus distinguishes translating
characters over arbitrary rings, including nilpotent thickenings. -/
theorem affineChartTranslationIso_bot_injective :
    Function.Injective (hi.affineChartTranslationIso R ⊥) := by
  intro χ ψ h
  have hh := congrArg Iso.hom h
  rw [affineChartTranslationIso_hom, affineChartTranslationIso_hom] at hh
  have he := AddMonoidAlgebra.specMap_charTwist_injective hh
  apply MonoidHom.ext
  intro m
  exact DFunLike.congr_fun he (ofAdd (⟨m.toAdd, by simp⟩ : dualSemigroup hi ⊥))

open scoped AlgebraMonoidAlgebra in
/-- Translation on a cone chart commutes with extension of the coefficient ring. -/
@[reassoc]
theorem affineChartTranslationIso_hom_comp_algebraMap (S : Type u) [CommRing S] [Algebra R S]
    (χ : Chars) :
    (hi.affineChartTranslationIso S σ ((Units.map (algebraMap R S).toMonoidHom).comp χ)).hom ≫
        Spec.algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ) =
      Spec.algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ) ≫
        (hi.affineChartTranslationIso R σ χ).hom := by
  rw [affineChartTranslationIso_hom, affineChartTranslationIso_hom, Spec.algebraMap,
    ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro m
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    AddMonoidAlgebra.algebraMap_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    coeff_mapRingHom]
  simp [AlgEquiv.coe_toAlgHom]

end IsIntegralLattice

namespace Fan

variable (Φ : Fan i)

local notation "twist[" χ "," σ "]" => coneTwist[Φ.lattice, χ, Subtype.val σ]

private theorem chartTranslate_compatible (χ : Chars) {τ σ : Φ.cones} (h : τ ≤ σ) :
    faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property h) ≫
        ((Φ.lattice.affineChartTranslationIso R σ.val χ).hom ≫ Φ.affineChartι R σ) =
      (Φ.lattice.affineChartTranslationIso R τ.val χ).hom ≫ Φ.affineChartι R τ := by
  let hf := Φ.isFaceOf_of_le σ.property τ.property h
  rw [← Category.assoc,
    Φ.lattice.faceAffineChartMap_comp_affineChartTranslationIso_hom R χ hf,
    Category.assoc, Φ.faceAffineChartMap_comp_affineChartι R hf]

private def translateBy (χ : Chars) : Φ.finiteFanScheme R ⟶ Φ.finiteFanScheme R :=
  Φ.finiteFanSchemeDesc R
    (fun σ ↦ (Φ.lattice.affineChartTranslationIso R σ.val χ).hom ≫ Φ.affineChartι R σ)
    (Φ.chartTranslate_compatible R χ)

private theorem affineChartι_comp_translateBy (χ : Chars) (σ : Φ.cones) :
    Φ.affineChartι R σ ≫ Φ.translateBy R χ =
      (Φ.lattice.affineChartTranslationIso R σ.val χ).hom ≫ Φ.affineChartι R σ :=
  Φ.affineChartι_finiteFanSchemeDesc R _ (Φ.chartTranslate_compatible R χ) σ

private theorem translateBy_one : Φ.translateBy R (1 : Chars) = 𝟙 (Φ.finiteFanScheme R) := by
  apply Φ.finiteFanScheme_hom_ext R
  intro σ
  rw [affineChartι_comp_translateBy, Category.comp_id]
  rw [IsIntegralLattice.affineChartTranslationIso_one, Iso.refl_hom, Category.id_comp]

private theorem translateBy_comp (χ ψ : Chars) :
    Φ.translateBy R χ ≫ Φ.translateBy R ψ = Φ.translateBy R (χ * ψ) := by
  apply Φ.finiteFanScheme_hom_ext R
  intro σ
  rw [← Category.assoc, affineChartι_comp_translateBy, Category.assoc,
    affineChartι_comp_translateBy, ← Category.assoc, affineChartι_comp_translateBy,
    ← Iso.trans_hom, IsIntegralLattice.affineChartTranslationIso_trans]

/-- The translation automorphism defined by a character with values in coefficient units. -/
def torusTranslationIso (χ : Chars) : Φ.finiteFanScheme R ≅ Φ.finiteFanScheme R where
  hom := Φ.translateBy R χ
  inv := Φ.translateBy R χ⁻¹
  hom_inv_id := by rw [translateBy_comp, (mul_inv_cancel χ : χ * χ⁻¹ = 1), translateBy_one]
  inv_hom_id := by rw [translateBy_comp, (inv_mul_cancel χ : χ⁻¹ * χ = 1), translateBy_one]

/-- Translation is a morphism over the coefficient ring. -/
instance isOver_torusTranslationIso_hom (χ : Chars) :
    (Φ.torusTranslationIso R χ).hom.IsOver (Spec (.of R)) := by
  constructor
  change Φ.translateBy R χ ≫ (Φ.finiteFanScheme R ↘ Spec (.of R)) = _
  rw [finiteFanScheme_over]
  apply Φ.finiteFanScheme_hom_ext R
  intro σ
  rw [← Category.assoc, affineChartι_comp_translateBy, Category.assoc,
    affineChartι_finiteFanSchemeToSpec]
  exact HomIsOver.comp_over (S := Spec (.of R))
    (f := (Φ.lattice.affineChartTranslationIso R σ.val χ).hom)

/-- Translation restricts to the character twist on each cone chart. -/
@[reassoc]
theorem affineChartι_comp_torusTranslationIso_hom (χ : Chars) (σ : Φ.cones) :
    Φ.affineChartι R σ ≫ (Φ.torusTranslationIso R χ).hom =
      (Φ.lattice.affineChartTranslationIso R σ.val χ).hom ≫ Φ.affineChartι R σ :=
  Φ.affineChartι_comp_translateBy R χ σ

section Coefficients

variable (S : Type u) [CommRing S] [Algebra R S]

/-- After a coefficient ring change, the character obtained by mapping the
units translates the base-changed toric model. -/
@[reassoc]
theorem torusTranslationIso_hom_comp_finiteFanSchemeMap (χ : Chars) :
    (Φ.torusTranslationIso S ((Units.map (algebraMap R S).toMonoidHom).comp χ)).hom
        ≫ Φ.finiteFanSchemeMap R S =
      Φ.finiteFanSchemeMap R S ≫ (Φ.torusTranslationIso R χ).hom := by
  apply Φ.finiteFanScheme_hom_ext S
  intro σ
  rw [← Category.assoc, affineChartι_comp_torusTranslationIso_hom, Category.assoc,
    Φ.affineChartι_finiteFanSchemeMap R S]
  conv_rhs =>
    rw [← Category.assoc, Φ.affineChartι_finiteFanSchemeMap R S, Category.assoc,
      affineChartι_comp_torusTranslationIso_hom]
  rw [IsIntegralLattice.affineChartTranslationIso_hom_comp_algebraMap_assoc]

end Coefficients

/-- Translation preserves the points of each affine chart. -/
theorem preimage_range_affineChartι_torusTranslationIso (χ : Chars) (σ : Φ.cones) :
    (Φ.torusTranslationIso R χ).hom ⁻¹' Set.range (Φ.affineChartι R σ) =
      Set.range (Φ.affineChartι R σ) := by
  let t := (Φ.torusTranslationIso R χ).hom
  let j := Φ.affineChartι R σ
  let q := Φ.lattice.affineChartTranslationIso R σ.val χ
  have hcomp : j ≫ t = q.hom ≫ j := Φ.affineChartι_comp_torusTranslationIso_hom R χ σ
  have hrange : t '' Set.range j = Set.range j := by
    rw [← Set.range_comp, ← show ⇑(j ≫ t) = ⇑t ∘ ⇑j from funext (Scheme.Hom.comp_apply j t),
      hcomp, show ⇑(q.hom ≫ j) = ⇑j ∘ ⇑q.hom from funext (Scheme.Hom.comp_apply q.hom j)]
    exact q.hom.surjective.range_comp j
  exact (congrArg (Set.preimage t) hrange.symm).trans
    (t.injective.preimage_image (Set.range j))

/-- Translation by the identity character is the identity. -/
@[simp]
theorem torusTranslationIso_one :
    Φ.torusTranslationIso R (1 : Chars) = Iso.refl (Φ.finiteFanScheme R) :=
  Iso.ext (Φ.translateBy_one R)

/-- Composing translations multiplies the characters. -/
theorem torusTranslationIso_trans (χ ψ : Chars) :
    Φ.torusTranslationIso R χ ≪≫ Φ.torusTranslationIso R ψ =
      Φ.torusTranslationIso R (χ * ψ) :=
  Iso.ext (Φ.translateBy_comp R χ ψ)

/-- The inverse translation uses the inverse character. -/
@[simp]
theorem torusTranslationIso_symm (χ : Chars) :
    (Φ.torusTranslationIso R χ).symm = Φ.torusTranslationIso R χ⁻¹ :=
  Iso.ext rfl

/-- Translation on the toric model restricts to translation on its marking. -/
@[reassoc]
theorem zeroConeChartι_comp_torusTranslationIso_hom [Nonempty Φ.cones] (χ : Chars) :
    Φ.zeroConeChartι R ≫ (Φ.torusTranslationIso R χ).hom =
      (Φ.lattice.affineChartTranslationIso R ⊥ χ).hom ≫ Φ.zeroConeChartι R := by
  obtain ⟨σ⟩ := ‹Nonempty Φ.cones›
  rw [Φ.zeroConeChartι_def R (Φ.bot_mem σ.property)]
  exact Φ.affineChartι_comp_torusTranslationIso_hom R χ _

section FunctionField

variable [IsDomain R] [Nonempty Φ.cones]

/-- The pullback of a rational character is scaled by its value at the translating point. -/
theorem functionFieldMap_torusTranslationIso_character (χ : Chars)
    (m : N →+ ℤ) :
    (Φ.torusTranslationIso R χ).hom.functionFieldMap (Φ.functionFieldCharacter R (ofAdd m)) =
      algebraMap R (Φ.finiteFanScheme R).functionField (χ (ofAdd m) : R) *
        Φ.functionFieldCharacter R (ofAdd m) := by
  let hb := Φ.bot_mem (inferInstance : Nonempty Φ.cones).some.property
  let σ : Φ.cones := ⟨⊥, hb⟩
  let B := CommRingCat.of (affineChartRing R Φ.lattice (⊥ : PointedCone ℝ V))
  let j : Spec B ⟶ Φ.finiteFanScheme R := Φ.affineChartι R σ
  let b := CommRingCat.ofHom (twist[χ, σ]).toAlgHom.toRingHom
  let q := Spec.map b
  have : IsIso q := (Φ.lattice.affineChartTranslationIso R σ.val χ).isIso_hom
  let t := (Φ.torusTranslationIso R χ).hom
  have ht : j ≫ t = q ≫ j := Φ.affineChartι_comp_translateBy R χ σ
  have : j.IsOver (Spec (.of R)) := Φ.isOver_affineChartι R σ
  let : IsDominant j := isDominant_of_isOpenImmersion j
  let : Algebra B (Spec B).functionField := instAlgebraCarrierFunctionFieldSpec B
  let m' : dualSemigroup Φ.lattice (⊥ : PointedCone ℝ V) := ⟨m, by simp⟩
  let c : R := χ (ofAdd m)
  apply j.functionFieldMap.hom.injective
  change j.functionFieldMap (t.functionFieldMap (Φ.functionFieldCharacter R (ofAdd m))) =
    j.functionFieldMap (algebraMap R (Φ.finiteFanScheme R).functionField c *
      Φ.functionFieldCharacter R (ofAdd m))
  have hcomp : t.functionFieldMap ≫ j.functionFieldMap = j.functionFieldMap ≫ q.functionFieldMap :=
    (Scheme.Hom.functionFieldMap_comp j t).symm.trans
      ((Scheme.Hom.functionFieldMap_congr ht).trans (Scheme.Hom.functionFieldMap_comp q j))
  have hchar : j.functionFieldMap (Φ.functionFieldCharacter R (ofAdd m)) =
      algebraMap B (Spec B).functionField (single m' 1) :=
    by simpa only [j, Φ.zeroConeChartι_def R hb] using
      Φ.functionFieldMap_zeroConeChartι_character R m
  rw [← CommRingCat.comp_apply, hcomp, CommRingCat.comp_apply, map_mul,
    j.functionFieldMap_algebraMap R, hchar, TauCeti.functionFieldMap_specMap_algebraMap _ b.hom]
  have hbmono : b.hom (single m' (1 : R)) = single m' c := by
    change twist[χ, σ] (single m' 1) = _
    rw [AddMonoidAlgebra.charTwist_single, mul_one]
    rfl
  rw [hbmono]
  have hc : algebraMap R (Spec B).functionField c =
      algebraMap B (Spec B).functionField (algebraMap R B c) := by
    rw [Scheme.Spec.algebraMap_functionField_base, Scheme.ΓSpecIso_inv]
    rfl
  rw [hc, ← map_mul]
  change _ = algebraMap B (Spec B).functionField (single 0 c * single m' 1)
  rw [single_mul_single, zero_add, mul_one]

end FunctionField

end Fan

end TauCeti.Toric
