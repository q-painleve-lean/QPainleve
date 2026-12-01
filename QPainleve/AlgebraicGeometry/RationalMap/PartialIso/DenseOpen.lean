/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.RationalMap.PartialIso
import QPainleve.AlgebraicGeometry.RationalMap.Composition.Basic
import QPainleve.AlgebraicGeometry.RationalMap.Restriction

/-!
# Birational comparison through a common dense open

Two dominant open immersions of a scheme identify the corresponding dense opens in their
targets. For irreducible schemes this comparison determines their rational maps.
-/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.PartialIso

universe u

variable {U X Y Z S : Scheme.{u}}
  (f : U ⟶ X) (g : U ⟶ Y)
  [IsOpenImmersion f] [IsDominant f] [IsOpenImmersion g] [IsDominant g]

/-- Two dominant open immersions from the same scheme identify their images.
The source and target reduce to the open images so the comparison morphisms can be composed
with the identifications of those images. -/
abbrev ofDenseOpenImmersions : X.PartialIso Y where
  source := f.opensRange
  dense_source := f.denseRange
  target := g.opensRange
  dense_target := g.denseRange
  iso := f.isoOpensRange.symm ≪≫ g.isoOpensRange

/-- The source is the image of the first immersion. -/
@[simp]
theorem ofDenseOpenImmersions_source :
    (ofDenseOpenImmersions f g).source = f.opensRange := (rfl)

/-- The target is the image of the second immersion. -/
@[simp]
theorem ofDenseOpenImmersions_target :
    (ofDenseOpenImmersions f g).target = g.opensRange := (rfl)

/-- The comparison isomorphism factors through the common open. -/
@[simp]
theorem ofDenseOpenImmersions_iso_hom :
    (ofDenseOpenImmersions f g).iso.hom = f.isoOpensRange.inv ≫ g.isoOpensRange.hom := rfl

/-- On the common open the forward partial map is the second immersion. -/
@[reassoc]
theorem ofDenseOpenImmersions_toPartialMap_hom :
    f.isoOpensRange.hom ≫ (ofDenseOpenImmersions f g).toPartialMap.hom = g := by
  simp only [ofDenseOpenImmersions, Scheme.PartialIso.toPartialMap_hom, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.isoOpensRange_hom_ι]

/-- Reversing the comparison exchanges the immersions. -/
@[simp]
theorem ofDenseOpenImmersions_symm :
    (ofDenseOpenImmersions f g).symm = ofDenseOpenImmersions g f := by
  apply Scheme.PartialIso.ext _ _ rfl rfl
  simp only [Scheme.isoOfEq_rfl, Iso.refl_trans, Iso.trans_refl]

/-- The comparison preserves the maps to a base when they agree on the common open. -/
theorem ofDenseOpenImmersions_isOver {sX : X ⟶ S} {sY : Y ⟶ S}
    (h : f ≫ sX = g ≫ sY) : (ofDenseOpenImmersions f g).IsOver sX sY := by
  apply (cancel_epi f.isoOpensRange.hom).mp
  change f.isoOpensRange.hom ≫ (ofDenseOpenImmersions f g).toPartialMap.hom ≫ sY =
    f.isoOpensRange.hom ≫ f.opensRange.ι ≫ sX
  exact (ofDenseOpenImmersions_toPartialMap_hom_assoc f g sY).trans
    (h.symm.trans (f.isoOpensRange_hom_ι_assoc sX).symm)

/-- Comparing an immersion with itself gives the identity rational map. -/
@[simp]
theorem ofDenseOpenImmersions_toRationalMap_self :
    (ofDenseOpenImmersions f f).toRationalMap = Scheme.RationalMap.id X := by
  let p := (ofDenseOpenImmersions f f).toPartialMap
  let q := Scheme.PartialMap.id X
  have hp : p = q.restrict f.opensRange f.denseRange le_top := by
    refine Scheme.PartialMap.ext _ _ rfl ?_
    change p.hom = (X.isoOfEq (rfl : f.opensRange = f.opensRange)).hom ≫
      X.homOfLE (le_top : f.opensRange ≤ ⊤) ≫ (⊤ : X.Opens).ι ≫ 𝟙 X
    rw [Scheme.isoOfEq_rfl, Iso.refl_hom, Category.id_comp, Category.comp_id, Scheme.homOfLE_ι]
    apply (cancel_epi f.isoOpensRange.hom).mp
    exact (ofDenseOpenImmersions_toPartialMap_hom f f).trans f.isoOpensRange_hom_ι.symm
  exact (congrArg Scheme.PartialMap.toRationalMap hp).trans (q.restrict_toRationalMap ..)

variable [IrreducibleSpace X]

/-- The comparison restricts to the second immersion on the common open. -/
@[simp]
theorem toRationalMap_comp_ofDenseOpenImmersions :
    letI : PreirreducibleSpace U := f.isOpenEmbedding.preirreducibleSpace
    f.toRationalMap.comp (ofDenseOpenImmersions f g).toRationalMap = g.toRationalMap := by
  let : PreirreducibleSpace U := f.isOpenEmbedding.preirreducibleSpace
  let p := (ofDenseOpenImmersions f g).toPartialMap
  let e : U ≅ p.domain.toScheme := f.isoOpensRange
  let : Nonempty p.domain := Set.nonempty_coe_sort.mpr p.dense_domain.nonempty
  let : IrreducibleSpace p.domain.toScheme := p.domain.ι.isOpenEmbedding.irreducibleSpace
  let : IsDominant p.domain.ι := Opens.isDominant_ι p.dense_domain
  have hj : e.hom ≫ p.domain.ι = f := f.isoOpensRange_hom_ι
  have : IsDominant (e.hom ≫ p.domain.ι) := hj.symm ▸ inferInstanceAs (IsDominant f)
  calc
    _ = (e.hom ≫ p.domain.ι).toRationalMap.comp p.toRationalMap := by simp only [hj, p]
    _ = e.hom.toRationalMap.comp (p.domain.ι.toRationalMap.comp p.toRationalMap) := by
      rw [← Scheme.RationalMap.comp_assoc]
      simp only [Scheme.RationalMap.comp_toRationalMap, Scheme.Hom.toRationalMap_compHom]
    _ = _ := by
      rw [← p.hom_toRationalMap_eq_comp, Scheme.RationalMap.comp_toRationalMap,
        Scheme.Hom.toRationalMap_compHom]
      exact congrArg Scheme.Hom.toRationalMap (ofDenseOpenImmersions_toPartialMap_hom f g)

/-- A rational map from an irreducible scheme is determined by its restriction
to the common open. -/
theorem eq_toRationalMap_of_comp_ofDenseOpenImmersions {φ : X ⤏ Y}
    (hφ :
      letI : PreirreducibleSpace U := f.isOpenEmbedding.preirreducibleSpace
      f.toRationalMap.comp φ = g.toRationalMap) :
    φ = (ofDenseOpenImmersions f g).toRationalMap := by
  let : Nonempty U := f.denseRange.nonempty
  let : IrreducibleSpace U := f.isOpenEmbedding.irreducibleSpace
  -- The comparison with the identity on the common open is a left inverse to f.
  let p := (ofDenseOpenImmersions f (𝟙 U)).toPartialMap
  have hp : p.toRationalMap.comp f.toRationalMap = Scheme.RationalMap.id X := by
    rw [Scheme.RationalMap.comp_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap]
    have he : p.compHom f = (ofDenseOpenImmersions f f).toPartialMap := by
      refine Scheme.PartialMap.ext _ _ rfl ?_
      change p.hom ≫ f = (X.isoOfEq (rfl : f.opensRange = f.opensRange)).hom ≫
        (ofDenseOpenImmersions f f).toPartialMap.hom
      rw [Scheme.isoOfEq_rfl, Iso.refl_hom]
      change p.hom ≫ f = 𝟙 _ ≫ (ofDenseOpenImmersions f f).toPartialMap.hom
      rw [Category.id_comp]
      apply (cancel_epi f.isoOpensRange.hom).mp
      exact (ofDenseOpenImmersions_toPartialMap_hom_assoc f (𝟙 U) f).trans
        ((Category.id_comp f).trans (ofDenseOpenImmersions_toPartialMap_hom f f).symm)
    rw [he]
    exact ofDenseOpenImmersions_toRationalMap_self f
  have h := hφ.trans (toRationalMap_comp_ofDenseOpenImmersions f g).symm
  simpa only [← Scheme.RationalMap.comp_assoc, hp, Scheme.RationalMap.id_comp] using
    congrArg (p.toRationalMap.comp ·) h

variable [IrreducibleSpace Y]
  (h : U ⟶ Z) [IsOpenImmersion h] [IsDominant h]

/-- The comparisons through a common open compose. -/
@[simp]
theorem ofDenseOpenImmersions_toRationalMap_comp :
    (ofDenseOpenImmersions f g).toRationalMap.comp (ofDenseOpenImmersions g h).toRationalMap =
      (ofDenseOpenImmersions f h).toRationalMap := by
  let : PreirreducibleSpace U := f.isOpenEmbedding.preirreducibleSpace
  apply eq_toRationalMap_of_comp_ofDenseOpenImmersions
  rw [← Scheme.RationalMap.comp_assoc]
  simp only [toRationalMap_comp_ofDenseOpenImmersions]

end AlgebraicGeometry.Scheme.PartialIso
