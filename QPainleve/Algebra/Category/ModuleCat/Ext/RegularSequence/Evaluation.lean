/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularSequence.Section

import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.RingTheory.Ideal.Operations

/-!
# Evaluation by a generator of top Ext

For a weakly regular sequence generating `I`, a generator of the top Ext with coefficients
in the ring identifies composition on sections with reduction modulo `I`. The identification
is natural in the target. For a maximal ideal, every nonzero class works.

In §5.1 of the toric q-connection roadmap, a point is cut out by two regular parameters.
A line bundle on a chain has local coefficients `R/J`. The composition into degree two
is evaluation in `R/(J + I)`, also at a node. The argument does not use a choice of branch
or require the chain to be smooth.
-/

public section

open CategoryTheory CategoryTheory.Abelian Pointwise RingTheory.Sequence

universe u

open ModuleCat CategoryTheory.Abelian.Ext

namespace RingTheory.Sequence.IsWeaklyRegular

noncomputable section

variable {R : Type u} [CommRing R] {X Y : ModuleCat.{u} R}

variable {rs : List R} (h : IsWeaklyRegular R rs)
  {η : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R R) rs.length}
  (hη : Submodule.span R {η} = ⊤)

/-- A generator of top Ext identifies the top Ext functor with reduction
modulo the regular sequence. -/
def topExtEquiv (h : IsWeaklyRegular R rs) (hη : Submodule.span R {η} = ⊤)
    (X : ModuleCat.{u} R) :
    Ext.{u} (of R (R ⧸ Ideal.ofList rs)) X rs.length ≃ₗ[R]
      X ⧸ (Ideal.ofList rs • ⊤ : Submodule R X) :=
  ((extSectionMap η X).quotKerEquivOfSurjective
    (surjective_extSectionMap_and_ker_eq h hη X).1).symm.trans
      (Submodule.quotEquivOfEq _ _ (surjective_extSectionMap_and_ker_eq h hη X).2)

-- Evaluate before simp reduces the sequence length or the inner section map.
-- A concrete class can use a numeral in place of the length in that map.
/-- Pushing the generator along a section computes its value modulo the ideal. -/
@[simp↓]
theorem topExtEquiv_extSectionMap (X : ModuleCat.{u} R) (x : X) :
    topExtEquiv h hη X (extSectionMap (n := no_index rs.length) η X x) =
      Submodule.Quotient.mk x := by
  rw [topExtEquiv, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk]

/-- The inverse sends a residue class to the pushforward of the generator. -/
@[simp↓]
theorem topExtEquiv_symm_mk (X : ModuleCat.{u} R) (x : X) :
    (topExtEquiv h hη X).symm (Submodule.Quotient.mk x) = extSectionMap η X x :=
  (topExtEquiv h hη X).symm_apply_eq.mpr (topExtEquiv_extSectionMap h hη X x).symm

/-- Composition with a morphism out of the ring is evaluation at one
followed by reduction modulo the ideal. -/
@[simp↓]
theorem topExtEquiv_comp_mk₀ (g : of R R ⟶ X) :
    topExtEquiv h hη X (η.comp (Ext.mk₀ g) (add_zero _)) =
      Submodule.Quotient.mk (g.hom 1) := by
  rw [← extSectionMap_hom_one, topExtEquiv_extSectionMap]

/-- Changing the generator by a scalar changes the corresponding coordinates
contravariantly. The scalar need only be invertible modulo the sequence. -/
theorem topExtEquiv_eq_smul_of_smul (r : R) (hr : Submodule.span R {r • η} = ⊤)
    (a : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) X rs.length) :
    topExtEquiv h hη X a = r • topExtEquiv h hr X a := by
  obtain ⟨x, rfl⟩ := (surjective_extSectionMap_and_ker_eq h hr X).1 a
  rw [topExtEquiv_extSectionMap h hr, extSectionMap_smul, LinearMap.smul_apply, map_smul,
    topExtEquiv_extSectionMap]

/-- Naturality in the coefficient module. -/
theorem topExtEquiv_naturality (f : X ⟶ Y)
    (a : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) X rs.length) :
    topExtEquiv h hη Y (a.comp (Ext.mk₀ f) (add_zero _)) =
      (Ideal.ofList rs • ⊤ : Submodule R X).mapQ (Ideal.ofList rs • ⊤) f.hom
        (Submodule.smul_top_le_comap_smul_top _ _) (topExtEquiv h hη X a) := by
  obtain ⟨x, rfl⟩ := (surjective_extSectionMap_and_ker_eq h hη X).1 a
  rw [extSectionMap_comp_mk₀, topExtEquiv_extSectionMap, topExtEquiv_extSectionMap,
    Submodule.mapQ_apply]

include h in
/-- The top Ext with coefficients in the ring is simple precisely when the
regular sequence cuts out a closed point with its reduced structure. -/
theorem isSimpleModule_topExt_iff :
    IsSimpleModule R (Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R R) rs.length) ↔
      (Ideal.ofList rs).IsMaximal := by
  obtain ⟨η, hη⟩ := exists_span_singleton_eq_top_ext_quotient h
  have he : (Ideal.ofList rs • ⊤ : Submodule R (of R R)) = Ideal.ofList rs :=
    (Ideal.smul_eq_mul _ _).trans (Ideal.mul_top _)
  let e := (topExtEquiv h hη (of R R)).trans (Submodule.quotEquivOfEq _ _ he)
  rw [e.isSimpleModule_iff, isSimpleModule_iff_isCoatom, Ideal.isMaximal_def]

include h hη in
/-- Composing a generator with a family of sections is onto exactly when the
sections cover the quotient. The family need not be an `R`-submodule. At a maximal
ideal, `isSimpleModule_topExt_iff` makes every nonzero class a generator. -/
theorem surjective_comp_mk₀_iff_of_span_eq_top
    {ι : Type*} (g : ι → (of R R ⟶ X)) :
    Function.Surjective (fun i ↦ η.comp (Ext.mk₀ (g i)) (add_zero _)) ↔
      Function.Surjective (fun i ↦ (Ideal.ofList rs • ⊤ : Submodule R X).mkQ ((g i).hom 1)) := by
  let e := topExtEquiv h hη X
  have eq : (fun i ↦ (Ideal.ofList rs • ⊤ : Submodule R X).mkQ ((g i).hom 1)) =
      e ∘ (fun i ↦ η.comp (Ext.mk₀ (g i)) (add_zero _)) := by
    funext i
    exact (topExtEquiv_comp_mk₀ h hη (g i)).symm
  rw [eq, EquivLike.comp_surjective]

/-- For coefficients on a closed subscheme the top Ext is the ring of the
scheme-theoretic intersection. No regularity is imposed on the second ideal. -/
def topExtQuotientEquiv (h : IsWeaklyRegular R rs) (hη : Submodule.span R {η} = ⊤)
    (J : Ideal R) :
    Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R (R ⧸ J)) rs.length ≃ₗ[R]
      R ⧸ (J ⊔ Ideal.ofList rs) :=
  topExtEquiv h hη (of R (R ⧸ J)) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map_mkQ _ _) ≪≫ₗ
    Submodule.quotientQuotientEquivQuotientSup J (Ideal.ofList rs)

/-- Rescaling the generator rescales the intersection coordinates contravariantly. -/
theorem topExtQuotientEquiv_eq_smul_of_smul (J : Ideal R)
    (r : R) (hr : Submodule.span R {r • η} = ⊤)
    (a : Ext.{u} (of R (R ⧸ Ideal.ofList rs)) (of R (R ⧸ J)) rs.length) :
    topExtQuotientEquiv h hη J a = r • topExtQuotientEquiv h hr J a := by
  simp only [topExtQuotientEquiv, LinearEquiv.trans_apply,
    topExtEquiv_eq_smul_of_smul h hη r hr, map_smul]

/-- Even when the second subscheme is singular, the terminal class evaluates
a section by restricting it to the intersection. -/
@[simp↓]
theorem topExtQuotientEquiv_extSectionMap (J : Ideal R) (x : R ⧸ J) :
    topExtQuotientEquiv h hη J (extSectionMap (n := no_index rs.length) η (of R (R ⧸ J)) x) =
      Ideal.Quotient.factor (show J ≤ J ⊔ Ideal.ofList rs from le_sup_left) x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, topExtQuotientEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, topExtEquiv_extSectionMap, Submodule.quotEquivOfEq_mk,
    ← Ideal.Quotient.mk_eq_mk,
    Submodule.quotientQuotientEquivQuotientSup_mk_mk, Ideal.Quotient.mk_eq_mk]

/-- Evaluate a coefficient map into the quotient without choosing a lift
of the value of its unit section. -/
@[simp↓]
theorem topExtQuotientEquiv_comp_mk₀ (J : Ideal R) (g : of R R ⟶ of R (R ⧸ J)) :
    topExtQuotientEquiv h hη J (η.comp (Ext.mk₀ g) (add_zero _)) =
      Ideal.Quotient.factor (show J ≤ J ⊔ Ideal.ofList rs from le_sup_left) (g.hom 1) := by
  rw [← extSectionMap_hom_one, topExtQuotientEquiv_extSectionMap]

/-- The inverse sends a function on the intersection represented by `r`
to the pushforward along the class of `r` modulo the coefficient ideal. -/
@[simp↓]
theorem topExtQuotientEquiv_symm_mk (J : Ideal R) (r : R) :
    (topExtQuotientEquiv h hη J).symm (Ideal.Quotient.mk (J ⊔ Ideal.ofList rs) r) =
      extSectionMap η (of R (R ⧸ J)) (Ideal.Quotient.mk J r) := by
  rw [LinearEquiv.symm_apply_eq, topExtQuotientEquiv_extSectionMap, Ideal.Quotient.factor_mk]

end

end RingTheory.Sequence.IsWeaklyRegular
