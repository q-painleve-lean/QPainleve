/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Artinian
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-!
# Stalks of ideal sheaves

The stalk of an arbitrary sum is the sum of the stalk ideals. Its order of vanishing
is the infimum of the orders of the summands. We also compare stalk ideals in a
commutative square of closed subschemes and show that localization preserves closed subschemes
supported over a closed point.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

open Scheme.Modules

private theorem exists_stalkPushforwardSubschemeEquiv (I : X.IdealSheafData) (p : X) :
    ∃ e : I.pushforwardSubscheme.presheaf.stalk p ≃ₗ[X.presheaf.stalk p]
      (X.presheaf.stalk p ⧸ I.stalkIdeal p), ∀ a,
      e (I.toPushforwardSubscheme.stalkₗ p (unitStalkLinearEquiv p a)) =
        Ideal.Quotient.mk (I.stalkIdeal p) a := by
  by_cases hp : p ∈ I.support
  · have hp : p ∈ Set.range I.subschemeι := by rwa [range_subschemeι]
    obtain ⟨q, rfl⟩ := hp
    let f := stalkPushforwardₛₗ I.subschemeι (Scheme.Modules.unit I.subscheme) q
    let e := (unitStalkLinearEquiv q).symm
    let g := (I.stalkQuotientStalkIdealEquiv q).symm
    refine ⟨LinearEquiv.ofBijective
      { toFun := fun m ↦ g (e (f m))
        map_add' := by intros; simp only [map_add]
        map_smul' := ?_ }
      (g.bijective.comp (e.bijective.comp (stalkPushforwardₛₗ_bijective _ _ _
        I.subschemeι.isEmbedding.isInducing))), ?_⟩
    · intro a m
      rw [map_smulₛₗ, e.map_smul, smul_eq_mul, map_mul, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq]
      exact congrArg (· * _) (I.stalkQuotientStalkIdealEquiv_symm_stalkMap q a)
    · intro a
      change g (e (f (I.toPushforwardSubscheme.stalkₗ _ (unitStalkLinearEquiv _ a)))) = _
      obtain ⟨U, hu, t, rfl⟩ := X.presheaf.exists_germ_eq a
      erw [unitStalkLinearEquiv_germ, Hom.stalkₗ_germ, I.toPushforwardSubscheme_app,
        stalkPushforwardₛₗ_germ, unitStalkLinearEquiv_symm_germ, ← I.subschemeι.germ_stalkMap_apply]
      exact I.stalkQuotientStalkIdealEquiv_symm_stalkMap q _
  · have := not_nontrivial_iff_subsingleton.mp
      (mt I.nontrivial_stalk_pushforwardSubscheme_iff.mp hp)
    have : Subsingleton (X.presheaf.stalk p ⧸ I.stalkIdeal p) :=
      Submodule.Quotient.subsingleton_iff.mpr (I.stalkIdeal_eq_top_of_notMem_support hp)
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun _ ↦ Subsingleton.elim _ _⟩

/-- Restriction of functions identifies the quotient by the stalk ideal with
the stalk of the direct image of the subscheme structure sheaf. -/
noncomputable def stalkQuotientEquivPushforwardSubscheme (I : X.IdealSheafData) (p : X) :
    (X.presheaf.stalk p ⧸ I.stalkIdeal p) ≃ₗ[X.presheaf.stalk p]
      I.pushforwardSubscheme.presheaf.stalk p :=
  (I.exists_stalkPushforwardSubschemeEquiv p).choose.symm

@[simp] theorem stalkQuotientEquivPushforwardSubscheme_mk (I : X.IdealSheafData)
    (p : X) (a : X.presheaf.stalk p) :
    I.stalkQuotientEquivPushforwardSubscheme p (Ideal.Quotient.mk (I.stalkIdeal p) a) =
      I.toPushforwardSubscheme.stalkₗ p (unitStalkLinearEquiv p a) := by
  unfold stalkQuotientEquivPushforwardSubscheme
  rw [← (I.exists_stalkPushforwardSubschemeEquiv p).choose_spec a, LinearEquiv.symm_apply_apply]

/-- A reduced locally Artinian closed subscheme cuts out the maximal ideal in the
ambient local ring at each point of its support. -/
theorem stalkIdeal_eq_maximalIdeal_of_isLocallyArtinian
    (I : X.IdealSheafData) [IsLocallyArtinian I.subscheme] [IsReduced I.subscheme]
    {x : X} (hx : x ∈ I.support) :
    I.stalkIdeal x = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨z, rfl⟩ := I.range_subschemeι.ge hx
  obtain ⟨U, hU, hzU, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
  have : IsArtinianRing Γ(I.subscheme, U) :=
    IsLocallyArtinian.isArtinianRing_presheaf_obj ⟨U, hU⟩
  let := TopCat.Presheaf.algebra_section_stalk I.subscheme.presheaf ⟨z, hzU⟩
  let := hU.isLocalization_stalk ⟨z, hzU⟩
  have : IsArtinianRing (I.subscheme.presheaf.stalk z) :=
    IsArtinianRing.localization_artinian (hU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl _
  have hzero : IsLocalRing.maximalIdeal (I.subscheme.presheaf.stalk z) = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.mp
      (IsArtinianRing.isField_of_isReduced_of_isLocalRing _)
  let h := I.subschemeι.stalkMap z
  have hmax : RingHom.ker h.hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (I.subschemeι z)) := by
    rw [RingHom.ker_eq_comap_bot, ← hzero]
    exact IsLocalRing.maximalIdeal_comap h.hom
  simpa only [h, Hom.ker_stalkMap_of_isClosedImmersion, IdealSheafData.ker_subschemeι] using hmax

/-- A closed subscheme whose ideal cuts out the ambient maximal ideal at every
point of its support is reduced. -/
theorem isReduced_subscheme_of_stalkIdeal_eq_maximalIdeal (I : X.IdealSheafData)
    (h : ∀ x ∈ I.support, I.stalkIdeal x = IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    IsReduced I.subscheme := by
  let (z : I.subscheme) : _root_.IsReduced (I.subscheme.presheaf.stalk z) := by
    let f := (I.subschemeι.stalkMap z).hom
    have hf : Function.Surjective f := I.subschemeι.stalkMap_surjective z
    have hmax : RingHom.ker f = IsLocalRing.maximalIdeal (X.presheaf.stalk (I.subschemeι z)) := by
      rw [I.subschemeι.ker_stalkMap_of_isClosedImmersion, ker_subschemeι]
      exact h _ (I.range_subschemeι.le (Set.mem_range_self z))
    have hbot : IsLocalRing.maximalIdeal (I.subscheme.presheaf.stalk z) = ⊥ := by
      rw [← Ideal.map_comap_of_surjective f hf (IsLocalRing.maximalIdeal _),
        IsLocalRing.maximalIdeal_comap f, ← hmax, RingHom.map_ker]
    let := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).isDomain
    infer_instance
  exact isReduced_of_isReduced_stalk I.subscheme

/-- A nonzero ideal sheaf on an integral locally Noetherian scheme has finite order at every
point. -/
theorem stalkOrder_lt_top_of_ne_bot [IsIntegral X] [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hI : I ≠ ⊥) (x : X) : I.stalkOrder x < ⊤ := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  have hη := (genericPoint_specializes x).mem_open U.isOpen hx
  have hs : genericPoint X ∉ I.support := by
    intro h
    exact hI (support_eq_top_iff.mp (top_le_iff.mp fun y _ ↦
      (genericPoint_specializes y).mem_closed I.support.isClosed h))
  rw [mem_support_iff_stalkIdeal_ne_top, not_not,
    I.stalkIdeal_eq_map ⟨U, hU⟩ _ hη] at hs
  have hU' : I.ideal ⟨U, hU⟩ ≠ ⊥ := by
    intro he
    rw [he, Ideal.map_bot] at hs
    exact bot_ne_top hs
  rw [stalkOrder_def, lt_top_iff_ne_top, ne_eq, Ideal.localOrder_eq_top_iff_eq_bot,
    I.stalkIdeal_eq_map ⟨U, hU⟩ _ hx]
  exact mt ((Ideal.map_eq_bot_iff_of_injective (germ_injective_of_isIntegral X x hx)).mp) hU'

variable {Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData TauCeti.AlgebraicGeometry

end AlgebraicGeometry.Scheme.Hom
