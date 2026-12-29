/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
public import TauCeti.Algebra.Module.LinearMap.Pullback

import QPainleve.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.Algebra.Exact.Basic

/-!
# Gluing sections on a union of closed subschemes

Restriction maps are defined for arbitrary sheaves of modules. For gluing we assume that
tensoring with the coefficient sheaf preserves finite limits, as it does for a vector bundle.
Tensoring the closed Mayer–Vietoris sequence then gives existence and uniqueness of sections
with prescribed, compatible restrictions. In particular, if one component has exactly one
extension of each section on the intersection, restriction to the other component is a
linear isomorphism. The intersection and union are scheme theoretic throughout.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Function
open CategoryTheory.Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
  (E : X.Modules) {I J P : X.IdealSheafData}

/-- Restriction of sections from `V(I)` to `V(J)`, with both restrictions represented
by tensoring on the ambient scheme. -/
def tensorRestrictionMap (h : I ≤ J) :
    Cohomology (E ⊗ I.pushforwardSubscheme) 0 →ₗ[k]
      Cohomology (E ⊗ J.pushforwardSubscheme) 0 :=
  cohomologyMapBaseLinear k X ((tensorLeft E).map (pushforwardSubschemeMap h)) 0

theorem tensorRestrictionMap_def (h : I ≤ J) :
    tensorRestrictionMap k E h =
      cohomologyMapBaseLinear k X ((tensorLeft E).map (pushforwardSubschemeMap h)) 0 := by
  ext x
  rfl

/-- Restricting to the same subscheme gives the identity. -/
@[simp]
theorem tensorRestrictionMap_refl (I : X.IdealSheafData) :
    tensorRestrictionMap k E (le_refl I) = LinearMap.id := by
  rw [tensorRestrictionMap, pushforwardSubschemeMap_refl, CategoryTheory.Functor.map_id,
    cohomologyMapBaseLinear_id]

/-- Restrictions through nested closed subschemes compose. -/
@[simp]
theorem tensorRestrictionMap_comp (h : I ≤ J) (h' : J ≤ P) :
    tensorRestrictionMap k E h' ∘ₗ tensorRestrictionMap k E h =
      tensorRestrictionMap k E (h.trans h') := by
  rw [tensorRestrictionMap, tensorRestrictionMap, ← cohomologyMapBaseLinear_comp,
    ← Functor.map_comp, pushforwardSubschemeMap_comp]
  rfl

/-- Restricting a section twice agrees with restricting it directly. -/
@[simp]
theorem tensorRestrictionMap_comp_apply (h : I ≤ J) (h' : J ≤ P)
    (x : Cohomology (E ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionMap k E h' (tensorRestrictionMap k E h x) =
      tensorRestrictionMap k E (h.trans h') x := by
  rw [← LinearMap.comp_apply, tensorRestrictionMap_comp]

/-- Restriction commutes with the maps on sections induced by a change of coefficients. -/
theorem tensorRestrictionMap_naturality {M N : X.Modules} (a : M ⟶ N) (h : I ≤ J) :
    cohomologyMapBaseLinear k X (a ▷ J.pushforwardSubscheme) 0 ∘ₗ tensorRestrictionMap k M h =
      tensorRestrictionMap k N h ∘ₗ cohomologyMapBaseLinear k X (a ▷ I.pushforwardSubscheme) 0 := by
  rw [tensorRestrictionMap, tensorRestrictionMap, ← cohomologyMapBaseLinear_comp,
    ← cohomologyMapBaseLinear_comp]
  exact congrArg (fun f ↦ cohomologyMapBaseLinear k X f 0) (whisker_exchange a _)

variable {k E}

local notation "T" => tensorLeft E

local notation "A" => I.pushforwardSubscheme
local notation "B" => J.pushforwardSubscheme
local notation "res" => tensorRestrictionMap k E

private theorem tensorBiprodEquiv_map_f
    (z : Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 0) :
    cohomologyTensorBiprodLinearEquiv k E A B 0
        (cohomologyMapBaseLinear k X ((T).map (mayerVietoris I J).f) 0 z) =
      (res inf_le_left z, -res inf_le_right z) := by
  erw [mayerVietoris_f, cohomologyTensorBiprodLinearEquiv_map_lift,
    Functor.map_neg, cohomologyMapBaseLinear_neg]
  rfl

private theorem map_g_tensorBiprodEquiv_symm
    (x : Cohomology (E ⊗ A) 0) (y : Cohomology (E ⊗ B) 0) :
    cohomologyMapBaseLinear k X ((T).map (mayerVietoris I J).g) 0
      ((cohomologyTensorBiprodLinearEquiv k E A B 0).symm (x, -y)) =
        res le_sup_left x - res le_sup_right y := by
  erw [mayerVietoris_g, cohomologyMapBaseLinear_map_desc_tensorBiprodLinearEquiv_symm,
    map_neg, sub_eq_add_neg]
  rfl

variable [PreservesFiniteLimits (tensorLeft E)]

/-- A pair of sections on the pieces comes from the union precisely when
the difference of their restrictions to the intersection vanishes. -/
theorem exact_tensorRestrictionMap :
    Function.Exact ((res (inf_le_left : I ⊓ J ≤ I)).prod (res inf_le_right))
      ((res (le_sup_left : I ≤ I ⊔ J)).coprod (-res le_sup_right)) := by
  have hs := (shortExact_mayerVietoris I J).map_of_exact T
  let e := cohomologyTensorBiprodLinearEquiv k E A B 0
  let e' := e.trans ((LinearEquiv.refl k _).prodCongr (LinearEquiv.neg k))
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := LinearEquiv.refl k _) (e₂ := e') (e₃ := LinearEquiv.refl k _) ?_ ?_
    (exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear k X hs 0)
  · apply LinearMap.ext
    intro z
    change (res inf_le_left z, res inf_le_right z) = e' _
    simp only [e', e, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, LinearEquiv.neg_apply]
    erw [tensorBiprodEquiv_map_f, neg_neg]
  · apply LinearMap.ext
    intro z
    obtain ⟨⟨x, y⟩, rfl⟩ := e'.symm.surjective z
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    exact (sub_eq_add_neg _ _).symm.trans (map_g_tensorBiprodEquiv_symm x y).symm

/-- Two sections on a scheme-theoretic union are equal if they agree on both pieces. -/
theorem tensorRestrictionMap_ext
    {x y : Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 0}
    (h₁ : res inf_le_left x = res inf_le_left y)
    (h₂ : res inf_le_right x = res inf_le_right y) : x = y := by
  let S := (mayerVietoris I J).map T
  have hs : S.ShortExact := (shortExact_mayerVietoris I J).map_of_exact T
  have := hs.mono_f
  have hi : Injective (cohomologyMapBaseLinear k X S.f 0) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_injective S.f
  exact hi ((cohomologyTensorBiprodLinearEquiv k E A B 0).injective
    ((tensorBiprodEquiv_map_f x).trans ((Prod.ext h₁ (congrArg Neg.neg h₂)).trans
      (tensorBiprodEquiv_map_f y).symm)))

/-- The two restrictions together determine a section of the union. -/
theorem injective_prod_tensorRestrictionMap :
    Injective ((res (inf_le_left : I ⊓ J ≤ I)).prod (res inf_le_right)) :=
  fun _ _ h ↦ tensorRestrictionMap_ext (k := k) (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The sections of the union form the module pullback of the two restrictions. -/
def tensorRestrictionPullbackEquiv :
    Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 0 ≃ₗ[k]
      (res (le_sup_left : I ≤ I ⊔ J)).pullback (res le_sup_right) := by
  have he := exact_tensorRestrictionMap (k := k) (E := E) (I := I) (J := J)
  refine (he.linearEquivOfInjective injective_prod_tensorRestrictionMap).trans
    (LinearEquiv.ofEq _ _ ?_)
  rw [LinearMap.pullback_eq_ker_sub]
  congr 1
  apply LinearMap.ext
  intro x
  simp [sub_eq_add_neg]

@[simp] theorem coe_tensorRestrictionPullbackEquiv_apply
    (z : Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 0) :
    (tensorRestrictionPullbackEquiv (k := k) (E := E) (I := I) (J := J) z :
      Cohomology (E ⊗ A) 0 × Cohomology (E ⊗ B) 0) =
      (res inf_le_left z, res inf_le_right z) := by
  simp only [tensorRestrictionPullbackEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact Function.Exact.coe_linearEquivOfInjective_apply _ _ _

/-- The two restrictions of a glued section recover the original compatible pair. -/
theorem tensorRestrictionPullbackEquiv_symm_apply
    (x : (res (le_sup_left : I ≤ I ⊔ J)).pullback (res le_sup_right)) :
    let z := tensorRestrictionPullbackEquiv.symm x
    (res inf_le_left z, res inf_le_right z) = x.val := by
  dsimp only
  rw [← coe_tensorRestrictionPullbackEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Restricting a glued section to the left piece recovers its first component. -/
@[simp] theorem tensorRestrictionMap_inf_le_left_tensorRestrictionPullbackEquiv_symm
    (x : (res (le_sup_left : I ≤ I ⊔ J)).pullback (res le_sup_right)) :
    res inf_le_left (tensorRestrictionPullbackEquiv.symm x) = x.val.1 :=
  congrArg Prod.fst (tensorRestrictionPullbackEquiv_symm_apply x)

/-- Restricting a glued section to the right piece recovers its second component. -/
@[simp] theorem tensorRestrictionMap_inf_le_right_tensorRestrictionPullbackEquiv_symm
    (x : (res (le_sup_left : I ≤ I ⊔ J)).pullback (res le_sup_right)) :
    res inf_le_right (tensorRestrictionPullbackEquiv.symm x) = x.val.2 :=
  congrArg Prod.snd (tensorRestrictionPullbackEquiv_symm_apply x)

/-- Existence of a section on a union with prescribed compatible restrictions. -/
theorem exists_tensorRestrictionMap_eq
    (x : Cohomology (E ⊗ A) 0) (y : Cohomology (E ⊗ B) 0)
    (h : res le_sup_left x = res le_sup_right y) :
    ∃ z : Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 0,
      res inf_le_left z = x ∧ res inf_le_right z = y := by
  obtain ⟨z, hz⟩ := (tensorRestrictionPullbackEquiv (k := k) (E := E) (I := I) (J := J)).surjective
    ⟨(x, y), LinearMap.mem_pullback_iff.mpr h⟩
  refine ⟨z, Prod.mk.inj ?_⟩
  simpa only [coe_tensorRestrictionPullbackEquiv_apply] using congrArg Subtype.val hz

/-- If every section on the intersection comes from the second piece, every section on the
first piece extends to the union. -/
theorem surjective_tensorRestrictionMap_inf_le_left
    (h : Function.Surjective (res (le_sup_right : J ≤ I ⊔ J))) :
    Function.Surjective (res (inf_le_left : I ⊓ J ≤ I)) := by
  have hs := (LinearMap.surjective_pullbackFst_of_surjective
    (f := res (le_sup_left : I ≤ I ⊔ J)) h).comp tensorRestrictionPullbackEquiv.surjective
  simpa only [Function.comp_def, LinearMap.pullbackFst_apply,
    coe_tensorRestrictionPullbackEquiv_apply] using hs

omit [X.Over (Spec (.of k))] in
/-- Dimensions of sections add on a union after subtracting the dimension on the
intersection, provided differences of restrictions cover the intersection. -/
theorem finrank_cohomology_zero_tensor_pushforwardSubscheme_inf_add
    {K : Type u} [CommRing K] [IsDomain K] [X.Over (Spec (.of K))]
    [Module.Finite K (Cohomology (E ⊗ A) 0)]
    [Module.Finite K (Cohomology (E ⊗ B) 0)]
    (h : Function.Surjective ((tensorRestrictionMap K E (le_sup_left : I ≤ I ⊔ J)).coprod
      (-tensorRestrictionMap K E (le_sup_right : J ≤ I ⊔ J)))) :
    Module.finrank K (Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 0) +
      Module.finrank K (Cohomology (E ⊗ (I ⊔ J).pushforwardSubscheme) 0) =
      Module.finrank K (Cohomology (E ⊗ A) 0) +
      Module.finrank K (Cohomology (E ⊗ B) 0) := by
  have he := exact_tensorRestrictionMap (k := K) (E := E) (I := I) (J := J)
  rw [(he.linearEquivOfInjective injective_prod_tensorRestrictionMap).finrank_eq]
  exact LinearMap.finrank_ker_coprod_neg_add h

/-- A section on a union is determined by the first piece exactly when sections
on the second piece are determined by the intersection. -/
theorem injective_tensorRestrictionMap_inf_le_left_iff :
    Injective (res (inf_le_left : I ⊓ J ≤ I)) ↔ Injective (res (le_sup_right : J ≤ I ⊔ J)) := by
  constructor
  · intro h
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun y hy ↦ ?_
    have he : res le_sup_left (0 : Cohomology (E ⊗ A) 0) = res le_sup_right y := by
      rw [map_zero, hy]
    obtain ⟨z, hz, rfl⟩ := exists_tensorRestrictionMap_eq _ y he
    rw [h (hz.trans (map_zero _).symm), map_zero]
  · intro h x y he
    refine tensorRestrictionMap_ext (k := k) he (h ?_)
    simpa only [tensorRestrictionMap_comp_apply] using
      congrArg (res (le_sup_left : I ≤ I ⊔ J)) he

/-- The symmetric injectivity criterion for restriction to the second piece. -/
theorem injective_tensorRestrictionMap_inf_le_right_iff :
    Injective (res (inf_le_right : I ⊓ J ≤ J)) ↔ Injective (res (le_sup_left : I ≤ I ⊔ J)) := by
  suffices ∀ (U V : X.IdealSheafData), U = J ⊓ I → V = J ⊔ I →
      ∀ (hl : U ≤ J) (hr : I ≤ V), Injective (res hl) ↔ Injective (res hr) from
    this _ _ (inf_comm I J) (sup_comm I J) _ _
  rintro _ _ rfl rfl _ _
  exact injective_tensorRestrictionMap_inf_le_left_iff

/-- Attaching a piece whose sections are uniquely determined by arbitrary values on the
intersection does not change the module of sections. -/
theorem bijective_tensorRestrictionMap_inf_le_left
    (h : Bijective (res (le_sup_right : J ≤ I ⊔ J))) :
    Bijective (res (inf_le_left : I ⊓ J ≤ I)) :=
  ⟨injective_tensorRestrictionMap_inf_le_left_iff.mpr h.1,
    surjective_tensorRestrictionMap_inf_le_left h.2⟩

/-- If every section on the intersection comes from the first piece, every section on the
second piece extends to the union. -/
theorem surjective_tensorRestrictionMap_inf_le_right
    (h : Function.Surjective (res (le_sup_left : I ≤ I ⊔ J))) :
    Function.Surjective (res (inf_le_right : I ⊓ J ≤ J)) := by
  have hs := (LinearMap.surjective_pullbackSnd_of_surjective
    (g := res (le_sup_right : J ≤ I ⊔ J)) h).comp tensorRestrictionPullbackEquiv.surjective
  simpa only [Function.comp_def, LinearMap.pullbackSnd_apply,
    coe_tensorRestrictionPullbackEquiv_apply] using hs

/-- Unique extension from the second piece when sections on the first piece
are determined bijectively by their restriction to the intersection. -/
theorem bijective_tensorRestrictionMap_inf_le_right
    (h : Bijective (res (le_sup_left : I ≤ I ⊔ J))) :
    Bijective (res (inf_le_right : I ⊓ J ≤ J)) :=
  ⟨injective_tensorRestrictionMap_inf_le_right_iff.mpr h.1,
    surjective_tensorRestrictionMap_inf_le_right h.2⟩

/-- First cohomology vanishes on the union if it does on both pieces and
differences of restrictions cover the intersection. -/
theorem subsingleton_cohomology_one_tensor_pushforwardSubscheme_inf
    (h : Function.Surjective ((res (le_sup_left : I ≤ I ⊔ J)).coprod
      (-res (le_sup_right : J ≤ I ⊔ J))))
    (h₁ : Subsingleton (Cohomology (E ⊗ A) 1))
    (h₂ : Subsingleton (Cohomology (E ⊗ B) 1)) :
    Subsingleton (Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 1) := by
  let S := (mayerVietoris I J).map T
  have hs : S.ShortExact := (shortExact_mayerVietoris I J).map_of_exact T
  have hm : Subsingleton (Cohomology S.X₂ 1) :=
    (cohomologyTensorBiprodLinearEquiv k E A B 1).injective.subsingleton
  have he := Function.Exact.surjective_iff_injective
    (exact_cohomologyMap_cohomologyδ hs 0 1 rfl) (exact_cohomologyδ_cohomologyMap hs 0 1 rfl)
  refine (he.mp ?_).subsingleton
  rw [← coe_cohomologyMapBaseLinear k X]
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := h z
  exact ⟨_, (map_g_tensorBiprodEquiv_symm x y).trans (sub_eq_add_neg _ _)⟩

end

end AlgebraicGeometry.Scheme.IdealSheafData
