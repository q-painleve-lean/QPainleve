/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris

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
  erw [cohomologyTensorBiprodLinearEquiv_apply, mayerVietoris_f,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    ← Functor.map_comp, ← Functor.map_comp, biprod.lift_fst, biprod.lift_snd,
    Functor.map_neg, cohomologyMapBaseLinear_neg]
  rfl

private theorem map_g_tensorBiprodEquiv_symm
    (x : Cohomology (E ⊗ A) 0) (y : Cohomology (E ⊗ B) 0) :
    cohomologyMapBaseLinear k X ((T).map (mayerVietoris I J).g) 0
      ((cohomologyTensorBiprodLinearEquiv k E A B 0).symm (x, -y)) =
        res le_sup_left x - res le_sup_right y := by
  erw [cohomologyTensorBiprodLinearEquiv_symm_apply, mayerVietoris_g, map_add,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    ← Functor.map_comp, ← Functor.map_comp, biprod.inl_desc, biprod.inr_desc]
  simp only [map_neg, tensorRestrictionMap]
  exact (sub_eq_add_neg _ _).symm

variable [PreservesFiniteLimits (tensorLeft E)]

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

/-- Existence of a section on a union with prescribed compatible restrictions. -/
theorem exists_tensorRestrictionMap_eq
    (x : Cohomology (E ⊗ A) 0) (y : Cohomology (E ⊗ B) 0)
    (h : res le_sup_left x = res le_sup_right y) :
    ∃ z : Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 0,
      res inf_le_left z = x ∧ res inf_le_right z = y := by
  have hs := (shortExact_mayerVietoris I J).map_of_exact T
  let w := (cohomologyTensorBiprodLinearEquiv k E A B 0).symm (x, -y)
  have hw : cohomologyMapBaseLinear k X ((T).map (mayerVietoris I J).g) 0 w = 0 :=
    (map_g_tensorBiprodEquiv_symm x y).trans (sub_eq_zero.mpr h)
  obtain ⟨z, hz⟩ := (exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear k X hs 0 w).mp hw
  have he := congrArg (cohomologyTensorBiprodLinearEquiv k E A B 0) hz
  unfold w at he
  erw [tensorBiprodEquiv_map_f, LinearEquiv.apply_symm_apply, Prod.mk.injEq, neg_inj] at he
  exact ⟨z, he⟩

/-- If every section on the intersection comes from the second piece, every section on the
first piece extends to the union. -/
theorem surjective_tensorRestrictionMap_inf_le_left
    (h : Function.Surjective (res (le_sup_right : J ≤ I ⊔ J))) :
    Function.Surjective (res (inf_le_left : I ⊓ J ≤ I)) := by
  intro x
  obtain ⟨y, hy⟩ := h (res le_sup_left x)
  obtain ⟨z, hz, -⟩ := exists_tensorRestrictionMap_eq x y hy.symm
  exact ⟨z, hz⟩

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
  let f := (tensorRestrictionMap K E (inf_le_left : I ⊓ J ≤ I)).prod
    (tensorRestrictionMap K E (inf_le_right : I ⊓ J ≤ J))
  let g := (tensorRestrictionMap K E (le_sup_left : I ≤ I ⊔ J)).coprod
    (-tensorRestrictionMap K E (le_sup_right : J ≤ I ⊔ J))
  have hi : Function.Injective f := fun _ _ he ↦
    tensorRestrictionMap_ext (k := K) (congrArg Prod.fst he) (congrArg Prod.snd he)
  have he : Function.Exact f g := by
    rintro ⟨x, y⟩
    simp only [g, LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
    constructor
    · intro he
      obtain ⟨z, hx, hy⟩ := exists_tensorRestrictionMap_eq x y he
      exact ⟨z, Prod.ext hx hy⟩
    · rintro ⟨z, hz⟩
      rw [← show _ = x from congrArg Prod.fst hz, ← show _ = y from congrArg Prod.snd hz]
      simp only [f, LinearMap.prod_apply, Function.prod, tensorRestrictionMap_comp_apply]
  rw [(he.linearEquivOfInjective hi).finrank_eq]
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
  intro y
  obtain ⟨x, hx⟩ := h (res le_sup_right y)
  obtain ⟨z, -, hz⟩ := exists_tensorRestrictionMap_eq x y hx
  exact ⟨z, hz⟩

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
