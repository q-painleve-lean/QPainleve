/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris

import TauCeti.AlgebraicGeometry.Cohomology.Biproduct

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
-- Expose the map so clients can apply cohomology naturality directly.
@[expose] def tensorRestrictionMap (h : I ≤ J) :
    Cohomology (E ⊗ I.pushforwardSubscheme) 0 →ₗ[k]
      Cohomology (E ⊗ J.pushforwardSubscheme) 0 :=
  cohomologyMapBaseLinear k X ((tensorLeft E).map (pushforwardSubschemeMap h)) 0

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

variable {k E}

local notation "T" => tensorLeft E

private theorem map_comp_apply {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) (n : ℕ)
    (x : Cohomology M n) :
    cohomologyMapBaseLinear k X g n (cohomologyMapBaseLinear k X f n x) =
      cohomologyMapBaseLinear k X (f ≫ g) n x := by
  rw [cohomologyMapBaseLinear_comp, LinearMap.comp_apply]

private theorem tensor_map_neg {A B : X.Modules} (f : A ⟶ B) (n : ℕ) :
    cohomologyMapBaseLinear k X ((T).map (-f)) n = -cohomologyMapBaseLinear k X ((T).map f) n := by
  apply eq_neg_of_add_eq_zero_left
  rw [← cohomologyMapBaseLinear_add, ← Functor.map_add, neg_add_cancel, Functor.map_zero,
    cohomologyMapBaseLinear_zero]

local notation "A" => I.pushforwardSubscheme
local notation "B" => J.pushforwardSubscheme
local notation "res" => tensorRestrictionMap k E

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

private def tensorBiprodEquiv (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
    (E M N : X.Modules) (n : ℕ) :
    Cohomology (E ⊗ (M ⊞ N)) n ≃ₗ[k] Cohomology (E ⊗ M) n × Cohomology (E ⊗ N) n :=
  (cohomologyBaseLinearEquivOfIso k ((tensorLeft E).mapBiprod M N) n).trans
    (cohomologyBiprodLinearEquiv k _ _ n)

private theorem tensorBiprodEquiv_map_f
    (z : Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 0) :
    tensorBiprodEquiv k E A B 0 (cohomologyMapBaseLinear k X ((T).map (mayerVietoris I J).f) 0 z) =
      (res inf_le_left z, -res inf_le_right z) := by
  erw [tensorBiprodEquiv, LinearEquiv.trans_apply, cohomologyBaseLinearEquivOfIso_apply,
    map_comp_apply, mayerVietoris_f,
    biprod.map_lift_mapBiprod, cohomologyBiprodLinearEquiv_apply,
    map_comp_apply, map_comp_apply, biprod.lift_fst, biprod.lift_snd, tensor_map_neg]
  rfl

private theorem map_g_tensorBiprodEquiv_symm
    (x : Cohomology (E ⊗ A) 0) (y : Cohomology (E ⊗ B) 0) :
    cohomologyMapBaseLinear k X ((T).map (mayerVietoris I J).g) 0
      ((tensorBiprodEquiv k E A B 0).symm (x, -y)) = res le_sup_left x - res le_sup_right y := by
  erw [tensorBiprodEquiv, LinearEquiv.symm_trans_apply, cohomologyBaseLinearEquivOfIso_symm_apply,
    map_comp_apply, mayerVietoris_g,
    biprod.mapBiprod_inv_map_desc, cohomologyBiprodLinearEquiv_symm_apply, map_add,
    map_comp_apply, map_comp_apply, biprod.inl_desc, biprod.inr_desc]
  simp only [map_neg, tensorRestrictionMap]
  exact (sub_eq_add_neg _ _).symm

/-- The two restrictions of a section agree on the scheme-theoretic intersection. -/
theorem tensorRestrictionMap_inf_sup
    (z : Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 0) :
    res (le_sup_left : I ≤ I ⊔ J) (res inf_le_left z) = res le_sup_right (res inf_le_right z) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, tensorRestrictionMap_comp,
    tensorRestrictionMap_comp]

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
  exact hi ((tensorBiprodEquiv k E A B 0).injective
    ((tensorBiprodEquiv_map_f x).trans ((Prod.ext h₁ (congrArg Neg.neg h₂)).trans
      (tensorBiprodEquiv_map_f y).symm)))

/-- Existence of a section on a union with prescribed compatible restrictions. -/
theorem exists_tensorRestrictionMap_eq
    (x : Cohomology (E ⊗ A) 0) (y : Cohomology (E ⊗ B) 0)
    (h : res le_sup_left x = res le_sup_right y) :
    ∃ z : Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 0,
      res inf_le_left z = x ∧ res inf_le_right z = y := by
  have hs := (shortExact_mayerVietoris I J).map_of_exact T
  let w := (tensorBiprodEquiv k E A B 0).symm (x, -y)
  have hw : cohomologyMapBaseLinear k X ((T).map (mayerVietoris I J).g) 0 w = 0 :=
    (map_g_tensorBiprodEquiv_symm x y).trans (sub_eq_zero.mpr h)
  obtain ⟨z, hz⟩ := (exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear k X hs 0 w).mp hw
  have he := congrArg (tensorBiprodEquiv k E A B 0) hz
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
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    [FiniteDimensional K (Cohomology (E ⊗ A) 0)]
    [FiniteDimensional K (Cohomology (E ⊗ B) 0)]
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
      exact tensorRestrictionMap_inf_sup (k := K) z
  simpa only [Module.finrank_prod] using (he.finrank_eq_add hi h).symm

/-- Attaching a piece whose sections are uniquely determined by arbitrary values on the
intersection does not change the module of sections. -/
theorem bijective_tensorRestrictionMap_inf_le_left
    (h : Bijective (res (le_sup_right : J ≤ I ⊔ J))) :
    Bijective (res (inf_le_left : I ⊓ J ≤ I)) := by
  refine ⟨?_, surjective_tensorRestrictionMap_inf_le_left h.2⟩
  intro x y he
  refine tensorRestrictionMap_ext (k := k) he (h.1 ?_)
  rw [← tensorRestrictionMap_inf_sup, ← tensorRestrictionMap_inf_sup, he]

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
    Bijective (res (inf_le_right : I ⊓ J ≤ J)) := by
  refine ⟨?_, surjective_tensorRestrictionMap_inf_le_right h.2⟩
  intro x y he
  refine tensorRestrictionMap_ext (k := k) (h.1 ?_) he
  rw [tensorRestrictionMap_inf_sup, tensorRestrictionMap_inf_sup, he]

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
    (tensorBiprodEquiv k E A B 1).injective.subsingleton
  suffices ∀ x : Cohomology S.X₁ 1, x = 0 from
    ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro x
  obtain ⟨z, rfl⟩ := cohomologyδ_surjective hs 0 1 rfl hm x
  rw [← cohomologyδBaseLinear_apply k X]
  apply (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hs 0 z).mpr
  obtain ⟨⟨x, y⟩, rfl⟩ := h z
  exact ⟨_, (map_g_tensorBiprodEquiv_symm x y).trans (sub_eq_add_neg _ _)⟩

end

end AlgebraicGeometry.Scheme.IdealSheafData
