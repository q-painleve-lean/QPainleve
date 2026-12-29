/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris

import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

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

/-- The restriction is induced by tensoring the quotient of structure sheaves with `E`. -/
theorem tensorRestrictionMap_apply (h : I ≤ J)
    (x : Cohomology (E ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionMap k E h x =
      cohomologyMapBaseLinear k X ((tensorLeft E).map (pushforwardSubschemeMap h)) 0 x := by
  rw [tensorRestrictionMap]

/-- Under the identification of zeroth cohomology with sections, restriction acts by the
map of sheaves evaluated on the whole space. -/
theorem cohomologyZeroEquiv_tensorRestrictionMap (h : I ≤ J)
    (x : Cohomology (E ⊗ I.pushforwardSubscheme) 0) :
    cohomologyZeroEquiv _ (tensorRestrictionMap k E h x) =
      ((tensorLeft E).map (pushforwardSubschemeMap h)).app ⊤ (cohomologyZeroEquiv _ x) := by
  rw [tensorRestrictionMap_apply, coe_cohomologyMapBaseLinear,
    cohomologyZeroEquiv_cohomologyMap]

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

/-- Successive restrictions of a section agree with its direct restriction. -/
@[simp]
theorem tensorRestrictionMap_comp_apply (h : I ≤ J) (h' : J ≤ P)
    (x : Cohomology (E ⊗ I.pushforwardSubscheme) 0) :
    tensorRestrictionMap k E h' (tensorRestrictionMap k E h x) =
      tensorRestrictionMap k E (h.trans h') x :=
  DFunLike.congr_fun (tensorRestrictionMap_comp k E h h') x

variable {k E}

local notation "T" => tensorLeft E

private theorem map_comp_apply {A B C : X.Modules} (f : A ⟶ B) (g : B ⟶ C)
    (n : ℕ) (x : Cohomology (E ⊗ A) n) :
    cohomologyMapBaseLinear k X ((T).map g) n (cohomologyMapBaseLinear k X ((T).map f) n x) =
      cohomologyMapBaseLinear k X ((T).map (f ≫ g)) n x := by
  rw [Functor.map_comp, cohomologyMapBaseLinear_comp, LinearMap.comp_apply]

private theorem map_neg {A B : X.Modules} (f : A ⟶ B) (n : ℕ) :
    cohomologyMapBaseLinear k X ((T).map (-f)) n = -cohomologyMapBaseLinear k X ((T).map f) n := by
  apply eq_neg_of_add_eq_zero_left
  rw [← cohomologyMapBaseLinear_add, ← Functor.map_add, neg_add_cancel, Functor.map_zero,
    cohomologyMapBaseLinear_zero]

private theorem eq_zero_of_projections {M N : X.Modules} {n : ℕ}
    (x : Cohomology (E ⊗ (M ⊞ N)) n)
    (h₁ : cohomologyMapBaseLinear k X ((T).map biprod.fst) n x = 0)
    (h₂ : cohomologyMapBaseLinear k X ((T).map biprod.snd) n x = 0) : x = 0 := by
  have h := congrArg (fun f ↦ cohomologyMapBaseLinear k X ((T).map f) n x)
    (biprod.total (X := M) (Y := N))
  rw [Functor.map_add, cohomologyMapBaseLinear_add, LinearMap.add_apply,
    ← map_comp_apply, ← map_comp_apply, h₁, h₂, map_zero, map_zero, add_zero,
    CategoryTheory.Functor.map_id, cohomologyMapBaseLinear_id, LinearMap.id_apply] at h
  exact h.symm

local notation "A" => I.pushforwardSubscheme
local notation "B" => J.pushforwardSubscheme
local notation "res" => tensorRestrictionMap k E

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
  apply sub_eq_zero.mp
  have hi : Injective (cohomologyMapBaseLinear k X S.f 0) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_injective S.f
  apply hi
  erw [map_zero]
  change cohomologyMapBaseLinear k X ((T).map (mayerVietoris I J).f) 0 (x - y) = 0
  apply eq_zero_of_projections (M := A) (N := B) (E := E) (k := k)
  · erw [map_comp_apply, mayerVietoris_f, biprod.lift_fst, map_sub, sub_eq_zero]
    exact h₁
  · erw [map_comp_apply, mayerVietoris_f, biprod.lift_snd, map_neg, LinearMap.neg_apply,
      neg_eq_zero, map_sub, sub_eq_zero]
    exact h₂

/-- Existence of a section on a union with prescribed compatible restrictions. -/
theorem exists_tensorRestrictionMap_eq
    (x : Cohomology (E ⊗ A) 0) (y : Cohomology (E ⊗ B) 0)
    (h : res le_sup_left x = res le_sup_right y) :
    ∃ z : Cohomology (E ⊗ (I ⊓ J).pushforwardSubscheme) 0,
      res inf_le_left z = x ∧ res inf_le_right z = y := by
  have hs := (shortExact_mayerVietoris I J).map_of_exact T
  -- The second summand of the first Mayer–Vietoris map carries a minus sign.
  let w := cohomologyMapBaseLinear k X ((T).map (biprod.inl : A ⟶ A ⊞ B)) 0 x -
    cohomologyMapBaseLinear k X ((T).map biprod.inr) 0 y
  have hw : cohomologyMapBaseLinear k X ((T).map (mayerVietoris I J).g) 0 w = 0 := by
    unfold w
    erw [map_sub, map_comp_apply, map_comp_apply, mayerVietoris_g, biprod.inl_desc,
      biprod.inr_desc, sub_eq_zero]
    exact h
  obtain ⟨z, hz⟩ := (exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear k X hs 0 w).mp hw
  change cohomologyMapBaseLinear k X ((T).map (mayerVietoris I J).f) 0 z = w at hz
  refine ⟨z, ?_, ?_⟩
  · have hh := congrArg (cohomologyMapBaseLinear k X
      ((T).map (biprod.fst : A ⊞ B ⟶ A)) 0) hz
    unfold w at hh
    erw [map_comp_apply, mayerVietoris_f, biprod.lift_fst, map_sub, map_comp_apply, map_comp_apply,
      biprod.inl_fst, biprod.inr_fst, Functor.map_zero, cohomologyMapBaseLinear_zero,
      LinearMap.zero_apply, sub_zero, CategoryTheory.Functor.map_id,
      cohomologyMapBaseLinear_id] at hh
    exact hh
  · have hh := congrArg (cohomologyMapBaseLinear k X
      ((T).map (biprod.snd : A ⊞ B ⟶ B)) 0) hz
    unfold w at hh
    erw [map_comp_apply, mayerVietoris_f, biprod.lift_snd, map_neg, LinearMap.neg_apply,
      map_sub, map_comp_apply, map_comp_apply, biprod.inl_snd, biprod.inr_snd,
      Functor.map_zero, cohomologyMapBaseLinear_zero, LinearMap.zero_apply, zero_sub,
      CategoryTheory.Functor.map_id, cohomologyMapBaseLinear_id, neg_inj] at hh
    exact hh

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
  have he := exact_cohomologyδBaseLinear_cohomologyMapBaseLinear k X hs 0 1 rfl
  suffices ∀ x : Cohomology S.X₁ 1, x = 0 from
    ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro x
  have hx : cohomologyMapBaseLinear k X S.f 1 x = 0 := by
    apply eq_zero_of_projections (M := A) (N := B) (E := E) (k := k)
    · exact h₁.elim _ _
    · exact h₂.elim _ _
  obtain ⟨z, rfl⟩ := (he x).mp hx
  apply (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k X hs 0 z).mpr
  obtain ⟨⟨x, y⟩, rfl⟩ := h z
  refine ⟨cohomologyMapBaseLinear k X ((T).map (biprod.inl : A ⟶ A ⊞ B)) 0 x -
    cohomologyMapBaseLinear k X ((T).map biprod.inr) 0 y, ?_⟩
  change cohomologyMapBaseLinear k X ((T).map (mayerVietoris I J).g) 0 _ = _
  erw [map_sub, map_comp_apply, map_comp_apply, mayerVietoris_g, biprod.inl_desc,
    biprod.inr_desc, LinearMap.coprod_apply, LinearMap.neg_apply, sub_eq_add_neg]
  rfl

end

end AlgebraicGeometry.Scheme.IdealSheafData
