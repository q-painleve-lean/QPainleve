/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
import TauCeti.AlgebraicGeometry.CartierDivisor.BoundarySequence

/-!
# The Picard quotient in open excision

Restriction to an open subscheme of a locally factorial, integral Noetherian scheme
identifies its Picard group with the quotient by the prime divisors in the complement.
This bundles Tau Ceti's `pullback_surjective_of_isOpenImmersion` and
`pullback_eq_one_iff_mem_closure_of_isOpenImmersion` into an equivalence, with
the restriction formula on representatives.
-/

public noncomputable section

open TauCeti.AlgebraicGeometry LineBundleClass TopologicalSpace

namespace AlgebraicGeometry.Scheme.Opens

universe u

variable {X : Scheme.{u}}

section Span

variable [IsLocallyNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- The span in the additive Picard group of the prime divisor classes whose generic
points lie outside the open. -/
def primeDivisorSpanCompl (U : X.Opens) : Submodule ℤ (Additive (LineBundleClass X)) :=
  Submodule.span ℤ (Additive.toMul ⁻¹'
    {primeDivisorClass x | (x : CodimensionOnePoint X) (_ : (x : X) ∉ U)})

/-- A family enumerating the codimension-one points outside an open generates its
complementary prime-divisor span. -/
theorem primeDivisorSpanCompl_eq_span_of_mem_iff {ι : Type*} (U : X.Opens)
    (η : ι → CodimensionOnePoint X)
    (h : ∀ x : CodimensionOnePoint X, (x : X) ∉ U ↔ x ∈ Set.range η) :
    U.primeDivisorSpanCompl =
      Submodule.span ℤ (Set.range fun j ↦ Additive.ofMul (primeDivisorClass (η j))) := by
  rw [primeDivisorSpanCompl]
  apply congrArg (Submodule.span ℤ)
  apply Set.ext
  intro a
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, rfl⟩ := (h x).mp hx
    exact Set.mem_range_self j
  · rintro ⟨j, rfl⟩
    exact ⟨η j, (h _).mpr (Set.mem_range_self j), rfl⟩

/-- If the complement is the union of the closures of a family of codimension-one points,
the classes of that family generate its boundary span. -/
theorem primeDivisorSpanCompl_eq_span_of_iUnion_closure {ι : Type*} (U : X.Opens)
    (η : ι → CodimensionOnePoint X) (h : (U : Set X)ᶜ = ⋃ j, closure {(η j : X)}) :
    U.primeDivisorSpanCompl =
      Submodule.span ℤ (Set.range fun j ↦ Additive.ofMul (primeDivisorClass (η j))) := by
  apply U.primeDivisorSpanCompl_eq_span_of_mem_iff η
  intro x
  constructor
  · intro hx
    have hx' : (x : X) ∈ (U : Set X)ᶜ := hx
    rw [h, Set.mem_iUnion] at hx'
    obtain ⟨j, hj⟩ := hx'
    have he := CodimensionOnePoint.eq_of_specializes (specializes_iff_mem_closure.mpr hj)
    exact ⟨j, he⟩
  · rintro ⟨j, rfl⟩
    have hj : (η j : X) ∈ (U : Set X)ᶜ :=
      h ▸ Set.mem_iUnion.mpr ⟨j, subset_closure (Set.mem_singleton _)⟩
    exact hj

end Span

variable [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- A Picard class lies in the span of the complementary prime divisors exactly when its
restriction to the open is trivial. -/
theorem mem_primeDivisorSpanCompl_iff (U : X.Opens) (a : LineBundleClass X) :
    Additive.ofMul a ∈ U.primeDivisorSpanCompl ↔ pullback U.ι a = 1 := by
  rw [← Submodule.mem_toAddSubgroup, primeDivisorSpanCompl,
    Submodule.span_int_eq_addSubgroupClosure, ← Subgroup.toAddSubgroup_closure,
    Additive.mem_toAddSubgroup, toMul_ofMul]
  simpa only [Scheme.Opens.range_ι, SetLike.mem_coe] using
    (pullback_eq_one_iff_mem_closure_of_isOpenImmersion U.ι (a := a)).symm

private theorem ker_pullback_opens_ι (U : X.Opens) :
    LinearMap.ker (pullbackHom U.ι).toAdditive.toIntLinearMap = U.primeDivisorSpanCompl := by
  ext a
  rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply,
    pullbackHom_apply, ← toMul_eq_one, toMul_ofMul]
  exact (U.mem_primeDivisorSpanCompl_iff a.toMul).symm

/-- Restriction identifies the Picard group modulo the prime divisor classes outside an open
with the Picard group of the open. -/
def quotientPrimeDivisorSpanComplEquiv (U : X.Opens) :
    (Additive (LineBundleClass X) ⧸ primeDivisorSpanCompl U) ≃ₗ[ℤ]
      Additive (LineBundleClass U) :=
  (Submodule.quotEquivOfEq _ _ (ker_pullback_opens_ι U).symm).trans
    ((pullbackHom U.ι).toAdditive.toIntLinearMap.quotKerEquivOfSurjective
      (fun a ↦ by
        obtain ⟨b, hb⟩ := pullback_surjective_of_isOpenImmersion U.ι a.toMul
        exact ⟨Additive.ofMul b, by
          simpa only [AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply,
            pullbackHom_apply, toMul_ofMul, ofMul_toMul] using congrArg Additive.ofMul hb⟩))

/-- The open excision equivalence restricts a line bundle representative to the open. -/
@[simp]
theorem quotientPrimeDivisorSpanComplEquiv_mk (U : X.Opens) (a : LineBundleClass X) :
    quotientPrimeDivisorSpanComplEquiv U (Submodule.Quotient.mk (Additive.ofMul a)) =
      Additive.ofMul (pullback U.ι a) := by
  rw [quotientPrimeDivisorSpanComplEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).trans (by
    simp only [AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply,
      pullbackHom_apply, toMul_ofMul])

end AlgebraicGeometry.Scheme.Opens

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

variable {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [IsIntegral Y] [IsNoetherian Y]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

/-- Over an open where `f` is an isomorphism, the pullback of a prime divisor class
and the class of its strict transform have the same restriction. -/
theorem pullback_primeDivisorClass_sub_mem_primeDivisorSpanCompl
    (f : Y ⟶ X) (U : X.Opens) [IsIso (f ∣_ U)]
    (x : CodimensionOnePoint X) (y : CodimensionOnePoint Y)
    (hy : f y = x) (hxU : (x : X) ∈ U) :
    Additive.ofMul (pullback f (primeDivisorClass x)) - Additive.ofMul (primeDivisorClass y) ∈
      (f ⁻¹ᵁ U).primeDivisorSpanCompl := by
  let V := f ⁻¹ᵁ U
  obtain ⟨p, hp⟩ := (CodimensionOnePoint.mem_range_mapOfIsOpenImmersion V.ι).mpr
    ⟨⟨y, f.mem_preimage.mpr (hy.symm ▸ hxU)⟩, rfl⟩
  have hpy : V.ι p.val = y.val := by
    simpa only [CodimensionOnePoint.coe_mapOfIsOpenImmersion] using congrArg Subtype.val hp
  have hq : CodimensionOnePoint.mapOfIsOpenImmersion U.ι
      (CodimensionOnePoint.mapOfIsOpenImmersion (f ∣_ U) p) = x := by
    apply Subtype.ext
    rw [← CodimensionOnePoint.mapOfIsOpenImmersion_comp,
      CodimensionOnePoint.coe_mapOfIsOpenImmersion, morphismRestrict_ι,
      Scheme.Hom.comp_apply, hpy, hy]
  rw [← ofMul_div, V.mem_primeDivisorSpanCompl_iff, ← pullbackHom_apply, map_div, div_eq_one]
  simp only [pullbackHom_apply]
  let := U.ι.isDomain_stalk_of_isOpenImmersion
  let := U.ι.uniqueFactorizationMonoid_stalk_of_isOpenImmersion
  rw [pullback_comp, ← morphismRestrict_ι, ← pullback_comp, ← hq,
    pullback_primeDivisorClass_mapOfIsOpenImmersion U.ι,
    pullback_primeDivisorClass_mapOfIsOpenImmersion (f ∣_ U), ← hp,
    pullback_primeDivisorClass_mapOfIsOpenImmersion V.ι]

/-- If a morphism is an isomorphism over an open, its pullback identifies the Picard
quotients by the complementary prime divisors. -/
def quotientPrimeDivisorSpanComplEquiv (f : Y ⟶ X) (U : X.Opens) [IsIso (f ∣_ U)] :
    (Additive (LineBundleClass X) ⧸ U.primeDivisorSpanCompl) ≃ₗ[ℤ]
      (Additive (LineBundleClass Y) ⧸ (f ⁻¹ᵁ U).primeDivisorSpanCompl) :=
  U.quotientPrimeDivisorSpanComplEquiv.trans
    (((pullbackEquiv (asIso (f ∣_ U))).toAdditive.toIntLinearEquiv).trans
      (f ⁻¹ᵁ U).quotientPrimeDivisorSpanComplEquiv.symm)

/-- On representatives the equivalence is induced by pullback along the given morphism. -/
@[simp]
theorem quotientPrimeDivisorSpanComplEquiv_mk (f : Y ⟶ X) (U : X.Opens)
    [IsIso (f ∣_ U)] (a : LineBundleClass X) :
    f.quotientPrimeDivisorSpanComplEquiv U (Submodule.Quotient.mk (Additive.ofMul a)) =
      Submodule.Quotient.mk (Additive.ofMul (pullback f a)) := by
  apply (f ⁻¹ᵁ U).quotientPrimeDivisorSpanComplEquiv.injective
  simp [quotientPrimeDivisorSpanComplEquiv, pullback_comp, morphismRestrict_ι]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open TauCeti.AlgebraicGeometry.SchemeWeilDivisor (orderAt_apply)

universe u

variable {X U : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- The class of a finite sum of prime divisors is the corresponding sum of their classes. -/
theorem weilToLineBundleClassHom_pushforward_apply {ι : Type*} [Fintype ι]
    (η : ι → CodimensionOnePoint X) (a : ι → ℤ) :
    weilToLineBundleClassHom X
        (WeilDivisor.pushforward η ((Finsupp.linearEquivFunOnFinite ℤ ℤ ι).symm a)) =
      ∑ i, a i • Additive.ofMul (primeDivisorClass (η i)) := by
  rw [← Finsupp.univ_sum_single ((Finsupp.linearEquivFunOnFinite ℤ ℤ ι).symm a)]
  simp [WeilDivisor.pushforward_apply, primeDivisorClass_def]

/-- The Picard group is generated by a finite family enumerating the codimension-one
points outside an open subscheme with trivial Picard group. -/
theorem surjective_weilToLineBundleClassHom_of_complement
    {ι : Type*} [Finite ι] (j : U ⟶ X) [IsOpenImmersion j]
    [Subsingleton (LineBundleClass U)] (η : ι → CodimensionOnePoint X)
    (hη : Set.range η = {x | x.val ∉ Set.range j}) :
    Function.Surjective ((weilToLineBundleClassHom X).comp
      ((WeilDivisor.pushforward η).comp
        (Finsupp.linearEquivFunOnFinite ℤ ℤ ι).symm.toLinearMap.toAddMonoidHom)) := by
  intro L
  have h : LineBundleClass.pullback j.opensRange.ι L.toMul = 1 := by
    rw [← j.isoOpensRange_inv_comp, ← pullback_comp,
      Subsingleton.elim (LineBundleClass.pullback j _) 1]
    exact pullback_one _
  obtain ⟨D, hD⟩ := (exact_weilToLineBundleClassHom_pullbackHom (U := j.opensRange) (D := η)
    (fun x ↦ by rw [hη]; rfl) L).mp
    (congrArg Additive.ofMul ((pullbackHom_apply _ _).trans h))
  exact ⟨Finsupp.linearEquivFunOnFinite ℤ ℤ ι D, by simpa using hD⟩

/-- Relations among the classes of complementary prime divisors are exact if principal
divisors supported in the complement have precisely the prescribed coefficient vectors. -/
theorem exact_weilToLineBundleClassHom_of_complement
    {ι M : Type*} [Finite ι] [IsIntegral U] [IsLocallyNoetherian U]
    (j : U ⟶ X) [IsOpenImmersion j] (η : ι → CodimensionOnePoint X)
    (hinj : Function.Injective η) (hη : Set.range η = {x | x.val ∉ Set.range j})
    (v : M → (ι → ℤ))
    (hprincipal : ∀ m, (WeilDivisor.pushforward η
      ((Finsupp.linearEquivFunOnFinite ℤ ℤ ι).symm (v m))) ∈
        (WeilDivisor.OrderSystem.ofScheme X).principalSubgroup)
    (hcoeff : ∀ f : X.functionFieldˣ,
      (∀ y : CodimensionOnePoint U, U.ord (j.functionFieldMap (f : X.functionField)) y.val = 0) →
        ∃ m, ∀ i, X.ord (f : X.functionField) (η i).val = v m i) :
    Function.Exact v ((weilToLineBundleClassHom X).comp
      ((WeilDivisor.pushforward η).comp
        (Finsupp.linearEquivFunOnFinite ℤ ℤ ι).symm.toLinearMap.toAddMonoidHom)) := by
  refine fun a ↦ ⟨fun ha ↦ ?_, ?_⟩
  · have : Nonempty j.opensRange := ⟨⟨_, Set.mem_range_self (genericPoint U)⟩⟩
    obtain ⟨f, hf⟩ := (Scheme.exact_unitBoundaryDivisor_weilToLineBundleClassHom X hinj
      (U := j.opensRange) (fun x ↦ by rw [hη]; rfl) _).mp ha
    obtain ⟨m, hm⟩ := hcoeff (Scheme.regularUnitToFunctionField X j.opensRange f.toMul) fun y ↦ by
      rw [j.ord_functionFieldMap_of_isIso_stalkMap,
        ← CodimensionOnePoint.coe_mapOfIsOpenImmersion j]
      exact (SchemeWeilDivisor.orderAt_apply _ (Additive.ofMul _)).symm.trans
        (SchemeWeilDivisor.orderAt_regularUnitToFunctionField _ f.toMul _
          (by rw [CodimensionOnePoint.coe_mapOfIsOpenImmersion j y]; exact Set.mem_range_self _))
    refine ⟨m, funext fun i ↦ (hm i).symm.trans ?_⟩
    rw [Scheme.regularUnitToFunctionField_apply]
    exact (Scheme.coeff_unitBoundaryDivisor X _ hinj f.toMul i).symm.trans
      (congrArg (WeilDivisor.coeff · i) hf)
  · rintro ⟨m, rfl⟩
    exact (ker_weilToLineBundleClassHom (X := X)).ge (hprincipal m)

/-- Restriction identifies the Picard groups across a complement of codimension
at least two on a locally factorial integral Noetherian scheme. -/
theorem pullback_bijective_of_forall_mem_range (j : U ⟶ X) [IsOpenImmersion j]
    (hj : ∀ p : CodimensionOnePoint X, (p : X) ∈ Set.range j) :
    Function.Bijective (pullback j) := by
  refine ⟨?_, pullback_surjective_of_isOpenImmersion j⟩
  rw [← show ⇑(pullbackHom j) = pullback j from funext (pullbackHom_apply j)]
  apply (injective_iff_map_eq_one (pullbackHom j)).mpr
  intro a he
  rw [pullbackHom_apply] at he
  simpa [hj] using (pullback_eq_one_iff_mem_closure_of_isOpenImmersion j).mp he

end TauCeti.AlgebraicGeometry.LineBundleClass
