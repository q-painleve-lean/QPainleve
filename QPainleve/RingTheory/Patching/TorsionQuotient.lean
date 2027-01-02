/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.SpanQuotient
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import QPainleve.Algebra.Module.Torsion.PrimaryComponent
import QPainleve.LinearAlgebra.Span.Image
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.TensorProduct.Quotient.BaseChange
import TauCeti.RingTheory.FormalGlueing.Torsion

/-!
# Transport of submodules with power-torsion quotient

Extension and contraction preserve power torsion of the quotient. If the
scalar map is surjective modulo the parameter, extension recovers any such
submodule from its contraction. If the map induces isomorphisms modulo all
powers of the parameter, the two operations are mutually inverse.
No uniform exponent on the quotient or flatness of the ring map is required.
-/

public noncomputable section

open Submodule TensorProduct
open scoped Pointwise

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} {z : R}
    {P : Submodule R M} {Q : Submodule S N}
    (hf : IsBaseChange S f)
    (hspan : span S (Set.range f) = ⊤)
    (hq : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
      ((Ideal.span {z ^ n}).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (hs : Function.Surjective (Ideal.quotientMap
      ((Ideal.span {z}).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (hp : Module.IsTorsion' (M ⧸ P) (Submonoid.powers z))
    (he : span S (f '' P) = Q)

local notation "g" => LinearMap.toSemilinearMapOfCompHom (σ := algebraMap R S) f
  (fun a x ↦ Eq.symm (IsScalarTower.algebraMap_smul S a x))

namespace IsBaseChange

section

variable {I : Ideal R} (hi : Function.Bijective (Ideal.quotientMap
    (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (ht : Module.IsTorsionBySet R (M ⧸ P) I)

/-- A scalar isomorphism modulo an ideal suffices for quotients killed by that ideal. -/
def quotientEquivOfIsTorsionBySet : (M ⧸ P) ≃ₗ[R] (N ⧸ Q) :=
  hf.quotientEquivOfBijective he (TauCeti.tensorProduct_mk_bijective_of_isTorsionBySet hi ht)

@[simp] theorem quotientEquivOfIsTorsionBySet_mk (x : M) :
    hf.quotientEquivOfIsTorsionBySet he hi ht (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f x) := by
  exact hf.quotientEquivOfBijective_mk he _ x

/-- The comparison respects nested submodules, even for different annihilating ideals. -/
theorem quotientEquivOfIsTorsionBySet_factor {P' : Submodule R M} {Q' : Submodule S N}
    {J : Ideal R} (he' : span S (f '' P') = Q')
    (hj : Function.Bijective (Ideal.quotientMap
      (J.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (ht' : Module.IsTorsionBySet R (M ⧸ P') J) (h : P ≤ P') (k : Q ≤ Q') (x : M ⧸ P) :
    hf.quotientEquivOfIsTorsionBySet he' hj ht' (factor h x) =
      factor k (hf.quotientEquivOfIsTorsionBySet he hi ht x) :=
  hf.quotientEquivOfBijective_factor he _ he' _ h k x

include hf hi ht in
theorem comap_span_image_eq_of_isTorsionBySet :
    ((span S (f '' P)).restrictScalars R).comap f = P := by
  exact hf.comap_span_image_eq_of_injective
    (TauCeti.tensorProduct_mk_bijective_of_isTorsionBySet hi ht).1

/-- Original and extended conditions cut out the very same submodule
of classes modulo any submodule with quotient annihilated by the ideal. -/
theorem map_quotientEquivOfIsTorsionBySet_map_mkQ (A : Submodule R M) :
    (A.map P.mkQ).map (hf.quotientEquivOfIsTorsionBySet he hi ht).toLinearMap =
      ((span S (f '' A)).map Q.mkQ).restrictScalars R := by
  let e := hf.quotientEquivOfIsTorsionBySet he hi ht
  have hs : span S (f '' (P ⊔ A : Submodule R M)) =
      Q ⊔ span S (f '' A) := by
    rw [← he]
    simpa only [LinearMap.coe_toSemilinearMapOfCompHom] using
      (g).gc_span_image_comap.l_sup (a₁ := P) (a₂ := A)
  have hc : ((Q ⊔ span S (f '' A)).restrictScalars R).comap f = P ⊔ A := by
    rw [← hs]
    apply hf.comap_span_image_eq_of_isTorsionBySet hi
    exact (Module.isTorsionBySet_quotient_iff _ _).mpr fun x z hz ↦
      mem_sup_left ((Module.isTorsionBySet_quotient_iff _ _).mp ht x z hz)
  ext y
  obtain ⟨a, rfl⟩ := e.surjective y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  change e (Submodule.Quotient.mk x) ∈ (A.map P.mkQ).map e.toLinearMap ↔
    e (Submodule.Quotient.mk x) ∈ (span S (f '' A)).map Q.mkQ
  rw [mem_map_equiv, LinearEquiv.symm_apply_apply,
    show e (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f x) from hf.quotientEquivOfIsTorsionBySet_mk he hi ht x]
  change x ∈ (A.map P.mkQ).comap P.mkQ ↔
    f x ∈ ((span S (f '' A)).map Q.mkQ).comap Q.mkQ
  rw [comap_map_mkQ, comap_map_mkQ, ← hc]
  rfl

end

include hf in
/-- Contraction recovers every submodule whose quotient is `I`-primary when
scalars induce isomorphisms modulo every power of `I`. -/
theorem comap_span_image_eq_of_primaryComponent_eq_top {I : Ideal R}
    (hI : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
      ((I ^ n).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (hp : I.primaryComponent (M ⧸ P) = ⊤) :
    ((span S (f '' P)).restrictScalars R).comap f = P :=
  hf.comap_span_image_eq_of_injective
    (TauCeti.tensorProduct_mk_bijective_of_forall_quotientMap_pow_bijective hI hp).1

include hf hq hp in
/-- Contraction recovers every submodule with power-torsion quotient. -/
theorem comap_span_image_eq_of_isTorsion' :
    ((span S (f '' P)).restrictScalars R).comap f = P :=
  hf.comap_span_image_eq_of_injective (TauCeti.tensorProduct_mk_bijective_of_isTorsion' hq hp).1

include hf in
/-- Surjectivity modulo an ideal suffices to find representatives in the
original module modulo any extended submodule whose quotient is `I`-primary. -/
private theorem exists_sub_mem_span_image_aux {I : Ideal R}
    (hI : Function.Surjective (Ideal.quotientMap
      (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (ht : I.primaryComponent (M ⧸ P) = ⊤) (y : N) : ∃ x, f x - y ∈ span S (f '' P) := by
  let e := P.baseChangeQuotientEquiv hf.equiv (N' := span S (f '' P)) (by
    rw [restrictScalars_self, restrictScalars_self, ← hf.span_image_eq_map_baseChange])
  obtain ⟨a, ha⟩ := e.surjective.comp
    (TauCeti.tensorProduct_mk_surjective_of_primaryComponent_eq_top hI ht)
    (Submodule.Quotient.mk y)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P a
  refine ⟨x, (Submodule.Quotient.eq _).mp ?_⟩
  simpa [e, -LinearMap.restrictScalars_self] using ha

end IsBaseChange

private theorem comap_toSemilinearMapOfCompHom (Q : Submodule S N) :
    Q.comap g = (Q.restrictScalars R).comap f := by
  ext x
  simp

namespace LinearMap

variable (f)

include hspan in
/-- A spanning map gives representatives modulo any extended submodule whose
quotient is `I`-primary if scalars lift modulo `I`. -/
theorem exists_sub_mem_span_image {I : Ideal R}
    (hI : Function.Surjective (Ideal.quotientMap
      (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (ht : I.primaryComponent (M ⧸ P) = ⊤) (y : N) : ∃ x, f x - y ∈ span S (f '' P) := by
  have surj : Function.Surjective (f.liftBaseChange S) := by
    rwa [← range_eq_top, range_liftBaseChange, LinearMap.coe_range]
  obtain ⟨v, rfl⟩ := surj y
  obtain ⟨x, hx⟩ := (TensorProduct.isBaseChange R M S).exists_sub_mem_span_image_aux hI ht v
  refine ⟨x, ?_⟩
  have hm := Submodule.mem_map_of_mem (f := f.liftBaseChange S) hx
  simpa [Submodule.map_span, Set.image_image, Function.comp_def] using hm

include hspan in
/-- Submodules whose quotient is `I`-primary are generated by the image of
their contraction once scalars lift modulo `I`. -/
theorem span_image_comap_eq_of_primaryComponent_eq_top {I : Ideal R}
    (hI : Function.Surjective (Ideal.quotientMap
      (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (ht : (I.map (algebraMap R S)).primaryComponent (N ⧸ Q) = ⊤) :
    span S (f '' ((Q.restrictScalars R).comap f)) = Q := by
  let A := (Q.restrictScalars R).comap f
  have h : span S (f '' A) ≤ Q := by
    simpa only [comap_toSemilinearMapOfCompHom, LinearMap.coe_toSemilinearMapOfCompHom]
      using (g).gc_span_image_comap.l_u_le Q
  refine le_antisymm h fun y hy ↦ ?_
  have ht' := (g).primaryComponent_quotient_comap ht
  rw [comap_toSemilinearMapOfCompHom] at ht'
  obtain ⟨x, hx⟩ := f.exists_sub_mem_span_image hspan hI ht' y
  have hm : x ∈ A := (Q.sub_mem_iff_left hy).mp (h hx)
  exact ((span S (f '' A)).sub_mem_iff_right (subset_span ⟨x, hm, rfl⟩)).mp hx

include hspan hs in
/-- Submodules with power-torsion quotient are generated by the image
of their contraction. -/
theorem span_image_comap_eq_of_isTorsion'
    (ht : Module.IsTorsion' (N ⧸ Q) (Submonoid.powers (algebraMap R S z))) :
    span S (f '' ((Q.restrictScalars R).comap f)) = Q :=
  f.span_image_comap_eq_of_primaryComponent_eq_top hspan (I := Ideal.span {z}) hs <| by
    rw [Ideal.map_span, Set.image_singleton]
    exact eq_top_iff'.mpr fun m ↦ (Ideal.mem_primaryComponent_span_singleton_iff _).mpr
      ((isTorsion'_powers_iff _).mp ht m)

end LinearMap

namespace IsBaseChange

/-- Extension and contraction identify the two ordered sets of submodules
whose quotients are primary for an ideal and its extension. -/
def primaryComponentSubmoduleOrderIso {I : Ideal R}
    (hI : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
      ((I ^ n).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map)) :
    {A : Submodule R M // I.primaryComponent (M ⧸ A) = ⊤} ≃o
    {B : Submodule S N // (I.map (algebraMap R S)).primaryComponent (N ⧸ B) = ⊤} where
  toFun A := ⟨span S (f '' A.val),
    by
      have hspan : span S (Set.range g) = ⊤ := by
        simpa only [LinearMap.coe_toSemilinearMapOfCompHom] using hf.span_range_eq_top
      have he : span S (g '' A.val) = span S (f '' A.val) := by
        simp only [LinearMap.coe_toSemilinearMapOfCompHom]
      rw [← he]
      exact (g).primaryComponent_quotient_span_image hspan A.property⟩
  invFun B := ⟨(B.val.restrictScalars R).comap f,
    by
      rw [← comap_toSemilinearMapOfCompHom]
      exact (g).primaryComponent_quotient_comap B.property⟩
  left_inv A := Subtype.ext (hf.comap_span_image_eq_of_primaryComponent_eq_top hI A.property)
  right_inv B := Subtype.ext (f.span_image_comap_eq_of_primaryComponent_eq_top
    hf.span_range_eq_top (pow_one I ▸ (hI 1).2) B.property)
  map_rel_iff' {A B} := by
    change span S (f '' A.val) ≤ span S (f '' B.val) ↔ A.val ≤ B.val
    simpa only [LinearMap.coe_toSemilinearMapOfCompHom, comap_toSemilinearMapOfCompHom,
      hf.comap_span_image_eq_of_primaryComponent_eq_top hI B.property] using
      (g).gc_span_image_comap A.val (span S (f '' B.val))

@[simp] theorem primaryComponentSubmoduleOrderIso_apply {I : Ideal R}
    (hI : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
      ((I ^ n).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map)) (A) :
    (hf.primaryComponentSubmoduleOrderIso hI A).val = span S (f '' A.val) := by rfl

@[simp] theorem primaryComponentSubmoduleOrderIso_symm_apply {I : Ideal R}
    (hI : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
      ((I ^ n).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map)) (B) :
    ((hf.primaryComponentSubmoduleOrderIso hI).symm B).val =
      (B.val.restrictScalars R).comap f := by rfl

/-- Extension and contraction identify the two ordered sets of
submodules with power-torsion quotient. In particular this transports
all nested flags at once. -/
def torsionQuotientSubmoduleOrderIso :
    {A : Submodule R M // Module.IsTorsion' (M ⧸ A) (Submonoid.powers z)} ≃o
    {B : Submodule S N // Module.IsTorsion' (N ⧸ B) (Submonoid.powers (algebraMap R S z))} :=
  let eL : {A : Submodule R M // Module.IsTorsion' (M ⧸ A) (Submonoid.powers z)} ≃o
      {A : Submodule R M // (Ideal.span {z}).primaryComponent (M ⧸ A) = ⊤} :=
    Subtype.orderIso fun A ↦ by
      simp only [eq_top_iff', Ideal.mem_primaryComponent_span_singleton_iff,
        isTorsion'_powers_iff]
  let eR : {B : Submodule S N //
      ((Ideal.span {z}).map (algebraMap R S)).primaryComponent (N ⧸ B) = ⊤} ≃o
      {B : Submodule S N // Module.IsTorsion' (N ⧸ B) (Submonoid.powers (algebraMap R S z))} :=
    Subtype.orderIso fun B ↦ by
      rw [Ideal.map_span, Set.image_singleton]
      simp only [eq_top_iff', Ideal.mem_primaryComponent_span_singleton_iff,
        isTorsion'_powers_iff]
  (eL.trans (hf.primaryComponentSubmoduleOrderIso (I := Ideal.span {z})
    (fun n ↦ Ideal.span_singleton_pow z n ▸ hq n))).trans eR

@[simp] theorem torsionQuotientSubmoduleOrderIso_apply (A) :
    (hf.torsionQuotientSubmoduleOrderIso hq A).val = span S (f '' A.val) := by rfl

@[simp] theorem torsionQuotientSubmoduleOrderIso_symm_apply (B) :
    ((hf.torsionQuotientSubmoduleOrderIso hq).symm B).val =
      (B.val.restrictScalars R).comap f := by rfl

end IsBaseChange
