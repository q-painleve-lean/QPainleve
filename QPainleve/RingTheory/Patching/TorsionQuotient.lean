/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.SpanQuotient
public import QPainleve.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import QPainleve.LinearAlgebra.Span.Image
import TauCeti.Algebra.Module.LinearMap.CompHom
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

@[simp] theorem quotientEquivOfIsTorsionBySet_symm_mk (x : M) :
    (hf.quotientEquivOfIsTorsionBySet he hi ht).symm (Submodule.Quotient.mk (f x)) =
      Submodule.Quotient.mk x :=
  hf.quotientEquivOfBijective_symm_mk he _ x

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
    let g := f.toSemilinearMapOfCompHom (σ := algebraMap R S)
      (fun a x ↦ (IsScalarTower.algebraMap_smul S a x).symm)
    simpa only [g, LinearMap.coe_toSemilinearMapOfCompHom] using
      (g.gc_span_image_comap.l_sup (a₁ := P) (a₂ := A))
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

include hf hq hp in
/-- Contraction recovers every submodule with power-torsion quotient. -/
theorem comap_span_image_eq_of_isTorsion' :
    ((span S (f '' P)).restrictScalars R).comap f = P := by
  exact hf.comap_span_image_eq_of_injective
    (TauCeti.tensorProduct_mk_bijective_of_isTorsion' hq hp).1

include hf in
/-- Surjectivity modulo an ideal suffices to find representatives in the
original module modulo any extended submodule whose quotient is `I`-primary. -/
private theorem exists_sub_mem_span_image_aux {I : Ideal R}
    (hI : Function.Surjective (Ideal.quotientMap
      (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (ht : I.primaryComponent (M ⧸ P) = ⊤) (y : N) : ∃ x, f x - y ∈ span S (f '' P) := by
  obtain ⟨a, ha⟩ := (hf.spanQuotientEquiv (P := P) rfl).surjective.comp
    (TauCeti.tensorProduct_mk_surjective_of_primaryComponent_eq_top hI ht)
    (Submodule.Quotient.mk y)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P a
  refine ⟨x, (Submodule.Quotient.eq _).mp ?_⟩
  simpa using ha

end IsBaseChange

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

include hspan hs in
/-- Submodules with power-torsion quotient are generated by the image
of their contraction. -/
theorem span_image_comap_eq_of_isTorsion'
    (ht : Module.IsTorsion' (N ⧸ Q) (Submonoid.powers (algebraMap R S z))) :
    span S (f '' ((Q.restrictScalars R).comap f)) = Q := by
  let A := (Q.restrictScalars R).comap f
  have h : span S (f '' A) ≤ Q := span_le.mpr (Set.image_preimage_subset _ _)
  refine le_antisymm h fun y hy ↦ ?_
  let g := f.toSemilinearMapOfCompHom (σ := algebraMap R S)
    (fun a x ↦ (IsScalarTower.algebraMap_smul S a x).symm)
  have hA : Q.comap g = A := by ext x; simp [g, A]
  have ht' : Module.IsTorsion' (M ⧸ A) (Submonoid.powers z) := by
    rw [← hA]
    apply g.isTorsion'_quotient_comap
    rwa [Submonoid.map_powers]
  have hprim : (Ideal.span {z}).primaryComponent (M ⧸ A) = ⊤ :=
    eq_top_iff'.mpr fun m ↦ (Ideal.mem_primaryComponent_span_singleton_iff z).mpr
      ((isTorsion'_powers_iff z).mp ht' m)
  obtain ⟨x, hx⟩ := f.exists_sub_mem_span_image hspan hs hprim y
  have hm : x ∈ A := (Q.sub_mem_iff_left hy).mp (h hx)
  exact ((span S (f '' A)).sub_mem_iff_right (subset_span ⟨x, hm, rfl⟩)).mp hx

end LinearMap

namespace IsBaseChange

/-- Extension and contraction identify the two ordered sets of
submodules with power-torsion quotient. In particular this transports
all nested flags at once. -/
def torsionQuotientSubmoduleOrderIso :
    {A : Submodule R M // Module.IsTorsion' (M ⧸ A) (Submonoid.powers z)} ≃o
    {B : Submodule S N // Module.IsTorsion' (N ⧸ B) (Submonoid.powers (algebraMap R S z))} where
  toFun A := ⟨span S (f '' A.val), by
    let g := f.toSemilinearMapOfCompHom (σ := algebraMap R S)
      (fun a x ↦ (IsScalarTower.algebraMap_smul S a x).symm)
    have hsp : span S (g '' A.val) = span S (f '' A.val) := by
      simp only [g, LinearMap.coe_toSemilinearMapOfCompHom]
    rw [← hsp, ← Submonoid.map_powers]
    exact g.isTorsion'_quotient_span_image
      (by simpa only [g, LinearMap.coe_toSemilinearMapOfCompHom] using hf.span_range_eq_top)
      A.property⟩
  invFun B := ⟨(B.val.restrictScalars R).comap f, by
    let g := f.toSemilinearMapOfCompHom (σ := algebraMap R S)
      (fun a x ↦ (IsScalarTower.algebraMap_smul S a x).symm)
    have hB : B.val.comap g = (B.val.restrictScalars R).comap f := by ext x; simp [g]
    rw [← hB]
    apply g.isTorsion'_quotient_comap
    rw [Submonoid.map_powers]
    exact B.property⟩
  left_inv A := Subtype.ext (hf.comap_span_image_eq_of_isTorsion' hq A.property)
  right_inv B := Subtype.ext (f.span_image_comap_eq_of_isTorsion' hf.span_range_eq_top
    (pow_one z ▸ (hq 1).2) B.property)
  map_rel_iff' {A B} := by
    change span S (f '' A.val) ≤ span S (f '' B.val) ↔ A.val ≤ B.val
    refine ⟨fun h x hx ↦ ?_, fun h ↦ span_mono (Set.image_mono h)⟩
    rw [← hf.comap_span_image_eq_of_isTorsion' hq B.property]
    exact h (subset_span ⟨_, hx, rfl⟩)

@[simp] theorem torsionQuotientSubmoduleOrderIso_apply (A) :
    (hf.torsionQuotientSubmoduleOrderIso hq A).val = span S (f '' A.val) := by rfl

@[simp] theorem torsionQuotientSubmoduleOrderIso_symm_apply (B) :
    ((hf.torsionQuotientSubmoduleOrderIso hq).symm B).val =
      (B.val.restrictScalars R).comap f := by rfl

end IsBaseChange
