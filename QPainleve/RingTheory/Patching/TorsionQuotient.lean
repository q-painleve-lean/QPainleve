/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.SpanQuotient
public import QPainleve.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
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

namespace IsBaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} {z : R}
    {P : Submodule R M} {Q : Submodule S N}
    (hf : IsBaseChange S f)
    (hq : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
      ((Ideal.span {z ^ n}).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (hs : Function.Surjective (Ideal.quotientMap
      ((Ideal.span {z}).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (hp : Module.IsTorsion' (M ⧸ P) (Submonoid.powers z))
    (he : span S (f '' P) = Q)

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
    simp only [hf.span_image_eq_map_baseChange, baseChange_sup, Submodule.map_sup]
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

/-- Scalar extension leaves a power-torsion quotient unchanged, with the
target submodule specified by any presentation of the extended span. -/
def torsionQuotientEquiv : (M ⧸ P) ≃ₗ[R] (N ⧸ Q) :=
  hf.quotientEquivOfBijective he (TauCeti.tensorProduct_mk_bijective_of_isTorsion' hq hp)

@[simp] theorem torsionQuotientEquiv_mk (x : M) :
    hf.torsionQuotientEquiv hq hp he (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := by
  exact hf.quotientEquivOfBijective_mk he _ x

@[simp] theorem torsionQuotientEquiv_symm_mk (x : M) :
    (hf.torsionQuotientEquiv hq hp he).symm (Submodule.Quotient.mk (f x)) =
      Submodule.Quotient.mk x :=
  hf.quotientEquivOfBijective_symm_mk he _ x

include hf hq hp in
/-- Contraction recovers every submodule with power-torsion quotient. -/
theorem comap_span_image_eq_of_isTorsion' :
    ((span S (f '' P)).restrictScalars R).comap f = P := by
  exact hf.comap_span_image_eq_of_injective
    (TauCeti.tensorProduct_mk_bijective_of_isTorsion' hq hp).1

/-- Naturality for nested conditions, in particular the truncation maps
between different orders of jets. -/
theorem torsionQuotientEquiv_factor {P' : Submodule R M} {Q' : Submodule S N}
    (hp' : Module.IsTorsion' (M ⧸ P') (Submonoid.powers z))
    (he' : span S (f '' P') = Q') (h : P ≤ P') (k : Q ≤ Q') (x : M ⧸ P) :
    hf.torsionQuotientEquiv hq hp' he' (factor h x) =
      factor k (hf.torsionQuotientEquiv hq hp he x) := by
  exact hf.quotientEquivOfBijective_factor he _ he' _ h k x

include hf hs hp in
/-- Surjectivity modulo the parameter suffices to find representatives
in the original module modulo the extended submodule. -/
theorem exists_sub_mem_span_image (y : N) : ∃ x, f x - y ∈ span S (f '' P) := by
  have ht : (Ideal.span {z}).primaryComponent (M ⧸ P) = ⊤ :=
    eq_top_iff'.mpr fun m ↦ (Ideal.mem_primaryComponent_span_singleton_iff z).mpr
      ((isTorsion'_powers_iff z).mp hp m)
  obtain ⟨a, ha⟩ := (hf.spanQuotientEquiv (P := P) rfl).surjective.comp
    (TauCeti.tensorProduct_mk_surjective_of_primaryComponent_eq_top hs ht)
    (Submodule.Quotient.mk y)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P a
  refine ⟨x, (Submodule.Quotient.eq _).mp ?_⟩
  simpa using ha

include hf in
/-- Extension preserves torsion of the quotient for any submonoid. -/
theorem isTorsion'_quotient_span_image {T : Submonoid R}
    (ht : Module.IsTorsion' (M ⧸ P) T) :
    Module.IsTorsion' (N ⧸ span S (f '' P)) (Algebra.algebraMapSubmonoid S T) :=
  (hf.spanQuotientEquiv (P := P) rfl).isTorsion'_iff.mp (ht.baseChange S)

include hf hs in
/-- Submodules with power-torsion quotient are generated by the image
of their contraction. -/
theorem span_image_comap_eq_of_isTorsion'
    (ht : Module.IsTorsion' (N ⧸ Q) (Submonoid.powers (algebraMap R S z))) :
    span S (f '' ((Q.restrictScalars R).comap f)) = Q := by
  let A := (Q.restrictScalars R).comap f
  have h : span S (f '' A) ≤ Q := span_le.mpr (Set.image_preimage_subset _ _)
  refine le_antisymm h fun y hy ↦ ?_
  rw [← Submonoid.map_powers] at ht
  obtain ⟨x, hx⟩ := hf.exists_sub_mem_span_image hs (isTorsion'_quotient_comap f ht) y
  have hm : x ∈ A := (Q.sub_mem_iff_left hy).mp (h hx)
  exact ((span S (f '' A)).sub_mem_iff_right (subset_span ⟨x, hm, rfl⟩)).mp hx

/-- Extension and contraction identify the two ordered sets of
submodules with power-torsion quotient. In particular this transports
all nested flags at once. -/
def torsionQuotientSubmoduleOrderIso :
    {A : Submodule R M // Module.IsTorsion' (M ⧸ A) (Submonoid.powers z)} ≃o
    {B : Submodule S N // Module.IsTorsion' (N ⧸ B) (Submonoid.powers (algebraMap R S z))} where
  toFun A := ⟨span S (f '' A.val), by
    rw [← Submonoid.map_powers]
    exact hf.isTorsion'_quotient_span_image A.property⟩
  invFun B := ⟨(B.val.restrictScalars R).comap f, by
    apply isTorsion'_quotient_comap
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact B.property⟩
  left_inv A := Subtype.ext (hf.comap_span_image_eq_of_isTorsion' hq A.property)
  right_inv B := Subtype.ext (hf.span_image_comap_eq_of_isTorsion'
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
