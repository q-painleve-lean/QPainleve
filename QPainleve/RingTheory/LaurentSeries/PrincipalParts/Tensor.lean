/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Simultaneous
public import QPainleve.RingTheory.Pure.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import QPainleve.LinearAlgebra.Quotient.Pi.Preimage
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import QPainleve.LinearAlgebra.TensorProduct.Preimage

/-!
# Universal simultaneous cuts on Laurent sections

Each local quotient of sections agrees with the corresponding module
of principal parts. The separate tests have a split diagonal. The joint
cut remains embedded after arbitrary tensor products and is then the
intersection of the individual tests.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise TensorProduct
open TauCeti TauCeti.LaurentSeries Submodule Module

namespace QPainleve.LaurentSeries

variable {R ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {W : Type*} [AddCommGroup W] [Module R W] {f : W →ₗ[R] ∀ i, M i} [Finite ι]
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    {L : ∀ i, Submodule R⟦X⟧ (M i)} (hL : ∀ i, span R⸨X⸩ (L i : Set (M i)) = ⊤)

local notation "step(" i ")" => Submodule.restrictScalars R (L i)
local notation "row(" i ")" => Submodule.comap
  (LinearMap.comp (LinearMap.proj i) f) step(i)
local notation "Δ" => (LinearMap.pi fun i ↦ Submodule.mkQ row(i))
local notation "C" => Submodule.comap f (Submodule.pi Set.univ (fun i ↦ step(i)))

omit [Finite ι] [∀ i, Module R⸨X⸩ (M i)] [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] in
private theorem comap_pi_eq_iInf :
    C = ⨅ i, row(i) := by
  rw [← Submodule.iInf_comap_proj, Submodule.comap_iInf]
  rfl

include hz hf hL

omit [Finite ι] in
private theorem range_proj_comp_sup_lattice (i : ι) :
    LinearMap.range ((LinearMap.proj i).comp f) ⊔ step(i) = ⊤ := by
  let p := (LinearMap.proj i : (∀ a, M a) →ₗ[R⸨X⸩] M i)
  have he : Set.range ((LinearMap.proj i).comp f) = p '' Set.range f := Set.range_comp p f
  apply LinearMap.range_sup_restrictScalars_eq_top_of_span_eq_top _ _
    (hL i)
  · rw [he, ← Set.image_smul_comm p _ _ (fun x ↦ p.map_smul_of_tower _ x), hz]
  · rw [he]
    exact Submodule.span_image_eq_top_of_surjective hf (LinearMap.proj_surjective i)

omit [Finite ι] in
/-- The quotients by the individual tests are projective over the
coefficient ring, including when principal parts have infinite rank. -/
theorem projective_quotient_comap_lattice (i : ι) [Projective R⟦X⟧ (L i)] :
    Projective R (W ⧸ row(i)) := by
  have : Projective R (M i ⧸ step(i)) :=
    projective_quotient_restrictScalars (hL i)
  exact Projective.of_equiv (LinearMap.quotientComapEquivOfSupEqTop _ _
    (range_proj_comp_sup_lattice hz hf hL i)).symm

/-- All individual classes of sections lift to one common section. -/
theorem surjective_pi_mkQ_comap_lattice : Function.Surjective Δ :=
  LinearMap.surjective_pi_mkQ_comap (fun i ↦ (LinearMap.proj (R := R) (φ := M) i).comp f)
    (LinearMap.surjective_pi_mkQ_comp_proj_of_span_eq_top hz hf hL)

variable [∀ i, Projective R⟦X⟧ (L i)] in
/-- Representatives for tuples of individual classes may be chosen
linearly, without choosing bases for the graded pieces. -/
theorem exists_rightInverse_pi_mkQ_comap_lattice :
    ∃ s : (∀ i, W ⧸ row(i)) →ₗ[R] W, Δ ∘ₗ s = LinearMap.id := by
  have (i : ι) := projective_quotient_comap_lattice hz hf hL i
  exact (Δ).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (surjective_pi_mkQ_comap_lattice hz hf hL))

variable [∀ i, Projective R⟦X⟧ (L i)] in
/-- Tensoring with any coefficient module preserves the inclusion of
the joint bound. -/
theorem isPure_subtype_comap_pi_restrictScalars : (C).subtype.IsPure := by
  have (i : ι) := projective_quotient_comap_lattice hz hf hL i
  rw [comap_pi_eq_iInf]
  exact isPure_iInf_of_surjective_pi_mkQ (surjective_pi_mkQ_comap_lattice hz hf hL)

/-- Tensoring the simultaneous bound gives exactly the simultaneous
bounds in the tensor product, with arbitrary module coefficients. -/
theorem range_lTensor_comap_pi_restrictScalars (V : Type*) [AddCommMonoid V] [Module R V] :
    LinearMap.range ((C).subtype.lTensor V) =
      ⨅ i, LinearMap.range ((row(i)).subtype.lTensor V) := by
  rw [comap_pi_eq_iInf]
  exact range_lTensor_iInf_of_surjective_pi_mkQ V (surjective_pi_mkQ_comap_lattice hz hf hL)

variable (S : Type*) [Ring S] [Algebra R S]

omit [Finite ι] in
/-- The extended test on each row can be computed by extending its
denominator and testing the extended expansion. -/
theorem baseChange_comap_lattice (i : ι) :
    (row(i)).baseChange S = ((step(i)).baseChange S).comap
      (((LinearMap.proj i).comp f).baseChange S) := by
  apply baseChange_comap_of_surjective_mkQ_comp
  rw [← LinearMap.range_eq_top, LinearMap.range_comp,
    LinearMap.map_eq_top_iff (LinearMap.range_eq_top.mpr (mkQ_surjective _)), ker_mkQ]
  exact range_proj_comp_sup_lattice hz hf hL i

/-- Scalar extension commutes with the intersection of the tests. -/
theorem baseChange_comap_pi_restrictScalars :
    (C).baseChange S = ⨅ i, (row(i)).baseChange S := by
  rw [comap_pi_eq_iInf]
  exact baseChange_iInf_of_surjective_pi_mkQ S _ (surjective_pi_mkQ_comap_lattice hz hf hL)

variable [∀ i, Projective R⟦X⟧ (L i)] in
/-- The original intersection tensored with any algebra identifies with
the recomputed intersection of the images, via the canonical tensor map. -/
def comapPiBaseChangeEquiv
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    (hL : ∀ i, span R⸨X⸩ (L i : Set (M i)) = ⊤) :
    S ⊗[R] ↥(C) ≃ₗ[S] ↥(⨅ i, (row(i)).baseChange S) :=
  ((C).baseChangeEquivOfInjective
    ((isPure_subtype_comap_pi_restrictScalars hz hf hL).lTensor_injective S)).trans
      (LinearEquiv.ofEq _ _ (baseChange_comap_pi_restrictScalars hz hf hL S))

variable [∀ i, Projective R⟦X⟧ (L i)]

/-- On the ambient tensor module the comparison is just extension
of the original inclusion. -/
theorem subtype_comp_comapPiBaseChangeEquiv :
    (⨅ i, (row(i)).baseChange S).subtype ∘ₗ
      (comapPiBaseChangeEquiv S hz hf hL).toLinearMap =
        (C).subtype.baseChange S := by
  ext x
  simp [comapPiBaseChangeEquiv]

@[simp] theorem comapPiBaseChangeEquiv_apply_val (x : S ⊗[R] ↥(C)) :
    (comapPiBaseChangeEquiv S hz hf hL x).val = (C).subtype.baseChange S x :=
  DFunLike.congr_fun (subtype_comp_comapPiBaseChangeEquiv hz hf hL S) x

@[simp] theorem subtype_baseChange_comapPiBaseChangeEquiv_symm
    (y : ↥(⨅ i, (row(i)).baseChange S)) :
    (C).subtype.baseChange S ((comapPiBaseChangeEquiv S hz hf hL).symm y) = y.val := by
  rw [← comapPiBaseChangeEquiv_apply_val hz hf hL, LinearEquiv.apply_symm_apply]

end QPainleve.LaurentSeries
