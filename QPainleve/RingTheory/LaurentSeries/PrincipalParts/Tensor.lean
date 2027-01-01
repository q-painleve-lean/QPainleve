/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Simultaneous
public import QPainleve.RingTheory.Pure.Basic
import QPainleve.LinearAlgebra.Pi.Basic
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite
import QPainleve.LinearAlgebra.TensorProduct.Preimage
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic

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

section

variable {R W M : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup M] [Module R M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R⟦X⟧ R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M]
    {g : W →ₗ[R] M} {L : Submodule R⟦X⟧ M}
    (hz : (unitX : R⸨X⸩ˣ) • Set.range g = Set.range g)
    (hg : span R⸨X⸩ (Set.range g) = ⊤) (hL : span R⸨X⸩ (L : Set M) = ⊤)

include hz hg hL

/-- Extending a lattice test amounts to extending its denominator and
testing the extended expansion. -/
theorem baseChange_comap_lattice (S : Type*) [Ring S] [Algebra R S] :
    ((L.restrictScalars R).comap g).baseChange S =
      ((L.restrictScalars R).baseChange S).comap (g.baseChange S) := by
  apply baseChange_comap_of_surjective_mkQ_comp
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.map_mkQ_eq_top, sup_comm]
  exact LinearMap.range_sup_restrictScalars_eq_top_of_span_eq_top hz hg hL

end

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
local notation "C" => Submodule.comap f (Submodule.pi Set.univ (fun i ↦ step(i)))

include hz hf hL

local notation "tests(" S ")" => LinearMap.pi fun i ↦
  Submodule.mkQ (Submodule.baseChange S step(i)) ∘ₗ
    LinearMap.baseChange S (LinearMap.comp (LinearMap.proj i) f)

/-- Simultaneous principal parts still have a common representative after
an arbitrary change of coefficients. -/
theorem surjective_pi_mkQ_comp_proj_baseChange (S : Type*) [Ring S] [Algebra R S] :
    Function.Surjective (tests(S)) :=
  Submodule.surjective_pi_mkQ_comp_baseChange S _
    (LinearMap.surjective_pi_mkQ_comp_proj_of_span_eq_top hz hf hL)

/-- The common kernel of the extended tests is the extended preimage. -/
theorem ker_pi_mkQ_comp_proj_baseChange (S : Type*) [Ring S] [Algebra R S] :
    LinearMap.ker (tests(S)) = (C).baseChange S := by
  rw [ker_pi_mkQ_comp_baseChange S _
    (LinearMap.surjective_pi_mkQ_comp_proj_of_span_eq_top hz hf hL), Submodule.comap_pi_eq_iInf]
  simp only [LinearMap.ker_pi, LinearMap.ker_comp, Submodule.ker_mkQ]

variable [∀ i, Projective R⟦X⟧ (L i)] in
/-- Tensoring with any coefficient module preserves the inclusion of
the joint bound. -/
theorem isPure_subtype_comap_pi_restrictScalars : (C).subtype.IsPure := by
  have := LinearMap.projective_quotient_comap_pi_restrictScalars hz hf hL
  exact isPure_subtype_restrictScalars_of_flat_quotient (R := R) (C)

/-- Tensoring the simultaneous bound gives exactly the simultaneous
bounds in the tensor product, with arbitrary module coefficients. -/
theorem range_lTensor_comap_pi_restrictScalars (V : Type*) [AddCommMonoid V] [Module R V] :
    LinearMap.range ((C).subtype.lTensor V) =
      ⨅ i, LinearMap.range ((row(i)).subtype.lTensor V) := by
  rw [comap_pi_eq_iInf]
  exact range_lTensor_iInf_of_surjective_pi_mkQ V (surjective_pi_mkQ_comap_lattice hz hf hL)

variable (S : Type*) [Semiring S] [Algebra R S]

/-- Scalar extension commutes with the intersection of the tests. -/
theorem baseChange_comap_pi_restrictScalars :
    (C).baseChange S = ⨅ i, (row(i)).baseChange S :=
  baseChange_eq_iInf_of_range_lTensor_eq_iInf
    (range_lTensor_comap_pi_restrictScalars hz hf hL S)

variable [∀ i, Projective R⟦X⟧ (L i)] in
/-- The original intersection tensored with any algebra identifies with
the recomputed intersection of the images, via the canonical tensor map. -/
def comapPiBaseChangeEquiv
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    (hL : ∀ i, span R⸨X⸩ (L i : Set (M i)) = ⊤) :
    S ⊗[R] ↥(C) ≃ₗ[S] ↥(⨅ i, (row(i)).baseChange S) :=
  let : AddCommGroup S := Module.addCommMonoidToAddCommGroup R
  iInfEquivOfEq S (baseChange_comap_pi_restrictScalars hz hf hL S)
    ((isPure_subtype_comap_pi_restrictScalars hz hf hL).lTensor_injective S)

variable [∀ i, Projective R⟦X⟧ (L i)]

/-- On the ambient tensor module the comparison is just extension
of the original inclusion. -/
theorem subtype_comp_comapPiBaseChangeEquiv :
    (⨅ i, (row(i)).baseChange S).subtype ∘ₗ
      (comapPiBaseChangeEquiv S hz hf hL).toLinearMap =
        (C).subtype.baseChange S := by
  let : AddCommGroup S := Module.addCommMonoidToAddCommGroup R
  exact subtype_comp_iInfEquivOfEq S (baseChange_comap_pi_restrictScalars hz hf hL S)
    ((isPure_subtype_comap_pi_restrictScalars hz hf hL).lTensor_injective S)

@[simp] theorem comapPiBaseChangeEquiv_apply_val (x : S ⊗[R] ↥(C)) :
    (comapPiBaseChangeEquiv S hz hf hL x).val = (C).subtype.baseChange S x :=
  DFunLike.congr_fun (subtype_comp_comapPiBaseChangeEquiv hz hf hL S) x

@[simp] theorem subtype_baseChange_comapPiBaseChangeEquiv_symm
    (y : ↥(⨅ i, (row(i)).baseChange S)) :
    (C).subtype.baseChange S ((comapPiBaseChangeEquiv S hz hf hL).symm y) = y.val := by
  rw [← comapPiBaseChangeEquiv_apply_val hz hf hL, LinearEquiv.apply_symm_apply]

end QPainleve.LaurentSeries
