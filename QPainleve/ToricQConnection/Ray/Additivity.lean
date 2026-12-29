/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.Localization
import TauCeti.Algebra.Module.SnakeLemma

/-!
# Weighted ray multiplicities in short exact sequences

For additivity it suffices to compare the circuits at the base vertices.
With positive weights the two strict rank inequalities for a subobject
then detect precisely the nonzero proper images on the torus.
-/

public section

open Function LinearMap Module

namespace QPainleve.ToricQConnection.LocalizedRay

variable {K R S T V W X : Type*} [Field K]
    [CommSemiring R] [Algebra K R] [CommSemiring S] [Algebra K S] [CommSemiring T] [Algebra K T]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

/-- Ray multiplicity is additive in short exact sequences at the base
that intertwine the forward circuits. -/
theorem multiplicity_eq_add_of_exact {A : LocalizedRay K R V} {B : LocalizedRay K S W}
    {C : LocalizedRay K T X} (e : BaseShortExact A B C)
    (ha : A.FiniteEdges) (hb : B.FiniteEdges) (hc : C.FiniteEdges) :
    B.multiplicity = A.multiplicity + C.multiplicity := by
  obtain ⟨_, _, hi⟩ := A.finite_and_multiplicity_eq_neg_index ha
  obtain ⟨-, -, hj⟩ := B.finite_and_multiplicity_eq_neg_index hb
  obtain ⟨_, _, hk⟩ := C.finite_and_multiplicity_eq_neg_index hc
  rw [hi, hj, hk, index_eq_add_of_exact e.exact e.exact e.injective e.surjective
    e.injective e.surjective e.incl_comm e.proj_comm, neg_add]

variable {ι : Type*} [Fintype ι] {A : ι → LocalizedRay K R V}
    {B : ι → LocalizedRay K S W} {C : ι → LocalizedRay K T X}

/-- The weighted rank is additive for arbitrary integral weights. -/
theorem sum_mul_multiplicity_eq_add_of_exact (e : ∀ i, BaseShortExact (A i) (B i) (C i))
    (ha : ∀ i, (A i).FiniteEdges) (hb : ∀ i, (B i).FiniteEdges) (hc : ∀ i, (C i).FiniteEdges)
    (h : ι → ℤ) :
    ∑ i, h i * (B i).multiplicity =
      ∑ i, h i * (A i).multiplicity + ∑ i, h i * (C i).multiplicity := by
  simp_rw [fun i ↦ multiplicity_eq_add_of_exact (e i) (ha i) (hb i) (hc i),
    mul_add, Finset.sum_add_distrib]

/-- With positive weights, the rank detects nontriviality whenever
finite dimension forces the torus module to vanish. -/
theorem sum_mul_multiplicity_pos_iff_nontrivial (A : ι → LocalizedRay K R V)
    [Module.Finite K (ker (gluingDifference (fun i ↦ (A i).toTorus)))]
    (ha : ∀ i, (A i).FiniteEdges) (h : ι → ℤ) (hh : ∀ i, 0 < h i)
    (hv : Module.Finite K V → Subsingleton V) :
    0 < ∑ i, h i * (A i).multiplicity ↔ Nontrivial V := by
  have hn : 0 ≤ ∑ i, h i * (A i).multiplicity :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hh i).le
      (multiplicity_nonneg_and_eq_zero_iff A i (ha i)).1
  rw [lt_iff_le_and_ne, and_iff_right hn, ne_comm, Ne,
    sum_mul_multiplicity_eq_zero_iff_finite A ha h hh,
    show Module.Finite K V ↔ Subsingleton V from ⟨hv, fun _ ↦ inferInstance⟩,
    not_subsingleton_iff_nontrivial]

variable [Module.Finite K (ker (gluingDifference (fun i ↦ (A i).toTorus)))]
    [Module.Finite K (ker (gluingDifference (fun i ↦ (C i).toTorus)))]

/-- In a short exact sequence on the bases and the torus, the subobject
has strictly intermediate weighted rank iff its torus image is nonzero and
proper. The outer terms can have independent vanishing criteria, for
example from injective generators with different twists of infinite order. -/
theorem sum_mul_multiplicity_mem_Ioo_iff_range (e : ∀ i, BaseShortExact (A i) (B i) (C i))
    (ha : ∀ i, (A i).FiniteEdges) (hb : ∀ i, (B i).FiniteEdges) (hc : ∀ i, (C i).FiniteEdges)
    (h : ι → ℤ) (hh : ∀ i, 0 < h i)
    {f : V →ₗ[K] W} {g : W →ₗ[K] X} (hf : Injective f) (hex : Exact f g) (hg : Surjective g)
    (hv : Module.Finite K V → Subsingleton V) (hx : Module.Finite K X → Subsingleton X) :
    ∑ i, h i * (A i).multiplicity ∈ Set.Ioo 0 (∑ i, h i * (B i).multiplicity) ↔
      range f ≠ ⊥ ∧ range f ≠ ⊤ := by
  rw [sum_mul_multiplicity_eq_add_of_exact e ha hb hc, Set.mem_Ioo, lt_add_iff_pos_right,
    sum_mul_multiplicity_pos_iff_nontrivial A ha h hh hv,
    sum_mul_multiplicity_pos_iff_nontrivial C hc h hh hx,
    ← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    (LinearEquiv.ofInjective f hf).toEquiv.subsingleton_congr,
    ← (hex.linearEquivOfSurjective hg).toEquiv.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot, Submodule.Quotient.subsingleton_iff]

/-- Any one ray suffices to test the strict rank inequalities using the
torus map induced by its base inclusion. No compatibility between different
rays' induced maps is needed for this test. -/
theorem sum_mul_multiplicity_mem_Ioo_iff_range_mapTorus
    (e : ∀ i, BaseShortExact (A i) (B i) (C i)) (j : ι)
    (ha : ∀ i, (A i).FiniteEdges) (hb : ∀ i, (B i).FiniteEdges) (hc : ∀ i, (C i).FiniteEdges)
    (h : ι → ℤ) (hh : ∀ i, 0 < h i)
    (hv : Module.Finite K V → Subsingleton V) (hx : Module.Finite K X → Subsingleton X) :
    ∑ i, h i * (A i).multiplicity ∈ Set.Ioo 0 (∑ i, h i * (B i).multiplicity) ↔
      range (mapTorus (A j) (B j) (e j).incl (e j).incl_comm) ≠ ⊥ ∧
      range (mapTorus (A j) (B j) (e j).incl (e j).incl_comm) ≠ ⊤ := by
  obtain ⟨hf, hex, hg⟩ := (e j).mapTorus_exact
  exact sum_mul_multiplicity_mem_Ioo_iff_range e ha hb hc h hh hf hex hg hv hx

end QPainleve.ToricQConnection.LocalizedRay
