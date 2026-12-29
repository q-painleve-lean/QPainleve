/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.LocalizedModule.Away.Index
public import QPainleve.Algebra.Module.LinearMap.Gluing
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import QPainleve.LinearAlgebra.End.TwistedCommute.Determinant
import TauCeti.Algebra.Module.LinearMap.Index

/-!
# Signs of ray indices

At a geometric point the forward arrows on a ray compose to multiplication
by the normal parameter. Their total cokernel minus kernel is the dimension
of one step of the localization image. Individual arrows need not be injective.

The kernel of the gluing difference contains each localization kernel. If
all ray indices vanish, every element of the torus module lifts to a global
section. Finiteness of global sections and a pair of quantum torus generators
then force the torus module to vanish for a twist of infinite order.
-/

public section

open Function LinearMap Module Submodule

namespace QPainleve.ToricQConnection

universe u

/-- The linear data used to compute the index of a ray. The commutative
algebra can be the polynomial algebra in the normal parameter alone. Its
action on the torus module is local to this ray. The closing identification
is linear over the ground field, so it accommodates a twist at the endpoint. -/
structure LocalizedRay (K R W : Type*) [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] where
  /-- Number of marked edges. -/
  length : ℕ
  /-- Vertex spaces, including both endpoints. -/
  vertex : Fin (length + 1) → ModuleCat.{u} K
  /-- Forward arrows, in order from the base to the twisted endpoint. -/
  edge : ∀ i : Fin length, vertex i.succ →ₗ[K] vertex i.castSucc
  /-- Identification of endpoint spaces after forgetting the twist. -/
  close : vertex 0 ≃ₗ[K] vertex (Fin.last length)
  /-- Action of the parameter algebra at the base. -/
  [baseModule : Module R (vertex 0)]
  /-- Compatibility at the base. -/
  [baseTower : IsScalarTower K R (vertex 0)]
  /-- Action of the parameter algebra on the torus module. -/
  [torusModule : Module R W]
  /-- Compatibility on the torus. -/
  [torusTower : IsScalarTower K R W]
  /-- Normal parameter. -/
  parameter : R
  /-- The forward circuit acts by the normal parameter. -/
  circuit : compFin (fun i ↦ ↥(vertex i)) edge ∘ₗ close.toLinearMap =
    Algebra.lsmul K K (vertex 0) parameter
  /-- Restriction to the torus. -/
  restriction : vertex 0 →ₗ[R] W
  /-- Inverting the parameter gives the torus module. -/
  localized : IsLocalizedModule.Away parameter restriction

namespace LocalizedRay

variable {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] (D : LocalizedRay K R W)

/-- The map to the common torus module over the ground field. -/
def toTorus : D.vertex 0 →ₗ[K] W :=
  letI := D.baseModule
  letI := D.baseTower
  letI := D.torusModule
  letI := D.torusTower
  D.restriction.restrictScalars K

@[simp] theorem toTorus_apply (x : D.vertex 0) :
    letI := D.baseModule
    letI := D.torusModule
    D.toTorus x = D.restriction x := by rfl

/-- Sum of the Euler characteristics of the edge cofibers on this ray. -/
noncomputable def multiplicity : ℤ := ∑ i, -(D.edge i).index

theorem multiplicity_def : D.multiplicity = ∑ i, -(D.edge i).index := by rfl

/-- Both cohomology groups of each edge cofiber are finite. -/
def FiniteEdges : Prop :=
  ∀ i, Module.Finite K (ker (D.edge i)) ∧ Module.Finite K (D.vertex i.castSucc ⧸ range (D.edge i))

theorem finiteEdges_iff :
    D.FiniteEdges ↔ ∀ i, Module.Finite K (ker (D.edge i)) ∧
      Module.Finite K (D.vertex i.castSucc ⧸ range (D.edge i)) := Iff.rfl

/-- The sum of the signed edge contributions is the dimension of one step
on the localization image. This computes the sum without choosing a
complement to the torsion in the base vertex. -/
theorem finite_and_multiplicity_eq_finrank (hf : D.FiniteEdges)
    [Module.Finite K (ker D.toTorus)] :
    letI := D.baseModule
    letI := D.baseTower
    letI := D.torusModule
    letI := D.torusTower
    letI : AddCommGroup (range D.restriction) :=
      inferInstanceAs (AddCommGroup ((range D.restriction).restrictScalars K))
    let Q := range D.restriction ⧸ range (Algebra.lsmul K K (range D.restriction) D.parameter)
    Module.Finite K Q ∧ D.multiplicity = finrank K Q := by
  let := D.baseModule
  let := D.baseTower
  let := D.torusModule
  let := D.torusTower
  let := D.localized
  let : AddCommGroup (range D.restriction) :=
      inferInstanceAs (AddCommGroup ((range D.restriction).restrictScalars K))
  obtain ⟨-, hc, hi⟩ := finite_and_index_compFin (fun i ↦ ↥(D.vertex i)) D.edge
    (fun i ↦ (hf i).1) (fun i ↦ (hf i).2)
  have hr : range D.close.toLinearMap = ⊤ := range_eq_top.mpr D.close.surjective
  have : Module.Finite K (D.vertex 0 ⧸ range (Algebra.lsmul K K (D.vertex 0) D.parameter)) := by
    rw [← D.circuit, range_comp_of_range_eq_top _ hr]
    exact hc
  have : Module.Finite K (ker (D.restriction.restrictScalars K)) :=
    inferInstanceAs (Module.Finite K (ker D.toTorus))
  obtain ⟨hfin, hd⟩ := IsLocalizedModule.Away.finite_and_neg_index_lsmul D.restriction D.parameter K
  rw [← D.circuit, index_comp_equiv, hi] at hd
  exact ⟨hfin, by rw [multiplicity, Finset.sum_neg_distrib, hd]; rfl⟩

/-- On one ray, a finite localization kernel suffices for nonnegativity and
the surjectivity criterion, independently of any gluing data. -/
theorem multiplicity_nonneg_and_eq_zero_iff_of_finite_ker (hf : D.FiniteEdges)
    [Module.Finite K (ker D.toTorus)] :
    0 ≤ D.multiplicity ∧ (D.multiplicity = 0 ↔ Surjective D.toTorus) := by
  let := D.baseModule
  let := D.baseTower
  let := D.torusModule
  let := D.torusTower
  let := D.localized
  let : AddCommGroup (range D.restriction) :=
      inferInstanceAs (AddCommGroup ((range D.restriction).restrictScalars K))
  obtain ⟨hfin, hd⟩ := D.finite_and_multiplicity_eq_finrank hf
  rw [hd]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  erw [Nat.cast_eq_zero, finrank_zero_iff, Submodule.Quotient.subsingleton_iff, range_eq_top]
  exact IsLocalizedModule.Away.surjective_smul_range_iff D.restriction D.parameter

/-- A ray surjects onto a finite-dimensional torus module. No finiteness
of the edges or of the localization kernel is needed. -/
theorem surjective_toTorus_of_finite [Module.Finite K W] : Surjective D.toTorus := by
  let := D.baseModule
  let := D.baseTower
  let := D.torusModule
  let := D.torusTower
  let := D.localized
  have : IsArtinian R W := isArtinian_of_tower K inferInstance
  exact IsLocalizedModule.Away.surjective_of_isArtinian_range D.restriction D.parameter

variable {ι : Type*} (A : ι → LocalizedRay K R W)
    [Module.Finite K (ker (gluingDifference (fun i ↦ (A i).toTorus)))]

/-- Each ray sum is nonnegative. It vanishes exactly when the base surjects
onto its localization. Gluing gives finiteness of the torsion removed in
computing the sum. -/
theorem multiplicity_nonneg_and_eq_zero_iff (i : ι) (hfi : (A i).FiniteEdges) :
    0 ≤ (A i).multiplicity ∧ ((A i).multiplicity = 0 ↔ Surjective (A i).toTorus) := by
  have := isNoetherian_ker_of_gluingDifference (fun i ↦ (A i).toTorus) i
  exact (A i).multiplicity_nonneg_and_eq_zero_iff_of_finite_ker hfi

/-- For a finite-dimensional torus, the index counts its dimension once
and the dimension of each restriction kernel. -/
theorem index_gluingDifference_of_finite [Fintype ι] [Module.Finite K W] :
    (gluingDifference (fun i ↦ (A i).toTorus)).index =
      finrank K W + ∑ i, (finrank K (ker (A i).toTorus) : ℤ) :=
  index_gluingDifference_of_surjective _ fun i ↦ (A i).surjective_toTorus_of_finite

/-- With a finite-dimensional torus, a nonpositive gluing index detects
vanishing of the torus and all base vertices, even for an infinite family. -/
theorem index_gluingDifference_nonpos_iff_of_finite [Module.Finite K W] :
    (gluingDifference (fun i ↦ (A i).toTorus)).index ≤ 0 ↔
      Subsingleton W ∧ ∀ i, Subsingleton ((A i).vertex 0) :=
  index_gluingDifference_nonpos_iff_of_surjective _ fun i ↦ (A i).surjective_toTorus_of_finite

variable (hf : ∀ i, (A i).FiniteEdges)

include hf

/-- Vanishing of every ray sum is equivalent to finite dimension of the torus
module. This criterion does not depend on the order of the twist. -/
theorem forall_multiplicity_eq_zero_iff_finite :
    (∀ i, (A i).multiplicity = 0) ↔ Module.Finite K W := by
  simp_rw [fun i ↦ (multiplicity_nonneg_and_eq_zero_iff A i (hf i)).2]
  exact ⟨finite_of_surjective_of_gluingDifference _, fun _ i ↦ (A i).surjective_toTorus_of_finite⟩

variable [Fintype ι] (h : ι → ℤ) (hh : ∀ i, 0 < h i)

include hh

/-- With positive weights, degree zero detects finite-dimensional torus
modules even when the twist has finite order. -/
theorem sum_mul_multiplicity_eq_zero_iff_finite :
    ∑ i, h i * (A i).multiplicity = 0 ↔ Module.Finite K W := by
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (hh i).le (multiplicity_nonneg_and_eq_zero_iff A i (hf i)).1)]
  simp only [Finset.mem_univ, forall_const, mul_eq_zero, fun i ↦ (hh i).ne', false_or,
    forall_multiplicity_eq_zero_iff_finite A hf]

/-- For positive weights, the weighted sum detects vanishing of the torus module
when it admits two injective generators commuting up to a twist of infinite order. -/
theorem sum_mul_multiplicity_eq_zero_iff_subsingleton
    {q : K} {B U : End K W} (hq : ¬ IsOfFinOrder q)
    (hb : Injective B) (hu : Injective U) (hc : ∀ x, B (U x) = q • U (B x)) :
    ∑ i, h i * (A i).multiplicity = 0 ↔ Subsingleton W := by
  rw [sum_mul_multiplicity_eq_zero_iff_finite A hf h hh]
  exact ⟨fun _ ↦ subsingleton_of_twisted_commute_of_injective hq hb hu hc,
    fun _ ↦ inferInstance⟩

/-- Positive weights and degree zero ensure that every torus element
has a lift at the base of each ray. -/
theorem surjective_toTorus_of_degree_zero
    (hr : ∑ i, h i * (A i).multiplicity = 0) : ∀ i, Surjective (A i).toTorus := by
  have := (sum_mul_multiplicity_eq_zero_iff_finite A hf h hh).mp hr
  exact fun i ↦ (A i).surjective_toTorus_of_finite

/-- In degree zero the Euler characteristic counts the common value and
the independent choices of lifts at the base vertices. In particular
finite-dimensional torus summands are counted even at a root of unity. -/
theorem index_gluingDifference_of_sum_mul_multiplicity_eq_zero
    (hr : ∑ i, h i * (A i).multiplicity = 0) :
    (gluingDifference (fun i ↦ (A i).toTorus)).index =
      finrank K W + ∑ i, (finrank K (ker (A i).toTorus) : ℤ) := by
  have := (sum_mul_multiplicity_eq_zero_iff_finite A hf h hh).mp hr
  exact index_gluingDifference_of_finite A

/-- The nonpositive Euler characteristic test in degree zero: both the
torus module and every base vertex must vanish. This works for the empty
family and requires no quantum commutation law. -/
theorem index_gluingDifference_nonpos_iff_of_sum_mul_multiplicity_eq_zero
    (hr : ∑ i, h i * (A i).multiplicity = 0) :
    (gluingDifference (fun i ↦ (A i).toTorus)).index ≤ 0 ↔
      Subsingleton W ∧ ∀ i, Subsingleton ((A i).vertex 0) := by
  have := (sum_mul_multiplicity_eq_zero_iff_finite A hf h hh).mp hr
  exact index_gluingDifference_nonpos_iff_of_finite A

end LocalizedRay

end QPainleve.ToricQConnection
