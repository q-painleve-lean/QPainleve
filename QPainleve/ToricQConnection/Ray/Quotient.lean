/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.Intersection
import QPainleve.Algebra.Module.LinearMap.Restriction

/-! # Quotient rays and additivity of edge indices -/

public section

open LinearMap Module Submodule

namespace QPainleve.ToricQConnection.LocalizedRay

variable {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] (D : LocalizedRay K R W)

variable (L : letI := D.torusModule; Submodule R W)
    (hL : letI := D.torusModule; ∀ y, D.parameter • y ∈ L → y ∈ L)

local notation "S" => (@Submodule.restrictScalars K R W _ _ _ _ D.torusModule _ D.torusTower L)
local notation "P" => D.intersection S

/-- The quotient by the inverse image of a saturated torus submodule at
every vertex. The torus of this ray is the original torus quotient. -/
noncomputable abbrev quotient : LocalizedRay K R (W ⧸ S) := by
  letI := (algebraMap K R).commSemiringToCommRing
  let := D.baseModule
  let := D.baseTower
  let := D.torusModule
  let := D.torusTower
  let := D.localized
  let e (i : Fin D.length) :=
    (P i.succ).mapQ (P i.castSucc) (D.edge i) (D.intersection_succ S i).le
  let c := Submodule.Quotient.equiv _ _ D.close (D.map_close_intersection L hL)
  refine {
    length := D.length
    vertex := fun j ↦ ModuleCat.of K (D.vertex j ⧸ P j)
    edge := e
    close := c
    baseModule := inferInstanceAs (Module R (D.vertex 0 ⧸ L.comap D.restriction))
    baseTower := inferInstanceAs (IsScalarTower K R (D.vertex 0 ⧸ L.comap D.restriction))
    torusModule := inferInstanceAs (Module R (W ⧸ L))
    torusTower := inferInstanceAs (IsScalarTower K R (W ⧸ L))
    parameter := D.parameter
    circuit := ?_
    restriction := (L.comap D.restriction).mapQ L D.restriction le_rfl
    localized := IsLocalizedModule.mapQ_comap _ D.restriction L
      (isClosed_saturation_powers_iff.mpr hL) }
  have hn := compFin_naturality (X := fun i ↦ ↥(D.vertex i)) D.edge
    (Y := fun i ↦ D.vertex i ⧸ P i) e (fun i ↦ (P i).mkQ) (fun _ ↦ rfl)
  apply Submodule.quot_hom_ext
  intro y
  exact (DFunLike.congr_fun hn (D.close y)).symm.trans
    (congrArg (P 0).mkQ (DFunLike.congr_fun D.circuit y))

@[simp] theorem length_quotient : (D.quotient L hL).length = D.length := rfl

@[simp] theorem parameter_quotient : (D.quotient L hL).parameter = D.parameter := rfl

@[simp] theorem base_smul_quotient_mk (r : R) (x : D.vertex 0) :
    letI := D.baseModule
    letI := (D.quotient L hL).baseModule
    r • (Submodule.Quotient.mk x : (D.quotient L hL).vertex 0) =
      Submodule.Quotient.mk (r • x) := by rfl

@[simp] theorem torus_smul_quotient_mk (r : R) (x : W) :
    letI := D.torusModule
    letI := (D.quotient L hL).torusModule
    r • (Submodule.Quotient.mk x : W ⧸ S) = Submodule.Quotient.mk (r • x) := by rfl

/-- The quotient ray's R-linear restriction sends representatives to their images. -/
@[simp↓] theorem restriction_quotient_mk (x : D.vertex 0) :
    (D.quotient L hL).restriction (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (D.restriction x) := by rfl

@[simp] theorem edge_quotient_mk (i : Fin D.length) (x : D.vertex i.succ) :
    (D.quotient L hL).edge i (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (D.edge i x) := by rfl

@[simp] theorem close_quotient_mk (x : D.vertex 0) :
    (D.quotient L hL).close (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (D.close x) := by rfl

@[simp] theorem close_symm_quotient_mk (x : D.vertex (Fin.last D.length)) :
    (D.quotient L hL).close.symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (D.close.symm x) := by rfl

/-- Computing a torus value commutes with the vertex quotient. -/
@[simp] theorem vertexToTorus_quotient_mk (j : Fin (D.length + 1)) (x : D.vertex j) :
    (D.quotient L hL).vertexToTorus j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (D.vertexToTorus j x) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [vertexToTorus_succ, vertexToTorus_succ, comp_apply, comp_apply]
    exact ih (D.edge i x)

/-- The base restriction on the quotient ray is induced by the original one. -/
@[simp↓] theorem toTorus_quotient_mk (x : D.vertex 0) :
    (D.quotient L hL).toTorus (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (D.toTorus x) := by
  rw [← vertexToTorus_zero, vertexToTorus_quotient_mk, vertexToTorus_zero]

/-- The vertex map on a quotient is induced by the original vertex map. -/
theorem vertexToTorus_quotient (j : Fin (D.length + 1)) :
    (D.quotient L hL).vertexToTorus j = (P j).mapQ S (D.vertexToTorus j) le_rfl :=
  (Submodule.mapQ_eq_of_mkQ_apply_eq
    (fun x ↦ (D.vertexToTorus_quotient_mk L hL j x).symm) le_rfl).symm

/-- Every quotient vertex embeds into the torus quotient, even when the
original ray had torsion. -/
theorem injective_vertexToTorus_quotient (j : Fin (D.length + 1)) :
    Function.Injective ((D.quotient L hL).vertexToTorus j) := by
  rw [vertexToTorus_quotient]
  exact (mapQ_injective_iff _ _ _ _).mpr le_rfl

/-- All edge maps on the quotient ray are injective. -/
theorem injective_edge_quotient (i : Fin D.length) :
    Function.Injective ((D.quotient L hL).edge i) :=
  (mapQ_injective_iff _ _ _ (D.intersection_succ S i).le).mpr (D.intersection_succ S i).ge

variable (hf : D.FiniteEdges)

include hf

/-- Finite edge cohomology passes to both rays, and the index splits
edge by edge. -/
theorem finiteEdges_and_index_eq_add :
    (D.restrict L hL).FiniteEdges ∧ (D.quotient L hL).FiniteEdges ∧
      ∀ i, (D.edge i).index =
        ((D.restrict L hL).edge i).index + ((D.quotient L hL).edge i).index := by
  rw [finiteEdges_iff] at hf
  rw [finiteEdges_iff, finiteEdges_iff]
  have H (i : Fin D.length) :=
    letI := (hf i).1
    letI := (hf i).2
    finite_and_index_restrict_mapQ (D.intersection_succ S i)
  exact ⟨fun i ↦ ⟨(H i).1, (H i).2.1⟩, fun i ↦ ⟨(H i).2.2.1, (H i).2.2.2.1⟩,
    fun i ↦ (H i).2.2.2.2⟩

/-- The subray and quotient ray account for the entire ray multiplicity. -/
theorem multiplicity_eq_restrict_add_quotient :
    D.multiplicity = (D.restrict L hL).multiplicity + (D.quotient L hL).multiplicity := by
  rw [multiplicity_def, multiplicity_def, multiplicity_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(D.finiteEdges_and_index_eq_add L hL hf).2.2 i, neg_add]

/-- Saturation accounts for all edge kernels. The remaining multiplicity
is the total dimension of the quotient edge cokernels. -/
theorem multiplicity_sub_restrict :
    D.multiplicity - (D.restrict L hL).multiplicity =
      ∑ i : Fin D.length, (finrank K
        ((D.quotient L hL).vertex i.castSucc ⧸ range ((D.quotient L hL).edge i)) : ℤ) := by
  rw [D.multiplicity_eq_restrict_add_quotient L hL hf, add_sub_cancel_left, multiplicity_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [index_of_injective (D.injective_edge_quotient L hL i), neg_neg]

/-- The subray has full multiplicity exactly when all quotient edges
are isomorphisms. -/
theorem multiplicity_eq_restrict_iff :
    D.multiplicity = (D.restrict L hL).multiplicity ↔
      ∀ i, Function.Bijective ((D.quotient L hL).edge i) := by
  rw [← sub_eq_zero, D.multiplicity_sub_restrict L hL hf,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Int.natCast_nonneg _)]
  simp only [Finset.mem_univ, forall_const, Nat.cast_eq_zero]
  apply forall_congr'
  intro i
  have := (((D.quotient L hL).finiteEdges_iff.mp
    (D.finiteEdges_and_index_eq_add L hL hf).2.1) i).2
  rw [finrank_zero_iff, Submodule.Quotient.subsingleton_iff, range_eq_top]
  exact ⟨fun h ↦ ⟨D.injective_edge_quotient L hL i, h⟩, fun h ↦ h.2⟩

end QPainleve.ToricQConnection.LocalizedRay
