/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.Index
public import QPainleve.Algebra.Module.LocalizedModule.Saturation
public import QPainleve.Algebra.Module.LinearMap.CompFin
import QPainleve.ToricQConnection.Ray.Localization
import TauCeti.Algebra.Module.Submodule.Map

/-! # Intersections with a torus subspace along a localized ray -/

public section

open LinearMap Module Submodule

namespace QPainleve.ToricQConnection.LocalizedRay

variable {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] (D : LocalizedRay K R W)

/-- The restriction to the torus from any intermediate vertex.
Its value at zero is definitionally the scalar restriction of the base
map, so the vertex intersection there inherits the parameter action. -/
@[expose] def vertexToTorus (j : Fin (D.length + 1)) : D.vertex j →ₗ[K] W :=
  letI := D.baseModule
  letI := D.baseTower
  letI := D.torusModule
  letI := D.torusTower
  Fin.induction (motive := fun i ↦ D.vertex i →ₗ[K] W) (D.restriction.restrictScalars K)
    (fun i p ↦ p ∘ₗ D.edge i) j

@[simp] theorem vertexToTorus_zero : D.vertexToTorus 0 = D.toTorus := by
  ext x
  exact (D.toTorus_apply x).symm

@[simp] theorem vertexToTorus_succ (i : Fin D.length) :
    D.vertexToTorus i.succ = D.vertexToTorus i.castSucc ∘ₗ D.edge i :=
  Fin.induction_succ ..

/-- Restriction at the twisted endpoint differs by the normal parameter. -/
@[simp] theorem vertexToTorus_close (x : D.vertex 0) :
    letI := D.torusModule
    D.vertexToTorus (Fin.last D.length) (D.close x) = D.parameter • D.toTorus x := by
  let := D.torusModule
  have he := comp_compFin_eq (X := fun i ↦ ↥(D.vertex i)) D.edge D.vertexToTorus
    (fun i ↦ (D.vertexToTorus_succ i).symm)
  simpa only [← he, vertexToTorus_zero, circuitMap_def, comp_apply,
    LinearEquiv.coe_toLinearMap, torusParameter_apply] using
    DFunLike.congr_fun D.toTorus_comp_circuitMap x

variable (S : Submodule K W)

/-- The largest subspace of a vertex that maps into the given torus subspace. -/
abbrev intersection (j : Fin (D.length + 1)) : Submodule K (D.vertex j) :=
  S.comap (D.vertexToTorus j)

theorem intersection_def (j : Fin (D.length + 1)) :
    D.intersection S j = S.comap (D.vertexToTorus j) := rfl

@[simp↓] theorem mem_intersection_iff {j} {x : D.vertex j} :
    x ∈ D.intersection S j ↔ D.vertexToTorus j x ∈ S := Iff.rfl

@[simp] theorem intersection_zero : D.intersection S 0 = S.comap D.toTorus := by
  rw [intersection_def, vertexToTorus_zero]

theorem intersection_succ (i : Fin D.length) :
    D.intersection S i.succ = (D.intersection S i.castSucc).comap (D.edge i) := by
  rw [intersection_def, vertexToTorus_succ, comap_comp, intersection_def]

/-- It suffices to check a subdiagram at its base. -/
theorem le_intersection_iff_zero (P : ∀ i, Submodule K (D.vertex i))
    (h : ∀ i : Fin D.length, P i.succ ≤ (P i.castSucc).comap (D.edge i)) :
    (∀ i, P i ≤ D.intersection S i) ↔ P 0 ≤ S.comap D.toTorus := by
  rw [← intersection_zero]
  refine ⟨fun hp ↦ hp 0, fun hp i ↦ ?_⟩
  induction i using Fin.induction with
  | zero => exact hp
  | succ j ih =>
    rw [intersection_succ]
    exact (h j).trans (comap_mono ih)

/-- Among all subdiagrams mapping into the chosen subspace, the vertex
intersections are characterized by injectivity of the quotient maps to
the torus quotient. It suffices to check this at the base and on each edge. -/
theorem eq_intersection_iff (P : ∀ i, Submodule K (D.vertex i))
    (h : ∀ i : Fin D.length, P i.succ ≤ (P i.castSucc).comap (D.edge i))
    (h₀ : P 0 ≤ S.comap D.toTorus) :
    P = D.intersection S ↔
      Function.Injective ((P 0).mapQ S D.toTorus h₀) ∧
        ∀ i, Function.Injective ((P i.succ).mapQ (P i.castSucc) (D.edge i) (h i)) := by
  simp only [mapQ_injective_iff]
  constructor
  · rintro rfl
    exact ⟨(D.intersection_zero S).ge, fun i ↦ (D.intersection_succ S i).ge⟩
  · rintro ⟨hbase, hedge⟩
    funext j
    induction j using Fin.induction with
    | zero => rw [intersection_zero]; exact le_antisymm h₀ hbase
    | succ i ih => rw [intersection_succ, ← ih]; exact le_antisymm (h i) (hedge i)

variable (L : letI := D.torusModule; Submodule R W)
    (hL : letI := D.torusModule; ∀ y, D.parameter • y ∈ L → y ∈ L)

local notation "S" => (@Submodule.restrictScalars K R W _ _ _ _ D.torusModule _ D.torusTower L)
local notation "P" => D.intersection S

include hL in
/-- If the torus submodule is closed under division by the normal parameter,
the closing equivalence identifies its two inverse images. -/
theorem map_close_intersection :
    (P 0).map D.close.toLinearMap = P (Fin.last D.length) := by
  let := D.torusModule
  let := D.torusTower
  rw [Submodule.map_equiv_eq_iff]
  intro y
  rw [mem_intersection_iff, mem_intersection_iff, vertexToTorus_close, vertexToTorus_zero]
  exact ⟨hL _, fun h ↦ L.smul_mem _ h⟩

/-- The subray obtained by intersecting every vertex with a torus
submodule closed under division by the normal parameter. -/
noncomputable abbrev restrict : LocalizedRay K R ↥S := by
  let := D.baseModule
  let := D.baseTower
  let := D.torusModule
  let := D.torusTower
  let := D.localized
  let e (i : Fin D.length) := (D.edge i).restrict (p := P i.succ) (q := P i.castSucc)
    fun _ hx ↦ (D.intersection_succ S i).le hx
  let c := D.close.ofSubmodules _ _ (D.map_close_intersection L hL)
  refine {
    length := D.length
    vertex := fun j ↦ ModuleCat.of K ↥(P j)
    edge := e
    close := c
    baseModule := inferInstanceAs (Module R (L.comap D.restriction))
    baseTower := inferInstanceAs (IsScalarTower K R ((L.comap D.restriction).restrictScalars K))
    torusModule := inferInstanceAs (Module R S)
    torusTower := inferInstanceAs (IsScalarTower K R S)
    parameter := D.parameter
    circuit := ?_
    restriction := D.restriction.submoduleComap L
    localized := IsLocalizedModule.submoduleComap _ D.restriction L
      (isClosed_saturation_powers_iff.mpr hL) }
  have hn := compFin_naturality (X := fun i ↦ ↥(P i)) e
    (Y := fun i ↦ ↥(D.vertex i)) D.edge (fun i ↦ (P i).subtype) (fun _ ↦ rfl)
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((DFunLike.congr_fun hn (c x)).trans (DFunLike.congr_fun D.circuit x.val))

@[simp] theorem length_restrict : (D.restrict L hL).length = D.length := rfl

@[simp] theorem parameter_restrict : (D.restrict L hL).parameter = D.parameter := rfl

@[simp] theorem coe_base_smul_restrict (r : R) (x : P 0) :
    letI := D.baseModule
    letI := (D.restrict L hL).baseModule
    ((r • x : (D.restrict L hL).vertex 0) : D.vertex 0) = r • (x : D.vertex 0) := by rfl

@[simp] theorem coe_torus_smul_restrict (r : R) (x : S) :
    letI := D.torusModule
    letI := (D.restrict L hL).torusModule
    ((r • x : S) : W) = r • (x : W) := by rfl

/-- The subray's R-linear restriction agrees with the original map after inclusion. -/
@[simp↓] theorem coe_restriction_restrict (x : P 0) :
    ((D.restrict L hL).restriction x : W) = D.restriction x.val := by rfl

@[simp] theorem coe_edge_restrict (i : Fin D.length) (x : P i.succ) :
    ((D.restrict L hL).edge i x : D.vertex i.castSucc) = D.edge i x := by rfl

@[simp] theorem coe_close_restrict (x : P 0) :
    ((D.restrict L hL).close x : D.vertex (Fin.last D.length)) = D.close x := by rfl

@[simp] theorem coe_close_symm_restrict (x : P (Fin.last D.length)) :
    ((D.restrict L hL).close.symm x : D.vertex 0) = D.close.symm x := by rfl

/-- The subray maps to the chosen torus submodule by the original vertex maps. -/
@[simp] theorem coe_vertexToTorus_restrict (j : Fin (D.length + 1)) (x : P j) :
    ((D.restrict L hL).vertexToTorus j x : W) = D.vertexToTorus j x := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [vertexToTorus_succ, vertexToTorus_succ, comp_apply, comp_apply]
    exact ih ((D.restrict L hL).edge i x)

/-- The map to the torus submodule is the restriction to its inverse image. -/
theorem vertexToTorus_restrict (j : Fin (D.length + 1)) :
    (D.restrict L hL).vertexToTorus j = (D.vertexToTorus j).submoduleComap S :=
  LinearMap.ext fun x ↦ Subtype.ext (D.coe_vertexToTorus_restrict L hL j x)

/-- The subray's base restriction is the original map on the inverse image. -/
@[simp↓] theorem coe_toTorus_restrict (x : P 0) :
    ((D.restrict L hL).toTorus x : W) = D.toTorus x := by
  rw [← vertexToTorus_zero, coe_vertexToTorus_restrict, vertexToTorus_zero]

end QPainleve.ToricQConnection.LocalizedRay
