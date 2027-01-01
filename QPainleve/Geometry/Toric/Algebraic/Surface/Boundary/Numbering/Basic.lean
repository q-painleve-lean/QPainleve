/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Reindex
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.DualGraph

/-!
# Ray coordinates for a numbered toric boundary

A numbering inherited from a surface boundary determines an order on the rays of
its toric model. In one of the two lattice orientations, consecutive rays have
determinant one and the numbered nodes are their distinguished intersection
points. This allows reconstruction from ordered boundary classes as in
[Gross, Hacking and Keel, *Moduli of surfaces with an anti-canonical cycle*,
Remark 2.4 and the proof of Theorem 1.8](https://arxiv.org/html/1211.6367v5#S2).
-/

public noncomputable section

open AlgebraicGeometry DihedralGroup TauCeti.AlgebraicGeometry
open Scheme (NodalCycleNumbering)
open Scheme.IdealSheafData
open Module (Basis)

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] [IsSepClosed k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

local notation "D[" Φ "]" => Fan.boundaryIdealSheaf Φ k
local notation "C[" Φ "]" => Scheme.IdealSheafData.subscheme D[Φ]
local notation "S" => Spec (CommRingCat.of k)

variable [PrestableFamily ((Φ.boundaryIdealSheaf k).subscheme ↘ Spec (.of k))]
  {ι : Type*}
  {p : ι → ((Φ.boundaryIdealSheaf k).subscheme ↘ Spec (.of k)).smoothLocus}
  {n : ℕ} [NeZero n]

variable (Φ) in
/-- Read each numbered normalized component of the toric boundary as a ray. -/
def rayEquivOfNodalCycleNumbering
    (A : NodalCycleNumbering (k := k) (X := C[Φ]) p n) :
    ZMod n ≃ Φ.Ray :=
  A.component.trans (Φ.boundaryNormalizationComponentEquiv k).symm

/-- The ray read from a numbered component has that component as its normalization. -/
@[simp]
theorem boundaryNormalizationComponentEquiv_rayEquivOfNodalCycleNumbering
    (A : NodalCycleNumbering (k := k) (X := C[Φ]) p n)
    (j : ZMod n) :
    Φ.boundaryNormalizationComponentEquiv k (Φ.rayEquivOfNodalCycleNumbering k A j) =
      A.component j :=
  Equiv.apply_symm_apply _ _

/-- The numbered components determine the ray order uniquely. -/
theorem rayEquivOfNodalCycleNumbering_eq
    (A : NodalCycleNumbering (k := k) (X := C[Φ]) p n) (v : ZMod n ≃ Φ.Ray)
    (h : ∀ j, A.component j = Φ.boundaryNormalizationComponentEquiv k (v j)) :
    Φ.rayEquivOfNodalCycleNumbering k A = v := by
  refine Equiv.ext fun j ↦ (Φ.boundaryNormalizationComponentEquiv k).injective ?_
  rw [boundaryNormalizationComponentEquiv_rayEquivOfNodalCycleNumbering, h]

/-- Reversing the numbered boundary negates the ray index. -/
@[simp]
theorem rayEquivOfNodalCycleNumbering_reverse_apply
    (A : NodalCycleNumbering (k := k) (X := C[Φ]) p n) (j : ZMod n) :
    Φ.rayEquivOfNodalCycleNumbering k A.reverse j =
      Φ.rayEquivOfNodalCycleNumbering k A (-j) := by
  apply (Φ.boundaryNormalizationComponentEquiv k).injective
  simp only [boundaryNormalizationComponentEquiv_rayEquivOfNodalCycleNumbering,
    NodalCycleNumbering.reverse_component]

/-- Rotating the boundary numbering translates the ray labels by the same offset. -/
@[simp]
theorem rayEquivOfNodalCycleNumbering_rotate_apply
    (A : NodalCycleNumbering (k := k) (X := C[Φ]) p n)
    (origin j : ZMod n) :
    Φ.rayEquivOfNodalCycleNumbering k (A.rotate origin) j =
      Φ.rayEquivOfNodalCycleNumbering k A (j + origin) := by
  apply (Φ.boundaryNormalizationComponentEquiv k).injective
  simp

variable (Φ) in
/-- Enumerate the rays in boundary order by finite offsets from the component at `origin`. -/
def rayFinEquivOfNodalCycleNumbering
    (A : NodalCycleNumbering (k := k) (X := C[Φ]) p n)
    (origin : ZMod n) : Fin n ≃ Φ.Ray :=
  (ZMod.finEquiv n).toEquiv.trans (Φ.rayEquivOfNodalCycleNumbering k (A.rotate origin))

/-- A finite offset reads the ray of the rotated cycle at the corresponding cyclic index. -/
@[simp]
theorem rayFinEquivOfNodalCycleNumbering_apply (A : NodalCycleNumbering (k := k) (X := C[Φ]) p n)
    (origin : ZMod n) (j : Fin n) :
    Φ.rayFinEquivOfNodalCycleNumbering k A origin j =
      Φ.rayEquivOfNodalCycleNumbering k (A.rotate origin) (ZMod.finEquiv n j) :=
  (rfl)

/-- The offset of a ray is the finite representative of its cyclic index minus the origin. -/
@[simp]
theorem rayFinEquivOfNodalCycleNumbering_symm_apply
    (A : NodalCycleNumbering (k := k) (X := C[Φ]) p n)
    (origin : ZMod n) (ρ : Φ.Ray) :
    (Φ.rayFinEquivOfNodalCycleNumbering k A origin).symm ρ =
      (ZMod.finEquiv n).symm ((Φ.rayEquivOfNodalCycleNumbering k A).symm ρ - origin) := by
  apply (Φ.rayFinEquivOfNodalCycleNumbering k A origin).injective
  simp

variable (Φ) in
/-- Every numbering of the reduced boundary of a complete regular rank-two fan
determines a numbering of its rays. With the original basis or its transposition,
successive rays have determinant one. The common two-ray cone represents the
actual numbered node, and the ray order agrees with the numbered branch endpoints. -/
theorem exists_positive_ray_numbering_of_nodalCycleNumbering
    (b : Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (A : NodalCycleNumbering (k := k) (X := C[Φ]) p n) :
    let u := Φ.rayEquivOfNodalCycleNumbering k A
    ∃ b' : Basis (Fin 2) ℤ N,
      (b' = b ∨ b' = b.reindex (Equiv.swap 0 1)) ∧
      (∀ j, b'.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1) ∧
      ∀ j, ∃ σ : {σ : Φ.cones // Nat.card (ToricRay σ.val) = 2},
        (u j).toCone ≤ σ.val ∧ (u (j + 1)).toCone ≤ σ.val ∧
        (D[Φ]).subschemeι ((C[Φ]).dualGraphEdgeEquiv p (A.edge j)).val =
          Φ.distinguishedSection (R := k) σ.val (IsLocalRing.closedPoint k) := by
  intro u
  let v := Φ.boundaryNormalizationComponentEquiv k
  have hu (j : ZMod n) : A.component j = v (u j) :=
    (boundaryNormalizationComponentEquiv_rayEquivOfNodalCycleNumbering k A j).symm
  have hn : n = Nat.card Φ.Ray := (Nat.card_zmod n).symm.trans (Nat.card_congr u)
  have hnumbering :
      ∃ r : ZMod n ≃ Φ.Ray, r 0 = u 0 ∧
        ∀ j, b.detDualEquiv (r j).primitiveGenerator (r (j + 1)).primitiveGenerator = 1 ∧
          ∃ σ : Φ.cones, (r j).toCone ≤ σ ∧ (r (j + 1)).toCone ≤ σ := by
    generalize u 0 = ρ
    rw [hn]
    exact (Φ.existsUnique_cyclicRayNumbering b hΦ hc ρ).exists
  obtain ⟨r, hr₀, hr⟩ := hnumbering
  obtain ⟨e, o, w, hw, hcomp, hnode⟩ :=
    Φ.exists_toric_boundary_dualGraph_cycle k hΦ hc p b r hr
  let B : NodalCycleNumbering (k := k) (X := C[Φ]) p n := ⟨w, e, o, hw⟩
  have hB (j : ZMod n) : B.component j = v (r j) := by
    rw [B.component_apply]
    exact hcomp j
  have h₀ : A.vertex 0 = B.vertex 0 := by
    apply ((C[Φ]).dualGraphVertexEquiv p).injective
    rw [← A.component_apply, ← B.component_apply, hu]
    exact (congrArg v hr₀).symm.trans (hB 0).symm
  obtain ⟨g, hg, hAg, hEg⟩ := A.exists_dihedral_of_same_initial_vertex B h₀
  have hRay (j : ZMod n) : u j = r (cycleVertexPerm g j) := by
    apply v.injective
    rw [← hu, A.component_apply, hAg]
    exact hcomp _
  rcases hg with h | h
  · have hEq (j : ZMod n) : u j = r j := by
      simpa only [h, cycleVertexPerm_r_apply, add_zero] using hRay j
    refine ⟨b, Or.inl rfl, fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa only [hEq] using (hr j).1
    · simpa only [hEq, hEg, h, cycleBranchPerm_r_apply, add_zero] using hnode j
  · have hEq (j : ZMod n) : u j = r (-j) := by
      simpa only [h, cycleVertexPerm_sr_apply, neg_zero, zero_sub] using hRay j
    refine ⟨b.reindex (Equiv.swap 0 1), Or.inr rfl, fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa only [hEq] using (cyclicRayNumbering_neg b r hr j).1
    · have hj : -1 - j + 1 = -j := by abel
      have hj' : -(j + 1) = -1 - j := by abel
      obtain ⟨σ, h₁, h₂, hpoint⟩ := hnode (-1 - j)
      exact ⟨σ, by simpa only [hEq, hj] using h₂, by simpa only [hEq, hj'] using h₁,
        by simpa only [hEg, h, cycleBranchPerm_sr_apply, neg_zero, zero_sub] using hpoint⟩

variable (b : Basis (Fin 2) ℤ N) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
  (A : NodalCycleNumbering (k := k) (X := (Φ.boundaryIdealSheaf k).subscheme) p n)
  {v : ZMod n ≃ Φ.Ray}
  (hcomp : ∀ j, A.component j = Φ.boundaryNormalizationComponentEquiv k (v j))

include b hΦ hc hcomp in
/-- Each numbered node is the fixed point of a cone containing both incident rays,
independently of the orientation of the numbering. -/
theorem exists_cone_of_numbered_node (j : ZMod n) :
    ∃ σ : Φ.cones, (v j).toCone ≤ σ ∧ (v (j + 1)).toCone ≤ σ ∧
      (D[Φ]).subschemeι ((C[Φ]).dualGraphEdgeEquiv p (A.edge j)).val =
        Φ.distinguishedSection (R := k) σ (IsLocalRing.closedPoint k) := by
  obtain ⟨_, -, _, hn⟩ :=
    Φ.exists_positive_ray_numbering_of_nodalCycleNumbering k b hΦ hc A
  rw [rayEquivOfNodalCycleNumbering_eq k A v hcomp] at hn
  obtain ⟨σ, h₀, h₁, he⟩ := hn j
  exact ⟨σ.val, h₀, h₁, he⟩

include hΦ hc hcomp in
/-- For a numbered toric boundary the first edge determines the orientation of all rays. -/
theorem det_succ_of_nodalCycleNumbering
    (h : b.detDualEquiv (v 0).primitiveGenerator (v 1).primitiveGenerator = 1) (j : ZMod n) :
    b.detDualEquiv (v j).primitiveGenerator (v (j + 1)).primitiveGenerator = 1 := by
  obtain ⟨b', hb, hd, _⟩ :=
    Φ.exists_positive_ray_numbering_of_nodalCycleNumbering k b hΦ hc A
  rw [rayEquivOfNodalCycleNumbering_eq k A v hcomp] at hd
  rcases hb with rfl | rfl
  · exact hd j
  · have h' := hd 0
    rw [zero_add, Basis.detDualEquiv_reindex_swap, LinearMap.neg_apply, h] at h'
    contradiction

end TauCeti.Toric.Fan
