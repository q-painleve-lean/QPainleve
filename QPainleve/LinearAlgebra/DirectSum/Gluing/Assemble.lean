/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Interval
import QPainleve.LinearAlgebra.Submodule.IntervalGluing

/-!
# Gluing submodules along intersections

The inclusions of a family of submodules induce a map from the gluing
along the intersections specified by a graph. This map is natural in the
ambient module and has image the sum of the submodules.

For a discrete chain with edges to the next vertex, the map is injective
exactly when each new piece meets every preceding interval inside the
last piece of that interval. This detects whether the edge relations
generate all relations, even when the pieces do not span.
-/

public noncomputable section

open scoped DirectSum
open Set Order Submodule LinearMap

namespace QPainleve.DirectSum.Gluing

variable {ι R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (A : ι → Submodule R M)

section Graph

variable {E : Type*} [DecidableEq E] (s t : E → ι)

local notation "V[" A "]" => (fun i ↦ (A i : Type _))
local notation "L[" A "]" =>
  (fun e ↦ Submodule.inclusion (inf_le_left : A (s e) ⊓ A (t e) ≤ A (s e)))
local notation "D[" A "]" =>
  (fun e ↦ Submodule.inclusion (inf_le_right : A (s e) ⊓ A (t e) ≤ A (t e)))
local notation "W[" A "]" => Gluing V[A] s t L[A] D[A]
local notation "v[" A "]" => vertex V[A] s t L[A] D[A]
local notation "δ" => gluingBoundary V[A] s t L[A] D[A]

section

variable [DecidableEq ι]

/-- Assemble the vertex submodules in their ambient module by inclusion. -/
def assemble : W[A] →ₗ[R] M :=
  lift V[A] s t L[A] D[A] (fun i ↦ (A i).subtype) (fun _ _ ↦ rfl)

@[simp] theorem assemble_vertex (i : ι) (x : A i) : assemble A s t (v[A] i x) = x.val := by
  apply lift_vertex

/-- Assembly on representatives is the ordinary sum of the components. -/
@[simp] theorem assemble_mk (z : ⨁ i, A i) :
    assemble A s t (Submodule.Quotient.mk z) = _root_.DirectSum.coeLinearMap A z := by
  rw [_root_.DirectSum.coeLinearMap]
  exact lift_mk V[A] s t L[A] D[A] _ (fun _ _ ↦ rfl) z

/-- The ordinary sum factors through the quotient by edge relations. -/
theorem assemble_comp_mkQ :
    (assemble A s t).comp (δ).range.mkQ = _root_.DirectSum.coeLinearMap A :=
  LinearMap.ext (assemble_mk A s t)

/-- The image of the span of any set of vertices is the sum of their submodules. -/
theorem map_assemble_vertexSpan (S : Set ι) :
    (vertexSpan V[A] s t L[A] D[A] S).map (assemble A s t) = ⨆ i ∈ S, A i := by
  have he (i : ι) : (assemble A s t).comp (v[A] i) = (A i).subtype :=
    LinearMap.ext (assemble_vertex A s t i)
  simp only [map_vertexSpan, he, range_subtype]

/-- Each edge maps onto the intersection of its two vertex submodules. -/
theorem map_assemble_range_edge (e : E) :
    (edge V[A] s t L[A] D[A] e).range.map (assemble A s t) = A (s e) ⊓ A (t e) := by
  have he : (assemble A s t).comp (edge V[A] s t L[A] D[A] e) = (A (s e) ⊓ A (t e)).subtype := by
    apply LinearMap.ext
    intro x
    rw [comp_apply, edge_apply, assemble_vertex]
    rfl
  rw [← LinearMap.range_comp, he, range_subtype]

/-- A forward edge between matching intersections maps onto the
mixed intersection, without any exhaustiveness assumption. -/
theorem map_assemble_range_edge_of_opposite [Preorder ι]
    {P Q : ι → Submodule R M} (hp : Antitone P) (hq : Monotone Q)
    (e : E) (he : s e ≤ t e) :
    let B i := P i ⊓ Q i
    (edge V[B] s t L[B] D[B] e).range.map (assemble B s t) = P (t e) ⊓ Q (s e) := by
  intro B
  refine (map_assemble_range_edge B s t e).trans ?_
  simp only [B, inf_inf_inf_comm, inf_eq_right.mpr (hp he), inf_eq_left.mpr (hq he)]

/-- The image of assembly is the sum of all the vertex submodules. -/
theorem range_assemble : (assemble A s t).range = ⨆ i, A i :=
  (range_lift V[A] s t L[A] D[A] (fun i ↦ (A i).subtype) (fun _ _ ↦ rfl)).trans
    (by simp only [range_subtype])

/-- If assembly is injective and the selected vertices land in `U`, they
recover the full preimage of `U` precisely when the complementary vertices
contribute no further elements of `U`. -/
theorem comap_assemble_eq_vertexSpan_iff (h : Function.Injective (assemble A s t))
    {S : Set ι} {U : Submodule R M} (hs : ∀ i ∈ S, A i ≤ U) :
    U.comap (assemble A s t) = vertexSpan V[A] s t L[A] D[A] S ↔
      (⨆ i ∈ Sᶜ, A i) ⊓ U ≤ ⨆ i ∈ S, A i := by
  have he : ⨆ i, A i = (⨆ i ∈ S, A i) ⊔ ⨆ i ∈ Sᶜ, A i := by
    rw [← iSup_union, union_compl_self, iSup_univ]
  rw [← (map_injective_of_injective h).eq_iff, map_comap_eq, map_assemble_vertexSpan,
    range_assemble, he, sup_inf_assoc_of_le _ (iSup₂_le hs), sup_eq_left]

/-- Assembly is injective exactly when every relation in the direct sum is a boundary. -/
theorem injective_assemble_iff_ker_eq_range :
    Function.Injective (assemble A s t) ↔ ker (_root_.DirectSum.coeLinearMap A) = (δ).range := by
  rw [← ker_eq_bot, ← (comap_injective_of_surjective (δ).range.mkQ_surjective).eq_iff,
    ← ker_comp, assemble_comp_mkQ, comap_bot, ker_mkQ]

variable {B : ι → Submodule R N} (f : M →ₗ[R] N) (hf : ∀ i, A i ≤ (B i).comap f)

/-- A linear map preserving each vertex submodule acts on the gluing along intersections. -/
def mapOfSubmodules : W[A] →ₗ[R] W[B] :=
  lift V[A] s t L[A] D[A] (fun i ↦ (v[B] i).comp (f.restrict fun _ hx ↦ hf i hx))
    (fun e x ↦ vertex_left_eq_vertex_right V[B] s t L[B] D[B] e
      ⟨f x, hf _ x.prop.1, hf _ x.prop.2⟩)

@[simp] theorem mapOfSubmodules_vertex (i : ι) (x : A i) :
    mapOfSubmodules A s t f hf (v[A] i x) = v[B] i ⟨f x, hf i x.prop⟩ := by
  apply lift_vertex

/-- Assembly commutes with maps preserving the vertex submodules. -/
theorem assemble_comp_mapOfSubmodules :
    (assemble B s t).comp (mapOfSubmodules A s t f hf) = f.comp (assemble A s t) := by
  apply Gluing.hom_ext
  intro i x
  rw [comp_apply, mapOfSubmodules_vertex, assemble_vertex, comp_apply, assemble_vertex]

@[simp] theorem mapOfSubmodules_id :
    mapOfSubmodules A s t (B := A) LinearMap.id (fun _ ↦ le_rfl) = LinearMap.id := by
  apply Gluing.hom_ext
  intro i x
  rw [mapOfSubmodules_vertex]
  rfl

/-- The map induced by a composite is the composite of the induced maps. -/
theorem mapOfSubmodules_comp {U : Type*} [AddCommGroup U] [Module R U]
    {C : ι → Submodule R U} (g : N →ₗ[R] U) (hg : ∀ i, B i ≤ (C i).comap g) :
    mapOfSubmodules A s t (B := C) (g.comp f) (fun i ↦ (hf i).trans (comap_mono (hg i))) =
      (mapOfSubmodules B s t g hg).comp (mapOfSubmodules A s t f hf) := by
  apply Gluing.hom_ext
  intro i x
  rw [comp_apply, mapOfSubmodules_vertex, mapOfSubmodules_vertex, mapOfSubmodules_vertex]
  rfl

end

variable [LinearOrder ι]

local notation "P" => vertexSpan V[A] s t L[A] D[A]

/-- Under injective assembly, sums of pieces on either side of a cut
intersect inside the piece at the cut, even for unbounded sets of indices. -/
theorem biSup_inf_biSup_le_of_injective_assemble (hadj : ∀ e, s e ⩿ t e)
    (h : Function.Injective (assemble A s t))
    {i : ι} {S T : Set ι} (hs : S ⊆ Iic i) (ht : T ⊆ Ici i) :
    (⨆ k ∈ S, A k) ⊓ (⨆ k ∈ T, A k) ≤ A i := by
  have hcut : P (Iic i) ⊓ P (Ici i) = P {i} := by
    simpa only [Icc_self] using
      vertexSpan_Iic_inf_Ici V[A] s t L[A] D[A] hadj (le_refl i)
  have he : (P {i}).map (assemble A s t) = A i := by rw [map_assemble_vertexSpan, iSup_singleton]
  rw [← map_assemble_vertexSpan A s t S, ← map_assemble_vertexSpan A s t T,
    ← he, ← Submodule.map_inf _ h, ← hcut]
  exact map_mono (inf_le_inf (vertexSpan_mono V[A] s t L[A] D[A] hs)
    (vertexSpan_mono V[A] s t L[A] D[A] ht))

end Graph

section Chain

variable [LinearOrder ι] [SuccOrder ι] [IsSuccArchimedean ι]

local notation "V" => (fun i ↦ (A i : Type _))
local notation "L" => (fun i ↦ Submodule.inclusion (inf_le_left : A i ⊓ A (succ i) ≤ A i))
local notation "D" => (fun i ↦ Submodule.inclusion (inf_le_right : A i ⊓ A (succ i) ≤ A (succ i)))
local notation "v" => vertex V _root_.id succ L D
local notation "π" => assemble A _root_.id succ

/-- Adjoining the next piece creates no extra relations if and only if
its overlap with every preceding interval lies in the last piece. -/
theorem injective_assemble_iff :
    Function.Injective (π) ↔ ∀ a i, a ≤ i → (⨆ k ∈ Icc a i, A k) ⊓ A (succ i) ≤ A i := by
  constructor
  · intro h a i _
    simpa only [iSup_singleton] using biSup_inf_biSup_le_of_injective_assemble A
      _root_.id succ (fun j ↦ wcovBy_succ j) h
      (Icc_subset_Iic_self (a := a) (b := i)) (singleton_subset_iff.mpr (le_succ i))
  intro hs
  -- Apply the extension theorem inside the sum, where the submodules span.
  let U := ⨆ i, A i
  let B (i : ι) := (A i).comap U.subtype
  have hb (i : ι) : (B i).map U.subtype = A i :=
    (map_comap_subtype U (A i)).trans (inf_eq_right.mpr (le_iSup A i))
  have ht : ⨆ i, B i = ⊤ := by
    have h := biSup_comap_subtype_eq_top Set.univ A
    rw [iSup_univ] at h
    simpa using h
  have hi (a i : ι) (hai : a ≤ i) : (⨆ k ∈ Icc a i, B k) ⊓ B (succ i) ≤ B i := by
    rw [← map_le_map_iff_of_injective U.subtype_injective, Submodule.map_inf _ U.subtype_injective]
    simp_rw [Submodule.map_iSup, hb]
    exact hs a i hai
  let f (i : ι) := (v i).comp (U.subtype.restrict (p := B i) (q := A i) (fun _ hx ↦ hx))
  have hv (i : ι) (x : B i) (y : B (succ i)) (h : x.val = y.val) :
      f i x = f (succ i) y := by
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    change x = y at h
    subst y
    exact vertex_left_eq_vertex_right V _root_.id succ L D i ⟨x, hx, hy⟩
  obtain ⟨g, hg, -⟩ := existsUnique_extension_of_biSup_Icc_inf_le B ht hi f hv
  let p := (π).codRestrict U (fun x ↦ (range_assemble A _root_.id succ).le (mem_range_self _ x))
  have he : g.comp p = LinearMap.id := by
    apply Gluing.hom_ext
    intro i x
    have hx : p (v i x) = ⟨x, le_iSup A i x.prop⟩ := Subtype.ext (assemble_vertex _ _ _ i x)
    rw [comp_apply, hx]
    exact hg i ⟨⟨x, le_iSup A i x.prop⟩, x.prop⟩
  intro x y h
  have hl : Function.LeftInverse g p := fun z ↦ DFunLike.congr_fun he z
  exact hl.injective (Subtype.ext h)

/-- Assembly is an isomorphism exactly when the submodules span and
the successive overlaps are controlled by the preceding pieces. -/
theorem bijective_assemble_iff :
    Function.Bijective (π) ↔ (⨆ i, A i = ⊤) ∧
      ∀ a i, a ≤ i → (⨆ k ∈ Icc a i, A k) ⊓ A (succ i) ≤ A i := by
  rw [Function.Bijective, injective_assemble_iff, ← range_eq_top, range_assemble, and_comm]

end Chain

end QPainleve.DirectSum.Gluing
