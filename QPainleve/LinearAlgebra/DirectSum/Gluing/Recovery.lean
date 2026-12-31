/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Assemble
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Presentation
import QPainleve.Order.OppositeChains

/-!
# Recovering opposite filtrations by gluing

Let `P` decrease and `Q` increase on a discrete linear order. For a pair of
decreasing filtrations indexed by the integers, take the second one at
the negative index. The submodules `P i ⊓ Q i` have only the relations
coming from their adjacent overlaps, even without exhaustiveness.

When the two chains exhaust and `P (succ i) ⊔ Q i = ⊤` at every cut,
assembly identifies the gluing with the ambient module. The right and
left tails recover the respective chains and each edge recovers the
intersection across its cut.
-/

public noncomputable section

open Set Order Submodule LinearMap

namespace QPainleve.DirectSum.Gluing

variable {ι R M : Type*} [LinearOrder ι] [SuccOrder ι] [IsSuccArchimedean ι]
    [Ring R] [AddCommGroup M] [Module R M] {P Q : ι → Submodule R M}
    (hp : Antitone P) (hq : Monotone Q)
    (hs : ∀ i, P (succ i) ⊔ Q i = ⊤)
    (he : ⨆ i, P i = ⊤) (he' : ⨆ i, Q i = ⊤)

local notation "A" => (fun i ↦ P i ⊓ Q i)
local notation "V" => (fun i ↦ (A i : Type _))
local notation "L" => (fun i ↦ Submodule.inclusion (inf_le_left : A i ⊓ A (succ i) ≤ A i))
local notation "D" => (fun i ↦ Submodule.inclusion (inf_le_right : A i ⊓ A (succ i) ≤ A (succ i)))
local notation "W" => Gluing V _root_.id succ L D
local notation "v" => vertex V _root_.id succ L D
local notation "B" => vertexSpan V _root_.id succ L D
local notation "π" => assemble A _root_.id succ

include hp hq in
/-- The matching intersections of opposite chains have no extra relations. -/
theorem injective_assemble_of_opposite : Function.Injective (π) :=
  (injective_assemble_iff A).mpr fun _ i _ ↦
    hp.biSup_inf_le_of_mem_upperBounds hq (fun _ hk ↦ hk.2) (le_succ i)

include hp hq in
/-- Every relation between matching intersections is a sum of adjacent differences. -/
theorem ker_coeLinearMap_of_opposite :
    ker (_root_.DirectSum.coeLinearMap A) = (gluingBoundary V _root_.id succ L D).range :=
  (injective_assemble_iff_ker_eq_range A _root_.id succ).mp (injective_assemble_of_opposite hp hq)

include hp hq hs in
/-- Every closed interval gives its full mixed intersection, with no
exhaustiveness requirement on either chain. -/
theorem map_assemble_vertexSpan_Icc_of_opposite {a b : ι} (hab : a ≤ b) :
    (B (Icc a b)).map (π) = P a ⊓ Q b :=
  (map_assemble_vertexSpan A _root_.id succ _).trans (hp.inf_eq_biSup_Icc hq hs hab).symm

include hp hq hs he' in
/-- The right tail recovers the decreasing filtration when only the
increasing filtration is known to be exhaustive. -/
theorem map_assemble_vertexSpan_Ici_of_opposite (a : ι) :
    (B (Ici a)).map (π) = P a :=
  (map_assemble_vertexSpan A _root_.id succ _).trans (hp.eq_biSup_Ici_inf hq hs he' a).symm

include hp hq hs he in
/-- The left tail recovers the increasing filtration when only the
decreasing filtration is known to be exhaustive. -/
theorem map_assemble_vertexSpan_Iic_of_opposite (b : ι) :
    (B (Iic b)).map (π) = Q b :=
  (map_assemble_vertexSpan A _root_.id succ _).trans (hq.eq_biSup_Iic_inf hp hs he b).symm

include hp hq in
/-- The full preimage of the decreasing step is the right tail.
No covering or exhaustiveness assumption is needed for preimages. -/
theorem comap_assemble_eq_vertexSpan_Ici_of_opposite (a : ι) :
    (P a).comap (π) = B (Ici a) := by
  apply (comap_assemble_eq_vertexSpan_iff A _root_.id succ (injective_assemble_of_opposite hp hq)
    (fun _ hi ↦ inf_le_of_left_le (hp hi))).mpr
  refine le_trans (le_inf inf_le_right ?_) (le_biSup A (self_mem_Ici (a := a)))
  exact inf_le_of_left_le (iSup₂_le fun _ hi ↦ inf_le_of_right_le (hq (le_of_not_ge hi)))

include hp hq in
/-- The full preimage of the increasing step is the left tail. -/
theorem comap_assemble_eq_vertexSpan_Iic_of_opposite (b : ι) :
    (Q b).comap (π) = B (Iic b) := by
  apply (comap_assemble_eq_vertexSpan_iff A _root_.id succ (injective_assemble_of_opposite hp hq)
    (fun _ hi ↦ inf_le_of_right_le (hq hi))).mpr
  refine le_trans (le_inf ?_ inf_le_right) (le_biSup A (self_mem_Iic (a := b)))
  exact inf_le_of_left_le (iSup₂_le fun _ hi ↦ inf_le_of_left_le (hp (le_of_not_ge hi)))

include hp hq in
/-- The preimage of the mixed intersection is the corresponding interval. -/
theorem comap_assemble_eq_vertexSpan_Icc_of_opposite {a b : ι} (hab : a ≤ b) :
    (P a ⊓ Q b).comap (π) = B (Icc a b) := by
  rw [comap_inf, comap_assemble_eq_vertexSpan_Ici_of_opposite hp hq,
    comap_assemble_eq_vertexSpan_Iic_of_opposite hp hq, inf_comm]
  exact vertexSpan_Iic_inf_Ici V _root_.id succ L D (fun i ↦ wcovBy_succ i) hab

include hp hq in
/-- The preimage of the valley is the edge image. -/
theorem comap_assemble_eq_range_edge_of_opposite (i : ι) :
    (P (succ i) ⊓ Q i).comap (π) = (edge V _root_.id succ L D i).range := by
  have h := map_assemble_range_edge_of_opposite _root_.id succ hp hq i (le_succ i)
  simp only [id_eq] at h
  rw [← h]
  exact comap_map_eq_of_injective (injective_assemble_of_opposite hp hq) _

include hp hq in
/-- Covering across each cut and exhaustiveness of both chains are
necessary and sufficient for assembly to be an isomorphism. -/
theorem bijective_assemble_iff_of_opposite :
    Function.Bijective (π) ↔
      (∀ i, P (succ i) ⊔ Q i = ⊤) ∧ (⨆ i, P i = ⊤) ∧ (⨆ i, Q i = ⊤) := by
  rw [Function.Bijective, and_iff_right (injective_assemble_of_opposite hp hq),
    ← range_eq_top, range_assemble]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_, ?_⟩, fun h ↦ hp.iSup_inf_eq_top hq h.1 h.2.1 h.2.2⟩
  · refine top_unique (h.ge.trans (iSup_le fun j ↦ ?_))
    rcases le_or_gt j i with hj | hj
    · exact inf_le_of_right_le ((hq hj).trans le_sup_right)
    · exact inf_le_of_left_le ((hp (succ_le_of_lt hj)).trans le_sup_left)
  · exact top_unique (h.ge.trans (iSup_mono fun _ ↦ inf_le_left))
  · exact top_unique (h.ge.trans (iSup_mono fun _ ↦ inf_le_right))

/-- The gluing of matching intersections recovers the ambient module. -/
def oppositeEquiv : W ≃ₗ[R] M :=
  LinearEquiv.ofBijective (π) ((bijective_assemble_iff_of_opposite hp hq).mpr ⟨hs, he, he'⟩)

local notation "e" => oppositeEquiv hp hq hs he he'

@[simp] theorem oppositeEquiv_vertex (i : ι) (x : A i) : e (v i x) = x.val :=
  assemble_vertex A _root_.id succ i x

@[simp] theorem oppositeEquiv_symm_apply_coe (i : ι) (x : A i) :
    (e).symm x.val = v i x :=
  (e).symm_apply_eq.mpr (oppositeEquiv_vertex hp hq hs he he' i x).symm

@[simp] theorem oppositeEquiv_toLinearMap : (e).toLinearMap = π := by rfl

/-- The inverse comparison transports a vertex-preserving map into the
gluing. Only the target needs to come from opposite filtrations. -/
theorem mapOfSubmodules_eq_oppositeEquiv_symm_comp {N : Type*} [AddCommGroup N] [Module R N]
    (C : ι → Submodule R N) (f : N →ₗ[R] M) (hf : ∀ i, C i ≤ (A i).comap f) :
    mapOfSubmodules C _root_.id succ f hf =
      (e).symm.toLinearMap.comp (f.comp (assemble C _root_.id succ)) := by
  rw [LinearEquiv.eq_toLinearMap_symm_comp, oppositeEquiv_toLinearMap,
    assemble_comp_mapOfSubmodules]

section Copies

variable (H : ι → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : ι → Type*} [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    (l : ∀ i, K i →ₗ[R] H i) (r : ∀ i, K i →ₗ[R] H (succ i))
    (f : ∀ i, H i ≃ₗ[R] ↥(P i ⊓ Q i))
    (hf : ∀ i x, (f i (l i x)).val = (f (succ i) (r i x)).val)
    (hc : ∀ i, ∀ y ∈ P (succ i) ⊓ Q i, ∃ x, (f i (l i x)).val = y)

/-- One may start from copies of the matching intersections. It suffices
that the edge maps agree in the ambient module and cover each valley. -/
def oppositeEquivOfCopies : Gluing H _root_.id succ l r ≃ₗ[R] M :=
  (equivOfSubmodules H _root_.id succ l r A f hf
    (fun i y hy ↦ hc i y ⟨hy.2.1, hy.1.2⟩)).trans e

local notation "ψ" => oppositeEquivOfCopies hp hq hs he he' H l r f hf hc

/-- The comparison first identifies the vertex copies with the matching intersections,
then assembles them in the ambient module. -/
theorem oppositeEquivOfCopies_def :
    ψ = (equivOfSubmodules H _root_.id succ l r A f hf
      (fun i y hy ↦ hc i y ⟨hy.2.1, hy.1.2⟩)).trans e := (rfl)

@[simp] theorem oppositeEquivOfCopies_vertex (i : ι) (x : H i) :
    ψ (vertex H _root_.id succ l r i x) = (f i x).val := by
  rw [oppositeEquivOfCopies_def, LinearEquiv.trans_apply, equivOfSubmodules_vertex,
    oppositeEquiv_vertex]

@[simp] theorem oppositeEquivOfCopies_symm_apply_coe (i : ι) (x : A i) :
    (ψ).symm x.val = vertex H _root_.id succ l r i ((f i).symm x) := by
  rw [LinearEquiv.symm_apply_eq, oppositeEquivOfCopies_vertex, LinearEquiv.apply_symm_apply]

/-- Every sum of vertex copies recovers the corresponding sum in the ambient module. -/
theorem map_oppositeEquivOfCopies_vertexSpan (S : Set ι) :
    (vertexSpan H _root_.id succ l r S).map (ψ).toLinearMap = ⨆ i ∈ S, P i ⊓ Q i := by
  rw [oppositeEquivOfCopies_def, LinearEquiv.coe_trans]
  rw [Submodule.map_comp, map_equivOfSubmodules_vertexSpan, oppositeEquiv_toLinearMap,
    map_assemble_vertexSpan]

/-- The images of the abstract edges are precisely the valleys. -/
theorem map_oppositeEquivOfCopies_range_edge (i : ι) :
    (edge H _root_.id succ l r i).range.map (ψ).toLinearMap = P (succ i) ⊓ Q i := by
  rw [oppositeEquivOfCopies_def, LinearEquiv.coe_trans]
  rw [Submodule.map_comp, map_equivOfSubmodules_range_edge, oppositeEquiv_toLinearMap]
  exact map_assemble_range_edge_of_opposite _root_.id succ hp hq i (le_succ i)

end Copies

end QPainleve.DirectSum.Gluing
