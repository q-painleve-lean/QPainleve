/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.GenericPoint
public import QPainleve.AlgebraicGeometry.Curves.Node.Locus
public import QPainleve.AlgebraicGeometry.IdealSheaf.Boundary.Primes
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import QPainleve.AlgebraicGeometry.Curves.Node.BoundaryRestriction
import QPainleve.AlgebraicGeometry.Curves.Node.PointBlowup
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced

/-!
# Ambient primes of numbered nodal cycles

The component numbering of a nodal Cartier boundary numbers its ambient prime
divisors. The incidence of each numbered node is read from its two ordered
branches, including when both branches lie on the same component.
-/

public noncomputable section

open CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u v

namespace AlgebraicGeometry.Scheme.NodalCycleNumbering

variable {k : Type u} [Field k] [IsSepClosed k] {X : Scheme.{u}} {D : X.IdealSheafData}
  [D.subscheme.Over (Spec (.of k))] [PrestableFamily (D.subscheme ↘ Spec (.of k))]
  {ι : Type v} {p : ι → (D.subscheme ↘ Spec (.of k)).smoothLocus} {n : ℕ} [NeZero n]

local notation "C" => D.subscheme
local notation "J" => Scheme.singularLocus k C

variable (A : NodalCycleNumbering p n)

/-- The point of the ambient scheme at the specified node of the boundary cycle. -/
def ambientNode (j : ZMod n) : X := D.subschemeι ((J).subschemeι (A.node j))

/-- The ambient image of the corresponding point of the singular subscheme. -/
theorem ambientNode_def (j : ZMod n) :
    A.ambientNode j = D.subschemeι ((J).subschemeι (A.node j)) := (rfl)

/-- Distinct numbered nodes give distinct points of the ambient scheme. -/
theorem ambientNode_injective : Function.Injective A.ambientNode :=
  D.subschemeι.injective.comp (J).subschemeι.injective |>.comp A.node.injective

/-- A numbered node is a closed point of the ambient scheme. -/
theorem isClosed_ambientNode (j : ZMod n) : IsClosed ({A.ambientNode j} : Set X) := by
  rw [ambientNode_def, ← Set.image_singleton]
  exact (D.subschemeι).isClosedMap _ ((C).isClosed_singleton_of_mem_singularLocus
    PrestableFamily.atWorstNodalOfRelativeDimensionOne ((J).range_subschemeι.le ⟨_, rfl⟩))

/-- The singular scheme is étale over the separably closed ground field, so each
numbered node has residue degree one on the ambient scheme. -/
theorem residueDegree_ambientNode [X.Over (Spec (.of k))] (j : ZMod n)
    (hOver : C ↘ Spec (.of k) = D.subschemeι ≫ X ↘ Spec (.of k)) :
    (X ↘ Spec (.of k)).residueDegree (A.ambientNode j) = 1 := by
  let f := (J).subschemeι ≫ C ↘ Spec (.of k)
  have : Etale f := (C).etale_singularLocus_subschemeι_comp
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  obtain ⟨s, hs, hj⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (𝟙 (Spec (.of k)))
    (A.node j) (Subsingleton.elim _ _)
  have h : (s ≫ (J).subschemeι ≫ D.subschemeι) ≫ X ↘ Spec (.of k) = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, ← hOver]
    exact hs
  rw [ambientNode_def, ← hj]
  exact residueDegree_eq_one_of_section h default

/-- The numbered point is a node of the reduced boundary in the ambient scheme. -/
theorem isNodeOfReducedBoundary_ambientNode [X.Over (Spec (.of k))] (j : ZMod n)
    (hOver : C ↘ Spec (.of k) = D.subschemeι ≫ X ↘ Spec (.of k)) :
    D.IsNodeOfReducedBoundary (X ↘ Spec (.of k)) (A.ambientNode j) := by
  have hn : AtWorstNodalOfRelativeDimensionOne (C ↘ Spec (.of k)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have := hn.isReduced
  have := hn.syntomic
  apply (D.isNodeOfReducedBoundary_iff_of_isReduced _ _).mpr
  refine ⟨(J).subschemeι (A.node j), A.ambientNode_def j |>.symm, ?_⟩
  rw [← hOver]
  exact ((C ↘ Spec (.of k)).isNodeAt_iff_notMem_smoothLocus hn _).mpr
    (((C).mem_support_singularLocus_iff_notMem_smoothLocus _).mp
      ((J).range_subschemeι.le ⟨_, rfl⟩))

/-- Every node of the reduced boundary occurs in its cycle numbering. -/
theorem exists_ambientNode_eq [X.Over (Spec (.of k))] {x : X}
    (hx : D.IsNodeOfReducedBoundary (X ↘ Spec (.of k)) x)
    (hOver : C ↘ Spec (.of k) = D.subschemeι ≫ X ↘ Spec (.of k)) :
    ∃ j, A.ambientNode j = x := by
  have hn : AtWorstNodalOfRelativeDimensionOne (C ↘ Spec (.of k)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have := hn.isReduced
  have := hn.syntomic
  obtain ⟨z, rfl, hz⟩ := (D.isNodeOfReducedBoundary_iff_of_isReduced _ _).mp hx
  rw [← hOver] at hz
  have hs := ((C).mem_support_singularLocus_iff_notMem_smoothLocus z).mpr
    (((C ↘ Spec (.of k)).isNodeAt_iff_notMem_smoothLocus hn z).mp hz)
  obtain ⟨q, rfl⟩ := (J).range_subschemeι.ge hs
  obtain ⟨j, rfl⟩ := A.node.surjective q
  exact ⟨j, A.ambientNode_def j⟩

variable [IsLocallyNoetherian X]

/-- The numbered normalized components give exactly the prime divisors of a Cartier boundary. -/
def boundaryPrimeEquiv (hD : D.IsEffectiveCartier) : ZMod n ≃ D.boundaryPrimes := by
  let f : ZMod n → D.boundaryPrimes := fun j ↦
    ⟨D.subschemeι (A.componentGenericPoint j), mem_boundaryPrimes.mpr
      ⟨D.range_subschemeι.le ⟨_, rfl⟩, hD.coheight_subschemeι_of_isMax
        (Order.coheight_eq_zero.mp (by rw [componentGenericPoint_def]; exact
          (C).coheight_blowupComponentGeneric (A.component j)))⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    exact A.componentGenericPoint_injective
      ((D.subschemeι).injective (congrArg (fun q : D.boundaryPrimes ↦ q.val) h))
  · intro q
    obtain ⟨v, hv⟩ := hD.exists_subschemeι_blowupComponentGeneric_eq (k := k)
      (p := D.boundaryPrimeEmbedding q) (by
        simpa only [coe_boundaryPrimeEmbedding] using (mem_boundaryPrimes.mp q.property).1)
    obtain ⟨j, rfl⟩ := A.component.surjective v
    exact ⟨j, Subtype.ext (by
      simpa only [f, componentGenericPoint_def, coe_boundaryPrimeEmbedding] using hv)⟩

/-- The numbered ambient primes are exactly the codimension-one points in the support. -/
theorem mem_support_iff_mem_range_numberedPrime (hD : D.IsEffectiveCartier)
    (r : CodimensionOnePoint X) :
    (r : X) ∈ D.support ↔ r ∈ Set.range (D.boundaryPrimeEmbedding ∘ A.boundaryPrimeEquiv hD) := by
  rw [(A.boundaryPrimeEquiv hD).surjective.range_comp, range_boundaryPrimeEmbedding]
  rfl

/-- The ambient prime is the image of the numbered component's generic point. -/
@[simp]
theorem boundaryPrimeEquiv_apply_val (hD : D.IsEffectiveCartier) (j : ZMod n) :
    (A.boundaryPrimeEquiv hD j).val = D.subschemeι (A.componentGenericPoint j) := (rfl)

/-- The components through node `j` are the endpoints of its two ordered branches. -/
theorem ambientNode_mem_closure_boundaryPrime_iff (hD : D.IsEffectiveCartier) (j l : ZMod n) :
    A.ambientNode j ∈ closure {(A.boundaryPrimeEquiv hD l).val} ↔
      ∃ b : Fin 2, (TauCeti.DualGraph.cycle n).endpoint j b = l := by
  rw [ambientNode_def, boundaryPrimeEquiv_apply_val, ← Set.image_singleton,
    D.subschemeι.isClosedEmbedding.closure_image_eq]
  exact (D.subschemeι.injective.mem_set_image).trans
    (A.node_mem_closure_componentGenericPoint_iff j l)

private theorem exists_ambientNode_of_mem_closure_boundaryPrimes (hD : D.IsEffectiveCartier)
    {i j : ZMod n} (hij : i ≠ j) {x : X}
    (hi : x ∈ closure {(A.boundaryPrimeEquiv hD i).val})
    (hj : x ∈ closure {(A.boundaryPrimeEquiv hD j).val}) :
    ∃ a, A.ambientNode a = x := by
  have hnodal : AtWorstNodalOfRelativeDimensionOne (C ↘ Spec (.of k)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  let := hnodal.syntomic
  have hclosure (l : ZMod n) := (C).range_blowupComponent_comp
    (A.component l) D.subschemeι D.subschemeι.isClosedMap
  simp only [← componentGenericPoint_def] at hclosure
  obtain ⟨y, hy⟩ := (hclosure i).symm ▸ hi
  obtain ⟨z, hz⟩ := (hclosure j).symm ▸ hj
  simp only [Scheme.Hom.comp_apply] at hy hz
  have he := D.subschemeι.injective (hy.trans hz.symm)
  have hs : (J).blowupToBase (((C).blowupComponent (A.component i)).ι y) ∈ (J).support := by
    apply ((C).mem_support_singularLocus_iff_notMem_smoothLocus _).mpr
    intro hm
    have h := (C).eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus he hm
    have hd := (C).pairwise_disjoint_blowupComponent _ (A.component.injective.ne hij)
    have hz' : ((C).blowupComponent (A.component j)).ι z ∈
        (C).blowupComponent (A.component j) := z.property
    have hy' : ((C).blowupComponent (A.component i)).ι y ∈
        (C).blowupComponent (A.component j) := h.symm ▸ hz'
    exact Set.disjoint_left.mp (TopologicalSpace.Opens.coe_disjoint.mpr hd) y.property hy'
  obtain ⟨a, ha⟩ := (J).range_subschemeι.ge hs
  obtain ⟨l, rfl⟩ := A.node.surjective a
  exact ⟨l, (congrArg D.subschemeι ha).trans hy⟩

/-- Distinct components of a numbered nodal Cartier cycle meet exactly at the
numbered nodes incident to both. For a two-component cycle, both joining nodes
occur in the intersection. -/
theorem closure_boundaryPrime_inter_of_ne (hD : D.IsEffectiveCartier) {i j : ZMod n}
    (hij : i ≠ j) :
    closure {(A.boundaryPrimeEquiv hD i).val} ∩ closure {(A.boundaryPrimeEquiv hD j).val} =
      A.ambientNode '' {a | (a = i ∧ j = i + 1) ∨ (a = j ∧ i = j + 1)} := by
  have hnode (a : ZMod n) : A.ambientNode a ∈
      closure {(A.boundaryPrimeEquiv hD i).val} ∩ closure {(A.boundaryPrimeEquiv hD j).val} ↔
      (a = i ∧ j = i + 1) ∨ (a = j ∧ i = j + 1) := by
    simp only [Set.mem_inter_iff, A.ambientNode_mem_closure_boundaryPrime_iff, Fin.exists_fin_two]
    simp
    grind
  ext x
  constructor
  · rintro ⟨hi, hj⟩
    obtain ⟨a, rfl⟩ := A.exists_ambientNode_of_mem_closure_boundaryPrimes hD hij hi hj
    exact ⟨a, (hnode a).mp ⟨hi, hj⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact (hnode a).mpr ha

end AlgebraicGeometry.Scheme.NodalCycleNumbering
