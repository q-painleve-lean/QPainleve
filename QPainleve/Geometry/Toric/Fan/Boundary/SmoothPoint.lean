/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Locus
public import QPainleve.Geometry.Toric.Fan.Boundary.InternalCenter

import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.Geometry.Toric.Fan.Boundary.Node
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-!
# Binomial coordinates of smooth toric boundary points

A smooth closed point of a complete regular toric surface boundary lies on a ray orbit.
In its determinant character coordinate, the reduced point ideal is the internal center
with parameter minus the reciprocal of the orbit coordinate.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] [IsAlgClosed k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

variable (b : Module.Basis (Fin 2) ℤ N)

local notation "rankTwo" => (Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2))
local notation "χ(" ρ ")" => LinearMap.toAddMonoidHom (b.detDualEquiv (Ray.primitiveGenerator ρ))

/-- The reduced ideal of a smooth closed point of a complete regular toric boundary
is a binomial center ideal in any chosen oriented lattice basis. -/
theorem exists_internalCenter_eq_ker_fromSpecResidueField
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (p : (Φ.toricBoundaryIdeal k hc.nonempty_cones).subscheme) (hp : IsClosed ({p} : Set _))
    (hs : (((Φ.toricBoundaryIdeal k hc.nonempty_cones).subschemeι ≫
      (Φ.finiteFanSchemeToSpec k)).stalkMap p).hom.FormallySmooth) :
    let := hc.nonempty_cones
    ∃ (ρ : Φ.Ray) (a : kˣ),
      (ρ.internalCenter b a).val =
        ((Φ.toricBoundaryIdeal k hc.nonempty_cones).subscheme.fromSpecResidueField p).ker := by
  let := hc.nonempty_cones
  let D := Φ.toricBoundaryIdeal k hc.nonempty_cones
  let s := D.subschemeι ≫ (Φ.finiteFanSchemeToSpec k)
  have hnodal := Φ.atWorstNodalOfRelativeDimensionOne_toricBoundary k hΦ hc rankTwo
  have := hnodal.syntomic
  have : IsReduced D.subscheme := by
    dsimp only [D]
    infer_instance
  have hnot : ¬ D.IsNodeOfReducedBoundary (Φ.finiteFanSchemeToSpec k) (D.subschemeι p) := by
    rw [D.isNodeOfReducedBoundary_iff_of_isReduced]
    rintro ⟨z, hz, hn⟩
    exact hn.not_formallySmooth_stalkMap ((D.subschemeι.isClosedEmbedding.injective hz).symm ▸ hs)
  obtain ⟨ρ, hρ⟩ := Φ.exists_rayChart_of_not_isNodeOfReducedBoundary k hΦ hc rankTwo hnot
  have hm : χ(ρ) ρ.primitiveGenerator = 0 := b.detDualEquiv_self _
  let f := pointOfClosedPoint s p hp
  have hf : D.subschemeι (f (IsLocalRing.closedPoint k)) ∈
      Set.range (Φ.affineChartι k ρ.toCone) := by
    rw [show f (IsLocalRing.closedPoint k) = p from pointOfClosedPoint_apply s p hp _]
    exact hρ
  obtain ⟨a, ha⟩ := ρ.exists_binomialCenterOnBoundary_eq_of_mem_rayChart rankTwo hm
    (ρ.surjective_detCharacter b) f (pointOfClosedPoint_comp s p hp) hf
  refine ⟨ρ, a, ?_⟩
  rw [Ray.internalCenter_val, ha, f.ker_eq_ker_fromSpecResidueField]
  exact congrArg (fun x ↦ (D.subscheme.fromSpecResidueField x).ker)
    (pointOfClosedPoint_apply s p hp (IsLocalRing.closedPoint k))

/-- On a boundary identified with the reduced toric boundary, a smooth closed point
still has the ideal of a binomial center in the fixed lattice basis. -/
theorem exists_internalCenter_eq_ker_fromSpecResidueField_of_iso
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) {Z : Scheme.{u}} {f : Z ⟶ Spec (.of k)}
    (e : (Φ.toricBoundaryIdeal k hc.nonempty_cones).subscheme ≅ Z)
    (he : e.hom ≫ f = (Φ.toricBoundaryIdeal k hc.nonempty_cones).subschemeι ≫
      Φ.finiteFanSchemeToSpec k)
    (p : Z) (hp : IsClosed ({p} : Set Z)) (hs : (f.stalkMap p).hom.FormallySmooth) :
    let := hc.nonempty_cones
    ∃ (ρ : Φ.Ray) (a : kˣ),
      ((ρ.internalCenter b a).val.comap e.inv) = (Z.fromSpecResidueField p).ker := by
  let := hc.nonempty_cones
  let q := e.inv p
  have hq : IsClosed ({q} : Set (Φ.toricBoundaryIdeal k hc.nonempty_cones).subscheme) := by
    simpa only [Set.image_singleton] using e.inv.isClosedMap _ hp
  have hqp : e.hom q = p := (Scheme.homeoOfIso e).apply_symm_apply p
  have hSmooth : ((e.hom ≫ f).stalkMap q).hom.FormallySmooth :=
    (RingHom.FormallySmooth.respectsIso.stalkMap_comp_isOpenImmersion_iff _ _ _).mpr
      (hqp.symm ▸ hs)
  rw [he] at hSmooth
  obtain ⟨ρ, a, h⟩ :=
    Φ.exists_internalCenter_eq_ker_fromSpecResidueField k b hΦ hc q hq hSmooth
  refine ⟨ρ, a, ?_⟩
  rw [← map_hom_eq_comap_inv, h, Scheme.Hom.map_ker_fromSpecResidueField, hqp]

local notation "X" => (Φ.finiteFanScheme k)
local notation "f" => (Φ.finiteFanSchemeToSpec k)

/-- A closed point in the smooth part of a complete regular toric surface boundary is
specified by a unique ray and binomial parameter, at the level of the reduced point ideal
on the surface. -/
theorem existsUnique_internalCenter_of_mem_boundary_of_not_isNode
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) {p : X} (hp : IsClosed ({p} : Set X))
    (hmem : p ∈ (Φ.toricBoundaryIdeal k hc.nonempty_cones).support)
    (hn : ¬ (Φ.toricBoundaryIdeal k hc.nonempty_cones).IsNodeOfReducedBoundary f p) :
    letI := hc.nonempty_cones
    ∃! a : Φ.Ray × kˣ, (a.1.internalCenter b a.2).val.map
      (Φ.toricBoundaryIdeal k hc.nonempty_cones).subschemeι =
        (Scheme.fromSpecResidueField X p).ker := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let D := Φ.toricBoundaryIdeal k hc.nonempty_cones
  have hn' : AtWorstNodalOfRelativeDimensionOne (D.subschemeι ≫ f) :=
    Φ.atWorstNodalOfRelativeDimensionOne_toricBoundary k hΦ hc rankTwo
  have : IsReduced D.subscheme := by
    dsimp only [D]
    infer_instance
  obtain ⟨q, hq, hs⟩ := D.exists_mem_smoothLocus_of_mem_support_of_not_isNodeOfReducedBoundary
    f hn' hmem hn
  have hclosed : IsClosed ({q} : Set D.subscheme) := by
    rw [← D.subschemeι.isClosedEmbedding.injective.preimage_image {q}, Set.image_singleton, hq]
    exact hp.preimage D.subschemeι.continuous
  let := hn'.syntomic
  obtain ⟨ρ, c, he⟩ := exists_internalCenter_eq_ker_fromSpecResidueField k b hΦ hc q hclosed
    (Scheme.Hom.mem_smoothLocus.mp hs)
  have hI : (ρ.internalCenter b c).val.map D.subschemeι =
      (Scheme.fromSpecResidueField X p).ker := by
    rw [he, D.subschemeι.map_ker_fromSpecResidueField, hq]
  refine ⟨(ρ, c), hI, fun a ha ↦ ?_⟩
  by_contra hne
  have hdis := (disjoint_support_map_internalCenter_iff b D.subschemeι a.1 ρ a.2 c).mpr hne
  rw [ha, hI] at hdis
  have hm : p ∈ (Scheme.fromSpecResidueField X p).ker.support := by
    rw [← SetLike.mem_coe, Scheme.support_ker_fromSpecResidueField_of_isClosed hp]
    exact Set.mem_singleton p
  exact Set.disjoint_left.mp hdis hm hm

/-- A scheme isomorphism carrying the toric boundary transports the unique binomial
center determined by a closed point away from the boundary nodes. -/
theorem existsUnique_internalCenter_of_mem_boundary_of_not_isNode_of_iso
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}
    (e : X ≅ Y) (he : e.hom ≫ g = f) (J : Y.IdealSheafData)
    (hJ : J.comap e.hom = Φ.toricBoundaryIdeal k hc.nonempty_cones)
    {p : Y} (hp : IsClosed ({p} : Set Y)) (hmem : p ∈ J.support)
    (hn : ¬ J.IsNodeOfReducedBoundary g p) :
    let := hc.nonempty_cones
    ∃! a : Φ.Ray × kˣ,
      (a.1.internalCenter b a.2).val.map
        ((Φ.toricBoundaryIdeal k hc.nonempty_cones).subschemeι ≫ e.hom) =
          (Y.fromSpecResidueField p).ker := by
  let := hc.nonempty_cones
  let x := e.inv p
  have hx : e.hom x = p := (Scheme.homeoOfIso e).apply_symm_apply p
  have hclosed : IsClosed ({x} : Set X) := by
    simpa only [Set.image_singleton] using e.inv.isClosedMap _ hp
  have hm : x ∈ (Φ.toricBoundaryIdeal k hc.nonempty_cones).support := by
    rw [← hJ, support_comap]
    change e.hom x ∈ J.support
    rwa [hx]
  have hn' : ¬ (Φ.toricBoundaryIdeal k hc.nonempty_cones).IsNodeOfReducedBoundary f x := by
    rw [← hJ, ← he]
    exact fun h ↦ hn (hx ▸ (J.isNodeOfReducedBoundary_comap_iff_of_isOpenImmersion
      g e.hom x).mp h)
  have hker : ((X).fromSpecResidueField x).ker.map e.hom = (Y.fromSpecResidueField p).ker := by
    rw [Scheme.Hom.map_ker_fromSpecResidueField, hx]
  apply (existsUnique_congr (fun a : Φ.Ray × kˣ ↦ ?_)).mpr
    (Φ.existsUnique_internalCenter_of_mem_boundary_of_not_isNode k b hΦ hc hclosed hm hn')
  rw [map_comp, ← hker]
  exact ⟨fun h ↦ by
    simpa only [comap_map_of_isClosedImmersion] using
      congrArg (fun I : Y.IdealSheafData ↦ I.comap e.hom) h,
    congrArg (fun I : (X).IdealSheafData ↦ I.map e.hom)⟩

end TauCeti.Toric.Fan
