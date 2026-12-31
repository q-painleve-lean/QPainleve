/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Locus
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.Basic
public import TauCeti.RingTheory.Node.Branches

import QPainleve.AlgebraicGeometry.Curves.Node.Split
import QPainleve.AlgebraicGeometry.IdealSheaf.ClosedImmersion
import QPainleve.Geometry.Toric.Algebraic.Cone.TwoDimensional
import QPainleve.Geometry.Toric.Algebraic.BaseChange.RayIdeal
import QPainleve.Geometry.Toric.Algebraic.Surface.Adjacency
import QPainleve.Geometry.Toric.Algebraic.Surface.TwoDimensional
import QPainleve.RingTheory.Node.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.RingTheory.Node.Reduced

/-!
# Nodes in regular toric surface boundaries

On the affine chart of a two-dimensional regular cone, the two ray divisors
are the coordinate axes and the distinguished point is their common origin.
The reduced boundary at that point is therefore the split node
`Spec k[x,y]/(xy)`. The comparison uses the regular affine chart coordinates
and its split-node singular locus. For a complete rank-two fan, these charts
cover the reduced boundary and identify its nodes with the two-ray cones.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric

universe u

/-- The two-ray charts cover a complete regular fan of lattice rank two. -/
theorem Fan.exists_twoRayChart_apply_eq (R : Type u) [CommRing R] {N : Type u} {V : Type*}
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (Φ : Fan i)
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (hdim : Module.finrank ℤ N = 2) (x : Φ.finiteFanScheme R) :
    ∃ (υ : Φ.cones) (_ : Nat.card (ToricRay υ.val) = 2)
      (y : affineChart R Φ.lattice υ.val), Φ.affineChartι R υ y = x := by
  let C := {υ : Φ.cones // Nat.card (ToricRay υ.val) = 2}
  have hC (σ : Φ.cones) : ∃ υ : C, σ ≤ υ.val := by
    obtain ⟨υ, hσυ, hυ⟩ := exists_le_cone_of_card_toricRay_eq_two hΦ hc hdim σ
    exact ⟨⟨υ, hυ⟩, hσυ⟩
  obtain ⟨υ, hy⟩ := Φ.exists_mem_range_affineChartι_of_forall_le R Subtype.val hC x
  exact ⟨υ.val, υ.property, hy⟩

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

private theorem exists_twoRayChartCoordinates {C : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hC : IsRegularCone i C)
    (hN : Module.finrank ℤ N = 2) (hc : Nat.card (ToricRay C) = 2) :
    ∃ (r : Fin 2 ≃ ToricRay C) (e : affineChartRing k hi C ≃ₐ[k] MvPolynomial (Fin 2) k),
      (∀ j, rayChartIdeal hi hC.toIsToricCone k (r j) =
        Ideal.span {e.symm (MvPolynomial.X j)}) ∧
      (NodeAlgebra.origin k).comp ((NodeAlgebra.mk 0).comp e.toAlgHom) =
        facePointAlgebraHom hi (⊤ : C.Face) k := by
  classical
  obtain ⟨r, b, hb⟩ := hC.exists_basis_primitiveGenerators hi hN hc
  let b' := b.reindex (r.trans (Equiv.sumEmpty (ToricRay C) (Fin 0)).symm)
  have hb' (j : Fin 2) : b' (Sum.inl (r j)) = b j := by simp [b']
  have hprim (t : ToricRay C) : IsPrimitiveGenerator i t (b' (Sum.inl t)) := by
    obtain ⟨j, rfl⟩ := r.surjective t
    rw [hb', hb]
    exact isPrimitiveGenerator_primitiveGenerator hi hC.toIsToricCone _
  let e := (affineChartRingEquivMvPolynomial hi hC.toIsToricCone hprim k).trans
    ((MvPolynomial.mapAlgEquiv (ToricRay C) (AddMonoidAlgebra.uniqueAlgEquiv k (Fin 0 →₀ ℤ))).trans
      (MvPolynomial.renameEquiv k r.symm))
  have hX (j : Fin 2) : e.symm (MvPolynomial.X j) =
      AddMonoidAlgebra.single (dualSemigroupCoord hi hC.toIsToricCone hprim (Sum.inl (r j))) 1 := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    dsimp only [e, AlgEquiv.trans_apply]
    rw [affineChartRingEquivMvPolynomial_rayCoord]
    simp
  refine ⟨r, e, fun j ↦ ?_, ?_⟩
  · rw [hX, rayChartIdeal_eq_span_rayCoordinate hi hC.toIsToricCone (r j) k hprim]
  · apply (AlgHom.cancel_right (f := e.symm.toAlgHom) e.symm.surjective).mp
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
      NodeAlgebra.mk_X, NodeAlgebra.origin_coord]
    rw [hX]
    symm
    apply facePointAlgebraHom_top_single_eq_zero_of_pos k hi hC.toIsToricCone (r j)
    rw [← (hprim (r j)).eq_primitiveGenerator hi hC.toIsToricCone,
      dualSemigroupCoord_apply_basis_self]
    exact zero_lt_one

namespace Fan

variable {Φ : Fan i}

private theorem comap_boundaryIdeal_eq_ker_nodeChart (hΦ : Φ.IsRegular) (σ : Φ.cones)
    (r : Fin 2 ≃ ToricRay σ.val)
    (e : affineChartRing k Φ.lattice σ.val ≃ₐ[k] MvPolynomial (Fin 2) k)
    (hr : ∀ j, rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) k (r j) =
      Ideal.span {e.symm (MvPolynomial.X j)}) :
    let a := (NodeAlgebra.mk 0).comp e.toAlgHom
    (Φ.boundaryIdealSheaf k).comap (Φ.affineChartι k σ) =
      (Spec.map (CommRingCat.ofHom a.toRingHom)).ker := by
  classical
  let : Fintype (ToricRay σ.val) := Fintype.ofEquiv _ r
  intro a
  rw [Φ.comap_affineChartι_boundaryIdealSheaf_of_isRegularCone k σ
    (isRegular_iff.mp hΦ _ σ.property), Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom]
  rw [← Fintype.prod_equiv r _ _ (fun _ ↦ rfl), Fin.prod_univ_two, hr, hr,
    Ideal.span_singleton_mul_span_singleton]
  rw [show RingHom.ker a.toRingHom = _ from NodeAlgebra.ker_mk_zero_comp_algEquiv e]

/-- The reduced boundary on the chart of a two-ray cone is the split node. The
comparison is a pullback of the ambient affine toric chart along the boundary inclusion. -/
theorem exists_isPullback_boundaryIdeal_splitNode (hΦ : Φ.IsRegular) (σ : Φ.cones)
    (hN : Module.finrank ℤ N = 2) (hc : Nat.card (ToricRay σ.val) = 2) :
    ∃ (q : Spec (.of (NodeAlgebra k 0)) ⟶ affineChart k Φ.lattice σ.val)
      (b : Spec (.of (NodeAlgebra k 0)) ⟶ (Φ.boundaryIdealSheaf k).subscheme),
      IsPullback q b (Φ.affineChartι k σ) (Φ.boundaryIdealSheaf k).subschemeι ∧
      b ≫ (Φ.boundaryIdealSheaf k).subschemeι ≫ (Φ.finiteFanSchemeToSpec k) =
        Spec.map (CommRingCat.ofHom (algebraMap k (NodeAlgebra k 0))) ∧
      Spec.map (CommRingCat.ofHom (NodeAlgebra.origin k).toRingHom) ≫ q ≫
        Φ.affineChartι k σ = Φ.distinguishedSection (R := k) σ := by
  obtain ⟨r, e, hr, ho⟩ := exists_twoRayChartCoordinates k Φ.lattice
    ((isRegular_iff.mp hΦ) σ.val σ.property) hN hc
  let a := (NodeAlgebra.mk 0).comp e.toAlgHom
  let q : Spec (.of (NodeAlgebra k 0)) ⟶ affineChart k Φ.lattice σ.val :=
    Spec.map (CommRingCat.ofHom a.toRingHom)
  let j := Φ.affineChartι k σ
  let D := Φ.boundaryIdealSheaf k
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ ((NodeAlgebra.mk_surjective 0).comp e.surjective)
  have hker : D.comap j = q.ker := comap_boundaryIdeal_eq_ker_nodeChart k hΦ σ r e hr
  let b := IsClosedImmersion.lift D.subschemeι (q ≫ j) (by
    rw [ker_subschemeι, Scheme.Hom.ker_comp, ← hker]
    exact le_map_comap _ _)
  have hb : b ≫ D.subschemeι = q ≫ j := IsClosedImmersion.lift_fac _ _ _
  refine ⟨q, b, isPullback_of_isClosedImmersion q D.subschemeι b j hb.symm (by
    rwa [ker_subschemeι]), ?_, ?_⟩
  · rw [← Category.assoc, hb, Category.assoc,
      Φ.affineChartι_finiteFanSchemeToSpec k]
    dsimp only [q]
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact a.commutes c
  · rw [Φ.distinguishedSection_def (R := k), ← Category.assoc]
    dsimp only [q]
    rw [← Spec.map_comp]
    have ha : CommRingCat.ofHom a.toRingHom ≫ CommRingCat.ofHom (NodeAlgebra.origin k).toRingHom =
        CommRingCat.ofHom (facePointAlgebraHom Φ.lattice (⊤ : σ.val.Face) k).toRingHom := by
      rw [← CommRingCat.ofHom_comp]
      exact congrArg (fun g : affineChartRing k Φ.lattice σ.val →ₐ[k] k ↦
        CommRingCat.ofHom g.toRingHom) ho
    rw [ha]

/-- The distinguished point of a two-dimensional cone of a regular surface fan is a
node of the reduced toric boundary. This holds for noncomplete fans as well. -/
theorem isNodeOfReducedBoundary_distinguishedSection (hΦ : Φ.IsRegular) (σ : Φ.cones)
    (hN : Module.finrank ℤ N = 2) (hc : Nat.card (ToricRay σ.val) = 2) :
    (Φ.boundaryIdealSheaf k).IsNodeOfReducedBoundary (Φ.finiteFanSchemeToSpec k)
      (Φ.distinguishedSection (R := k) σ (IsLocalRing.closedPoint k)) := by
  obtain ⟨q, b, hpb, hbase, ho⟩ := Φ.exists_isPullback_boundaryIdeal_splitNode k hΦ σ hN hc
  let D := Φ.boundaryIdealSheaf k
  let x := Spec.map (CommRingCat.ofHom (NodeAlgebra.origin k).toRingHom)
    (IsLocalRing.closedPoint k)
  have : IsOpenImmersion b := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    hpb inferInstance
  have : IsReduced D.subscheme := by
    dsimp only [D]
    infer_instance
  refine (D.isNodeOfReducedBoundary_iff_of_isReduced _ _).mpr ⟨b x, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ← hpb.w]
    exact congrArg (fun a : Spec (.of k) ⟶ (Φ.finiteFanScheme k) ↦
      a (IsLocalRing.closedPoint k)) ho
  · apply (Scheme.Hom.isNodeAt_comp_iff_of_isOpenImmersion
      (D.subschemeι ≫ (Φ.finiteFanSchemeToSpec k)) b x).mp
    rw [hbase]
    exact (NodeAlgebra.isNodeAt_iff_mem_range_origin x).mpr ⟨IsLocalRing.closedPoint k, rfl⟩

/-- Every point of a complete regular toric surface outside the nodes of the reduced
boundary belongs to a ray chart. -/
theorem exists_rayChart_of_not_isNodeOfReducedBoundary
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (hdim : Module.finrank ℤ N = 2)
    {x : (Φ.finiteFanScheme k)}
    (hn : ¬ (Φ.boundaryIdealSheaf k).IsNodeOfReducedBoundary
      (Φ.finiteFanSchemeToSpec k) x) :
    ∃ ρ : Φ.Ray, x ∈ Set.range (Φ.affineChartι k ρ.toCone) := by
  obtain ⟨σ, hσ, y, rfl⟩ := Φ.exists_twoRayChart_apply_eq k hΦ hc hdim x
  classical
  have hnot : ¬ (⨆ t : ToricRay σ.val, rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) k t) ≤
      y.asIdeal := by
    rw [iSup_rayChartIdeal_eq_ker_facePointAlgebraHom k Φ.lattice (Φ.isToricCone σ.property)
      (isRegular_iff.mp hΦ _ σ.property) (hσ.trans hdim.symm)]
    intro h
    apply hn
    rw [(ker_facePointAlgebraHom_le_iff Φ.lattice (⊤ : σ.val.Face) k y).mp h]
    have hnσ := Φ.isNodeOfReducedBoundary_distinguishedSection k hΦ σ hdim hσ
    rwa [distinguishedSection_def, Scheme.Hom.comp_apply _ _
      (show Spec (.of k) from IsLocalRing.closedPoint k)] at hnσ
  obtain ⟨t, ht⟩ := not_forall.mp (fun h ↦ hnot (iSup_le h))
  obtain ⟨r, hrt, -⟩ := (Nat.card_eq_two_iff' t).mp hσ
  exact ⟨Ray.ofToricRay Φ σ r, Φ.mem_range_rayChart_of_not_mem_otherRayIdeal k σ hΦ hσ hrt y ht⟩

local notation "D" => Φ.boundaryIdealSheaf k
local notation "boundaryMap" => subschemeι D ≫ (Φ.finiteFanSchemeToSpec k)

/-- The reduced boundary of a complete regular surface fan is nodal over the coefficient field. -/
theorem atWorstNodalOfRelativeDimensionOne_toricBoundary
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (hdim : Module.finrank ℤ N = 2) : AtWorstNodalOfRelativeDimensionOne boundaryMap := by
  classical
  let J := {σ : Φ.cones // Nat.card (ToricRay σ.val) = 2}
  choose q b hpb hbase _ using fun σ : J ↦
    Φ.exists_isPullback_boundaryIdeal_splitNode k hΦ σ.val hdim σ.property
  let (σ : J) : IsOpenImmersion (b σ) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hpb σ) inferInstance
  let U : (D).subscheme.OpenCover := Scheme.Cover.mkOfCovers J _ b (by
    intro x
    obtain ⟨σ, hσ, y, hy⟩ := Φ.exists_twoRayChart_apply_eq k hΦ hc hdim ((D).subschemeι x)
    refine ⟨⟨σ, hσ⟩, ?_⟩
    rw [← Set.mem_range, Scheme.Pullback.range_snd_of_isPullback (hpb ⟨σ, hσ⟩)]
    exact ⟨y, hy⟩)
  refine IsZariskiLocalAtSource.of_openCover (P := @AtWorstNodalOfRelativeDimensionOne) U ?_
  intro σ
  -- Unfold the cover member so that its inclusion is the chosen split-node chart.
  change AtWorstNodalOfRelativeDimensionOne (b σ ≫ boundaryMap)
  exact (hbase (σ : J)).symm ▸ NodeAlgebra.atWorstNodalOfRelativeDimensionOne 0

/-- Each node of the reduced boundary is the distinguished point of a unique two-ray
cone, and each such cone gives a node. -/
theorem isNodeOfReducedBoundary_iff_existsUnique_twoRayCone (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (hdim : Module.finrank ℤ N = 2) {x : (Φ.finiteFanScheme k)} :
    (D).IsNodeOfReducedBoundary (Φ.finiteFanSchemeToSpec k) x ↔
      ∃! σ : Φ.cones, Nat.card (ToricRay σ.val) = 2 ∧
        Φ.distinguishedSection (R := k) σ (IsLocalRing.closedPoint k) = x := by
  have : IsReduced (D).subscheme := by
    infer_instance
  constructor
  · rw [isNodeOfReducedBoundary_iff_of_isReduced]
    rintro ⟨z, rfl, hz⟩
    obtain ⟨σ, hσ, y, hy⟩ := Φ.exists_twoRayChart_apply_eq k hΦ hc hdim ((D).subschemeι z)
    obtain ⟨q, b, hpb, hbase, ho⟩ := Φ.exists_isPullback_boundaryIdeal_splitNode k hΦ σ hdim hσ
    have : IsOpenImmersion b :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb inferInstance
    have hz' : z ∈ Set.range b := by
      rw [Scheme.Pullback.range_snd_of_isPullback hpb]
      exact ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := hz'
    have hw := (Scheme.Hom.isNodeAt_comp_iff_of_isOpenImmersion boundaryMap b w).mpr hz
    rw [hbase] at hw
    obtain ⟨o, rfl⟩ := (NodeAlgebra.isNodeAt_iff_mem_range_origin w).mp hw
    have hcomp : Spec.map (CommRingCat.ofHom (NodeAlgebra.origin k).toRingHom) ≫
        b ≫ (D).subschemeι = Φ.distinguishedSection (R := k) σ := by
      rw [← hpb.w, ho]
    have ho' : o = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    subst o
    have hx := congrArg
      (fun a : Spec (.of k) ⟶ (Φ.finiteFanScheme k) ↦ a (IsLocalRing.closedPoint k)) hcomp.symm
    refine ⟨σ, ⟨hσ, hx⟩, fun τ ⟨hτ, hpt⟩ ↦ ?_⟩
    apply Φ.eq_of_le_fullCone hΦ hdim hτ
    let p : Spec (.of k) := IsLocalRing.closedPoint k
    have hm := (Φ.distinguishedSection_mem_range_affineChartι_iff (R := k) σ σ p).mpr le_rfl
    exact (Φ.distinguishedSection_mem_range_affineChartι_iff (R := k) τ σ p).mp
      ((hpt.trans hx.symm).symm ▸ hm)
  · rintro ⟨σ, ⟨hσ, rfl⟩, -⟩
    exact Φ.isNodeOfReducedBoundary_distinguishedSection k hΦ σ hdim hσ

end Fan

end TauCeti.Toric

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (R : Type u) [CommRing R]
  (Ω : Fan i) (hreg : Ω.IsRegular) (hN : Module.finrank ℤ N = 2) {α β : Ω.Ray}

include hreg hN in
private theorem eq_cone_of_two_rays (hne : α ≠ β) {σ σ' : Ω.cones}
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ)
    (hα' : α.toCone ≤ σ') (hβ' : β.toCone ≤ σ') : σ = σ' := by
  exact Subtype.ext ((cone_eq_sup_of_ray_ne_of_le hreg hN hne hα hβ).trans
    (cone_eq_sup_of_ray_ne_of_le hreg hN hne hα' hβ').symm)

include hreg hN in
private theorem comap_sup_rayIdealSheaf_eq_ker (hne : α ≠ β) (σ : Ω.cones)
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ) :
    (Ω.rayIdealSheaf R α ⊔ Ω.rayIdealSheaf R β).comap (Ω.affineChartι R σ) =
      (Spec.map (CommRingCat.ofHom
        (facePointAlgebraHom Ω.lattice (⊤ : σ.val.Face) R).toRingHom)).ker := by
  classical
  let r := α.toToricRay Ω σ hα
  let t := β.toToricRay Ω σ hβ
  have hpair : ({r, t} : Set (ToricRay σ.val)) = Set.univ :=
    Ω.toricRays_eq_pair ((isRegular_iff.1 hreg) _ σ.property) hN hne hα hβ
  have hcard : Nat.card (ToricRay σ.val) = Module.finrank ℤ N :=
    (Ω.card_toricRay_eq_two_of_ray_ne_of_le hreg hN hne hα hβ).trans hN.symm
  let I := fun r ↦ rayChartIdeal Ω.lattice (Ω.isToricCone σ.property) R r
  have hsup : (⨆ u, I u) = I r ⊔ I t := by
    rw [← iSup_pair, hpair]
    simp
  rw [comap_sup, Ω.comap_affineChartι_rayIdealSheaf_of_le R α σ hα,
    Ω.comap_affineChartι_rayIdealSheaf_of_le R β σ hβ, Scheme.Hom.ker_Spec_map]
  let f := (Scheme.ΓSpecIso (.of (affineChartRing R Ω.lattice σ.val))).inv.hom
  let e := (equivOfIsAffine (X := affineChart R Ω.lattice σ.val)).symm.toOrderIso
  -- On the affine chart, ideals of global sections compute ideal sheaves and their sup.
  change e ((I r).map f) ⊔ e ((I t).map f) =
    e ((RingHom.ker (facePointAlgebraHom Ω.lattice (⊤ : σ.val.Face) R).toRingHom).map f)
  rw [← e.map_sup, ← Ideal.map_sup, ← hsup,
    iSup_rayChartIdeal_eq_ker_facePointAlgebraHom R Ω.lattice _
      (isRegular_iff.1 hreg _ σ.property) hcard]

include hreg hN in
/-- The scheme-theoretic intersection of distinct ray divisors in a common cone is the
distinguished section of that cone. -/
theorem sup_rayIdealSheaf_eq_ker_distinguishedSection (hne : α ≠ β) (σ : Ω.cones)
    (hα : α.toCone ≤ σ) (hβ : β.toCone ≤ σ) :
    Ω.rayIdealSheaf R α ⊔ Ω.rayIdealSheaf R β =
      (Ω.distinguishedSection (R := R) σ).ker := by
  rw [Ω.distinguishedSection_def (R := R)]
  let J := Ω.rayIdealSheaf R α ⊔ Ω.rayIdealSheaf R β
  let j := Ω.affineChartι R σ
  have hsupport : (J.support : Set (Ω.finiteFanScheme R)) ⊆ Set.range j := by
    intro x hx
    obtain ⟨σ', y, rfl⟩ := Ω.exists_affineChartι_apply_eq R x
    suffices σ' = σ by subst σ'; exact ⟨y, rfl⟩
    have hy : y ∈ (J.comap (Ω.affineChartι R σ')).support := by
      rwa [support_comap]
    by_contra hne'
    have hmiss : ¬ (α.toCone ≤ σ' ∧ β.toCone ≤ σ') :=
      fun hh ↦ hne' (eq_cone_of_two_rays Ω hreg hN hne hh.1 hh.2 hα hβ)
    rcases not_and_or.mp hmiss with h | h
    · simp only [J, comap_sup, Ω.comap_affineChartι_rayIdealSheaf_of_not_le R α σ' h, top_sup_eq,
        support_top] at hy
      exact hy
    · simp only [J, comap_sup, Ω.comap_affineChartι_rayIdealSheaf_of_not_le R β σ' h, sup_top_eq,
        support_top] at hy
      exact hy
  let f := IsOpenImmersion.lift j J.subschemeι (by rwa [range_subschemeι])
  have hf : f ≫ j = J.subschemeι := IsOpenImmersion.lift_fac _ _ _
  have hj : J = (J.comap j).map j := by
    rw [← J.ker_subschemeι, ← hf, Scheme.Hom.ker_comp, comap_map_of_flat_of_mono]
  refine hj.trans ?_
  rw [comap_sup_rayIdealSheaf_eq_ker R Ω hreg hN hne σ hα hβ, map_ker]

end TauCeti.Toric.Fan
