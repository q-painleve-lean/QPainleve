/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Refinement
public import QPainleve.AlgebraicGeometry.Curves.Node.Locus

import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.Blowup.Modification
import QPainleve.AlgebraicGeometry.IdealSheaf.Restriction
import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal

/-!
# Common refinements of nodal boundary blowups

Nodal boundary towers blow up nonsmooth nodal points of the reduced total
transform on each successive scheme. Two such towers admit a common nodal
refinement, and the same holds for a finite family. The final isomorphisms
respect the morphisms to the base scheme and identify the reduced boundaries.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Scheme.IdealSheafData

universe u

namespace QPainleve.BlowupTower

variable {S K X Y Z : Scheme.{u}} {m n : ℕ}

/-- The reduced total transform of `D` has a node at every blowup center of the tower. -/
abbrev IsNodalBoundaryTower (D : S.IdealSheafData) (s : S ⟶ K) (π : X ⟶ S)
    (T : BlowupTower X n Y) : Prop :=
  IsPointTowerWith (fun {_} g p ↦ (D.comap g).IsNodeOfReducedBoundary (g ≫ s) p) π T

/-- Blowing up a closed node of the reduced boundary gives a one-step nodal tower. -/
theorem IsNodalBoundaryTower.of_node {D : X.IdealSheafData} {s : X ⟶ K} {p : X}
    (hp : IsClosed ({p} : Set X)) (hn : D.IsNodeOfReducedBoundary s p) :
    IsNodalBoundaryTower D s (𝟙 X)
      (BlowupTower.nil.snoc (vanishingIdeal ⟨closure ({p} : Set X), isClosed_closure⟩)) := by
  refine .snoc .nil p hp (Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p).symm ?_
  simpa only [toBase_nil, comap_id, Category.id_comp, Category.comp_id] using hn

private theorem isLocal_node (D : S.IdealSheafData) (s : S ⟶ K) :
    PointCondition.IsLocal (fun {_} g p ↦ (D.comap g).IsNodeOfReducedBoundary (g ≫ s) p) := by
  constructor
  intro A B f g x hx hn
  rw [D.comap_comp, Category.assoc]
  exact ((D.comap g).isNodeOfReducedBoundary_comap_iff_of_mem_isoLocus (g ≫ s) f hx).mpr hn

/-- A nodal blowup tower is an isomorphism away from the nodes of the original reduced boundary. -/
theorem IsNodalBoundaryTower.centre_subset_nodes {D : X.IdealSheafData} {s : X ⟶ K}
    {T : BlowupTower X n Y} (hT : IsNodalBoundaryTower D s (𝟙 X) T) :
    T.toBase.centre ⊆ {x | D.IsNodeOfReducedBoundary s x} := by
  induction hT with
  | nil =>
    rw [toBase_nil, (Scheme.Hom.centre_eq_empty_iff (𝟙 X)).mpr inferInstance]
    exact Set.empty_subset _
  | @snoc n Y T J hT p hp hJ hP ih =>
    have hJsupport : (J.support : Set Y) = {p} :=
      hJ.symm ▸ Scheme.support_ker_fromSpecResidueField_of_isClosed hp
    have hcentre : (J.blowupToBase ≫ T.toBase).centre ⊆
        T.toBase.centre ∪ {T.toBase p} := by
      refine (Scheme.Hom.centre_comp_subset J.blowupToBase T.toBase).trans ?_
      simpa only [hJsupport, Set.image_singleton] using
        Set.union_subset_union_right T.toBase.centre (Set.image_mono J.centre_blowupToBase_subset)
    rw [toBase_snoc]
    intro x hx
    rcases hcentre hx with hx | hx
    · exact ih hx
    · obtain rfl := Set.mem_singleton_iff.mp hx
      by_cases hpcentre : T.toBase p ∈ T.toBase.centre
      · exact ih hpcentre
      · have hpiso : T.toBase p ∈ T.toBase.isoLocus := by
          simpa only [Scheme.Hom.centre_def, Set.mem_compl_iff, not_not, SetLike.mem_coe]
            using hpcentre
        apply (D.isNodeOfReducedBoundary_comap_iff_of_mem_isoLocus s T.toBase hpiso).mp
        simpa only [Category.comp_id] using hP

/-- The nodal condition on a tower depends on the reduced boundary pulled back
to its base and on the induced structure morphism. -/
theorem IsNodalBoundaryTower.congr
    {D : S.IdealSheafData} {E : Z.IdealSheafData} {s : S ⟶ K} {t : Z ⟶ K}
    {π : X ⟶ S} {ρ : X ⟶ Z} {T : BlowupTower X n Y}
    (hT : IsNodalBoundaryTower D s π T)
    (hs : π ≫ s = ρ ≫ t) (hD : (D.comap π).support = (E.comap ρ).support) :
    IsNodalBoundaryTower E t ρ T := by
  induction hT with
  | nil => exact .nil
  | @snoc n Y T I hT p hp hI hnode ih =>
    have hrad := radical_comap_eq_of_support_eq T.toBase hD
    simp only [← comap_comp] at hrad
    have hnode' := (isNodeOfReducedBoundary_radical _ _ _).mpr hnode
    rw [hrad] at hnode'
    exact ih.snoc p hp hI (by simpa only [isNodeOfReducedBoundary_radical, Category.assoc, hs]
      using hnode')

/-- Transport a nodal boundary tower along a base isomorphism identifying its
structure morphisms and reduced boundaries. The transported tower retains the
specified lift, so its ordered exceptional classes can be compared. -/
theorem IsNodalBoundaryTower.transport
    {D : X.IdealSheafData} {E : Y.IdealSheafData} {s : X ⟶ K} {t : Y ⟶ K}
    {U : BlowupTower Y n Z} (hU : IsNodalBoundaryTower E t (𝟙 Y) U)
    (e : X ≅ Y) (hs : e.hom ≫ t = s) (hD : (E.comap e.hom).support = D.support) :
    IsNodalBoundaryTower D s (𝟙 X) (U.transport e.symm).tower := by
  have h : IsNodalBoundaryTower E t e.hom (U.transport e.symm).tower :=
    (U.transport e.symm).isLift.isPointTowerWith (isLocal_node E t) (by simp) hU
  exact h.congr (by simpa only [Category.id_comp] using hs)
    (by simpa only [comap_id] using hD)

/-- Append a nodal boundary tower along an isomorphism to the top of the preceding
tower. The boundary of the second base agrees with the reduced total boundary of
the first tower, and the final comparison preserves the projections. -/
theorem IsNodalBoundaryTower.exists_append_of_iso
    {D : X.IdealSheafData} {E : Z.IdealSheafData} {s : X ⟶ K} {t : Z ⟶ K}
    {T : BlowupTower X m Y} {U : BlowupTower Z n S}
    (hT : IsNodalBoundaryTower D s (𝟙 X) T) (hU : IsNodalBoundaryTower E t (𝟙 Z) U)
    (e : Y ≅ Z) (hs : e.hom ≫ t = T.toBase ≫ s)
    (hD : (E.comap e.hom).support = (D.comap T.toBase).support) :
    ∃ (W : Scheme.{u}) (V : BlowupTower X (m + n) W) (f : W ≅ S),
      IsNodalBoundaryTower D s (𝟙 X) V ∧
      V.toBase = f.hom ≫ U.toBase ≫ e.inv ≫ T.toBase ∧
      (D.comap V.toBase).radical = ((E.comap U.toBase).radical).comap f.hom := by
  let P := U.transport e.symm
  have hP := hU.transport e hs hD
  have hP' : IsNodalBoundaryTower D s (T.toBase ≫ 𝟙 X) P.tower :=
    hP.congr (by simp) (by simp)
  have hbase : P.tower.toBase = P.iso.inv ≫ U.toBase ≫ e.inv :=
    P.iso.eq_inv_comp.mpr P.isLift.hom_toBase
  refine ⟨P.top, T.append P.tower, P.iso.symm, hT.append hP', ?_, ?_⟩
  · rw [toBase_append, hbase]
    simp only [Iso.symm_hom, Category.assoc]
  · have hrad := radical_comap_eq_of_support_eq P.tower.toBase hD
    have hproj : P.iso.inv ≫ U.toBase = P.tower.toBase ≫ e.hom := P.isLift.symm.hom_toBase
    rw [toBase_append, comap_comp, ← hrad, ← comap_comp, ← hproj, comap_comp,
      radical_comap_of_isOpenImmersion]
    rfl

/-- Transport a nodal boundary tower along an isomorphism of bases, preserving its
projection and identifying the reduced total boundary on the two tower tops. -/
theorem IsNodalBoundaryTower.exists_transport_of_iso
    {D : X.IdealSheafData} {s : X ⟶ K} {t : Y ⟶ K} {U : BlowupTower Y n Z}
    {k : X ≅ Y} (hU : IsNodalBoundaryTower (D.comap k.inv) t (𝟙 Y) U)
    (hk : k.hom ≫ t = s) :
    ∃ (W : Scheme.{u}) (T : BlowupTower X n W) (e : W ≅ Z),
      IsNodalBoundaryTower D s (𝟙 X) T ∧
      T.toBase = e.hom ≫ U.toBase ≫ k.inv ∧
      (D.comap T.toBase).radical = (((D.comap k.inv).comap U.toBase).radical).comap e.hom := by
  let P := U.transport k.symm
  have hsupport : ((D.comap k.inv).comap k.hom).support = D.support := by
    simp [← comap_comp]
  have hbase : P.tower.toBase = P.iso.inv ≫ U.toBase ≫ k.inv :=
    P.iso.eq_inv_comp.mpr P.isLift.hom_toBase
  refine ⟨P.top, P.tower, P.iso.symm, hU.transport k hk hsupport, hbase, ?_⟩
  rw [hbase, comap_comp, comap_comp, radical_comap_of_isOpenImmersion, Iso.symm_hom]

/-- Two nodal boundary towers admit a common refinement through nodal centers.
Each extension has length at most that of the opposite tower. The final isomorphism
lies over the original scheme and matches the reduced total transforms of the boundary. -/
theorem IsNodalBoundaryTower.exists_common_nodal_boundary_tower_refinement
    {D : S.IdealSheafData} {s : S ⟶ K} {π : X ⟶ S}
    {T : BlowupTower X m Y} {U : BlowupTower X n Z}
    (hT : IsNodalBoundaryTower D s π T) (hU : IsNodalBoundaryTower D s π U) :
    ∃ (a b : ℕ) (A B : Scheme.{u}) (L : BlowupTower Y a A)
      (R : BlowupTower Z b B) (e : A ≅ B),
      a ≤ n ∧ b ≤ m ∧ IsNodalBoundaryTower D s (T.toBase ≫ π) L ∧
      IsNodalBoundaryTower D s (U.toBase ≫ π) R ∧
      L.toBase ≫ T.toBase = e.hom ≫ R.toBase ≫ U.toBase ∧
      ((D.comap (R.toBase ≫ U.toBase ≫ π)).radical).comap e.hom =
        (D.comap (L.toBase ≫ T.toBase ≫ π)).radical := by
  obtain ⟨a, b, A, B, L, R, e, ha, hb, hL, hR, h⟩ :=
    IsPointTowerWith.exists_common_point_tower_refinement hT hU (isLocal_node D s)
  refine ⟨a, b, A, B, L, R, e, ha, hb, hL, hR, h, ?_⟩
  rw [← Scheme.IdealSheafData.radical_comap_of_isOpenImmersion, ← D.comap_comp,
    ← reassoc_of% h]

/-- Nodal towers over isomorphic pairs admit refinements that lift the specified
base isomorphism. Each extension has length at most that of the opposite tower. -/
theorem IsNodalBoundaryTower.exists_common_refinement_of_pair_iso
    {D : X.IdealSheafData} {E : S.IdealSheafData} {s : X ⟶ K} {t : S ⟶ K}
    {T : BlowupTower X m Y} {U : BlowupTower S n Z}
    (hT : IsNodalBoundaryTower D s (𝟙 X) T) (hU : IsNodalBoundaryTower E t (𝟙 S) U)
    (e : X ≅ S) (he : e.hom ≫ t = s) (hE : (E.comap e.hom).support = D.support) :
    ∃ (a b : ℕ) (A B : Scheme.{u}) (L : BlowupTower Y a A)
      (R : BlowupTower Z b B) (f : A ≅ B),
      a ≤ n ∧ b ≤ m ∧ IsNodalBoundaryTower D s T.toBase L ∧ IsNodalBoundaryTower E t U.toBase R ∧
      L.toBase ≫ T.toBase ≫ e.hom = f.hom ≫ R.toBase ≫ U.toBase := by
  let P := U.transport e.symm
  have hPX : IsNodalBoundaryTower D s (𝟙 X) P.tower := hU.transport e he hE
  obtain ⟨a, b, A, B, L, R, g, ha, hb, hL, hR, hbase, -⟩ :=
    hT.exists_common_nodal_boundary_tower_refinement hPX
  let Q := R.transport P.iso.symm
  have hPbase : P.tower.toBase ≫ e.hom = P.iso.inv ≫ U.toBase :=
    P.isLift.symm.hom_toBase.symm
  have hR' : IsNodalBoundaryTower E t (P.iso.inv ≫ U.toBase) R :=
    hR.congr (by rw [Category.comp_id, ← hPbase, Category.assoc, he])
      (by rw [Category.comp_id, ← hPbase, comap_comp, support_comap, support_comap, hE])
  refine ⟨a, b, A, Q.top, L, Q.tower, g ≪≫ Q.iso, ha, hb, ?_, ?_, ?_⟩
  · simpa only [Category.comp_id] using hL
  · exact Q.isLift.isPointTowerWith (isLocal_node E t) rfl hR'
  · rw [← Category.assoc, hbase, Category.assoc, Category.assoc, hPbase, Iso.trans_hom,
      Category.assoc]
    exact congrArg (g.hom ≫ ·) (Q.isLift.hom_toBase_assoc U.toBase).symm

/-- A finite family of nodal boundary towers admits a common nodal boundary refinement.
The comparisons commute with the projections and identify the final reduced boundaries. -/
theorem exists_common_nodal_boundary_tower_refinement_finset
    (D : S.IdealSheafData) (s : S ⟶ K) (π : X ⟶ S)
    {ι : Type*} (F : Finset ι) {n : ι → ℕ} {Y : ι → Scheme.{u}}
    (T : ∀ i, BlowupTower X (n i) (Y i)) (hT : ∀ i ∈ F, IsNodalBoundaryTower D s π (T i)) :
    ∃ (m : ℕ) (Z : Scheme.{u}) (U : BlowupTower X m Z), IsNodalBoundaryTower D s π U ∧
      ∀ i ∈ F, ∃ (a : ℕ) (A : Scheme.{u}) (L : BlowupTower (Y i) a A) (e : Z ≅ A),
        IsNodalBoundaryTower D s ((T i).toBase ≫ π) L ∧
        U.toBase = e.hom ≫ L.toBase ≫ (T i).toBase ∧
        ((D.comap (L.toBase ≫ (T i).toBase ≫ π)).radical).comap e.hom =
          (D.comap (U.toBase ≫ π)).radical := by
  obtain ⟨m, Z, U, hU, h⟩ :=
    IsPointTowerWith.exists_common_point_tower_refinement_finset F T hT (isLocal_node D s)
  refine ⟨m, Z, U, hU, fun i hi ↦ ?_⟩
  obtain ⟨a, A, L, e, hL, hbase⟩ := h i hi
  refine ⟨a, A, L, e, hL, hbase, ?_⟩
  rw [← Scheme.IdealSheafData.radical_comap_of_isOpenImmersion, ← D.comap_comp,
    reassoc_of% hbase]

end QPainleve.BlowupTower
