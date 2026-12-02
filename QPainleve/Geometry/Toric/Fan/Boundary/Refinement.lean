/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Conductor.Subdivision
public import QPainleve.Geometry.Toric.Fan.Boundary.Normalization
public import QPainleve.Geometry.Toric.Fan.Boundary.Subdivision

import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Subdivision
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.Geometry.Toric.BaseChange.Fan.Basic
import QPainleve.Geometry.Toric.Fan.StarSubdivision.Tower.Basic

import QPainleve.Geometry.Toric.Fan.Boundary.Numbering

/-!
# The ordered boundary of a toric refinement

A regular fan subdivision lifts a numbering of the toric boundary to one
on the refined fan, with the ordered conductor branches inherited from
the nodal blowup tower. Each old ray retains the generic point of its
component under the boundary projection. The comparison uses
`IsSubdivision.exists_toric_subdivision_blowup_tower` and
`IsNodalBoundaryTower.exists_isOrientedCycleSubdivision_nodalBoundaryTower`.
-/

public section

open AlgebraicGeometry CategoryTheory
open QPainleve.BlowupTower TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (K : Type u) [Field K] [IsSepClosed K] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} [hΦ₀ : Nonempty Φ.cones] [hΨ₀ : Nonempty Ψ.cones]

local notation "S" => Spec (CommRingCat.of K)
local notation "D[" Φ "," h "]" => Fan.toricBoundaryIdeal K Φ h
local notation "C[" Φ "," h "]" => Scheme.IdealSheafData.subscheme D[Φ,h]

variable [PrestableFamily ((Φ.toricBoundaryIdeal K hΦ₀).subscheme ↘ Spec (.of K))]
  {γ δ : Type*}
  {p : γ → ((Φ.toricBoundaryIdeal K hΦ₀).subscheme ↘ Spec (.of K)).smoothLocus}
  {n : ℕ} [NeZero n]
  (A : Scheme.NodalCycleNumbering (k := K) (X := (Φ.toricBoundaryIdeal K hΦ₀).subscheme) p n)

variable (hΦ : Φ.IsRegular) (h : Ψ.IsSubdivision Φ) (hΨ : Ψ.IsRegular)

local notation "β" => h.toricBoundaryMap K hΨ₀ hΦ₀

section Components

variable [PrestableFamily ((Ψ.toricBoundaryIdeal K hΨ₀).subscheme ↘ Spec (.of K))]
  {q : δ → ((Ψ.toricBoundaryIdeal K hΨ₀).subscheme ↘ Spec (.of K)).smoothLocus}

include hΦ hΨ in
/-- If two numbered components correspond to a ray and its lift, the boundary
projection sends the refined component's generic point to the old generic point. -/
theorem IsSubdivision.boundaryMap_componentGenericPoint_of_liftRay
    {l : ℕ} [NeZero l] (U : Scheme.NodalCycleNumbering (k := K) (X := C[Ψ,hΨ₀]) q l)
    {j : ZMod n} {j' : ZMod l}
    {ρ : Φ.Ray} (hρ : A.component j = Φ.boundaryNormalizationComponentEquiv K hΦ ρ)
    (hρ' : U.component j' = Ψ.boundaryNormalizationComponentEquiv K hΨ (h.liftRay ρ)) :
    β (U.componentGenericPoint j') = A.componentGenericPoint j := by
  apply (D[Φ,hΦ₀]).subschemeι.injective
  rw [← Scheme.Hom.comp_apply, h.toricBoundaryMap_comp_subschemeι K,
    Scheme.Hom.comp_apply, subschemeι_componentGenericPoint_eq_rayBoundaryPoint K U hΨ j' _ hρ',
    h.finiteFanSchemeHom_rayBoundaryChartPoint_liftRay K hΨ hΦ,
    subschemeι_componentGenericPoint_eq_rayBoundaryPoint K A hΦ j ρ hρ]

include hΦ hΨ in
/-- Any numbering of the refined boundary contains a component above each old
numbered component. Its ray is the lift of the original ray. -/
theorem IsSubdivision.exists_componentGenericPoint_lift
    {l : ℕ} [NeZero l] (U : Scheme.NodalCycleNumbering (k := K) (X := C[Ψ,hΨ₀]) q l) (j : ZMod n) :
    ∃ j' : ZMod l, β (U.componentGenericPoint j') = A.componentGenericPoint j := by
  obtain ⟨ρ, hρ⟩ := (Φ.boundaryNormalizationComponentEquiv K hΦ).surjective (A.component j)
  obtain ⟨j', hj'⟩ :=
    U.component.surjective (Ψ.boundaryNormalizationComponentEquiv K hΨ (h.liftRay ρ))
  exact ⟨j', h.boundaryMap_componentGenericPoint_of_liftRay K A hΦ hΨ U hρ.symm hj'⟩

end Components

variable [PerfectField K] in
include hΦ hΨ in
/-- The boundary projection of a regular fan subdivision is an oriented
conductor subdivision for a numbering extending the original orientation.
The smooth marked points on the refined boundary may be chosen arbitrarily. -/
theorem IsSubdivision.exists_isOrientedCycleSubdivision_boundaryMap
    (hD₀ : (D[Φ,hΦ₀]).IsEffectiveCartier) (hN : Module.finrank ℤ N = 2) :
    ∃ (hpre : PrestableFamily (C[Ψ,hΨ₀] ↘ S)) (l : ℕ) (_ : NeZero l),
      letI := hpre
      ∀ q : δ → (C[Ψ,hΨ₀] ↘ S).smoothLocus,
        ∃ U : Scheme.NodalCycleNumbering (k := K) (X := C[Ψ,hΨ₀]) q l,
          (β).IsOrientedCycleSubdivision U A := by
  obtain ⟨m, Y, T, e, hT, he, -⟩ := h.exists_toric_subdivision_blowup_tower K hΦ hΨ hΦ₀ hN
  have hD := h.radical_comap_toricBoundaryIdeal_of_iso K hΨ₀ hΦ₀ T.toBase e he
  let D' := ((D[Φ,hΦ₀]).comap T.toBase).radical
  have : SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme K) ↘ S) := by
    rw [finiteFanScheme_over K]
    exact hN ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec K hΦ
  have : QuasiCompact ((Φ.finiteFanScheme K) ↘ S) := quasiCompact_of_compactSpace _
  have hT' : IsNodalBoundaryTower (D[Φ,hΦ₀]) ((Φ.finiteFanScheme K) ↘ S) (𝟙 _) T := by
    simpa only [finiteFanScheme_over K] using hT
  let : Y.Over S := ⟨T.toBase ≫ (Φ.finiteFanScheme K) ↘ S⟩
  let : PrestableFamily (D'.subscheme ↘ S) := by
    rw [over_eq_subschemeι_comp]
    exact hT'.prestableFamily_radical_comap_toBase hD₀
  have : NeZero (n + m) := ⟨by have := NeZero.ne n; omega⟩
  let marks : Empty → (D'.subscheme ↘ S).smoothLocus := Empty.elim
  obtain ⟨W, _, hW⟩ := hT'.exists_isOrientedCycleSubdivision_nodalBoundaryTower hD₀ A marks
  obtain ⟨d, hd⟩ := D'.exists_iso_of_comap_eq_ker e (D[Ψ,hΨ₀]).subschemeι
    (hD.trans (ker_subschemeι _).symm)
  have hY : Y ↘ S = T.toBase ≫ (Φ.finiteFanScheme K) ↘ S := rfl
  have : d.hom.IsOver S := ⟨by
    rw [D'.over_eq_subschemeι_comp, reassoc_of% hd, hY, reassoc_of% he, comp_over,
      ← (D[Ψ,hΨ₀]).over_eq_subschemeι_comp]⟩
  have hpre : PrestableFamily (C[Ψ,hΨ₀] ↘ S) := by
    rw [← comp_over d.hom S]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @PrestableFamily)
      d.hom _).2 inferInstance
  have : d.symm.hom.IsOver S := inferInstanceAs (d.inv.IsOver S)
  refine ⟨hpre, n + m, inferInstance, ?_⟩
  intro q
  let U := d.symm.mapNodalCycleNumbering W (q := q)
  have hforward : d.symm.boundaryCycleAction W U = 1 :=
    d.symm.boundaryCycleAction_mapNodalCycleNumbering W
  have hinv := d.symm.boundaryCycleAction_symm W U
  rw [hforward, inv_one] at hinv
  have hact : d.boundaryCycleAction U W = 1 := by simpa only [Iso.symm_symm_eq] using hinv
  have hsign : DihedralGroup.cycleOrientationSign (d.boundaryCycleAction U W) = 1 := by
    simp only [hact, map_one]
  refine ⟨U, ?_⟩
  have hcomp := (d.isOrientedCycleSubdivision_of_cycleOrientationSign_eq_one U W hsign).comp hW
  have hβ : d.hom ≫ subschemeMap D' (D[Φ,hΦ₀]) T.toBase
      (le_map_iff_comap_le.mpr (le_radical _)) = β := by
    rw [← cancel_mono (D[Φ,hΦ₀]).subschemeι, Category.assoc, subschemeMap_subschemeι,
      reassoc_of% hd, he, h.toricBoundaryMap_comp_subschemeι K]
  exact hβ ▸ hcomp

end TauCeti.Toric.Fan

namespace TauCeti.Toric.Fan.IsSubdivision

universe u

variable (K : Type u) [Field K] [IsSepClosed K] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (H : Ψ.IsSubdivision Φ)
  [hΦ₀ : Nonempty Φ.cones] [hΨ₀ : Nonempty Ψ.cones]
  (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular)
  {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))] [PrestableFamily (Y ↘ Spec (.of K))]
  (a : (Φ.toricBoundaryIdeal K hΦ₀).subscheme ≅ X)
  (d : (Ψ.toricBoundaryIdeal K hΨ₀).subscheme ≅ Y)
  [a.hom.IsOver (Spec (.of K))] [d.hom.IsOver (Spec (.of K))]
  {m n : ℕ} [NeZero m] [NeZero n] {α β : Type*}
  {p : α → (X ↘ Spec (.of K)).smoothLocus} {q : β → (Y ↘ Spec (.of K)).smoothLocus}
  (A : Scheme.NodalCycleNumbering (k := K) (X := X) p m)
  (B : Scheme.NodalCycleNumbering (k := K) (X := Y) q n)

local notation "baseK" => Spec (CommRingCat.of K)

/-- The component indexed by a lifted ray projects to the original component
after identifying the two numbered curves with their toric boundaries. -/
theorem boundaryMap_componentGenericPointOfIso_of_liftRay
    {j : ZMod m} {l : ZMod n} {ρ : Φ.Ray}
    (hj : A.component j = Φ.boundaryNormalizationComponentEquivOfIso K hΦ a ρ)
    (hl : B.component l = Ψ.boundaryNormalizationComponentEquivOfIso K hΨ d (H.liftRay ρ)) :
    (d.inv ≫ H.toricBoundaryMap K hΨ₀ hΦ₀ ≫ a.hom) (B.componentGenericPoint l) =
      A.componentGenericPoint j := by
  let : PrestableFamily ((Φ.toricBoundaryIdeal K hΦ₀).subscheme ↘ baseK) :=
    Φ.prestableFamily_of_boundaryIso K a
  let : PrestableFamily ((Ψ.toricBoundaryIdeal K hΨ₀).subscheme ↘ baseK) :=
    Ψ.prestableFamily_of_boundaryIso K d
  let : a.symm.hom.IsOver baseK := inferInstanceAs (a.inv.IsOver baseK)
  let : d.symm.hom.IsOver baseK := inferInstanceAs (d.inv.IsOver baseK)
  let A₀ := a.symm.mapNodalCycleNumbering A (q := fun x : Empty ↦ x.elim)
  let B₀ := d.symm.mapNodalCycleNumbering B (q := fun x : Empty ↦ x.elim)
  have hA := Φ.component_mapNodalCycleNumbering_symm_eq_of_ray K hΦ a A j ρ hj
  have hB := Ψ.component_mapNodalCycleNumbering_symm_eq_of_ray K hΨ d B l (H.liftRay ρ) hl
  have ha₀ : a.symm.boundaryCycleAction A A₀ = 1 :=
    a.symm.boundaryCycleAction_mapNodalCycleNumbering A
  have hd₀ : d.symm.boundaryCycleAction B B₀ = 1 :=
    d.symm.boundaryCycleAction_mapNodalCycleNumbering B
  have ha := a.symm.apply_componentGenericPoint A A₀ j
  have hd := d.symm.apply_componentGenericPoint B B₀ l
  simp only [Iso.symm_hom, ha₀, map_one, Equiv.Perm.one_apply] at ha
  simp only [Iso.symm_hom, hd₀, map_one, Equiv.Perm.one_apply] at hd
  let f := H.toricBoundaryMap K hΨ₀ hΦ₀
  have hlift : f (B₀.componentGenericPoint l) = A₀.componentGenericPoint j :=
    H.boundaryMap_componentGenericPoint_of_liftRay K A₀ hΦ hΨ B₀ hA hB
  calc
    _ = a.hom (f (d.inv (B.componentGenericPoint l))) := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    _ = a.hom (a.inv (A.componentGenericPoint j)) := by rw [hd, hlift, ha]
    _ = _ := (Scheme.homeoOfIso a).apply_symm_apply _

include hΦ hΨ in
/-- Each component of the numbered target has a corresponding source component
on the lifted ray, also after replacing the toric boundaries by isomorphic curves. -/
theorem exists_componentGenericPointOfIso_lift (j : ZMod m) :
    ∃ l : ZMod n, (d.inv ≫ H.toricBoundaryMap K hΨ₀ hΦ₀ ≫ a.hom) (B.componentGenericPoint l) =
      A.componentGenericPoint j := by
  obtain ⟨ρ, hρ⟩ := (Φ.boundaryNormalizationComponentEquivOfIso K hΦ a).surjective (A.component j)
  obtain ⟨l, hl⟩ := B.component.surjective (Ψ.boundaryNormalizationComponentEquivOfIso K hΨ d
    (H.liftRay ρ))
  exact ⟨l, H.boundaryMap_componentGenericPointOfIso_of_liftRay K hΦ hΨ a d A B hρ.symm hl⟩


variable {δ : Type*}

include hΦ hΨ in
omit [PrestableFamily (Y ↘ Spec (.of K))] in
/-- An oriented refinement of a numbered boundary transports along identifications
of both boundaries. The smooth marked points on the refined curve are arbitrary. -/
theorem exists_isOrientedCycleSubdivision_boundaryMapOfIso [PerfectField K]
    (hD : (Φ.toricBoundaryIdeal K hΦ₀).IsEffectiveCartier) (hrank : Module.finrank ℤ N = 2) :
    ∃ (hpre : PrestableFamily (Y ↘ baseK)) (l : ℕ) (_ : NeZero l),
      letI := hpre
      ∀ q : δ → (Y ↘ baseK).smoothLocus,
        ∃ B' : Scheme.NodalCycleNumbering (k := K) (X := Y) q l,
          (d.inv ≫ H.toricBoundaryMap K hΨ₀ hΦ₀ ≫ a.hom).IsOrientedCycleSubdivision B' A := by
  let : PrestableFamily ((Φ.toricBoundaryIdeal K hΦ₀).subscheme ↘ baseK) :=
    Φ.prestableFamily_of_boundaryIso K a
  let : a.symm.hom.IsOver baseK := inferInstanceAs (a.inv.IsOver baseK)
  let A₀ := a.symm.mapNodalCycleNumbering A (q := fun x : Empty ↦ x.elim)
  obtain ⟨hpre, l, hl, hnumbering⟩ :=
    H.exists_isOrientedCycleSubdivision_boundaryMap K (δ := Empty) A₀ hΦ hΨ hD hrank
  let : PrestableFamily ((Ψ.toricBoundaryIdeal K hΨ₀).subscheme ↘ baseK) := hpre
  let hY : PrestableFamily (Y ↘ baseK) :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @PrestableFamily) d.hom _).mp
      (by rw [comp_over]; exact hpre)
  let : PrestableFamily (Y ↘ baseK) := hY
  refine ⟨hY, l, hl, fun q' ↦ ?_⟩
  let : NeZero l := hl
  obtain ⟨B₀, hB₀⟩ := hnumbering Empty.elim
  exact ⟨d.mapNodalCycleNumbering B₀ (q := q'), hB₀.conjugate a d A B₀ (r := q')⟩

end TauCeti.Toric.Fan.IsSubdivision
