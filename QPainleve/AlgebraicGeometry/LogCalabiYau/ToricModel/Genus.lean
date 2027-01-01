/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Genus
public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Basic

import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Normalization
import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Iso

/-!
# Normalized boundary genera of toric presentations

Internal blowups preserve the toric boundary as a curve, and blowing up a
boundary node preserves the normalized strict components. Thus a toric
presentation supplies the genus-zero normalization needed to use boundary
periods on the original pair. The comparison uses the fixed boundary embedding
of `WithBoundary` and the genus labels of `Scheme.dualGraphIsoOfIso`.

## Main declarations

* `Scheme.IdealSheafData.IsEffectiveCartier.genus_blowupComponent_eq_zero_of_toric_model`:
  genus zero for normalized boundary components over a toric model.
* `AlgebraicGeometry.Scheme.IdealSheafData.HasToricPresentation.genus_blowupComponent_eq_zero` and
  `QPainleve.SurfacePair.genus_blowupComponent_eq_zero_of_hasToricPresentation`.
-/

public section

open AlgebraicGeometry CategoryTheory Module TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti.AlgebraicGeometry TauCeti.Toric Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]
  {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Basis (Fin 2) ℤ N}
  {X : Scheme} [X.Over (Spec (.of K))] [IsIntegral X] [QuasiCompact (X ↘ Spec (.of K))]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of K))] {D : X.IdealSheafData}
  [PrestableFamily (D.subscheme ↘ Spec (.of K))]

local notation "S" => Spec (CommRingCat.of K)

/-- A nodal tower whose reduced boundary identifies with the strict toric boundary
has rational normalized boundary components. The identification transports
prestability from the tower to the toric boundary, even without fan completeness. -/
theorem IsEffectiveCartier.genus_blowupComponent_eq_zero_of_toric_model
    (hD : D.IsEffectiveCartier) {Φ : Fan i} (hΦ : Φ.IsRegular)
    {r : ℕ} (rays : Fin r → Φ.Ray) (c : Fin r → Kˣ)
    {n : ℕ} {Y : Scheme} {T : BlowupTower X n Y}
    (hT : IsNodalBoundaryTower D (X ↘ S) (𝟙 X) T)
    (e : (Fan.internalBlowupTower K b rays c).1 ≅ Y)
    (he : e.hom ≫ T.toBase ≫ X ↘ S =
      (Fan.internalBlowupTower K b rays c).2.toTower.toBase ≫ Φ.finiteFanSchemeToSpec K)
    (hB : ((D.comap T.toBase).radical).comap e.hom =
      (Fan.internalBlowupTower K b rays c).2.boundaryι.ker)
    (v : irreducibleComponents (D.subscheme.singularLocus K).blowup) :
    (D.subscheme.blowupComponent v).toScheme.genus K = 0 := by
  let B := Φ.boundaryIdealSheaf K
  let A := Fan.internalBlowupTower K b rays c
  let R := (D.comap T.toBase).radical
  let : Y.Over S := ⟨T.toBase ≫ X ↘ S⟩
  let : PrestableFamily (R.subscheme ↘ S) := by
    rw [R.over_eq_subschemeι_comp]
    exact hT.prestableFamily_radical_comap_toBase hD
  obtain ⟨d, hd⟩ := IsClosedImmersion.exists_iso_of_comap_ker e A.2.boundaryι R.subschemeι
    (by rw [R.ker_subschemeι]; exact hB)
  have hY : Y ↘ S = T.toBase ≫ X ↘ S := rfl
  have hover : d.hom ≫ R.subscheme ↘ S = B.subscheme ↘ S := by
    rw [R.over_eq_subschemeι_comp, B.over_eq_subschemeι_comp, (Φ.finiteFanScheme_over K), hY,
      reassoc_of% hd, he, WithBoundary.boundaryι_toBase_assoc]
  let : PrestableFamily (B.subscheme ↘ S) := by
    rw [← hover]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @PrestableFamily) d.hom _).mpr
      inferInstance
  let p : PEmpty.{1} → (B.subscheme ↘ S).smoothLocus := PEmpty.elim
  let q : PEmpty.{1} → (R.subscheme ↘ S).smoothLocus := PEmpty.elim
  let a := Scheme.dualGraphIsoOfIso d hover p q (fun j ↦ j.elim)
  refine (hT.forall_genus_blowupComponent_radical_comap_toBase_eq_zero_iff hD).mp ?_ v
  intro w
  obtain ⟨j, hj⟩ := a.vertexEquiv.surjective ((R.subscheme.dualGraphVertexEquiv q).symm w)
  have hgenus := a.genus_vertexEquiv j
  rw [Scheme.dualGraph_genus, hj, Equiv.apply_symm_apply, Scheme.dualGraph_genus] at hgenus
  exact hgenus.trans (Φ.boundaryNormalizationComponent_genus_eq_zero K hΦ b _)

/-- Every normalized component of a nodal Cartier boundary with a toric
presentation has genus zero, including for an irreducible nodal boundary. -/
theorem HasToricPresentation.genus_blowupComponent_eq_zero
    (h : D.HasToricPresentation (X ↘ S) b i) (hD : D.IsEffectiveCartier)
    (v : irreducibleComponents (D.subscheme.singularLocus K).blowup) :
    (D.subscheme.blowupComponent v).toScheme.genus K = 0 := by
  obtain ⟨_, ⟨P⟩⟩ := (hasToricPresentation_iff ..).mp h
  exact hD.genus_blowupComponent_eq_zero_of_toric_model P.regular P.rays P.parameters
    P.isNodal P.iso P.iso_over P.iso_boundary v

end AlgebraicGeometry.Scheme.IdealSheafData

namespace QPainleve.SurfacePair

universe u

variable {K : Type u} [Field K] [IsAlgClosed K]
  {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Basis (Fin 2) ℤ N}

/-- Every normalized component of the prestable boundary of a surface pair admitting a toric
presentation has genus zero. -/
theorem genus_blowupComponent_eq_zero_of_hasToricPresentation
    (P : SurfacePair K) [PrestableFamily (P.boundary ↘ Spec (.of K))]
    (h : P.HasToricPresentation b i)
    (v : irreducibleComponents (P.boundary.singularLocus K).blowup) :
    (P.boundary.blowupComponent v).toScheme.genus K = 0 :=
  h.genus_blowupComponent_eq_zero P.isEffectiveCartier_boundaryIdeal v

end QPainleve.SurfacePair
