/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.ExchangeMatrix
public import QPainleve.Geometry.Toric.Fan.Presentation.Rationality
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Descent
public import QPainleve.SignedClusterModularGroup.Realization.Presentation
public import QPainleve.SignedClusterModularGroup.Realization.Surface.Boundary

import QPainleve.AlgebraicGeometry.Blowup.Tower.Modification
import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Subdivision
import QPainleve.AlgebraicGeometry.Curves.Node.Cartier
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.Geometry.Toric.Fan.Boundary.Numbering
import QPainleve.Geometry.Toric.Fan.Boundary.Prestable
import QPainleve.Geometry.Toric.Fan.CyclicOrder.Basic
import QPainleve.Geometry.Toric.Fan.Subdivision.Projective
import QPainleve.SignedClusterModularGroup.Realization.NodalFiber

/-!
# Reference fibers of complete toric presentations

A toric presentation of a numbered nodal pair supplies a marked reference fiber.
The orientation on the original boundary determines the orientation on the fan.
The reference marking pulls back along the given nodal contraction to the ordered
Picard coordinates of the internal blowups. This fixes the lattice inclusion and
the boundary origin used when the centers vary.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative TopologicalSpace
open TauCeti.AlgebraicGeometry.BlowupTower
open QPainleve.CharacterTorus TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric
open Scheme Scheme.IdealSheafData

namespace QPainleve.SignedClusterModularGroup

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀]

local notation "S" => Spec (CommRingCat.of k₀)

local notation "Centers[" r "]" => Over.mk (structureMap k₀ (Fin r → ℤ))
local notation "XTor[" r "]" => scheme k₀ (Fin r →₀ ℤ)
local notation "χ[" c "]" => pointsEquiv k₀ _ (Subtype.mk (Over.Hom.left c) (Over.w c))
local notation "param[" c "]" => (fun j ↦ χ[c] (ofAdd (Pi.single j 1)))

variable (k₀) in
/-- A reference fiber on the original surface of a numbered nodal pair.
The chosen toric presentation and center give a nodal model with the supplied
Picard marking and the recorded rational X evaluation. -/
@[ext]
structure MarkedReferenceFiber {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    (i : N →+ V) (b : Module.Basis (Fin 2) ℤ N) (r : ℕ)
    {X : Scheme} [X.Over (Spec (.of k₀))] [IsIntegral X] [X.IsProjectiveOver k₀]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k₀))] {D : X.IdealSheafData}
    [PrestableFamily (D.subscheme ↘ Spec (.of k₀))] {n : ℕ} [NeZero n]
    {L : Type} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
    (A : Scheme.NodalCycleNumbering (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ Spec (.of k₀)).smoothLocus) n)
    (μ : B.IsometryEquiv (Chow.intersectionBilinForm k₀ X)) where
  /-- The complete presentation in the frame `b`. -/
  presentation : CompleteToricPresentation k₀ i b r L Empty
  /-- The point of the center torus representing the original pair. -/
  center : GeometricRealization.Point Centers[r]
  /-- The rational X evaluation on the original surface. -/
  evaluation : X ⤏ XTor[r]
  /-- The specified contraction, including its action on the marked Picard group
  and compatibility with the rational evaluation. -/
  contraction :
    letI := presentation.complete.nonempty_cones
    letI := presentation.prestable
    letI := presentation.neZero
    ContractedToricFiber b presentation.rays presentation.regular presentation.cycle
      presentation.origin presentation.inclusion χ[center]
      (MarkedSurface.ofBoundary D A μ evaluation)
  /-- The recorded projection is the contraction of a nodal tower. -/
  isNodalContraction :
    letI := presentation.complete.nonempty_cones
    letI := presentation.prestable
    letI := presentation.neZero
    contraction.IsNodalContraction

namespace MarkedReferenceFiber

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b b' : Module.Basis (Fin 2) ℤ N} {r n : ℕ} [NeZero n]
  {X : Scheme} [X.Over (Spec (.of k₀))] [IsIntegral X] [X.IsProjectiveOver k₀]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k₀))] {D : X.IdealSheafData}
  [PrestableFamily (D.subscheme ↘ Spec (.of k₀))]
  {L : Type} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  {A : Scheme.NodalCycleNumbering (X := D.subscheme)
    (Empty.elim : Empty → (D.subscheme ↘ Spec (.of k₀)).smoothLocus) n}
  {μ : B.IsometryEquiv (Chow.intersectionBilinForm k₀ X)}
  (R : MarkedReferenceFiber k₀ i b' r A μ)

/-- The original numbered surface with its marked rational X evaluation. -/
-- The underlying schemes must reduce to the original surface and boundary.
abbrev markedSurface : MarkedSurface k₀ n B XTor[r] :=
  MarkedSurface.ofBoundary D A μ R.evaluation

/-- The coordinate units of the center in the oriented frame. -/
abbrev parameters : Fin r → k₀ˣ :=
  param[R.center]

local instance : Nonempty R.presentation.fan.cones := R.presentation.complete.nonempty_cones
local instance : PrestableFamily ((R.presentation.fan.boundaryIdealSheaf k₀).subscheme ↘ S) :=
  R.presentation.prestable
local instance : NeZero R.presentation.length := R.presentation.neZero

/-- The actual map from the ordered internal blowup to the original surface. -/
abbrev projection :
    (Fan.internalBlowupTower k₀ b' R.presentation.rays R.parameters).1 ⟶ X :=
  R.contraction.projection

instance : IsModification R.projection := R.contraction.modification

/-- The seed matrix given by the labeled ray charges in the oriented frame. -/
abbrev exchangeMatrix : QPainleve.Cluster.SkewExchangeMatrix (Fin r) :=
  Fan.rayExchangeMatrix b' R.presentation.rays

/-- The reference fiber realizes the specified projection of an ordered presentation.
The transposed frame uses the same ordered tower via equality of the center ideals.
Equality in the arrow category only allows transport by equality of the sources. -/
structure HasToricData (P : D.ToricPresentation (X ↘ S) b i r) : Prop where
  /-- The frame agrees with the supplied frame or is transposed with inverted parameters. -/
  basis_parameters :
    (b' = b ∧ R.parameters = P.parameters) ∨
      (b' = b.reindex (Equiv.swap 0 1) ∧ R.parameters = P.parameters⁻¹)
  /-- The fan is the supplied toric fan. -/
  fan_eq : R.presentation.fan = P.fan
  /-- Each ordered center keeps its ray under the fan identification. -/
  rays_eq : fan_eq ▸ R.presentation.rays = P.rays
  /-- The projection is the composite of the given identification and nodal tower. -/
  projection_arrow : Arrow.mk R.projection = Arrow.mk (P.iso.hom ≫ P.tower.toBase)

namespace HasToricData

variable {R} {P : D.ToricPresentation (X ↘ Spec (.of k₀)) b i r} (h : R.HasToricData P)

include h in
/-- The oriented frame gives the very same ordered blowup surface. -/
theorem source_eq :
    (Fan.internalBlowupTower k₀ b' R.presentation.rays R.parameters).1 =
      (Fan.internalBlowupTower k₀ b P.rays P.parameters).1 :=
  congrArg Arrow.left h.projection_arrow

/-- Only the canonical transport of the source occurs in the projection formula. -/
theorem projection_eq :
    R.projection = eqToHom h.source_eq ≫ P.iso.hom ≫ P.tower.toBase := by
  obtain ⟨_, _, he⟩ := (Arrow.mk_eq_mk_iff _ _).mp h.projection_arrow
  simpa using he

/-- The auxiliary inclusion is the specified pullback in the oriented blowup marking. -/
theorem marked_pullback (x : L) :
    letI := R.presentation.complete.nonempty_cones
    (Fan.internalBlowupPicardMarking k₀ b' R.presentation.rays R.parameters
      R.presentation.regular).symm (Additive.ofMul (LineBundleClass.pullback
        (eqToHom h.source_eq ≫ P.iso.hom ≫ P.tower.toBase) (μ x).toMul)) =
      R.presentation.inclusion x := by
  rw [← h.projection_eq]
  simpa only [markedSurface, MarkedSurface.ofBoundary_picardMarking] using!
    R.contraction.marked_pullback x

/-- Evaluation descends through the same specified map as the Picard pullback. -/
theorem evaluation_eq :
    letI := R.presentation.complete.nonempty_cones
    letI : IsModification (eqToHom h.source_eq ≫ P.iso.hom ≫ P.tower.toBase) := by
      rw [← h.projection_eq]
      infer_instance
    R.evaluation = Fan.contractedXEvaluation k₀ b' R.presentation.rays χ[R.center]
      R.presentation.regular (eqToHom h.source_eq ≫ P.iso.hom ≫ P.tower.toBase) := by
  have he : R.evaluation = Fan.contractedXEvaluation k₀ b' R.presentation.rays χ[R.center]
      R.presentation.regular R.projection :=
    (MarkedSurface.ofBoundary_evaluation ..).symm.trans R.contraction.evaluation_eq
  exact he.trans (by congr 1; exact h.projection_eq)

end HasToricData

end MarkedReferenceFiber

section Reference

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {X W : Scheme} [X.Over (Spec (.of k₀))] [IsIntegral X] [X.IsProjectiveOver k₀]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k₀))] {D : X.IdealSheafData}
  [PrestableFamily (D.subscheme ↘ Spec (.of k₀))] {n r k : ℕ} [NeZero n]
  {L : Type} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  {Φ : Fan i} [h₀ : Nonempty Φ.cones] {b : Module.Basis (Fin 2) ℤ N} {T : BlowupTower X k W}
  (A : Scheme.NodalCycleNumbering (X := D.subscheme)
    (Empty.elim : Empty → (D.subscheme ↘ Spec (.of k₀)).smoothLocus) n)
  (μ : B.IsometryEquiv (Chow.intersectionBilinForm k₀ X))
  (hΦ : Φ.IsRegular) (s : Fin r → Φ.Ray)
  (c : GeometricRealization.Point (Over.mk (structureMap k₀ (Fin r → ℤ))))

local notation "TorBoundary" => IdealSheafData.subscheme (Φ.boundaryIdealSheaf k₀)
local notation "U" => Fan.internalBlowupTower k₀ b s param[c]

omit h₀ in
private theorem exists_boundary_subdivision (hD : D.IsEffectiveCartier)
    (hT : IsNodalBoundaryTower D (X ↘ S) (𝟙 X) T)
    (e : U.1 ≅ W) (hbase : e.hom ≫ T.toBase ≫ (X ↘ S) =
      U.2.toTower.toBase ≫ (Φ.finiteFanSchemeToSpec k₀))
    (hker : ((D.comap T.toBase).radical).comap e.hom = U.2.boundaryι.ker)
    [PrestableFamily ((Φ.boundaryIdealSheaf k₀).subscheme ↘ S)] :
    letI : NeZero (n + k) := ⟨by have := NeZero.ne n; omega⟩
    ∃ (C : Scheme.NodalCycleNumbering (X := TorBoundary)
        (Empty.elim : Empty → (TorBoundary ↘ S).smoothLocus) (n + k))
      (g : TorBoundary ⟶ D.subscheme),
      g ≫ D.subschemeι = U.2.boundaryι ≫ e.hom ≫ T.toBase ∧
      g.IsOver S ∧ g.IsOrientedCycleSubdivision C A := by
  let π := e.hom ≫ T.toBase
  let E := (D.comap π).radical
  let : U.1.Over S := ⟨U.2.toTower.toBase ≫ (Φ.finiteFanSchemeToSpec k₀)⟩
  have hπ : π.IsOver S := ⟨(Category.assoc _ _ _).trans hbase⟩
  have hE : E = U.2.boundaryι.ker := by
    dsimp only [E, π]
    rw [← hker, comap_comp, radical_comap_of_isOpenImmersion (D.comap T.toBase) e.hom]
  obtain ⟨a, ha⟩ := E.exists_iso_of_comap_eq_ker (Iso.refl _) U.2.boundaryι
    (by simpa only [Iso.refl_hom, comap_id] using hE)
  rw [Iso.refl_hom, Category.comp_id] at ha
  let : a.hom.IsOver S := ⟨by
    rw [E.over_eq_subschemeι_comp, ← Category.assoc, ha]
    exact ((U.2.boundaryι_toBase_assoc _).trans
      ((Φ.boundaryIdealSheaf k₀).over_eq_subschemeι_comp.trans
        (by rw [Φ.finiteFanScheme_over k₀])).symm)⟩
  obtain ⟨hpre, hnumber⟩ :=
    hT.exists_isOrientedCycleSubdivision_nodalBoundaryTower_of_iso hD A e rfl hπ
  let := hpre
  let : NeZero (n + k) := ⟨by have := NeZero.ne n; omega⟩
  obtain ⟨C, hβ, hsub⟩ := hnumber (Empty.elim : Empty → (E.subscheme ↘ S).smoothLocus)
  let β := E.subschemeMap D π (le_map_iff_comap_le.mpr (le_radical _))
  let : β.IsOver S := hβ
  let : a.symm.hom.IsOver S := inferInstanceAs (a.inv.IsOver S)
  let C' := a.symm.mapNodalCycleNumbering C
    (q := (Empty.elim : Empty → (TorBoundary ↘ S).smoothLocus))
  have hact : a.boundaryCycleAction C' C = 1 := by
    have h := a.symm.boundaryCycleAction_symm C C'
    rw [a.symm.boundaryCycleAction_mapNodalCycleNumbering C, inv_one] at h
    exact h
  have hsign : DihedralGroup.cycleOrientationSign (a.boundaryCycleAction C' C) = 1 := by
    rw [hact, map_one]
  refine ⟨C', a.hom ≫ β, ?_, inferInstance,
    (a.isOrientedCycleSubdivision_of_cycleOrientationSign_eq_one C' C hsign).comp hsub⟩
  rw [Category.assoc, subschemeMap_subschemeι, ← Category.assoc, ha]

omit h₀ in
include hΦ in
private theorem exists_positive_boundary_subdivision (hD : D.IsEffectiveCartier)
    (hT : IsNodalBoundaryTower D (X ↘ S) (𝟙 X) T)
    (e : U.1 ≅ W) (hbase : e.hom ≫ T.toBase ≫ (X ↘ S) =
      U.2.toTower.toBase ≫ (Φ.finiteFanSchemeToSpec k₀))
    (hker : ((D.comap T.toBase).radical).comap e.hom = U.2.boundaryι.ker)
    (hc : Φ.IsComplete)
    [PrestableFamily (TorBoundary ↘ S)] [NeZero (n + k)] :
    ∃ (C : Scheme.NodalCycleNumbering (X := TorBoundary)
        (Empty.elim : Empty → (TorBoundary ↘ S).smoothLocus) (n + k))
      (g : TorBoundary ⟶ D.subscheme) (a : Module.Basis (Fin 2) ℤ N),
      g ≫ D.subschemeι = U.2.boundaryι ≫ e.hom ≫ T.toBase ∧
        g.IsOver S ∧ g.IsOrientedCycleSubdivision C A ∧
        (a = b ∨ a = b.reindex (Equiv.swap 0 1)) ∧
        ∀ j, let v := Φ.rayEquivOfNodalCycleNumbering k₀ C
          a.detDualEquiv (v j).primitiveGenerator (v (j + 1)).primitiveGenerator = 1 ∧
            ∃ σ : Φ.cones, (v j).toCone ≤ σ ∧ (v (j + 1)).toCone ≤ σ := by
  obtain ⟨C, g, hg, hgOver, hsub⟩ := exists_boundary_subdivision A s c hD hT e hbase hker
  obtain ⟨a, ha, hpos, hnodes⟩ :=
    Φ.exists_positive_ray_numbering_of_nodalCycleNumbering k₀ b hΦ hc C
  refine ⟨C, g, a, hg, hgOver, hsub, ha, fun j ↦ ?_⟩
  obtain ⟨σ, h₀, h₁, _⟩ := hnodes j
  exact ⟨hpos j, σ.val, h₀, h₁⟩

omit h₀ [IsIntegral X] [X.IsProjectiveOver k₀] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k₀))] in
private theorem exists_boundary_origin [PrestableFamily (TorBoundary ↘ S)] [NeZero (n + k)]
    (C : Scheme.NodalCycleNumbering (X := TorBoundary)
      (Empty.elim : Empty → (TorBoundary ↘ S).smoothLocus) (n + k))
    {π : U.1 ⟶ X} [Surjective π] (g : TorBoundary ⟶ D.subscheme)
    (hsupp : (D.comap π).support = U.2.boundaryι.ker.support)
    (hg : g ≫ D.subschemeι = U.2.boundaryι ≫ π) :
    ∃ o, g (C.componentGenericPoint o) = A.componentGenericPoint 0 := by
  have : Surjective g := ⟨fun y ↦ by
    obtain ⟨x, hx⟩ := π.surjective (D.subschemeι y)
    have hmem : x ∈ (D.comap π).support := by
      rw [← SetLike.mem_coe, support_comap, Closeds.coe_preimage, Set.mem_preimage, hx,
        ← D.range_subschemeι]
      exact Set.mem_range_self y
    rw [hsupp, ← SetLike.mem_coe, Scheme.Hom.support_ker,
      U.2.boundaryι.isClosedMap.isClosed_range.closure_eq] at hmem
    obtain ⟨z, rfl⟩ := hmem
    refine ⟨z, D.subschemeι.isClosedEmbedding.injective ?_⟩
    rwa [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]⟩
  exact A.exists_componentGenericPoint_over C g 0

omit [IsIntegral X] in
include hΦ in
/-- Choose the reference fiber in a specified frame and boundary numbering when the
given oriented subdivision already has positive cyclic ray order in that frame. -/
theorem exists_marked_reference_fiber_of_numbered_model
    (hc : Φ.IsComplete) (hT : IsNodalBoundaryTower D (X ↘ S) (𝟙 X) T)
    (e : U.1 ≅ W) (hbase : e.hom ≫ T.toBase ≫ (X ↘ S) =
      U.2.toTower.toBase ≫ (Φ.finiteFanSchemeToSpec k₀))
    (hker : ((D.comap T.toBase).radical).comap e.hom = U.2.boundaryι.ker)
    [PrestableFamily ((Φ.boundaryIdealSheaf k₀).subscheme ↘ S)] [NeZero (n + k)]
    (C : Scheme.NodalCycleNumbering (X := TorBoundary)
      (Empty.elim : Empty → (TorBoundary ↘ S).smoothLocus) (n + k))
    (g : TorBoundary ⟶ D.subscheme) [g.IsOver S]
    (hg : g ≫ D.subschemeι = U.2.boundaryι ≫ e.hom ≫ T.toBase)
    (hsub : g.IsOrientedCycleSubdivision C A)
    (hpos : ∀ j, let u := Φ.rayEquivOfNodalCycleNumbering k₀ C
      b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
        ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    let := Fan.isIntegral_internalBlowupTower k₀ b s param[c] hΦ
    let := hT.isClosedPointTower.isIntegral_base_of_iso (X ↘ S) e
    ∀ ν : B.IsometryEquiv (Chow.intersectionBilinForm k₀ X),
    ∃ R : MarkedReferenceFiber k₀ i b r A ν,
      R.center = c ∧ Arrow.mk R.projection = Arrow.mk (e.hom ≫ T.toBase) ∧
        ∃ hfan : R.presentation.fan = Φ, hfan ▸ R.presentation.rays = s := by
  intro _ _ ν
  let π := e.hom ≫ T.toBase
  have : IsModification T.toBase :=
    hT.isClosedPointTower.isModification_of_smoothOfRelativeDimension_two (X ↘ S)
  have hπ : IsModification π := inferInstanceAs (IsModification (e.hom ≫ T.toBase))
  let := hπ
  have hsupp : (D.comap π).support = U.2.boundaryι.ker.support := by
    rw [← hker, ← radical_comap_of_isOpenImmersion _ e.hom, ← comap_comp, support_radical]
  obtain ⟨o, ho⟩ := exists_boundary_origin A s c C g hsupp
    (hg.trans (Category.assoc _ _ _).symm)
  -- The reference inclusion is the actual pullback in the ordered blowup coordinates.
  let ι := (Fan.internalBlowupPicardMarking k₀ b s param[c] hΦ).symm.toLinearMap.comp
    (((LineBundleClass.pullbackHom π).toAdditive.toIntLinearMap).comp ν.toLinearEquiv.toLinearMap)
  let Q : CompleteToricPresentation k₀ i b r L Empty := {
    fan := Φ, complete := hc, regular := hΦ, rays := s
    prestable := inferInstance
    length := n + k
    neZero := inferInstance
    marks := Empty.elim
    cycle := C
    origin := o
    inclusion := ι
    rayOrder := Φ.rayEquivOfNodalCycleNumbering k₀ C
    component_eq := fun j ↦
      (Fan.boundaryNormalizationComponentEquiv_rayEquivOfNodalCycleNumbering k₀ C j).symm
    positive := hpos }
  let f := Fan.contractedXEvaluation k₀ b s χ[c] hΦ π
  let M := MarkedSurface.ofBoundary D A ν f
  let p : ContractedToricFiber b s hΦ C o ι χ[c] M := {
    projection := π
    modification := hπ
    projection_over := (Category.assoc _ _ _).trans hbase
    support_comap := by
      dsimp only [M]
      rw [MarkedSurface.ofBoundary_ker]
      exact hsupp
    boundaryMap := g
    boundary_comp := hg
    boundary_over := inferInstanceAs (g.IsOver S)
    orientedSubdivision := hsub
    component_zero := ho
    marked_pullback := fun x ↦ by
      dsimp only [M]
      rw [MarkedSurface.ofBoundary_picardMarking]
      simp [ι]
      rfl
    evaluation_eq := MarkedSurface.ofBoundary_evaluation .. }
  have hnodal : IsNodalBoundaryTower M.pair.hom.left.ker (M.surface ↘ S) (𝟙 M.surface) T := by
    dsimp only [M]
    rwa [MarkedSurface.ofBoundary_ker]
  have hp := Q.isNodalContraction_of_tower (c := c) p T e.symm hnodal rfl
  exact ⟨⟨Q, c, f, p, hp⟩, rfl, rfl, rfl, rfl⟩

include hΦ in
private theorem exists_reference_with_swapped_basis
    (hc : Φ.IsComplete) (hT : IsNodalBoundaryTower D (X ↘ S) (𝟙 X) T)
    (e : U.1 ≅ W) (hbase : e.hom ≫ T.toBase ≫ (X ↘ S) =
      U.2.toTower.toBase ≫ (Φ.finiteFanSchemeToSpec k₀))
    (hker : ((D.comap T.toBase).radical).comap e.hom = U.2.boundaryι.ker)
    [PrestableFamily ((Φ.boundaryIdealSheaf k₀).subscheme ↘ S)] [NeZero (n + k)]
    (C : Scheme.NodalCycleNumbering (X := TorBoundary)
      (Empty.elim : Empty → (TorBoundary ↘ S).smoothLocus) (n + k))
    (g : TorBoundary ⟶ D.subscheme) [g.IsOver S]
    (hg : g ≫ D.subschemeι = U.2.boundaryι ≫ e.hom ≫ T.toBase)
    (hsub : g.IsOrientedCycleSubdivision C A)
    (hpositive : ∀ j, let v := Φ.rayEquivOfNodalCycleNumbering k₀ C
      (b.reindex (Equiv.swap 0 1)).detDualEquiv (v j).primitiveGenerator
        (v (j + 1)).primitiveGenerator = 1 ∧
          ∃ σ : Φ.cones, (v j).toCone ≤ σ ∧ (v (j + 1)).toCone ≤ σ) :
    ∃ R : MarkedReferenceFiber k₀ i (b.reindex (Equiv.swap 0 1)) r A μ,
      param[R.center] = param[c]⁻¹ ∧
        Arrow.mk R.projection = Arrow.mk (e.hom ≫ T.toBase) ∧
        (∃ hfan : R.presentation.fan = Φ, hfan ▸ R.presentation.rays = s) := by
  let c' := centerPoint param[c]⁻¹
  have hc' := centerPoint_parameters param[c]⁻¹
  let U' := Fan.internalBlowupTower k₀ (b.reindex (Equiv.swap 0 1)) s param[c']
  -- The frame change preserves the two maps from the ordered blowup model.
  have hcompare : ∃ h : U'.1 = U.1, eqToHom h ≫ U.2.toTower.toBase = U'.2.toTower.toBase ∧
      U'.2.boundaryι ≫ eqToHom h = U.2.boundaryι := by
    dsimp only [U']
    rw [hc']
    obtain ⟨hproj, hboundary, _⟩ := Fan.internalBlowupTower_reindex_swap_iso k₀ b s param[c] hΦ
    refine ⟨congrArg Sigma.fst (Fan.internalBlowupTower_reindex_swap k₀ b s param[c]), ?_, ?_⟩
    · rw [← hproj]
      simp
    · rw [← hboundary]
      simp
  obtain ⟨h, hproj, hboundary⟩ := hcompare
  let v := eqToIso h
  change v.hom ≫ _ = _ at hproj
  change _ ≫ v.hom = _ at hboundary
  have hb' : (v ≪≫ e).hom ≫ T.toBase ≫ (X ↘ S) =
      U'.2.toTower.toBase ≫ (Φ.finiteFanSchemeToSpec k₀) := by
    simp only [Iso.trans_hom, Category.assoc, hbase]
    exact (reassoc_of% hproj) _
  have hker' : ((D.comap T.toBase).radical).comap (v ≪≫ e).hom = U'.2.boundaryι.ker := by
    rw [Iso.trans_hom, comap_comp, hker, ← hboundary,
      Scheme.Hom.comap_ker_comp_of_isClosedImmersion]
  have hg' : g ≫ D.subschemeι = U'.2.boundaryι ≫ (v ≪≫ e).hom ≫ T.toBase := by
    simp only [Iso.trans_hom, Category.assoc]
    exact hg.trans ((reassoc_of% hboundary) _).symm
  obtain ⟨R, hcenter, hπ, hrays⟩ :=
    exists_marked_reference_fiber_of_numbered_model A hΦ s c' hc hT (v ≪≫ e) hb' hker'
      C g hg' hsub hpositive μ
  refine ⟨R, hcenter ▸ hc', hπ.trans ?_, hrays⟩
  rw [Iso.trans_hom, Category.assoc]
  exact Arrow.arrow_mk_eqToHom_comp _ h

end Reference

section FromToricPresentation

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {X : Scheme} [X.Over (Spec (.of k₀))] [IsIntegral X] [X.IsProjectiveOver k₀]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k₀))] {D : X.IdealSheafData}
  [PrestableFamily (D.subscheme ↘ Spec (.of k₀))] {n : ℕ} [NeZero n]
  {L : Type} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  {b : Module.Basis (Fin 2) ℤ N}

section OrderedTowers

variable {Φ : Fan i} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    {r k : ℕ} (s : Fin r → Φ.Ray) (u : Fin r → k₀ˣ)
    {W : Scheme} {T : BlowupTower X k W}
    (hT : IsNodalBoundaryTower D (X ↘ Spec (.of k₀)) (𝟙 X) T)
    (e : (Fan.internalBlowupTower k₀ b s u).1 ≅ W)
    (hbase : e.hom ≫ T.toBase ≫ (X ↘ Spec (.of k₀)) =
      (Fan.internalBlowupTower k₀ b s u).2.toTower.toBase ≫
        (Φ.finiteFanSchemeToSpec k₀))
    (hker : ((D.comap T.toBase).radical).comap e.hom =
      (Fan.internalBlowupTower k₀ b s u).2.boundaryι.ker)
    (A : Scheme.NodalCycleNumbering (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ Spec (.of k₀)).smoothLocus) n)
    (μ : B.IsometryEquiv (Chow.intersectionBilinForm k₀ X))

include hΦ hc hT e hbase hker

private theorem exists_marked_reference_fibers :
    (∃ (b' : Module.Basis (Fin 2) ℤ N) (R : MarkedReferenceFiber k₀ i b' r A μ),
      ((b' = b ∧ param[R.center] = u) ∨
        (b' = b.reindex (Equiv.swap 0 1) ∧ param[R.center] = u⁻¹)) ∧
        Arrow.mk R.projection = Arrow.mk (e.hom ≫ T.toBase) ∧
        (∃ hfan : R.presentation.fan = Φ, hfan ▸ R.presentation.rays = s)) ∧
    (∃ (A' : Scheme.NodalCycleNumbering (X := D.subscheme)
        (Empty.elim : Empty → (D.subscheme ↘ Spec (.of k₀)).smoothLocus) n)
      (R : MarkedReferenceFiber k₀ i b r A' μ),
      (A' = A ∨ A' = A.reverse) ∧ param[R.center] = u ∧
        Arrow.mk R.projection = Arrow.mk (e.hom ≫ T.toBase) ∧
        (∃ hfan : R.presentation.fan = Φ, hfan ▸ R.presentation.rays = s)) := by
  let := hc.nonempty_cones
  have hdim : Module.finrank ℤ N = 2 := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)
  let : IsProper (Φ.finiteFanSchemeToSpec k₀) := by
    have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k₀ hΦ hc b
    rw [← Φ.finiteFanScheme_over k₀]
    infer_instance
  let := Φ.prestableFamily_boundary k₀ hΦ hc hdim
  obtain ⟨c, hcparam⟩ : ∃ c : GeometricRealization.Point Centers[r], param[c] = u :=
    ⟨centerPoint u, centerPoint_parameters u⟩
  subst u
  let : NeZero (n + k) := ⟨by have := NeZero.ne n; omega⟩
  have hD : D.IsEffectiveCartier := by
    let : CompactSpace D.subscheme := QuasiCompact.compactSpace_of_compactSpace (D.subscheme ↘ S)
    simpa only [D.ker_subschemeι] using
      D.subschemeι.isEffectiveCartier_ker_of_atWorstNodalOfRelativeDimensionOne (k := k₀)
        (by rw [← D.over_eq_subschemeι_comp]
            exact PrestableFamily.atWorstNodalOfRelativeDimensionOne)
  obtain ⟨C, g, a, hg, hgOver, hsub, ha, hpositive⟩ :=
    exists_positive_boundary_subdivision A hΦ s c hD hT e hbase hker hc
  let := hgOver
  rcases ha with ha | ha
  · subst a
    obtain ⟨R, hcenter, hπ, hrays⟩ :=
      exists_marked_reference_fiber_of_numbered_model A hΦ s c hc hT e hbase hker
        C g hg hsub hpositive μ
    refine ⟨⟨b, R, Or.inl ⟨rfl, ?_⟩, hπ, hrays⟩,
      ⟨A, R, Or.inl rfl, ?_, hπ, hrays⟩⟩ <;> rw [hcenter]
  · subst a
    have hray (j : ZMod (n + k)) :
        Φ.rayEquivOfNodalCycleNumbering k₀ C.reverse j =
          Φ.rayEquivOfNodalCycleNumbering k₀ C (-j) := by
      apply (Φ.boundaryNormalizationComponentEquiv k₀).injective
      simp only [Fan.boundaryNormalizationComponentEquiv_rayEquivOfNodalCycleNumbering,
        NodalCycleNumbering.reverse_component]
    have hswap : (b.reindex (Equiv.swap 0 1)).reindex (Equiv.swap 0 1) = b := by
      apply DFunLike.ext
      intro j
      simp only [Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_self]
    have hpositive' (j : ZMod (n + k)) :
        let u := Φ.rayEquivOfNodalCycleNumbering k₀ C.reverse
        b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
          ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ := by
      simpa only [hray, hswap] using
        Fan.cyclicRayNumbering_neg (b.reindex (Equiv.swap 0 1)) _ hpositive j
    obtain ⟨R, hparam, hπ, hrays⟩ :=
      exists_reference_with_swapped_basis A μ hΦ s c hc hT e hbase hker C g hg hsub hpositive
    obtain ⟨R', hcenter', hπ', hrays'⟩ :=
      exists_marked_reference_fiber_of_numbered_model A.reverse hΦ s c hc hT e hbase hker
        C.reverse g hg hsub.reverse hpositive' μ
    exact ⟨⟨_, R, Or.inr ⟨rfl, hparam⟩, hπ, hrays⟩,
      ⟨_, R', Or.inr rfl, by rw [hcenter'], hπ', hrays'⟩⟩

omit [IsIntegral X] in
/-- Mark the specified ordered toric and nodal towers in the original lattice basis.
The boundary numbering downstairs is chosen from the supplied numbering and its
reverse, so that the fan has positive cyclic order in that basis. -/
theorem exists_marked_reference_fiber_of_ordered_towers_fixed_basis :
    let := hc.nonempty_cones
    let := Fan.isIntegral_internalBlowupTower k₀ b s u hΦ
    let := hT.isClosedPointTower.isIntegral_base_of_iso (X ↘ S) e
    ∀ ν : B.IsometryEquiv (Chow.intersectionBilinForm k₀ X),
    ∃ (A' : Scheme.NodalCycleNumbering (X := D.subscheme)
        (Empty.elim : Empty → (D.subscheme ↘ Spec (.of k₀)).smoothLocus) n)
      (R : MarkedReferenceFiber k₀ i b r A' ν),
      (A' = A ∨ A' = A.reverse) ∧ param[R.center] = u ∧
        Arrow.mk R.projection = Arrow.mk (e.hom ≫ T.toBase) ∧
        (∃ hfan : R.presentation.fan = Φ, hfan ▸ R.presentation.rays = s) := by
  intro _ _ _ ν
  exact (exists_marked_reference_fibers hΦ hc s u hT e hbase hker A ν).2

end OrderedTowers

omit [IsIntegral X] in
/-- A specified toric presentation supplies a reference fiber with the given numbering
and Picard marking. The contraction is the given projection in either frame.
Transposing the lattice frame to agree with the numbering inverts all center parameters. -/
theorem
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.ToricPresentation.exists_marked_reference_fiber
    {r : ℕ} (P : D.ToricPresentation (X ↘ S) b i r)
    (A : Scheme.NodalCycleNumbering (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ Spec (.of k₀)).smoothLocus) n) :
    let := P.isIntegral
    ∀ μ : B.IsometryEquiv (Chow.intersectionBilinForm k₀ X),
    ∃ (b' : Module.Basis (Fin 2) ℤ N) (R : MarkedReferenceFiber k₀ i b' r A μ),
      R.HasToricData P := by
  intro _ μ
  obtain ⟨b', R, hframe, hπ, hfan, hrays⟩ :=
    (exists_marked_reference_fibers P.regular P.complete P.rays P.parameters
      P.isNodal P.iso P.iso_over P.iso_boundary A μ).1
  exact ⟨b', R, hframe, hfan, hrays, hπ⟩

omit [IsIntegral X] in
/-- A toric presentation of a numbered Cartier boundary gives a complete marked
presentation with a reference fiber on the same surface. The given numbering and
Picard marking are retained. The construction permits repeated internal centers
and their corresponding infinitely near blowups. -/
theorem exists_marked_reference_fiber_of_toric_presentation
    (hP : D.HasToricPresentation (X ↘ S) b i)
    (A : Scheme.NodalCycleNumbering (X := D.subscheme)
      (Empty.elim : Empty → (D.subscheme ↘ Spec (.of k₀)).smoothLocus) n) :
    let := hP.isIntegral
    ∀ μ : B.IsometryEquiv (Chow.intersectionBilinForm k₀ X),
    ∃ (b' : Module.Basis (Fin 2) ℤ N) (r : ℕ) (_ : MarkedReferenceFiber k₀ i b' r A μ),
      b' = b ∨ b' = b.reindex (Equiv.swap 0 1) := by
  intro _ μ
  obtain ⟨r, ⟨P⟩⟩ := (hasToricPresentation_iff ..).mp hP
  obtain ⟨b', R, hR⟩ := P.exists_marked_reference_fiber A μ
  exact ⟨b', r, R, hR.basis_parameters.imp And.left And.left⟩

end FromToricPresentation

end QPainleve.SignedClusterModularGroup
