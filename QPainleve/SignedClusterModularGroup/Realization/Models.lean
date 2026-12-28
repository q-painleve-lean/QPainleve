/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Basic
public import QPainleve.Geometry.Toric.Fan.Boundary.Contraction
public import QPainleve.SignedClusterModularGroup.Realization.Boundary

import QPainleve.Geometry.Toric.Fan.Logarithmic.InternalBlowup
import QPainleve.Geometry.Toric.Fan.Presentation.Genus
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Nodal target models for geometric realizations

The nodal contraction condition records the geometry of a contracted toric fiber.
To compare two realized X maps by their marked actions, the target fibers must
admit such contractions with a common set of surviving rays.
-/

public section

open AlgebraicGeometry CategoryTheory Multiplicative TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric Scheme

namespace QPainleve.SignedClusterModularGroup

variable {k : Type} [Field k] [IsAlgClosed k]

local notation "S" => Spec (CommRingCat.of k)
local notation "Xtor[" r "]" => Spec (CommRingCat.of (LaurentRing k (Fin r)))
local notation "center" c:arg => (fun j : Fin _ ↦ c (ofAdd (Pi.single j 1)))

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [h₀ : Nonempty Φ.cones]
  {r m n : ℕ} [NeZero m] [NeZero n]
  {L : Type} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  {b : Module.Basis (Fin 2) ℤ N} {s : Fin r → Φ.Ray} {hΦ : Φ.IsRegular}
  [PrestableFamily ((Φ.boundaryIdealSheaf k).subscheme ↘ Spec (.of k))]
  {γ : Type*} {a : γ → ((Φ.boundaryIdealSheaf k).subscheme ↘ Spec (.of k)).smoothLocus}
  {toricCycle : NodalCycleNumbering a m} {origin : ZMod m}
  {ι : L →ₗ[ℤ] Additive (LineBundleClass (Φ.finiteFanScheme k)) × (Fin r → ℤ)}

namespace ContractedToricFiber

variable {c : Multiplicative (Fin r → ℤ) →* kˣ}
  {P : MarkedSurface k n B (Spec (.of (LaurentRing k (Fin r))))}
  (p : ContractedToricFiber b s hΦ toricCycle origin ι c P)

local notation "Model[" b "," s "," c "]" => Fan.internalBlowupTower k b s (center c)

/-- The specified projection is the composite of blowups at boundary nodes,
up to identification of the top surface with the ordered model. -/
inductive IsNodalContraction : Prop where
  /-- A tower realizing the projection. -/
  | intro (Y : Scheme) (d : ℕ) (T : BlowupTower P.surface d Y)
      (e : Y ≅ (Model[b,s,c]).1)
      (nodal : IsNodalBoundaryTower P.boundaryIdeal (P.surface ↘ S) (𝟙 _) T)
      (projection_eq : p.projection = e.inv ≫ T.toBase)

open Scheme.IdealSheafData

/-- On the ordered model the reduced inverse image is the strict toric boundary. -/
theorem radical_comap_projection :
    (P.boundaryIdeal.comap p.projection).radical = (Model[b,s,c]).2.boundaryι.ker := by
  have h := Fan.radical_eq_comap_internalBlowupBoundary_of_support_eq k b s (center c)
    (Iso.refl _) (by simpa only [Iso.refl_hom, comap_id] using p.support_comap)
  simpa only [Iso.refl_hom, comap_id] using h

variable {p} in
/-- Each component of the normalized boundary of a nodal contraction has genus zero.
The toric boundary is prestable, so the fan need not be assumed complete. -/
theorem IsNodalContraction.genus_zero (hp : p.IsNodalContraction)
    (v : irreducibleComponents (P.boundaryIdeal.subscheme.singularLocus k).blowup) :
    (P.boundaryIdeal.subscheme.blowupComponent (K := k) v).toScheme.genus k = 0 := by
  obtain ⟨Y, d, T, e, hT, he⟩ := hp
  refine P.isEffectiveCartier_boundaryIdeal.genus_blowupComponent_eq_zero_of_toric_model
    (b := b) hΦ s (center c) hT e.symm ?_ ?_ v
  · rw [Iso.symm_hom, ← Category.assoc, ← he, p.projection_over]
  · rw [← radical_comap_of_isOpenImmersion, ← comap_comp, Iso.symm_hom, ← he,
      p.radical_comap_projection]

variable {p} in
/-- The projection of a nodal contraction is injective on Picard groups by pullback. -/
theorem IsNodalContraction.injective_pullback (hp : p.IsNodalContraction) :
    Function.Injective (LineBundleClass.pullback p.projection) := by
  obtain ⟨_, _, _, e, hT, he⟩ := hp
  let : Smooth (P.surface ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  intro x y hxy
  apply hT.isClosedPointTower.injective_pullback_toBase (P.surface ↘ S)
  apply (LineBundleClass.pullbackEquiv e.symm).injective
  simpa only [he, LineBundleClass.pullback_comp, LineBundleClass.pullbackEquiv_apply,
    Iso.symm_hom] using hxy

/-- The ray of a boundary prime of the marked surface, read from its strict transform
on the ordered model. -/
noncomputable def boundaryRayEmbedding : P.boundaryIdeal.boundaryPrimes ↪ Φ.Ray :=
  Fan.contractedBoundaryRayEmbedding k hΦ b s (center c) p.projection p.support_comap

/-- The marked embedding is the toric contraction embedding for the model's projection. -/
theorem boundaryRayEmbedding_def :
    p.boundaryRayEmbedding =
      Fan.contractedBoundaryRayEmbedding k hΦ b s (center c) p.projection p.support_comap :=
  (rfl)

end ContractedToricFiber

namespace GeometricRealization

/-- Every center reached by `C` admits a contracted toric model with a rational nodal
boundary and the specified set of surviving rays. -/
abbrev HasNodalToricTargetModels
    {T₀ T₁ : Over S} {P : Point T₁ → MarkedSurface k n B Xtor[r]}
    (centers : Point T₁ → Multiplicative (Fin r → ℤ) →* kˣ) (survives : Set Φ.Ray)
    (C : T₀.left.PartialMap T₁.left) [C.IsOver T₀.hom T₁.hom] : Prop :=
  ∀ x : CenterPoint C,
    let t := x ≫ C.domainTarget
    ∃ p : ContractedToricFiber b s hΦ toricCycle origin ι (centers t) (P t),
      p.IsNodalContraction ∧ Set.range p.boundaryRayEmbedding = survives

namespace HasNodalToricTargetModels

variable {T₀ T₁ T₂ : Over (Spec (.of k))}
  {P : Point T₂ → MarkedSurface k n B (Spec (.of (LaurentRing k (Fin r))))}
  {centers : Point T₂ → Multiplicative (Fin r → ℤ) →* kˣ} {survives : Set Φ.Ray}
  {D : T₁.left.PartialMap T₂.left} [D.IsOver T₁.hom T₂.hom]

/-- Models at every target center supply models for a partial center map. -/
theorem of_forall
    (h : ∀ t, ∃ p : ContractedToricFiber b s hΦ toricCycle origin ι (centers t) (P t),
      p.IsNodalContraction ∧ Set.range p.boundaryRayEmbedding = survives) :
    HasNodalToricTargetModels (b := b) (s := s) (hΦ := hΦ) (toricCycle := toricCycle)
      (origin := origin) (ι := ι) (P := P) centers survives D :=
  fun x ↦ h (x ≫ D.domainTarget (X := T₁) (Y := T₂))

/-- Precomposition preserves the nodal target model condition and its surviving rays. -/
theorem comp [PreirreducibleSpace T₀.left] [Nonempty T₁.left]
    (hD : HasNodalToricTargetModels (b := b) (s := s) (hΦ := hΦ) (toricCycle := toricCycle)
      (origin := origin) (ι := ι) (P := P) centers survives D)
    (C : T₀.left.PartialMap T₁.left) [IsDominant C.hom] [C.IsOver T₀.hom T₁.hom] :
    HasNodalToricTargetModels (b := b) (s := s) (hΦ := hΦ) (toricCycle := toricCycle)
      (origin := origin) (ι := ι) (P := P) centers survives (C.comp D) :=
  C.forall_comp_domainTarget (X := T₀) (Y := T₁) (Z := T₂) D
    (fun t ↦ ∃ p : ContractedToricFiber b s hΦ toricCycle origin ι (centers t) (P t),
      p.IsNodalContraction ∧ Set.range p.boundaryRayEmbedding = survives) hD

end HasNodalToricTargetModels

end GeometricRealization

end QPainleve.SignedClusterModularGroup
