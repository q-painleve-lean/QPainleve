/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix.TestScheme
import QPainleve.AlgebraicGeometry.Scheme.AffineLift
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Model.Cover
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Presentation
import QPainleve.AlgebraicGeometry.VectorBundle.Trivialization

/-! # Local matrix presentations of positive twists -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Limits (biproduct)
open scoped CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {A : Type u} [CommRing A]

local notation "L" => twistingLineBundleOne A
local notation "𝒪" => 𝟙_ (Scheme.Modules (projectiveLine A))

variable (R : Type u) [CommRing R]

/-- Pullback of a sum of relative negative twists after trivializing
its coefficient bundle. -/
theorem nonempty_iso_pullback_tensor_dual_biproduct [Algebra R A]
    {M : (projectiveLine R).Modules} {I : Type} [Finite I]
    (e : (pullback (baseChangeProjection R A)).obj M ≅ ⨁ fun _ : I ↦ 𝒪) :
    Nonempty ((pullback (baseChangeProjection R A)).obj
      (M ⊗ (twistingLineBundleOne R).dual.obj) ≅ ⨁ fun _ : I ↦ (L).dual.obj) := by
  let i := baseChangeProjection R A
  let D := twistingLineBundleOne R
  let d := i.pullbackDualIsoOfIso D L (pullbackTwistingLineBundleOneIso R A)
  refine ⟨asIso (Functor.OplaxMonoidal.δ (pullback i) _ _) ≪≫ tensorIso e d ≪≫ ?_⟩
  exact (tensorRight (L).dual.obj).mapBiproduct (fun _ : I ↦ 𝒪) ≪≫
    biproduct.mapIso fun _ ↦ λ_ (L).dual.obj

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "π" => (projectiveLine R ↘ Spec (CommRingCat.of R))
local notation "𝒪(" d ")" => Proj.twistingSheaf 𝒜 d

/-- Twisting preserves local freeness and finiteness for any integer twist. -/
theorem isFiniteLocallyFree_tensor_twistingSheaf
    (E : FiniteLocallyFreeSheaf (projectiveLine R)) (n : ℤ) :
    isFiniteLocallyFree (projectiveLine R) (E.obj ⊗ 𝒪(n)) := by
  let D : InvertibleSheaf (projectiveLine R) := ⟨𝒪(n), inferInstance⟩
  exact (isFiniteLocallyFree _).prop_tensor E.property
    ((projectiveLine R).isInvertible_le_isFiniteLocallyFree _ D.property)

/-- Trivialize generators and relations together over the Noetherian model. -/
private theorem eventually_exists_local_presentation [IsNoetherianRing R]
    (E : FiniteLocallyFreeSheaf (projectiveLine R)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ s : Spec (.of R),
      ∃ U : (Spec (.of R)).Opens, s ∈ U ∧ IsAffineOpen U ∧
        ∃ m l : ℕ, ∀ {A : CommRingCat.{u}} (q : Spec A ⟶ Spec (.of R)),
          Set.range q ⊆ U →
          let : Algebra R A := (Spec.preimage q).hom.toAlgebra
          ∃ B : Matrix (Fin m) (Fin l) (Fin 2 → A),
            HasLinearPresentation A
              ((pullback (baseChangeProjection R A)).obj (E.obj ⊗ 𝒪(n))) B := by
  filter_upwards [eventually_shortExact_evaluationRelation R E] with n hn
  obtain ⟨hv, hw, hs⟩ := hn
  rw [← twistingLineBundleOne_obj] at hw
  intro s
  obtain ⟨V, hv', m, hm⟩ := exists_mem_forall_pullback_iso_biproduct_unit hv s
  obtain ⟨W, hw', l, hl⟩ := exists_mem_forall_pullback_iso_biproduct_unit hw s
  obtain ⟨U, hU, hu, h⟩ := exists_isAffineOpen_mem_and_subset (U := V ⊓ W)
    (x := s) ⟨hv', hw'⟩
  refine ⟨U, hu, hU, m, l, ?_⟩
  intro A q hq hA
  let i := baseChangeProjection R A
  have hr : Set.range (i ≫ π) ⊆ (V ⊓ W : (Spec (.of R)).Opens) := by
    rw [← (isPullback_baseChangeProjection_of_spec R q).w]
    rintro _ ⟨x, rfl⟩
    exact h (hq ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩)
  obtain ⟨b⟩ := hm (i ≫ π) (fun _ hx ↦ (hr hx).1)
  obtain ⟨a⟩ := hl (i ≫ π) (fun _ hx ↦ (hr hx).2)
  have hM := isFiniteLocallyFree_tensor_twistingSheaf R E n
  let hs' := shortExact_map_pullback_of_isFiniteLocallyFree_X₃ i hs hM
  obtain ⟨ha⟩ := nonempty_iso_pullback_tensor_dual_biproduct (A := A) R
    ((pullbackComp i (π)).app _ ≪≫ a)
  obtain ⟨B, hB, hS⟩ := hs'.exists_shortExact_linearMatrix_of_iso ha
    ((pullbackComp i (π)).app _ ≪≫ b)
  exact ⟨B, (hasLinearPresentation_iff A B).mpr ⟨_, hB, hS⟩⟩

/-- A finite cover permits one uniform eventual bound. -/
private theorem eventually_forall_of_finset_cover {α β ι : Type*}
    {l : Filter α} {P : α → β → Prop} (t : Finset ι) (U : ι → Set β)
    (ht : ∀ b, ∃ i ∈ t, b ∈ U i)
    (h : ∀ i ∈ t, ∀ᶠ a in l, ∀ b ∈ U i, P a b) :
    ∀ᶠ a in l, ∀ b, P a b := by
  filter_upwards [(Filter.eventually_all_finset t).mpr h] with a ha b
  obtain ⟨i, hi, hb⟩ := ht b
  exact ha i hi b hb

/-- For each sufficiently positive twist and each point of the base there
is an affine neighborhood with a linear matrix presentation. Its sizes
work uniformly for all affine base changes into the neighborhood, including
nonflat ones. Columns are relations and rows are generators. -/
theorem eventually_exists_mem_forall_shortExact_linearMatrix
    (E : FiniteLocallyFreeSheaf (projectiveLine R)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ s : Spec (.of R),
      ∃ U : (Spec (.of R)).Opens, s ∈ U ∧ IsAffineOpen U ∧
        ∃ m l : ℕ, ∀ {A : CommRingCat.{u}} (q : Spec A ⟶ Spec (.of R)),
          Set.range q ⊆ U →
          let : Algebra R A := (Spec.preimage q).hom.toAlgebra
          ∃ (B : Matrix (Fin m) (Fin l) (Fin 2 → A))
            (g : (⨁ fun _ : Fin m ↦ 𝟙_ (projectiveLine A).Modules) ⟶
              (pullback (baseChangeProjection R A)).obj (E.obj ⊗ 𝒪(n)))
            (h : linearMatrixEquiv A (Fin l) (Fin m) B ≫ g = 0),
            (ShortComplex.mk _ _ h).ShortExact := by
  obtain ⟨𝒰, hu, h⟩ := exists_finite_isAffineOpen_cover_pullback_twist_iso R E
  refine eventually_forall_of_finset_cover 𝒰 (fun U ↦ U.carrier) hu ?_
  intro U hU
  obtain ⟨a, B, _, p, V, _, _, e⟩ := h U hU
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  filter_upwards [eventually_exists_local_presentation B V] with n hn s hs
  obtain ⟨O, ho, _, m, l, hb⟩ := hn (p (a.isoSpec.hom ⟨s, hs⟩))
  obtain ⟨W, hw, hW, hw'⟩ := a.exists_isAffineOpen_lift_fromSpec p hs ho
  refine ⟨W, hw, hW, m, l, ?_⟩
  intro A q hq
  obtain ⟨g, rfl, hg⟩ := hw' q hq
  obtain ⟨M, hM⟩ := hb (g ≫ p) hg
  obtain ⟨i⟩ := e g n
  exact ⟨M, (hasLinearPresentation_iff A M).mp (hM.of_iso i)⟩

end TauCeti.AlgebraicGeometry.projectiveLine
