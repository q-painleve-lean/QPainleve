/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Presentation
import QPainleve.AlgebraicGeometry.VectorBundle.Trivialization

/-! # Local matrix presentations of positive twists -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Limits (biproduct kernel)
open scoped CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {A : Type u} [CommRing A]

local notation "P" => projectiveLine A
local notation "L" => twistingLineBundleOne A
local notation "𝒪" => 𝟙_ (Scheme.Modules (projectiveLine A))

/-- Writing a presentation in bases of its two terms produces a matrix of
linear forms, with one column for each relation and one row for each generator. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.exists_shortExact_linearMatrix_of_iso
    {S : ShortComplex (P).Modules} (hS : S.ShortExact)
    {I J : Type} [Finite I] [Finite J]
    (a : S.X₁ ≅ ⨁ fun _ : I ↦ (L).dual.obj) (b : S.X₂ ≅ ⨁ fun _ : J ↦ 𝒪) :
    ∃ B : Matrix J I (Fin 2 → A), ∃ h : linearMatrixEquiv A I J B ≫ b.inv ≫ S.g = 0,
      (ShortComplex.mk _ _ h).ShortExact := by
  obtain ⟨B, hB⟩ := (linearMatrixEquiv A I J).surjective (a.inv ≫ S.f ≫ b.hom)
  refine ⟨B, by rw [hB]; simp, ShortComplex.shortExact_of_iso ?_ hS⟩
  exact ShortComplex.isoMk a b (Iso.refl _) (by simp [hB]) (by simp)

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
  let a : (InvertibleSheaf.pullback i).obj D ≅ L := ObjectProperty.isoMk _ (by
    dsimp only [D]
    rw [InvertibleSheaf.pullback_obj_obj, twistingLineBundleOne_obj, twistingLineBundleOne_obj]
    exact pullbackBaseChangeProjectionTwistingSheafIso R A 1)
  let d : (pullback i).obj D.dual.obj ≅ (L).dual.obj :=
    (eqToIso (InvertibleSheaf.pullback_obj_obj i D.dual)).symm ≪≫
      (SheafOfModules.isInvertible _).ι.mapIso (InvertibleSheaf.pullbackDualIso i D) ≪≫
      InvertibleSheaf.dualCongrIso a
  refine ⟨asIso (Functor.OplaxMonoidal.δ (pullback i) _ _) ≪≫ tensorIso e d ≪≫ ?_⟩
  exact (tensorRight (L).dual.obj).mapBiproduct (fun _ : I ↦ 𝒪) ≪≫
    biproduct.mapIso fun _ ↦ λ_ (L).dual.obj

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "π" => (projectiveLine R ↘ Spec (CommRingCat.of R))
local notation "𝒪(" d ")" => Proj.twistingSheaf 𝒜 d

/-- For each sufficiently positive twist and each point of the base there
is an affine neighborhood with a linear matrix presentation. Its sizes
work uniformly for all affine base changes into the neighborhood, including
nonflat ones. Columns are relations and rows are generators. -/
theorem eventually_exists_mem_forall_shortExact_linearMatrix [IsNoetherianRing R]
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
  let D : InvertibleSheaf (projectiveLine R) := ⟨𝒪(n), inferInstance⟩
  have hM : isFiniteLocallyFree (projectiveLine R) (E.obj ⊗ 𝒪(n)) :=
    (isFiniteLocallyFree _).prop_tensor E.property
      ((projectiveLine R).isInvertible_le_isFiniteLocallyFree _ D.property)
  let hs' := shortExact_map_pullback_of_isFiniteLocallyFree_X₃ i hs hM
  obtain ⟨ha⟩ := nonempty_iso_pullback_tensor_dual_biproduct (A := A) R
    ((pullbackComp i (π)).app _ ≪≫ a)
  obtain ⟨B, hB, hS⟩ := hs'.exists_shortExact_linearMatrix_of_iso ha
    ((pullbackComp i (π)).app _ ≪≫ b)
  exact ⟨B, _, hB, hS⟩

end TauCeti.AlgebraicGeometry.projectiveLine
