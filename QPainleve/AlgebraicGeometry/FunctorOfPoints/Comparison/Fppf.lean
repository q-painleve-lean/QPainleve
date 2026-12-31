/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
public import TauCeti.Algebra.Category.CommAlgCat.Fppf
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.Zariski.Basic
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.AlgebraicGeometry.Sites.Flat

/-! # The two affine fppf topologies

On affine test objects, a covering sieve for the topology induced from
schemes contains a finite family of affine maps of finite presentation
whose product is faithfully flat. Conversely, relative spectrum takes
such a family to an fppf cover.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- A finite family of algebra maps covers in the algebraic fppf precoverage
exactly when the corresponding maps of spectra form an fppf covering family. -/
theorem ofArrows_mem_fppfPrecoverageAlgebraic_iff_specMap
    {ι : Type*} [_root_.Finite ι] {A : CommAlgCat.{u} R}
    {B : ι → CommAlgCat.{u} R} (f : ∀ i, A ⟶ B i) :
    Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op) ∈ fppfPrecoverageAlgebraic R (op A) ↔
      Presieve.ofArrows (fun i ↦ Spec (CommRingCat.of (B i)))
        (fun i ↦ Spec.map (CommRingCat.ofHom (f i).hom.toRingHom)) ∈
        Scheme.fppfPrecoverage (Spec (CommRingCat.of A)) := by
  rw [ofArrows_mem_fppfPrecoverageAlgebraic_iff, Scheme.fppfPrecoverage_eq_inf]
  refine (and_congr (faithfullyFlat_pi_iff_mem_flat_precoverage
    (fun i ↦ CommRingCat.ofHom (f i).hom.toRingHom)) Iff.rfl).trans ?_
  refine and_congr_right fun h ↦ ?_
  refine Iff.trans ?_ (Scheme.ofArrows_mem_precoverage_iff (@LocallyOfFinitePresentation)).symm
  rw [and_iff_right ((Scheme.ofArrows_mem_precoverage_iff (@Flat)).mp h).1]
  exact forall_congr' fun i ↦ (HasRingHomProperty.Spec_iff
    (P := @LocallyOfFinitePresentation) (φ := CommRingCat.ofHom (f i).hom.toRingHom)).symm

private theorem algebraic_le_scheme : fppfTopologyAlgebraic R ≤ fppfTopology R := by
  intro A S hs
  obtain ⟨n, B, f, hf, hp, hS⟩ := mem_fppfTopologyAlgebraic_iff.mp hs
  apply (fppfTopology R).superset_covering
    ((Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr hS))
  rw [mem_fppfTopology_iff, ← Sieve.ofArrows, Sieve.functorPushforward_ofArrows]
  exact Precoverage.generate_mem_toGrothendieck
    ((ofArrows_mem_fppfPrecoverageAlgebraic_iff_specMap f).mp
      ((ofArrows_mem_fppfPrecoverageAlgebraic_iff _).mpr ⟨hf, hp⟩))

private theorem scheme_le_algebraic : fppfTopology R ≤ fppfTopologyAlgebraic R := by
  intro X S hs
  rw [mem_fppfTopology_iff] at hs
  let F := algSpec (CommRingCat.of R)
  have : CompactSpace (F.obj X).left :=
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of X.unop)))
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  obtain ⟨U, hfin, hu⟩ := Scheme.exists_affineCover_flat_of_mem_fppfTopology hs
  let φ (i : U.I₀) := Spec.preimage (U.f i ≫ (F.obj X).hom)
  let (i : U.I₀) : Algebra R (U.X i) := (φ i).hom.toAlgebra
  let B (i : U.I₀) : CommAlgCat.{u} R := .of R (U.X i)
  let g (i : U.I₀) : F.obj (op (B i)) ⟶ F.obj X :=
    Over.homMk (U.f i) (Spec.map_preimage (U.f i ≫ (F.obj X).hom)).symm
  let f (i : U.I₀) := (F.preimage (g i)).unop
  have he (i : U.I₀) : Spec.map (CommRingCat.ofHom (f i).hom.toRingHom) = U.f i :=
    congrArg Over.Hom.left (F.map_preimage (g i))
  have hc : Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op) ∈
      fppfPrecoverageAlgebraic R X := by
    apply (ofArrows_mem_fppfPrecoverageAlgebraic_iff_specMap f).mpr
    simp only [he, Scheme.fppfPrecoverage_eq_inf]
    refine ⟨U.cover.mem₀, ?_⟩
    exact (Scheme.ofArrows_mem_precoverage_iff (@LocallyOfFinitePresentation)).mpr
      ⟨((Scheme.ofArrows_mem_precoverage_iff (@Flat)).mp U.cover.mem₀).1, fun i ↦ (hu i).1⟩
  rw [fppfTopologyAlgebraic_def]
  refine GrothendieckTopology.superset_covering _
    ((Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr ?_))
    (Precoverage.generate_mem_toGrothendieck hc)
  intro i
  apply (mem_iff_overEquiv_functorPushforward_algSpec S (F.preimage (g i))).mpr
  rw [Sieve.overEquiv_apply, ← Sieve.functorPushforward_comp, F.map_preimage]
  exact (hu i).2

/-- The algebraic fppf topology agrees with the topology induced by relative spectrum. -/
theorem fppfTopologyAlgebraic_eq_fppfTopology :
    fppfTopologyAlgebraic R = fppfTopology R :=
  le_antisymm algebraic_le_scheme scheme_le_algebraic

end TauCeti.CommAlgCat
