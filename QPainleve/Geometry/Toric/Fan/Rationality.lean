/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import QPainleve.Geometry.Toric.BaseChange.DenseTorus

import QPainleve.AlgebraicGeometry.RationalMap.PartialIso.DenseOpen
import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Scheme

/-!
# Rationality of nonempty toric fan schemes

Every nonempty fan scheme over a commutative ring shares its dense torus with the
projective space fan on a lattice basis. The chart of its positive orthant is affine
space over the same base. These two dense open comparisons give rationality.
-/

public section

open AlgebraicGeometry CategoryTheory Module

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R]
  {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

/-- A toric scheme with a cone spanned by an integral basis is rational over its base. -/
private theorem isRationalOver_of_hull_basis_mem {ι : Type u} [Finite ι]
    (b : Basis ι ℤ N) (h : PointedCone.hull ℝ (Set.range fun j ↦ i (b j)) ∈ Φ.cones) :
    Scheme.IsRationalOver (Φ.finiteFanSchemeToSpec R) := by
  let := Fintype.ofFinite ι
  have hcone : projectiveSpaceCone b i {none}ᶜ ∈ Φ.cones := by
    rwa [projectiveSpaceCone_compl_none]
  let σ : Φ.cones := ⟨projectiveSpaceCone b i {none}ᶜ, hcone⟩
  let : Nonempty Φ.cones := ⟨σ⟩
  let e : affineChartRing R Φ.lattice σ.val ≃ₐ[R] MvPolynomial ι R :=
    AddMonoidAlgebra.domCongr R R (affineSpaceDualSemigroupEquiv b Φ.lattice)
  let g := (AffineSpace.SpecIso ι (.of R)).hom ≫
    (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom
  let j := Φ.affineChartι R σ
  let f := g ≫ j
  have : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (g ≫ j))
  have hj : IsDominant j := by
    refine ⟨(Φ.zeroConeChartι R).denseRange.mono ?_⟩
    change Set.range (Φ.affineChartι R ⟨⊥, Φ.bot_mem σ.property⟩) ⊆ Set.range j
    rw [← Φ.faceAffineChartMap_comp_affineChartι R (τ := ⟨⊥, Φ.bot_mem σ.property⟩) (σ := σ)
      ((Φ.isToricCone σ.property).salient.bot_isFaceOf)]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩
  have : IsDominant f := inferInstanceAs (IsDominant (g ≫ j))
  refine ⟨ι, (f.birationalOver _ _ ?_).symm⟩
  change (g ≫ j) ≫ Φ.finiteFanSchemeToSpec R = _
  rw [Category.assoc, show j = Φ.affineChartι R σ from rfl,
    Φ.affineChartι_finiteFanSchemeToSpec R σ]
  change ((AffineSpace.SpecIso ι (.of R)).hom ≫
      Spec.map (CommRingCat.ofHom e.toRingHom)) ≫
      Spec.algebraMap R (affineChartRing R Φ.lattice σ.val) = _
  rw [Category.assoc, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have he : e.toRingHom.comp (algebraMap R (affineChartRing R Φ.lattice σ.val)) =
      algebraMap R (MvPolynomial ι R) := e.toAlgHom.comp_algebraMap
  rw [he]
  change (AffineSpace.SpecIso ι (.of R)).hom ≫
      Spec.map (CommRingCat.ofHom MvPolynomial.C) = _
  rw [← AffineSpace.SpecIso_inv_over (n := ι) (.of R), Iso.hom_inv_id_assoc]

/-- Every nonempty toric fan scheme is rational over its coefficient ring. -/
instance isRationalOver_finiteFanScheme [Nonempty Φ.cones] :
    Scheme.IsRationalOver (Φ.finiteFanScheme R ↘ Spec (.of R)) := by
  classical
  rw [Φ.finiteFanScheme_over R]
  let := Φ.lattice.free
  let := Φ.lattice.finite
  let b := Module.Free.chooseBasis ℤ N
  let Ψ := projectiveSpace b Φ.lattice
  let σ := projectiveSpaceMaximalCone b Φ.lattice none
  let : Nonempty Ψ.cones := ⟨σ⟩
  have : Scheme.IsRationalOver (Ψ.finiteFanSchemeToSpec R) :=
    Ψ.isRationalOver_of_hull_basis_mem R b (by
      rw [← projectiveSpaceCone_compl_none b]
      exact σ.property)
  apply Scheme.BirationalOver.isRationalOver _ (Ψ.finiteFanSchemeToSpec R)
  exact ⟨Scheme.PartialIso.ofDenseOpenImmersions (Φ.zeroConeChartι R) (Ψ.zeroConeChartι R),
    Scheme.PartialIso.ofDenseOpenImmersions_isOver _ _ (by
      rw [Φ.affineChartι_finiteFanSchemeToSpec R, Ψ.affineChartι_finiteFanSchemeToSpec R])⟩

end TauCeti.Toric.Fan
