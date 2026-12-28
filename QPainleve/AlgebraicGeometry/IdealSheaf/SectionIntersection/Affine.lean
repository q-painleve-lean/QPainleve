/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Algebra.Hom.SectionIdeal
public import QPainleve.AlgebraicGeometry.IdealSheaf.SectionIntersection
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-! # Equations for coincidence of sections over an affine base -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]

/-- Pulling a section ideal back to any affine test scheme computes the
ideal of the differences on a generating set. -/
theorem comap_ker_specOverMap (φ : A →ₐ[R] R) (ψ : A →ₐ[R] B)
    {s : Set A} (hs : Algebra.adjoin R s = ⊤) :
    (specOverMap φ).left.ker.comap (specOverMap ψ).left =
      ofIdealSpec (R := .of B) (Ideal.span ((fun x ↦ ψ x - algebraMap R B (φ x)) '' s)) := by
  rw [specOverMap_left, specOverMap_left, Hom.ker_Spec_map]
  exact (comap_ofIdealSpec _ _).trans (congrArg (ofIdealSpec (R := .of B))
    (φ.map_ker_eq_span_sub ψ hs))

/-- The projected intersection of two affine sections is defined by the
differences of their values, retaining infinitesimal coincidence. -/
theorem map_sup_ker_specOverMap (φ ψ : A →ₐ[R] R)
    {s : Set A} (hs : Algebra.adjoin R s = ⊤) :
    ((specOverMap φ).left.ker ⊔ (specOverMap ψ).left.ker).map (Spec.algebraMap R A) =
      ofIdealSpec (R := .of R) (Ideal.span ((fun x ↦ ψ x - φ x) '' s)) := by
  let t : SplitEpi (Spec.algebraMap R A) :=
    ⟨(specOverMap ψ).left, (Over.w (specOverMap ψ)).trans (Spec.map_algebraMap_self R)⟩
  have := t.section_.isClosedImmersion_of_comp_eq_id t.id
  exact (t.map_sup_ker _).trans (comap_ker_specOverMap φ ψ hs)

end AlgebraicGeometry.Scheme.IdealSheafData
