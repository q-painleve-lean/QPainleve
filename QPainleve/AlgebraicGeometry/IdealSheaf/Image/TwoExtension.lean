/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Ext.TwoExtension
public import QPainleve.AlgebraicGeometry.IdealSheaf.Image.QuotientSequence
public import QPainleve.AlgebraicGeometry.IdealSheaf.QuotientSequence
import TauCeti.Algebra.Homology.Ext.Realization

/-! # The distinguished section in the fibre of a lift through a two-extension -/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Pretriangulated
open DerivedCategory

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [HasExt.{v} X.Modules]
  {L P : X.Modules}
  {A G : DerivedCategory X.Modules}
  {i : ((singleFunctor X.Modules 0).obj L)⟦(1 : ℤ)⟧ ⟶ A}
  {p : A ⟶ (singleFunctor X.Modules 0).obj P}
  {δ : Ext.{v} P L 2}
  {u : (singleFunctor X.Modules 0).obj (Modules.unit X) ⟶ G} {π : G ⟶ A}
  {a : A ⟶ ((singleFunctor X.Modules 0).obj (Modules.unit X))⟦(1 : ℤ)⟧}
  (hδ : δ ≠ 0)
  (hA : Triangle.mk i p (δ.hom ≫
    (shiftFunctorAdd' (DerivedCategory X.Modules) (1 : ℤ) 1 2 rfl).hom.app
      ((singleFunctor X.Modules 0).obj L)) ∈ distTriang _)

include hδ hA

/-- The fibre of a lift of a monomorphism through a nonzero two-extension
is a nonsplit extension of the quotient module by the zero scheme’s structure sheaf. The
annihilator of its distinguished section is the image ideal on each open. -/
theorem exists_shortExact_torsionOf_eq_of_comp_eq_shift_map
    [L.IsQuasicoherent]
    (s : L ⟶ Modules.unit X) [Mono s] (hG : Triangle.mk u π a ∈ distTriang _)
    (ha : i ≫ a = ((singleFunctor X.Modules 0).map s)⟦1⟧') :
    ∃ (M : X.Modules) (e : (singleFunctor X.Modules 0).obj M ≅ G)
      (f : s.imageIdealSheaf.pushforwardSubscheme ⟶ M) (g : M ⟶ P)
      (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).ShortExact),
      (singleFunctor X.Modules 0).map (s.imageIdealSheaf.toPushforwardSubscheme ≫ f) ≫ e.hom = u ∧
      e.hom ≫ π ≫ p = (singleFunctor X.Modules 0).map g ∧
      h.extClass.comp s.shortExact_toPushforwardSubscheme_imageIdealSheaf.extClass
        (show 1 + 1 = 2 from rfl) = -δ ∧
      (¬ ∃ j, j ≫ g = 𝟙 _) ∧
      ∀ U : X.Opens, Ideal.torsionOf Γ(X, U) Γ(M, U)
        (f.app U (s.imageIdealSheaf.toPushforwardSubscheme.app U (1 : Γ(X, U)))) =
          s.imageIdealSheaf.sections U := by
  obtain ⟨M, e, f, g, w, h, h₁, h₂, hc⟩ :=
    exists_shortExact_of_comp_eq_shift_map hA hG
      s.shortExact_toPushforwardSubscheme_imageIdealSheaf ha
  refine ⟨M, e, f, g, w, h, h₁, h₂, hc, ?_, ?_⟩
  · intro hj
    have hz := (h.extClass_eq_zero_iff_exists_section).mpr hj
    rw [hz, Ext.zero_comp] at hc
    exact hδ (neg_eq_zero.mp hc.symm)
  · have : Mono f := h.mono_f
    exact fun U ↦ f.torsionOf_unit_eq_sections U

end AlgebraicGeometry.Scheme.Modules
