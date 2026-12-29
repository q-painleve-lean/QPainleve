/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.PointLift
public import QPainleve.AlgebraicGeometry.IdealSheaf.Image.QuotientSequence
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Point.Extension
public import QPainleve.AlgebraicGeometry.IdealSheaf.QuotientSequence
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.Algebra.Homology.Ext.Realization

/-!
# Scheme-theoretic support of the fibre of a lift through a point extension

In §5.7 of the toric q-connection roadmap the two-extension comes from
coevaluation at the point, and the map to the structure sheaf cuts out
a member of the anticanonical pencil. Here the input is any nonzero
two-extension and an arbitrary line bundle on a locally Noetherian scheme.

A section lifts precisely when it vanishes at the point. In depth at least
two this lift is unique. For a regular section, the fibre of the lift is a
nonsplit extension of the point by the structure sheaf of the entire zero
scheme. Both the sheaf and its distinguished section detect the full ideal.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Pretriangulated
open DerivedCategory TauCeti.AlgebraicGeometry IsLocalRing

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
  {x : X} {L : X.Modules}
  {A G : DerivedCategory X.Modules}
  {i : ((singleFunctor X.Modules 0).obj L)⟦(1 : ℤ)⟧ ⟶ A}
  {p : A ⟶ (singleFunctor X.Modules 0).obj (skyscraperResidueField x)}
  {δ : Ext.{u} (skyscraperResidueField x) L 2}
  {u : (singleFunctor X.Modules 0).obj (Modules.unit X) ⟶ G} {π : G ⟶ A}
  {a : A ⟶ ((singleFunctor X.Modules 0).obj (Modules.unit X))⟦(1 : ℤ)⟧}
  (hδ : δ ≠ 0)
  (hA : Triangle.mk i p (δ.hom ≫
    (shiftFunctorAdd' (DerivedCategory X.Modules) (1 : ℤ) 1 2 rfl).hom.app
      ((singleFunctor X.Modules 0).obj L)) ∈ distTriang _)

include hδ hA

/-- The fibre of a lift of a monomorphism is a nonsplit extension. The
annihilator of its distinguished section is the image ideal on each open. -/
theorem exists_shortExact_torsionOf_eq_of_comp_eq_shift_map
    [L.IsQuasicoherent]
    (s : L ⟶ Modules.unit X) [Mono s] (hG : Triangle.mk u π a ∈ distTriang _)
    (ha : i ≫ a = ((singleFunctor X.Modules 0).map s)⟦1⟧') :
    ∃ (M : X.Modules) (e : (singleFunctor X.Modules 0).obj M ≅ G)
      (f : s.imageIdealSheaf.pushforwardSubscheme ⟶ M) (g : M ⟶ skyscraperResidueField x)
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

variable [IsLocallyNoetherian X] [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
  (hx : IsClosed ({x} : Set X))
  (hd : 2 ≤ depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)))

include hx hd

/-- For an embedded line bundle the fibre of a lift is an ordinary sheaf.
It is a nonsplit extension of the point by the structure sheaf of the
zero scheme. Its annihilator recovers the image ideal, as does the image
of the unit section on every open, including on nonreduced fibres. -/
theorem exists_shortExact_annihilator_eq_imageIdealSheaf_of_comp_eq_shift_map
    (s : L ⟶ Modules.unit X) [Mono s] (hG : Triangle.mk u π a ∈ distTriang _)
    (ha : i ≫ a = ((singleFunctor X.Modules 0).map s)⟦1⟧') :
    ∃ (M : X.Modules) (e : (singleFunctor X.Modules 0).obj M ≅ G)
      (f : s.imageIdealSheaf.pushforwardSubscheme ⟶ M) (g : M ⟶ skyscraperResidueField x)
      (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).ShortExact),
      (singleFunctor X.Modules 0).map (s.imageIdealSheaf.toPushforwardSubscheme ≫ f) ≫ e.hom = u ∧
      e.hom ≫ π ≫ p = (singleFunctor X.Modules 0).map g ∧
      h.extClass.comp s.shortExact_toPushforwardSubscheme_imageIdealSheaf.extClass
        (show 1 + 1 = 2 from rfl) = -δ ∧
      (¬ ∃ j, j ≫ g = 𝟙 _) ∧
      (∃ (hqc : M.IsQuasicoherent)
        (hf : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)),
        @Modules.annihilator X M hqc hf = s.imageIdealSheaf) ∧
      ∀ U : X.Opens, Ideal.torsionOf Γ(X, U) Γ(M, U)
        (f.app U (s.imageIdealSheaf.toPushforwardSubscheme.app U (1 : Γ(X, U)))) =
          s.imageIdealSheaf.sections U := by
  obtain ⟨M, e, f, g, w, h, h₁, h₂, hc, hns, hv⟩ :=
    exists_shortExact_torsionOf_eq_of_comp_eq_shift_map hδ hA s hG ha
  have hp := (exists_comp_eq_shift_map_iff_mem_support_imageIdealSheaf
    (nonempty_linearEquiv_stalk_of_isInvertible L x).some hx hδ hA s).mp ⟨a, ha⟩
  have hI := InvertibleSheaf.isEffectiveCartier_imageIdealSheaf ⟨L, inferInstance⟩ s
  refine ⟨M, e, f, g, w, h, h₁, h₂, hc, hns, ?_, hv⟩
  exact hI.exists_annihilator_eq_of_skyscraper_extension
    (L := ⟨Modules.unit _, inferInstance⟩) hp hx hd h (Iso.refl _) (Iso.refl _)

end AlgebraicGeometry.Scheme.Modules
