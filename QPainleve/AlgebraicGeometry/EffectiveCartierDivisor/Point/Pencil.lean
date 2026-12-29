/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Image.TwoExtension
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Point.Extension
public import QPainleve.AlgebraicGeometry.Modules.Restriction.Ext
import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus

/-!
# Scheme-theoretic support of the fibre of a lift through a point extension

In §5.7 of the toric q-connection roadmap the two-extension comes from
coevaluation at the point, and the map to the structure sheaf cuts out
a member of the anticanonical pencil. Here the input is any nonzero
two-extension and an arbitrary line bundle on a scheme.

For a regular section, the fibre of the lift is a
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

variable [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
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
      h.extClass.comp
        s.shortExact_toPushforwardSubscheme_imageIdealSheaf.extClass
        (show 1 + 1 = 2 from rfl) = -δ ∧
      (¬ ∃ j, j ≫ g = 𝟙 _) ∧
      (∃ (hqc : M.IsQuasicoherent)
        (hf : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)),
        @Modules.annihilator X M hqc hf = s.imageIdealSheaf) ∧
      ∀ U : X.Opens, Ideal.torsionOf Γ(X, U) Γ(M, U)
        (f.app U (s.imageIdealSheaf.toPushforwardSubscheme.app U (1 : Γ(X, U)))) =
          s.imageIdealSheaf.sections U := by
  obtain ⟨M, e, f, g, w, h, h₁, h₂, hc, hns, hv⟩ :=
    exists_shortExact_torsionOf_eq_of_comp_eq_shift_map (δ := δ) hA s hG ha
  have hp : x ∈ s.imageIdealSheaf.support := by
    by_contra hn
    have hs : s.imageIdealSheaf.pushforwardSubscheme.stalkSupport ⊆ s.imageIdealSheaf.support :=
      fun _ hy ↦ s.imageIdealSheaf.nontrivial_stalk_pushforwardSubscheme_iff.mp
        (mem_stalkSupport.mp hy)
    have := subsingleton_ext_of_disjoint_stalkSupport_closure (skyscraperResidueField x)
      s.imageIdealSheaf.pushforwardSubscheme (by
        rw [stalkSupport_skyscraperResidueField, hx.closure_eq, Set.disjoint_singleton_left]
        exact fun h ↦ hn (closure_minimal hs s.imageIdealSheaf.support.isClosed h)) 1
    rw [Subsingleton.elim h.extClass 0, Ext.zero_comp] at hc
    exact hδ (neg_eq_zero.mp hc.symm)
  have hI := InvertibleSheaf.isEffectiveCartier_imageIdealSheaf ⟨L, inferInstance⟩ s
  refine ⟨M, e, f, g, w, h, h₁, h₂, hc, hns hδ, ?_, hv⟩
  exact hI.exists_annihilator_eq_of_skyscraper_extension
    (L := ⟨Modules.unit _, inferInstance⟩) hp hx hd h (Iso.refl _) (Iso.refl _)

end AlgebraicGeometry.Scheme.Modules
