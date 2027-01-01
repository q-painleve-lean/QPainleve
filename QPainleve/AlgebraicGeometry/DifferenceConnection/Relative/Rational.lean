/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Horizontal
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Rational

/-! # Cleared horizontal maps on the generic fiber after pullback -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

/-- Rationalization is additive since it preserves the underlying bundle maps. -/
instance {X : Scheme.{u}} [IsIntegral X] (σ : X ≅ X)
    (I : X.IdealSheafData) [Nonempty I.support.compl] : (toRational σ I).Additive where
  map_add {E F} f g := by
    apply (RationalDifferenceConnection.forgetBundle σ).map_injective
    rw [(RationalDifferenceConnection.forgetBundle σ).map_add]
    simp only [RationalDifferenceConnection.forgetBundle_map, toRational_map_hom_hom]
    exact (forget σ.hom I).map_add (f := f) (g := g)

variable {X Y : Scheme.{u}} {σ : X ⟶ X} {τ : Y ≅ Y} {I D : X.IdealSheafData}
    (p : Y ⟶ X) (e : p ≫ σ = τ.hom ≫ p) (E F : RelativeDifferenceConnection σ I)

open FiniteLocallyFreeSheaf (pullbackCompιIso)

/-- A solution of a cleared equation over any integral test scheme with nonempty
pole complement gives a regular morphism of rational connections on that scheme.
The comparison uses the canonical identifications of the underlying modules. -/
theorem exists_toRational_of_isClearedHorizontal [IsIntegral Y]
    [Nonempty (I.comap p).support.compl]
    (a : E.sheaf.obj ⊗ D.sheaf ⟶ (Scheme.Modules.pullback σ).obj E.sheaf.obj)
    (b : F.sheaf.obj ⊗ D.sheaf ⟶ (Scheme.Modules.pullback σ).obj F.sheaf.obj)
    (hD : Epi ((Scheme.Modules.pullback (Scheme.Opens.ι (I.comap p).support.compl)).map
      ((Scheme.Modules.pullback p).map (D.tensorSheafι E.sheaf.obj))))
    (ha : E.ClearsPoles (D := D) a) (hb : F.ClearsPoles (D := D) b)
    {g : (Scheme.Modules.pullback p).obj E.sheaf.obj ⟶ (Scheme.Modules.pullback p).obj F.sheaf.obj}
    (hg : IsClearedHorizontal (⟨e.symm⟩ : CommSq τ.hom p p σ) a b g) :
    let C := pullback p e I ⋙ toRational τ (I.comap p)
    ∃ f : C.obj E ⟶ C.obj F, (pullbackCompιIso p).hom.app E.sheaf ≫ g =
      f.hom.hom.hom ≫ (pullbackCompιIso p).hom.app F.sheaf := by
  obtain ⟨h, rfl, _⟩ := existsUnique_of_isClearedHorizontal p e E F a b hD ha hb hg
  refine ⟨(toRational τ (I.comap p)).map h, ?_⟩
  rw [toModuleHom_def]
  erw [FiniteLocallyFreeSheaf.toModuleHom_def, FiniteLocallyFreeSheaf.pullbackCompιIso_hom_app,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    FiniteLocallyFreeSheaf.pullbackCompιIso_hom_app]
  rfl

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
