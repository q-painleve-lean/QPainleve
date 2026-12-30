/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic

/-! # Derived twists by line bundles -/

public noncomputable section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent
open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] (L : InvertibleSheaf X)

/-- Twisting complexes by a line bundle using the exact tensor functor. -/
abbrev derivedTensorRight : DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (tensorRight L.obj).mapDerivedCategory

instance isEquivalence_derivedTensorRight :
    (derivedTensorRight L).IsEquivalence := by
  have : (tensorRight L.obj).asEquivalence.functor.Additive :=
    inferInstanceAs (tensorRight L.obj).Additive
  exact (tensorRight L.obj).asEquivalence.mapDerivedCategory.isEquivalence_functor

/-- The action of a morphism of line bundles on derived twists. -/
abbrev derivedTensorRightMap {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    derivedTensorRight L ⟶ derivedTensorRight M :=
  NatTrans.mapDerivedCategory ((tensoringRight X.Modules).map φ.hom)

@[simp]
lemma derivedTensorRightMap_id (L : InvertibleSheaf X) :
    derivedTensorRightMap (𝟙 L) = 𝟙 (derivedTensorRight L) := by
  rw [derivedTensorRightMap, ObjectProperty.FullSubcategory.id_hom, CategoryTheory.Functor.map_id,
    NatTrans.mapDerivedCategory_id]

@[simp]
lemma derivedTensorRightMap_comp {L M N : InvertibleSheaf X} (φ : L ⟶ M) (ψ : M ⟶ N) :
    derivedTensorRightMap (φ ≫ ψ) = derivedTensorRightMap φ ≫ derivedTensorRightMap ψ := by
  rw [derivedTensorRightMap, ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp,
    NatTrans.mapDerivedCategory_comp]

/-- A line bundle twist preserves quasi-coherence of cohomology in every degree. -/
theorem _root_.TauCeti.AlgebraicGeometry.Coherent.DQCoh.derivedTensorRight
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    DQCoh X ((derivedTensorRight L).obj K) := by
  rw [DQCoh.mem_iff] at hK ⊢
  exact (homologyIn_iff (P := Scheme.Modules.isQuasicoherent X) _).mp
    (homologyIn_mapDerivedCategory_obj (P := Scheme.Modules.isQuasicoherent X)
      (tensorRight L.obj) (fun M (_ : M.IsQuasicoherent) ↦
        isQuasicoherent_tensorObj X M L.obj) ((homologyIn_iff K).mpr hK))

end AlgebraicGeometry.Scheme.Modules
