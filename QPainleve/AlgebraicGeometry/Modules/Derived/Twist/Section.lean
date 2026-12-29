/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Isomorphism
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic

/-! # Tensoring a derived object by a line bundle section -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent
open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Tensoring by a global section is natural in the module being twisted. -/
def tensorWithSectionNatTrans {L : X.Modules} (s : Γ(L, ⊤)) : 𝟭 X.Modules ⟶ tensorRight L where
  app M := M.tensorWithSection s
  naturality M N f := by
    change f ≫ N.tensorWithSection s = M.tensorWithSection s ≫ f ▷ L
    rw [tensorWithSection_def, tensorWithSection_def, rightUnitor_inv_naturality_assoc,
      Category.assoc]
    exact congrArg ((ρ_ M).inv ≫ ·) (whisker_exchange f (L.unitHomEquivTop.symm s)).symm

@[simp] theorem tensorWithSectionNatTrans_app {L : X.Modules} (s : Γ(L, ⊤)) (M : X.Modules) :
    (tensorWithSectionNatTrans s).app M = M.tensorWithSection s := by rfl

variable [HasDerivedCategory.{v} X.Modules] (L : InvertibleSheaf X)

/-- Twisting complexes by a line bundle using the exact tensor functor. -/
abbrev derivedTensorRight : DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (tensorRight L.obj).mapDerivedCategory

/-- The transformation on the derived category induced by a line bundle section. -/
def derivedTensorWithSection (s : Γ(L.obj, ⊤)) :
    𝟭 (DerivedCategory X.Modules) ⟶ derivedTensorRight L :=
  (Functor.mapDerivedCategoryIdIso X.Modules).inv ≫
    NatTrans.mapDerivedCategory (tensorWithSectionNatTrans s)

variable (s : Γ(L.obj, ⊤)) (K : DerivedCategory X.Modules)

@[reassoc] theorem derivedTensorWithSection_app :
    (derivedTensorWithSection L s).app K =
      (Functor.mapDerivedCategoryIdIso X.Modules).inv.app K ≫
        (NatTrans.mapDerivedCategory (tensorWithSectionNatTrans s)).app K := by rfl

/-- The section acts invertibly on a complex precisely when it does so on each
cohomology sheaf. -/
theorem isIso_derivedTensorWithSection_app_iff :
    IsIso ((derivedTensorWithSection L s).app K) ↔
      ∀ n : ℤ, IsIso (((homologyFunctor X.Modules n).obj K).tensorWithSection s) := by
  rw [derivedTensorWithSection_app, isIso_comp_left_iff]
  exact NatTrans.isIso_mapDerivedCategory_app_iff (tensorWithSectionNatTrans s) K

/-- A line bundle twist preserves quasi-coherence of cohomology in every degree. -/
theorem _root_.TauCeti.AlgebraicGeometry.Coherent.DQCoh.derivedTensorRight
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    DQCoh X ((derivedTensorRight L).obj K) := by
  rw [DQCoh.mem_iff] at hK ⊢
  exact (homologyIn_iff (P := Scheme.Modules.isQuasicoherent X) _).mp
    (homologyIn_mapDerivedCategory_obj (P := Scheme.Modules.isQuasicoherent X)
      (tensorRight L.obj) (fun M (_ : M.IsQuasicoherent) ↦
        isQuasicoherent_tensorObj X M L.obj) ((homologyIn_iff K).mpr hK))

/-- The transformation is invertible over any open where the section generates. -/
theorem isIso_derivedRestrict_map_derivedTensorWithSection_app
    {U : X.Opens} [HasDerivedCategory.{w} U.toScheme.Modules]
    (hU : U ≤ L.obj.nonvanishingLocus s) :
    IsIso (U.ι.derivedRestrict.map ((derivedTensorWithSection L s).app K)) := by
  rw [derivedTensorWithSection_app, CategoryTheory.Functor.map_comp,
    isIso_comp_left_iff]
  refine (NatTrans.isIso_map_mapDerivedCategory_app_iff (restrictFunctor U.ι) _ K).mpr ?_
  intro n
  rw [tensorWithSectionNatTrans_app]
  exact isIso_restrictFunctor_map_of_isIso_app _ U fun V hV ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_tensorWithSection_app _ s (hV.trans hU))

end AlgebraicGeometry.Scheme.Modules
