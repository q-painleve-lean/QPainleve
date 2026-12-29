/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.SingleDegree
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Gluing

/-! # Recovering section coefficients from a gluing fibre -/

public section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v v₁ v₂

namespace CategoryTheory.Functor.IsGluingFiber

variable {J : Type*} [Category* J] {R : Type u} [CommRing R]
    [HasDerivedCategory.{v₁} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{v₂} (ModuleCat.{u} R)]
    {ι : Type u} {w : J} {j : ι → J} {p : ∀ i, j i ⟶ w} {A : J ⥤ ModuleCat.{u} R}
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [HasDerivedCategory.{v} X.Modules]
    {K : DerivedCategory X.Modules}
    (h : A.IsGluingFiber p ((derivedGlobalSections R X).obj K))
    (hp : ∀ i, Function.Injective (A.map (p i)).hom)

local notation "S" => Spec (CommRingCat.of R)
local notation "P" => fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map A (p i)))
local notation "I" => ⨅ i, (P) i

include h hp

/-- For an object presented on a section, the common intersection
recovers precisely the coefficient module of that presentation. -/
theorem nonempty_iInfIsoModuleSpecΓ (s : (S) ⟶ X) [s.IsOver (S)]
    (M : (S).Modules)
    (e : K ≅ (singleFunctor X.Modules 0).obj ((pushforward s).obj M)) :
    Nonempty (ModuleCat.of R ↥(I) ≅ (moduleSpecΓFunctor (R := .of R)).obj M) := by
  obtain ⟨a⟩ := h.nonempty_homologyIsoIInf hp
  let b := homologyDerivedGlobalSectionsIsoOfPushforward R s M e
  exact ⟨a.symm ≪≫ b⟩

end CategoryTheory.Functor.IsGluingFiber
