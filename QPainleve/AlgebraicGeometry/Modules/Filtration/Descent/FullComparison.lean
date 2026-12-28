/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Comparison

/-!
# Uniqueness of descent in full subgroupoids up to unique compatible isomorphism
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod.Labelled
open CategoryTheory.Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {I G : Type*} {A : Y.Modules} [MonObj A] {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]
    (P : ObjectProperty (Mod.Labelled I G A))
    (Q : ∀ l, ObjectProperty (Mod.Labelled I G (B l)))
    {Δ : qcohPseudofunctor.DescentData f} {W W' : QuasicoherentSheaf Y}

variable (pres : ∀ l (M : P.FullSubcategory), Q l
      (((pullback (f l)).mapLabelled ⋙ Mod.Labelled.restrict (a l)).obj M.obj))

local notation "F[" l "]" => ObjectProperty.lift (Q l) (ObjectProperty.ι P ⋙
  Functor.mapLabelled (pullback (f l)) (I := I) (G := G) ⋙ Mod.Labelled.restrict (a l)) (pres l)

variable [∀ l, Epi (a l)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf

/-- Two global objects realizing the same local family are identified by a
unique arrow in the full subgroupoid compatible with the specified lifts. -/
theorem existsUnique_comparison_fullSubcategory
    (u : (qcohPseudofunctor.toDescentData f).obj W ≅ Δ)
    (v : (qcohPseudofunctor.toDescentData f).obj W' ≅ Δ)
    (X : OnObject I G A (W.obj : Y.Modules)) (hX : P X.labelled)
    (Y' : OnObject I G A (W'.obj : Y.Modules)) (hY : P Y'.labelled)
    (Z : LocalStructures I G B Δ) (hZ : ∀ l, Q l (Z l).labelled)
    (x : ∀ l, (⟨(Z l).labelled, hZ l⟩ : (Q l).FullSubcategory) ⟶
      (F[l]).obj ⟨X.labelled, hX⟩)
    (y : ∀ l, (⟨(Z l).labelled, hZ l⟩ : (Q l).FullSubcategory) ⟶
      (F[l]).obj ⟨Y'.labelled, hY⟩)
    (hx : ∀ l, (x l).hom.iso.hom.hom = (qcohPullbackIsoOfToDescentDataIso u l).inv)
    (hy : ∀ l, (y l).hom.iso.hom.hom = (qcohPullbackIsoOfToDescentDataIso v l).inv) :
    ∃! g : (⟨X.labelled, hX⟩ : P.FullSubcategory) ⟶ ⟨Y'.labelled, hY⟩,
      ∀ l, x l ≫ (F[l]).map g = y l := by
  refine (P.fullyFaithfulι.homEquiv
    (X := ⟨X.labelled, hX⟩) (Y := ⟨Y'.labelled, hY⟩)).existsUnique_congr
      (q := fun g ↦ ∀ l, (x l).hom ≫
        ((pullback (f l)).mapLabelled ⋙ Mod.Labelled.restrict (a l)).map g =
        (y l).hom) ?_ |>.mpr ?_
  · intro g
    exact forall_congr' fun l ↦ ⟨fun h ↦ congrArg (fun z ↦ z.hom) h,
      fun h ↦ ObjectProperty.hom_ext _ h⟩
  · exact Filtration.existsUnique_comparison a hf u v X Y' Z
      (fun l ↦ (x l).hom) (fun l ↦ (y l).hom) hx hy

end AlgebraicGeometry.Scheme.Modules.Filtration
