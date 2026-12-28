/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Hom
public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Basic

/-!
# Uniqueness of labelled descent up to unique compatible isomorphism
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

section

variable {Δ : qcohPseudofunctor.DescentData f} {W : QuasicoherentSheaf Y}
    {W' : QuasicoherentSheaf Y}

local notation "F[" l "]" =>
  Functor.mapLabelled (pullback (f l)) (I := I) (G := G) ⋙ Mod.Labelled.restrict (a l)

variable [∀ l, Epi (a l)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf

/-- Two global objects realizing the same local family are identified by a
unique labelled arrow compatible with the specified lifts. -/
theorem existsUnique_comparison
    (u : (qcohPseudofunctor.toDescentData f).obj W ≅ Δ)
    (v : (qcohPseudofunctor.toDescentData f).obj W' ≅ Δ)
    (X : OnObject I G A (W.obj : Y.Modules)) (Y' : OnObject I G A (W'.obj : Y.Modules))
    (Z : LocalStructures I G B Δ)
    (x : ∀ l, (Z l).labelled ⟶ (F[l]).obj X.labelled)
    (y : ∀ l, (Z l).labelled ⟶ (F[l]).obj Y'.labelled)
    (hx : ∀ l, (x l).iso.hom.hom = (qcohPullbackIsoOfToDescentDataIso u l).inv)
    (hy : ∀ l, (y l).iso.hom.hom = (qcohPullbackIsoOfToDescentDataIso v l).inv) :
    ∃! g : X.labelled ⟶ Y'.labelled, ∀ l, x l ≫ (F[l]).map g = y l := by
  let : Y'.labelled.W.X.IsQuasicoherent := W'.property
  let t (l : J) : (F[l]).obj X.labelled ⟶ (F[l]).obj Y'.labelled := inv (x l) ≫ y l
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor f hf
  let g := (qcohPseudofunctor.toDescentData f).preimage (u.hom ≫ v.inv)
  let underlying (l : J) := Mod.Labelled.forget (I := I) (G := G) (B := B l) ⋙ Mod.forget (B l)
  have he (l : J) : (pullback (f l)).map g.hom = (t l).iso.hom.hom := by
    have hu : (underlying l).map (x l) = (qcohPullbackIsoOfToDescentDataIso u l).inv := hx l
    have hv : (underlying l).map (y l) = (qcohPullbackIsoOfToDescentDataIso v l).inv := hy l
    change _ = (underlying l).map (inv (x l) ≫ y l)
    have hu' := congrArg Iso.inv
      (show asIso ((underlying l).map (x l)) =
        (qcohPullbackIsoOfToDescentDataIso u l).symm from Iso.ext hu)
    rw [Functor.map_comp, Functor.map_inv, hv]
    erw [show inv ((underlying l).map (x l)) = (qcohPullbackIsoOfToDescentDataIso u l).hom from hu']
    erw [← qcohPseudofunctor_toDescentData_map_hom_hom, Functor.map_preimage,
      qcohPullbackIsoOfToDescentDataIso_hom, qcohPullbackIsoOfToDescentDataIso_inv]
    rfl
  have ht : MapsAgreeOnOverlaps f (M := X.labelled.W.X) (N := Y'.labelled.W.X)
      (fun l ↦ (t l).iso.hom.hom) := by
    rw [← funext he]
    exact mapsAgreeOnOverlaps_map f _
  refine (existsUnique_congr ?_).mp
    (existsUnique_hom_of_cover a (X := X.labelled) (Z := Y'.labelled) hf t ht)
  intro b
  exact forall_congr' fun l ↦ IsIso.eq_inv_comp (x l)

end

/-! ## Restriction to full subgroupoids -/

variable (P : ObjectProperty (Mod.Labelled I G A))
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
