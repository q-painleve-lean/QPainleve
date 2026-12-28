/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Pullback
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Comap

/-! # Restriction to a realization for properties of labelled modules -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Mod.Labelled
open CategoryTheory.Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {I G : Type*} {A : Y.Modules} [MonObj A] {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]
    {Δ : qcohPseudofunctor.DescentData f} {W : QuasicoherentSheaf Y}
    (u : (qcohPseudofunctor.toDescentData f).obj W ≅ Δ)

local notation "E[" l "]" => qcohPullbackIsoOfToDescentDataIso u l
local notation "F[" l "]" =>
  Functor.mapLabelled (pullback (f l)) (I := I) (G := G) ⋙ Labelled.restrict (a l)

variable (X : OnObject I G A (W.obj : Y.Modules)) (Z : LocalStructures I G B Δ)

/-- The given sheaf identifications lift exactly when the local structures
are the restrictions along the actual labelled pullback functors. -/
theorem eq_restrictDescentStructure_iff_mapLabelled :
    Z = restrictDescentStructure a u X ↔ ∀ l,
      ∃! t : (Z l).labelled ⟶ (F[l]).obj X.labelled, t.iso.hom.hom = (E[l]).inv := by
  rw [eq_restrictDescentStructure_iff_lifts]
  refine forall_congr' fun l ↦ ?_
  change _ ↔ ∃! t : (Z l).labelled ⟶
    (⟨(Mod.comap (a l)).obj (((pullback (f l)).mapMod A).obj X.labelled.W),
      ((pullback (f l)).mapLabelled.obj X.labelled).step⟩ : Labelled I G (B l)),
      t.iso.hom.hom = (E[l]).inv
  rw [Filtration.mapLabelled_step]

variable (Q : ∀ l, ObjectProperty (Labelled I G (B l)))

/-- Testing a property on pullbacks or on the components of a realization
gives the same answer when it is invariant under isomorphisms. -/
theorem forall_mapLabelled_iff_restrictDescentStructure
    [∀ l, (Q l).IsClosedUnderIsomorphisms] :
    (∀ l, Q l ((F[l]).obj X.labelled)) ↔
      ∀ l, Q l (restrictDescentStructure a u X l).labelled := by
  refine forall_congr' fun l ↦ ?_
  obtain ⟨t, _, _⟩ := (eq_restrictDescentStructure_iff_mapLabelled a u X _).mp rfl l
  let g := (Groupoid.isoEquivHom _ _).symm t
  exact ⟨(Q l).prop_of_iso g.symm, (Q l).prop_of_iso g⟩

variable (P : ObjectProperty (Labelled I G A))

/-- The restriction equation in full subgroupoids, with prescribed
underlying maps and no covering or flatness assumption. -/
theorem eq_restrictDescentStructure_iff_full_lifts
    (pres : ∀ l (M : P.FullSubcategory), Q l ((F[l]).obj M.obj))
    (hX : P X.labelled) (hZ : ∀ l, Q l (Z l).labelled) :
    Z = restrictDescentStructure a u X ↔ ∀ l,
      ∃! t : (⟨(Z l).labelled, hZ l⟩ : (Q l).FullSubcategory) ⟶
        ((Q l).lift (P.ι ⋙ F[l]) (pres l)).obj ⟨X.labelled, hX⟩,
          t.hom.iso.hom.hom = (E[l]).inv := by
  rw [eq_restrictDescentStructure_iff_mapLabelled]
  refine forall_congr' fun l ↦ ?_
  exact ((Q l).fullyFaithfulι.homEquiv
    (X := ⟨(Z l).labelled, hZ l⟩)
    (Y := ((Q l).lift (P.ι ⋙ F[l]) (pres l)).obj ⟨X.labelled, hX⟩)).existsUnique_congr
      (fun _ ↦ Iff.rfl) |>.symm

end AlgebraicGeometry.Scheme.Modules
