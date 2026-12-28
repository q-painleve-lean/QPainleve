/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Arrow
public import QPainleve.AlgebraicGeometry.Modules.Descent.Action.Morphism

/-!
# Gluing arrows in the groupoids of labelled modules

It suffices to check agreement of the underlying forward sheaf maps on
pairwise overlaps. Individual covering maps need not be flat and the
algebra comparisons need only be epimorphisms.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {I G : Type*} {A : Y.Modules} [MonObj A] {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]

section

variable {X Z : Labelled I G A}

local notation "F[" l "]" =>
  Functor.mapLabelled (pullback (f l)) (I := I) (G := G) ⋙ Mod.Labelled.restrict (a l)

variable [∀ l, Epi (a l)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf

/-- The overlap criterion for a unique global labelled arrow. -/
theorem existsUnique_hom_of_cover [Z.W.X.IsQuasicoherent] (t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z)
    (ht : MapsAgreeOnOverlaps f (M := X.W.X) (N := Z.W.X)
      (fun l ↦ (t l).iso.hom.hom)) :
    ∃! g : X ⟶ Z, ∀ l, (F[l]).map g = t l := by
  obtain ⟨b, hb, hu⟩ := existsUnique_modIso_of_cover f hf a (W := X.W) (Z := Z.W)
    (fun l ↦ (t l).iso) ht
  have H := (existsUnique_hom_iff_forall_mapLabelled f hf a (X := X) (Z := Z) b).mpr
    fun l ↦ ⟨t l, (hb l).symm, fun t' ht' ↦ Mod.Labelled.hom_ext (ht'.trans (hb l))⟩
  obtain ⟨g, hg, hg'⟩ := H
  refine ⟨g, fun l ↦ ?_, fun g' h ↦ hg' g' (hu g'.iso fun l ↦ ?_)⟩
  · apply Mod.Labelled.hom_ext
    change ((pullback (f l)).mapMod A ⋙ Mod.comap (a l)).mapIso g.iso = _
    rw [hg, hb]
  · exact congrArg (fun z ↦ z.iso) (h l)

/-- The hom set of the global groupoid as the set of compatible families. -/
def homDescentEquiv (X Z : Labelled I G A) [Z.W.X.IsQuasicoherent] :
    (X ⟶ Z) ≃ {t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z //
      MapsAgreeOnOverlaps f (M := X.W.X) (N := Z.W.X)
        (fun l ↦ (t l).iso.hom.hom)} := by
  refine Equiv.ofBijective
    (fun g ↦ ⟨fun l ↦ (F[l]).map g, mapsAgreeOnOverlaps_map f g.iso.hom.hom⟩) ?_
  apply (Function.bijective_iff_existsUnique _).mpr
  rintro ⟨t, ht⟩
  simpa only [Subtype.ext_iff, funext_iff] using
    existsUnique_hom_of_cover a (X := X) (Z := Z) hf t ht

variable [Z.W.X.IsQuasicoherent]

local notation "Φ" => homDescentEquiv a hf X Z

@[simp] theorem homDescentEquiv_apply (g : X ⟶ Z) (l : J) :
    (Φ g).val l = (F[l]).map g := by rfl

@[simp] theorem mapLabelled_homDescentEquiv_symm
    (t : {t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z //
      MapsAgreeOnOverlaps f (M := X.W.X) (N := Z.W.X)
        (fun l ↦ (t l).iso.hom.hom)}) (l : J) :
    (Mod.Labelled.restrict (a l)).map (((pullback (f l)).mapLabelled).map ((Φ).symm t)) = t.val l :=
  congrFun (congrArg Subtype.val ((Φ).apply_symm_apply t)) l

end

/-! ## Restriction to full subgroupoids -/

variable (P : ObjectProperty (Labelled I G A)) (Q : ∀ l, ObjectProperty (Labelled I G (B l)))

variable (pres : ∀ l (M : P.FullSubcategory), Q l
      (((pullback (f l)).mapLabelled ⋙ Labelled.restrict (a l)).obj M.obj))
    {X Z : P.FullSubcategory}

local notation "F[" l "]" => ObjectProperty.lift (Q l) (ObjectProperty.ι P ⋙
  Functor.mapLabelled (pullback (f l)) (I := I) (G := G) ⋙ Labelled.restrict (a l)) (pres l)

variable [∀ l, Epi (a l)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

variable [Z.obj.W.X.IsQuasicoherent]

include hf

/-- The overlap criterion for a unique global arrow. -/
theorem existsUnique_fullHom_of_cover (t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z)
    (ht : MapsAgreeOnOverlaps f (M := X.obj.W.X) (N := Z.obj.W.X)
      (fun l ↦ (t l).hom.iso.hom.hom)) :
    ∃! g : X ⟶ Z, ∀ l, (F[l]).map g = t l := by
  refine (P.fullyFaithfulι.homEquiv
    (X := X) (Y := Z)).existsUnique_congr
      (q := fun g ↦ ∀ l, (((pullback (f l)).mapLabelled ⋙ Mod.Labelled.restrict (a l)).map g) =
        (t l).hom) ?_ |>.mpr ?_
  · intro g
    exact forall_congr' fun l ↦ ⟨fun h ↦ congrArg (fun z ↦ z.hom) h,
      fun h ↦ ObjectProperty.hom_ext _ h⟩
  · exact Filtration.existsUnique_hom_of_cover a (X := X.obj) (Z := Z.obj)
      hf (fun l ↦ (t l).hom) ht

/-- The hom set of the global groupoid as the set of compatible families. -/
def fullHomDescentEquiv (X Z : P.FullSubcategory)
    [Z.obj.W.X.IsQuasicoherent] :
    (X ⟶ Z) ≃ {t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z //
      MapsAgreeOnOverlaps f (M := X.obj.W.X) (N := Z.obj.W.X)
        (fun l ↦ (t l).hom.iso.hom.hom)} := by
  refine Equiv.ofBijective
    (fun g ↦ ⟨fun l ↦ (F[l]).map g, mapsAgreeOnOverlaps_map f g.hom.iso.hom.hom⟩) ?_
  apply (Function.bijective_iff_existsUnique _).mpr
  rintro ⟨t, ht⟩
  simpa only [Subtype.ext_iff, funext_iff] using
    existsUnique_fullHom_of_cover a P Q pres (X := X) (Z := Z) hf t ht

local notation "Φ" => fullHomDescentEquiv a P Q pres hf X Z

@[simp] theorem fullHomDescentEquiv_apply (g : X ⟶ Z) (l : J) :
    (Φ g).val l = (F[l]).map g := by rfl

@[simp↓] theorem baseChange_fullHomDescentEquiv_symm
    (t : {t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z //
      MapsAgreeOnOverlaps f (M := X.obj.W.X) (N := Z.obj.W.X)
        (fun l ↦ (t l).hom.iso.hom.hom)}) (l : J) :
    (F[l]).map ((Φ).symm t) = t.val l :=
  congrFun (congrArg Subtype.val ((Φ).apply_symm_apply t)) l

end AlgebraicGeometry.Scheme.Modules.Filtration
