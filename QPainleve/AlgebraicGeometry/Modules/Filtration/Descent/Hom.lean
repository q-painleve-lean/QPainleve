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
    {X Z : Labelled I G A}

local notation "F[" l "]" => pullLabelled (I := I) (G := G) (f l) ⋙ Mod.Labelled.restrict (a l)

/-- Compatibility of restrictions is automatic for global arrows. -/
theorem mapsAgreeOnOverlaps_pullLabelled (g : X ⟶ Z) :
    MapsAgreeOnOverlaps f (M := X.W.X) (N := Z.W.X)
      (fun l ↦ ((F[l]).map g).iso.hom.hom) := by
  exact mapsAgreeOnOverlaps_map f g.iso.hom.hom

variable [∀ l, Epi (a l)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf

/-- The overlap criterion for a unique global labelled arrow. -/
theorem existsUnique_hom_of_cover [Z.W.X.IsQuasicoherent] (t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z)
    (ht : MapsAgreeOnOverlaps f (M := X.W.X) (N := Z.W.X)
      (fun l ↦ (t l).iso.hom.hom)) :
    ∃! g : X ⟶ Z, ∀ l, (F[l]).map g = t l := by
  obtain ⟨b, hb, hu⟩ := existsUnique_modIso_of_cover f hf a (W := X.W) (Z := Z.W)
    (fun l ↦ (t l).iso) ht
  have H := (existsUnique_hom_iff_forall_pullLabelled f hf a (X := X) (Z := Z) b).mpr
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
    (fun g ↦ ⟨fun l ↦ (F[l]).map g, mapsAgreeOnOverlaps_pullLabelled a g⟩) ?_
  apply (Function.bijective_iff_existsUnique _).mpr
  rintro ⟨t, ht⟩
  simpa only [Subtype.ext_iff, funext_iff] using
    existsUnique_hom_of_cover a (X := X) (Z := Z) hf t ht

variable [Z.W.X.IsQuasicoherent]

local notation "Φ" => homDescentEquiv a hf X Z

@[simp] theorem homDescentEquiv_apply (g : X ⟶ Z) (l : J) :
    (Φ g).val l = (F[l]).map g := by rfl

@[simp] theorem pullLabelled_homDescentEquiv_symm
    (t : {t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z //
      MapsAgreeOnOverlaps f (M := X.W.X) (N := Z.W.X)
        (fun l ↦ (t l).iso.hom.hom)}) (l : J) :
    (Mod.Labelled.restrict (a l)).map ((pullLabelled (f l)).map ((Φ).symm t)) = t.val l :=
  congrFun (congrArg Subtype.val ((Φ).apply_symm_apply t)) l

end AlgebraicGeometry.Scheme.Modules.Filtration
