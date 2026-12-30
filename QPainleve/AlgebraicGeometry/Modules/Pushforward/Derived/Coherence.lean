/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Composition
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Coherence

/-! # Associativity of total direct images -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w t s

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{t} Z.Modules]

variable (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Both ways of splitting a triple direct image into three successive
direct images agree after transporting along associativity. -/
theorem totalDirectImage_assoc {T : Scheme.{u}} [HasDerivedCategory.{s} T.Modules]
    (h : Z ⟶ T) :
    eqToIso (congrArg (fun p : X ⟶ T ↦ p.totalDirectImage) (Category.assoc f g h).symm) ≪≫
      totalDirectImageCompIso (f ≫ g) h ≪≫
      isoWhiskerRight (totalDirectImageCompIso f g) h.totalDirectImage ≪≫
        associator _ _ _ =
      totalDirectImageCompIso f (g ≫ h) ≪≫
        isoWhiskerLeft f.totalDirectImage (totalDirectImageCompIso g h) := by
  have hc : ∀ {p q : X ⟶ T} (e : p = q),
      conjugateEquiv q.derivedPullbackAdj p.derivedPullbackAdj (derivedPullbackCongr e).hom =
        eqToHom (congrArg (fun r : X ⟶ T ↦ r.totalDirectImage) e.symm) := by
    rintro p _ rfl
    simp
  have e := congrArg Iso.hom (derivedPullback_assoc f g h)
  simp only [Iso.trans_hom, Iso.symm_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom] at e
  have a := congrArg (fun τ ↦ (associator h.derivedPullback g.derivedPullback
    f.derivedPullback).hom ≫ τ) e
  rw [Iso.hom_inv_id_assoc] at a
  have b := congrArg (conjugateEquiv (f ≫ g ≫ h).derivedPullbackAdj
    ((h.derivedPullbackAdj.comp g.derivedPullbackAdj).comp f.derivedPullbackAdj)) a
  rw [← conjugateEquiv_comp _ (h.derivedPullbackAdj.comp
        (g.derivedPullbackAdj.comp f.derivedPullbackAdj)),
    ← conjugateEquiv_comp _ (h.derivedPullbackAdj.comp (f ≫ g).derivedPullbackAdj),
    ← conjugateEquiv_comp _ ((f ≫ g) ≫ h).derivedPullbackAdj,
    ← conjugateEquiv_comp _ ((g ≫ h).derivedPullbackAdj.comp f.derivedPullbackAdj)] at b
  ext : 1
  simpa only [hc, conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight,
    conjugateEquiv_associator_hom, conjugateEquiv_derivedPullbackComp_hom,
    Category.assoc, Iso.trans_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom, eqToIso.hom] using b

end AlgebraicGeometry.Scheme.Hom
