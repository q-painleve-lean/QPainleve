/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Comparing scalar extension on single objects

Maps from the derived extension into a single object in the same degree
are classified by the ordinary adjunction. This suffices to identify
the derived extension whenever it is concentrated in that degree.
-/

public section

open CategoryTheory TauCeti ModuleCat DerivedCategory

universe u w w'

namespace RingHom

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : A →+* B) (M : ModuleCat.{u} A) (j : ℤ)

local notation "I" => singleFunctor (ModuleCat A) j
local notation "J" => singleFunctor (ModuleCat B) j
local notation "G" => ModuleCat.restrictScalars f
local notation "P" => ModuleCat.extendScalars f
local notation "D" => TauCeti.derivedExtendScalars f

/-- Precomposition with the comparison is bijective against any single
object of the same degree. No flatness assumption is necessary. -/
theorem bijective_precomp_derivedExtendScalarsSingleHom (N : ModuleCat.{u} B) :
    Function.Bijective (fun g : (J).obj ((P).obj M) ⟶ (J).obj N ↦
      (f.derivedExtendScalarsSingleHom j).app M ≫ g) := by
  let e := (Functor.FullyFaithful.ofFullyFaithful (J)).homEquiv
    (X := (P).obj M) (Y := N)
  let a := (derivedExtendScalarsAdj f).homEquiv ((I).obj M) ((J).obj N)
  let b := ((extendRestrictScalarsAdj f).homEquiv M N).trans
    ((Functor.FullyFaithful.ofFullyFaithful (I)).homEquiv.trans
      ((Iso.refl _).homCongr (((G).mapDerivedCategorySingleFunctor j).app N).symm))
  suffices h : (fun g ↦ (f.derivedExtendScalarsSingleHom j).app M ≫ g) =
      (e.symm.trans (b.trans a.symm)) from h.symm ▸ (e.symm.trans (b.trans a.symm)).bijective
  funext g
  obtain ⟨x, rfl⟩ := e.surjective g
  apply a.injective
  rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  change (derivedExtendScalarsAdj f).homEquiv _ _
    ((f.derivedExtendScalarsSingleHom j).app M ≫ (J).map x) =
      𝟙 _ ≫ (I).map ((extendRestrictScalarsAdj f).homEquiv M N x) ≫
        ((G).mapDerivedCategorySingleFunctor j).inv.app N
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Category.id_comp,
    derivedExtendScalarsAdj_unit_app_comp_derivedExtendScalarsSingleHom_app_assoc,
    Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (((G).mapDerivedCategorySingleFunctor j).inv.naturality x).symm

/-- If derived extension stays in degree `j`, the canonical comparison
with ordinary extension in that degree is an isomorphism. -/
theorem isIso_derivedExtendScalarsSingleHom_of_iso {N : ModuleCat.{u} B}
    (e : (D).obj ((I).obj M) ≅ (J).obj N) :
    IsIso ((f.derivedExtendScalarsSingleHom j).app M) := by
  obtain ⟨g, hg⟩ := (f.bijective_precomp_derivedExtendScalarsSingleHom M j N).surjective e.hom
  change (f.derivedExtendScalarsSingleHom j).app M ≫ g = e.hom at hg
  refine ⟨g ≫ e.inv, by rw [← Category.assoc, hg, Iso.hom_inv_id], ?_⟩
  apply (f.bijective_precomp_derivedExtendScalarsSingleHom M j ((P).obj M)).injective
  dsimp only
  rw [← Category.assoc, ← Category.assoc, hg, Iso.hom_inv_id, Category.id_comp, Category.comp_id]

end RingHom
