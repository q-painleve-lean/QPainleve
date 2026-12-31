/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Core
import TauCeti.CategoryTheory.Bicategory.Functor.Prelax
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-! # Reindexing fibrewise cores -/

public section

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

universe v u

variable {B C : Type*} [Bicategory B] [Bicategory C]
    [IsLocallyGroupoid B] [IsLocallyGroupoid C]

/-- Passing to the core in every fibre commutes with reindexing, including
the comparison isomorphisms for identities and composites. -/
theorem core_comp (P : B ⥤ᵖ C) (H : C ⥤ᵖ Cat.{v, u}) :
    (P.comp H).core = P.comp H.core := by
  refine Pseudofunctor.hext
    (PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun _ ↦ HEq.rfl)
    (fun X ↦ heq_of_eq (Iso.ext ?_)) (fun {a b c} f g ↦ heq_of_eq (Iso.ext ?_))
  · ext M
    apply Core.hom_ext
    rw [core_mapId_hom_app_iso_hom]
    exact (congrArg (fun z ↦ (H.map₂ (P.mapId X).hom).toNatTrans.app M.of ≫ z)
      (H.core_mapId_hom_app_iso_hom (P.obj X) M)).symm
  · ext M
    apply Core.hom_ext
    rw [core_mapComp_hom_app_iso_hom]
    exact (congrArg (fun z ↦ (H.map₂ (P.mapComp f g).hom).toNatTrans.app M.of ≫ z)
      (H.core_mapComp_hom_app_iso_hom (P.map f) (P.map g) M)).symm

end CategoryTheory.Pseudofunctor
