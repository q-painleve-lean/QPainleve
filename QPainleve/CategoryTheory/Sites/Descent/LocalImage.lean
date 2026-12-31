/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj

/-! # Isomorphisms and pullbacks of local-image sieves -/

public section

open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (η : F ⟶ G) {U V : C}

/-- Isomorphic objects lift over the same arrows. -/
theorem localImageSieve_eq_of_iso {x y : G.obj (.mk (op U))} (e : x ≅ y) :
    η.localImageSieve x = η.localImageSieve y := by
  ext T f
  rw [η.mem_localImageSieve_iff, η.mem_localImageSieve_iff]
  exact (η.app _).toFunctor.essImage.prop_iff_of_iso ((G.map f.op.toLoc).toFunctor.mapIso e)

/-- Pulling back an object pulls back its local-image sieve. -/
@[simp]
theorem localImageSieve_map (x : G.obj (.mk (op U))) (f : V ⟶ U) :
    η.localImageSieve ((G.map f.op.toLoc).toFunctor.obj x) =
      (η.localImageSieve x).pullback f := by
  ext T g
  change η.localImageSieve _ g ↔ η.localImageSieve x (g ≫ f)
  rw [η.mem_localImageSieve_iff, η.mem_localImageSieve_iff]
  exact (η.app _).toFunctor.essImage.prop_iff_of_iso
    ((Cat.Hom.toNatIso (G.mapComp f.op.toLoc g.op.toLoc)).app x).symm

end CategoryTheory.Pseudofunctor.StrongTrans
