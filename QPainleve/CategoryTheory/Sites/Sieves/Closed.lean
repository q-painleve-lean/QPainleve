/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf

/-! # Closed sieves on a representable sheaf -/

public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U : C}

/-- If the represented presheaf is a sheaf, a sieve on its representing
object is closed precisely when its presheaf of arrows is a sheaf. -/
theorem isClosed_iff_isSheaf_functor (S : Sieve U) (h : Presieve.IsSheaf J (yoneda.obj U)) :
    J.IsClosed S ↔ Presieve.IsSheaf J S.functor := by
  let R : Subfunctor (yoneda.obj U) :=
    { obj := fun T ↦ {f | S (Y := T.unop) f}
      map := fun {_ _} g _ hf ↦ S.downward_closed hf g.unop }
  change J.IsClosed S ↔ Presieve.IsSheaf J R.toFunctor
  rw [R.isSheaf_iff h]
  exact ⟨fun hs _ f hf ↦ hs f hf, fun hs T f hf ↦ hs (op T) f hf⟩

end CategoryTheory.GrothendieckTopology
