/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf

/-! # Closed sieves and descent along a cover -/

public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- If the represented presheaf is a sheaf, a sieve on its representing
object is closed precisely when its presheaf of arrows is a sheaf. -/
theorem isClosed_iff_isSheaf_functor {U : C} (S : Sieve U)
    (h : Presieve.IsSheaf J (yoneda.obj U)) :
    J.IsClosed S ↔ Presieve.IsSheaf J S.functor := by
  let R : Subfunctor (yoneda.obj U) :=
    { obj := fun T ↦ {f | S (Y := T.unop) f}
      map := fun {_ _} g _ hf ↦ S.downward_closed hf g.unop }
  change J.IsClosed S ↔ Presieve.IsSheaf J R.toFunctor
  rw [R.isSheaf_iff h]
  exact ⟨fun hs _ f hf ↦ hs f hf, fun hs T f hf ↦ hs (op T) f hf⟩

variable {J} {K : GrothendieckTopology C} {X : C} {S T U : Sieve X}

/-- Closed sieves which agree on a cover are equal. -/
theorem IsClosed.eq_of_pullback_eq (hS : J.IsClosed S) (hT : J.IsClosed T)
    (hU : U ∈ J X) (h : ∀ ⦃Y : C⦄ (f : Y ⟶ X), U f → S.pullback f = T.pullback f) :
    S = T := by
  let F := (Functor.closedSieves J).toFunctor
  have he : (⟨S, hS⟩ : F.obj (op X)) = ⟨T, hT⟩ := by
    refine ((classifier_isSheaf J).isSeparated U hU).ext fun Y f hf ↦ ?_
    exact Subtype.ext (h f hf)
  exact congrArg Subtype.val he

/-- Closedness for another topology can be tested on a cover for the topology
under which the sieve is already closed. The topologies need not be comparable. -/
theorem IsClosed.of_pullback (hS : J.IsClosed S)
    (hU : U ∈ J X) (h : ∀ ⦃Y : C⦄ (f : Y ⟶ X), U f → K.IsClosed (S.pullback f)) :
    K.IsClosed S := by
  intro Y f hf
  refine hS f (J.superset_covering ?_ (J.pullback_stable f hU))
  intro Z g hg
  change S (g ≫ f)
  rw [Sieve.mem_iff_pullback_eq_top, ← K.close_eq_self_of_isClosed (h (g ≫ f) hg),
    K.close_eq_top_iff_mem]
  exact K.arrow_stable f S hf g

end CategoryTheory.GrothendieckTopology
