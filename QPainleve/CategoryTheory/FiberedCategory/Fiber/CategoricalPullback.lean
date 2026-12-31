/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Isofibration
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Fibers as categorical pullbacks

For an isofibration the strict fiber over an object is equivalent to the categorical
pullback along the functor selecting that object from a terminal category.
-/

public section

namespace CategoryTheory.Functor.Fiber

open Limits

variable {C D T : Type*} [Category* C] [Category* D] [Category* T]
  (P : C ⥤ D) (d : D) (t : T)

/-- Include the fiber over `d` in the categorical pullback along the constant functor at `d`,
using `t` as the first component. -/
-- The identification in the pullback must compute to the equality
-- defining the strict fibre when comparing cartesian lifts.
@[expose] def toCategoricalPullback :
    Fiber P d ⥤ CategoricalPullback ((Functor.const T).obj d) P :=
  CategoricalPullback.patchingFunctor (P := (Functor.const _).obj t) (Q := fiberInclusion)
    fiberInclusionCompIsoConst.symm

@[simp] theorem toCategoricalPullback_obj_fst (x : Fiber P d) :
    ((toCategoricalPullback P d t).obj x).fst = t := rfl

@[simp] theorem toCategoricalPullback_obj_snd (x : Fiber P d) :
    ((toCategoricalPullback P d t).obj x).snd = fiberInclusion.obj x := rfl

@[simp] theorem toCategoricalPullback_obj_iso (x : Fiber P d) :
    ((toCategoricalPullback P d t).obj x).iso = eqToIso x.property.symm := rfl

@[simp] theorem toCategoricalPullback_map_fst {x y : Fiber P d} (f : x ⟶ y) :
    ((toCategoricalPullback P d t).map f).fst = 𝟙 t := rfl

@[simp] theorem toCategoricalPullback_map_snd {x y : Fiber P d} (f : x ⟶ y) :
    ((toCategoricalPullback P d t).map f).snd = fiberInclusion.map f := rfl

instance : (toCategoricalPullback P d t).Faithful where
  map_injective h := hom_ext (congrArg CategoricalPullback.Hom.snd h)

instance [Subsingleton (t ⟶ t)] : (toCategoricalPullback P d t).Full where
  map_surjective {x y} f := by
    refine ⟨⟨f.snd, IsHomLift.of_commsq P (𝟙 d) f.snd x.property y.property f.w'⟩,
      CategoricalPullback.hom_ext ?_ rfl⟩
    exact Subsingleton.elim (α := t ⟶ t) _ _

/-- If every object of `T` is isomorphic to `t`, lifting the comparison isomorphism along `P`
exhibits every pullback object as an object of the fiber up to isomorphism. -/
theorem essSurj_toCategoricalPullback [P.IsIsofibration] (h : ∀ u : T, Nonempty (t ≅ u)) :
    (toCategoricalPullback P d t).EssSurj where
  mem_essImage x := by
    obtain ⟨y, e, he⟩ := IsIsofibration.exists_iso_lift' (p := P) x.iso
    refine ⟨mk (IsHomLift.domain_eq P x.iso.hom e.hom),
      ⟨CategoricalPullback.mkIso (h x.fst).some e ?_⟩⟩
    simpa using! IsHomLift.fac P x.iso.hom e.hom

instance [P.IsIsofibration] [Subsingleton T] [Quiver.IsThin T] :
    (toCategoricalPullback P d t).IsEquivalence where
  essSurj := essSurj_toCategoricalPullback P d t fun _ ↦ ⟨eqToIso (Subsingleton.elim _ _)⟩

end CategoryTheory.Functor.Fiber
