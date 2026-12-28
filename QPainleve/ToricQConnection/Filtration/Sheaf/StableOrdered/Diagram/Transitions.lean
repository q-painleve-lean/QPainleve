/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Normalization
public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Transitions

/-!
# Pullback on the stable ordered groupoids

For both directions of the identity and composition comparisons, apply
the `labelled_fullsubcategory_mapId_hom` and `labelled_fullsubcategory_mapComp_hom`
lemmas and their inverse versions with `E.stableProperty w d`.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans
open CategoryTheory.Functor.LaxMonoidal

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S)) {I D : Type*} {X Y : C}

namespace OrderedDiagram

variable {A} [Fintype I] {n : I → ℕ} (E : OrderedDiagram A n D) (w : D → I → ℤ)
    (d : ∀ i, Fin (n i) → ℕ)
    [hA : ∀ {X Y : C} (f : X ⟶ Y), Epi (algebraAtMap A f).hom]

local notation "F" => E.StableFibre w d
local notation "P" => E.stable w d

/-- The transition functor on the stable fibres. -/
abbrev stableReindex (f : X ⟶ Y) : F Y ⥤ F X :=
  @StableOrdered.baseChange _ _ I D _ n _ (algebraAt A Y).mon _ (algebraAt A X).mon
    (S.map f) (algebraAtMap A f).hom (algebraAtMap A f).isMonHom_hom (hA f)
    _ _ _ _ w _ _ _ _ d (E.map_image f) (E.map_ray f)

/-- Stable reindexing is pullback of ordered diagrams with the index conditions retained. -/
@[simp] theorem stable_map_toFunctor (f : X ⟶ Y) :
    ((P).map f.op.toLoc).toFunctor = E.stableReindex w d f := by rfl

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
