/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Pseudofunctor

/-!
# Evaluation of reindexing at a morphism of the diagram
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans
open CategoryTheory.Functor.LaxMonoidal

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S)) {I D : Type*} {X Y : C}

namespace OrderedDiagram

variable {A} {n : I → ℕ} (E : OrderedDiagram A n D) (w : D → I → ℤ)
    (d : ∀ i, Fin (n i) → ℕ)

local notation "F" => E.Fibre w d

open RayDiagram

variable (f : X ⟶ Y)

@[simp] theorem reindex_ambient (M : F Y) :
    ((E.reindex w d f).obj M).obj.W.X = (pullback (S.map f)).obj M.obj.W.X := by rfl

@[simp] theorem reindex_flag (M : F Y) (i : I) (r : Fin (n i + 1)) :
    flag ((E.reindex w d f).obj M).obj i r = pulled (S.map f) (flag M.obj i r) := by
  let : IsMonHom (N := (pullback (S.map f)).obj (algebraAt A Y).X) (algebraAtMap A f).hom :=
    (algebraAtMap A f).isMonHom_hom
  exact Ordered.baseChange_flag (S.map f) (algebraAtMap A f).hom (E.map_image f) (E.map_ray f) M i r

@[simp] theorem reindex_filtration (M : F Y) (i : I) (r : ℤ) :
    filtration ((E.reindex w d f).obj M).obj i r =
      pulled (S.map f) (filtration M.obj i r) := by
  let : IsMonHom (N := (pullback (S.map f)).obj (algebraAt A Y).X) (algebraAtMap A f).hom :=
    (algebraAtMap A f).isMonHom_hom
  exact Ordered.baseChange_filtration (S.map f) (algebraAtMap A f).hom
    (E.map_image f) (E.map_ray f) M i r

@[simp] theorem reindex_map_hom {M N : F Y} (a : M ⟶ N) :
    ((E.reindex w d f).map a).hom.iso.hom.hom =
      (pullback (S.map f)).map a.hom.iso.hom.hom := by rfl

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
