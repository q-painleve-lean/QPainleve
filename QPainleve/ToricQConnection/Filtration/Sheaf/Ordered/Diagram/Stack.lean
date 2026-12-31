/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Diagram.Stack
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Pseudofunctor
import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Descent

/-! # Flat descent for ordered filtrations in families -/

public noncomputable section

open CategoryTheory Bicategory Opposite
open MonoidalCategory CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Filtration

namespace OrderedDiagram

variable {B : Scheme.{max u v}}
    {A : Pseudofunctor.MonoidFamily (overDiagram (Over.forget B))}
    {I : Type v} {n : I → ℕ} {D : Type*}
    (E : OrderedDiagram A n D) (w : D → I → ℤ) (d : ∀ i, Fin (n i) → ℕ)

/-- For effective descent, the ray normalizations on the cover can differ
by arbitrary units, with no choice or cocycle condition on these units. -/
theorem ordered_isStack
    (ha : ∀ {X Y : Over B} (f : X ⟶ Y) [Flat f.left], IsIso (algebraAtMap A f).hom)
    (hu : ∀ {X Y : Over B} (f : X ⟶ Y) [Flat f.left] i, ∃ a : Γ((Over.forget B).obj X, ⊤)ˣ,
      E.sectionMap X i ≫ (algebraAtMap A f).hom =
        globalSectionsSmul _ ↑a ≫ ε (pullback ((Over.forget B).map f)) ≫
          (pullback ((Over.forget B).map f)).map (E.sectionMap Y i) ∧
      ∀ r, E.eigenvalue X i r = ((Over.forget B).map f).appTop (E.eigenvalue Y i r) * ↑a) :
    (E.ordered w d).IsStack (Scheme.fpqcTopology.over B) := by
  refine labelled_isStack.{u, v, 0} (E.property w d) ha
    (fun X M ↦ ((E.property_iff w d X M.obj).mp M.property).quasi)
    (fun X M ↦ ((E.property_iff w d X M.obj).mp M.property).quasi_label) ?_
  intro Y J T f hflat hf M hM h
  exact (@isOrdered_iff_forall_baseChange Y.left J (fun i ↦ (T i).left)
    (fun i ↦ (f i).left) hflat hf I D n (algebraAt A Y).X (algebraAt A Y).mon
    (fun i ↦ (algebraAt A (T i)).X) (fun i ↦ (algebraAt A (T i)).mon)
    (fun i ↦ (algebraAtMap A (f i)).hom) (fun i ↦ algebraAtMap_isMonHom A (f i))
    (E.L Y) (fun i ↦ E.L (T i)) (E.j Y) (fun i ↦ E.j (T i))
    (E.sectionMap Y) (fun i ↦ E.sectionMap (T i)) (E.eigenvalue Y) (fun i ↦ E.eigenvalue (T i))
    (fun i ↦ E.map_image (f i)) (fun i ↦ hu (f i)) w d M hM).mpr h

/-- A diagram over a slice may come by restriction from another site.
It suffices that its structural functor is the forgetful functor and that
each ray has at least one unit eigenvalue over every test scheme. -/
theorem ordered_isStack_of_isUnit {S : Over B ⥤ Scheme.{max u v}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} (E : OrderedDiagram A n D)
    (w : D → I → ℤ) (d : ∀ i, Fin (n i) → ℕ) (hS : S = Over.forget B)
    (ha : ∀ {X Y : Over B} (f : X ⟶ Y) [Flat f.left], IsIso (algebraAtMap A f).hom)
    (hu : ∀ (X : Over B) (i : I), ∃ r, IsUnit (E.eigenvalue X i r)) :
    (E.ordered w d).IsStack (Scheme.fpqcTopology.over B) := by
  subst S
  exact E.ordered_isStack w d ha fun {X _} f _ i ↦ E.map_ray_unit f i (hu X i)

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
