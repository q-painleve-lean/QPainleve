/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Pseudofunctor
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Normalization

/-!
# Independence of the presentation over a diagram
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits (imageSubobject)
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans
open CategoryTheory.Functor.LaxMonoidal

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    (A : Pseudofunctor.MonoidFamily (overDiagram S)) {I D : Type*}

namespace OrderedDiagram

variable {A} {n : I → ℕ} (E : OrderedDiagram A n D) (w : D → I → ℤ)
    (d : ∀ i, Fin (n i) → ℕ)

variable (E' : OrderedDiagram A n D)
    (hp : ∀ X m, imageSubobject (E'.j X m) = imageSubobject (E.j X m))
    (hbt : ∀ X i, ∃ u : Γ(S.obj X, ⊤)ˣ,
      E'.sectionMap X i = globalSectionsSmul _ ↑u ≫ E.sectionMap X i ∧
        ∀ r, E'.eigenvalue X i r = E.eigenvalue X i r * ↑u)

include hp hbt

/-- Equality as predicates on the same labelled modules at all vertices.
No comparison of transition scalars is required. -/
theorem property_eq_of_normalization :
    E'.property w d = E.property w d := by
  apply congrArg Pseudofunctor.ObjectProperty.mk
  funext X M
  exact propext (isOrdered_iff_of_normalization (hp X.as.unop) (hbt X.as.unop))

/-- The two normalizations give equal full subpseudofunctors, including
the identity and composition comparisons. -/
theorem ordered_eq_of_normalization :
    E'.ordered w d = E.ordered w d := by
  unfold ordered
  congr 1
  exact E.property_eq_of_normalization w d E' hp hbt

end OrderedDiagram

end AlgebraicGeometry.Scheme.Modules.Filtration
