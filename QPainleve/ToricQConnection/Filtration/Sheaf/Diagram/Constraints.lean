/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Pseudofunctor

/-! # Coherence isomorphisms for filtered base change

Express the constraints of the full subpseudofunctor in terms of the base change
functors on the fibres. This lets the kernel check the identification of functors
once, instead of unfolding the full subpseudofunctor at each use of a component.
-/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Diagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I D : Type*} [Fintype I]
    (E : Diagram A I D) (w : D → I → ℤ) (d : I → ℤ) (e : ℤ) {X Y Z : C}

local notation "B" => E.baseChange w d e

/-- The unit constraint identifies base change along an identity with the identity functor. -/
@[expose] def baseChangeId (X : C) : B (𝟙 X) ≅ 𝟭 (E.Fibre w d e X) :=
  Cat.Hom.toNatIso ((E.filtered w d e).mapId ⟨op X⟩)

/-- The composition constraint identifies base change along a composite with successive
base changes in reverse order. -/
@[expose] def baseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z) : B (f ≫ g) ≅ B g ⋙ B f :=
  Cat.Hom.toNatIso ((E.filtered w d e).mapComp g.op.toLoc f.op.toLoc)

end AlgebraicGeometry.Scheme.Modules.Filtration.Diagram
