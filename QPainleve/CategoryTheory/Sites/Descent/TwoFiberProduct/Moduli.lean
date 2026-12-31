/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Sites.Descent.Moduli
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

/-! # Isomorphism classes after base change to a thin stack -/

public section

open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u' v'

variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max u' v'}} (α : F ⟶ H) (β : G ⟶ H)

/-- Pulling a faithful map of stacks back to a thin stack gives a sheaf
of isomorphism classes. The parameter category may have inertia. -/
theorem isSheaf_moduliFunctor [F.IsStack J] [G.IsStack J] [H.IsPrestack J]
    [∀ a, Quiver.IsThin (F.obj a)] [∀ a, (β.app a).toFunctor.Faithful] :
    Presieve.IsSheaf J (twoFiberProduct α β).moduliFunctor :=
  (twoFiberProduct α β).isSheaf_moduliFunctor_of_isThin J

end TauCeti.Stack.twoFiberProduct
