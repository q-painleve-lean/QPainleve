/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Sites.Descent.LocalImage.Closed
public import TauCeti.CategoryTheory.Sites.Descent.LocalImage

/-! # Local images and descent after arbitrary 2-base change -/

public section

open CategoryTheory Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe v' u' v u

namespace TauCeti.Stack.twoFiberProduct

variable {C : Type u} [Category.{v} C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max v' u'}} (α : F ⟶ H) (β : G ⟶ H)
    (J : GrothendieckTopology C)

/-- Locality of membership in the essential image survives arbitrary
base change. No descent property of the ambient family is required. -/
theorem isLocal_essImageObjectProperty_fst (h : β.essImageObjectProperty.IsLocal J) :
    (fst α β).essImageObjectProperty.IsLocal J := by
  rw [(fst α β).isLocal_essImage_iff_isClosed_localImageSieve]
  intro U x
  rw [localImageSieve_fst]
  exact (β.isLocal_essImage_iff_isClosed_localImageSieve J).mp h _

/-- Locality of the first map gives locality of the second projection. -/
theorem isLocal_essImageObjectProperty_snd (h : α.essImageObjectProperty.IsLocal J) :
    (snd α β).essImageObjectProperty.IsLocal J := by
  rw [(snd α β).isLocal_essImage_iff_isClosed_localImageSieve]
  intro U x
  rw [localImageSieve_snd]
  exact (α.isLocal_essImage_iff_isClosed_localImageSieve J).mp h _

/-- Pulling a fully faithful family with local image back to a stack
gives a stack, even if the common target is not a prestack. -/
theorem isStack_of_isLocal_essImage_right [F.IsStack J]
    [∀ i, (β.app i).toFunctor.Full] [∀ i, (β.app i).toFunctor.Faithful]
    (h : β.essImageObjectProperty.IsLocal J) :
    (twoFiberProduct α β).IsStack J :=
  (fst α β).isStack_of_isLocal_essImage J (fun _ ↦ .ofFullyFaithful _)
    (isLocal_essImageObjectProperty_fst α β J h)

/-- Pulling the first fully faithful family with local image back to
the stack on the right gives a stack. -/
theorem isStack_of_isLocal_essImage_left [G.IsStack J]
    [∀ i, (α.app i).toFunctor.Full] [∀ i, (α.app i).toFunctor.Faithful]
    (h : α.essImageObjectProperty.IsLocal J) :
    (twoFiberProduct α β).IsStack J :=
  (snd α β).isStack_of_isLocal_essImage J (fun _ ↦ .ofFullyFaithful _)
    (isLocal_essImageObjectProperty_snd α β J h)

end TauCeti.Stack.twoFiberProduct
