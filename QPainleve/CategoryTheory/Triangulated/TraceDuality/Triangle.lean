/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Linear.CompositionPairing
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Algebra.FiveLemma
import TauCeti.CategoryTheory.Triangulated.HomExact
public import QPainleve.LinearAlgebra.Exact.Semisimple

/-! # Extension of a trace pairing across distinguished triangles -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Linear

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  {k : Type*} [CommRing k] [Linear k C]
  {E : Type*} [AddCommGroup E] [Module k E] {P Q : C}
  (τ : (P ⟶ Q) →ₗ[k] E)

/-- Exactness of the `E`-valued dual on maps from `P` follows from semisimplicity.
If the trace computes the dual on the outside terms and their adjacent shifts,
it computes the dual on the middle term. -/
theorem bijective_compPairing_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C)
    [IsSemisimpleModule k (P ⟶ T.obj₂)] [IsSemisimpleModule k (P ⟶ T.obj₃)]
    [IsSemisimpleModule k (P ⟶ T.obj₁⟦(1 : ℤ)⟧)]
    (h₁ : Function.Bijective (compPairing τ T.obj₁))
    (h₃ : Function.Bijective (compPairing τ T.obj₃))
    (h₁' : Function.Surjective (compPairing τ (T.obj₁⟦(1 : ℤ)⟧)))
    (h₃' : Function.Injective (compPairing τ (T.obj₃⟦(-1 : ℤ)⟧))) :
    Function.Bijective (compPairing τ T.obj₂) := by
  let l {X Y : C} (f : X ⟶ Y) := (LinearMap.lcomp k E (rightComp k P f)).toAddMonoidHom
  let m (X : C) := (compPairing τ X).toAddMonoidHom
  have he {S : Triangle C} [IsSemisimpleModule k (P ⟶ S.obj₃)] (hS : S ∈ distTriang C) :
      Function.Exact (l S.mor₂) (l S.mor₁) :=
    Function.Exact.lcomp_of_isSemisimpleModule (T := k) E (f := rightComp k P S.mor₁)
      (g := rightComp k P S.mor₂)
      (Triangle.exact_rightComp hS P)
  have hc {X Y : C} (f : X ⟶ Y) :
      (m X).comp (Preadditive.leftComp Q f) = (l f).comp (m Y) :=
    AddMonoidHom.ext fun g ↦ compPairing_comp τ f g
  have : IsSemisimpleModule k (P ⟶ T.rotate.obj₃) :=
    inferInstanceAs (IsSemisimpleModule k (P ⟶ T.obj₁⟦(1 : ℤ)⟧))
  have : IsSemisimpleModule k (P ⟶ T.invRotate.obj₃) :=
    inferInstanceAs (IsSemisimpleModule k (P ⟶ T.obj₂))
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (Preadditive.leftComp Q T.mor₃) (Preadditive.leftComp Q T.mor₂)
    (Preadditive.leftComp Q T.mor₁) (Preadditive.leftComp Q T.invRotate.mor₁)
    (l T.mor₃) (l T.mor₂) (l T.mor₁) (l T.invRotate.mor₁)
    (m _) (m _) (m _) (m _) (m _)
    (hc _).symm (hc _).symm (hc _).symm (hc _).symm
    (Triangle.exact_leftComp (rot_of_distTriang T hT) Q) (Triangle.exact_leftComp hT Q)
    (Triangle.exact_leftComp (inv_rot_of_distTriang T hT) Q)
    (he (rot_of_distTriang T hT)) (he hT) (he (inv_rot_of_distTriang T hT))
    h₁' h₃ h₁ h₃'

end CategoryTheory.Linear
