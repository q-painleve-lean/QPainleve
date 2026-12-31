/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-! # Faithfulness and thin fibres -/

public section

namespace CategoryTheory.Functor

open Fiber

variable {C D : Type*} [Category* C] [Category* D] (p : C ⥤ D)

/-- A faithful functor has thin strict fibres. -/
theorem isThin_fiber [p.Faithful] (U : D) : Quiver.IsThin (Fiber p U) := by
  intro X Y
  refine ⟨fun f g ↦ Fiber.hom_ext (p.map_injective ?_)⟩
  have hf := IsHomLift.fac' p (𝟙 U) (fiberInclusion.map f)
  have hg := IsHomLift.fac' p (𝟙 U) (fiberInclusion.map g)
  exact hf.trans hg.symm

/-- For a prefibred category the vertical arrows detect faithfulness. -/
theorem faithful_iff_isThin_fiber [p.IsPreFibered] :
    p.Faithful ↔ ∀ U, Quiver.IsThin (Fiber p U) := by
  refine ⟨fun _ ↦ p.isThin_fiber, fun h ↦ ?_⟩
  refine ⟨fun {a b} f g e ↦ ?_⟩
  let ψ := IsPreFibered.pullbackMap (p := p) (a := b) rfl (p.map f)
  have : p.IsHomLift (p.map f) g := e.symm ▸ IsHomLift.map g
  let x : Fiber p (p.obj a) := Fiber.mk rfl
  let y : Fiber p (p.obj a) := Fiber.mk (IsPreFibered.pullbackObj_proj (p := p) rfl (p.map f))
  let f' := IsCartesian.map p (p.map f) ψ f
  let g' := IsCartesian.map p (p.map f) ψ g
  have he := (h (p.obj a) x y).elim
    ⟨f', IsCartesian.map_isHomLift p (p.map f) ψ f⟩
    ⟨g', IsCartesian.map_isHomLift p (p.map f) ψ g⟩
  exact (IsCartesian.fac p (p.map f) ψ f).symm.trans
    ((congrArg (fun z ↦ fiberInclusion.map z ≫ ψ) he).trans (IsCartesian.fac p (p.map f) ψ g))

end CategoryTheory.Functor
