/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! # The functor of solutions of linear equations on commutative algebras -/

public noncomputable section

open CategoryTheory

namespace LinearMap

universe t v w

variable {R N : Type*} {M : Type w} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (d : M →ₗ[R] N)

/-- Solutions with values in a test algebra. The coefficients are changed
before taking the kernel. A morphism acts on the coefficient factor alone.
The object type reduces to the actual kernel so its elements can be used
directly as solution tensors. -/
@[expose] def kerBaseChangeFunctor : CommAlgCat.{v} R ⥤ Type _ where
  obj S := ker (d.baseChange S)
  map {S T} f := ↾fun x ↦ ⟨f.hom.toLinearMap.rTensor M x.val, by
    rw [mem_ker, ← rTensor_baseChange, mem_ker.mp x.property, map_zero]⟩
  map_id S := by
    ext x
    change (LinearMap.id (R := R) (M := S)).rTensor M x.val = x.val
    rw [rTensor_id, id_apply]
  map_comp f g := by
    ext x
    change (g.hom.comp f.hom).toLinearMap.rTensor M x.val =
      g.hom.toLinearMap.rTensor M (f.hom.toLinearMap.rTensor M x.val)
    rw [AlgHom.comp_toLinearMap, rTensor_comp, comp_apply]

@[simp] theorem coe_kerBaseChangeFunctor_map {S T : CommAlgCat.{v} R}
    (f : S ⟶ T) (x : ker (d.baseChange S)) :
    (d.kerBaseChangeFunctor.map f x : ker (d.baseChange T)).val =
      f.hom.toLinearMap.rTensor M x.val := by rfl

/-- The solution functor after changing coefficients along a specified map.
This makes the two pullbacks to a tensor product independent of the default
algebra instance on the overlap. -/
abbrev kerBaseChangeFunctorAlong {T : Type v} [CommRing T] (f : R →+* T) :
    CommAlgCat.{t} T ⥤ Type (max t v w) :=
  letI := f.toAlgebra
  (d.baseChange T).kerBaseChangeFunctor

end LinearMap
