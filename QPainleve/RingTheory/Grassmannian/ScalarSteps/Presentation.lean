/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Block.Basic

/-! # Triangular presentation of a two-step interval -/

public section

open LinearMap Submodule
open scoped Module.Grassmannian

namespace Module.Grassmannian.HasScalarSteps

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {s : ℕ}
    {P : G(s, M; R)} {T : End R M} {a b : R} (hp : P.HasScalarSteps T a b)

include hp

/-- A complement determines the off-diagonal block by restriction of T−b. -/
def block (Q : Submodule R M) : Q →ₗ[R] P.toSubmodule :=
  ((T - b • 1) ∘ₗ Q.subtype).codRestrict P.toSubmodule fun x ↦
    (iff_range_ker.mp hp).1 (mem_range_self _ x.val)

@[simp] theorem block_apply (Q : Submodule R M) (x : Q) :
    (hp.block Q x).val = T x.val - b • x.val := by rfl

/-- In any splitting the two scalar conditions give a triangular chart
intertwining the entire action, including its nonsemisimple part. -/
theorem semiconj_blockTriangular {Q : Submodule R M} (hQ : IsCompl P.toSubmodule Q) :
    Function.Semiconj (prodEquivOfIsCompl P.toSubmodule Q hQ)
      (End.blockTriangular (a • (1 : End R P.toSubmodule)) (b • (1 : End R Q)) (hp.block Q))
      T := by
  rintro ⟨x, y⟩
  simp [map_add, (iff_apply.mp hp).1 x.val x.property, add_assoc]

end Module.Grassmannian.HasScalarSteps
