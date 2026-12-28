/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Flat.Pullback
import QPainleve.AlgebraicGeometry.Modules.Flat.Extensions
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Rank
import QPainleve.CategoryTheory.Subobject.Diagonal.Exact

/-! # Universal injectivity at an epic diagonal -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules}

variable {I : Type*} [Finite I]

/-- At an epic cut, flatness of the principal parts makes the intersection a
universal subobject of the ambient sheaf. -/
theorem mono_pullback_iInf_of_epi (U : I → Subobject M) [Epi (quotientDiagonal U)]
    (hf : ∀ i, IsFlatOver (cokernel (U i).arrow) (𝟙 Y)) (g : T ⟶ Y) :
    Mono ((pullback g).map (⨅ i, U i : Subobject M).arrow) := by
  rw [← kernelSubobject_quotientDiagonal]
  exact mono_pullback_kernelSubobject_of_flat _ g fun x ↦
    isFlatOver_id_iff.mp ((flatOver _).prop_product hf) (g x)

/-- The diagonal at a given cut stays epic with the same kernel rank after any
base change when its individual principal parts are flat. -/
theorem HasDiagonalRank.baseChange_of_isFlatOver {U : I → Subobject M} {r : ℕ}
    (h : HasDiagonalRank U r) (g : T ⟶ Y)
    (hf : ∀ i, IsFlatOver (cokernel (U i).arrow) (𝟙 Y)) :
    HasDiagonalRank (fun i ↦ pulled g (U i)) r := by
  have := h.epi
  exact h.baseChange g (mono_pullback_iInf_of_epi U hf g)

end AlgebraicGeometry.Scheme.Modules
