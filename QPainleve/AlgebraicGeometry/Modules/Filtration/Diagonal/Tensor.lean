/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Tensor
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Tensor
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local

/-! # The global and local diagonal index under a line twist -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Subobject hiding pullback
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} (L : InvertibleSheaf Y) {M : Y.Modules}
    {I : Type*} [Fintype I] (P : I → ℤ → Subobject M) (d : I → ℕ) (e : ℤ)

namespace Filtration

/-- The same global cut and rank witness the index on either side of
a tensor twist. -/
theorem hasDiagonalIndex_tensor_line_iff :
    HasDiagonalIndex (fun i n ↦ imageSubobject ((tensorRight L.obj).map (P i n).arrow)) d e ↔
      HasDiagonalIndex P d e := by
  rw [hasDiagonalIndex_iff, hasDiagonalIndex_iff]
  exact exists_congr fun n ↦ exists_congr fun _ ↦
    and_congr_left' (hasDiagonalRank_tensor_line_iff L (fun i ↦ P i (-(n : ℤ))))

/-- Tensoring with a line preserves and reflects the index on arbitrary
bases. The comparison works separately on each affine test and needs
no common bound across all tests. -/
theorem hasLocalDiagonalIndex_tensor_line_iff :
    HasLocalDiagonalIndex (fun i n ↦ imageSubobject ((tensorRight L.obj).map (P i n).arrow)) d e ↔
      HasLocalDiagonalIndex P d e := by
  simp only [hasLocalDiagonalIndex_iff]
  refine forall_congr' fun T ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun f ↦ ?_
  exact (hasDiagonalIndex_iff_of_iso
      ((Functor.Monoidal.commTensorRight (pullback f) L.obj).symm.app M)
      (fun i n ↦ pulled_tensor_line L f (P i n))).trans
      (hasDiagonalIndex_tensor_line_iff ((InvertibleSheaf.pullback f).obj L)
        (fun i n ↦ pulled f (P i n)) d e)

end Filtration

end AlgebraicGeometry.Scheme.Modules
