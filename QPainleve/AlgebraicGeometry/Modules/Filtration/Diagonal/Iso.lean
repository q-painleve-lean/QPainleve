/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Index
import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Iso

/-! # Invariance of the diagonal index under isomorphism -/

public section

open CategoryTheory CategoryTheory.Subobject

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M N : Y.Modules} {I : Type*} (a : M ≅ N)

namespace Filtration

variable [Fintype I] {P : I → ℤ → Subobject M} {Q : I → ℤ → Subobject N}
    {d : I → ℕ} {e : ℤ}

/-- The diagonal index is invariant under isomorphisms of filtered sheaves. -/
theorem hasDiagonalIndex_iff_of_iso (h : ∀ i n, mapIsoToOrderIso a (P i n) = Q i n) :
    HasDiagonalIndex P d e ↔ HasDiagonalIndex Q d e := by
  rw [hasDiagonalIndex_iff, hasDiagonalIndex_iff]
  exact exists_congr fun n ↦ exists_congr fun _ ↦
    and_congr_left fun _ ↦ hasDiagonalRank_iff_of_iso a fun i ↦ h i (-(n : ℤ))

/-- The order of taking two pullbacks has no effect on the index test
when the composites agree. -/
theorem hasDiagonalIndex_iff_of_commSq {S T Z : Scheme.{u}} {f : S ⟶ T}
    {g : S ⟶ Z} {p : T ⟶ Y} {q : Z ⟶ Y} (s : CommSq f g p q) :
    HasDiagonalIndex (fun i n ↦ pulled f (pulled p (P i n))) d e ↔
      HasDiagonalIndex (fun i n ↦ pulled g (pulled q (P i n))) d e :=
  hasDiagonalIndex_iff_of_iso _ fun i n ↦ pulled_commSq (P i n) s

/-- The identity pullback leaves the diagonal index unchanged. -/
@[simp] theorem hasDiagonalIndex_pulled_id :
    HasDiagonalIndex (fun i n ↦ pulled (𝟙 Y) (P i n)) d e ↔ HasDiagonalIndex P d e :=
  hasDiagonalIndex_iff_of_iso ((pullbackId Y).app M) fun i n ↦ pulled_id (P i n)

/-- Iterated base change gives the same index test as the composite. -/
@[simp] theorem hasDiagonalIndex_pulled_comp {S T : Scheme.{u}} (g : S ⟶ T) (f : T ⟶ Y) :
    HasDiagonalIndex (fun i n ↦ pulled g (pulled f (P i n))) d e ↔
      HasDiagonalIndex (fun i n ↦ pulled (g ≫ f) (P i n)) d e :=
  hasDiagonalIndex_iff_of_iso ((pullbackComp g f).app M) fun i n ↦ pulled_comp g f (P i n)

end Filtration

end AlgebraicGeometry.Scheme.Modules
