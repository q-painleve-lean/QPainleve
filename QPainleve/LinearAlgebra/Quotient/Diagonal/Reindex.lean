/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Induced
import QPainleve.LinearAlgebra.Pi.Index

/-! # The induced diagonal after omitting trivial rows -/

public section

open LinearMap Function

namespace Submodule

variable {ι J R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (P : J → Submodule R M) {v : ι → J} (hv : Injective v)
    (S : Submodule R M) (ht : ∀ j ∉ Set.range v, S ≤ P j)

local notation "A" => (fun j ↦ comap (Submodule.subtype S) (P j))
local notation "D" => LinearMap.pi fun j ↦ mkQ (A j)
local notation "E" => LinearMap.pi fun i ↦ mkQ (A (v i))

include hv ht

/-- Keeping the rows in the image of an injection does not change the
induced diagonal on any submodule contained in every omitted step. -/
theorem ker_eq_and_finite_cokernel_iff_and_diagonalIndex_of_injective :
    ker E = ker D ∧
    (Module.Finite R ((∀ i, S ⧸ A (v i)) ⧸ range E) ↔
      Module.Finite R ((∀ j, S ⧸ A j) ⧸ range D)) ∧
    diagonalIndex (P ∘ v) S = diagonalIndex P S := by
  rw [diagonalIndex_def, diagonalIndex_def]
  exact ker_eq_and_finite_cokernel_iff_and_index_pi_of_injective
    (fun j ↦ (A j).mkQ) hv (fun j hj ↦
      Quotient.subsingleton_iff.mpr (comap_subtype_eq_top.mpr (ht j hj)))

omit hv ht in
/-- If a submodule already satisfies every omitted condition, restricting
to the selected rows preserves the induced kernel as a submodule. -/
theorem ker_pi_mkQ_comap_subtype_eq
    (p : J → Prop) (h : ∀ j, ¬p j → S ≤ P j) :
    ker (LinearMap.pi fun j : Subtype p ↦ ((P j.val).comap S.subtype).mkQ) =
      ker (LinearMap.pi fun j ↦ ((P j).comap S.subtype).mkQ) :=
  (ker_eq_and_finite_cokernel_iff_and_diagonalIndex_of_injective P
    (v := @Subtype.val _ p) Subtype.val_injective S
    (fun j hj ↦ h j fun hp ↦ hj ⟨⟨j, hp⟩, rfl⟩)).1

end Submodule
