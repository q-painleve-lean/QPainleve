/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.QuantumTorus.Character
public import QPainleve.Algebra.QuantumTorus.Intertwiner.Basic
import QPainleve.Algebra.Group.Action.Pow
import TauCeti.Algebra.Module.Submodule.Pointwise

/-! # Equivariant rows in a positive basis -/

public section

open scoped Pointwise
open Module Module.Basis TauCeti
open LinearMap.GeneralLinearGroup

namespace QPainleve.IntegralTorus.IsRayEquivariant

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R W : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid W] [Module R W] {w : N} {P : ℤ → Submodule R W}
    {b : Basis (Fin 2) ℤ N} {hb : b.orientation = o}
    {B : Operators q (Module.End R W)}

/-- In a positive basis each ordered word translates the row by the degree
of its character. The unit in the normalized monomial drops out. -/
theorem ordered_smul (hP : IsRayEquivariant
    (B.lift.comp (coordinateEquiv o h q hb).toAlgHom) w P) (i j k : ℤ) :
    (toLinearEquiv B.X ^ i * toLinearEquiv B.F ^ j) • P k =
      P (k + (i * b.repr w 0 + j * b.repr w 1)) := by
  obtain ⟨χ, he⟩ := (characterCoordinates b).surjective (i, j)
  have ht := (isRayEquivariant_def _ _ _).mp hP χ k
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, coordinateEquiv_of,
    ← degree_characterCoordinates b w χ, he, degree_apply, ← B.characterAction_toLinearMap] at ht
  rw [← B.characterAction_smul]
  exact ht

/-- Pulling an ordered translate back along an intertwiner shifts the
cut by the corresponding multiple of its degree. -/
theorem comap_ordered_zpow_smul (hP : IsRayEquivariant
    (B.lift.comp (coordinateEquiv o h q hb).toAlgHom) w P)
    {M : Type*} [AddCommMonoid M] [Module R M] {A : Operators q (Module.End R M)}
    {f : W →ₗ[R] M} (hf : f ∈ B.intertwiners A) {L : Submodule R M} {k : ℤ}
    (he : L.comap f = P k) (i j n : ℤ) :
    ((toLinearEquiv A.X ^ i * toLinearEquiv A.F ^ j) ^ n • L).comap f =
      P (k + n * (i * b.repr w 0 + j * b.repr w 1)) := by
  obtain ⟨eF, ez⟩ := (B.mem_intertwiners_iff _ _).mp hf
  have ht := zpow_smul_eq_add_zsmul (hP.ordered_smul i j) n k
  rw [zsmul_eq_mul, Int.cast_id] at ht
  rw [← ht, ← he]
  have hx : ∀ x, f (toLinearEquiv B.X • x) = toLinearEquiv A.X • f x := ez
  have hy : ∀ x, f (toLinearEquiv B.F • x) = toLinearEquiv A.F • f x := eF
  ext x
  rw [Submodule.mem_comap, Submodule.mem_pointwise_smul_iff_inv_smul_mem,
    Submodule.mem_pointwise_smul_iff_inv_smul_mem, Submodule.mem_comap, ← zpow_neg,
    ← zpow_neg, apply_zpow_smul (MulAction.apply_ordered_smul hx hy i j)]

end QPainleve.IntegralTorus.IsRayEquivariant
