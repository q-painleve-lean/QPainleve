/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Induced
import QPainleve.LinearAlgebra.Quotient.Diagonal.Exact
import QPainleve.LinearAlgebra.Quotient.Diagonal.Reindex
import QPainleve.LinearAlgebra.Quotient.Diagonal.Residue.Reindex
import QPainleve.ToricQConnection.Filtration.Opposite.Jets

/-! # The diagonal index inside an invariant submodule

On each nonvertical row the principal parts of an invariant submodule
are represented on its vertical intersection. A smaller invariant
submodule with the same principal parts can lose index in two ways.
Neither vertical direction needs to occur in the original family.
-/

public section

open LinearMap Module Function Submodule Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hex : ∀ i, ⨆ j, P i j = ⊤)
    (hp : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hf : ∀ i, Module.Finite K ((P i 0).Subquotient (P i 1)))
    {u : N} {x : Dual ℤ N} (hu : x u = 0)
    (hx : ∀ i, v i ≠ u → v i ≠ -u → x (v i) ≠ 0)
    {D : Submodule K M} (hd : ∀ i, v i ≠ u → v i ≠ -u →
      D ∈ (a (of (ofAdd (if 0 < x (v i) then x else -x)))).invtSubmodule)

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "H" => (F u 0 ⊓ F (-u) 0) ⊓ D
local notation "A" => (fun i ↦ P i 0)
local notation "I" => {i : ι // ¬ (v i = u ∨ v i = -u)}
local notation "Q" => (fun i : I ↦ P (Subtype.val i) 0)

include ha he hex hp hf hu hx hd

variable [Finite ι] (hv : Injective v) {b : ι → ℤ}
    (hk : Module.Finite K (intersectionStep P b))

variable (hne : u ≠ -u) {S : Submodule K M} (hs : ∀ l, S ∈ (a l).invtSubmodule)
    (hle : S ⊓ (Function.extend v P (fun _ ↦ ⊤) u 0 ⊓
      Function.extend v P (fun _ ↦ ⊤) (-u) 0) ≤ D)
    (hr : ∀ i, v i ≠ u → v i ≠ -u → S.map (P i 0).mkQ = D.map (P i 0).mkQ)

local notation "C" => (fun i : I ↦ comap (Submodule.subtype (H)) (Q i))
local notation "G" => LinearMap.pi fun i : I ↦ mkQ (C i)
local notation "B" => comap (Submodule.subtype S) (F u 0) ⊔
  comap (Submodule.subtype S) (F (-u) 0)

include hv hk hne hs hle hr

/-- The nonvertical diagonal on the comparison lattice has finite defects.
The two finite corrections to its index measure the missing lattice
classes and the failure of the two induced steps to generate the source. -/
theorem finite_and_diagonalIndex_eq_sub_sub_of_opposite :
    FiniteDimensional K (ker G) ∧
    FiniteDimensional K ((∀ i : I, ↥(H) ⧸ C i) ⧸ range G) ∧
    FiniteDimensional K (↥(H) ⧸ S.comap (H).subtype) ∧ FiniteDimensional K (S ⧸ (B)) ∧
    diagonalIndex A S = diagonalIndex Q (H) - finrank K (↥(H) ⧸ S.comap (H).subtype) -
      finrank K (S ⧸ (B)) ∧
    (diagonalIndex A S = diagonalIndex Q (H) ↔
      (H) ≤ S ∧ S ⊓ F u 0 ⊔ S ⊓ F (-u) 0 = S) := by
  have h₀ : FiniteDimensional K (ker (filtrationDiagonal P 0)) := by
    have := hk
    have := isNoetherian_ker_filtrationDiagonal_of_rayEquivariant he ha
      (fun i ↦ by have := hf i; infer_instance) hp (b := b) (by infer_instance) 0
    infer_instance
  have h₁ := finite_cokernel_filtrationDiagonal_comap_of_rayEquivariant he hs ha hex
    (fun i ↦ by have := hf i; infer_instance) hv hp 0
  rw [filtrationDiagonal_def] at h₀ h₁
  have hP (i) : F (v i) 0 = P i 0 := congrFun (hv.extend_apply P (fun _ ↦ ⊤) i) 0
  have hker : FiniteDimensional K (ker G) := by
    rw [ker_pi_mkQ_comap_subtype_eq A (H) (fun i ↦ ¬(v i = u ∨ v i = -u)) ?_]
    · exact finiteDimensional_ker_pi_mkQ_comap A (H).injective_subtype
    intro i hi
    rw [← hP i]
    rcases not_not.mp hi with hi | hi
    · rw [hi]
      exact inf_le_left.trans inf_le_left
    · rw [hi]
      exact inf_le_left.trans inf_le_right
  refine ⟨hker, finite_and_diagonalIndex_eq_sub_sub_of_injective (fun j ↦ F j 0) hv A
    (funext hP) S (H) ?_ hne ?_ ?_⟩
  · intro j hj
    rw [Function.extend_apply' _ _ _ hj, Pi.top_apply]
    exact le_top
  · rw [← inf_assoc S _ D, inf_eq_left.mpr hle]
  · intro i hi hi'
    exact (hr i hi hi').trans
      (map_mkQ_eq_of_inf_opposite_le he (fun j _ ↦ ⟨ha j, hex j, hp j, hf j⟩)
        (he i) (ha i) hu (hx i hi hi') (hd i hi hi') (by rw [hex]; exact le_top)
        0 0 0 le_rfl inf_le_right)

end QPainleve.IntegralTorus
