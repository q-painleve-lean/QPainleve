/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.Flag.Basic
public import QPainleve.LinearAlgebra.Submodule.ElementaryModification.Factorization

/-!
# Scalar factorizations along descending flags

For a quotient map `π : P →ₗ[L] C` the order isomorphism
`LinearMap.flagOrderIsoOfSurjective` sends a descending flag in `C`
to its inverse images between `P` and `ker π`. Here we use these inverse
images directly, so the statements also apply to any interval of a flag.

The inclusions of successive inverse images admit a unique family of
backward arrows precisely when each graded piece downstairs is killed by
the corresponding scalar. A map at the first vertex extends uniquely over
both sets of arrows if and only if the induced map preserves the flag.
Repeated equations and stationary steps are allowed.
-/

public section

open LinearMap Submodule

namespace Submodule.Flag

section Backward

variable {L P C : Type*} [CommRing L] [AddCommGroup P] [Module L P]
  [AddCommGroup C] [Module L C] {π : P →ₗ[L] C} (hπ : Function.Surjective π)
  {n : ℕ} {F : Fin (n + 1) → Submodule L C} (hF : Antitone F) (f : Fin n → L)

local notation "V" => (fun j ↦ comap π (F j))
local notation "X" => (fun i : Fin n ↦
  inclusion (comap_mono (f := π) (hF (Fin.castSucc_le_succ i))))

include hπ in
/-- Simultaneous factorization of all scalars, including the edge from the
kernel when the last step downstairs is zero. -/
theorem existsUnique_backward_iff :
    (∃! Y : ∀ i : Fin n, V i.castSucc →ₗ[L] V i.succ,
      ∀ i, X i ∘ₗ Y i = f i • LinearMap.id ∧ Y i ∘ₗ X i = f i • LinearMap.id) ↔
      ∀ i : Fin n, f i ∈ Module.annihilator L ((F i.castSucc).Subquotient (F i.succ)) := by
  have he (i : Fin n) := LinearMap.existsUnique_backward_comap_iff (f := f i) hπ
    (hF (Fin.castSucc_le_succ i))
  constructor
  · rintro ⟨Y, hY, -⟩ i
    refine (he i).mp ⟨Y i, hY i, fun y hy ↦ ?_⟩
    exact (cancel_left (inclusion_injective _)).mp (hy.1.trans (hY i).1.symm)
  · intro h
    choose Y hY hu using fun i ↦ (he i).mpr (h i)
    exact ⟨Y, hY, fun Z hZ ↦ funext fun i ↦ hu i (Z i) (hZ i)⟩

end Backward

section Morphism

variable {L P C : Type*} [CommSemiring L] [AddCommMonoid P] [Module L P]
  [AddCommMonoid C] [Module L C] {π : P →ₗ[L] C} (hπ : Function.Surjective π)
  {n : ℕ} {F : Fin (n + 1) → Submodule L C} (hF : Antitone F) (f : Fin n → L)

local notation "V" => (fun j ↦ comap π (F j))
local notation "X" => (fun i : Fin n ↦
  inclusion (comap_mono (f := π) (hF (Fin.castSucc_le_succ i))))

variable {P' C' : Type*} [AddCommMonoid P'] [Module L P'] [AddCommMonoid C'] [Module L C']
  {π' : P' →ₗ[L] C'} {G : Fin (n + 1) → Submodule L C'} (hG : Antitone G)
  {a : P →ₗ[L] P'} {b : C →ₗ[L] C'} (hsq : π' ∘ₗ a = b ∘ₗ π)

local notation "W" => (fun j ↦ comap π' (G j))
local notation "Z" => (fun i : Fin n ↦
  inclusion (comap_mono (f := π') (hG (Fin.castSucc_le_succ i))))

include hπ hsq in
/-- A square on the ambient modules extends to a unique morphism on all
vertices, compatible with both sets of arrows, exactly when the induced map
on the quotients preserves the flags. Only the source projection must be onto.
For given backward maps this criterion works over a commutative semiring. -/
theorem existsUnique_morphism_iff
    {Y : ∀ i : Fin n, V i.castSucc →ₗ[L] V i.succ}
    {Y' : ∀ i : Fin n, W i.castSucc →ₗ[L] W i.succ}
    (hY : ∀ i, X i ∘ₗ Y i = f i • LinearMap.id)
    (hY' : ∀ i, Z i ∘ₗ Y' i = f i • LinearMap.id) :
    (∃! A : ∀ j, V j →ₗ[L] W j,
      (W 0).subtype ∘ₗ A 0 = a ∘ₗ (V 0).subtype ∧
      (∀ i : Fin n, Z i ∘ₗ A i.succ = A i.castSucc ∘ₗ X i) ∧
      (∀ i : Fin n, A i.succ ∘ₗ Y i = Y' i ∘ₗ A i.castSucc)) ↔
      ∀ j, F j ≤ (G j).comap b := by
  constructor
  · rintro ⟨A, ⟨h₀, hA, -⟩, -⟩ j
    apply (comap_le_comap_comp_iff hπ hsq).mp
    intro x hx
    have e := DFunLike.congr_fun
      (subtype_comp_eq_of_comp_inclusion («V» := (V)) («W» := (W)) h₀ hA j) ⟨x, hx⟩
    change a x ∈ W j
    exact (show (A j ⟨x, hx⟩).val = a x from e) ▸ (A j ⟨x, hx⟩).property
  · intro h
    let A : ∀ j, V j →ₗ[L] W j := fun j ↦
      a.restrict fun _ hx ↦ (comap_le_comap_comp_iff hπ hsq).mpr (h j) hx
    have hA (i : Fin n) : Z i ∘ₗ A i.succ = A i.castSucc ∘ₗ X i := rfl
    refine ⟨A, ⟨rfl, hA, fun i ↦ LinearMap.backward_naturality
      (inclusion_injective _) (hY i) (hY' i) (hA i)⟩, ?_⟩
    rintro B ⟨h₀, hB, -⟩
    exact funext fun j ↦ (cancel_left (W j).injective_subtype).mp
      (subtype_comp_eq_of_comp_inclusion («V» := (V)) («W» := (W)) h₀ hB j)

end Morphism

end Submodule.Flag
