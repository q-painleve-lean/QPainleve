/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Map
import QPainleve.Algebra.Module.Submodule.Pointwise
import QPainleve.Algebra.Module.Submodule.Range

/-!
# Scalar flags on an interval and its inverse image

A map onto the interval modulo its lower endpoint transports the entire
flag. It suffices for the operators to commute modulo that endpoint on
representatives of the upper one.
-/

public section

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {T : Module.End R M} {U : Module.End R N} {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ}
    {A B : Submodule R M} {Q P : Submodule R N} (f : M →ₗ[R] N)

namespace Submodule

/-- Pull a flag back along a map that fills the upper endpoint modulo
the lower. The map can have a kernel. -/
theorem IsScalarFlag.comap {L : Fin (n + 1) → Submodule R N}
    (H : IsScalarFlag U c d Q P L) (hp : P ≤ Q ⊔ f.range)
    (he : ∀ x, f x ∈ P → U (f x) - f (T x) ∈ Q) :
    IsScalarFlag T c d (Q.comap f) (P.comap f) (fun j ↦ (L j).comap f) := by
  refine H.of_gradeEquiv (by rw [H.first]) (by rw [H.last])
    (fun _ _ h ↦ comap_mono (H.monotone h)) (fun i ↦ ?_) ?_
  · exact (Subquotient.comapEquivOfLeSup f (H.monotone (Fin.castSucc_le_succ i))
      ((H.mem_Icc i.succ).2.trans
        (hp.trans (sup_le_sup_right (H.mem_Icc i.castSucc).1 _)))).symm
  · intro i x hx
    rw [mem_comap, map_sub, map_smul]
    have h := (H.mem_Icc i.castSucc).1 (he x ((H.mem_Icc i.succ).2 hx))
    simpa only [sub_sub_sub_cancel_left] using (L i.castSucc).sub_mem (H.scalar i _ hx) h

/-- Send a flag forward by adjoining an invariant lower bound to every
image. Its preimage must be precisely the original lower endpoint. -/
theorem IsScalarFlag.sup_map {L : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d A B L) (hq : Q ≤ Q.comap U) (ha : Q.comap f = A)
    (he : ∀ x ∈ B, U (f x) - f (T x) ∈ Q) :
    IsScalarFlag U c d Q (Q ⊔ B.map f) (fun j ↦ Q ⊔ (L j).map f) := by
  have hm (j) : (Q ⊔ (L j).map f).comap f = L j := by
    rw [sup_comm, comap_map_sup_of_comap_le (ha.le.trans (H.mem_Icc j).1)]
  refine H.of_gradeEquiv (by rw [H.first, ← ha, sup_eq_left.mpr (map_comap_le ..)])
    (by rw [H.last]) (fun _ _ h ↦ sup_le_sup_left (map_mono (H.monotone h)) _) (fun i ↦ ?_) ?_
  · have e := Subquotient.comapEquivOfLeSup f
      (sup_le_sup_left (map_mono (H.monotone (Fin.castSucc_le_succ i))) Q)
      (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right LinearMap.map_le_range))
    rw [hm, hm] at e
    exact e
  · intro i _ hz
    obtain ⟨y, hy, _, ⟨x, hx, rfl⟩, rfl⟩ := mem_sup.mp hz
    rw [map_add, smul_add, add_sub_add_comm]
    have h := Q.add_mem (Q.sub_mem (hq hy) (Q.smul_mem (c i) hy)) (he x ((H.mem_Icc i.succ).2 hx))
    refine mem_sup.mpr ⟨_, h, _, mem_map_of_mem (H.scalar i x hx), ?_⟩
    rw [map_sub, map_smul, add_assoc, sub_add_sub_cancel]

end Submodule

namespace LinearMap

open Submodule

section

variable (h : A ≤ B) (ha : Q.comap f = A) (hb : Q ⊔ B.map f = P) (hq : Q ≤ Q.comap U)
    (he : ∀ x ∈ B, U (f x) - f (T x) ∈ Q) (c : Fin n → R) (d : Fin n → ℕ)

/-- Adjoining the target lower bound to the images and taking preimages
are inverse operations on flags. Neither endpoint has to be fixed pointwise. -/
def scalarFlagSupMapEquiv :
    {L // IsScalarFlag T c d A B L} ≃ {L // IsScalarFlag U c d Q P L} where
  toFun L := ⟨fun j ↦ Q ⊔ (L.val j).map f, hb ▸ L.property.sup_map f hq ha he⟩
  invFun G := ⟨fun j ↦ (G.val j).comap f, by
    have hm : P.comap f = B := by rw [← hb, sup_comm, comap_map_sup_of_comap_le (ha.le.trans h)]
    have hp : P ≤ Q ⊔ f.range := hb.ge.trans (sup_le_sup_left LinearMap.map_le_range _)
    rw [← ha, ← hm]
    exact G.property.comap f hp fun x hx ↦ he x (hm.le hx)⟩
  left_inv L := by
    apply Subtype.ext
    funext j
    change (Q ⊔ (L.val j).map f).comap f = _
    rw [sup_comm, comap_map_sup_of_comap_le (ha.le.trans (L.property.mem_Icc j).1)]
  right_inv G := by
    apply Subtype.ext
    funext j
    exact sup_map_comap_eq_of_le_sup_range f (G.property.mem_Icc j).1
      ((G.property.mem_Icc j).2.trans (hb.ge.trans (sup_le_sup_left LinearMap.map_le_range _)))

@[simp] theorem scalarFlagSupMapEquiv_apply (L : {L // IsScalarFlag T c d A B L}) (j) :
    (scalarFlagSupMapEquiv f h ha hb hq he c d L).val j = Q ⊔ (L.val j).map f := by rfl

@[simp] theorem scalarFlagSupMapEquiv_symm_apply (G : {G // IsScalarFlag U c d Q P G}) (j) :
    ((scalarFlagSupMapEquiv f h ha hb hq he c d).symm G).val j = (G.val j).comap f := by rfl

end

section

variable (h : Q ≤ P) (hp : P ≤ Q ⊔ f.range) (hq : Q ≤ Q.comap U)
    (he : ∀ x, f x ∈ P → U (f x) - f (T x) ∈ Q) (c : Fin n → R) (d : Fin n → ℕ)

/-- Pullback identifies the flags on a covered interval with those on
its preimage. Compatibility of the operators is only needed on this quotient. -/
def scalarFlagComapEquiv :
    {L // IsScalarFlag U c d Q P L} ≃ {L // IsScalarFlag T c d (Q.comap f) (P.comap f) L} :=
  (scalarFlagSupMapEquiv f (comap_mono h) rfl (sup_map_comap_eq_of_le_sup_range f h hp)
    hq he c d).symm

@[simp] theorem scalarFlagComapEquiv_apply (L : {L // IsScalarFlag U c d Q P L}) (j) :
    (scalarFlagComapEquiv f h hp hq he c d L).val j = (L.val j).comap f := by rfl

@[simp] theorem scalarFlagComapEquiv_symm_apply
    (L : {L // IsScalarFlag T c d (Q.comap f) (P.comap f) L}) (j) :
    ((scalarFlagComapEquiv f h hp hq he c d).symm L).val j = Q ⊔ (L.val j).map f := by rfl

end

section

open scoped Pointwise

variable {G : Type*} [Group G] [DistribMulAction G N] [SMulCommClass G R N]
    {g : G} (hd : P ≤ g • P ⊔ f.range) (hs : g • P ≤ P) (k : ℤ)
    (hr : g ^ k • f.range ≤ f.range) (hu : g ^ (k + 1) • P ≤ (g ^ (k + 1) • P).comap U)
    (he : ∀ x, f x ∈ g ^ k • P → U (f x) - f (T x) ∈ g ^ (k + 1) • P)
    (c : Fin n → R) (d : Fin n → ℕ)

/-- Pull back a flag on any translated interval. It suffices to fill the
first interval modulo its lower bound and preserve the range at degree k. -/
def scalarFlagComapZPowEquiv :
    {C // IsScalarFlag U c d (g ^ (k + 1) • P) (g ^ k • P) C} ≃
      {C // IsScalarFlag T c d ((g ^ (k + 1) • P).comap f) ((g ^ k • P).comap f) C} :=
  scalarFlagComapEquiv f (by rw [zpow_add_one, mul_smul]; exact smul_mono_right _ hs)
    (zpow_smul_le_sup_of_le_smul_sup k hr hd) hu he c d

@[simp] theorem scalarFlagComapZPowEquiv_apply
    (C : {C // IsScalarFlag U c d (g ^ (k + 1) • P) (g ^ k • P) C}) (j) :
    (scalarFlagComapZPowEquiv f hd hs k hr hu he c d C).val j = (C.val j).comap f := by rfl

@[simp] theorem scalarFlagComapZPowEquiv_symm_apply
    (C : {C // IsScalarFlag T c d ((g ^ (k + 1) • P).comap f) ((g ^ k • P).comap f) C}) (j) :
    ((scalarFlagComapZPowEquiv f hd hs k hr hu he c d).symm C).val j =
      g ^ (k + 1) • P ⊔ (C.val j).map f := by rfl

end

end LinearMap
