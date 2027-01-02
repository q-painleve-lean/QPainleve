/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Algebra.Basic
import TauCeti.Algebra.Module.Submodule.Pointwise

/-!
# Comparing pointwise translates after restriction of scalars
-/

public section

open scoped Pointwise

/-- Scaling both sets by the same unit power preserves the inclusion of images. -/
theorem LinearMap.image_zpow_smul_subset_iff {S M N : Type*} [Semiring S]
    [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module S N]
    {P : Set M} {Q : Set N} {f : M →ₗ[S] N} (z : Sˣ) (i j : ℤ) :
    f '' (z ^ i • P) ⊆ z ^ (i + j) • Q ↔ f '' P ⊆ z ^ j • Q := by
  rw [zpow_add, mul_smul, Set.image_smul_comm f (z ^ i) _
    (fun x ↦ by rw [Units.smul_def, Units.smul_def, map_smul]),
    Set.smul_set_subset_smul_set_iff]

namespace Submodule

/-- Approximation modulo a submodule propagates along powers of a
translation preserving the space of representatives. -/
theorem zpow_smul_le_sup_of_le_smul_sup {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {L P : Submodule R M} {g : G} (k : ℤ) (hp : g ^ k • P ≤ P) (h : L ≤ g • L ⊔ P) :
    g ^ k • L ≤ g ^ (k + 1) • L ⊔ P := by
  have he := smul_mono_right (g ^ k) h
  rw [smul_sup', ← mul_smul, ← zpow_add_one] at he
  exact he.trans (sup_le_sup_left hp _)

/-- If a submodule is generated modulo one translate by representatives
stable under the translation, they generate modulo any nonnegative power. -/
theorem le_sup_pow_smul_of_smul_le {R M G : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Monoid G] [DistribMulAction G M] [SMulCommClass G R M]
    {L P : Submodule R M} {g : G} (hp : g • P ≤ P) (h : L ≤ P ⊔ g • L) (n : ℕ) :
    L ≤ P ⊔ g ^ n • L := by
  refine Monotone.seq_le_seq (f := fun x : Submodule R M ↦ P ⊔ g • x)
    (x := fun _ ↦ L) (y := fun k ↦ P ⊔ g ^ k • L)
    (fun _ _ hle ↦ sup_le_sup_left (smul_mono_right g hle) _) n ?_ (fun _ _ ↦ h) ?_
  · simpa only [pow_zero, one_smul] using (le_sup_right : L ≤ P ⊔ L)
  · intro k _
    rw [smul_sup', ← mul_smul, ← pow_succ']
    exact sup_le le_sup_left (sup_le_sup_right hp _)

/-- Semilinear maps which differ pointwise by a unit have the same image.
The multiplier need not commute with the ground scalars. -/
theorem map_eq_of_apply_eq_smul {R S M N C : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
    {σ : R →+* S} [RingHomSurjective σ] (P : Submodule R M) {f g : M →ₛₗ[σ] N}
    [Monoid C] [MulAction C N] [SMul C S] [IsScalarTower C S N]
    {r : C} (hr : IsUnit r) (h : ∀ x, g x = r • f x) : P.map g = P.map f := by
  obtain ⟨u, rfl⟩ := hr
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [h]
    exact (P.map f).smul_of_tower_mem _ (mem_map_of_mem hx)
  · rintro _ ⟨x, hx, rfl⟩
    rw [← (P.map g).smul_mem_iff' u, Units.smul_def, ← h]
    exact mem_map_of_mem hx

variable {R S A M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R M] [Module S M] [SMul R S] [IsScalarTower R S M]

/-- Equivariant maps carry a translate to the corresponding translate of the
image, even when the source has additional scalars. -/
theorem smul_map_restrictScalars_of_forall {N α β : Type*} [AddCommMonoid N] [Module R N]
    [Monoid α] [Monoid β] [DistribMulAction α N] [DistribMulAction β M]
    [SMulCommClass α R N] [SMulCommClass β S M] (ι : M →ₗ[R] N)
    (x : α) (z : β) (h : ∀ m : M, x • ι m = ι (z • m)) (L : Submodule S M) :
    x • (L.restrictScalars R).map ι = ((z • L).restrictScalars R).map ι := by
  exact SetLike.coe_injective (Set.image_comm h)

/-- Pointwise actions agreeing on the ambient module give the same translate
before and after restriction of scalars. -/
theorem smul_restrictScalars_of_forall {α β : Type*} [Monoid α] [Monoid β]
    [DistribMulAction α M] [DistribMulAction β M] [SMulCommClass α R M]
    [SMulCommClass β S M] (g : α) (s : β) (h : ∀ x : M, g • x = s • x)
    (P : Submodule S M) :
    g • P.restrictScalars R = (s • P).restrictScalars R := by
  simpa only [Submodule.map_id] using
    smul_map_restrictScalars_of_forall (LinearMap.id : M →ₗ[R] M) g s h P

section Algebra

variable {K : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
    [Module K M] [Module A M] [IsScalarTower K A M]

/-- Scalar units embedded into an algebra fix every submodule over the scalar ring. -/
@[simp]
theorem units_map_algebraMap_smul (u : Kˣ) (N : Submodule K M) :
    Units.map (algebraMap K A : K →* A) u • N = N :=
  (units_smul_eq_smul_of_val_eq rfl N).trans (smul_eq_self_of_isUnit u.isUnit)

/-- Unit rescaling preserves all powers of a scalar action on a submodule. -/
@[simp] theorem units_smul_pow_smul (u : Kˣ) (y : A) (n : ℕ) (L : Submodule K M) :
    ((u : K) • y) ^ n • L = y ^ n • L := by
  rw [smul_pow, Algebra.smul_def, mul_smul]
  exact units_map_algebraMap_smul (A := A) (u ^ n) _

end Algebra

end Submodule
