/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Map

/-!
# Descending flags along a quotient map

The submodule correspondence acts pointwise on flags with fixed endpoints.
A square over a surjection preserves steps downstairs exactly when it
preserves the corresponding inverse images.
-/

public section

namespace LinearMap

open Submodule

section Flags

variable {R S P C : Type*} [Semiring R] [Semiring S] [AddCommGroup P] [Module R P]
  [AddCommGroup C] [Module S C] {σ : R →+* S} [RingHomSurjective σ]
  {π : P →ₛₗ[σ] C} (hπ : Function.Surjective π)
  (ι : Type*) [Preorder ι] [BoundedOrder ι]

/-- Pullback along a surjective semilinear map over a surjective scalar map
identifies descending flags from the whole target to zero with descending
flags from the whole source to the kernel. -/
def flagOrderIsoOfSurjective :
    {F : ι → Submodule S C // Antitone F ∧ F ⊥ = ⊤ ∧ F ⊤ = ⊥} ≃o
      {G : ι → Submodule R P // Antitone G ∧ G ⊥ = ⊤ ∧ G ⊤ = ker π} :=
  let e := π.submoduleComapOrderIsoOfSurjective hπ
  { toFun := fun F ↦ ⟨fun i ↦ (e (F.val i)).val, fun _ _ h ↦ e.monotone (F.property.1 h),
      by simp only [F.property.2.1, e.map_top]; rfl,
      by simp only [F.property.2.2, e.map_bot]; rfl⟩
    invFun := fun G ↦
      ⟨fun i ↦ e.symm ⟨G.val i, G.property.2.2.ge.trans (G.property.1 le_top)⟩,
        fun _ _ h ↦ e.symm.monotone (G.property.1 h),
        by rw [e.symm_apply_eq, e.map_top]; exact Subtype.ext G.property.2.1,
        by rw [e.symm_apply_eq, e.map_bot]; exact Subtype.ext G.property.2.2⟩
    left_inv := fun F ↦ Subtype.ext (funext fun i ↦ e.symm_apply_apply (F.val i))
    right_inv := fun G ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val
      (e.apply_symm_apply ⟨G.val i, G.property.2.2.ge.trans (G.property.1 le_top)⟩))
    map_rel_iff' := fun {F G} ↦ forall_congr' fun i ↦
      e.le_iff_le (x := F.val i) (y := G.val i) }

@[simp] theorem flagOrderIsoOfSurjective_apply
    (F : {F : ι → Submodule S C // Antitone F ∧ F ⊥ = ⊤ ∧ F ⊤ = ⊥}) (i : ι) :
    (flagOrderIsoOfSurjective hπ ι F).val i = (F.val i).comap π :=
  π.coe_submoduleComapOrderIsoOfSurjective hπ (F.val i)

@[simp] theorem flagOrderIsoOfSurjective_symm_apply
    (G : {G : ι → Submodule R P // Antitone G ∧ G ⊥ = ⊤ ∧ G ⊤ = ker π}) (i : ι) :
    ((flagOrderIsoOfSurjective hπ ι).symm G).val i = (G.val i).map π :=
  π.submoduleComapOrderIsoOfSurjective_symm_apply hπ
    ⟨G.val i, G.property.2.2.ge.trans (G.property.1 le_top)⟩

end Flags

end LinearMap

namespace Submodule

open LinearMap

variable {R P C : Type*} [Semiring R] [AddCommMonoid P] [Module R P]
  [AddCommMonoid C] [Module R C] {π : P →ₗ[R] C} (hπ : Function.Surjective π)

include hπ in
/-- In a commuting square, preservation of submodules of the targets is
equivalent to preservation of their inverse images if the source vertical
map is surjective. -/
theorem comap_le_comap_comap_iff {P' C' : Type*} [AddCommMonoid P'] [Module R P']
    [AddCommMonoid C'] [Module R C'] {π' : P' →ₗ[R] C'} {a : P →ₗ[R] P'} {b : C →ₗ[R] C'}
    (hsq : π' ∘ₗ a = b ∘ₗ π) {U : Submodule R C} {V : Submodule R C'} :
    U.comap π ≤ (V.comap π').comap a ↔ U ≤ V.comap b := by
  rw [← comap_comp, hsq, comap_comp, comap_le_comap_iff_of_surjective hπ]

/-- A map of two finite descending chains of submodules is the restriction
of a fixed ambient map at every vertex once it is so at the first one.
The steps may repeat and neither chain needs prescribed endpoints. -/
theorem subtype_comp_eq_of_comp_inclusion {R P Q : Type*} [Semiring R]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    {n : ℕ} {V : Fin (n + 1) → Submodule R P} {W : Fin (n + 1) → Submodule R Q}
    {a : P →ₗ[R] Q} {A : ∀ j, V j →ₗ[R] W j}
    {hV : ∀ i : Fin n, V i.succ ≤ V i.castSucc}
    {hW : ∀ i : Fin n, W i.succ ≤ W i.castSucc}
    (h₀ : (W 0).subtype ∘ₗ A 0 = a ∘ₗ (V 0).subtype)
    (hA : ∀ i : Fin n, inclusion (hW i) ∘ₗ A i.succ = A i.castSucc ∘ₗ inclusion (hV i))
    (j : Fin (n + 1)) : (W j).subtype ∘ₗ A j = a ∘ₗ (V j).subtype := by
  induction j using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    rw [← subtype_comp_inclusion _ _ (hW i), comp_assoc, hA, ← comp_assoc, ih,
      comp_assoc, subtype_comp_inclusion]

end Submodule
