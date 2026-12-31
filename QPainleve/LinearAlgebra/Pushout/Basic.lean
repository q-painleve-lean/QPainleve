/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Prod.Ker

/-!
# The pushout of two linear maps

The quotient of a pair of modules by the signed image of a third one
retains information that may be lost when both modules are mapped into a
common ambient module. Neither map out of the third module needs to be injective.
-/

public section

namespace LinearMap

variable {R A M N : Type*} [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : A →ₗ[R] M) (g : A →ₗ[R] N)

/-- The pushout identifying `f a` in the left module with `g a` in the right module. -/
abbrev Pushout := (M × N) ⧸ range (f.prod (-g))

namespace Pushout

local notation "D" => range (f.prod (-g))

/-- The canonical map from the left module. -/
def inl : M →ₗ[R] Pushout f g := (D).mkQ.comp (LinearMap.inl R M N)

/-- The canonical map from the right module. -/
def inr : N →ₗ[R] Pushout f g := (D).mkQ.comp (LinearMap.inr R M N)

theorem inl_add_inr (x : M) (y : N) :
    inl f g x + inr f g y = Submodule.Quotient.mk (x, y) := by
  simp [inl, inr, ← Submodule.Quotient.mk_add]

/-- To check a property on a pushout, it suffices to check sums from the two sides. -/
@[elab_as_elim] theorem induction_on {motive : Pushout f g → Prop} (z : Pushout f g)
    (h : ∀ x y, motive (inl f g x + inr f g y)) : motive z := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (D).mkQ_surjective z
  rw [Submodule.mkQ_apply, ← inl_add_inr]
  exact h x y

/-- Equality between representatives on different sides is witnessed by
one element in the common source. -/
theorem inl_eq_inr_iff (x : M) (y : N) :
    inl f g x = inr f g y ↔ ∃ a, f a = x ∧ g a = y := by
  change (Submodule.Quotient.mk (x, 0) : Pushout f g) = Submodule.Quotient.mk (0, y) ↔ _
  simp [Submodule.Quotient.eq, Prod.mk_sub_mk]

@[simp] theorem inl_apply_eq_inr (a : A) : inl f g (f a) = inr f g (g a) :=
  (inl_eq_inr_iff f g _ _).mpr ⟨a, rfl, rfl⟩

/-- The two canonical maps agree on the common source. -/
@[simp] theorem inl_comp_eq_inr_comp : (inl f g).comp f = (inr f g).comp g :=
  LinearMap.ext (inl_apply_eq_inr f g)

@[simp] theorem ker_inl : ker (inl f g) = (ker g).map f := by
  rw [inl, ker_comp, Submodule.ker_mkQ, comap_inl_range_prod, ker_neg]

@[simp] theorem ker_inr : ker (inr f g) = (ker f).map g := by
  ext y
  rw [mem_ker, eq_comm, ← map_zero (inl f g), inl_eq_inr_iff]
  simp only [Submodule.mem_map, mem_ker]

theorem injective_inl_iff : Function.Injective (inl f g) ↔ ker g ≤ ker f := by
  rw [← ker_eq_bot, ker_inl, ← le_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem injective_inr_iff : Function.Injective (inr f g) ↔ ker f ≤ ker g := by
  rw [← ker_eq_bot, ker_inr, ← le_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

/-- The two images overlap exactly along the image of the common source. -/
theorem range_inl_inf_range_inr_eq_range_inl_comp :
    range (inl f g) ⊓ range (inr f g) = range ((inl f g).comp f) := by
  refine le_antisymm ?_ (le_inf (range_comp_le_range _ _) ?_)
  · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨a, rfl, _⟩ := (inl_eq_inr_iff f g _ _).mp hy.symm
    exact mem_range_self _ a
  · rintro _ ⟨a, rfl⟩
    exact ⟨g a, (inl_apply_eq_inr f g a).symm⟩

theorem range_inl_inf_range_inr_eq_range_inr_comp :
    range (inl f g) ⊓ range (inr f g) = range ((inr f g).comp g) := by
  rw [range_inl_inf_range_inr_eq_range_inl_comp, inl_comp_eq_inr_comp]

theorem range_inl_sup_range_inr : range (inl f g) ⊔ range (inr f g) = ⊤ := by
  rw [← range_coprod, inl, inr, ← comp_coprod, coprod_inl_inr, comp_id]
  exact range_eq_top.mpr (D).mkQ_surjective

variable {B : Type*} [AddCommGroup B] [Module R B]

/-- A map out of the pushout is determined by its values on both sides. -/
@[ext high + 1] theorem hom_ext {u v : Pushout f g →ₗ[R] B}
    (hl : ∀ x, u (inl f g x) = v (inl f g x))
    (hr : ∀ y, u (inr f g y) = v (inr f g y)) : u = v := by
  apply Submodule.linearMap_qext
  exact LinearMap.prod_ext (LinearMap.ext hl) (LinearMap.ext hr)

variable (u : M →ₗ[R] B) (v : N →ₗ[R] B) (h : u.comp f = v.comp g)

/-- Extend two compatible maps to the pushout. -/
def lift : Pushout f g →ₗ[R] B :=
  (D).liftQ (u.coprod v) (by
    rw [range_le_ker_iff, coprod_comp_prod, comp_neg, h, add_neg_cancel])

@[simp] theorem lift_mk (z : M × N) :
    lift f g u v h (Submodule.Quotient.mk z) = u z.1 + v z.2 := by rfl

@[simp] theorem lift_inl (x : M) : lift f g u v h (inl f g x) = u x := by
  simp [inl]

@[simp] theorem lift_inr (y : N) : lift f g u v h (inr f g y) = v y := by
  simp [inr]

/-- Restricting the lift to the left module recovers the given map. -/
@[simp] theorem lift_comp_inl : (lift f g u v h).comp (inl f g) = u :=
  LinearMap.ext (lift_inl f g u v h)

/-- Restricting the lift to the right module recovers the given map. -/
@[simp] theorem lift_comp_inr : (lift f g u v h).comp (inr f g) = v :=
  LinearMap.ext (lift_inr f g u v h)

@[simp] theorem map_lift_range_inl :
    (range (inl f g)).map (lift f g u v h) = range u := by
  rw [← range_comp, lift_comp_inl]

@[simp] theorem map_lift_range_inr :
    (range (inr f g)).map (lift f g u v h) = range v := by
  rw [← range_comp, lift_comp_inr]

end Pushout

end LinearMap
