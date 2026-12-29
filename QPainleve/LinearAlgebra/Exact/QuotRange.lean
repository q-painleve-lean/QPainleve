/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
import TauCeti.Algebra.Exact.Basic

/-! # The cokernel and kernel at the two ends of an exact middle arrow -/

public noncomputable section

namespace Function.Exact

open LinearMap

variable {R A B C D : Type*} [Ring R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module R A] [Module R B] [Module R C] [Module R D]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D}
    (hfg : Function.Exact f g) (hgh : Function.Exact g h)

/-- The middle arrow in an exact four-term sequence identifies the
cokernel of the first map with the kernel of the last. -/
def quotRangeEquivKer : (B ⧸ range f) ≃ₗ[R] ker h :=
  let p := g.codRestrict (ker h) (fun x ↦ hgh.apply_apply_eq_zero x)
  have he : Function.Exact f p :=
    Function.Exact.codRestrict (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) hfg
      (ker h) (fun x ↦ hgh.apply_apply_eq_zero x)
  he.linearEquivOfSurjective (Function.Exact.surjective_codRestrict_ker
    (f := g.toAddMonoidHom) (g := h.toAddMonoidHom) hgh)

@[simp] theorem quotRangeEquivKer_mk (b : B) :
    (hfg.quotRangeEquivKer hgh (Submodule.Quotient.mk b) : C) = g b := by rfl

@[simp] theorem quotRangeEquivKer_symm_apply (b : B) :
    (hfg.quotRangeEquivKer hgh).symm ⟨g b, hgh.apply_apply_eq_zero b⟩ =
      Submodule.Quotient.mk b := by
  apply (hfg.quotRangeEquivKer hgh).injective
  ext
  simp

/-- Differences within a fibre are uniquely parametrized by the cokernel.
No choice of a lift for each point of the image is required. -/
theorem eq_iff_existsUnique_quotRange (x y : C) :
    h x = h y ↔ ∃! q, x = y + (hfg.quotRangeEquivKer hgh q : C) := by
  let e := hfg.quotRangeEquivKer hgh
  constructor
  · intro hxy
    let d : ker h := ⟨x - y, by simp [hxy]⟩
    refine ⟨e.symm d, ?_, fun q hq ↦ ?_⟩
    · change x = y + (e (e.symm d) : C)
      rw [e.apply_symm_apply]
      exact (eq_add_of_sub_eq' rfl)
    · apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext (sub_eq_of_eq_add' hq).symm
  · rintro ⟨q, rfl, _⟩
    rw [map_add, show h (hfg.quotRangeEquivKer hgh q) = 0 from
      (hfg.quotRangeEquivKer hgh q).property, add_zero]

end Function.Exact
