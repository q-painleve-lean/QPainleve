/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.LinearAlgebra.TensorProduct.Directed

/-!
# Tensoring the inclusion of a directed union
-/

public section

open TensorProduct LinearMap

namespace Submodule

variable {R A M ι : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid M] [Module R M]

/-- Injectivity after tensoring the inclusions into a fixed ambient module
passes to a directed union. No flatness is needed. -/
theorem injective_lTensor_subtype_of_directed [Nonempty ι] {P : ι → Submodule R M}
    (hd : Directed (· ≤ ·) P) (hi : ∀ i, Function.Injective ((P i).subtype.lTensor A))
    {Q : Submodule R M} (hQ : ⨆ i, P i = Q) : Function.Injective (Q.subtype.lTensor A) := by
  let U (i : ι) := (P i).comap Q.subtype
  have hu : Directed (· ≤ ·) U :=
    hd.mono_comp (· ≤ ·) (g := comap Q.subtype) (fun _ _ h ↦ comap_mono h)
  have he : ⨆ i, U i = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨i, hi⟩ := (mem_iSup_of_directed _ hd).mp (hQ.symm ▸ x.property : x.val ∈ ⨆ i, P i)
    exact le_iSup U i (show x ∈ U i from hi)
  intro x y h
  obtain ⟨i, hi'⟩ := exists_subset_range_lTensor_subtype_of_directed U hu he {x, y} (by simp)
  obtain ⟨u, hu⟩ := hi' (show x ∈ ({x, y} : Set _) by simp)
  obtain ⟨v, hv⟩ := hi' (show y ∈ ({x, y} : Set _) by simp)
  subst x y
  let e := comapSubtypeEquivOfLe (show P i ≤ Q from hQ ▸ le_iSup P i)
  have hc : Q.subtype ∘ₗ (U i).subtype = (P i).subtype ∘ₗ e.toLinearMap := rfl
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (Q.subtype.lTensor A),
    ← lTensor_comp, hc, lTensor_comp] at h
  exact congrArg _ ((e.lTensor A).injective (hi i h))

end Submodule
