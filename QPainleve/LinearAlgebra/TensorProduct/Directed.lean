/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.LinearAlgebra.TensorProduct.Directed
import Mathlib.RingTheory.TensorProduct.DirectLimitFG

/-!
# Tensoring inclusions and directed unions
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
  have he : ⨆ i, (P i).comap Q.subtype = ⊤ := by
    have hS : Q = ⨆ i ∈ (Set.univ : Set ι), P i := by simp [← hQ]
    subst hS
    simpa using biSup_comap_subtype_eq_top Set.univ P
  let U (i : ι) := (P i).comap Q.subtype
  have hu : Directed (· ≤ ·) U :=
    hd.mono_comp (· ≤ ·) (g := comap Q.subtype) (fun _ _ h ↦ comap_mono h)
  intro x y h
  obtain ⟨i, hi'⟩ := exists_subset_range_lTensor_subtype_of_directed U hu he {x, y} (by simp)
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := Set.pair_subset_iff.mp hi'
  subst x y
  let e := comapSubtypeEquivOfLe (show P i ≤ Q from hQ ▸ le_iSup P i)
  have hc : Q.subtype ∘ₗ (U i).subtype = (P i).subtype ∘ₗ e.toLinearMap := rfl
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (Q.subtype.lTensor A),
    ← lTensor_comp, hc, lTensor_comp] at h
  exact congrArg _ ((e.lTensor A).injective (hi i h))

/-- For a finitely generated submodule, tensor injectivity can be tested inside
each finitely generated intermediate submodule. A tensor equality involves
only a finite system of relations in the ambient module. -/
theorem injective_lTensor_subtype_of_fg {P : Submodule R M} (hp : P.FG)
    (hi : ∀ (Q : Submodule R M) (h : P ≤ Q), Q.FG →
      Function.Injective ((inclusion h).lTensor A)) :
    Function.Injective (P.subtype.lTensor A) := by
  intro x y heq
  have heq' := congrArg (TensorProduct.comm R A M) heq
  rw [← rTensor_comm, ← rTensor_comm] at heq'
  obtain ⟨Q, hPQ, hQ, hqq⟩ := TensorProduct.eq_of_fg_of_subtype_eq hp heq'
  apply hi Q hPQ hQ
  apply (TensorProduct.comm R A Q).injective
  rwa [← rTensor_comm, ← rTensor_comm]

end Submodule
