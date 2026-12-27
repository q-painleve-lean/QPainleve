/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LocalProperties.Fiber.Homology
public import QPainleve.RingTheory.Flat.FaithfullyFlat.Noncommutative
import QPainleve.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Scalar endomorphisms after arbitrary base change

For the stacked equations in §3.7 the identity gives a distinguished
solution. If every closed fibre has at most one independent solution,
the scalar solutions exhaust the kernel, including after non-flat scalar
extension. Purity of the structure map detects when a scalar solution is invertible.
-/

public section

open scoped TensorProduct
open Module LinearMap

namespace LinearMap

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup N] [Module R N] [Module.Flat R N]

/-- A fibrewise nonvanishing solution spans the kernel after arbitrary base change
when the kernels on all closed fibres have dimension at most one. -/
theorem ker_baseChange_eq_span_singleton_of_finrank_le_one {d : M →ₗ[R] N} {e : M}
    (he : d e = 0)
    (hne : ∀ (I : Ideal R) [I.IsMaximal], (1 : I.ResidueField) ⊗ₜ[R] e ≠ 0)
    (hd : ∀ (I : Ideal R) [I.IsMaximal],
      finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1)
    (S : Type*) [CommRing S] [Algebra R S] :
    ker (d.baseChange S) = Submodule.span S {(1 : S) ⊗ₜ[R] e} := by
  let f := toSpanSingleton R M e
  have hf : d.comp f = 0 := by rw [comp_toSpanSingleton, he, toSpanSingleton_zero]
  have h (I : Ideal R) [I.IsMaximal] : Subsingleton
      ((ker (d.baseChange I.ResidueField)).map (range (f.baseChange I.ResidueField)).mkQ) := by
    rw [Submodule.subsingleton_iff_eq_bot, Submodule.map_mkQ_eq_bot_iff,
      range_baseChange_toSpanSingleton]
    refine le_of_eq (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · rw [Submodule.span_singleton_le_iff_mem, mem_ker, baseChange_tmul, he,
        TensorProduct.tmul_zero]
    · rw [finrank_span_singleton (hne I)]
      exact hd I
  have hS := subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology h hf S
  rw [Submodule.subsingleton_iff_eq_bot, Submodule.map_mkQ_eq_bot_iff,
    range_baseChange_toSpanSingleton] at hS
  refine le_antisymm hS ?_
  rw [Submodule.span_singleton_le_iff_mem, mem_ker, baseChange_tmul, he, TensorProduct.tmul_zero]

variable {A : Type*} [Ring A] [Algebra R A]
  {d : M →ₗ[R] N} {e : M} (he : d e = 0)
  (hd : ∀ (I : Ideal R) [I.IsMaximal],
    finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1)
  {ev : M →ₗ[R] A} (hev : ev e = 1)
  {S : Type*} [CommRing S] [Algebra R S]

omit [Module.Finite R M] in
include hev in
private theorem baseChange_eval_smul (t : S) :
    ev.baseChange S (t • ((1 : S) ⊗ₜ[R] e)) = algebraMap S (S ⊗[R] A) t := by
  rw [map_smul, baseChange_tmul, hev, ← Algebra.TensorProduct.one_def,
    Algebra.algebraMap_eq_smul_one]

include he hd hev

/-- If a distinguished solution evaluates to the identity and the closed fibre
solution spaces have dimension at most one, the solutions after arbitrary scalar
extension are precisely the multiples of that solution, uniquely so. It suffices
that the structure map of the evaluation algebra is pure. -/
theorem baseChange_eq_zero_iff_existsUnique_smul_of_isPure
    (hp : (Algebra.linearMap R A).IsPure) (x : S ⊗[R] M) :
    d.baseChange S x = 0 ↔ ∃! c : S, x = c • ((1 : S) ⊗ₜ[R] e) := by
  rw [← mem_ker, ker_baseChange_eq_span_singleton_of_finrank_le_one he
    (fun I _ ↦ by
      intro hz
      have hh := congrArg (ev.baseChange I.ResidueField) hz
      rw [baseChange_tmul, hev, ← Algebra.TensorProduct.one_def, map_zero] at hh
      exact one_ne_zero ((hp.algebraMap_tensorProduct I.ResidueField).injective
        (by simpa only [Algebra.linearMap_apply, map_one, map_zero] using hh))) hd,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, hc.symm, fun y hy ↦ (hp.algebraMap_tensorProduct S).injective ?_⟩
    change algebraMap S (S ⊗[R] A) y = algebraMap S (S ⊗[R] A) c
    rw [← baseChange_eval_smul hev, ← baseChange_eval_smul hev, ← hy, hc]
  · rintro ⟨c, rfl, _⟩
    exact ⟨c, rfl⟩

/-- On every test algebra the solutions with invertible evaluation are precisely
the unique unit multiples of the distinguished solution. -/
theorem baseChange_eq_zero_and_isUnit_iff_existsUnique_units_smul_of_isPure
    (hp : (Algebra.linearMap R A).IsPure) (x : S ⊗[R] M) :
    d.baseChange S x = 0 ∧ IsUnit (ev.baseChange S x) ↔
      ∃! c : Sˣ, x = c.val • ((1 : S) ⊗ₜ[R] e) := by
  let := (hp.algebraMap_tensorProduct S).isLocalHom_algebraMap
  rw [baseChange_eq_zero_iff_existsUnique_smul_of_isPure he hd hev hp]
  constructor
  · rintro ⟨⟨c, rfl, huniq⟩, hx⟩
    rw [baseChange_eval_smul hev, isUnit_map_iff] at hx
    exact ⟨hx.unit, rfl, fun y hy ↦ Units.ext (huniq _ hy)⟩
  · rintro ⟨c, rfl, _⟩
    rw [baseChange_eval_smul hev, isUnit_map_iff]
    refine ⟨?_, c.isUnit⟩
    rw [← baseChange_eq_zero_iff_existsUnique_smul_of_isPure he hd hev hp]
    rw [map_smul, baseChange_tmul, he, TensorProduct.tmul_zero, smul_zero]

variable [Module.FaithfullyFlat R A]

/-- For a faithfully flat evaluation algebra, every solution is a unique
scalar multiple of the distinguished solution after arbitrary base change. -/
theorem baseChange_eq_zero_iff_existsUnique_smul (x : S ⊗[R] M) :
    d.baseChange S x = 0 ↔ ∃! c : S, x = c • ((1 : S) ⊗ₜ[R] e) := by
  exact baseChange_eq_zero_iff_existsUnique_smul_of_isPure he hd hev
    (Module.FaithfullyFlat.isPure_linearMap R A) x

/-- For a faithfully flat evaluation algebra, invertibly evaluated solutions
are unique unit multiples of the distinguished solution after arbitrary base change. -/
theorem baseChange_eq_zero_and_isUnit_iff_existsUnique_units_smul (x : S ⊗[R] M) :
    d.baseChange S x = 0 ∧ IsUnit (ev.baseChange S x) ↔
      ∃! c : Sˣ, x = c.val • ((1 : S) ⊗ₜ[R] e) := by
  exact baseChange_eq_zero_and_isUnit_iff_existsUnique_units_smul_of_isPure he hd hev
    (Module.FaithfullyFlat.isPure_linearMap R A) x

end LinearMap
