/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Reduction across a commuting square

Suppose a map of linear equations discards variables and equations. If the
old differential identifies the discarded variables with the discarded equations,
then solutions and obstructions are unchanged. The solution comparison descends
through any compatible pair of submodules of equivalent representatives.
-/

public noncomputable section

open Function Submodule

namespace LinearMap

variable {R M N P Q : Type*} [Ring R]
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q]
    {d : M →ₗ[R] N} {d' : P →ₗ[R] Q} {q : M →ₗ[R] P} {p : N →ₗ[R] Q}
    (hs : d'.comp q = p.comp d)

include hs

/-- For a surjection on variables, exactness in the middle of the comparison cone
means exactly that the discarded variables solve every discarded equation. -/
theorem exact_prod_coprod_iff_surjOn_ker (hq : Surjective q) :
    Exact (q.prod d) (d'.coprod (-p)) ↔ Set.SurjOn d (ker q) (ker p) := by
  constructor
  · intro he y hy
    obtain ⟨x, hx⟩ := (he (0, y)).mp (by simp [mem_ker.mp hy])
    exact ⟨x, mem_ker.mpr (congrArg Prod.fst hx), congrArg Prod.snd hx⟩
  intro hd
  rintro ⟨u, y⟩
  simp only [coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hq u
    have hm : y - d x ∈ ker p := by
      rw [mem_ker, map_sub, ← hy, ← comp_apply, hs, comp_apply, sub_self]
    obtain ⟨z, hz, he⟩ := hd hm
    exact ⟨x + z, Prod.ext (by simp [mem_ker.mp hz]) (by simp [he])⟩
  rintro ⟨x, hx⟩
  rw [← Prod.mk.inj hx |>.1, ← Prod.mk.inj hx |>.2]
  exact DFunLike.congr_fun hs x

/-- Solutions project onto the solutions of the reduced equations. -/
theorem map_ker_eq_of_surjOn_ker (hq : Surjective q)
    (hd : Set.SurjOn d (ker q) (ker p)) : (ker d).map q = ker d' := by
  refine le_antisymm (map_le_iff_le_comap.mpr fun _ hx ↦ map_mem_ker_of_comp_eq q hs.symm hx) ?_
  intro y hy
  have he := (exact_prod_coprod_iff_surjOn_ker hs hq).mpr hd
  obtain ⟨x, hx⟩ := (he (y, 0)).mp (by simpa using hy)
  exact ⟨x, mem_ker.mpr (congrArg Prod.snd hx), congrArg Prod.fst hx⟩

omit hs in
/-- Nothing in the kernel of the first map changes if discarded variables
are detected by the second map. -/
theorem ker_comp_eq_of_injOn_ker {A : Type*} [AddCommGroup A]
    [Module R A] {f : A →ₗ[R] M} (hf : range f ≤ ker d)
    (hd : Set.InjOn d (ker q)) : ker (q.comp f) = ker f :=
  ker_comp_eq_ker_of_disjoint ((disjoint_ker_iff_injOn.mpr hd).symm.mono_left hf)

/-- Discarding an invertible part of a differential preserves the space of
cycles modulo any boundaries contained in the cycles. -/
def subquotientKerEquivOfBijOn (hq : Surjective q)
    (hd : Set.BijOn d (ker q) (ker p)) {B : Submodule R M} (hB : B ≤ ker d)
    {B' : Submodule R P} (hB' : B.map q = B') :
    (ker d).Subquotient B ≃ₗ[R] (ker d').Subquotient B' :=
  let hc := map_ker_eq_of_surjOn_ker hs hq hd.surjOn
  let hg := map_le_iff_le_comap.mp hc.le
  LinearEquiv.ofBijective (Submodule.Subquotient.map q hg (map_le_iff_le_comap.mp hB'.le)) <| by
    constructor
    · rw [Submodule.Subquotient.map_injective_iff, ← hB', comap_map_eq, inf_comm,
        sup_inf_assoc_of_le _ hB, (disjoint_ker_iff_injOn.mpr hd.injOn).eq_bot, sup_bot_eq]
    rw [Submodule.Subquotient.map_surjective_iff, hc]
    exact le_sup_left

@[simp] theorem subquotientKerEquivOfBijOn_mk (hq : Surjective q)
    (hd : Set.BijOn d (ker q) (ker p)) {B : Submodule R M} (hB : B ≤ ker d)
    {B' : Submodule R P} (hB' : B.map q = B') (x : ker d) :
    subquotientKerEquivOfBijOn hs hq hd hB hB' (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨q x.val, (map_ker_eq_of_surjOn_ker hs hq hd.surjOn).le
        ⟨x.val, x.property, rfl⟩⟩ : ker d') := by
  erw [subquotientKerEquivOfBijOn, LinearEquiv.ofBijective_apply, Submodule.Subquotient.map_mk]

/-- A lift of a solution represents the inverse class. -/
theorem subquotientKerEquivOfBijOn_symm_mk (hq : Surjective q)
    (hd : Set.BijOn d (ker q) (ker p)) {B : Submodule R M} (hB : B ≤ ker d)
    {B' : Submodule R P} (hB' : B.map q = B') {x : ker d} {y : ker d'}
    (hxy : q x.val = y.val) :
    (subquotientKerEquivOfBijOn hs hq hd hB hB').symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, subquotientKerEquivOfBijOn_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hxy.symm)

end LinearMap
