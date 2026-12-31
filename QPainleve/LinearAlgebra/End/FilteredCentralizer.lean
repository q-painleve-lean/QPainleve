/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.End.Preserving

/-! # The centralizer preserving a family of submodules -/

public section

open LinearMap Submodule

namespace Module.End

variable {R M ι Λ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Endomorphisms commuting with each operator in `A` and preserving
all the indicated submodules. -/
def filteredCentralizer (A : Λ → Module.End R M) (P : ι → Submodule R M) :
    Subalgebra R (Module.End R M) :=
  Subalgebra.centralizer R (Set.range A) ⊓ ⨅ i, (P i).endPreserving R

/-- The filtered centralizer is the intersection of the centralizer of the
operators with the subalgebras preserving each step. -/
theorem filteredCentralizer_def (A : Λ → Module.End R M) (P : ι → Submodule R M) :
    filteredCentralizer A P =
      Subalgebra.centralizer R (Set.range A) ⊓ ⨅ i, (P i).endPreserving R := (rfl)

variable {A : Λ → Module.End R M} {P : ι → Submodule R M}

@[simp] theorem mem_filteredCentralizer_iff {f : Module.End R M} :
    f ∈ filteredCentralizer A P ↔
      (∀ l, f ∘ₗ A l = A l ∘ₗ f) ∧ ∀ i, (P i).map f ≤ P i := by
  rw [filteredCentralizer, Algebra.mem_inf, Subalgebra.mem_centralizer_iff,
    Set.forall_mem_range, Algebra.mem_iInf]
  refine and_congr (forall_congr' fun l ↦ eq_comm) (forall_congr' fun i ↦ ?_)
  rw [mem_endPreserving, map_le_iff_le_comap]
  exact ⟨fun h _ ↦ h _, fun h _ hx ↦ h hx⟩

/-- Endomorphisms in the filtered centralizer preserve all the indicated steps. -/
theorem filteredCentralizer_le_endPreserving (i : ι) :
    filteredCentralizer A P ≤ (P i).endPreserving R :=
  inf_le_right.trans (iInf_le _ i)

/-- Any image of a prescribed step by one of the operators is preserved
by the filtered centralizer as well. -/
theorem filteredCentralizer_le_endPreserving_map (i : ι) (l : Λ) :
    filteredCentralizer A P ≤ ((P i).map (A l)).endPreserving R := by
  intro f h
  obtain ⟨hc, hm⟩ := mem_filteredCentralizer_iff.mp h
  rw [mem_endPreserving]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f x, hm i (mem_map_of_mem hx), (LinearMap.congr_fun (hc l) x).symm⟩

/-- An intertwiner is a unit of the filtered centralizer precisely if it is
bijective and carries each indicated submodule onto itself. -/
theorem isUnit_filteredCentralizer_iff (f : filteredCentralizer A P) :
    IsUnit f ↔ Function.Bijective f.val ∧ ∀ i, (P i).map f.val = P i := by
  have hf := mem_filteredCentralizer_iff.mp f.property
  constructor
  · intro hu
    refine ⟨(Module.End.isUnit_iff _).mp (hu.map (filteredCentralizer A P).val), fun i ↦ ?_⟩
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have hg' := (mem_filteredCentralizer_iff.mp g.property).2 i
    refine le_antisymm (hf.2 i) ?_
    have he : f.val ∘ₗ g.val = LinearMap.id := congrArg Subtype.val hg
    simpa only [← Submodule.map_comp, he, Submodule.map_id] using
      Submodule.map_mono (f := f.val) hg'
  · rintro ⟨hb, hp⟩
    let e := LinearEquiv.ofBijective f.val hb
    have hg : e.symm.toLinearMap ∈ filteredCentralizer A P := by
      rw [mem_filteredCentralizer_iff]
      refine ⟨fun l ↦ ?_, fun i ↦ ((map_symm_eq_iff e).mpr (hp i)).le⟩
      have h : Function.Semiconj e (A l) (A l) := LinearMap.congr_fun (hf.1 l)
      exact LinearMap.ext (h.inverse_left e.left_inv e.right_inv)
    exact ⟨⟨f, ⟨_, hg⟩, Subtype.ext (LinearMap.ext e.apply_symm_apply),
      Subtype.ext (LinearMap.ext e.symm_apply_apply)⟩, rfl⟩

/-- The filtered centralizer is the scalar subalgebra iff every
step-preserving intertwiner is a scalar multiple of the identity. -/
theorem filteredCentralizer_eq_bot_iff :
    filteredCentralizer A P = ⊥ ↔
      ∀ f : Module.End R M, (∀ l, f ∘ₗ A l = A l ∘ₗ f) →
        (∀ i, (P i).map f ≤ P i) → ∃ c : R, f = c • LinearMap.id := by
  rw [eq_bot_iff]
  constructor
  · intro h f hc hm
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp (h (mem_filteredCentralizer_iff.mpr ⟨hc, hm⟩))
    exact ⟨c, rfl⟩
  · intro h f hf
    obtain ⟨hc, hm⟩ := mem_filteredCentralizer_iff.mp hf
    obtain ⟨c, rfl⟩ := h f hc hm
    exact Algebra.mem_bot.mpr ⟨c, rfl⟩

end Module.End

open Module.End

/-- If the filtered centralizer of the source consists of scalars, an
injective intertwiner generates every intertwiner whose range and
step images are contained in the corresponding images under it.
Faithfulness ensures uniqueness of the coefficient. -/
theorem LinearMap.existsUnique_eq_smul_of_filteredCentralizer_eq_bot
    {R M N ι Λ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [FaithfulSMul R M]
    [AddCommMonoid N] [Module R N] {A : Λ → Module.End R M} {B : Λ → Module.End R N}
    {P : ι → Submodule R M}
    (f : M →ₗ[R] N) (hb : Function.Injective f)
    (hc : ∀ l, f ∘ₗ A l = B l ∘ₗ f)
    (hs : filteredCentralizer A P = ⊥)
    (g : M →ₗ[R] N) (hg : ∀ l, g ∘ₗ A l = B l ∘ₗ g)
    (hr : LinearMap.range g ≤ LinearMap.range f)
    (hu : ∀ i, (P i).map g ≤ (P i).map f) : ∃! c : R, g = c • f := by
  let u := g.codLift f hb (fun x ↦ hr (g.mem_range_self x))
  have heq : f ∘ₗ u = g := g.comp_codLift f hb _
  have hc' (l : Λ) : u ∘ₗ A l = A l ∘ₗ u := by
    apply (LinearMap.cancel_left hb).mp
    rw [← LinearMap.comp_assoc, heq, ← LinearMap.comp_assoc, hc,
      LinearMap.comp_assoc, heq, hg]
  have hm' (i : ι) : (P i).map u ≤ P i := by
    rw [← map_le_map_iff_of_injective hb, ← Submodule.map_comp, heq]
    exact hu i
  obtain ⟨c, h⟩ := filteredCentralizer_eq_bot_iff.mp hs u hc' hm'
  have hgf : g = c • f := by rw [← heq, h, comp_smul]; rfl
  refine ⟨c, hgf, fun d hd ↦ FaithfulSMul.eq_of_smul_eq_smul (α := M) fun x ↦ hb ?_⟩
  rw [map_smul, map_smul]
  exact LinearMap.congr_fun (hd.symm.trans hgf) x
