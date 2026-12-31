/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Translate
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Jet
import TauCeti.LinearAlgebra.Span.Basic

/-! # One pole bound tests every translate of a cyclic flag

An intertwiner of pole order at most `b` sends the lattice at depth
`b+1` into every target stage. This gives one map of finite jet spaces
per stage. For nonnegative pole bounds, `Cyclic.Flag.Jet` computes the
ranks of the source and target. Under a colength comparison, vanishing of
these maps detects equality of the spans at every integer degree, even
for different Bézout parameters.
-/

public section

open scoped Pointwise
open Submodule Module

namespace QPainleve.ToricQConnection.HasCyclicFlag

variable {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] {m r : ℕ} {a u v u' v' : ℤ}
    {p : Rˣ} {z F : M ≃ₗ[R] M} {t : Fin r → R} {d : Fin r → ℕ}
    {L : Submodule R M} {C : Fin (r + 1) → Submodule R M}
    {p' : Sˣ} {z' F' : N ≃ₗ[S] N} {t' : Fin r → S}
    {L' : Submodule S N} {C' : Fin (r + 1) → Submodule S N}
    (h : HasCyclicFlag p z F m a u v t d L C)

local notation "T" => z ^ u * F ^ v
local notation "T'" => z' ^ u' * F' ^ v'

include h

/-- A pole bound of order `b` automatically supplies the lower cutoff
for any target submodule containing the first translate of the lattice. -/
theorem zpow_smul_le_comap_of_pole
    (hbez : (m : ℤ) * u' + a * v' = 1) {D : Submodule S N} (hD : (T') • L' ≤ D)
    {σ : R →+* S} {f : M →ₛₗ[σ] N}
    (ez : ∀ x, f (z x) = z' (f x)) (eF : ∀ x, f (F x) = F' (f x))
    {b : ℤ} (hb : L ≤ ((T') ^ (-b) • L' : Submodule S N).comap f) :
    (T) ^ (b + 1) • L ≤ D.comap f := by
  have he := h.image_zpow_smul (z' := z') (F' := F') (f := f) ez eF hbez
    (b + 1) (Fin.last r)
  rw [h.flag.last] at he
  have hu : span S (f '' L) ≤ (T') ^ (-b) • L' := span_image_le_iff.mpr fun _ hx ↦ hb hx
  have hl := smul_mono_right ((T') ^ (b + 1)) hu
  rw [smul_span, ← he, ← mul_smul, ← zpow_add, show b + 1 + -b = 1 by omega, zpow_one] at hl
  exact fun x hx ↦ span_image_le_iff.mp (hl.trans hD) x hx

/-- A single jet map tests inclusion at every degree for any chosen
source stage and any target submodule containing the first lattice translate. -/
theorem mapₛₗ_eq_zero_iff_forall_zpow_smul_le_comap
    (hbez : (m : ℤ) * u' + a * v' = 1) {D : Submodule S N} (hD : (T') • L' ≤ D)
    {σ : R →+* S} {f : M →ₛₗ[σ] N}
    (ez : ∀ x, f (z x) = z' (f x)) (eF : ∀ x, f (F x) = F' (f x))
    {b : ℤ} (hb : L ≤ ((T') ^ (-b) • L' : Submodule S N).comap f)
    (i : Fin (r + 1)) :
    Subquotient.mapₛₗ f ((h.flag.mem_Icc i).2.trans hb)
      (h.zpow_smul_le_comap_of_pole hbez hD ez eF hb) = 0 ↔
      ∀ k : ℤ, (T) ^ k • C i ≤ ((T') ^ k • D : Submodule S N).comap f := by
  rw [Subquotient.mapₛₗ_eq_zero_iff]
  refine ⟨fun hi k ↦ ?_, fun he ↦ by simpa using he 0⟩
  have he := h.image_zpow_smul (z' := z') (F' := F') (f := f) ez eF hbez k i
  have hl : f '' (C i : Set M) ⊆ D := Set.image_subset_iff.mpr hi
  have hd : f '' ((T) ^ k • C i : Submodule R M) ⊆ ((T') ^ k • D : Submodule S N) := by
    rw [he, coe_pointwise_smul]
    exact Set.smul_set_mono hl
  exact Set.image_subset_iff.mp hd

/-- A single degree of finite jet tests detects equality of the full
periodic flags. The overmodules used for the colength comparison can
be chosen independently of the pole bound. -/
theorem forall_mapₛₗ_eq_zero_iff_span_image_zpow_smul_eq
    (h' : HasCyclicFlag p' z' F' m a u' v' t' d L' C')
    {σ : R →+* S} {f : M →ₛₗ[σ] N}
    (ez : ∀ x, f (z x) = z' (f x)) (eF : ∀ x, f (F x) = F' (f x))
    {b : ℤ} (hb : L ≤ ((T') ^ (-b) • L' : Submodule S N).comap f)
    {U : Submodule R M} {V : Submodule S N}
    [Module.Finite R (U.Subquotient L)] [Module.Flat R (U.Subquotient L)]
    [Module.Flat S (V.Subquotient L')]
    (hv : L' ≤ V) (hs : span S (f '' U) = V)
    (hr : ∀ (m : Ideal S) [m.IsMaximal],
      rankAtStalk (U.Subquotient L) (PrimeSpectrum.comap σ ⟨m, inferInstance⟩) ≤
        rankAtStalk (V.Subquotient L') ⟨m, inferInstance⟩) :
    (∀ i, Subquotient.mapₛₗ f ((h.flag.mem_Icc i).2.trans hb)
      (h.zpow_smul_le_comap_of_pole h'.cyclic.bezout (h'.flag.mem_Icc i).1 ez eF hb) = 0) ↔
      ∀ k : ℤ, ∀ i, span S (f '' ((T) ^ k • C i : Submodule R M)) = (T') ^ k • C' i := by
  rw [h.flag.forall_mapₛₗ_eq_zero_iff_span_image_eq h'.flag
    (fun i ↦ (h.flag.mem_Icc i).2.trans hb)
    (fun i ↦ h.zpow_smul_le_comap_of_pole h'.cyclic.bezout (h'.flag.mem_Icc i).1 ez eF hb)
    hv hs hr]
  constructor
  · intro he k i
    rw [h.image_zpow_smul (z' := z') (F' := F') (f := f) ez eF h'.cyclic.bezout, span_smul, he]
  · intro he i
    simpa using he 0 i

end QPainleve.ToricQConnection.HasCyclicFlag
