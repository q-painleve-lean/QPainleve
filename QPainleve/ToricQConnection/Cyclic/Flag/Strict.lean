/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Translate
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Jet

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

/-- A single jet map tests inclusion at every degree for any chosen
source stage and any target submodule containing the first lattice translate. -/
theorem mapₛₗ_eq_zero_iff_forall_zpow_smul_le_comap
    (hbez : (m : ℤ) * u' + a * v' = 1) {D : Submodule S N} (hD : (T') • L' ≤ D)
    {σ : R →+* S} {f : M →ₛₗ[σ] N}
    (ez : ∀ x, f (z x) = z' (f x)) (eF : ∀ x, f (F x) = F' (f x))
    {b : ℤ} (hb : L ≤ ((T') ^ (-b) • L' : Submodule S N).comap f)
    (i : Fin (r + 1)) :
    Subquotient.mapₛₗ f ((h.flag.mem_Icc i).2.trans hb)
      (h.cyclic.zpow_smul_le_comap_of_pole h.relation hbez hD ez eF hb) = 0 ↔
      ∀ k : ℤ, (T) ^ k • C i ≤ ((T') ^ k • D : Submodule S N).comap f := by
  rw [Subquotient.mapₛₗ_eq_zero_iff]
  refine ⟨fun hi k ↦ ?_, fun he ↦ by simpa using he 0⟩
  have he := image_parameter_zpow_smul (z' := z') (F' := F') (f := f)
    h.relation h.cyclic.bezout (h.turn i) hbez ez eF k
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
      (h.cyclic.zpow_smul_le_comap_of_pole h.relation h'.cyclic.bezout
        (h'.flag.mem_Icc i).1 ez eF hb) = 0) ↔
      ∀ k : ℤ, ∀ i, span S (f '' ((T) ^ k • C i : Submodule R M)) = (T') ^ k • C' i := by
  rw [h.flag.forall_mapₛₗ_eq_zero_iff_span_image_eq h'.flag
    (fun i ↦ (h.flag.mem_Icc i).2.trans hb)
    (fun i ↦ h.cyclic.zpow_smul_le_comap_of_pole h.relation h'.cyclic.bezout
        (h'.flag.mem_Icc i).1 ez eF hb)
    hv hs hr]
  constructor
  · intro he k i
    rw [image_parameter_zpow_smul (z' := z') (F' := F') (f := f)
      h.relation h.cyclic.bezout (h.turn i) h'.cyclic.bezout ez eF, span_smul, he]
  · intro he i
    simpa using he 0 i

end QPainleve.ToricQConnection.HasCyclicFlag
