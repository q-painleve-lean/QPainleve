/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.EigenOrbit.FromOrbit
public import QPainleve.LinearAlgebra.End.LocallyFinite

/-! # Torsion and embedded orbits

The locally finite part of the coordinate action is its polynomial
torsion. On an orbit every vector belongs to this part, even though
the whole orbit need not be finite dimensional.
-/

public section

open Module Finsupp Submodule

namespace QPainleve.IntegralTorus.eigenOrbit

variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    {q a : Rˣ} {p : Operators q (Module.End R M)}

/-- Any map out of an orbit lands in the locally finite part for X. -/
theorem range_le_locallyFiniteSubmodule {f : (ℤ →₀ R) →ₗ[R] M}
    (hf : ∀ z, Function.Semiconj f ((eigenOrbit q a).lift z) (p.lift z)) :
    LinearMap.range f ≤ p.X.val.locallyFiniteSubmodule := by
  have he := ((Operators.semiconj_lift_iff _ _ _).mp hf).1
  rw [← Submodule.map_top, ← supported_univ, supported_eq_span_single, map_le_iff_le_comap, span_le]
  rintro _ ⟨i, _, rfl⟩
  apply End.mem_locallyFiniteSubmodule_of_apply_eq_smul (a := (↑(q ^ (-i) * a) : R))
  change p.X • f (single i 1) = _
  rw [← he, X_single, map_smul]

/-- Every vector in the orbit has a finite forward X-orbit span. -/
theorem locallyFiniteSubmodule_eq_top (q a : Rˣ) :
    (eigenOrbit q a).X.val.locallyFiniteSubmodule = ⊤ := by
  have h := range_le_locallyFiniteSubmodule (p := eigenOrbit q a) (a := a)
    (f := LinearMap.id) (fun _ _ ↦ rfl)
  rwa [LinearMap.range_id, top_le_iff] at h

/-- An orbit quotient has nonzero kernel if the source has any vector of
infinite X-orbit span. No finite generation of the source is needed. -/
theorem ker_ne_bot_of_not_locallyFinite {f : M →ₗ[R] (ℤ →₀ R)}
    (hf : ∀ z, Function.Semiconj f (p.lift z) ((eigenOrbit q a).lift z))
    (hne : p.X.val.locallyFiniteSubmodule ≠ ⊤) : LinearMap.ker f ≠ ⊥ := by
  intro hk
  apply hne
  have he := ((Operators.semiconj_lift_iff _ _ _).mp hf).1
  have h : (eigenOrbit q a).X.val.comp f = f.comp p.X.val :=
    LinearMap.ext fun x ↦ (he x).symm
  exact eq_top_iff'.mpr fun x ↦
    (f.map_mem_locallyFiniteSubmodule_iff (LinearMap.ker_eq_bot.mp hk) h x).mp
      (by rw [locallyFiniteSubmodule_eq_top]; exact mem_top)

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    {r : Kˣ} {s : Operators r (Module.End K V)}

/-- Nonzero polynomial torsion in an invariant subspace is equivalent to an
embedded orbit whose distinguished generator lies in that subspace. -/
theorem inf_locallyFiniteSubmodule_ne_bot_iff_exists_injective
    (hr : ¬ IsOfFinOrder r) {H : Submodule K V} (hH : Set.MapsTo s.X.val H H) :
    H ⊓ s.X.val.locallyFiniteSubmodule ≠ ⊥ ↔
      ∃ (b : Kˣ) (f : (ℤ →₀ K) →ₗ[K] V), Function.Injective f ∧
        (∀ z, Function.Semiconj f ((eigenOrbit r b).lift z) (s.lift z)) ∧ f (single 0 1) ∈ H := by
  constructor
  · intro hn
    obtain ⟨c, v, hv, he⟩ := (End.inf_locallyFiniteSubmodule_ne_bot_iff hH).mp hn
    have hc : c ≠ 0 := by
      intro hz
      have h : s.X • v = c • v := he.apply_eq_smul
      rw [hz, zero_smul] at h
      exact he.2 ((smul_eq_zero_iff_eq s.X).mp h)
    let b := Units.mk0 c hc
    have h : s.X • v = (b : K) • v := he.apply_eq_smul
    exact ⟨b, fromOrbit s v, injective_fromOrbit hr h he.2, semiconj_fromOrbit h, by simpa using hv⟩
  · rintro ⟨b, f, hf, he, hv⟩
    exact (Submodule.ne_bot_iff _).mpr ⟨f (single 0 1), ⟨hv,
      range_le_locallyFiniteSubmodule he (LinearMap.mem_range_self f _)⟩,
      by rw [← map_zero f]; exact hf.ne (by simp)⟩

end QPainleve.IntegralTorus.eigenOrbit
