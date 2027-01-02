/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Step
public import QPainleve.Algebra.Module.Filtration.Orbit.Denominator
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic

/-!
# Localizing filtered modules away from finite positions

A denominator raising a filtration step identifies consecutive steps
after localization. For an exhaustive filtration every step then
localizes to the whole module. A separate nonzero shift at an endpoint
ensures the localization map itself is injective.
-/

public section

open Polynomial

namespace Submodule

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (S : Submonoid R) (f : M →ₗ[R] N)
  [IsLocalizedModule S f]

/-- Every step of an exhaustive decreasing filtration localizes to the
whole module if elements of the multiplicative set raise each step.
The denominator may depend on the vector. -/
theorem localized₀_eq_top_of_exhaustive {F : ℤ → Submodule R M}
    (ha : Antitone F) (hex : ⨆ n, F n = ⊤)
    (hs : ∀ n, ∀ x ∈ F n, ∃ s : S, s • x ∈ F (n + 1)) (l : ℤ) :
    (F l).localized₀ S f = ⊤ := by
  have hm : Monotone fun n ↦ (F n).localized₀ S f := by
    apply monotone_int_of_le_succ
    rintro n _ ⟨x, hx, t, rfl⟩
    obtain ⟨s, h⟩ := hs n x hx
    exact ⟨_, h, s * t, IsLocalizedModule.mk'_cancel_left f x s t⟩
  apply top_unique
  have he : ⨆ n, (F n).localized₀ S f = ⊤ := by
    rw [← localized₀_iSup, hex, localized₀_top]
  rw [← he]
  refine iSup_le fun n ↦ ?_
  rcases le_total n l with h | h
  · exact hm h
  · exact OrderHomClass.mono (localized₀FrameHom S f) (ha h)

/-- Finitely many simultaneous bounds still disappear after localization,
including the empty intersection. -/
theorem localized₀_iInf_eq_top_of_exhaustive [Finite ι] {P : ι → ℤ → Submodule R M}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : ∀ i n, ∀ x ∈ P i n, ∃ s : S, s • x ∈ P i (n + 1)) (l : ι → ℤ) :
    (⨅ i, P i (l i)).localized₀ S f = ⊤ := by
  let _ := Fintype.ofFinite ι
  change localized₀FrameHom S f _ = _
  rw [← Finset.inf_univ_eq_iInf, map_finset_inf, Finset.inf_univ_eq_iInf]
  exact top_unique (le_iInf fun i ↦
    (localized₀_eq_top_of_exhaustive S f (ha i) (hex i) (hs i) (l i)).ge)

end Submodule

namespace IsLocalizedModule

/-- Restricting a localization to finitely many exhaustive filtration bounds
preserves the localization when denominators can raise each step. -/
theorem of_iInf_of_exhaustive {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] [Finite ι] (S : Submonoid R)
    (f : M →ₗ[R] N) [IsLocalizedModule S f] {P : ι → ℤ → Submodule R M}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : ∀ i n, ∀ x ∈ P i n, ∃ s : S, s • x ∈ P i (n + 1)) (l : ι → ℤ) :
    IsLocalizedModule S (f.comp (⨅ i, P i (l i)).subtype) :=
  of_linearEquiv S ((⨅ i, P i (l i)).toLocalized₀ S f)
    (LinearEquiv.ofTop _ (Submodule.localized₀_iInf_eq_top_of_exhaustive S f ha hex hs l))

/-- For an invertible shift, simultaneous lower bounds on finitely many
exhaustive positive filtrations disappear upon inverting the parameter. -/
theorem iInf_of_positive_shift {A M ι : Type*}
    [CommSemiring A] [AddCommMonoid M] [Module A M] [Finite ι] {z : A}
    {P : ι → ℤ → Submodule A M}
    (hz : Function.Bijective fun x : M ↦ z • x)
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : ∀ i n, ∀ x ∈ P i n, z • x ∈ P i (n + 1)) (l : ι → ℤ) :
    IsLocalizedModule (Submonoid.powers z) (⨅ i, P i (l i)).subtype := by
  have := hz.isLocalizedModule_id_powers
  exact of_iInf_of_exhaustive (Submonoid.powers z) LinearMap.id ha hex
    (fun i n x hx ↦ ⟨⟨z, Submonoid.mem_powers _⟩, hs i n x hx⟩) l

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R[X] M]
  [IsScalarTower R R[X] M] [AddCommGroup N] [Module R[X] N]

/-- Inverting linear factors at arbitrary unit positions embeds the original
module whenever X shifts an exhaustive separated endpoint filtration by a
nonzero degree. -/
theorem injective_of_nonzero_shift {F : ℤ → Submodule R M} {b : ℤ}
    (hF : Antitone F) (hex : ⨆ n, F n = ⊤) (hsep : ⨅ n, F n = ⊥)
    (ht : ∀ n x, (X : R[X]) • x ∈ F (n + b) ↔ x ∈ F n) (hb : b ≠ 0)
    (S : Submonoid R[X])
    (hs : S ≤ Submonoid.closure (Set.range fun u : Rˣ ↦ X - C (u : R)))
    (f : M →ₗ[R[X]] N)
    [IsLocalizedModule S f] :
    Function.Injective f := by
  apply (injective_iff_isRegular S f).mpr
  rintro ⟨p, hp⟩
  change IsSMulRegular M p
  apply isSMulRegular_iff_mem_nonZeroSMulDivisors.mpr
  exact (hs.trans (Submonoid.closure_X_sub_C_le_nonZeroSMulDivisors_of_shift
    (fun _ n x ↦ (ht n x).mpr) (fun _ n x ↦ (ht n x).mp) hF hex hsep hb)) hp

/-- If X acts on each vertical grade by a scalar whose linear factor
is inverted, the restriction of the localization map to any finite
system of lower bounds is itself a localization at the same set. -/
theorem of_scalar_grades {ι : Type*} [Finite ι] {P : ι → ℤ → Submodule R[X] M}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    {c : ι → ℤ → R} (hc : ∀ i n, ∀ x ∈ P i n, (X : R[X]) • x - c i n • x ∈ P i (n + 1))
    (S : Submonoid R[X]) (hs : ∀ i n, X - C (c i n) ∈ S)
    (f : M →ₗ[R[X]] N) [IsLocalizedModule S f] (l : ι → ℤ) :
    IsLocalizedModule S (f.comp (⨅ i, P i (l i)).subtype) := by
  refine of_iInf_of_exhaustive S f ha hex ?_ l
  intro i n x hx
  refine ⟨⟨_, hs i n⟩, ?_⟩
  change (X - C (c i n)) • x ∈ _
  rw [sub_smul, ← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
  exact hc i n x hx

end IsLocalizedModule

open Submodule

namespace QPainleve

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}

private theorem X_smul_mem_positiveStep_succ (i : Pos) (n : ℤ)
    (x : M) (hx : x ∈ positiveStep ha hs i n) : z • x ∈ positiveStep ha hs i (n + 1) := by
  apply (mem_positiveStep ha hs).mpr
  apply ha i i.prop (add_le_add_right (show 1 ≤ b i by exact i.prop) n)
  exact (hs i i.prop n x).mpr ((mem_positiveStep ha hs).mp hx)

/-- Even if the coordinate is not regular, every cut spans the localization. -/
theorem localized₀_positiveStep_eq_top (i : Pos) (n : ℤ)
    (hex : ⨆ l, F i l = ⊤) {N : Type*} [AddCommMonoid N] [Module R[X] N]
    (f : M →ₗ[R[X]] N) [IsLocalizedModule (Submonoid.powers z) f] :
    (positiveStep ha hs i n).localized₀ (Submonoid.powers z) f = ⊤ :=
  Submodule.localized₀_eq_top_of_exhaustive _ f (antitone_positiveStep ha hs i)
    ((iSup_positiveStep_eq_top_iff ha hs i).mpr hex)
    (fun l x hx ↦ ⟨⟨z, Submonoid.mem_powers _⟩, X_smul_mem_positiveStep_succ ha hs i l x hx⟩) n

/-- A single exhaustive positive row localizes to the ambient module
at any cut, regardless of the number of other rows. -/
theorem isLocalizedModule_positiveStep (i : Pos) (n : ℤ)
    (hex : ⨆ l, F i l = ⊤) (hz : Function.Bijective fun x : M ↦ z • x) :
    IsLocalizedModule (Submonoid.powers z) (positiveStep ha hs i n).subtype := by
  have := hz.isLocalizedModule_id_powers
  exact IsLocalizedModule.of_linearEquiv (Submonoid.powers z)
    ((positiveStep ha hs i n).toLocalized₀ (Submonoid.powers z) LinearMap.id)
    (LinearEquiv.ofTop _ (localized₀_positiveStep_eq_top ha hs i n hex LinearMap.id))

/-- After inverting the variable the simultaneous positive lattice is the
whole ambient module. No finiteness of the individual steps is needed. -/
theorem isLocalizedModule_iInf_positiveStep [Finite Pos]
    (hz : Function.Bijective fun x : M ↦ z • x)
    (hex : ∀ i : Pos, ⨆ n, F i n = ⊤) (c : Pos → ℤ) :
    IsLocalizedModule (Submonoid.powers z) (⨅ i, positiveStep ha hs i (c i)).subtype := by
  apply IsLocalizedModule.iInf_of_positive_shift (P := positiveStep ha hs) hz _ _ _ c
  · exact antitone_positiveStep ha hs
  · exact fun i ↦ (iSup_positiveStep_eq_top_iff ha hs i).mpr (hex i)
  · exact X_smul_mem_positiveStep_succ ha hs

end QPainleve
