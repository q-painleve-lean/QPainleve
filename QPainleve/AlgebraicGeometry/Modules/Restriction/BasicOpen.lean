/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic

/-! # Restriction of quasi-coherent modules to principal opens -/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]

/-- Restriction to a principal open inside a quasi-compact open is injective
exactly when the defining function acts regularly on sections. -/
theorem injective_map_basicOpen_iff_isSMulRegular {U : X.Opens} (hU : IsCompact (U : Set X))
    (r : Γ(X, U)) {V : X.Opens} (h : V ≤ U) (hV : V = X.basicOpen r) :
    Function.Injective (M.presheaf.map (homOfLE h).op) ↔ IsSMulRegular Γ(M, U) r := by
  subst V
  constructor
  · intro hi x y he
    apply hi
    have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r) :=
      X.toRingedSpace.isUnit_res_basicOpen r
    apply hu.smul_left_cancel.mp
    change r • x = r • y at he
    rw [← M.map_smul, ← M.map_smul, he]
  · intro hr
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := M.exists_pow_smul_eq_zero_of_isCompact hU r x
      (by rw [basicOpenRestrict_apply]; exact hx)
    exact (hr.pow n) (hn.trans (smul_zero _).symm)

/-- On a quasi-compact quasi-separated open, restriction to a principal open is an
isomorphism if the defining function acts bijectively on sections. -/
theorem isIso_map_basicOpen_of_bijective_smul {U : X.Opens}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X))
    (r : Γ(X, U)) (hr : Function.Bijective fun x : Γ(M, U) ↦ r • x)
    {V : X.Opens} (h : V ≤ U) (hV : V = X.basicOpen r) :
    IsIso (M.presheaf.map (homOfLE h).op) := by
  subst V
  have := hr.isLocalizedModule_id_powers
  have := M.isLocalizedModule_basicOpenRestrict_of_qcqs hU hU' r
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  convert (IsLocalizedModule.bijective_iff_forall_isUnit (Submonoid.powers r)
    (M.basicOpenRestrict r)).mpr
      (IsLocalizedModule.map_units (LinearMap.id : Γ(M, U) →ₗ[Γ(X, U)] Γ(M, U))) using 1
  funext x
  rw [basicOpenRestrict_apply]

open Filter in
/-- A map on a principal open has a uniform denominator on all sections of a
finitely generated source over the larger quasi-compact quasi-separated open.
The target restriction need not be injective. -/
theorem eventually_mapsTo_range_basicOpen {N : X.Modules} {U V : X.Opens}
    (hc : IsCompact (U : Set X)) (hs : IsQuasiSeparated (U : Set X))
    [Module.Finite Γ(X, U) Γ(N, U)]
    (r : Γ(X, U)) (h : V ≤ U) (hV : V = X.basicOpen r)
    (g : Γ(N, V) →ₗ[Γ(X, V)] Γ(M, V)) :
    ∀ᶠ n : ℕ in atTop, Set.MapsTo (fun x ↦ X.presheaf.map (homOfLE h).op r ^ n • g x)
      (Set.range (N.presheaf.map (homOfLE h).op)) (Set.range (M.presheaf.map (homOfLE h).op)) := by
  subst V
  have := M.isLocalizedModule_basicOpenRestrict_of_qcqs hc hs r
  let a := (g.restrictScalars Γ(X, U)).comp (N.basicOpenRestrict r)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Γ(X, U)) (M := Γ(N, U))
  have he : ∀ᶠ n : ℕ in atTop, ∀ x ∈ (s : Set Γ(N, U)),
      (r ^ n • a) x ∈ LinearMap.range (M.basicOpenRestrict r) := by
    refine (eventually_all_finite s.finite_toSet).mpr fun x _ ↦ ?_
    filter_upwards [IsLocalizedModule.Away.eventually_exists_pow_smul_eq
      (M.basicOpenRestrict r) (f := r) (a x)] with n hn
    obtain ⟨y, hy⟩ := hn
    exact ⟨y, hy.symm⟩
  filter_upwards [he] with n hn
  have hall : ⊤ ≤ (LinearMap.range (M.basicOpenRestrict r)).comap (r ^ n • a) := by
    rw [← hs]
    exact Submodule.span_le.mpr hn
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hall (Submodule.mem_top : x ∈ (⊤ : Submodule Γ(X, U) Γ(N, U)))
  refine ⟨y, ?_⟩
  change M.basicOpenRestrict r y = r ^ n • a x at hy
  rw [← IsScalarTower.algebraMap_smul Γ(X, X.basicOpen r), map_pow,
    basicOpenRestrict_apply] at hy
  simpa only [a, LinearMap.comp_apply, LinearMap.restrictScalars_apply, basicOpenRestrict_apply]
    using! hy

end AlgebraicGeometry.Scheme.Modules
