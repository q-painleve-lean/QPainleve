/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact

/-! # Detecting injectivity and torsion on a basic open -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {U : X.Opens} {M N : X.Modules} [M.IsQuasicoherent]

/-- A map of sheaves injective on sections after inverting a section
regular on the source is injective on the original sections. -/
theorem Hom.injective_app_of_injective_app_basicOpen (f : M ⟶ N)
    (hU : IsCompact (U : Set X)) {s : Γ(X, U)} (hs : IsSMulRegular Γ(M, U) s)
    (hf : Function.Injective (f.app (X.basicOpen s))) : Function.Injective (f.app U) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have h : M.basicOpenRestrict s x = 0 := by
    apply hf
    rw [map_zero, basicOpenRestrict_apply]
    exact (PresheafOfModules.naturality_apply f.val (homOfLE (X.basicOpen_le s)).op x).trans
      ((congrArg (N.presheaf.map (homOfLE (X.basicOpen_le s)).op) hx).trans (map_zero _))
  obtain ⟨n, hn⟩ := M.exists_pow_smul_eq_zero_of_isCompact hU s x h
  exact (hs.pow n) (hn.trans (smul_zero _).symm)

/-- If sections over a quasi-compact open form a finite module and
vanish after inverting a function, one power kills all of them. -/
theorem exists_isTorsionBy_pow_of_subsingleton_basicOpen (M : X.Modules)
    [M.IsQuasicoherent] [Module.Finite Γ(X, U) Γ(M, U)]
    (hU : IsCompact (U : Set X)) (s : Γ(X, U))
    (h : Subsingleton Γ(M, X.basicOpen s)) :
    ∃ n : ℕ, Module.IsTorsionBy Γ(X, U) Γ(M, U) (s ^ n) := by
  have ht : Module.IsTorsion' Γ(M, U) (Submonoid.powers s) := by
    intro x
    obtain ⟨n, hn⟩ := M.exists_pow_smul_eq_zero_of_isCompact hU s x (h.elim ..)
    exact ⟨⟨s ^ n, n, rfl⟩, hn⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := ht.exists_isTorsionBy_of_finite
  exact ⟨n, hn⟩

open CategoryTheory.Limits in
/-- Injectivity on principal opens detects a monomorphism when their defining
sections act regularly on the source over an affine cover. -/
theorem Hom.mono_of_forall_injective_app_basicOpen {M N : X.Modules} (f : M ⟶ N)
    [(kernel f).IsQuasicoherent] {ι : Type*} {V : ι → X.Opens}
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)
    (s : ∀ i, Γ(X, V i)) (hr : ∀ i, IsSMulRegular Γ(M, V i) (s i))
    (hf : ∀ i, Function.Injective (f.app (X.basicOpen (s i)))) : Mono f := by
  refine f.mono_of_forall_injective_app hV hcov fun i ↦ ?_
  have hinj : Function.Injective (((kernel.ι f) ≫ f).app (V i)) := by
    apply Hom.injective_app_of_injective_app_basicOpen _ (hV i).isCompact
      (IsSMulRegular.of_injective ((kernel.ι f).appₗ (V i))
        (by rw [Hom.coe_appₗ]; exact (kernel.ι f).app_injective_of_mono _) (hr i))
    rw [Hom.comp_app]
    exact (hf i).comp ((kernel.ι f).app_injective_of_mono _)
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  let K := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have he : Function.Exact ((kernel.ι f).app (V i)) (f.app (V i)) :=
    exact_app_of_mono (ShortComplex.exact_of_f_is_kernel K (kernelIsKernel f)) _
  obtain ⟨y, rfl⟩ := (he x).mp hx
  have hy : y = 0 := hinj (by rw [kernel.condition, Hom.zero_app]; simp)
  rw [hy, map_zero]

end AlgebraicGeometry.Scheme.Modules
