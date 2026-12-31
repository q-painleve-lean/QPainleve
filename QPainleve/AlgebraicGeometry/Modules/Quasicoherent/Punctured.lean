/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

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
/-- Sections on an affine open vanish on the cokernel exactly when the
map on that open is surjective. -/
theorem Hom.subsingleton_cokernel_iff_surjective_app [N.IsQuasicoherent]
    (f : M ⟶ N) (hU : IsAffineOpen U) :
    Subsingleton Γ(cokernel f, U) ↔ Function.Surjective (f.app U) := by
  have hs : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).Exact :=
    ShortComplex.cokernelSequence_exact f
  have he : Function.Exact (f.app U) ((cokernel.π f).app U) :=
    exact_app_of_isAffineOpen hs _ hU
  constructor
  · exact fun h x ↦ (he x).mp (h.elim ..)
  · intro h
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := (cokernel.π f).app_surjective_of_epi_of_isAffineOpen U hU x
    exact (he y).mpr (h y)

end AlgebraicGeometry.Scheme.Modules
