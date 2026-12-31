/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.ClosedImmersion
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Stalk
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Uniform bounds for subobjects with supported quotient

A subobject contains the kernel of restriction precisely when the quotient lives
on the closed subscheme. For a finite family of finite type quotients supported
set-theoretically on a finitely defined closed set of a quasi-compact scheme,
one common infinitesimal neighbourhood therefore suffices.
-/

public section

open CategoryTheory AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} {M : X.Modules}

variable (j : Y ⟶ X) [IsClosedImmersion j] (V : Subobject M)
local notation "η" => Adjunction.unit (pullbackPushforwardAdjunction j)

/-- The lower bound for recovery is the usual stalkwise ideal multiple. -/
theorem kernelSubobject_unit_le_iff_smul_le :
    kernelSubobject ((η).app M) ≤ V ↔
      ∀ x : X, j.ker.stalkIdeal x • (⊤ : Submodule _ (M.presheaf.stalk x)) ≤
        stalkSubmodule x V := by
  simp only [le_iff_stalkSubmodule, stalkSubmodule_kernelSubobject,
    Scheme.Hom.ker_stalkₗ_unit_app_of_isClosedImmersion]

/-- The kernel bound can be tested on sections of any quotient over affine opens.
The quotient need not be quasi-coherent or of finite type. -/
theorem kernelSubobject_unit_le_iff_ker_ideal_le_annihilator :
    kernelSubobject ((η).app M) ≤ V ↔ ∀ U : X.affineOpens,
      j.ker.ideal U ≤ Module.annihilator Γ(X, U) Γ(cokernel V.arrow, U) := by
  rw [j.kernelSubobject_unit_le_iff_isIso_unit_cokernel]
  refine ⟨fun h U ↦ ?_, isIso_unit_app_of_ker_ideal_le_annihilator j _⟩
  let e : cokernel V.arrow ≅ (pushforward j).obj ((pullback j).obj (cokernel V.arrow)) :=
    asIso ((η).app (cokernel V.arrow))
  rw [(sectionsLinearEquiv e U).annihilator_eq]
  exact j.ker_ideal_le_annihilator_pushforward _ U

/-- The scheme-theoretic support of the quotient determines exactly which
closed subschemes can be used to recover the stage. -/
theorem kernelSubobject_unit_le_iff_ker_le_annihilator
    [(cokernel V.arrow).IsQuasicoherent]
    (hV : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(cokernel V.arrow, U)) :
    kernelSubobject ((η).app M) ≤ V ↔ j.ker ≤ (cokernel V.arrow).annihilator hV := by
  rw [j.kernelSubobject_unit_le_iff_ker_ideal_le_annihilator, IdealSheafData.le_def]
  simp only [annihilator_ideal]

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- A single positive order suffices for all stages, and every larger order works.
Only the quotients need be quasi-coherent of finite type. -/
theorem exists_forall_kernelSubobject_unit_pow_le [CompactSpace X]
    (I : X.IdealSheafData) (hI : ∀ U : X.affineOpens, (I.ideal U).FG)
    {ι : Type*} [Finite ι] {E : ι → X.Modules} (P : ∀ i, Subobject (E i))
    [∀ i, (cokernel (P i).arrow).IsQuasicoherent]
    (hf : ∀ i, ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(cokernel (P i).arrow, U))
    (hs : ∀ i, ((cokernel (P i).arrow).annihilator (hf i)).support ≤ I.support) :
    ∃ n : ℕ, 0 < n ∧ ∀ m ≥ n, ∀ i, kernelSubobject
      ((pullbackPushforwardAdjunction (I ^ m).subschemeι).unit.app (E i)) ≤ P i := by
  choose k hk using fun i ↦ IdealSheafData.exists_pow_le_of_support_le hI (hs i)
  obtain ⟨b, hb⟩ := (Set.finite_range k).bddAbove
  refine ⟨b + 1, Nat.succ_pos _, fun m hm i ↦ ?_⟩
  rw [Hom.kernelSubobject_unit_le_iff_ker_le_annihilator _ _ (hf i), IdealSheafData.ker_subschemeι]
  exact (I.pow_le_pow_right ((hb (Set.mem_range_self i)).trans
    ((Nat.le_succ b).trans hm))).trans (hk i)

end AlgebraicGeometry.Scheme.IdealSheafData
