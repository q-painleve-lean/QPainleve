/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Stalk
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import QPainleve.AlgebraicGeometry.Modules.Subobject.ClosedImmersion

/-!
# Uniform bounds for subobjects with supported quotient

A subobject contains the kernel of restriction precisely when the quotient lives
on the closed subscheme. For a finite family of finite type quotients supported
set-theoretically on a finitely defined closed set of a quasi-compact scheme,
one common infinitesimal neighbourhood therefore suffices.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry.Scheme.Modules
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

/-- The kernel lies in the stage if and only if its quotient is already a module
on the closed subscheme. No finiteness or quasi-coherence is needed here. -/
theorem kernelSubobject_unit_le_iff_isIso_unit_cokernel :
    kernelSubobject ((η).app M) ≤ V ↔ IsIso ((η).app (cokernel V.arrow)) := by
  have : Epi (cokernel.π V.arrow ▷ j.ker.sheaf) :=
    inferInstanceAs (Epi ((tensorRight j.ker.sheaf).map (cokernel.π V.arrow)))
  have he : kernelSubobject (cokernel.π V.arrow) = V := by
    rw [kernelSubobject_cokernel_π_of_isNormalMonoCategory, Subobject.mk_arrow]
  rw [j.kernelSubobject_unit_eq_imageSubobject_tensorSheafι, imageSubobject_le_iff_factors,
    j.isIso_unit_app_iff_tensorSheafι_eq_zero, ← cancel_epi (cokernel.π V.arrow ▷ j.ker.sheaf),
    IdealSheafData.tensorSheafι_naturality, comp_zero, ← kernelSubobject_factors_iff, he]

/-- The scheme-theoretic support of the quotient determines exactly which
closed subschemes can be used to recover the stage. -/
theorem kernelSubobject_unit_le_iff_ker_le_annihilator
    [(cokernel V.arrow).IsQuasicoherent]
    (hV : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(cokernel V.arrow, U)) :
    kernelSubobject ((η).app M) ≤ V ↔ j.ker ≤ (cokernel V.arrow).annihilator hV := by
  rw [kernelSubobject_unit_le_iff_isIso_unit_cokernel]
  refine ⟨fun h ↦
    ker_le_annihilator_of_iso_pushforward hV j (asIso ((η).app (cokernel V.arrow))),
    fun h ↦ ?_⟩
  exact isIso_unit_app_of_ker_ideal_le_annihilator j _ fun U ↦
    (IdealSheafData.le_def.mp h U).trans_eq (annihilator_ideal _ hV U)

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
