/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-! # Faithfulness on the scheme-theoretic support -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Z : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))

/-- The direct image of the restriction to the scheme-theoretic support
recovers the sheaf by the adjunction unit. -/
instance isIso_unit_app_subschemeι_annihilator :
    IsIso ((pullbackPushforwardAdjunction (M.annihilator hM).subschemeι).unit.app M) := by
  apply isIso_unit_app_of_ker_ideal_le_annihilator
  intro U
  rw [IdealSheafData.ker_subschemeι, annihilator_ideal]

/-- A closed model of a quasi-coherent module is itself quasi-coherent. -/
theorem isQuasicoherent_of_iso_pushforward {i : Z ⟶ X}
    [IsClosedImmersion i] {N : Z.Modules} (e : M ≅ (pushforward i).obj N) :
    N.IsQuasicoherent := by
  let a : (pullback i).obj M ≅ N :=
    (pullback i).mapIso e ≪≫ asIso ((pullbackPushforwardAdjunction i).counit.app N)
  exact (_root_.SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso a inferInstance

/-- Every closed model of a module contains its annihilator subscheme
as a closed subscheme. -/
theorem exists_isClosedImmersion_annihilator (i : Z ⟶ X)
    [IsClosedImmersion i] {N : Z.Modules} (e : M ≅ (pushforward i).obj N) :
    ∃ j : (M.annihilator hM).subscheme ⟶ Z,
      IsClosedImmersion j ∧ j ≫ i = (M.annihilator hM).subschemeι := by
  let I := M.annihilator hM
  have hi : i.ker ≤ I.subschemeι.ker := by
    rw [I.ker_subschemeι]
    exact ker_le_annihilator_of_iso_pushforward hM i e
  exact ⟨IsClosedImmersion.lift i I.subschemeι hi, inferInstance,
    IsClosedImmersion.lift_fac _ _ _⟩

/-- If a closed immersion realizes the full scheme-theoretic support,
the module represented on it has zero annihilator. -/
theorem annihilator_eq_bot_of_iso_pushforward (i : Z ⟶ X) [IsClosedImmersion i]
    (hi : i.ker = M.annihilator hM) {N : Z.Modules} [N.IsQuasicoherent]
    (hN : ∀ U : Z.affineOpens, Module.Finite Γ(Z, U) Γ(N, U))
    (e : M ≅ (pushforward i).obj N) : N.annihilator hN = ⊥ := by
  let j := (N.annihilator hN).subschemeι
  obtain ⟨P, ⟨a⟩⟩ := exists_iso_pushforward_subschemeι_annihilator N hN
  have h : (j ≫ i).ker ≤ i.ker := by
    rw [hi]
    exact ker_le_annihilator_of_iso_pushforward hM _ <|
      e ≪≫ (pushforward i).mapIso a ≪≫ (pushforwardComp j i).app P
  simpa only [j, pow_one, IdealSheafData.ker_subschemeι] using
    Scheme.Hom.ker_pow_eq_bot_of_ker_comp_pow_le j i (m := 1) (by simpa only [pow_one] using h)

/-- On every affine open of its scheme-theoretic support, the sections
of the restricted module have faithful scalar action. -/
theorem faithfulSMul_on_support (U : (M.annihilator hM).subscheme.affineOpens) :
    FaithfulSMul Γ((M.annihilator hM).subscheme, U)
      Γ((pullback (M.annihilator hM).subschemeι).obj M, U) := by
  have := isFiniteType_of_finite_sections M (fun U hU ↦ hM ⟨U, hU⟩)
  let i := (M.annihilator hM).subschemeι
  let N := (pullback i).obj M
  have hN (V : (M.annihilator hM).subscheme.affineOpens) :
      Module.Finite Γ((M.annihilator hM).subscheme, V) Γ(N, V) :=
    N.finite_sections_of_isAffineOpen _ V.property
  have h := annihilator_eq_bot_of_iso_pushforward M hM i
    (IdealSheafData.ker_subschemeι _) hN (asIso ((pullbackPushforwardAdjunction i).unit.app M))
  rw [← Module.annihilator_eq_bot, ← N.annihilator_ideal hN U, h]
  rfl

end AlgebraicGeometry.Scheme.Modules
