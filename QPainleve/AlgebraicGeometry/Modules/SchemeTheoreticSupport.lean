/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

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
  let l := IsClosedImmersion.lift (j ≫ i) i h
  have hl : l ≫ j = 𝟙 Z := by
    rw [← cancel_mono i, Category.assoc, Category.id_comp]
    exact IsClosedImmersion.lift_fac _ _ _
  have : IsIso j := ⟨l, by rw [← cancel_mono j, Category.assoc, hl, Category.comp_id,
    Category.id_comp], hl⟩
  exact (IdealSheafData.ker_subschemeι _).symm.trans j.ker_eq_bot_of_isIso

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
