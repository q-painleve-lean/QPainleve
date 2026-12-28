/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-! # The adjunction unit on the scheme-theoretic support -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- On the scheme-theoretic support, the unit identifies the sheaf with
the direct image of its canonical restriction. -/
theorem isIso_unit_app_subschemeι_annihilator (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val)) :
    IsIso ((pullbackPushforwardAdjunction (M.annihilator hM).subschemeι).unit.app M) := by
  obtain ⟨N, ⟨e⟩⟩ := M.exists_iso_pushforward_subschemeι_annihilator hM
  rw [NatTrans.isIso_app_iff_of_iso _ e]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
