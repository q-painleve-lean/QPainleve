/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport

/-! # Recovering the module from a closed direct image -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- A direct image presentation on a closed subscheme canonically
identifies the presenting sheaf with the restriction to that subscheme. -/
noncomputable def pullbackIsoOfIsoPushforward (i : Y ⟶ X) [IsClosedImmersion i]
    {M : X.Modules} {N : Y.Modules} (e : M ≅ (pushforward i).obj N) :
    (pullback i).obj M ≅ N :=
  (pullback i).mapIso e ≪≫ asIso ((pullbackPushforwardAdjunction i).counit.app N)

@[simp] theorem pullbackIsoOfIsoPushforward_hom (i : Y ⟶ X) [IsClosedImmersion i]
    {M : X.Modules} {N : Y.Modules} (e : M ≅ (pushforward i).obj N) :
    (pullbackIsoOfIsoPushforward i e).hom =
      (pullback i).map e.hom ≫ (pullbackPushforwardAdjunction i).counit.app N := by rfl

@[simp] theorem pullbackIsoOfIsoPushforward_inv (i : Y ⟶ X) [IsClosedImmersion i]
    {M : X.Modules} {N : Y.Modules} (e : M ≅ (pushforward i).obj N) :
    (pullbackIsoOfIsoPushforward i e).inv =
      inv ((pullbackPushforwardAdjunction i).counit.app N) ≫ (pullback i).map e.inv := by rfl

/-- Direct image under a closed immersion reflects quasi-coherence. -/
theorem isQuasicoherent_of_iso_pushforward (i : Y ⟶ X) [IsClosedImmersion i]
    {M : X.Modules} [M.IsQuasicoherent] {N : Y.Modules} (e : M ≅ (pushforward i).obj N) :
    N.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (pullbackIsoOfIsoPushforward i e) inferInstance

end AlgebraicGeometry.Scheme.Modules
