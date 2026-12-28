/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Flat.Affine
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.AffineSupport
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType

/-! # Direct image and relative flatness on finite support -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S T : Scheme.{u}} (f : X ⟶ S) {M : X.Modules}

/-- Direct image remains quasi-coherent on quasi-compact and quasi-separated support, without
separation or quasi-compactness assumptions on the ambient morphism. -/
theorem isQuasicoherent_pushforward_of_iso_pushforward
    (i : Y ⟶ X) [QuasiCompact (i ≫ f)] [QuasiSeparated (i ≫ f)]
    {N : Y.Modules} [N.IsQuasicoherent] (e : M ≅ (pushforward i).obj N) :
    ((pushforward f).obj M).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
    ((pushforward f).mapIso e ≪≫ (pushforwardComp i f).app N).symm inferInstance

/-- Finite type descends to the direct image when the composite is finite. -/
theorem isFiniteType_pushforward_of_iso_pushforward
    (i : Y ⟶ X) [IsFinite (i ≫ f)]
    {N : Y.Modules} [N.IsQuasicoherent] [N.IsFiniteType] (e : M ≅ (pushforward i).obj N) :
    ((pushforward f).obj M).IsFiniteType :=
  SheafOfModules.IsFiniteType.of_iso (R := S.ringCatSheaf)
    ((pushforward f).mapIso e ≪≫ (pushforwardComp i f).app N).symm

/-- For an affine direct image from a scheme affine over the target,
flatness over any further base can be tested after pushforward. -/
theorem isFlatOver_pushforward_iff_of_iso_pushforward
    (i : Y ⟶ X) [IsAffineHom i] [IsAffineHom (i ≫ f)]
    {N : Y.Modules} [N.IsQuasicoherent] (e : M ≅ (pushforward i).obj N)
    (π : S ⟶ T) :
    ((pushforward f).obj M).IsFlatOver π ↔ M.IsFlatOver (f ≫ π) := by
  let e' := (pushforward f).mapIso e ≪≫ (pushforwardComp i f).app N
  have h₁ : M.IsFlatOver (f ≫ π) ↔ ((pushforward i).obj N).IsFlatOver (f ≫ π) :=
    ⟨.of_iso e, .of_iso e.symm⟩
  rw [h₁, isFlatOver_pushforward_iff (f := i), ← Category.assoc,
    ← isFlatOver_pushforward_iff (f := i ≫ f)]
  exact ⟨.of_iso e', .of_iso e'.symm⟩

/-- On affine support the direct image both preserves and reflects
flatness over the base, even for an arbitrary ambient morphism. -/
theorem isFlatOver_iff_pushforward_of_affine_support
    (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsAffineHom ((M.annihilator hM).subschemeι ≫ f)] :
    M.IsFlatOver f ↔ ((pushforward f).obj M).IsFlatOver (𝟙 S) := by
  let I := M.annihilator hM
  have := isIso_unit_app_of_ker_ideal_le_annihilator I.subschemeι M fun U ↦
    (I.ker_subschemeι.le U).trans_eq (M.annihilator_ideal hM U)
  let e : M ≅ (pushforward I.subschemeι).obj ((pullback I.subschemeι).obj M) :=
    asIso ((pullbackPushforwardAdjunction I.subschemeι).unit.app M)
  rw [isFlatOver_pushforward_iff_of_iso_pushforward f I.subschemeι e, Category.comp_id]

end AlgebraicGeometry.Scheme.Modules
