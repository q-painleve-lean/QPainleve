/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Basic
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.PushforwardSubscheme

/-! # Local Ext on closed subschemes -/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
  {I : X.IdealSheafData} (L : InvertibleSheaf X) (p : X)

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (of R (R ⧸ maximalIdeal R))
local notation "M" => (L.obj ⊗ I.pushforwardSubscheme)

/-- All local Ext groups into the twisted structure sheaf vanish off its support. -/
theorem subsingleton_residueExt_tensor_pushforwardSubscheme_of_notMem
    (L : X.Modules) (hp : p ∉ I.support) (i : ℕ) :
    Subsingleton (residueExt k p (L ⊗ I.pushforwardSubscheme) i) := by
  have hzero := not_nontrivial_iff_subsingleton.mp
    (mt I.nontrivial_stalk_pushforwardSubscheme_iff.mp hp)
  have : Subsingleton
      (TopCat.Presheaf.stalk I.pushforwardSubscheme.val.presheaf p : Ab) := hzero
  let V := of R ((L ⊗ I.pushforwardSubscheme).presheaf.stalk p)
  have : Subsingleton V :=
    (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf L
      I.pushforwardSubscheme p).injective.subsingleton
  change Subsingleton (Ext.{u} κ V i)
  exact TauCeti.subsingleton_ext_of_isZero_right κ (ModuleCat.isZero_of_subsingleton V) i

variable [IsRegularLocalRing (X.presheaf.stalk p)]

/-- On a closed subscheme, top local Ext of a twist free of rank one at the
point is a copy of the residue field, regardless of the defining ideal. -/
theorem nonempty_residueExt_tensor_pushforwardSubscheme_equiv_residueField
    (L : X.Modules) {d : ℕ} (hd : ringKrullDim R = d)
    (hp : p ∈ I.support) (hL : Nonempty (L.presheaf.stalk p ≃ₗ[R] R)) :
    Nonempty (residueExt k p (L ⊗ I.pushforwardSubscheme) d ≃ₗ[k] ResidueField R) := by
  obtain ⟨e⟩ := I.nonempty_linearEquiv_stalk_tensor_pushforwardSubscheme L p hL
  obtain ⟨a⟩ := IsRegularLocalRing.nonempty_linearEquiv_ext_residueField_quotient hd
    (le_maximalIdeal ((I.mem_support_iff_stalkIdeal_ne_top p).mp hp))
  let t := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso d
  exact ⟨((restrictScalars (X.baseRingToStalk k p)).mapIso
    (t ≪≫ₗ a).toModuleIso).toLinearEquiv⟩

end AlgebraicGeometry.Scheme.IdealSheafData
