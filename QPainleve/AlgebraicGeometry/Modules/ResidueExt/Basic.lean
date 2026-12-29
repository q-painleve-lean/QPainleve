/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularLocalRing.Basic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk

/-! # Residue field Ext and transport along equivalences of stalks -/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
    (p : X) (M : X.Modules) {d : ℕ}

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (of R (R ⧸ maximalIdeal R))
local notation "V" => (of R (M.presheaf.stalk p))

/-- At a regular point where the coefficient stalk is free of rank one, the top local
Ext is simple, so nonzero classes for tensor evaluation exist. All the
other local Ext groups vanish. -/
theorem isSimpleModule_ext_residueField_stalk_and_subsingleton_of_nonempty_linearEquiv
    (D : X.Modules)
    (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R))
    [IsRegularLocalRing R] (hd : ringKrullDim R = d) :
    IsSimpleModule R (Ext.{u} κ (of R (D.presheaf.stalk p)) d) ∧
    ∀ i : ℕ, i ≠ d → Subsingleton (Ext.{u} κ (of R (D.presheaf.stalk p)) i) := by
  obtain ⟨e⟩ := hD
  let a (i : ℕ) := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso i
  refine ⟨(a d).isSimpleModule_iff.mpr
    (IsRegularLocalRing.isSimpleModule_ext_residueField hd), fun i hi ↦ ?_⟩
  have := IsRegularLocalRing.subsingleton_ext_residueField_of_ne hd hi
  exact (a i).injective.subsingleton

/-- Ext from the residue field into the stalk of a sheaf, viewed as a
module over the base via the structure morphism. -/
abbrev residueExt (d : ℕ) : ModuleCat.{u} k :=
  (restrictScalars (X.baseRingToStalk k p)).obj (of R (Ext.{u} κ V d))

/-- Transport local Ext along an isomorphism of coefficient stalks. -/
def residueExtEquivOfStalkEquiv {A B : X.Modules}
    (e : A.presheaf.stalk p ≃ₗ[R] B.presheaf.stalk p) (i : ℕ) :
    residueExt k p A i ≃ₗ[k] residueExt k p B i :=
  ((restrictScalars (X.baseRingToStalk k p)).mapIso
    (TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso i).toModuleIso).toLinearEquiv

theorem residueExtEquivOfStalkEquiv_apply {A B : X.Modules}
    (e : A.presheaf.stalk p ≃ₗ[R] B.presheaf.stalk p) (i : ℕ) (x : residueExt k p A i) :
    residueExtEquivOfStalkEquiv k p e i x =
      TauCeti.extLinearEquivOfIso R (Iso.refl κ) e.toModuleIso i x := by rfl

@[simp] theorem residueExtEquivOfStalkEquiv_refl (i : ℕ) :
    residueExtEquivOfStalkEquiv k p (A := M) (B := M) (LinearEquiv.refl R _) i =
      LinearEquiv.refl k _ := by
  ext x
  suffices ∀ z : Ext.{u} κ V i, TauCeti.extLinearEquivOfIso R (Iso.refl κ) (Iso.refl V) i z = z
    from this x
  simp

@[simp] theorem residueExtEquivOfStalkEquiv_trans {A B C : X.Modules}
    (e : A.presheaf.stalk p ≃ₗ[R] B.presheaf.stalk p)
    (f : B.presheaf.stalk p ≃ₗ[R] C.presheaf.stalk p) (i : ℕ) :
    (residueExtEquivOfStalkEquiv k p e i).trans (residueExtEquivOfStalkEquiv k p f i) =
      residueExtEquivOfStalkEquiv k p (e.trans f) i := by
  ext x
  suffices ∀ z : Ext.{u} κ (of R (A.presheaf.stalk p)) i,
      TauCeti.extLinearEquivOfIso R (Iso.refl κ) f.toModuleIso i
        (TauCeti.extLinearEquivOfIso R (Iso.refl κ) e.toModuleIso i z) =
      TauCeti.extLinearEquivOfIso R (Iso.refl κ) (e.trans f).toModuleIso i z from this x
  intro z
  simp only [TauCeti.extLinearEquivOfIso_apply, Iso.refl_inv, Ext.mk₀_id_comp,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  rfl

@[simp] theorem residueExtEquivOfStalkEquiv_apply_apply {A B C : X.Modules}
    (e : A.presheaf.stalk p ≃ₗ[R] B.presheaf.stalk p)
    (f : B.presheaf.stalk p ≃ₗ[R] C.presheaf.stalk p) (i : ℕ) (x : residueExt k p A i) :
    residueExtEquivOfStalkEquiv k p f i (residueExtEquivOfStalkEquiv k p e i x) =
      residueExtEquivOfStalkEquiv k p (e.trans f) i x :=
  DFunLike.congr_fun (residueExtEquivOfStalkEquiv_trans k p e f i) x

@[simp] theorem residueExtEquivOfStalkEquiv_symm {A B : X.Modules}
    (e : A.presheaf.stalk p ≃ₗ[R] B.presheaf.stalk p) (i : ℕ) :
    residueExtEquivOfStalkEquiv k p e.symm i = (residueExtEquivOfStalkEquiv k p e i).symm := by
  ext x
  apply (residueExtEquivOfStalkEquiv k p e i).injective
  rw [LinearEquiv.apply_symm_apply, residueExtEquivOfStalkEquiv_apply_apply,
    LinearEquiv.symm_trans_self, residueExtEquivOfStalkEquiv_refl, LinearEquiv.refl_apply]

end AlgebraicGeometry.Scheme.Modules
