/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Annihilator
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.RingTheory.Flat.Annihilator

/-! # Annihilator ideals under pullback -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (p : Y ⟶ X)

local notation "finM" => (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)
local notation "finN" =>
  (fun V ↦ finite_sections_of_isAffineOpen (Functor.obj (pullback p) M) V.val V.property)

/-- On affine pairs the annihilator of the pulled module is the annihilator
of the scalar extension, using the specified map on sections. -/
theorem annihilator_pullback_ideal (U : X.affineOpens) (V : Y.affineOpens)
    (h : V.val ≤ p ⁻¹ᵁ U.val) :
    let := (p.appLE U V h).hom.toAlgebra
    (((pullback p).obj M).annihilator finN).ideal V =
      Module.annihilator Γ(Y, V) (TensorProduct Γ(X, U) Γ(Y, V) Γ(M, U)) := by
  intro
  rw [annihilator_ideal]
  let := Module.compHom Γ((pullback p).obj M, V) (p.appLE U V h).hom
  let := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ((pullback p).obj M, V)
  exact
    (p.isBaseChange_pullbackSectionsLE_appLE M U.property V.property h).equiv.annihilator_eq.symm

/-- Annihilators can only grow after extension of scalars. -/
theorem comap_annihilator_le :
    (M.annihilator finM).comap p ≤ ((pullback p).obj M).annihilator finN := by
  refine IdealSheafData.le_of_iSup_eq_top
    (fun V : {V : Y.affineOpens // ∃ U : X.affineOpens, V.val ≤ p ⁻¹ᵁ U.val} ↦ V.val)
    p.iSup_affineOpens_le_preimage_eq_top ?_
  rintro ⟨V, U, h⟩
  let := (p.appLE U V h).hom.toAlgebra
  rw [IdealSheafData.ideal_comap_of_le _ p U V h, M.annihilator_ideal,
    annihilator_pullback_ideal M p U V h]
  exact TauCeti.annihilator_map_le_baseChange

/-- Flat pullback preserves the annihilator of a finite type
quasi-coherent module without any finite presentation assumption. -/
theorem annihilator_pullback_of_flat [Flat p] :
    ((pullback p).obj M).annihilator finN = (M.annihilator finM).comap p := by
  refine IdealSheafData.ext_of_iSup_eq_top
    (fun V : {V : Y.affineOpens // ∃ U : X.affineOpens, V.val ≤ p ⁻¹ᵁ U.val} ↦ V.val)
    p.iSup_affineOpens_le_preimage_eq_top ?_
  rintro ⟨V, U, h⟩
  let := (p.appLE U V h).hom.toAlgebra
  have : Module.Flat Γ(X, U) Γ(Y, V) := p.flat_appLE U.property V.property h
  have := M.finite_sections_of_isAffineOpen U U.property
  rw [IdealSheafData.ideal_comap_of_le _ p U V h, M.annihilator_ideal,
    annihilator_pullback_ideal M p U V h]
  exact TauCeti.annihilator_flat_baseChange

end AlgebraicGeometry.Scheme.Modules
