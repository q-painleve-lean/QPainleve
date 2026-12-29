/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-! # Stalk support of arbitrary modules under flat pullback -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.SheafOfModules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : X.Modules) (p : Y ⟶ X)

/-- A flat local map detects nonzero stalks, including for sheaves
which are neither quasi-coherent nor of finite type. -/
theorem mem_stalkSupport_pullback_iff_of_flat {y : Y} (hp : (p.stalkMap y).hom.Flat) :
    y ∈ ((pullback p).obj M).stalkSupport ↔ p y ∈ M.stalkSupport := by
  let := stalkAlgebra p.toRingCatSheafHom y
  have hff : (ringStalkMap p.toRingCatSheafHom y).hom.FaithfullyFlat := by
    simpa only [Scheme.Hom.ringStalkMap_toRingCatSheafHom] using p.faithfullyFlat_stalkMap y hp
  have : Module.FaithfullyFlat _ _ := hff
  rw [mem_stalkSupport, mem_stalkSupport]
  exact (pullbackStalkEquiv p.toRingCatSheafHom M y).symm.toEquiv.nontrivial_congr.trans
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right _ _)

/-- Flat pullback preserves stalk support without finiteness hypotheses. -/
@[simp] theorem stalkSupport_pullback_of_flat [Flat p] :
    ((pullback p).obj M).stalkSupport = p ⁻¹' M.stalkSupport :=
  Set.ext fun y ↦ mem_stalkSupport_pullback_iff_of_flat M p (Flat.stalkMap p y)

end AlgebraicGeometry.Scheme.Modules
