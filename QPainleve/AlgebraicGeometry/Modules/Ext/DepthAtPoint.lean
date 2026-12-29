/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.Skyscraper
public import TauCeti.AlgebraicGeometry.Modules.DepthAtPoint
import QPainleve.Algebra.Category.ModuleCat.Ext.ResidueField

/-! # Depth from Ext groups of a closed point -/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable [IsLocallyNoetherian X] {x : X} {n : ℕ}

/-- The depth at a closed point is the first nonvanishing Ext degree from
its skyscraper. In particular, at depth two a nonzero point class exists. -/
theorem stalkDepth_eq_iff_ext_skyscraperResidueField
    {M : X.Modules} [M.IsQuasicoherent] (hx : IsClosed ({x} : Set X)) :
    M.stalkDepth x = n ↔ Nontrivial (Ext.{u} (skyscraperResidueField x) M n) ∧
      ∀ i < n, Subsingleton (Ext.{u} (skyscraperResidueField x) M i) := by
  rw [stalkDepth_def, depth_eq_depth_residueField, ModuleCat.depth_eq_iff]
  refine and_congr (skyscraperResidueFieldExtAddEquiv hx M n).toEquiv.nontrivial_congr.symm ?_
  exact forall_congr' fun i ↦ forall_congr' fun _ ↦
    (skyscraperResidueFieldExtAddEquiv hx M i).toEquiv.subsingleton_congr.symm

/-- Ext from a closed point vanishes strictly below the depth of the target at that point. -/
theorem subsingleton_ext_skyscraperResidueField_of_lt_stalkDepth
    {M : X.Modules} [M.IsQuasicoherent] (hx : IsClosed ({x} : Set X))
    (hn : n < M.stalkDepth x) :
    Subsingleton (Ext.{u} (skyscraperResidueField x) M n) := by
  apply (skyscraperResidueFieldExtAddEquiv hx M n).toEquiv.subsingleton_congr.mpr
  apply ModuleCat.subsingleton_ext_of_lt_depth
  rwa [stalkDepth_def, depth_eq_depth_residueField] at hn

end AlgebraicGeometry.Scheme.Modules
