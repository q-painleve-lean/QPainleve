/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.Double
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Total
public import QPainleve.AlgebraicGeometry.Modules.Flat.Extensions
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.Algebra.Homology.HomologicalComplex.ObjectProperty
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
import QPainleve.AlgebraicGeometry.Modules.Flat.Basic
import QPainleve.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat

/-! # K-flat two-term complexes of flat sheaves -/

public section

open CategoryTheory HomologicalComplex MonoidalCategory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M : Y.Modules}

/-- A two-term complex of stalkwise flat sheaves is K-flat. -/
theorem isKFlat_double_of_isFlatOver {N : Y.Modules} (δ : M ⟶ N) {i j : ℤ}
    (h : (ComplexShape.up ℤ).Rel i j) (hm : M.IsFlatOver (𝟙 Y)) (hn : N.IsFlatOver (𝟙 Y)) :
    CochainComplex.IsKFlat (double δ h) := by
  have ht := (termsIn_double_iff (P := flatOver (𝟙 Y)) δ h (ComplexShape.ne_of_up_rel h)).mpr
    ⟨hm, hn⟩
  have (k : ℤ) : PreservesFiniteLimits (tensorLeft ((double δ h).X k)) :=
    (SheafOfModules.preservesFiniteLimits_tensorLeft_iff_flat_stalk
      (R := Y.sheaf) _).mpr (isFlatOver_id_iff.mp (termsIn_iff.mp ht k))
  obtain ⟨a, b, _, _⟩ := (CochainComplex.bounded_iff _ _).mp (CochainComplex.bounded_double δ h)
  exact CochainComplex.isKFlat_of_bounded_flat (double δ h) a b

end AlgebraicGeometry.Scheme.Modules
