/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import TauCeti.Algebra.Category.FGModuleCat.Exact

/-! # The Serre class of finitely generated modules over a left Noetherian ring -/

public section

open CategoryTheory Limits

universe u v

namespace ModuleCat

variable {R : Type u} [Ring R] [IsNoetherianRing R]

/-- Over a left Noetherian ring the finitely generated modules form a Serre class. -/
instance isFG_isSerreClass : (isFG.{v} R).IsSerreClass where

/-- An isomorphism modulo finitely generated modules, expressed in terms of the
ordinary linear kernel and quotient by the range. -/
theorem isoModSerre_isFG_iff {X Y : ModuleCat.{v} R} (f : X ⟶ Y) :
    (isFG R).isoModSerre f ↔
      Module.Finite R f.hom.ker ∧ Module.Finite R (Y ⧸ f.hom.range) :=
  and_congr ((isFG R).prop_iff_of_iso (kernelIsoKer f))
    ((isFG R).prop_iff_of_iso (cokernelIsoRangeQuotient f))

end ModuleCat
