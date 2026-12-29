/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Skyscraper
public import QPainleve.AlgebraicGeometry.Scheme.ClosedPoint
import QPainleve.Algebra.Category.ModuleCat.Ext.RegularLocalRing.ResidueField
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-! # Derived morphisms from a regular closed point into a line bundle -/

public section

open CategoryTheory DerivedCategory IsLocalRing ModuleCat
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}
  [IsLocallyNoetherian X] [HasDerivedCategory.{v} X.Modules]
  {p : X} [IsRegularLocalRing (X.presheaf.stalk p)] {n : ℕ}

local notation "R" => (X.presheaf.stalk p)
local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "P" => (Functor.obj F (skyscraperResidueField p))

/-- The nonvanishing derived morphism space is a copy of the residue
field, with no finiteness hypothesis on the residue extension. -/
theorem nonempty_linearEquiv_residueField_and_subsingleton_hom_shift_of_stalkEquiv
    {k : Type u} [CommRing k] [X.Over (Spec (.of k))]
    (hp : IsClosed {p}) (hd : ringKrullDim R = n) (D : X.Modules) [D.IsQuasicoherent]
    (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R)) :
    Nonempty ((P ⟶ ((F).obj D)⟦(n : ℤ)⟧) ≃ₗ[k] ResidueField R) ∧
    ∀ j : ℤ, j ≠ n → Subsingleton (P ⟶ ((F).obj D)⟦j⟧) := by
  let E (i : ℕ) := skyscraperResidueFieldHomShiftLinearEquiv k hp D i
  obtain ⟨e⟩ := hD
  obtain ⟨a⟩ := IsRegularLocalRing.nonempty_linearEquiv_ext_residueField R hd
  let t := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl (of R (ResidueField R))) e.toModuleIso n
  let b : residueExt k p D n ≃ₗ[k] ResidueField R :=
    ((restrictScalars (X.baseRingToStalk k p)).mapIso (t ≪≫ₗ a).toModuleIso).toLinearEquiv
  refine ⟨⟨(E n).trans b⟩, ?_⟩
  intro j hj
  obtain hneg | hpos := lt_or_ge j 0
  · have := TStructure.t.isGE_shift ((F).obj D) 0 j (-j)
    exact ⟨fun f g ↦ (TStructure.t.zero f 0 (-j)).trans (TStructure.t.zero g 0 (-j)).symm⟩
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
  have : Subsingleton (residueExt k p D i) :=
    (isSimpleModule_ext_residueField_stalk_and_subsingleton_of_nonempty_linearEquiv
      p D ⟨e⟩ hd).2 i (by lia)
  exact (E i).injective.subsingleton

variable {k : Type u} [Field k] [X.Over (Spec (.of k))]

/-- If the stalk of a quasicoherent sheaf at a regular closed point is free of rank one,
derived morphisms from the point are concentrated in the local dimension, where their
dimension over the base field equals the residue degree. -/
theorem finite_and_finrank_eq_residueDegree_and_subsingleton_hom_shift_of_stalkEquiv
    (hp : IsClosed {p}) (hd : ringKrullDim R = n) (D : X.Modules) [D.IsQuasicoherent]
    (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R)) [Module.Finite k (ResidueField R)] :
    Module.Finite k (P ⟶ ((F).obj D)⟦(n : ℤ)⟧) ∧
    Module.finrank k (P ⟶ ((F).obj D)⟦(n : ℤ)⟧) = (X ↘ Spec (.of k)).residueDegree p ∧
    ∀ j : ℤ, j ≠ n → Subsingleton (P ⟶ ((F).obj D)⟦j⟧) := by
  obtain ⟨⟨c⟩, hv⟩ :=
    nonempty_linearEquiv_residueField_and_subsingleton_hom_shift_of_stalkEquiv
      (k := k) hp hd D hD
  exact ⟨Module.Finite.equiv c.symm, c.finrank_eq.trans
    (X.residueDegree_over_eq_finrank (k := k) p).symm, hv⟩

/-- At a regular rational point, derived morphisms from the point into a line bundle
form a single one-dimensional space in the local dimension. -/
theorem finite_and_finrank_eq_one_and_subsingleton_hom_shift_of_invertible
    (hd : ringKrullDim R = n) (hr : (X ↘ Spec (.of k)).residueDegree p = 1)
    (D : InvertibleSheaf X) :
    Module.Finite k (P ⟶ ((F).obj D.obj)⟦(n : ℤ)⟧) ∧
    Module.finrank k (P ⟶ ((F).obj D.obj)⟦(n : ℤ)⟧) = 1 ∧
    ∀ j : ℤ, j ≠ n → Subsingleton (P ⟶ ((F).obj D.obj)⟦j⟧) := by
  have hp := (X ↘ Spec (.of k)).isClosed_singleton_of_residueDegree_eq_one hr
  have hκ : Module.finrank k (ResidueField R) = 1 :=
    (X.residueDegree_over_eq_finrank (k := k) p).symm.trans hr
  have := Module.finite_of_finrank_eq_succ hκ
  simpa only [hr] using
    finite_and_finrank_eq_residueDegree_and_subsingleton_hom_shift_of_stalkEquiv
      (k := k) hp hd D.obj
        ((nonempty_linearEquiv_stalk_of_isInvertible D.obj p).map LinearEquiv.symm)

end AlgebraicGeometry.Scheme.Modules
