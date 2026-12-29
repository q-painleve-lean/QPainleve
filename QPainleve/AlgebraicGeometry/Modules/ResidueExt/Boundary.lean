/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Skyscraper
public import QPainleve.Algebra.Homology.DerivedCategory.Ext.Evaluation
public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Tensor

/-! # Evaluating a geometric boundary at a closed point -/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Pretriangulated
open MonoidalCategory DerivedCategory

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
  [IsLocallyNoetherian X] [HasDerivedCategory.{v} X.Modules]
  {p : X} (hp : IsClosed {p}) {D : X.Modules} [D.IsQuasicoherent]

local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "P" => (Functor.obj F (skyscraperResidueField p))

/-- The nonzero local class defined by a boundary computes its evaluation
on sections of every sheaf whose twist is quasi-coherent. -/
theorem exists_ne_zero_residueExtTensorEvaluation_eq_evaluation
    {δ : P ⟶ ((F).obj D)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧} (hδ : δ ≠ 0) :
    ∃ η : residueExt k p D 2, η ≠ 0 ∧
      ∀ (M : X.Modules) [(D ⊗ M).IsQuasicoherent] (s : Γ(M, ⊤)),
        residueExtTensorEvaluation k p D M η s =
          skyscraperResidueFieldHomShiftLinearEquiv k hp (D ⊗ M) 2
            (HomShift.evaluation k ((F).obj (D ⊗ M)) δ ((F).map (tensorWithSection D s))) := by
  obtain ⟨η, hη, he⟩ :=
    Ext.exists_ne_zero_hom_comp_mk₀_eq_evaluation.{_, _, u} k δ hδ
  let e := skyscraperResidueFieldExtAddEquiv hp D 2
  refine ⟨e η, (map_ne_zero_iff e e.injective).mpr hη, ?_⟩
  intro M _ s
  rw [← he, skyscraperResidueFieldHomShiftLinearEquiv_hom,
    skyscraperResidueFieldExtLinearEquiv_apply, skyscraperResidueFieldExtAddEquiv_comp_mk₀]
  exact residueExtTensorEvaluation_apply k p D M (e η) s

end AlgebraicGeometry.Scheme.Modules
