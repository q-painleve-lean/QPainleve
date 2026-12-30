/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.DepthAtPoint
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.RingTheory.RegularLocalRing.AuslanderBuchsbaum.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-! # The closed-point test for projective dimension on a smooth surface -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open CategoryTheory.Abelian Order

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Over a smooth surface a coherent sheaf has stalkwise projective dimension
at most one precisely when it contains no closed-point skyscraper. -/
theorem stalk_hasProjectiveDimensionLE_one_iff_subsingleton_hom_skyscraperResidueField
    (k : Type u) [Field k] [X.Over (Spec (.of k))] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    (∀ x : X, HasProjectiveDimensionLE
      (ModuleCat.of (X.presheaf.stalk x) (M.presheaf.stalk x)) 1) ↔
    ∀ x : X, IsClosed ({x} : Set X) → Subsingleton (skyscraperResidueField x ⟶ M) := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 2).mp inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian f
  apply forall_congr'
  intro x
  have := isRegularLocalRing_stalk_of_smooth f x
  have := M.finite_stalk x
  by_cases hx : IsClosed ({x} : Set X)
  · simp only [hx, true_implies]
    rw [← stalkDepth_pos_iff_subsingleton_hom_skyscraperResidueField M hx,
      stalkDepth_def, pos_iff_ne_zero,
      ← ModuleCat.projectiveDimension_lt_ringKrullDim_iff_depth_ne_zero, hd x hx]
    exact (projectiveDimension_lt_iff (n := 2)).symm
  have : Nonempty X := ⟨x⟩
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := 2) f
  have hlt : coheight x < (2 : ℕ) := not_le.mp fun h ↦
    hx (TauCeti.isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight hdim.le h)
  refine iff_of_true ((projectiveDimension_lt_iff (n := 2)).mp
    ((ModuleCat.projectiveDimension_le_ringKrullDim _).trans_lt ?_)) (fun h ↦ (hx h).elim)
  rw [ringKrullDim_stalk_eq_coheight]
  exact WithBot.coe_lt_coe.mpr hlt

end AlgebraicGeometry.Scheme.Modules
