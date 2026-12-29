/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.DepthAtPoint
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import QPainleve.Algebra.Category.ModuleCat.Depth
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-! # The closed-point test for projective dimension on a smooth surface -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open CategoryTheory.Abelian Order

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {x : X}

/-- A coherent sheaf has no point subobject at a closed point exactly when
the stalk has positive depth. -/
theorem stalkDepth_pos_iff_subsingleton_hom_skyscraperResidueField [IsLocallyNoetherian X]
    (M : X.Modules) [M.IsQuasicoherent] (hx : IsClosed ({x} : Set X)) :
    0 < M.stalkDepth x ↔ Subsingleton (skyscraperResidueField x ⟶ M) := by
  have he := stalkDepth_eq_iff_ext_skyscraperResidueField (M := M) (n := 0) hx
  simpa only [Nat.cast_zero, Nat.not_lt_zero, IsEmpty.forall_iff, forall_const, and_true,
    (Ext.addEquiv₀.{u} (X := skyscraperResidueField x) (Y := M)).toEquiv.nontrivial_congr,
    not_nontrivial_iff_subsingleton, ← pos_iff_ne_zero] using not_congr he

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
      stalkDepth_def, ModuleCat.hasProjectiveDimensionLE_one_iff_depth_pos _ (hd x hx)]
  have : Nonempty X := ⟨x⟩
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := 2) f
  have hb (y : X) : coheight y ≤ (2 : ℕ) :=
    WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim y).trans_eq hdim)
  have he : coheight x ≠ (2 : ℕ) := fun he ↦ hx
    (TauCeti.isClosed_singleton_of_forall_coheight_le_of_coheight_eq hb he)
  have hle : coheight x ≤ 1 := by
    have hl := (hb x).lt_of_ne he
    generalize coheight x = n at hl ⊢
    cases n with
    | top => simp at hl
    | coe n =>
      norm_cast at hl ⊢
      lia
  refine iff_of_true ((projectiveDimension_le_iff _ _).mp
    (ModuleCat.projectiveDimension_le_ringKrullDim _ |>.trans ?_)) (fun h ↦ (hx h).elim)
  rw [ringKrullDim_stalk_eq_coheight]
  exact_mod_cast hle

end AlgebraicGeometry.Scheme.Modules
