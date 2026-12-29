/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Comparison
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.FiniteLocus
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-! # Proper and finite support after base change -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    (hN : ∀ V : Y.affineOpens, Module.Finite Γ(Y, V) Γ((pullback p).obj M, V))

variable {S T : Scheme.{u}} (f : X ⟶ S) {p} {q : Y ⟶ T} {g : T ⟶ S}
    (H : IsPullback p q f g)

local notation "I" => IdealSheafData.comap (annihilator M hM) p
local notation "J" => annihilator (Functor.obj (pullback p) M) hN

include H

/-- Properness over the base is preserved on the actual scheme-theoretic
support of the pulled module. -/
theorem isProper_support_of_isPullback [IsProper ((M.annihilator hM).subschemeι ≫ f)] :
    IsProper ((J).subschemeι ≫ q) := by
  have : IsProper ((I).subschemeι ≫ q) :=
    MorphismProperty.of_isPullback (P := @IsProper)
      ((M.annihilator hM).isPullback_subschemeMap_comap f H) inferInstance
  rw [← IdealSheafData.inclusion_subschemeι (comap_annihilator_le p M hM hN),
    Category.assoc]
  infer_instance

/-- The finite support locus represents finiteness of the recomputed
support over the test scheme. Only the original support must be proper. -/
theorem range_subset_finiteSupportLocus_iff_isFinite
    [IsProper ((M.annihilator hM).subschemeι ≫ f)] :
    Set.range g ⊆ M.finiteSupportLocus f ↔ IsFinite ((J).subschemeι ≫ q) := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  have := M.isProper_support_of_isPullback hM hN f H
  rw [isFinite_annihilator_comp_iff,
    M.finiteSupportLocus_of_isPullback f H _ (M.range_subschemeι_annihilator hM)]
  exact Set.preimage_eq_univ_iff.symm

end AlgebraicGeometry.Scheme.Modules
