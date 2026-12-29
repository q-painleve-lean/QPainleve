/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Surface
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Additive
import QPainleve.AlgebraicGeometry.Modules.Perfect.Coherent

/-! # The obstruction in degree minus one on a smooth surface -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

local notation "P" x:arg =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

open Order

omit [HasDerivedCategory X.Modules] in
/-- A coherent torsion sheaf receiving no maps from coherent sheaves
supported on closed points is detected by its divisor in dimension at most two. -/
theorem isZero_iff_torsionDivisor_eq_zero_of_subsingleton_hom
    [IsNoetherian X] [IrreducibleSpace X] (hX : ∀ x : X, coheight x ≤ 2)
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (ht : genericPoint X ∉ M.stalkSupport)
    (h : ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
      N.stalkSupport ⊆ closedPoints X → Subsingleton (N ⟶ M)) :
    IsZero M ↔ M.torsionDivisor ht = 0 := by
  refine ⟨M.torsionDivisor_eq_zero_of_isZero ht, fun hd ↦ ?_⟩
  have := h M (M.stalkSupport_subset_closedPoints_of_torsionDivisor_eq_zero ht hX hd)
  exact (IsZero.iff_id_eq_zero M).mpr (Subsingleton.elim _ _)

/-- For a perfect complex passing the two point tests and supported
away from the generic point, the divisor in degree minus one vanishes
exactly when the complex is concentrated in degree zero. -/
theorem isGE_zero_iff_torsionDivisorOrZero_eq_zero_of_smooth_surface
    [IsNoetherian X] [IsIntegral X] (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] (hK : isPerfect X K)
    (hs : genericPoint X ∉ cohomologySupport K)
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (K ⟶ (P x)⟦n⟧) ∧ Subsingleton (P x ⟶ K⟦n⟧)) :
    K.IsGE 0 ↔ ((homologyFunctor _ (-1)).obj K).torsionDivisorOrZero = 0 := by
  have ht (i : ℤ) : genericPoint X ∉ ((homologyFunctor _ i).obj K).stalkSupport :=
    fun hi ↦ hs (mem_cohomologySupport_iff.mpr ⟨i, hi⟩)
  obtain ⟨hge, -, hp⟩ :=
    (forall_subsingleton_hom_shift_skyscraperResidueField_iff_of_smooth_surface k hK
      (fun he ↦ ht _ (he.symm ▸ Set.mem_univ _))).mp h
  have := DCoh.mem_iff.mp (DCoh.of_isPerfect hK) (-1)
  have := DQCoh.mem_iff.mp (DQCoh.of_isPerfect hK) (-1)
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (X ↘ Spec (.of k)) (n := 2)
  have hX (x : X) : coheight x ≤ 2 :=
    WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim x).trans hdim.le)
  rw [torsionDivisorOrZero_eq (ht _),
    ← isZero_iff_torsionDivisor_eq_zero_of_subsingleton_hom hX _ (ht _) hp]
  exact isGE_succ_iff_isZero_homology K (-1)

end AlgebraicGeometry.Scheme.Modules
