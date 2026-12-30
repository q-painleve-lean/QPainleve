/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.TorsionDivisor
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.ProjectiveDimension

/-! # Boundaries and point sheaves on surfaces -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

section

variable {X : Scheme.{u}}
variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    {K : CochainComplex X.Modules ℤ}

include k in
/-- Pointwise test for the vector bundle boundaries on a smooth surface.
It is enough to test ordinary maps into the individual cohomology sheaves. -/
theorem isFiniteLocallyFree_boundaries_iff_subsingleton_hom_skyscraperResidueField
    (h : isStrictlyPerfect X K) :
    (∀ i, isFiniteLocallyFree X (kernel (K.homologyπ i))) ↔
      ∀ (i : ℤ) (x : X), IsClosed ({x} : Set X) →
        Subsingleton (skyscraperResidueField x ⟶ K.homology i) := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  rw [h.isFiniteLocallyFree_boundaries_iff]
  refine forall_congr' fun i ↦ ?_
  have := h.isFinitePresentation_homology i
  exact stalk_hasProjectiveDimensionLE_one_iff_subsingleton_hom_skyscraperResidueField k _

end

universe w

open DerivedCategory

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [HasDerivedCategory.{w} X.Modules] {K : CochainComplex X.Modules ℤ}
    {M : X.Modules} [M.IsQuasicoherent] [M.IsFiniteType]

/-- On a projective surface, trivial determinant and Euler characteristic one
detect the graph of a rational point among coherent torsion sheaves. -/
theorem graphLineProperty_iff_determinantClass_eq_one_and_lengthEulerChar_eq_one
    (h : isStrictlyPerfect X K) {i : ℤ} (e : Q.obj K ≅ (singleFunctor X.Modules i).obj M)
    (ht : genericPoint X ∉ M.stalkSupport)
    (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (hd : topologicalKrullDim X = 2) :
    (X ↘ Spec (.of k)).graphLineProperty (Core.mk M) ↔
      h.determinantClass = 1 ∧ lengthEulerChar k M = 1 := by
  rw [M.graphLineProperty_iff_torsionClass_eq_zero_and_lengthEulerChar_eq_one ht k hd,
    ← Additive.ofMul.injective.eq_iff (a := h.determinantClass) (b := 1),
    h.ofMul_determinantClass_eq_smul_torsionClass e ht, ofMul_one,
    i.negOnePow.isUnit.smul_eq_zero]

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect
