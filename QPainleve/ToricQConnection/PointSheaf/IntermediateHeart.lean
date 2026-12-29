/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived
public import QPainleve.Algebra.Homology.DerivedCategory.Intermediate
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Weight
public import QPainleve.ToricQConnection.PointSheaf.WeightedEuler

/-!
# Point sheaves in an intermediate heart

Consider a triangulated subcategory of the derived category of sheaves
with the induced standard t-structure, and an intermediate heart in degrees
`[-1,0]`. For a point sheaf all subobjects in this heart are ordinary sheaves.
Conversely the lower truncation is a genuine subobject. Its signed Euler
characteristic detects the obstruction to being a point sheaf.

We use the weight signs on the two truncations of the object under test.
No sign hypothesis on all complexes in the ambient derived category is needed.
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory DerivedCategory.TStructure
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe w u

namespace QPainleve.ToricQConnection

variable {X : Scheme.{u}} [IsIntegral X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [HasDerivedCategory.{w} X.Modules]
    (k : Type u) [Field k] [X.Over (Spec (.of k))] (H : LineBundleClass X) (d : ℤ)
    {D : ObjectProperty (DerivedCategory X.Modules)} [D.IsTriangulated]
    [D.HasInducedTStructure t] {v : Triangulated.TStructure D.FullSubcategory}

local notation "χ" E:arg => derivedLengthEulerChar k E
local notation "r" E:arg => derivedWeightedEulerChar k H d E

section

variable [IsNoetherian X]

/-- Subobjects whose weight is strictly between zero and `d` must have
nonpositive Euler characteristic. A monomorphism is taken in the heart. -/
def passesEulerTest (K : v.heart.FullSubcategory) : Prop :=
  ∀ ⦃A : v.heart.FullSubcategory⦄ (i : A ⟶ K), Mono i →
    r A.obj.obj ∈ Set.Ioo 0 d → χ A.obj.obj ≤ 0

omit [D.HasInducedTStructure t] in
/-- Express the Euler test in terms of monomorphisms in the heart. -/
theorem passesEulerTest_iff (K : v.heart.FullSubcategory) :
    passesEulerTest k H d K ↔
      ∀ ⦃A : v.heart.FullSubcategory⦄ (i : A ⟶ K), Mono i →
        r A.obj.obj ∈ Set.Ioo 0 d → χ A.obj.obj ≤ 0 := by rfl

end

variable {H d} (hX : topologicalKrullDim X = 2) [X.IsProjectiveOver k]
    (hH : H.IsNef k (X ↘ Spec (.of k)))
    (h : v.IsIntermediate (D.tStructure t) 0)
    (K : v.heart.FullSubcategory)

include hX hH h in
/-- Each subobject of an ordinary sheaf is ordinary, so the nef inequality
for its effective curve class gives the test. -/
theorem passesEulerTest_of_isGE_zero [K.obj.obj.IsGE 0] :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    passesEulerTest k H d K := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  intro A i hi hw
  have : (D.tStructure t).IsGE K.obj 0 :=
    (D.tStructure_isGE_iff t _ 0).mpr inferInstance
  have : A.obj.obj.IsGE 0 := (D.tStructure_isGE_iff t _ 0).mp (h.isGE_of_mono i)
  have := h.isLE_obj_obj A
  let e := isoSingleFunctorHomology A.obj.obj 0
  rw [derivedWeightedEulerChar_eq_of_iso k H d e] at hw
  rw [derivedLengthEulerChar_eq_of_iso k e]
  by_cases hA : coherentTorsion X ((homologyFunctor X.Modules 0).obj A.obj.obj)
  · obtain ⟨_, _, hM⟩ := coherentTorsion_iff.mp hA
    rw [derivedWeightedEulerChar_singleFunctor_zero k H d hM] at hw
    simpa using lengthEulerChar_nonpos_of_weightedEulerChar_lt k _ hM hX hH (hw.1.trans hw.2) hw.2
  · rw [derivedWeightedEulerChar_eq_of_derivedTorsionClass_eq_zero k H d
      (derivedTorsionClass_singleFunctor_eq_zero 0 hA)] at hw
    by_contra! hχ
    exact hw.2.not_ge (le_mul_of_one_le_right (hw.1.trans hw.2).le (by lia))

include hX hH h in
/-- **Point-sheaf criterion in an intermediate heart.** Assume the lower
truncation has positive weight if nonzero and the upper truncation has
nonnegative weight, with the Euler and effectivity conditions at weight zero.
Then the complex is a graph line exactly when its `derivedTorsionClass` vanishes, its
`derivedLengthEulerChar` is one, and it passes the test on subobjects in the heart. -/
theorem derivedGraphLineProperty_iff_of_isIntermediate
    (hK : homologyIn (coherentTorsion X) K.obj.obj)
    (hd : 0 < d)
    (hl : letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
          let L := (h.truncation.obj K).X₁.obj.obj
          ¬IsZero L → 0 < r L)
    (hu : letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
          0 ≤ derivedWeightedEulerChar k H d (h.truncation.obj K).X₃.obj.obj)
    (hs : letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
          let U := (h.truncation.obj K).X₃.obj.obj
          r U = 0 → 0 ≤ χ U ∧ (χ U = 0 → -derivedTorsionClass U ∈ X.effectiveClasses)) :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    (X ↘ Spec (.of k)).derivedGraphLineProperty K.obj.obj ↔
      derivedTorsionClass K.obj.obj = 0 ∧ χ K.obj.obj = 1 ∧ passesEulerTest k H d K := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  dsimp only at hl hu hs ⊢
  have hge := h.isGE_obj_obj K
  have hle := h.isLE_obj_obj K
  have hK := (homologyIn_iff _).mp hK
  obtain ⟨_, _, hF⟩ := coherentTorsion_iff.mp (hK (-1))
  obtain ⟨_, _, hM⟩ := coherentTorsion_iff.mp (hK 0)
  have eL : (h.truncation.obj K).X₁.obj.obj ≅
      (singleFunctor X.Modules (-1)).obj ((homologyFunctor X.Modules (-1)).obj K.obj.obj) :=
    h.truncationπ₁IsoSingleFunctor.app K
  have eU : (h.truncation.obj K).X₃.obj.obj ≅
      (singleFunctor X.Modules 0).obj ((homologyFunctor X.Modules 0).obj K.obj.obj) :=
    h.truncationπ₃IsoSingleFunctor.app K
  have hrL := (derivedWeightedEulerChar_eq_of_iso k H d eL).trans
    (derivedWeightedEulerChar_singleFunctor k H d hX.le (-1) hF)
  rw [show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_one_smul] at hrL
  have hrU := (derivedWeightedEulerChar_eq_of_iso k H d eU).trans
    (derivedWeightedEulerChar_singleFunctor_zero k H d hM)
  rw [hrU] at hu hs
  rw [derivedLengthEulerChar_eq_of_iso k eU, derivedTorsionClass_eq_of_iso eU,
    derivedTorsionClass_singleFunctor 0 hM] at hs
  simp only [derivedLengthEulerChar_singleFunctor, Int.negOnePow_zero, Units.val_one,
    one_smul] at hs
  have he := isZero_and_graphLineProperty_iff k _ hM hX hH hF hd (fun hn ↦ by
    have hz : ¬IsZero (h.truncation.obj K).X₁.obj.obj := fun hz ↦ hn
      (IsZero.of_full_of_faithful_of_isZero (singleFunctor X.Modules (-1)) _ (hz.of_iso eL.symm))
    exact neg_pos.mp (hrL ▸ hl hz)) hu hs
  obtain ⟨_, _, hF'⟩ := coherentTorsion_iff.mp (hK (0 - 1))
  rw [Scheme.Hom.derivedGraphLineProperty_iff, and_iff_right hle,
    derivedTorsionClass_eq_smul_sub 0 hM hF', derivedLengthEulerChar_eq_smul_sub k K.obj.obj 0,
    Int.negOnePow_zero, Units.val_one, one_smul, one_smul, sub_eq_zero]
  constructor
  · rintro ⟨h₀, hg⟩
    obtain ⟨hc, hχ, -⟩ := he.mp ⟨isZero_of_isGE K.obj.obj 0 (-1) (by decide), hg⟩
    exact ⟨hc, hχ, passesEulerTest_of_isGE_zero k hX hH h K⟩
  · rintro ⟨hc, hχ, ht⟩
    have hd' := ht (h.truncation.obj K).f (h.shortExact_truncation K).mono_f
    rw [hrL, derivedLengthEulerChar_eq_of_iso k eL] at hd'
    obtain ⟨hz, hg⟩ := he.mpr ⟨hc, hχ, by simpa using hd'⟩
    refine ⟨(isGE_iff K.obj.obj 0).mpr fun i hi ↦ ?_, hg⟩
    rcases (show i = -1 ∨ i < -1 by lia) with rfl | hi'
    · exact hz
    · exact isZero_of_isGE K.obj.obj (0 - 1) i (by lia)

end QPainleve.ToricQConnection
