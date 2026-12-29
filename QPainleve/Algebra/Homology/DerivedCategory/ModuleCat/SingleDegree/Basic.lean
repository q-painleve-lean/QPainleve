/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.RankLocus
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.Module.FiniteProjective
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-! # Recognizing finite projective objects in one degree -/

public noncomputable section

open CategoryTheory TauCeti TauCeti.DerivedDeRham

universe u w w'

namespace DerivedCategory

local notation "basePoint" X:arg =>
  LocallyDiscrete.mk (Opposite.op (Opposite.op (CommAlgCat.of X X)))

variable {R S : Type u} [CommRing R] [CommRing S]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (K : DerivedCategory (ModuleCat.{u} R))

open CategoryTheory.Limits

/-- Recognize a single finite projective module from a bounded-above model. -/
theorem exists_iso_single_projective_iff_Q_obj
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) [P.IsStrictlyLE b]
    (hfin : ∀ i, Module.Finite R (P.X i)) (hproj : ∀ i, Module.Projective R (P.X i))
    (j : ℤ) (r : ℕ) :
    (∃ M : ModuleCat.{u} R,
      (CommAlgCat.finiteProjectiveOfRank R r).prop (basePoint R) M ∧
      Nonempty (Q.obj P ≅ (singleFunctor _ j).obj M)) ↔
      P.singleDegreeHomologyRankLocus j r = Set.univ := by
  have hclosed : ObjectProperty.IsClosedUnderIsomorphisms (C := ModuleCat.{u} R)
      ((CommAlgCat.finiteProjectiveOfRank R r).prop (basePoint R)) :=
    inferInstanceAs
      (((CommAlgCat.finiteProjectiveOfRank R r).prop (basePoint R)).IsClosedUnderIsomorphisms)
  erw [exists_iso_singleFunctor_iff]
  have e (i : ℤ) : (homologyFunctor _ i).obj (Q.obj P) ≅ P.homology i :=
    (homologyFunctorFactors _ i).app P
  simp only [(e _).isZero_iff, ModuleCat.isZero_iff_subsingleton,
    ((CommAlgCat.finiteProjectiveOfRank R r).prop (basePoint R)).prop_iff_of_iso (e j),
    CommAlgCat.finiteProjectiveOfRank_prop_iff, and_assoc]
  constructor
  · rintro ⟨hz, hf, hp, hr⟩
    exact P.singleDegreeHomologyRankLocus_eq_univ_of_finite_projective_homology b hproj j r hz hr
  · intro h
    obtain ⟨hz, hf, hp, hr, _⟩ :=
      P.finite_projective_homology_of_forall_mem_singleDegreeHomologyRankLocus
        hfin hproj j r fun _ _ ↦ h.symm ▸ Set.mem_univ _
    exact ⟨hz, hf, hp, hr⟩

/-- Over any commutative ring the fixed-rank condition on derived fibres
detects a single projective module in the derived category. -/
theorem singleDegreeHomologyRankLocus_eq_univ_iff (hK : IsPerfect R K) (j : ℤ) (r : ℕ) :
    K.singleDegreeHomologyRankLocus j r = Set.univ ↔
      ∃ M : ModuleCat.{u} R,
        (CommAlgCat.finiteProjectiveOfRank R r).prop (basePoint R) M ∧
        Nonempty (K ≅ (singleFunctor _ j).obj M) := by
  obtain ⟨P, a, b, _, _, hfin, hproj, ⟨e⟩⟩ := (isPerfect_iff K).mp hK
  have : P.IsKFlat :=
    CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat P b fun _ ↦ inferInstance
  rw [← (Q.obj P).singleDegreeHomologyRankLocus_eq_of_iso e,
    singleDegreeHomologyRankLocus_Q_obj,
    ← exists_iso_single_projective_iff_Q_obj P b hfin hproj]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨i⟩ ↦ ⟨e.symm ≪≫ i⟩, fun ⟨i⟩ ↦ ⟨e ≪≫ i⟩⟩

/-- The rank open represents the functor of derived base changes which
are shifts of a single finite projective module of the specified rank. -/
theorem range_subset_singleDegreeHomologyRankLocus_iff
    [HasDerivedCategory.{w'} (ModuleCat.{u} S)] (hK : IsPerfect R K) (f : R →+* S)
    (j : ℤ) (r : ℕ) :
    Set.range (PrimeSpectrum.comap f) ⊆ K.singleDegreeHomologyRankLocus j r ↔
      ∃ M : ModuleCat.{u} S,
        (CommAlgCat.finiteProjectiveOfRank S r).prop (basePoint S) M ∧
        Nonempty ((derivedExtendScalars f).obj K ≅ (singleFunctor _ j).obj M) := by
  rw [← singleDegreeHomologyRankLocus_eq_univ_iff _
    (hK.baseChange f (derivedExtendScalars f) (derivedExtendScalarsCounit f)),
    singleDegreeHomologyRankLocus_derivedExtendScalars, Set.preimage_eq_univ_iff]

end DerivedCategory
