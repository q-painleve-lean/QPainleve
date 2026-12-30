/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.RankLocus
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.Module.FiniteProjective
public import QPainleve.Algebra.Homology.DerivedCategory.Homology.SingleDegree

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

/-- Over any field above a point, membership in the single-degree rank locus
is equivalent to a presentation by a given vector space of that dimension.
The complex need not be perfect. -/
theorem mem_singleDegreeHomologyRankLocus_iff_nonempty_iso {F : Type u} [Field F]
    [HasDerivedCategory.{w'} (ModuleCat.{u} F)] (f : R →+* F)
    {p : PrimeSpectrum R} (hp : p.asIdeal = RingHom.ker f)
    (n : ℤ) (M : ModuleCat.{u} F) [Module.Finite F M] :
    p ∈ K.singleDegreeHomologyRankLocus n (Module.finrank F M) ↔
      Nonempty ((singleFunctor _ n).obj M ≅ (derivedExtendScalars f).obj K) := by
  rw [mem_singleDegreeHomologyRankLocus_iff K f hp]
  let L := (derivedExtendScalars f).obj K
  simp only [fieldHomologyRank_eq, Module.finrank_eq_rank]
  rw [Iso.nonempty_iso_symm, nonempty_iso_singleFunctor_iff]
  constructor
  · intro h
    let e := LinearEquiv.ofRankEq (R := F) ((homologyFunctor (ModuleCat F) n).obj L) M
      ((h n).trans (ite_eq_left rfl))
    exact ⟨fun i hi ↦ ModuleCat.isZero_iff_subsingleton.mpr
      (rank_zero_iff.mp ((h i).trans (ite_eq_right hi))), ⟨e.toModuleIso⟩⟩
  · rintro ⟨hz, ⟨e⟩⟩ i
    split_ifs with h
    · subst i
      exact e.toLinearEquiv.rank_eq
    · exact rank_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp (hz i h))

/-- Recognize a single finite projective module from a bounded-above model. -/
theorem exists_iso_single_projective_iff_Q_obj
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ) [P.IsStrictlyLE b]
    (hfin : ∀ i, Module.Finite R (P.X i)) (hproj : ∀ i, Module.Projective R (P.X i))
    (j : ℤ) (r : ℕ) :
    (∃ M : ModuleCat.{u} R,
      (CommAlgCat.finiteProjectiveOfRank R r).prop (basePoint R) M ∧
      Nonempty (Q.obj P ≅ (singleFunctor _ j).obj M)) ↔
      P.singleDegreeHomologyRankLocus j r = Set.univ := by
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
