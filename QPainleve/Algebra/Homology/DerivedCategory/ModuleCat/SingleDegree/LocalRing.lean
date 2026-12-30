/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.RankLocus
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Lift

/-! # Single-degree presentations detected by one derived fibre -/

public section

open CategoryTheory CategoryTheory.Limits ModuleCat TauCeti

universe u w w'

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (K : DerivedCategory (ModuleCat.{u} R))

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
  constructor
  · intro h
    have hz (i : ℤ) (hi : i ≠ n) : IsZero ((homologyFunctor _ i).obj L) :=
      ModuleCat.isZero_iff_subsingleton.mpr (rank_zero_iff.mp ((h i).trans (ite_eq_right hi)))
    have : L.IsLE n := (isLE_iff _ _).mpr fun i hi ↦ hz i hi.ne'
    have : L.IsGE n := (isGE_iff _ _).mpr fun i hi ↦ hz i hi.ne
    let e := LinearEquiv.ofRankEq (R := F) M ((homologyFunctor (ModuleCat F) n).obj L)
      ((h n).trans (ite_eq_left rfl)).symm
    exact ⟨(singleFunctor _ n).mapIso e.toModuleIso ≪≫ (L.isoSingleFunctorHomology n).symm⟩
  · rintro ⟨e⟩ i
    let t := (homologyFunctor _ i).mapIso e.symm
    rw [t.toLinearEquiv.rank_eq]
    split_ifs with h
    · subst i
      exact ((singleFunctorCompHomologyFunctorIso _ n).app M).toLinearEquiv.rank_eq
    · exact rank_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp
        (isZero_homologyFunctor_obj_singleFunctor_obj M h))

variable [IsLocalRing R]

open IsLocalRing in
/-- Over a local ring the closed fibre recognizes a shifted free module.
Finite presentation is imposed on cohomology, with no bound below. -/
theorem mem_singleDegreeHomologyRankLocus_closedPoint_iff
    (hb : TStructure.t.minus K)
    (hK : ∀ i, Module.FinitePresentation R ((homologyFunctor (ModuleCat R) i).obj K))
    (n : ℤ) (P : ModuleCat.{u} R) [Module.Finite R P] [Module.Free R P] :
    IsLocalRing.closedPoint R ∈ K.singleDegreeHomologyRankLocus n (Module.finrank R P) ↔
      Nonempty ((singleFunctor _ n).obj P ≅ K) := by
  let k := ResidueField R
  let D := HasDerivedCategory.standard (ModuleCat.{u} k)
  let : HasDerivedCategory (ModuleCat.{u} (R ⧸ maximalIdeal R)) := D
  let f := residue R
  let M := (extendScalars f).obj P
  have hr : Module.finrank k M = Module.finrank R P :=
    (extendScalarsAlgebraMapIso (S := k) P).toLinearEquiv.finrank_eq.trans
      Module.finrank_baseChange
  have hm := K.mem_singleDegreeHomologyRankLocus_iff_nonempty_iso f
    (p := IsLocalRing.closedPoint R) ker_residue.symm n M
  rw [hr] at hm
  rw [hm]
  let e := f.derivedExtendScalarsSingleIso P n
  constructor
  · rintro ⟨i⟩
    have : Projective P := ModuleCat.projective_of_free (Module.Free.chooseBasis R P)
    obtain ⟨j, _⟩ := surjective_derivedExtendScalars_mk_mapIso_singleFunctor
      (I := maximalIdeal R) (n := n) (P := P) (ringJacobson_eq_maximalIdeal R).ge hb hK (e ≪≫ i)
    exact ⟨j⟩
  · rintro ⟨i⟩
    exact ⟨e.symm ≪≫ (derivedExtendScalars f).mapIso i⟩

end DerivedCategory
