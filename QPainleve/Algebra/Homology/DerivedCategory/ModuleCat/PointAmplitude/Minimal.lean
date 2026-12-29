/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Minimal.Residue
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.PointAmplitude.Field
public import QPainleve.Algebra.Homology.TorsionFree
import TauCeti.Algebra.Homology.ModuleCat.Minimal.Retract

/-! # Minimal representatives with the support of the derived residue fibre -/

public section

open CategoryTheory Limits TauCeti TauCeti.DerivedDeRham DerivedCategory IsLocalRing

universe u w

variable {R : Type u} [CommRing R] [IsLocalRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {K : DerivedCategory (ModuleCat.{u} R)}

namespace TauCeti.DerivedDeRham.IsPerfect

/-- Over a local ring the ranks in a minimal finite free model of a perfect
complex are the dimensions of its derived residue fibre in all degrees. -/
theorem exists_isMinimal_rank_eq_fieldHomologyRank (hK : IsPerfect R K) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧ P.IsMinimal ∧
      (∀ i, Module.Free R (P.X i)) ∧ (∀ i, Module.Finite R (P.X i)) ∧
      Nonempty (Q.obj P ≅ K) ∧
      ∀ i, Module.rank R (P.X i) = K.fieldHomologyRank (algebraMap R (ResidueField R)) i := by
  obtain ⟨C, a, b, _, _, hfin, hproj, ⟨e⟩⟩ := (isPerfect_iff K).mp hK
  obtain ⟨P, f, hP, _, h₁, h₂, hf⟩ := CochainComplex.exists_isMinimal_homotopyEquiv C a b
  have := (isIso_Q_map_iff_quasiIso _ f.hom).mpr f.quasiIso_hom
  refine ⟨P, a, b, h₁, h₂, hP, fun i ↦ (hf i).1, fun i ↦ (hf i).2,
    ⟨asIso (Q.map f.hom) ≪≫ e⟩, ?_⟩
  let := HasDerivedCategory.standard (ModuleCat.{u} (ResidueField R))
  let r := algebraMap R (ResidueField R)
  have := CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat C b fun _ ↦
    inferInstance
  intro i
  have := (hf i).1
  have := (hf i).2
  have := ((hK.of_iso e.symm).baseChange r (derivedExtendScalars r)
    (derivedExtendScalarsCounit r)).moduleFinite_homology i
  rw [← fieldHomologyRank_eq_of_iso _ e, fieldHomologyRank_eq, ← Module.finrank_eq_rank,
    ← Module.finrank_eq_rank, hP.finrank_X_eq_finrank_homology_derivedExtendScalars f i]

/-- Over a local ring the residual ranks outside a prescribed set of degrees
vanish if and only if a perfect complex has a bounded finite free minimal
model supported on that set. -/
theorem exists_isMinimal_iff_fieldHomologyRank_eq_zero
    (hK : IsPerfect R K) (S : Set ℤ) :
    (∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ),
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧ P.IsMinimal ∧
      (∀ i, Module.Free R (P.X i)) ∧ (∀ i, Module.Finite R (P.X i)) ∧
      Nonempty (Q.obj P ≅ K) ∧ ∀ i, i ∉ S → IsZero (P.X i)) ↔
      ∀ i, i ∉ S → K.fieldHomologyRank (algebraMap R (ResidueField R)) i = 0 := by
  constructor
  · rintro ⟨P, a, b, _, _, _, hf, _, ⟨e⟩, h⟩ i hi
    have := P.isKFlat_of_boundedAbove_flat_moduleCat b fun _ ↦ inferInstance
    rw [← fieldHomologyRank_eq_of_iso _ e, fieldHomologyRank_Q_obj, rank_zero_iff]
    apply ModuleCat.isZero_iff_subsingleton.mp
    exact ShortComplex.isZero_homology_of_isZero_X₂ _
      ((ModuleCat.extendScalars (algebraMap R (ResidueField R))).map_isZero (h i hi))
  · intro h
    obtain ⟨P, a, b, ha, hb, hm, hf, hfin, e, hr⟩ :=
      hK.exists_isMinimal_rank_eq_fieldHomologyRank
    refine ⟨P, a, b, ha, hb, hm, hf, hfin, e, fun i hi ↦ ?_⟩
    rw [ModuleCat.isZero_iff_subsingleton, ← Module.finrank_eq_zero_iff_of_free R,
      ← Nat.cast_eq_zero (R := Cardinal.{u}), Module.finrank_eq_rank, hr, h i hi]

/-- A perfect complex over a local ring has Tor amplitude `[a,b]` exactly
when its derived residue fibre is supported on that interval. -/
theorem torAmplitude_iff_fieldHomologyRank_eq_zero (hK : IsPerfect R K) (a b : ℤ) :
    torAmplitude (ModuleCat R) a b K ↔
      ∀ i, i ∉ Set.Icc a b → K.fieldHomologyRank (algebraMap R (ResidueField R)) i = 0 := by
  constructor
  · intro h i hi
    exact K.fieldHomologyRank_eq_zero_of_torAmplitude h _ i hi
  · intro h
    obtain ⟨P, _, _, _, _, _, hf, _, ⟨e⟩, hz⟩ :=
      (hK.exists_isMinimal_iff_fieldHomologyRank_eq_zero _).mpr h
    have := (CochainComplex.isStrictlyGE_iff P a).mpr fun i hi ↦ hz i fun h ↦ hi.not_ge h.1
    have := (CochainComplex.isStrictlyLE_iff P b).mpr fun i hi ↦ hz i fun h ↦ hi.not_ge h.2
    exact (torAmplitude _ a b).prop_of_iso e (torAmplitude_Q_obj_of_flat P)

/-- A missing degree in the residue fibre is also missing in cohomology. -/
theorem isZero_homology_of_fieldHomologyRank_eq_zero (hK : IsPerfect R K) (i : ℤ)
    (h : K.fieldHomologyRank (algebraMap R (ResidueField R)) i = 0) :
    IsZero ((homologyFunctor _ i).obj K) := by
  obtain ⟨P, _, _, _, _, _, _, _, ⟨e⟩, hz⟩ :=
    (hK.exists_isMinimal_iff_fieldHomologyRank_eq_zero {i}ᶜ).mpr (by simpa)
  exact IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ (P.sc i) (hz i (by simp)))
    ((homologyFunctor _ i).mapIso e.symm ≪≫ (homologyFunctorFactors _ i).app P)

/-- A gap in the residue fibre makes the next cohomology torsion-free. -/
theorem isTorsionFree_homology_of_fieldHomologyRank_prev_eq_zero (hK : IsPerfect R K) (a : ℤ)
    (h : K.fieldHomologyRank (algebraMap R (ResidueField R)) (a - 1) = 0) :
    Module.IsTorsionFree R ((homologyFunctor (ModuleCat R) a).obj K) := by
  obtain ⟨P, _, _, _, _, _, hf, _, ⟨e⟩, hz⟩ :=
    (hK.exists_isMinimal_iff_fieldHomologyRank_eq_zero {a - 1}ᶜ).mpr (by simpa)
  have : Module.IsTorsionFree R ((HomologicalComplex.homologyFunctor
      (ModuleCat R) (.up ℤ) a).obj P) :=
    P.isTorsionFree_homology_of_d_eq_zero (a - 1) a (by simp) ((hz _ (by simp)).eq_of_src _ _)
  let j :=
    ((homologyFunctor _ a).mapIso e.symm ≪≫ (homologyFunctorFactors _ a).app P).toLinearEquiv
  exact j.injective.moduleIsTorsionFree _ (map_smul j)

end TauCeti.DerivedDeRham.IsPerfect
