/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Boundaries
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Resolution
public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Determinant
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Basic
import QPainleve.Algebra.Homology.Boundaries
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Biproduct

/-!
# The determinant of a generically exact complex

Write `Bᵢ` and `Zᵢ` for the boundaries and cycles. When the `Bᵢ` are vector
bundles so are the `Zᵢ`. The two short exact sequences in each degree express
the determinant of the term as the class of the torsion divisor of `Hᵢ` plus
the two boundary classes, in additive notation. In the alternating sum the
boundary contributions cancel, including at the endpoints.

The stalkwise projective dimension bound on cohomology is equivalent to this
bundle condition. This argument does not cover arbitrary finite-length
cohomology on a surface.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open DerivedCategory TauCeti
open FiniteLocallyFreeSheaf LineBundleClass

namespace AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

universe w

variable {X : Scheme.{u}} {K : CochainComplex X.Modules ℤ}

private lemma sum_eq_of_boundary_terms {G : Type*} [AddCommGroup G]
    {a b : ℤ} (hab : a ≤ b) (hs : ∀ i, i < a ∨ b < i → IsZero (K.X i))
    (hb : ∀ i, isFiniteLocallyFree X (kernel (K.homologyπ i)))
    (v : FiniteLocallyFreeSheaf X → G) (hz : ∀ E, IsZero E.obj → v E = 0)
    (f g : ℤ → G)
    (he : ∀ i, f i = g i + (v ⟨_, hb i⟩ + v ⟨_, hb (i + 1)⟩)) :
    ∑ i ∈ Finset.Icc (a - 1) b, (i.negOnePow : ℤ) • f i =
      ∑ i ∈ Finset.Icc (a - 1) b, (i.negOnePow : ℤ) • g i := by
  have hzero (i : ℤ) (hi : i < a ∨ b < i) : v ⟨_, hb i⟩ = 0 :=
    hz _ (((hs i hi).of_mono (K.iCycles i)).of_mono (kernel.ι _))
  simp only [he, smul_add]
  rw [Finset.sum_add_distrib, sum_Icc_negOnePow_smul_add (fun i ↦ v ⟨_, hb i⟩) _ _ (by lia),
    hzero (a - 1) (by lia), hzero (b + 1) (by lia), smul_zero, smul_zero, add_zero, add_zero]

/-- A strictly perfect complex with locally free boundaries has virtual rank zero
at every point outside the supports of its cohomology. -/
theorem virtualRank_eq_zero_of_boundaries (h : isStrictlyPerfect X K)
    (hb : ∀ i, isFiniteLocallyFree X (kernel (K.homologyπ i)))
    (x : X) (ht : ∀ i, x ∉ (K.homology i).stalkSupport) :
    h.virtualRank x = 0 := by
  obtain ⟨⟨a, b, hab, hs⟩, _⟩ := (isStrictlyPerfect_iff_exists_bounds K).mp h
  have hz (i : ℤ) (hi : i ∉ Finset.Icc (a - 1) b) : IsZero (K.X i) := by
    rw [Finset.mem_Icc] at hi
    exact hs _ (by lia)
  rw [h.virtualRank_eq_sum hz]
  simp only [← smul_eq_mul]
  have hzero (E : FiniteLocallyFreeSheaf X) (hE : IsZero E.obj) : (E.rank x : ℤ) = 0 := by
    rw [(isZero_obj_iff_forall_rank_eq_zero E).mp hE, Nat.cast_zero]
  refine (sum_eq_of_boundary_terms hab hs hb (fun E ↦ (E.rank x : ℤ)) hzero
    (fun i ↦ ((h.term i).rank x : ℤ)) (fun _ ↦ 0) ?_).trans (by simp)
  intro i
  let Z : FiniteLocallyFreeSheaf X := ⟨_, h.isFiniteLocallyFree_cycles_of_boundaries i (hb _)⟩
  let F : FiniteLocallyFreeSheaf X := ⟨K.X i, (isStrictlyPerfect_iff _).mp h |>.2 i⟩
  have hF : h.term i = F := ObjectProperty.FullSubcategory.ext (h.term_obj i)
  have hc := (TauCeti.kernelSequence_shortExact (K.homologyπ i)).rank_eq_of_notMem_stalkSupport
    (E := ⟨_, hb i⟩) (F := Z) (ht i)
  rw [hF, rank_apply_of_shortExact (E := Z) (G := ⟨_, hb (i + 1)⟩)
    (K.shortExact_mk_iCycles_toBoundaries (i := i) (j := i + 1) rfl), Nat.cast_add, hc, zero_add]

variable [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [HasDerivedCategory.{w} X.Modules]

private lemma determinant_term (h : isStrictlyPerfect X K)
    (hb : ∀ i, isFiniteLocallyFree X (kernel (K.homologyπ i)))
    (i : ℤ) (ht : genericPoint X ∉ (K.homology i).stalkSupport) :
    Additive.ofMul (LineBundleClass.mk (h.term i).det) =
      Scheme.CartierDivisor.weilToLineBundleClassHom X
        ((homologyFunctor X.Modules i).obj (Q.obj K)).torsionDivisorOrZero +
        (Additive.ofMul (LineBundleClass.mk (FiniteLocallyFreeSheaf.det ⟨_, hb i⟩)) +
          Additive.ofMul (LineBundleClass.mk (FiniteLocallyFreeSheaf.det ⟨_, hb (i + 1)⟩))) := by
  let Z : FiniteLocallyFreeSheaf X := ⟨_, h.isFiniteLocallyFree_cycles_of_boundaries i (hb _)⟩
  let F : FiniteLocallyFreeSheaf X := ⟨K.X i, (isStrictlyPerfect_iff _).mp h |>.2 i⟩
  have hF : h.term i = F := ObjectProperty.FullSubcategory.ext (h.term_obj i)
  have := h.isFinitePresentation_homology i
  have e : (homologyFunctor X.Modules i).obj (Q.obj K) ≅ K.homology i :=
    (homologyFunctorFactors X.Modules i).app K
  have hc := (TauCeti.kernelSequence_shortExact (K.homologyπ i)).torsionClass_eq_det
    (E := ⟨_, hb i⟩) (F := Z) ht
  have hd := mk_det_of_shortExact (E := Z) (F := F) (G := ⟨_, hb (i + 1)⟩)
    (K.shortExact_mk_iCycles_toBoundaries (i := i) (j := i + 1) rfl)
  rw [torsionDivisorOrZero_eq_of_iso e, torsionDivisorOrZero_eq ht,
    ← torsionClass_def, hc, hF, hd, ofMul_mul, ofMul_div]
  abel

/-- For a generically exact complex with vector bundle boundaries, the signed cycle of
the cohomology sheaves represents the determinant of the terms. -/
theorem derivedTorsionClass_eq_determinantClass_of_boundaries (h : isStrictlyPerfect X K)
    (hb : ∀ i, isFiniteLocallyFree X (kernel (K.homologyπ i)))
    (ht : ∀ i, genericPoint X ∉ (K.homology i).stalkSupport) :
    derivedTorsionClass (Q.obj K) = Additive.ofMul h.determinantClass := by
  obtain ⟨⟨a, b, hab, hs⟩, _⟩ := (isStrictlyPerfect_iff_exists_bounds K).mp h
  have hlo : K.IsStrictlyGE (a - 1) :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi ↦ hs _ (by lia)
  have hhi : K.IsStrictlyLE b :=
    (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi ↦ hs _ (Or.inr hi)
  have hge : (Q.obj K).IsGE (a - 1) := (isGE_Q_obj_iff _ _).mpr inferInstance
  have hle : (Q.obj K).IsLE b := (isLE_Q_obj_iff _ _).mpr inferInstance
  have hz (i : ℤ) (hi : i ∉ Finset.Icc (a - 1) b) : IsZero (K.X i) := by
    rw [Finset.mem_Icc] at hi
    exact hs _ (by lia)
  rw [derivedTorsionClass_def, derivedTorsionDivisor_def,
    homologyEulerSum_eq_sum isAdditiveOn_torsionDivisorOrZero.eq_zero_of_isZero _ (a - 1) b,
    map_sum, h.determinantClass_eq_prod hz, ofMul_prod]
  simp only [map_zsmul, ofMul_zpow]
  exact (sum_eq_of_boundary_terms hab hs hb (fun E ↦ Additive.ofMul (LineBundleClass.mk E.det))
    (fun E hE ↦ by rw [mk_det_eq_one_of_isZero hE, ofMul_one]) _ _
      (fun i ↦ h.determinant_term hb i (ht i))).symm

/-- Cohomology sheaves of stalkwise projective dimension at most one compute the
determinant via their alternating divisors. No global bundles presenting the
individual sheaves need to be supplied. -/
theorem derivedTorsionClass_eq_determinantClass (h : isStrictlyPerfect X K)
    (hd : ∀ (i : ℤ) (x : X), HasProjectiveDimensionLE
      (ModuleCat.of (X.presheaf.stalk x) ((K.homology i).presheaf.stalk x)) 1)
    (ht : ∀ i, genericPoint X ∉ (K.homology i).stalkSupport) :
    derivedTorsionClass (Q.obj K) = Additive.ofMul h.determinantClass :=
  h.derivedTorsionClass_eq_determinantClass_of_boundaries
    (h.isFiniteLocallyFree_boundaries_iff.mpr hd) ht

/-- Compute the class on any derived object given a strictly perfect representative.
The two tests are on the derived cohomology sheaves, so need only be checked once. -/
theorem derivedTorsionClass_eq_determinantClass_of_iso (h : isStrictlyPerfect X K)
    {A : DerivedCategory X.Modules} (e : A ≅ Q.obj K)
    (hd : ∀ (i : ℤ) (x : X), HasProjectiveDimensionLE (ModuleCat.of (X.presheaf.stalk x)
      (((homologyFunctor X.Modules i).obj A).presheaf.stalk x)) 1)
    (ht : ∀ i, genericPoint X ∉ ((homologyFunctor X.Modules i).obj A).stalkSupport) :
    derivedTorsionClass A = Additive.ofMul h.determinantClass := by
  let f (i : ℤ) : (homologyFunctor X.Modules i).obj A ≅ K.homology i :=
    (homologyFunctor X.Modules i).mapIso e ≪≫ (homologyFunctorFactors X.Modules i).app K
  rw [derivedTorsionClass_eq_of_iso e]
  refine h.derivedTorsionClass_eq_determinantClass ?_ fun i ↦ ?_
  · intro i x
    let l := PresheafOfModules.stalkLinearEquivCommRing x
      ((toPresheafOfModules X).mapIso (f i))
    exact @hasProjectiveDimensionLT_of_iso _ _ _ _ _ (LinearEquiv.toModuleIso l) 2 (hd i x)
  · rw [← stalkSupport_eq_of_iso (f i)]
    exact ht i

/-- Two strictly perfect representatives of the same torsion object have the
same determinant. The comparison needs no chain map between them. -/
theorem determinantClass_eq_of_iso_Q {L : CochainComplex X.Modules ℤ}
    (h : isStrictlyPerfect X K) (hL : isStrictlyPerfect X L)
    {A : DerivedCategory X.Modules} (e : A ≅ Q.obj K) (f : A ≅ Q.obj L)
    (hd : ∀ (i : ℤ) (x : X), HasProjectiveDimensionLE (ModuleCat.of (X.presheaf.stalk x)
      (((homologyFunctor X.Modules i).obj A).presheaf.stalk x)) 1)
    (ht : ∀ i, genericPoint X ∉ ((homologyFunctor X.Modules i).obj A).stalkSupport) :
    h.determinantClass = hL.determinantClass :=
  Additive.ofMul.injective ((h.derivedTorsionClass_eq_determinantClass_of_iso e hd ht).symm.trans
    (hL.derivedTorsionClass_eq_determinantClass_of_iso f hd ht))

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect
