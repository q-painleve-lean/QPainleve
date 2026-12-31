/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.TorusLocalization
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Period.BaseChange
import QPainleve.RingTheory.AlgebraicIndependent.Uncountable
import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial

/-!
# Evaluation at algebraically independent centres

Characterizes injectivity of evaluation on the localized center ring via algebraic independence
of center parameters and establishes existence of injective admissible center points over
uncountable fields.
-/

public section

open TauCeti TauCeti.SplitTorus Multiplicative

namespace QPainleve.CharacterTorus.Period

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Evaluation on the centre torus is injective exactly when the images
of the coordinate units are algebraically independent. -/
theorem injective_iff_algebraicIndependent_centers [Finite ι]
    (f : AddMonoidAlgebra k (ι → ℤ) →ₐ[k] A) :
    Function.Injective f ↔ AlgebraicIndependent k fun i ↦ f (centers k ι i) := by
  classical
  let e := AddMonoidAlgebra.domCongr k k (Finsupp.linearEquivFunOnFinite ℤ ℤ ι).toAddEquiv
  rw [← e.toEquiv.injective_comp f]
  change Function.Injective (f.comp e.toAlgHom) ↔ _
  rw [LaurentRing.injective_iff_algebraicIndependent]
  have hx (i : ι) : e (LaurentRing.X i) = centers k ι i := by
    rw [centers_apply, val_groupAlgebraUnit, LaurentRing.X_def]
    exact (AddMonoidAlgebra.domCongr_single _ _ _).trans
      (congrArg (fun m ↦ AddMonoidAlgebra.single m (1 : k)) (Finsupp.equivFunOnFinite_single i 1))
  simp [hx]

variable {N : Type*} [AddCommGroup N] [Fintype ι] (v : ι → N)

/-- Algebraic independence of the centres separates all signed periods,
with no spanning or saturation condition on the rays. -/
theorem periodMap_injective_of_algebraicIndependent [Nontrivial k] {t : ι → Aˣ}
    (ht : AlgebraicIndependent k fun i ↦ (t i : A)) :
    Function.Injective (periodMap v t) := by
  let f := (algHomCharEquiv k (A := A) (ι → ℤ)).symm (freeAbelianPiCharEquiv.symm t)
  have he : (fun i ↦ Units.map f.toMonoidHom (centers k ι i)) = t := by
    rw [map_centers]
    simp [f]
  have hf : Function.Injective f := by
    apply (injective_iff_algebraicIndependent_centers f).mpr
    rw [← he] at ht
    exact ht
  have hp := periodMap_map_centers k v f
  rw [← map_centers, he] at hp
  rw [← hp]
  exact (Units.map_injective (f := f.toMonoidHom) hf).comp (periodMap_centers_injective k v)

variable {d : LinearMap.ker (Fintype.linearCombination ℤ v)}
  {roots : Set (LinearMap.ker (Fintype.linearCombination ℤ v))}

/-- An admissible point of the localized centre torus detects equality of
regular functions precisely when its centres are algebraically independent.
The condition on exponents guarantees that localization is injective. -/
theorem centerRing_injective_iff (h : 0 ∉ excluded d roots)
    (f : CenterRing k v d roots →ₐ[k] A) :
    Function.Injective f ↔
      AlgebraicIndependent k fun i ↦ ((centerPointsEquiv k v d roots f).val i : A) := by
  let g := f.comp (Algebra.algHom k (AddMonoidAlgebra k (ι → ℤ)) (CenterRing k v d roots))
  have he (i : ι) : ((centerPointsEquiv k v d roots f).val i : A) = g (centers k ι i) := by
    rw [centerPointsEquiv_apply]
    rfl
  simp only [he, ← injective_iff_algebraicIndependent_centers]
  have hi := IsLocalization.injective (CenterRing k v d roots)
    (centerRing_denominators_le_nonZeroDivisors k v h)
  refine ⟨fun hf ↦ hf.comp hi, fun hg ↦ ?_⟩
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (denominators d roots (periodMap v (centers k ι))) f.toRingHom).mpr
  exact fun x y ↦ hi.eq_iff.trans hg.eq_iff.symm

variable {K : Type*} [Field K] [Algebra k K]

/-- Independently chosen centres factor through the admissible locus as
long as no denominator is identically zero. The resulting point detects
equality of functions on the entire localized ring. -/
theorem exists_injective_centerPoint (h : 0 ∉ excluded d roots)
    {t : ι → Kˣ} (ht : AlgebraicIndependent k fun i ↦ (t i : K)) :
    ∃ f : CenterRing k v d roots →ₐ[k] K, Function.Injective f ∧
      (centerPointsEquiv k v d roots f).val = t := by
  have := (algebraMap k K).domain_nontrivial
  have hp := periodMap_injective_of_algebraicIndependent v ht
  have ha := (admissible_iff_zero_notMem_excluded hp d roots).mpr h
  obtain ⟨f, hf⟩ := (centerPointsEquiv k v d roots).surjective ⟨t, ha⟩
  refine ⟨f, (centerRing_injective_iff v h f).mpr ?_, by rw [hf]⟩
  rw [hf]
  exact ht

/-- Over an uncountable extension of a countable domain, the only
obstruction to an injective point is an excluded zero exponent. -/
theorem exists_injective_centerPoint_iff (K : Type*) [Field K] [Uncountable K]
    [Countable k] [Algebra k K] [FaithfulSMul k K] :
    (∃ f : CenterRing k v d roots →ₐ[k] K, Function.Injective f) ↔
      0 ∉ excluded d roots := by
  constructor
  · rintro ⟨f, _⟩ h
    have hu := (admissible_def _ _ _).mp (centerPointsEquiv k v d roots f).property 0 h
    simp [binomial_def] at hu
  · intro h
    obtain ⟨i, hi⟩ := Countable.exists_injective_nat ι
    obtain ⟨t, ht⟩ := exists_algebraicIndependent_units_of_uncountable k K
      ((⟨i, hi⟩ : ι ↪ ℕ).trans (Infinite.natEmbedding K))
    obtain ⟨f, hi, -⟩ := exists_injective_centerPoint v h ht
    exact ⟨f, hi⟩

end QPainleve.CharacterTorus.Period
