/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Homology.EulerCharacteristic.HomologySequence
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# Alternating cohomology sums on a weak Serre subcategory

An invariant additive only on a class of objects `P` need not descend from the
Grothendieck group of the ambient category. To prove triangle additivity, rotate
a mapping cone triangle and apply additivity for a short exact sequence of
complexes. Only the cohomology objects have to satisfy `P`.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated TauCeti

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {G : Type*} [AddCommGroup G] {K L : DerivedCategory C}

/-- The alternating sum of the values of `v` on cohomology. As for `finsum`, the value
is zero if the nonzero summands are not finitely supported. -/
def homologyEulerSum (v : C → G) (K : DerivedCategory C) : G :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • v ((homologyFunctor C i).obj K)

/-- Expand the alternating sum over all cohomological degrees. -/
theorem homologyEulerSum_def (v : C → G) (K : DerivedCategory C) :
    homologyEulerSum v K = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • v ((homologyFunctor C i).obj K) := by rfl

variable {v : C → G} (hz : ∀ {M}, IsZero M → v M = 0)

section

variable {P : ObjectProperty C} (heP : ∀ {M N}, (M ≅ N) → P M → v M = v N)

include heP

theorem homologyEulerSum_eq_of_iso (e : K ≅ L) (hK : homologyIn P K) :
    homologyEulerSum v K = homologyEulerSum v L :=
  finsum_congr fun i ↦ congrArg ((i.negOnePow : ℤ) • ·)
    (heP ((homologyFunctor C i).mapIso e) ((homologyIn_iff K).mp hK i))

theorem homologyEulerSum_shift_one (hK : homologyIn P K) :
    homologyEulerSum v (K⟦(1 : ℤ)⟧) = -homologyEulerSum v K := by
  refine Eq.trans ?_ (finsum_negOnePow_smul_add_one fun i ↦ v ((homologyFunctor C i).obj K))
  refine finsum_congr fun i ↦ congrArg ((i.negOnePow : ℤ) • ·) ?_
  exact (heP (((homologyFunctor C 0).shiftIso 1 i (i + 1) (by lia)).app K).symm
    ((homologyIn_iff K).mp hK (i + 1))).symm

end

theorem isZero_homologyFunctor_obj_of_notMem_Icc (K : DerivedCategory C) (a b : ℤ)
    [K.IsGE a] [K.IsLE b] {i : ℤ} (hi : i ∉ Finset.Icc a b) :
    IsZero ((homologyFunctor C i).obj K) := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
  exact hi.elim (fun h ↦ isZero_of_isGE K a i h) (fun h ↦ isZero_of_isLE K b i h)

include hz in
/-- A finite computation using cohomological bounds. -/
theorem homologyEulerSum_eq_sum (K : DerivedCategory C) (a b : ℤ) [K.IsGE a] [K.IsLE b] :
    homologyEulerSum v K =
      ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) • v ((homologyFunctor C i).obj K) := by
  rw [← finiteEulerSum_def]
  refine (finiteEulerSum_eq_finsum (fun i ↦ v ((homologyFunctor C i).obj K))
    (s := Finset.Icc a b) fun _ hi ↦ hz
      (isZero_homologyFunctor_obj_of_notMem_Icc K a b hi)).symm

include hz in
theorem homologyEulerSum_eq_sub (K : DerivedCategory C) [K.IsGE (-1)] [K.IsLE 0] :
    homologyEulerSum v K =
      v ((homologyFunctor C 0).obj K) - v ((homologyFunctor C (-1)).obj K) := by
  rw [homologyEulerSum_eq_sum hz K (-1) 0, show Finset.Icc (-1 : ℤ) 0 = {-1, 0} by decide]
  simp [sub_eq_add_neg, add_comm]

include hz in
theorem homologyEulerSum_singleFunctor {P : ObjectProperty C}
    (he : ∀ {M N}, (M ≅ N) → P M → v M = v N) (i : ℤ) {M : C} (hM : P M) :
    homologyEulerSum v ((singleFunctor C i).obj M) = (i.negOnePow : ℤ) • v M := by
  have he' : v ((homologyFunctor C i).obj ((singleFunctor C i).obj M)) = v M :=
    (he ((singleFunctorCompHomologyFunctorIso C i).app M).symm hM).symm
  rw [homologyEulerSum_eq_sum hz _ i i, Finset.Icc_self, Finset.sum_singleton, he']

variable {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]

include hz in
/-- Compute the invariant on any cochain representative of a bounded object and
retain the support and membership conditions on its cohomology. -/
theorem homologyEulerSum_of_iso_Q (heP : ∀ {M N}, (M ≅ N) → P M → v M = v N)
    {A : CochainComplex C ℤ} (e : K ≅ Q.obj A)
    (hK : homologyIn P K) (hb : TStructure.t.bounded K) :
    (∀ i, P (A.homology i)) ∧ ∃ s : Finset ℤ, (∀ i ∉ s, IsZero (A.homology i)) ∧
      homologyEulerSum v K = ∑ i ∈ s, (i.negOnePow : ℤ) • v (A.homology i) := by
  let e' (i : ℤ) : (homologyFunctor C i).obj K ≅ A.homology i :=
    (homologyFunctor C i).mapIso e ≪≫ (homologyFunctorFactors C i).app A
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hb
  have : K.IsGE a := ha
  have : K.IsLE b := hb
  have h := (homologyIn_iff K).mp hK
  refine ⟨fun i ↦ P.prop_of_iso (e' i) (h i), Finset.Icc a b, fun i hi ↦ ?_, ?_⟩
  · exact (isZero_homologyFunctor_obj_of_notMem_Icc K a b hi).of_iso (e' i).symm
  · rw [homologyEulerSum_eq_sum hz K a b]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg ((i.negOnePow : ℤ) • ·)
      (heP (e' i) (h i))

/-- The alternating invariant is additive on distinguished triangles of bounded
objects with cohomology in `P`. -/
theorem homologyEulerSum_of_distTriang [P.ContainsZero] [P.IsClosedUnderKernels]
    [P.IsClosedUnderCokernels] (hv : P.IsAdditiveOn v)
    {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
    (h₁ : homologyIn P T.obj₁) (h₂ : homologyIn P T.obj₂) (h₃ : homologyIn P T.obj₃)
    (b₁ : TStructure.t.bounded T.obj₁) (b₃ : TStructure.t.bounded T.obj₃) :
    homologyEulerSum v T.obj₂ = homologyEulerSum v T.obj₁ + homologyEulerSum v T.obj₃ := by
  have b₂ := TStructure.t.bounded.ext_of_isTriangulatedClosed₂ T hT b₁ b₃
  obtain ⟨A, B, f, ⟨e⟩⟩ := (mem_distTriang_iff T).mp hT
  let e₁ : T.obj₁⟦(1 : ℤ)⟧ ≅ Q.obj (A⟦(1 : ℤ)⟧) :=
    (shiftFunctor _ (1 : ℤ)).mapIso (Triangle.π₁.mapIso e) ≪≫
      (Q.commShiftIso (1 : ℤ)).symm.app A
  obtain ⟨hA, sA, hsA, heA⟩ := homologyEulerSum_of_iso_Q
    hv.eq_zero_of_isZero hv.eq_of_iso e₁
    ((homologyIn P).le_shift 1 _ h₁) (TStructure.t.bounded.le_shift 1 _ b₁)
  obtain ⟨hB, sB, hsB, heB⟩ := homologyEulerSum_of_iso_Q
    hv.eq_zero_of_isZero hv.eq_of_iso (A := B) (Triangle.π₂.mapIso e) h₂ b₂
  obtain ⟨hC, sC, hsC, heC⟩ := homologyEulerSum_of_iso_Q
    hv.eq_zero_of_isZero hv.eq_of_iso (A := CochainComplex.mappingCone f)
    (Triangle.π₃.mapIso e) h₃ b₃
  have hs := CochainComplex.mappingCone.shortExact_triangleRotateShortComplex f
  have h := hs.sum_negOnePow_smul_homology_X₂ P hv hB hC hA hsB hsC hsA
  rw [homologyEulerSum_shift_one hv.eq_of_iso h₁] at heA
  have he : homologyEulerSum v T.obj₃ =
      homologyEulerSum v T.obj₂ + -homologyEulerSum v T.obj₁ :=
    heC.trans (h.trans (congrArg₂ (· + ·) heB.symm heA.symm))
  rw [he]
  abel

end DerivedCategory
