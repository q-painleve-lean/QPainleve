/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Band
public import QPainleve.Algebra.Module.Filtration.Simultaneous.Translate

/-! # Moving a two-sided band to prescribed positive bounds -/

public section

open scoped Pointwise
open Polynomial Module

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, Antitone (F i))
    (hs : ∀ i n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}
local notation "haPos" => (fun i (_ : 0 < b i) ↦ ha i)
local notation "hsPos" => (fun i (_ : 0 < b i) ↦ hs i)

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
variable {c d : ι → ℤ}
    (hd : ∀ i : {i // 0 < b i}, c i + b i ≤ d i)
    (hl : Function.Surjective (Subquotient.simultaneous (fun i ↦ F i (c i)) (fun i ↦ F i (d i))))
include hz hl hd

include hs in
/-- The coordinate translates a simultaneous band without changing its positive
width bounds. The same row transport acts on intersections and intervals. -/
theorem exists_equiv_translate_positiveStep_band (k : ℤ) :
    ∃ T : M ≃ₗ[R] M, (∀ i n, (F i n).map T.toLinearMap = F i (n + b i)) ∧
      (∀ i : Pos, (c + k • b) i + b i ≤ (d + k • b) i) ∧
      Function.Surjective (Subquotient.simultaneous (fun i ↦ F i ((c + k • b) i))
        (fun i ↦ F i ((d + k • b) i))) := by
  let T := LinearEquiv.ofBijective ((LinearMap.lsmul R[X] M z).restrictScalars R) hz
  have ht (i n) : (F i n).map T.toLinearMap = F i (n + b i) :=
    map_equiv_eq_iff.mpr (hs i n)
  refine ⟨T, ht, ?_, surjective_simultaneous_add_zsmul ht hl k⟩
  intro i
  rw [Pi.add_apply, Pi.add_apply, add_right_comm]
  exact add_le_add_left (hd i) _

/-- A single band suffices for any chosen positive cut reached by translating
it. For the symmetric cut `c i = -k * |b i|`, take the target cut `a = 0`.
Only the opposite rows need to be exhaustive. Multiplication by the
coordinate remains injective after any extension of the base. -/
theorem finitePresentation_and_flat_iInf_positiveStep_of_translate
    [Finite {i // ¬0 < b i}] (hb : ∀ i, b i ≠ 0)
    (hx : ∀ i, ¬0 < b i → ⨆ n, F i n = ⊤)
    [FinitePresentation R (intersectionStep F c)] [Flat R (intersectionStep F c)]
    (a : Pos → ℤ) (k : ℤ) (hk : ∀ i : Pos, c i + k • b i = a i)
    [FinitePresentation R (∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i)))]
    [Flat R (∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i)))] :
    FinitePresentation R[X] ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) ∧
      Flat R ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) ∧
      (Algebra.lsmul R R ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) z).IsPure := by
  have ea : a = fun i : Pos ↦ (c + k • b) i := funext fun i ↦ (hk i).symm
  subst a
  obtain ⟨T, ht, he, h⟩ := exists_equiv_translate_positiveStep_band hs hz hd hl k
  let e := (T ^ k).ofSubmodules _ _ (zpow_smul_intersectionStep ht c k)
  have := FinitePresentation.of_equiv (R := R) (M := ↥(intersectionStep F c))
    (N := ↥(intersectionStep F (c + k • b))) e
  have := Flat.of_linearEquiv e.symm
  let j : (∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i))) ≃ₗ[R]
      (∀ i : Pos, (F i ((c + k • b) i)).Subquotient (F i ((c + k • b) i + b i))) :=
    LinearEquiv.piCongrRight fun i ↦
      Subquotient.congr (T ^ k) (TauCeti.zpow_smul_eq_add_zsmul (g := T) (c := F i)
        (ht i) k (c i)) (by
          rw [Pi.add_apply, Pi.smul_apply, add_right_comm]
          exact TauCeti.zpow_smul_eq_add_zsmul (g := T) (c := F i) (ht i) k (c i + b i))
  have := FinitePresentation.of_equiv j
  have := Flat.of_linearEquiv j.symm
  exact ⟨(finitePresentation_iInf_positiveStep_iff ha hs hz he h hb hx).mpr inferInstance,
    flat_iInf_positiveStep ha hs hz he h hb hx, isPure_X_iInf_positiveStep ha hs hz he h⟩

end Submodule
