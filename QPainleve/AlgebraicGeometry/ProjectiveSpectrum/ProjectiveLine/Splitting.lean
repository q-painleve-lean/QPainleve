/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.MaximalTwist
import QPainleve.AlgebraicGeometry.VectorBundle.LineSubbundle
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Splitting

/-!
# Splitting line bundle extensions on the projective line

In an extension of one line bundle by another, a maximal-degree map from a twist
into the middle term forces the quotient degree to be at most the subbundle degree.
A lift of the quotient's identity then gives the splitting. For the degree argument,
see [McKernan, Splitting type, Theorem 4.1](https://mathweb.ucsd.edu/~jmckerna/Teaching/17-18/Autumn/206A/l_4.pdf).
Every rank-two bundle on the projective line consequently splits as two twisting
sheaves, as used in the classification of ruled surfaces.
-/

public section

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {k : Type u} [Field k]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "P" => projectiveLine k
local notation "𝒪(" d ")" => Proj.twistingSheaf 𝒜 d
local notation "ℒ" => fun d : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (𝒪(d)) inferInstance : InvertibleSheaf P)

/-- A fiberwise nonzero maximal twist in a rank-two bundle on `ℙ¹` is a direct
summand. The other summand is a twist of at most the same degree, and the splitting
identifies the given map with the first summand inclusion. -/
theorem exists_iso_biprod_twistingSheaf_of_maximal
    (E : FiniteLocallyFreeSheaf.FixedRank P 2) {a : ℤ} (i : 𝒪(a) ⟶ E.obj.obj)
    (hi : ∀ x : P, (Scheme.Modules.pullback ((projectiveLine k).fromSpecResidueField x)).map i ≠ 0)
    (hmax : ∀ b : ℤ, a < b → ∀ f : 𝒪(b) ⟶ E.obj.obj, f = 0) :
    ∃ (b : ℤ) (e : E.obj.obj ≅ 𝒪(a) ⊞ 𝒪(b)), b ≤ a ∧ i ≫ e.hom = biprod.inl := by
  let L : InvertibleSheaf P := ℒ a
  obtain ⟨hmono, hQ⟩ := E.mono_and_isInvertible_cokernel_of_fiberwise_ne_zero L i hi
  let Q : InvertibleSheaf P := ⟨cokernel i, hQ⟩
  have ha : L.eulerDegree k = a := eulerDegree_twistingSheaf k a
  have hS : (ShortComplex.mk (X₁ := L.obj) (X₃ := Q.obj) i (cokernel.π i)
      (cokernel.condition i)).ShortExact := TauCeti.cokernelSequence_shortExact i
  obtain ⟨hdeg, ⟨s⟩⟩ := eulerDegree_le_and_nonempty_splitting_of_maximal
    k (A := L) (B := Q) (i := i) (p := cokernel.π i) hS (fun f ↦ hmax _ (by omega) f)
  let b := Q.eulerDegree k
  obtain ⟨e⟩ := (nonempty_iso_twistingSheaf_iff k Q b).mpr rfl
  let t := biprod.mapIso (Iso.refl (𝒪(a))) e
  have hinl : i ≫ s.isoBinaryBiproduct.hom = biprod.inl := s.f_isoBinaryBiproduct_hom
  refine ⟨b, s.isoBinaryBiproduct ≪≫ t, hdeg.trans_eq ha, ?_⟩
  calc
    _ = (i ≫ s.isoBinaryBiproduct.hom) ≫ t.hom := (Category.assoc _ _ _).symm
    _ = biprod.inl ≫ t.hom := congrArg (· ≫ t.hom) hinl
    _ = _ := by simp only [t, biprod.mapIso_hom, Iso.refl_hom, biprod.inl_map, Category.id_comp]

/-- Every rank-two vector bundle on the projective line over a field splits as
`𝒪(a) ⊞ 𝒪(b)` with `b ≤ a`. -/
theorem exists_iso_biprod_twistingSheaf (E : FiniteLocallyFreeSheaf.FixedRank P 2) :
    ∃ (a b : ℤ), b ≤ a ∧ Nonempty (E.obj.obj ≅ 𝒪(a) ⊞ 𝒪(b)) := by
  have hE : ¬ IsZero E.obj.obj := by
    intro hz
    have h := (E.obj.isZero_obj_iff_forall_rank_eq_zero.mp hz) (infinity k)
    simp [E.rank_apply] at h
  obtain ⟨a, i, _, hmax, hi⟩ := exists_maximal_twisting_hom k E.obj hE
  obtain ⟨b, e, hba, _⟩ := exists_iso_biprod_twistingSheaf_of_maximal E i hi hmax
  exact ⟨a, b, hba, ⟨e⟩⟩

end TauCeti.AlgebraicGeometry.projectiveLine
