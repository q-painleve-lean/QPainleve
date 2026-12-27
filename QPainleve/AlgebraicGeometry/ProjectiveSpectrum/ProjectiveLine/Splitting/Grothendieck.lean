/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic

import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.MaximalTwist
import QPainleve.AlgebraicGeometry.VectorBundle.LineSubbundle
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Hom
import TauCeti.AlgebraicGeometry.LineBundle.Hom.Lifting

/-!
# Grothendieck splitting on the projective line

Remove a maximal twist. Maps of degree one higher into the quotient lift, so
none of the summands of the quotient has larger degree. Their inclusions then
lift individually to give a section of the quotient map.
-/

public section

open CategoryTheory Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {k : Type u} [Field k]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "P" => projectiveLine k
local notation "𝒪(" d ")" => Proj.twistingSheaf 𝒜 d
local notation "ℒ" => fun d : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (𝒪(d)) inferInstance : InvertibleSheaf P)

variable {n : ℕ} {a : ℤ} {V Q : (projectiveLine k).Modules}

private theorem degree_le_of_hom_eq_zero {J : Type*} [Finite J] (d : J → ℤ)
    (e : Q ≅ ⨁ fun j ↦ 𝒪(d j)) (h : ∀ f : 𝒪(a + 1) ⟶ Q, f = 0) (j : J) : d j ≤ a := by
  by_contra! hlt
  obtain ⟨g, hg⟩ := @exists_ne _
    ((nontrivial_hom_twistingSheaf_iff k (m := a + 1) (n := d j)).mpr (by omega)) 0
  let D := fun j ↦ 𝒪(d j)
  apply hg
  simpa using congrArg (· ≫ e.hom ≫ biproduct.π D j) (h (g ≫ biproduct.ι D j ≫ e.inv))

/-- A maximal line splits off whenever the quotient is already split, and its
degree bounds every summand of that quotient. -/
theorem splitting_of_maximal_of_split_quotient
    {i : 𝒪(a) ⟶ V} {p : V ⟶ Q} {w : i ≫ p = 0}
    (hS : (ShortComplex.mk i p w).ShortExact)
    (hmax : ∀ f : 𝒪(a + 1) ⟶ V, f = 0)
    {J : Type*} [Finite J] (d : J → ℤ) (e : Q ≅ ⨁ fun j ↦ 𝒪(d j)) :
    (∀ j, d j ≤ a) ∧ Nonempty (ShortComplex.mk i p w).Splitting := by
  let D := fun j ↦ 𝒪(d j)
  have lift (b : ℤ) (hb : b ≤ a + 1) :
      Function.Surjective (fun f : 𝒪(b) ⟶ V ↦ f ≫ p) :=
    hS.surjective_comp_of_subsingleton_cohomology_tensor_dual (ℒ b)
      (subsingleton_cohomology_one_tensor_dual k (A := ℒ a) (B := ℒ b)
        (by simpa only [eulerDegree_twistingSheaf] using hb))
  have hd : ∀ j, d j ≤ a := by
    apply degree_le_of_hom_eq_zero d e
    intro g
    obtain ⟨f, rfl⟩ := lift (a + 1) le_rfl g
    simp [hmax f]
  refine ⟨hd, ?_⟩
  choose s hs using fun j ↦ lift (d j) (by have := hd j; omega) (biproduct.ι D j ≫ e.inv)
  have ht : biproduct.desc (f := D) s ≫ p = e.inv := by
    refine biproduct.hom_ext' _ _ fun j ↦ ?_
    rw [biproduct.ι_desc_assoc]
    exact hs j
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ hS.exact (e.hom ≫ biproduct.desc s)
    (by rw [Category.assoc, ht, e.hom_inv_id]) hS.mono_f⟩

private theorem splitMaximal
    (ih : ∀ F : FiniteLocallyFreeSheaf.FixedRank P n,
      ∃ d : Fin n → ℤ, Antitone d ∧ Nonempty (F.obj.obj ≅ ⨁ fun j ↦ 𝒪(d j)))
    (E : FiniteLocallyFreeSheaf.FixedRank P (n + 1)) (i : 𝒪(a) ⟶ E.obj.obj)
    (hi : ∀ x : P, (Scheme.Modules.pullback ((projectiveLine k).fromSpecResidueField x)).map i ≠ 0)
    (hmax : ∀ f : 𝒪(a + 1) ⟶ E.obj.obj, f = 0) :
    ∃ (d : Fin n → ℤ) (e : E.obj.obj ≅ 𝒪(a) ⊞ ⨁ fun j ↦ 𝒪(d j)),
      Antitone d ∧ (∀ j, d j ≤ a) ∧ i ≫ e.hom = biprod.inl := by
  obtain ⟨hi', hQ⟩ := E.obj.mono_and_isFiniteLocallyFree_cokernel_of_fiberwise_ne_zero
    (ℒ a) i hi
  let Q : FiniteLocallyFreeSheaf P := ⟨cokernel i, hQ⟩
  obtain ⟨d, hd, ⟨e⟩⟩ := ih ⟨Q, (FiniteLocallyFreeSheaf.isConstantRank_iff Q n).mpr
    (E.rank_cokernel (ℒ a) i hQ)⟩
  have hS : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
    TauCeti.cokernelSequence_shortExact i
  obtain ⟨hle, ⟨s⟩⟩ := splitting_of_maximal_of_split_quotient (a := a) hS hmax d e
  have hinl : i ≫ s.isoBinaryBiproduct.hom = biprod.inl := s.f_isoBinaryBiproduct_hom
  refine ⟨d, s.isoBinaryBiproduct ≪≫ biprod.mapIso (Iso.refl _) e, hd, hle, ?_⟩
  rw [Iso.trans_hom, ← Category.assoc, hinl, biprod.mapIso_hom,
    biprod.inl_map, Iso.refl_hom, Category.id_comp]

/-- **Birkhoff–Grothendieck theorem.** Every vector bundle of rank `n` on the
projective line over a field splits as `n` twists in nonincreasing order. -/
theorem exists_iso_biproduct_twistingSheaf (E : FiniteLocallyFreeSheaf.FixedRank P n) :
    ∃ d : Fin n → ℤ, Antitone d ∧ Nonempty (E.obj.obj ≅ ⨁ fun j ↦ 𝒪(d j)) := by
  induction n with
  | zero =>
    have h := E.obj.isZero_obj_iff_forall_rank_eq_zero.mpr E.rank_apply
    exact ⟨0, antitone_const, ⟨h.iso (TauCeti.isZero_biproduct_of_isEmpty _)⟩⟩
  | succ n ih =>
    have hE : ¬ IsZero E.obj.obj := by
      intro hz
      have h := (E.obj.isZero_obj_iff_forall_rank_eq_zero.mp hz) (infinity k)
      simp [E.rank_apply] at h
    obtain ⟨a, i, _, hmax, hi⟩ := exists_maximal_twisting_hom k E.obj hE
    obtain ⟨d, e, hd, hle, _⟩ := splitMaximal ih E i hi (hmax _ (by omega))
    let b : Fin (n + 1) → ℤ := Fin.cons a d
    let F := fun o : Option (Fin n) ↦ 𝒪(o.elim a d)
    refine ⟨b, ?_, ⟨e ≪≫ (TauCeti.biproductOptionIso F).symm ≪≫
      (biproduct.whiskerEquiv (finSuccEquiv n)
        (Fin.cases (Iso.refl _) fun _ ↦ Iso.refl _)).symm⟩⟩
    exact antitone_iff_forall_lt.2 <| (Fin.liftFun_cons (· ≥ ·)).2
      ⟨hle, antitone_iff_forall_lt.1 hd⟩

/-- A maximal twist splits off as the first summand, with all remaining
degrees bounded by its degree and in nonincreasing order. -/
theorem exists_iso_biproduct_twistingSheaf_of_maximal
    (E : FiniteLocallyFreeSheaf.FixedRank P (n + 1)) (i : 𝒪(a) ⟶ E.obj.obj)
    (hi : i ≠ 0)
    (hmax : ∀ f : 𝒪(a + 1) ⟶ E.obj.obj, f = 0) :
    ∃ (d : Fin n → ℤ) (e : E.obj.obj ≅ 𝒪(a) ⊞ ⨁ fun j ↦ 𝒪(d j)),
      Antitone d ∧ (∀ j, d j ≤ a) ∧ i ≫ e.hom = biprod.inl := by
  refine splitMaximal exists_iso_biproduct_twistingSheaf E i
    (pullback_twisting_hom_ne_zero_of_maximal k E.obj i hi ?_) hmax
  obtain ⟨d, _, ⟨e⟩⟩ := exists_iso_biproduct_twistingSheaf E
  have hd := degree_le_of_hom_eq_zero d e hmax
  intro b hb g
  apply (cancel_mono e.hom).mp
  refine biproduct.hom_ext _ _ fun j ↦ ?_
  rw [zero_comp, zero_comp]
  exact hom_twistingSheaf_eq_zero_of_lt k ((hd j).trans_lt hb) _

end TauCeti.AlgebraicGeometry.projectiveLine
