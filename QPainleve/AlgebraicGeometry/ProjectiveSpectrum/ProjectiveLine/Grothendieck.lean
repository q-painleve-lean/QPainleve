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
import QPainleve.CategoryTheory.Limits.BiproductFin
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Hom
import TauCeti.AlgebraicGeometry.LineBundle.Hom.Lifting
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology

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
  have hd (j : J) : d j ≤ a := by
    by_contra! h
    obtain ⟨g, hg⟩ := @exists_ne _
      ((nontrivial_hom_iff_eulerDegree_le k (A := ℒ (a + 1)) (B := ℒ (d j))).mpr
        (by simp only [eulerDegree_twistingSheaf]; omega)) 0
    obtain ⟨f, hf⟩ := lift (a + 1) le_rfl (g ≫ biproduct.ι D j ≫ e.inv)
    apply hg
    simpa [hmax f] using congrArg (· ≫ e.hom ≫ biproduct.π D j) hf.symm
  refine ⟨hd, ?_⟩
  choose s hs using fun j ↦ lift (d j) (by have := hd j; omega) (biproduct.ι D j ≫ e.inv)
  have ht : biproduct.desc (f := D) s ≫ p = e.inv := by
    refine biproduct.hom_ext' _ _ fun j ↦ ?_
    rw [biproduct.ι_desc_assoc]
    exact hs j
  exact ⟨ShortComplex.Splitting.ofExactOfSection _ hS.exact (e.hom ≫ biproduct.desc s)
    (by rw [Category.assoc, ht, e.hom_inv_id]) hS.mono_f⟩

/-- **Birkhoff–Grothendieck theorem.** Every vector bundle of rank `n` on the
projective line over a field splits as `n` twists in nonincreasing order. -/
theorem exists_iso_biproduct_twistingSheaf (E : FiniteLocallyFreeSheaf.FixedRank P n) :
    ∃ d : Fin n → ℤ, Antitone d ∧ Nonempty (E.obj.obj ≅ ⨁ fun j ↦ 𝒪(d j)) := by
  induction n with
  | zero =>
    have h := E.obj.isZero_obj_iff_forall_rank_eq_zero.mpr E.rank_apply
    refine ⟨0, antitone_const, ⟨h.iso ?_⟩⟩
    exact (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun j ↦ Fin.elim0 j)
  | succ n ih =>
    have hE : ¬ IsZero E.obj.obj := by
      intro hz
      have h := (E.obj.isZero_obj_iff_forall_rank_eq_zero.mp hz) (infinity k)
      simp [E.rank_apply] at h
    obtain ⟨a, i, _, hmax, hi⟩ := exists_maximal_twisting_hom k E.obj hE
    obtain ⟨hi', hQ⟩ := E.obj.mono_and_isFiniteLocallyFree_cokernel_of_fiberwise_ne_zero
      (ℒ a) i hi
    let Q : FiniteLocallyFreeSheaf P := ⟨cokernel i, hQ⟩
    have hr (x : P) : Q.rank x = n :=
      Nat.succ.inj ((E.obj.rank_cokernel_add_one (ℒ a) i hQ x).trans (E.rank_apply x))
    obtain ⟨d, hd, ⟨e⟩⟩ := ih ⟨Q, (FiniteLocallyFreeSheaf.isConstantRank_iff Q n).mpr hr⟩
    have hS : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
      TauCeti.cokernelSequence_shortExact i
    obtain ⟨hle, ⟨s⟩⟩ := splitting_of_maximal_of_split_quotient (a := a) hS
      (hmax _ (by omega)) d e
    let b : Fin (n + 1) → ℤ := Fin.cons a d
    refine ⟨b, ?_, ⟨s.isoBinaryBiproduct ≪≫ biprod.mapIso (Iso.refl _) e ≪≫
      (biproduct.finSuccIso (fun j ↦ 𝒪(b j))).symm⟩⟩
    intro x y hxy
    revert hxy
    induction x using Fin.cases <;> induction y using Fin.cases
    · exact fun _ ↦ le_rfl
    · exact fun _ ↦ hle _
    · simp
    · exact fun h ↦ hd (Fin.succ_le_succ_iff.mp h)

end TauCeti.AlgebraicGeometry.projectiveLine
