/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import QPainleve.RingTheory.FittingIdeal.Kernel.Family
import QPainleve.LinearAlgebra.Dual.FinitePresentation
import QPainleve.LinearAlgebra.Dual.Prod
import QPainleve.LinearAlgebra.TensorProduct.Kernel.Prod

/-!
# Appending equations to a solution line

The zeroth Fitting ideal for a column of two maps detects the locus where
the old kernel is a line and the extra equations vanish on it. The extended
kernel is then exactly the old line, including over rings with nilpotents.
-/

public section

open Module TauCeti

universe u v t

namespace LinearMap

variable {R : Type v} {P Q W : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup W] [Module R W]
    [Module.Finite R P] [Projective R P] [Projective R Q] [Projective R W]
    (d : P →ₗ[R] Q) (a : P →ₗ[R] W) (S : Type u) [CommRing S] [Algebra R S]

/-- A second block cuts out the vanishing of the first block's Fitting
ideal together with vanishing of the new equations on its kernel. The
dimension bound need only hold over the test algebra. -/
theorem fittingIdeal_coker_dualMap_prod_le_ker_iff
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1) :
    fittingIdeal R (Dual R P ⧸ range (d.prod a).dualMap) 0 ≤ RingHom.ker (algebraMap R S) ↔
      fittingIdeal R (Dual R P ⧸ range d.dualMap) 0 ≤ RingHom.ker (algebraMap R S) ∧
        ker (d.baseChange S) ≤ ker (a.baseChange S) := by
  have he : range (d.prod a).dualMap = range d.dualMap ⊔ ⨆ _ : Unit, range a.dualMap := by
    rw [range_dualMap_prod, iSup_const]
  rw [he]
  simpa only [forall_const] using
    d.fittingIdeal_sup_iSup_range_dualMap_le_ker_iff (fun _ : Unit ↦ a) S hd

section

variable (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)

include hd

/-- The Fitting ideal of the column detects invertibility of the old
kernel and vanishing of the new equations on it. -/
theorem fittingIdeal_coker_dualMap_prod_le_ker_iff_invertible_and_ker_le :
    fittingIdeal R (Dual R P ⧸ range (d.prod a).dualMap) 0 ≤ RingHom.ker (algebraMap R S) ↔
      Module.Invertible S (ker (d.baseChange S)) ∧ ker (d.baseChange S) ≤ ker (a.baseChange S) := by
  rw [d.fittingIdeal_coker_dualMap_prod_le_ker_iff a S hd,
    d.invertible_ker_baseChange_iff_fittingIdeal_le_ker_of_map_eq_top S
      ((d.map_fittingIdeal_coker_dualMap_eq_top_iff S 1).mpr hd)]

/-- Under a geometric fibre bound of one, the new kernel is invertible
precisely when it is the entire old kernel and that kernel is invertible. -/
theorem invertible_ker_baseChange_prod_iff :
    Module.Invertible S (ker ((d.prod a).baseChange S)) ↔
      Module.Invertible S (ker (d.baseChange S)) ∧ ker (d.baseChange S) ≤ ker (a.baseChange S) := by
  rw [← fittingIdeal_coker_dualMap_prod_le_ker_iff_invertible_and_ker_le d a S hd]
  apply invertible_ker_baseChange_iff_fittingIdeal_le_ker_of_map_eq_top
  rw [map_fittingIdeal_coker_dualMap_eq_top_iff]
  intro K _ _ _ _ _
  refine le_trans (Submodule.finrank_mono ?_) (hd K)
  exact fun x hx ↦ ((d.prod_baseChange_apply_eq_zero_iff a _ x).mp hx).1

end

/-- Under a closed-fibre dimension bound of one, a condition on solutions
given by vanishing of a linear map into a projective module cuts out a
finitely generated ideal on the invertible-kernel locus. The ideal is unique
among all ideals with the same test-algebra criterion. -/
theorem existsUnique_fg_ideal_le_ker_iff_invertible_and_forall_of_baseChange_eq_zero
    {T : Type*} [AddCommMonoid T] [Module R T] [Projective R T] (a : P →ₗ[R] T)
    (hd : ∀ (I : Ideal R) [I.IsMaximal],
      finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1)
    (A : ∀ S : CommAlgCat.{max v t} R, ker (d.baseChange S) → Prop)
    (ha : ∀ (S : CommAlgCat.{max v t} R) (x : ker (d.baseChange S)),
      a.baseChange S x.val = 0 ↔ A S x) :
    let cutsOut (I : Ideal R) := ∀ S : CommAlgCat.{max v t} R,
      I ≤ RingHom.ker (algebraMap R S) ↔ Module.Invertible S (ker (d.baseChange S)) ∧
        ∀ x : ker (d.baseChange S), A S x
    ∃ I : Ideal R, I.FG ∧ cutsOut I ∧ ∀ J : Ideal R, cutsOut J → J = I := by
  intro cutsOut
  let : AddCommGroup T := Module.addCommMonoidToAddCommGroup R
  have := (d.prod a).finitePresentation_coker_dualMap
  let I := fittingIdeal R (Dual R P ⧸ range (d.prod a).dualMap) 0
  have hI : cutsOut I := by
    intro S
    rw [fittingIdeal_coker_dualMap_prod_le_ker_iff_invertible_and_ker_le d a S (by
      rw [← map_fittingIdeal_coker_dualMap_eq_top_iff,
        (d.fittingIdeal_coker_dualMap_eq_top_iff 1).mpr hd, Ideal.map_top])]
    refine and_congr_right fun _ ↦ ⟨fun h x ↦ (ha S x).mp (h x.property), ?_⟩
    exact fun h x hx ↦ (ha S ⟨x, hx⟩).mpr (h ⟨x, hx⟩)
  refine ⟨I, fittingIdeal_fg 0, hI, fun J hJ ↦ ?_⟩
  apply eq_of_forall_ge_iff
  intro K
  let S := CommAlgCat.of R (ULift.{t} (R ⧸ K))
  have he : RingHom.ker (algebraMap R S) = K := by
    ext x
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    exact ULift.ext_iff
  exact he ▸ (hJ S).trans (hI S).symm

end LinearMap
