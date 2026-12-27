/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.LinearAlgebra.Matrix.Compound
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Orbit orders of invariant subsystems

For a transport-stable set of places, a rational injection of difference
systems bounds the signed determinant order of the subsystem by that of
the ambient system. Taking maximal minors gives a transported line. The
higher adjugate transports the same line in the opposite direction with
the complementary scalar. At each place normalize by a minimum-order
nonzero coordinate. The extra orders then sum to zero around the orbit.
-/

public section

open scoped Matrix
open Matrix Finset

namespace TauCeti.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {m n : Type*}

/- Divide a nonzero vector by a minimum-order coordinate to make the entries integral. -/
private theorem exists_min_entry {ι : Type*} [Finite ι] (P : Place K F)
    {v : ι → F} (hv : v ≠ 0) : ∃ i, v i ≠ 0 ∧ ∀ u, v u / v i ∈ P.integers := by
  let s := {i | v i ≠ 0}
  have hs : s.Nonempty := by
    by_contra hn
    exact hv (funext fun i ↦ not_not.mp fun h ↦ hn ⟨i, h⟩)
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image (fun i ↦ P.ord (v i)) (Set.toFinite _) hs
  refine ⟨i, hi, fun u ↦ ?_⟩
  by_cases hu : v u = 0
  · rw [hu, zero_div]
    exact zero_mem _
  rw [P.mem_integers_iff_ord_nonneg, P.ord_div hu hi, sub_nonneg]
  exact hmin u hu

variable [Fintype m]

private theorem ord_le_of_integral_mul {P : Place K F} {H : Matrix m n F}
    {A : Matrix m m F} (hA : ∀ i j, A i j ∈ P.integers) {i : m} {j : n}
    (hH : H i j ≠ 0) (hmin : ∀ u, H u j / H i j ∈ P.integers)
    (u : m) (hu : (A * H) u j ≠ 0) :
    P.ord (H i j) ≤ P.ord ((A * H) u j) := by
  rw [← sub_nonneg, ← P.ord_div hu hH, ← P.mem_integers_iff_ord_nonneg, Matrix.mul_apply,
    div_eq_mul_inv, Finset.sum_mul]
  refine sum_mem fun k _ ↦ ?_
  rw [mul_assoc, ← div_eq_mul_inv]
  exact mul_mem (hA u k) (hmin k)

/-- An integral step on an invariant set of places gives nonnegative total
order for the scalar of a transported line. The line can be represented by
a family of vectors, for instance the columns of a compound matrix. -/
theorem finsum_ord_nonneg_of_integral_transport (hF : IsFunctionField K F)
    (e : F ≃ₐ[K] F) (s : Set (Place K F)) (hs : ∀ P, P ∈ s ↔ P.map e.symm ∈ s)
    {A : Matrix m m F} {H : Matrix m n F} (hH : H ≠ 0)
    {f : F} (hf : f ≠ 0)
    (hA : ∀ P ∈ s, ∀ i j, A i j ∈ P.integers)
    (h : A * H = f • H.map e) :
    0 ≤ ∑ᶠ P : s, P.val.ord f := by
  let r : s ≃ s := (Place.mapEquiv e.symm).subtypeEquiv
    (fun P ↦ by rw [mapEquiv_apply, hs P])
  obtain ⟨j, hj⟩ : ∃ j, (fun i ↦ H i j) ≠ 0 := by
    by_contra! h
    exact hH (Matrix.ext fun i j ↦ congrFun (h j) i)
  choose i hne hmin using fun P : s ↦ exists_min_entry P.val hj
  let d (P : s) := P.val.ord (H (i P) j)
  have hd : Function.HasFiniteSupport d := by
    refine (Set.finite_iUnion (fun a ↦ (finite_setOf_ord_ne_zero hF (H a j)).preimage
      (f := fun P : s ↦ P.val) Subtype.val_injective.injOn)).subset ?_
    intro P hP
    exact Set.mem_iUnion.mpr ⟨i P, hP⟩
  have hdr : Function.HasFiniteSupport (fun P ↦ d (r P)) := hd.preimage r.injective.injOn
  have hsum (x : F) : Function.HasFiniteSupport (fun P : s ↦ P.val.ord x) :=
    (finite_setOf_ord_ne_zero hF x).preimage Subtype.val_injective.injOn
  have hval (P : s) (a : m) (b : n) :
      P.val.ord (H.map e a b) = (r P).val.ord (H a b) := by
    change _ = (mapEquiv e.symm P.val).ord _
    rw [mapEquiv_apply, ord_map]
    rfl
  have hh (P : s) : 0 ≤ P.val.ord f + d (r P) - d P := by
    have hh := ord_le_of_integral_mul (hA P P.property) (hne P) (hmin P)
      (i (r P)) (by
        rw [h, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
        exact mul_ne_zero hf ((map_ne_zero e).mpr (hne _)))
    rw [h, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      P.val.ord_mul hf ((map_ne_zero e).mpr (hne (r P))), ← Matrix.map_apply (f := e), hval] at hh
    exact sub_nonneg.mpr hh
  simpa only [finsum_sub_distrib (Function.HasFiniteSupport.fun_add (hsum f) hdr) hd,
    finsum_add_distrib (hsum f) hdr, finsum_comp_equiv r (f := d),
    add_sub_cancel_right] using finsum_nonneg hh

section Exterior

variable [Fintype n] [dm : DecidableEq m] [dn : DecidableEq n]

private theorem finsum_ord_det_bounds_of_intertwiner
    (hF : IsFunctionField K F) (e : F ≃ₐ[K] F) (s : Set (Place K F))
    (hs : ∀ P, P ∈ s ↔ P.map e.symm ∈ s)
    {A : GL m F} {B : GL n F} {E : Matrix m n F} (hE : Function.Injective E.mulVec)
    (h : A.val * E = E.map e * B.val)
    (hA : ∀ P ∈ s, ∀ i j, A.val i j ∈ P.integers) :
    0 ≤ ∑ᶠ P : s, P.val.ord B.val.det ∧
      (∑ᶠ P : s, P.val.ord B.val.det) ≤ ∑ᶠ P : s, P.val.ord A.val.det := by
  -- The ordering used to enumerate minors is auxiliary. Match the input GL instances.
  let om : LinearOrder m := Equiv.linearOrder (Fintype.equivFin m)
  let on' : LinearOrder n := Equiv.linearOrder (Fintype.equivFin n)
  have heqm : dm = om.toDecidableEq := Subsingleton.elim _ _
  have heqn : dn = on'.toDecidableEq := Subsingleton.elim _ _
  cases heqm
  cases heqn
  let r := Fintype.card n
  let H := E.compound r
  have hH : H ≠ 0 := by
    obtain ⟨L, hL⟩ := E.mulVecLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hE)
    obtain ⟨C, hC⟩ := Matrix.toLin'.surjective L
    have hc : C * E = 1 := by
      apply Matrix.mulVecLin_injective
      rw [mulVecLin_mul, mulVecLin_one]
      rw [← hC] at hL
      exact hL
    let j : Set.powersetCard n r := ⟨univ, card_univ⟩
    intro hz
    have h1 := Matrix.compound_mul C E r
    rw [hc, compound_one, show E.compound r = 0 from hz, Matrix.mul_zero] at h1
    exact one_ne_zero (by simpa using congrArg (fun M ↦ M j j) h1 : (1 : F) = 0)
  have hc : A.val.compound r * H = B.val.det • H.map e := by
    unfold H
    rw [← compound_mul, h, compound_mul,
      show (E.map e).compound r = (E.compound r).map e from
        compound_map e.toRingEquiv.toRingHom E r,
      compound_eq_det_smul_one_of_card_eq rfl, Matrix.mul_smul, Matrix.mul_one]
  have hr : A.val.higherAdjugate r * H.map e = (A.val.det / B.val.det) • H := by
    apply (smul_right_injective _ B.det_ne_zero)
    dsimp only
    rw [← Matrix.mul_smul, ← hc, ← Matrix.mul_assoc, higherAdjugate_mul_compound,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_div_cancel₀ _ B.det_ne_zero]
  have ha (P : Place K F) (hp : P ∈ s) :
      (∀ i j, A.val.compound r i j ∈ P.integers) ∧
      (∀ i j, A.val.higherAdjugate r i j ∈ P.integers) := by
    let U := Matrix.of fun i j ↦ (⟨_, hA P hp i j⟩ : P.integers)
    have hu : U.map P.integers.subtype = A.val := rfl
    rw [← hu, Matrix.compound_map, Matrix.higherAdjugate_map]
    exact ⟨fun i j ↦ (U.compound r i j).property,
      fun i j ↦ (U.higherAdjugate r i j).property⟩
  have hs' (P : Place K F) : P ∈ s ↔ P.map e.symm.symm ∈ s := by
    simpa using (hs (P.map e)).symm
  have he : H.map e ≠ 0 := fun hz ↦ hH (Matrix.ext fun i j ↦
    (map_eq_zero e).mp (congrArg (fun M ↦ M i j) hz))
  have hb := finsum_ord_nonneg_of_integral_transport hF e.symm s hs' he
    (div_ne_zero A.det_ne_zero B.det_ne_zero) (fun P hp ↦ (ha P hp).2)
    (by rw [show (H.map e).map e.symm = H from by ext; simp]; exact hr)
  refine ⟨finsum_ord_nonneg_of_integral_transport hF e s hs hH B.det_ne_zero
    (fun P hp ↦ (ha P hp).1) hc, sub_nonneg.mp ?_⟩
  have ht (x : F) : Function.HasFiniteSupport (fun P : s ↦ P.val.ord x) :=
    (finite_setOf_ord_ne_zero hF x).preimage Subtype.val_injective.injOn
  rw [← finsum_sub_distrib (ht _) (ht _)]
  simpa only [Place.ord_div _ A.det_ne_zero B.det_ne_zero] using hb

/-- For an injective rational intertwiner `A E = σ(E) B`, the total order of
the determinant of `B` on any invariant set of places lies between zero and
the total order of `det A`, with both orders signed by `a`. This applies to
either orientation of an integral modification: `A` for `a=1`, or its
inverse for `a=-1`. No local integrality or saturation hypothesis on the
chosen matrix `E` is required. -/
theorem signed_finsum_ord_det_bounds_of_intertwiner
    (hF : IsFunctionField K F) (e : F ≃ₐ[K] F) (s : Set (Place K F))
    (hs : ∀ P, P ∈ s ↔ P.map e.symm ∈ s)
    {A : GL m F} {B : GL n F} {E : Matrix m n F} (hE : Function.Injective E.mulVec)
    (h : A.val * E = E.map e * B.val)
    {a : ℤ} (ha : a = 1 ∨ a = -1)
    (hA : ∀ P ∈ s, ∀ i j, (A ^ a).val i j ∈ P.integers) :
    0 ≤ a * (∑ᶠ P : s, P.val.ord B.val.det) ∧
      a * (∑ᶠ P : s, P.val.ord B.val.det) ≤ a * ∑ᶠ P : s, P.val.ord A.val.det := by
  rcases ha with rfl | rfl
  · rw [one_mul, one_mul]
    rw [zpow_one] at hA
    exact finsum_ord_det_bounds_of_intertwiner hF e s hs hE h hA
  · rw [zpow_neg_one] at hA
    have hs' (P : Place K F) : P ∈ s ↔ P.map e.symm.symm ∈ s := by
      simpa using (hs (P.map e)).symm
    have he : Function.Injective (E.map e).mulVec := by
      intro x y heq
      have hm (v : n → F) : E.mulVec (e.symm ∘ v) = e.symm ∘ (E.map e).mulVec v := by
        funext i
        simp [Matrix.mulVec, dotProduct]
      have hh := hE ((hm x).trans ((congrArg (fun z ↦ e.symm ∘ z) heq).trans (hm y).symm))
      exact funext fun i ↦ e.symm.injective (congrFun hh i)
    have hh : (A⁻¹).val * E.map e = (E.map e).map e.symm * (B⁻¹).val := by
      rw [show (E.map e).map e.symm = E from by ext; simp]
      rw [← Matrix.mul_one ((A⁻¹).val * _), ← B.mul_inv, Matrix.mul_assoc,
        ← Matrix.mul_assoc (E.map e), ← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        A.inv_mul, Matrix.one_mul]
    have hb := finsum_ord_det_bounds_of_intertwiner hF e.symm s hs' he hh hA
    simp only [← GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val] at hb ⊢
    simpa [finsum_neg_distrib] using hb

end Exterior

end TauCeti.Place
