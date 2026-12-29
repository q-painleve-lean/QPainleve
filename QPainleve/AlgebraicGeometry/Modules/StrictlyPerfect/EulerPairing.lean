/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Determinant
public import QPainleve.AlgebraicGeometry.VectorBundle.Determinant.EulerCharacteristic
public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection.Cartier
import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.Zero
import QPainleve.AlgebraicGeometry.IntersectionNumber.Hom
import QPainleve.AlgebraicGeometry.VectorBundle.Determinant.Dual
import TauCeti.AlgebraicGeometry.Cohomology.ConnectedComponents.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank

/-!
# The Euler pairing of a strictly perfect complex with a line on a curve

The alternating sum of Euler characteristics of the dual terms tensored
with the direct image of the line is the virtual rank times the Euler
characteristic of the line minus the degree of the determinant. The curve
can be reducible or nonreduced.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CochainComplex
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {C : Scheme.{u}} [C.Over (Spec (.of k))] {K : CochainComplex X.Modules ℤ}

namespace isStrictlyPerfect

/-- Alternating Euler pairing with `M`, counting sheaf cohomology in degrees
strictly below `b` in each term. Dualization reverses degrees and preserves parity. -/
def eulerPairingBelow (h : isStrictlyPerfect X K) (M : X.Modules) (b : ℕ) : ℤ :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * eulerCharBelow k X ((h.term n).dual.obj ⊗ M) b

theorem eulerPairingBelow_def (h : isStrictlyPerfect X K) (M : X.Modules) (b : ℕ) :
    h.eulerPairingBelow k M b =
      ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * eulerCharBelow k X ((h.term n).dual.obj ⊗ M) b := (rfl)

/-- Isomorphic coefficient sheaves give the same pairing at every cutoff. -/
theorem eulerPairingBelow_congr (h : isStrictlyPerfect X K) {M N : X.Modules}
    (e : M ≅ N) (b : ℕ) : h.eulerPairingBelow k M b = h.eulerPairingBelow k N b := by
  rw [eulerPairingBelow_def, eulerPairingBelow_def]
  exact finsum_congr fun n ↦ congrArg (_ * ·)
    (eulerCharBelow_congr k ((tensorLeft (h.term n).dual.obj).mapIso e) b)

@[simp] theorem eulerPairingBelow_zero (h : isStrictlyPerfect X K) (M : X.Modules) :
    h.eulerPairingBelow k M 0 = 0 := by
  simp [eulerPairingBelow_def, eulerCharBelow_zero]

/-- Any finite set containing the nonzero terms computes the Euler pairing. -/
theorem eulerPairingBelow_eq_sum (h : isStrictlyPerfect X K) (M : X.Modules) (b : ℕ)
    {s : Finset ℤ} (hs : ∀ n ∉ s, IsZero (K.X n)) :
    h.eulerPairingBelow k M b =
      ∑ n ∈ s, (n.negOnePow : ℤ) * eulerCharBelow k X ((h.term n).dual.obj ⊗ M) b := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  by_contra he
  have hz : IsZero (h.term n).dual.obj := by
    rw [FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero,
      FiniteLocallyFreeSheaf.rank_dual, ← FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero]
    rw [term_obj]
    exact hs n he
  exact hn ((congrArg (_ * ·) (eulerCharBelow_eq_zero_of_isZero k
    ((tensorRight M).map_isZero hz) b)).trans (mul_zero _))

/-- The zero complex pairs to zero at every cutoff. -/
@[simp]
theorem eulerPairingBelow_zero_complex (M : X.Modules) (b : ℕ) :
    (isStrictlyPerfect_zero X).eulerPairingBelow k M b = 0 := by
  rw [eulerPairingBelow_eq_sum k _ M b (s := ∅)
    (fun n _ ↦ (HomologicalComplex.eval X.Modules (.up ℤ) n).map_isZero (isZero_zero _)),
    Finset.sum_empty]

/-- A bundle placed in degree `n` contributes with sign `(-1)ⁿ`. -/
@[simp]
theorem eulerPairingBelow_single (E : FiniteLocallyFreeSheaf X) (n : ℤ)
    (M : X.Modules) (b : ℕ) :
    (isStrictlyPerfect_single n E.property).eulerPairingBelow k M b =
      (n.negOnePow : ℤ) * eulerCharBelow k X (E.dual.obj ⊗ M) b := by
  have he := isStrictlyPerfect_single n E.property
  have hs (i : ℤ) (hi : i ∉ ({n} : Finset ℤ)) :=
    HomologicalComplex.isZero_single_obj_X (.up ℤ) n E.obj i (by simpa using hi)
  rw [he.eulerPairingBelow_eq_sum k M b hs, Finset.sum_singleton, term_single]

/-- An odd shift changes the sign of the Euler pairing. -/
@[simp]
theorem eulerPairingBelow_shift (m : ℤ) (h' : isStrictlyPerfect X (K⟦m⟧))
    (M : X.Modules) (b : ℕ) :
    h'.eulerPairingBelow k M b = (m.negOnePow : ℤ) *
      eulerPairingBelow k (((isStrictlyPerfect X).prop_shift_iff_of_isStableUnderShift K m).mp h')
        M b := by
  have h := ((isStrictlyPerfect X).prop_shift_iff_of_isStableUnderShift K m).mp h'
  change _ = (m.negOnePow : ℤ) * h.eulerPairingBelow k M b
  rw [eulerPairingBelow_def, eulerPairingBelow_def, mul_finsum,
    ← finsum_comp_equiv (Equiv.addLeft (-m))]
  refine finsum_congr fun n ↦ ?_
  have ht : h'.term (-m + n) = h.term n :=
    (h.term_shift m _).trans (congrArg h.term (by lia))
  rw [Equiv.coe_addLeft, ht, Int.negOnePow_add, Int.negOnePow_neg, Units.val_mul, mul_assoc]

/-- Pairing with a zero sheaf gives zero at every cutoff. -/
theorem eulerPairingBelow_eq_zero_of_isZero (h : isStrictlyPerfect X K)
    {M : X.Modules} (hM : IsZero M) (b : ℕ) : h.eulerPairingBelow k M b = 0 := by
  have hz (n : ℤ) : eulerCharBelow k X ((h.term n).dual.obj ⊗ M) b = 0 :=
    eulerCharBelow_eq_zero_of_isZero k ((tensorLeft (h.term n).dual.obj).map_isZero hM) b
  simp only [eulerPairingBelow_def, hz, mul_zero, finsum_zero]

/-- The pairing vanishes on an empty ambient scheme. -/
@[simp]
theorem eulerPairingBelow_eq_zero_of_isEmpty [IsEmpty X] (h : isStrictlyPerfect X K)
    (M : X.Modules) (b : ℕ) : h.eulerPairingBelow k M b = 0 := by
  rw [h.eulerPairingBelow_eq_sum k M b (s := ∅)
    (fun n _ ↦ Scheme.Modules.isZero_of_isEmpty (K.X n)), Finset.sum_empty]

end isStrictlyPerfect

variable [IsProper (C ↘ Spec (.of k))] (hC : topologicalKrullDim C ≤ 1)
  (i : C ⟶ X) [IsAffineHom i] [i.IsOver (Spec (.of k))]

namespace isStrictlyPerfect

include hC

private theorem eulerPairingBelow_pushforward_eq_of_term_rank
    (h : isStrictlyPerfect X K) (L : InvertibleSheaf C)
    (x : X) (hr : ∀ n c, (h.term n).rank (i c) = (h.term n).rank x) :
    h.eulerPairingBelow k ((pushforward i).obj L.obj) 2 =
      h.virtualRank x * eulerCharBelow k C L.obj 2 -
        intersectionNumber k i h.determinantClass := by
  obtain ⟨s, hs⟩ := h.support
  let d := intersectionNumberHomOfDimLEOne k hC i
  have he (n : ℤ) := eulerCharBelow_tensor_pushforward_eq_intersectionNumber_det_add k hC i
    (h.term n).dual (r := (h.term n).rank x)
    (fun c ↦ (FiniteLocallyFreeSheaf.rank_dual_apply _ _).trans (hr n c)) L
  have hd : intersectionNumber k i h.determinantClass =
      ∑ n ∈ s, (n.negOnePow : ℤ) * intersectionNumber k i (LineBundleClass.mk (h.term n).det) := by
    rw [← show d (Additive.ofMul h.determinantClass) =
      intersectionNumber k i h.determinantClass from intersectionNumberHomOfDimLEOne_apply _ _ _ _]
    rw [h.determinantClass_eq_prod hs, ofMul_prod, map_sum]
    simp only [ofMul_zpow, map_zsmul, smul_eq_mul, d,
      intersectionNumberHomOfDimLEOne_apply, toMul_ofMul]
  rw [h.eulerPairingBelow_eq_sum k _ _ hs, h.virtualRank_eq_sum hs, Finset.sum_mul, hd,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [he, mk_det_dual, intersectionNumber_inv_of_topologicalKrullDim_le_one k hC]
  ring

private theorem eulerPairingBelow_pushforward_eq_of_mem_connectedComponent
    (hi : ∀ c d : C, i c ∈ connectedComponent (i d)) (d : C)
    (h : isStrictlyPerfect X K) (L : InvertibleSheaf C) :
    h.eulerPairingBelow k ((pushforward i).obj L.obj) 2 =
      h.virtualRank (i d) * eulerCharBelow k C L.obj 2 -
        intersectionNumber k i h.determinantClass :=
  h.eulerPairingBelow_pushforward_eq_of_term_rank k hC i L (i d) fun n c ↦
    (h.term n).rank.apply_eq_of_isPreconnected
      isPreconnected_connectedComponent (hi c d) mem_connectedComponent

omit hC in
private theorem eulerPairingBelow_pushforward_eq_sum_connectedComponents
    [LocallyConnectedSpace C] [Fintype (ConnectedComponents C)]
    (h : isStrictlyPerfect X K) (L : InvertibleSheaf C) (b : ℕ) :
    h.eulerPairingBelow k ((pushforward i).obj L.obj) b =
      ∑ D : ConnectedComponents C, h.eulerPairingBelow k
        ((pushforward (Scheme.Opens.ι D.opens ≫ i)).obj
          ((InvertibleSheaf.pullback (Scheme.Opens.ι D.opens)).obj L).obj) b := by
  obtain ⟨s, hs⟩ := h.support
  simp only [h.eulerPairingBelow_eq_sum k _ _ hs]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  let E := (h.term n).dual
  let M := (pullback i).obj E.obj ⊗ L.obj
  have e (D : ConnectedComponents C) :
      (restrictFunctor (Scheme.Opens.ι D.opens)).obj M ≅
        (pullback (Scheme.Opens.ι D.opens ≫ i)).obj E.obj ⊗
          ((InvertibleSheaf.pullback (Scheme.Opens.ι D.opens)).obj L).obj :=
    (restrictFunctorIsoPullback (Scheme.Opens.ι D.opens)).app M ≪≫
      (Functor.Monoidal.μIso (pullback (Scheme.Opens.ι D.opens)) _ _).symm ≪≫
      whiskerRightIso ((pullbackComp (Scheme.Opens.ι D.opens) i).app E.obj) _
  have hfin (j : ℕ) (_ : j < b) (D : ConnectedComponents C) :
      FiniteDimensional k (Cohomology ((restrictFunctor (Scheme.Opens.ι D.opens)).obj M) j) := by
    have : IsProper ((Scheme.Opens.toScheme D.opens) ↘ Spec (.of k)) :=
      inferInstanceAs (IsProper (Scheme.Opens.ι D.opens ≫ (C ↘ Spec (.of k))))
    exact (finiteDimensional_cohomology_congr k (e D) j).mpr
      (finite_cohomology_of_isProper k _ j)
  rw [eulerCharBelow_tensor_pushforward_eq_pullback_tensor k i E L.obj b,
    eulerCharBelow_eq_sum_connectedComponents k M b hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [eulerCharBelow_tensor_pushforward_eq_pullback_tensor k (Scheme.Opens.ι D.opens ≫ i) E,
    eulerCharBelow_congr k (e D)]

omit hC in
private theorem eulerCharBelow_line_eq_sum [LocallyConnectedSpace C]
    [Fintype (ConnectedComponents C)] (L : InvertibleSheaf C) :
    eulerCharBelow k C L.obj 2 = ∑ D : ConnectedComponents C,
      eulerCharBelow k _ ((InvertibleSheaf.pullback (Scheme.Opens.ι D.opens)).obj L).obj 2 := by
  have e (D : ConnectedComponents C) :=
    (restrictFunctorIsoPullback (Scheme.Opens.ι D.opens)).app L.obj
  rw [eulerCharBelow_eq_sum_connectedComponents k L.obj 2]
  · exact Finset.sum_congr rfl fun D _ ↦ eulerCharBelow_congr k (e D) _
  · intro j _ D
    have : IsProper ((Scheme.Opens.toScheme D.opens) ↘ Spec (.of k)) :=
      inferInstanceAs (IsProper (Scheme.Opens.ι D.opens ≫ (C ↘ Spec (.of k))))
    exact (finiteDimensional_cohomology_congr k (e D) j).mpr
      (finite_cohomology_of_isProper k
        ((InvertibleSheaf.pullback (Scheme.Opens.ι D.opens)).obj L).obj j)

omit hC [X.Over (Spec (.of k))] [IsAffineHom i] [i.IsOver (Spec (.of k))] in
private theorem intersectionNumber_eq_sum [LocallyConnectedSpace C]
    [Fintype (ConnectedComponents C)] (a : LineBundleClass X) :
    intersectionNumber k i a = ∑ D : ConnectedComponents C,
      intersectionNumber k (Scheme.Opens.ι D.opens ≫ i) a := by
  simp only [← intersectionNumber_pullback k (Scheme.Opens.ι _) i, intersectionNumber_def k i]
  obtain ⟨L, hL⟩ := mk_surjective (LineBundleClass.pullback i a)
  rw [← hL, eulerDegree_mk, InvertibleSheaf.eulerDegree_def,
    eulerCharBelow_line_eq_sum k L, eulerCharBelow_line_eq_sum k (InvertibleSheaf.trivial C),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun D _ ↦
    (intersectionNumber_mk_eq_eulerCharBelow_sub k (Scheme.Opens.ι D.opens) L).symm

private theorem eulerPairingBelow_pushforward_eq_sum_sub [LocallyConnectedSpace C]
    [Fintype (ConnectedComponents C)] (h : isStrictlyPerfect X K) (L : InvertibleSheaf C) :
    h.eulerPairingBelow k ((pushforward i).obj L.obj) 2 =
      (∑ D : ConnectedComponents C,
        h.virtualRank (i (Scheme.Opens.ι D.opens (Classical.arbitrary _))) *
          eulerCharBelow k _ ((InvertibleSheaf.pullback (Scheme.Opens.ι D.opens)).obj L).obj 2) -
        intersectionNumber k i h.determinantClass := by
  rw [h.eulerPairingBelow_pushforward_eq_sum_connectedComponents k i,
    intersectionNumber_eq_sum k i, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  have : IsProper ((Scheme.Opens.toScheme D.opens) ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (Scheme.Opens.ι D.opens ≫ (C ↘ Spec (.of k))))
  have hd : topologicalKrullDim (Scheme.Opens.toScheme D.opens) ≤ 1 :=
    (topologicalKrullDim_subspace_le C D.opens).trans hC
  let j := Scheme.Opens.ι D.opens ≫ i
  have hj (c d : (Scheme.Opens.toScheme D.opens)) : j c ∈ connectedComponent (j d) :=
    (isPreconnected_range j.continuous).subset_connectedComponent
      (Set.mem_range_self d) (Set.mem_range_self c)
  exact h.eulerPairingBelow_pushforward_eq_of_mem_connectedComponent k hd j hj
    (Classical.arbitrary _) _

/-- For an affine map from a proper curve, only the virtual rank needs to be
constant along the curve to compute the pairing from the rank and determinant. -/
theorem eulerPairingBelow_pushforward_eq (h : isStrictlyPerfect X K) (L : InvertibleSheaf C)
    (x : X) (hr : ∀ c, h.virtualRank (i c) = h.virtualRank x) :
    h.eulerPairingBelow k ((pushforward i).obj L.obj) 2 =
      h.virtualRank x * eulerCharBelow k C L.obj 2 -
        intersectionNumber k i h.determinantClass := by
  have : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
  let := Fintype.ofFinite (ConnectedComponents C)
  rw [h.eulerPairingBelow_pushforward_eq_sum_sub k hC i, eulerCharBelow_line_eq_sum k L,
    Finset.mul_sum]
  simp only [hr]

/-- At cutoff two the pairing with a line pushed forward from a proper curve
is invariant under quasi-isomorphisms, even for disconnected curves. -/
theorem eulerPairingBelow_pushforward_eq_of_quasiIso
    {K' : CochainComplex X.Modules ℤ} (h : isStrictlyPerfect X K) (h' : isStrictlyPerfect X K')
    (f : K ⟶ K') [QuasiIso f] (L : InvertibleSheaf C) :
    h.eulerPairingBelow k ((pushforward i).obj L.obj) 2 =
      h'.eulerPairingBelow k ((pushforward i).obj L.obj) 2 := by
  have : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
  let := Fintype.ofFinite (ConnectedComponents C)
  rw [h.eulerPairingBelow_pushforward_eq_sum_sub k hC i,
    h'.eulerPairingBelow_pushforward_eq_sum_sub k hC i,
    h.virtualRank_eq_of_quasiIso h' f, h.determinantClass_eq_of_quasiIso h' f]

variable (hi : ∀ c d : C, i c ∈ connectedComponent (i d))

include hi in
/-- When the image lies in one connected component, an Euler-zero line
pairs by the negative of the intersection with the determinant. -/
theorem eulerPairingBelow_pushforward_of_eulerCharBelow_eq_zero
    (h : isStrictlyPerfect X K) (L : InvertibleSheaf C) (hL : eulerCharBelow k C L.obj 2 = 0) :
    h.eulerPairingBelow k ((pushforward i).obj L.obj) 2 =
      -intersectionNumber k i h.determinantClass := by
  rcases isEmpty_or_nonempty C with he | ⟨⟨d⟩⟩
  · have hz := (pushforward i).map_isZero (Scheme.Modules.isZero_of_isEmpty L.obj)
    rw [h.eulerPairingBelow_eq_zero_of_isZero k hz, intersectionNumber_eq_zero_of_isEmpty, neg_zero]
  · rw [h.eulerPairingBelow_pushforward_eq_of_mem_connectedComponent k hC i hi d,
      hL, mul_zero, zero_sub]

end isStrictlyPerfect

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

variable (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] {I : Y.IdealSheafData}
    {A : CochainComplex Y.Modules ℤ}

/-- Pairing with an Euler-zero line supported on a Cartier divisor gives
the negative intersection of the determinant with the divisor. -/
theorem neg_eulerPairingBelow_pushforward_eq_classIntersectionNumber
    (hA : isStrictlyPerfect Y A)
    (hI : I.IsEffectiveCartier) (hd : topologicalKrullDim I.subscheme ≤ 1)
    (hi : ∀ c d : I.subscheme, I.subschemeι c ∈ connectedComponent (I.subschemeι d))
    (L : InvertibleSheaf I.subscheme)
    (hL : Scheme.Modules.eulerCharBelow k I.subscheme L.obj 2 = 0) :
    -hA.eulerPairingBelow k ((pushforward I.subschemeι).obj L.obj) 2 =
      Chow.classIntersectionNumber k Y hA.determinantClass
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  rw [hA.eulerPairingBelow_pushforward_of_eulerCharBelow_eq_zero k hd I.subschemeι hi L hL,
    neg_neg, Chow.classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier k hI hd]

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect
