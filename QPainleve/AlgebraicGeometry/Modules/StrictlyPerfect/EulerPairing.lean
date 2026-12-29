/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Determinant
public import QPainleve.AlgebraicGeometry.VectorBundle.Determinant.EulerCharacteristic
public import QPainleve.AlgebraicGeometry.Chow.CartierIntersection
public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.Zero
import QPainleve.AlgebraicGeometry.IntersectionNumber.ConnectedComponents
import QPainleve.AlgebraicGeometry.IntersectionNumber.Hom
import QPainleve.AlgebraicGeometry.Cohomology.ConnectedComponents
import QPainleve.AlgebraicGeometry.VectorBundle.Determinant.Dual
import QPainleve.AlgebraicGeometry.VectorBundle.Zero

/-!
# The Euler pairing of a strictly perfect complex with a line on a curve

The alternating sum of Euler characteristics of the dual terms tensored
with the direct image of the line is the virtual rank times the Euler
characteristic of the line minus the degree of the determinant. The virtual rank
must be constant along the image. The curve may be disconnected or nonreduced.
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
  have hz (n : ℤ) (hn : n ∉ s) : eulerCharBelow k X ((h.term n).dual.obj ⊗ M) b = 0 := by
    have hd := (h.term n).isZero_dual_obj_iff.mpr (by rw [term_obj]; exact hs n hn)
    exact eulerCharBelow_eq_zero_of_isZero k ((tensorRight M).map_isZero hd) b
  simpa only [eulerPairingBelow_def, TauCeti.finiteEulerSum_def, Int.zsmul_eq_mul] using
    (TauCeti.finiteEulerSum_eq_finsum _ hz).symm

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

private theorem eulerCharBelow_dual_tensor_biprod {E F G : FiniteLocallyFreeSheaf X}
    (e : G.obj ≅ E.obj ⊞ F.obj) (M : X.Modules) (b : ℕ)
    (hE : ∀ i < b, FiniteDimensional k (Cohomology (E.dual.obj ⊗ M) i))
    (hF : ∀ i < b, FiniteDimensional k (Cohomology (F.dual.obj ⊗ M) i)) :
    eulerCharBelow k X (G.dual.obj ⊗ M) b =
      eulerCharBelow k X (E.dual.obj ⊗ M) b + eulerCharBelow k X (F.dual.obj ⊗ M) b := by
  let ι := (isFiniteLocallyFree X).ι
  have := preservesBinaryBiproducts_of_preservesBinaryProducts ι
  let t : G ≅ E ⊞ F := ObjectProperty.isoMk _ (e ≪≫ (ι.mapBiprod E F).symm)
  let D := (FiniteLocallyFreeSheaf.dualEquiv (X := X)).inverse
  have := preservesBinaryBiproducts_of_preservesBinaryProducts D
  let a : G.dual ≅ E.dual ⊞ F.dual :=
    D.mapIso (t.symm.op ≪≫ biprod.opIso E F) ≪≫ D.mapBiprod _ _
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorRight M)
  let a' : G.dual.obj ⊗ M ≅ (E.dual.obj ⊗ M) ⊞ (F.dual.obj ⊗ M) :=
    (tensorRight M).mapIso (ι.mapIso a ≪≫ ι.mapBiprod _ _) ≪≫ (tensorRight M).mapBiprod _ _
  rw [eulerCharBelow_congr k a', eulerCharBelow_biprod k _ _ b hE hF]

/-- At any cutoff with finite-dimensional cohomology for both sets of twisted dual terms,
the pairing of the cone is the target pairing minus the source pairing. -/
theorem eulerPairingBelow_mappingCone {L : CochainComplex X.Modules ℤ}
    (hK : isStrictlyPerfect X K) (hL : isStrictlyPerfect X L) (f : K ⟶ L)
    (M : X.Modules) (b : ℕ)
    (h₁ : ∀ n : ℤ, ∀ i < b, FiniteDimensional k (Cohomology ((hK.term n).dual.obj ⊗ M) i))
    (h₂ : ∀ n : ℤ, ∀ i < b, FiniteDimensional k (Cohomology ((hL.term n).dual.obj ⊗ M) i)) :
    eulerPairingBelow k ((isStrictlyPerfect X).prop_mappingCone f hK hL) M b =
      hL.eulerPairingBelow k M b - hK.eulerPairingBelow k M b := by
  have hS : isStrictlyPerfect X (K⟦(1 : ℤ)⟧) := (isStrictlyPerfect X).le_shift 1 K hK
  obtain ⟨s, hs⟩ := hS.support
  obtain ⟨t, ht⟩ := hL.support
  have hS' (n : ℤ) (hn : n ∉ s ∪ t) := hs n (fun h ↦ hn (Finset.mem_union_left _ h))
  have hL' (n : ℤ) (hn : n ∉ s ∪ t) := ht n (fun h ↦ hn (Finset.mem_union_right _ h))
  have hc (n : ℤ) (hn : n ∉ s ∪ t) : IsZero ((mappingCone f).X n) := by
    rw [mappingCone.isZero_X_iff]
    exact ⟨by rw [← shiftFunctor_obj_X' K 1 n]; exact hS' n hn, hL' n hn⟩
  have hshift := eulerPairingBelow_shift k 1 hS M b
  rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_mul] at hshift
  rw [sub_eq_add_neg, add_comm, ← hshift,
    eulerPairingBelow_eq_sum k _ M b hc, hS.eulerPairingBelow_eq_sum k M b hS',
    hL.eulerPairingBelow_eq_sum k M b hL', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← mul_add, hK.term_shift]
  exact congrArg (_ * ·) (eulerCharBelow_dual_tensor_biprod k
    (by simp only [term_obj]; exact HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl)
    M b (h₁ _) (h₂ _))

/-- Pairing with a zero sheaf gives zero at every cutoff. -/
@[simp] theorem eulerPairingBelow_eq_zero_of_isZero (h : isStrictlyPerfect X K)
    {M : X.Modules} (hM : IsZero M) (b : ℕ) : h.eulerPairingBelow k M b = 0 := by
  have hz (n : ℤ) : eulerCharBelow k X ((h.term n).dual.obj ⊗ M) b = 0 :=
    eulerCharBelow_eq_zero_of_isZero k ((tensorLeft (h.term n).dual.obj).map_isZero hM) b
  simp only [eulerPairingBelow_def, hz, mul_zero, finsum_zero]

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
      (pullback (Scheme.Opens.ι D.opens)).obj M ≅
        (pullback (Scheme.Opens.ι D.opens ≫ i)).obj E.obj ⊗
          ((InvertibleSheaf.pullback (Scheme.Opens.ι D.opens)).obj L).obj :=
      (Functor.Monoidal.μIso (pullback (Scheme.Opens.ι D.opens)) _ _).symm ≪≫
      whiskerRightIso ((pullbackComp (Scheme.Opens.ι D.opens) i).app E.obj) _
  rw [eulerCharBelow_tensor_pushforward_eq_pullback_tensor k i E L.obj b,
    eulerCharBelow_eq_sum_pullback_connectedComponents k M b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [eulerCharBelow_tensor_pushforward_eq_pullback_tensor k (Scheme.Opens.ι D.opens ≫ i) E,
    eulerCharBelow_congr k (e D)]

private theorem eulerPairingBelow_pushforward_eq_sum_sub [LocallyConnectedSpace C]
    [Fintype (ConnectedComponents C)] (h : isStrictlyPerfect X K) (L : InvertibleSheaf C) :
    h.eulerPairingBelow k ((pushforward i).obj L.obj) 2 =
      (∑ D : ConnectedComponents C,
        h.virtualRank (i (Scheme.Opens.ι D.opens (Classical.arbitrary _))) *
          eulerCharBelow k _ ((InvertibleSheaf.pullback (Scheme.Opens.ι D.opens)).obj L).obj 2) -
        intersectionNumber k i h.determinantClass := by
  rw [h.eulerPairingBelow_pushforward_eq_sum_connectedComponents k i,
    intersectionNumber_eq_sum_connectedComponents k i, ← Finset.sum_sub_distrib]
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
    {r : ℤ} (hr : ∀ c, h.virtualRank (i c) = r) :
    h.eulerPairingBelow k ((pushforward i).obj L.obj) 2 =
      r * eulerCharBelow k C L.obj 2 -
        intersectionNumber k i h.determinantClass := by
  have : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
  let := Fintype.ofFinite (ConnectedComponents C)
  rw [h.eulerPairingBelow_pushforward_eq_sum_sub k hC i,
    eulerCharBelow_eq_sum_pullback_connectedComponents k L.obj 2, Finset.mul_sum]
  simp only [hr, InvertibleSheaf.pullback_obj_obj]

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

/-- For constant virtual rank along the image, an Euler-zero line
pairs by the negative of the intersection with the determinant. -/
theorem eulerPairingBelow_pushforward_of_eulerCharBelow_eq_zero
    (h : isStrictlyPerfect X K) (hi : ∀ c d : C, h.virtualRank (i c) = h.virtualRank (i d))
    (L : InvertibleSheaf C) (hL : eulerCharBelow k C L.obj 2 = 0) :
    h.eulerPairingBelow k ((pushforward i).obj L.obj) 2 =
      -intersectionNumber k i h.determinantClass := by
  obtain ⟨r, hr⟩ := Function.isConst_iff_exists_forall_eq.mp
    (show Function.IsConst (fun c ↦ h.virtualRank (i c)) from hi)
  rw [h.eulerPairingBelow_pushforward_eq k hC i L (r := r) hr,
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
    (hi : ∀ c d : I.subscheme,
      hA.virtualRank (I.subschemeι c) = hA.virtualRank (I.subschemeι d))
    (L : InvertibleSheaf I.subscheme)
    (hL : Scheme.Modules.eulerCharBelow k I.subscheme L.obj 2 = 0) :
    -hA.eulerPairingBelow k ((pushforward I.subschemeι).obj L.obj) 2 =
      Chow.classIntersectionNumber k Y hA.determinantClass
        (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  rw [hA.eulerPairingBelow_pushforward_of_eulerCharBelow_eq_zero k hd I.subschemeι hi L hL,
    neg_neg, Chow.classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier k hI hd]

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect
