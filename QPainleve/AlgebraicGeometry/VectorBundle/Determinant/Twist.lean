/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Biproduct
import TauCeti.AlgebraicGeometry.Modules.Clopen
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Pushforward
import TauCeti.AlgebraicGeometry.ProjectiveBundle.TautologicalSequence
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Determinant of a vector bundle twisted by a line bundle

For a bundle of rank `r`, twisting by a line bundle multiplies its
determinant class by the `r`-th power of the class of the line bundle.
We prove the identity on the projective bundle by induction on the rank
using its universal quotient. Pullback to the projective bundle is injective
on the Picard group by the projection formula and the computation of the
direct image of the structure sheaf.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open ProjectiveBundles projectiveBundle FiniteLocallyFreeSheaf

universe u

variable {X Y : Scheme.{u}}

namespace ProjectiveBundles.projectiveBundle

/-- The projective bundle of a vector bundle of nowhere zero rank has
structure sheaf with direct image isomorphic to the structure sheaf. -/
noncomputable def pushforwardUnitIso (E : FiniteLocallyFreeSheaf X)
    (h : ∀ x, E.rank x ≠ 0) :
    (Scheme.Modules.pushforward (projection X E.obj)).obj
      (𝟙_ (projectiveBundle X E.obj).Modules) ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.pushforward _).mapIso (unitIsoTwistingSheafZero X E.obj) ≪≫
    (symmetricPowerIsoPushforwardTwistingSheaf E (d := 0) (n := 0) rfl (fun _ ↦ h)).symm ≪≫
    eqToIso (symmetricPower_obj_obj 0 E) ≪≫
    (SheafOfModules.symmetricPowerZeroIso X.sheaf).app E.obj

end ProjectiveBundles.projectiveBundle

namespace LineBundleClass

/-- If the structure sheaf has direct image isomorphic to the structure
sheaf, pullback detects equality of line bundle classes. -/
theorem pullback_injective_of_pushforward_unit (f : Y ⟶ X)
    (e : (Scheme.Modules.pushforward f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules) :
    Function.Injective (pullback f) := by
  have he (L : InvertibleSheaf X) : L.obj ≅
      (Scheme.Modules.pushforward f).obj ((InvertibleSheaf.pullback f).obj L).obj :=
    (λ_ L.obj).symm ≪≫ (e.symm ▷ᵢ L.obj) ≪≫
      f.pushforwardTensorPullbackIso _ ((InvertibleSheaf.toFiniteLocallyFree X).obj L) ≪≫
      (Scheme.Modules.pushforward f).mapIso (λ_ _)
  intro a b hab
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨M, rfl⟩ := mk_surjective b
  rw [pullback_mk, pullback_mk, mk_eq_mk_iff] at hab
  obtain ⟨i⟩ := hab
  exact mk_eq_mk_iff.mpr ⟨he L ≪≫ (Scheme.Modules.pushforward f).mapIso i ≪≫ (he M).symm⟩

/-- Pullback to the projective bundle of a vector bundle of nowhere zero
rank is injective on the Picard group. -/
theorem pullback_projection_injective (E : FiniteLocallyFreeSheaf X) (h : ∀ x, E.rank x ≠ 0) :
    Function.Injective (pullback (projection X E.obj)) :=
  pullback_injective_of_pushforward_unit _ (pushforwardUnitIso E h)

/-- Determinant classes of finite locally free sheaves commute with arbitrary pullback. -/
theorem pullback_mk_det (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) :
    pullback f (mk E.det) = mk ((FiniteLocallyFreeSheaf.pullback f).obj E).det := by
  rw [pullback_mk]
  exact mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible Y).ι.mapIso (pullbackDetIso f E)⟩

private lemma pullback_mk_det_tensor (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X)
    (L : InvertibleSheaf X) :
    pullback f (mk (E ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj L).det) =
      mk (((FiniteLocallyFreeSheaf.pullback f).obj E) ⊗
        (InvertibleSheaf.toFiniteLocallyFree Y).obj ((InvertibleSheaf.pullback f).obj L)).det := by
  rw [pullback_mk_det]
  refine mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible Y).ι.mapIso
    (detCongr ((Scheme.Modules.isFiniteLocallyFree Y).isoMk ?_))⟩
  rw [pullback_obj_obj]
  change _ ≅ ((FiniteLocallyFreeSheaf.pullback f).obj E).obj ⊗
    ((InvertibleSheaf.pullback f).obj L).obj
  rw [pullback_obj_obj, InvertibleSheaf.pullback_obj_obj]
  exact (Functor.Monoidal.μIso (Scheme.Modules.pullback f) E.obj L.obj).symm

private lemma mk_det_tensor_of_shortExact {E F : FiniteLocallyFreeSheaf X}
    {M : InvertibleSheaf X} {f : E.obj ⟶ F.obj} {g : F.obj ⟶ M.obj} {hz : f ≫ g = 0}
    (hs : (ShortComplex.mk f g hz).ShortExact) (L : InvertibleSheaf X) (r : ℕ)
    (ih : mk (E ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj L).det =
      mk E.det * mk L ^ r) :
    mk (F ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj L).det =
      mk F.det * mk L ^ (r + 1) := by
  let T := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  have ht := hs.map_of_exact (tensorRight L.obj)
  rw [mk_det_of_shortExact (E := E ⊗ T) (F := F ⊗ T)
      (G := (InvertibleSheaf.toFiniteLocallyFree X).obj (M ⊗ L)) ht,
    mk_det_of_shortExact (E := E) (F := F)
      (G := (InvertibleSheaf.toFiniteLocallyFree X).obj M) hs,
    mk_det_toFiniteLocallyFree, mk_det_toFiniteLocallyFree, mk_tensorObj, ih, pow_succ]
  ac_rfl

/-- Twisting a vector bundle of rank `r` by a line bundle multiplies its
determinant class by the `r`-th power of the class of the line bundle. -/
theorem mk_det_tensor (E : FiniteLocallyFreeSheaf X) (L : InvertibleSheaf X)
    (r : ℕ) (h : ∀ x, E.rank x = r) :
    mk (E ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj L).det = mk E.det * mk L ^ r := by
  induction r generalizing X with
  | zero =>
    have he := (isZero_obj_iff_forall_rank_eq_zero E).mpr h
    have ht := (tensorRight L.obj).map_isZero he
    rw [mk_det_eq_one_of_isZero (E := E) he, mk_det_eq_one_of_isZero ht, pow_zero, mul_one]
  | succ r ih =>
    let π := projection X E.obj
    let B : FiniteLocallyFreeSheaf (projectiveBundle X E.obj) :=
      ⟨kernel (universalQuotient X E.obj), isFiniteLocallyFree_kernel_universalQuotient E⟩
    let M := twistingSheaf X E.obj 1
    let F := (FiniteLocallyFreeSheaf.pullback π).obj E
    let e : (Scheme.Modules.pullback π).obj E.obj ≅ F.obj :=
      eqToIso (pullback_obj_obj π E).symm
    let g := universalQuotient X E.obj
    have hz : (kernel.ι g ≫ e.hom) ≫ (e.inv ≫ g) = 0 := by simp
    have hs : (ShortComplex.mk _ _ hz).ShortExact := by
      refine ShortComplex.shortExact_of_iso ?_ (shortExact_universalQuotient E.obj)
      exact ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp [g]) (by simp [g])
    have hb (x : projectiveBundle X E.obj) : B.rank x = r := by
      have hh := rank_apply_of_shortExact (E := B) (F := F)
        (G := (InvertibleSheaf.toFiniteLocallyFree _).obj M) hs x
      rw [InvertibleSheaf.rank_toFiniteLocallyFree_apply, show F.rank x = r + 1 from
        (rank_pullback_apply π E x).trans (h _)] at hh
      lia
    apply pullback_projection_injective E (fun x ↦ by rw [h]; lia)
    rw [pullback_mk_det_tensor, pullback_mul, pullback_mk_det, pullback_pow, pullback_mk]
    exact mk_det_tensor_of_shortExact (E := B) (F := F) (M := M) hs _ _ (ih B _ hb)

/-- A pairwise disjoint open cover detects equality in the Picard group. -/
theorem eq_of_pullback_eq_of_disjoint {I : Type u} (U : I → X.Opens)
    (hc : ⨆ i, U i = ⊤) (hd : Pairwise (Function.onFun Disjoint U))
    {a b : LineBundleClass X} (h : ∀ i, pullback (U i).ι a = pullback (U i).ι b) : a = b := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨M, rfl⟩ := mk_surjective b
  simp only [pullback_mk, mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj] at h
  refine mk_eq_mk_iff.mpr ⟨Scheme.Modules.isoOfClopenCover U hc hd fun i ↦ ?_⟩
  let t := Scheme.Modules.restrictFunctorIsoPullback (U i).ι
  exact t.app _ ≪≫ (h i).some ≪≫ (t.app _).symm

/-- A weighted product of determinants twists by the total rank. Only
the weighted rank needs to be constant. The individual ranks may vary. -/
theorem prod_mk_det_tensor {I : Type*} (s : Finset I) (E : I → FiniteLocallyFreeSheaf X)
    (L : InvertibleSheaf X) (w : I → ℤ) (r : ℤ)
    (h : ∀ x, ∑ i ∈ s, w i * (E i).rank x = r) :
    (∏ i ∈ s, mk (E i ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj L).det ^ w i) =
      (∏ i ∈ s, mk (E i).det ^ w i) * mk L ^ r := by
  let p : X → (s → ℕ) := fun x i ↦ (E i).rank x
  let e := (equivShrink.{u} (Set.range p)).symm
  let U (v : Shrink.{u} (Set.range p)) : X.Opens :=
    ⟨⋂ i : s, {x | (E i).rank x = (e v).val i},
      isOpen_iInter_of_finite fun i ↦ (E i).rank.isLocallyConstant.isOpen_fiber _⟩
  have mem (x : X) (v) : x ∈ U v ↔ p x = (e v).val :=
    Set.mem_iInter.trans funext_iff.symm
  have hc : ⨆ v, U v = ⊤ :=
    top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr
      ⟨e.symm ⟨p x, x, rfl⟩, (mem x _).mpr (by simp)⟩
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro v v' hv
    refine disjoint_iff_inf_le.mpr fun x hx ↦ hv (e.injective (Subtype.ext ?_))
    exact ((mem x v).mp hx.1).symm.trans ((mem x v').mp hx.2)
  apply eq_of_pullback_eq_of_disjoint U hc hd
  intro v
  obtain ⟨x, hx⟩ := (e v).property
  let j := (U v).ι
  have hr (i : I) (hi : i ∈ s) (y : (U v : Scheme)) :
      ((FiniteLocallyFreeSheaf.pullback j).obj (E i)).rank y = (E i).rank x := by
    rw [rank_pullback_apply]
    exact congrFun (((mem (j y) v).mp y.property).trans hx.symm) ⟨i, hi⟩
  rw [← pullbackHom_apply, ← pullbackHom_apply, map_mul, map_prod, map_prod]
  simp only [map_zpow, pullbackHom_apply]
  rw [← h x]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_prod, ofMul_zpow, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [pullback_mk_det_tensor, pullback_mk_det, pullback_mk, mk_det_tensor _ _ _ (hr i hi),
    ofMul_mul, smul_add, ← zpow_natCast,
    ofMul_zpow, smul_smul]

end LineBundleClass

end TauCeti.AlgebraicGeometry
