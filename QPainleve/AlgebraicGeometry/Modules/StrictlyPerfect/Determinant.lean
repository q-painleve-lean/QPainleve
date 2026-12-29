/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact.LocallyConstantRank

/-!
# Determinant class and virtual rank of a strictly perfect complex

For a bounded complex of finite locally free sheaves, the determinant class
is the alternating product of the determinant classes of its terms. Ranks
can vary between connected components, so the virtual rank is computed
pointwise. We compute both invariants together.

The cycles of an acyclic complex are finite locally free by descending
induction. The determinant and rank identities for the resulting short
exact sequences telescope. Applying this to a mapping cone gives invariance
under quasi-isomorphisms between strictly perfect complexes.
-/

public section

open CategoryTheory Limits HomologicalComplex CochainComplex
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} {K L : CochainComplex X.Modules ℤ}

namespace isStrictlyPerfect

open LineBundleClass FiniteLocallyFreeSheaf

/-- The bundle in degree `n` of a strictly perfect complex. -/
def term (h : isStrictlyPerfect X K) (n : ℤ) : FiniteLocallyFreeSheaf X :=
  ⟨K.X n, (isStrictlyPerfect_iff K).mp h |>.2 n⟩

@[simp]
lemma term_obj (h : isStrictlyPerfect X K) (n : ℤ) : (h.term n).obj = K.X n := by rfl

/-- Cycles are finite locally free from the last possible nonvanishing
cohomology degree onwards. -/
theorem isFiniteLocallyFree_cycles (h : isStrictlyPerfect X K) (n : ℤ)
    (hex : ∀ i, n < i → K.ExactAt i) : isFiniteLocallyFree X (K.cycles n) := by
  obtain ⟨⟨_, b, _, hb⟩, _⟩ := (isStrictlyPerfect_iff_exists_bounds K).mp h
  have above (i : ℤ) (hi : b < i) : isFiniteLocallyFree X (K.cycles i) :=
    (isFiniteLocallyFree X).prop_of_isZero ((hb i (.inr hi)).of_mono (K.iCycles i))
  induction n using Int.inductionOn' (b := b + 1) with
  | zero => exact above (b + 1) (by lia)
  | succ i hi _ => exact above _ (by lia)
  | pred i _ ih =>
    have hs := K.shortExact_mk_iCycles_toCycles (i - 1) i (by simp) (hex i (by lia))
    exact hs.isFiniteLocallyFree_X₁ (h.term (i - 1)).property (ih fun j hj ↦ hex j (by lia))

private noncomputable def value (E : FiniteLocallyFreeSheaf X) :
    Additive (LineBundleClass X) × (X → ℤ) :=
  (Additive.ofMul (LineBundleClass.mk E.det), fun x ↦ E.rank x)

private lemma value_iso {E F : FiniteLocallyFreeSheaf X} (e : E.obj ≅ F.obj) :
    value E = value F := by
  have h : LineBundleClass.mk E.det = LineBundleClass.mk F.det :=
    mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible X).ι.mapIso (detCongr
      ((isFiniteLocallyFree X).isoMk e))⟩
  simp only [value, h, rank_eq_of_iso (E := E) (F := F) e]

private lemma value_add {E F G : FiniteLocallyFreeSheaf X}
    {f : E.obj ⟶ F.obj} {g : F.obj ⟶ G.obj} {hz : f ≫ g = 0}
    (hs : (ShortComplex.mk f g hz).ShortExact) : value F = value E + value G := by
  refine Prod.ext ?_ (funext fun x ↦ ?_)
  · exact (congrArg Additive.ofMul (mk_det_of_shortExact hs)).trans (ofMul_mul _ _)
  · change (F.rank x : ℤ) = E.rank x + (G.rank x : ℤ)
    rw [rank_apply_of_shortExact hs, Nat.cast_add]

private lemma value_zero {E : FiniteLocallyFreeSheaf X} (h : IsZero E.obj) : value E = 0 := by
  have hs : (ShortComplex.mk (𝟙 E.obj) (𝟙 E.obj) (h.eq_of_src _ _)).ShortExact :=
    ⟨ShortComplex.exact_of_isZero_X₂ _ h⟩
  exact add_left_cancel ((value_add hs).symm.trans (add_zero _).symm)

private noncomputable def alternating (h : isStrictlyPerfect X K) :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℤ) • value (h.term n)

private lemma alternating_sum (h : isStrictlyPerfect X K)
    {s : Finset ℤ} (hs : ∀ n ∉ s, IsZero (K.X n)) :
    h.alternating = finiteEulerSum (fun n ↦ value (h.term n)) s :=
  (finiteEulerSum_eq_finsum _ fun n hn ↦ value_zero (hs n hn)).symm

/-- The alternating product of determinant classes, in the Picard group of `X`. -/
noncomputable def determinantClass (h : isStrictlyPerfect X K) : LineBundleClass X :=
  Additive.toMul h.alternating.1

/-- The virtual rank is the alternating sum of ranks at the given point. -/
noncomputable def virtualRank (h : isStrictlyPerfect X K) (x : X) : ℤ :=
  h.alternating.2 x

/-- Any finite set containing the degrees of the nonzero terms computes
the determinant class. In negative odd degrees the exponent is still `-1`. -/
theorem determinantClass_eq_prod (h : isStrictlyPerfect X K)
    {s : Finset ℤ} (hs : ∀ n ∉ s, IsZero (K.X n)) :
    h.determinantClass = ∏ n ∈ s, LineBundleClass.mk (h.term n).det ^ (n.negOnePow : ℤ) := by
  apply Additive.ofMul.injective
  change h.alternating.1 = _
  simp only [alternating_sum h hs, finiteEulerSum_def, Prod.fst_sum, Prod.smul_fst,
    value, ofMul_prod, ofMul_zpow]

/-- Any finite set containing the degrees of the nonzero terms computes
the virtual rank. -/
theorem virtualRank_eq_sum (h : isStrictlyPerfect X K)
    {s : Finset ℤ} (hs : ∀ n ∉ s, IsZero (K.X n)) (x : X) :
    h.virtualRank x = ∑ n ∈ s, (n.negOnePow : ℤ) * ((h.term n).rank x : ℤ) := by
  simp only [virtualRank, alternating_sum h hs, finiteEulerSum_def, Prod.snd_sum,
    Prod.smul_snd, value, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma support (h : isStrictlyPerfect X K) :
    ∃ s : Finset ℤ, ∀ n ∉ s, IsZero (K.X n) :=
  (bounded_iff_exists_finset_isZero_X _ _).mp ((isStrictlyPerfect_iff K).mp h).1

private lemma alternating_shift (h : isStrictlyPerfect X K) (m : ℤ)
    (h' : isStrictlyPerfect X (K⟦m⟧)) :
    h'.alternating = (m.negOnePow : ℤ) • h.alternating := by
  obtain ⟨s, hs⟩ := h'.support
  have ht (n : ℤ) (hn : n ∉ s.map (Equiv.addRight m).toEmbedding) : IsZero (K.X n) := by
    have hu : n - m ∉ s := fun hu ↦ hn (Finset.mem_map.mpr ⟨n - m, hu, sub_add_cancel _ _⟩)
    exact (hs _ hu).of_iso (K.shiftFunctorObjXIso m (n - m) n (by lia)).symm
  rw [h'.alternating_sum hs, h.alternating_sum ht, ← finiteEulerSum_reindex_add]
  exact finiteEulerSum_congr fun n _ ↦ value_iso (K.shiftFunctorObjXIso m n _ rfl)

/-- Shifting by an odd number of degrees dualizes the determinant class. -/
@[simp]
theorem determinantClass_shift (h : isStrictlyPerfect X K) (m : ℤ) :
    determinantClass (K := K⟦m⟧) ((isStrictlyPerfect X).le_shift m K h) =
      h.determinantClass ^ (m.negOnePow : ℤ) := by
  apply Additive.ofMul.injective
  rw [ofMul_zpow]
  exact congrArg Prod.fst (h.alternating_shift m _)

/-- The virtual rank changes sign under an odd shift. -/
@[simp]
theorem virtualRank_shift (h : isStrictlyPerfect X K) (m : ℤ) (x : X) :
    virtualRank (K := K⟦m⟧) ((isStrictlyPerfect X).le_shift m K h) x =
      (m.negOnePow : ℤ) * h.virtualRank x := by
  have h' : isStrictlyPerfect X (K⟦m⟧) := (isStrictlyPerfect X).le_shift m K h
  change h'.alternating.2 x = _
  rw [h.alternating_shift m, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  rfl

private lemma alternating_mappingCone (hK : isStrictlyPerfect X K) (hL : isStrictlyPerfect X L)
    (f : K ⟶ L) (h : isStrictlyPerfect X (mappingCone f)) :
    h.alternating = hL.alternating - hK.alternating := by
  have h' : isStrictlyPerfect X (K⟦(1 : ℤ)⟧) := (isStrictlyPerfect X).le_shift (1 : ℤ) K hK
  suffices h.alternating = h'.alternating + hL.alternating by
    rw [this, hK.alternating_shift 1, Int.negOnePow_one, Units.val_neg, Units.val_one,
      neg_one_smul, add_comm, sub_eq_add_neg]
  obtain ⟨s, hs⟩ := h.support
  have hu (n : ℤ) (hn : n ∉ s) := (mappingCone.isZero_X_iff f n).mp (hs n hn)
  have ht (n : ℤ) (hn : n ∉ s) : IsZero ((K⟦(1 : ℤ)⟧).X n) :=
    (hu n hn).1.of_iso (K.shiftFunctorObjXIso 1 n _ rfl)
  rw [h.alternating_sum hs, h'.alternating_sum ht, hL.alternating_sum (fun n hn ↦ (hu n hn).2),
    ← finiteEulerSum_add]
  apply finiteEulerSum_congr
  intro n _
  let E := hK.term (n + 1)
  let F := hL.term n
  let G : FiniteLocallyFreeSheaf X := ⟨E.obj ⊞ F.obj,
    (isFiniteLocallyFree X).prop_biprod_of_isClosedUnderBinaryProducts E.property F.property⟩
  rw [value_iso (E := h.term n) (F := G) (homotopyCofiber.XIsoBiprod f n (n + 1) rfl),
    value_iso (E := h'.term n) (F := E) (K.shiftFunctorObjXIso 1 n _ rfl)]
  exact value_add (E := E) (F := G) (G := F)
    (ShortComplex.Splitting.ofHasBinaryBiproduct E.obj F.obj).shortExact

/-- The determinant class of a cone is the quotient of the determinant
classes of the target and the source. -/
theorem determinantClass_mappingCone (hK : isStrictlyPerfect X K) (hL : isStrictlyPerfect X L)
    (f : K ⟶ L) :
    determinantClass ((isStrictlyPerfect X).prop_mappingCone f hK hL) =
      hL.determinantClass / hK.determinantClass := by
  apply Additive.ofMul.injective
  rw [ofMul_div]
  exact congrArg Prod.fst (alternating_mappingCone hK hL f _)

/-- Virtual ranks subtract in a mapping cone. -/
theorem virtualRank_mappingCone (hK : isStrictlyPerfect X K) (hL : isStrictlyPerfect X L)
    (f : K ⟶ L) (x : X) :
    virtualRank ((isStrictlyPerfect X).prop_mappingCone f hK hL) x =
      hL.virtualRank x - hK.virtualRank x := by
  rw [virtualRank, alternating_mappingCone hK hL f]
  rfl

private lemma alternating_zero (h : isStrictlyPerfect X K) (hex : K.Acyclic) :
    h.alternating = 0 := by
  obtain ⟨⟨a, b, hab, hs⟩, _⟩ := (isStrictlyPerfect_iff_exists_bounds K).mp h
  let Z (n : ℤ) : FiniteLocallyFreeSheaf X :=
    ⟨K.cycles n, h.isFiniteLocallyFree_cycles n fun i _ ↦ hex i⟩
  have he (n : ℤ) : value (h.term n) = value (Z n) + value (Z (n + 1)) :=
    value_add (E := Z n) (G := Z (n + 1))
      (K.shortExact_mk_iCycles_toCycles n (n + 1) rfl (hex _))
  have hz (n : ℤ) (hn : n < a ∨ b < n) : value (Z n) = 0 :=
    value_zero ((hs n hn).of_mono (K.iCycles n))
  have ht (n : ℤ) (hn : n ∉ Finset.Icc (a - 1) b) : IsZero (K.X n) := by
    rw [Finset.mem_Icc] at hn
    exact hs n (by lia)
  rw [h.alternating_sum ht, finiteEulerSum_def]
  simp only [he, smul_add]
  rw [sum_Icc_negOnePow_smul_add (fun n ↦ value (Z n)) _ _ (by lia),
    hz (a - 1) (by lia), hz (b + 1) (by lia), smul_zero, smul_zero, add_zero]

/-- An acyclic strictly perfect complex has trivial determinant class. -/
theorem determinantClass_eq_one_of_acyclic (h : isStrictlyPerfect X K) (hex : K.Acyclic) :
    h.determinantClass = 1 := by
  rw [determinantClass, h.alternating_zero hex]
  rfl

/-- An acyclic strictly perfect complex has virtual rank zero everywhere. -/
theorem virtualRank_eq_zero_of_acyclic (h : isStrictlyPerfect X K) (hex : K.Acyclic) :
    h.virtualRank = 0 := by
  funext x
  rw [virtualRank, h.alternating_zero hex]
  rfl

/-- The determinant class is invariant under quasi-isomorphisms between
strictly perfect complexes. -/
theorem determinantClass_eq_of_quasiIso (hK : isStrictlyPerfect X K)
    (hL : isStrictlyPerfect X L) (f : K ⟶ L) [QuasiIso f] :
    hK.determinantClass = hL.determinantClass := by
  have he := (quasiIso_iff_acyclic_mappingCone f).mp inferInstance
  exact (div_eq_one.mp ((hK.determinantClass_mappingCone hL f).symm.trans
    (determinantClass_eq_one_of_acyclic _ he))).symm

/-- Virtual rank is invariant under quasi-isomorphisms between strictly
perfect complexes. -/
theorem virtualRank_eq_of_quasiIso (hK : isStrictlyPerfect X K)
    (hL : isStrictlyPerfect X L) (f : K ⟶ L) [QuasiIso f] :
    hK.virtualRank = hL.virtualRank := by
  have he := (quasiIso_iff_acyclic_mappingCone f).mp inferInstance
  funext x
  exact (sub_eq_zero.mp ((hK.virtualRank_mappingCone hL f x).symm.trans
    (congrFun (virtualRank_eq_zero_of_acyclic _ he) x))).symm

/-- Virtual rank is locally constant, with no connectedness assumption. -/
theorem isLocallyConstant_virtualRank (h : isStrictlyPerfect X K) :
    IsLocallyConstant h.virtualRank := by
  obtain ⟨s, hs⟩ := h.support
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  have he : ∀ᶠ y in nhds x, ∀ n ∈ s, (h.term n).rank y = (h.term n).rank x :=
    (Filter.eventually_all_finset s).mpr fun n _ ↦ (h.term n).rank.isLocallyConstant.eventually_eq x
  exact he.mono fun y hy ↦ by
    rw [h.virtualRank_eq_sum hs, h.virtualRank_eq_sum hs]
    exact Finset.sum_congr rfl fun n hn ↦ by rw [hy n hn]

/-- A bundle placed in degree `n` contributes its determinant with sign `(-1)ⁿ`. -/
@[simp]
theorem determinantClass_single (E : FiniteLocallyFreeSheaf X) (n : ℤ) :
    determinantClass (isStrictlyPerfect_single n E.property) =
      LineBundleClass.mk E.det ^ (n.negOnePow : ℤ) := by
  have he := isStrictlyPerfect_single n E.property
  have hs (i : ℤ) (hi : i ∉ ({n} : Finset ℤ)) :=
    isZero_single_obj_X (.up ℤ) n E.obj i (by simpa using hi)
  have ht := value_iso (E := he.term n) (F := E) (singleObjXSelf (.up ℤ) n E.obj)
  apply Additive.ofMul.injective
  change he.alternating.1 = _
  rw [he.alternating_sum hs, finiteEulerSum_def, Finset.sum_singleton, ht, ofMul_zpow]
  rfl

/-- A bundle placed in degree `n` contributes its rank with sign `(-1)ⁿ`. -/
@[simp]
theorem virtualRank_single (E : FiniteLocallyFreeSheaf X) (n : ℤ) (x : X) :
    virtualRank (isStrictlyPerfect_single n E.property) x =
      (n.negOnePow : ℤ) * (E.rank x : ℤ) := by
  have he := isStrictlyPerfect_single n E.property
  have hs (i : ℤ) (hi : i ∉ ({n} : Finset ℤ)) :=
    isZero_single_obj_X (.up ℤ) n E.obj i (by simpa using hi)
  rw [he.virtualRank_eq_sum hs, Finset.sum_singleton,
    rank_eq_of_iso (E := he.term n) (F := E) (singleObjXSelf (.up ℤ) n E.obj)]

section ShortExact

/-- Strictly perfect complexes are closed under extensions in the category
of complexes of sheaves. -/
instance : (isStrictlyPerfect X).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hs h₁ h₃ := by
    have ht := (shortExact_iff_degreewise_shortExact S).mp hs
    refine (isStrictlyPerfect_iff _).mpr ⟨?_, fun n ↦
      (isFiniteLocallyFree X).prop_X₂_of_shortExact (ht n)
        (h₁.term n).property (h₃.term n).property⟩
    obtain ⟨s, h⟩ := h₁.support
    obtain ⟨t, h'⟩ := h₃.support
    refine (bounded_iff_exists_finset_isZero_X _ _).mpr ⟨s ∪ t, fun n hn ↦ ?_⟩
    rw [Finset.mem_union, not_or] at hn
    exact (ht n).exact.isZero_X₂ ((h n hn.1).eq_of_src _ _) ((h' n hn.2).eq_of_tgt _ _)

variable {S : ShortComplex (CochainComplex X.Modules ℤ)} (hs : S.ShortExact)
  (h₁ : isStrictlyPerfect X S.X₁) (h₂ : isStrictlyPerfect X S.X₂)
  (h₃ : isStrictlyPerfect X S.X₃)

include hs

include h₂ h₃ in
/-- The kernel of a surjection of strictly perfect complexes is strictly perfect. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.isStrictlyPerfect_X₁ :
    isStrictlyPerfect X S.X₁ := by
  have ht := (shortExact_iff_degreewise_shortExact S).mp hs
  refine (isStrictlyPerfect_iff _).mpr ⟨?_, fun n ↦
    (ht n).isFiniteLocallyFree_X₁ (h₂.term n).property (h₃.term n).property⟩
  obtain ⟨s, h⟩ := h₂.support
  refine (bounded_iff_exists_finset_isZero_X _ _).mpr ⟨s, fun n hn ↦ ?_⟩
  have := (ht n).mono_f
  exact (h n hn).of_mono ((S.map (eval _ _ n)).f)

private lemma alternating_add : h₂.alternating = h₁.alternating + h₃.alternating := by
  obtain ⟨s, h⟩ := h₂.support
  have ht := (shortExact_iff_degreewise_shortExact S).mp hs
  have hz₁ (n : ℤ) (hn : n ∉ s) : IsZero (S.X₁.X n) := by
    have := (ht n).mono_f
    exact (h n hn).of_mono ((S.map (eval _ _ n)).f)
  have hz₃ (n : ℤ) (hn : n ∉ s) : IsZero (S.X₃.X n) := by
    have := (ht n).epi_g
    exact (h n hn).of_epi ((S.map (eval _ _ n)).g)
  rw [h₂.alternating_sum h, h₁.alternating_sum hz₁, h₃.alternating_sum hz₃,
    ← finiteEulerSum_add]
  exact finiteEulerSum_congr fun n _ ↦ value_add (E := h₁.term n) (F := h₂.term n)
    (G := h₃.term n) (ht n)

/-- Determinant classes multiply along short exact sequences of strictly perfect complexes. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.determinantClass_eq :
    determinantClass ((isStrictlyPerfect X).prop_X₂_of_shortExact hs h₁ h₃) =
      h₁.determinantClass * h₃.determinantClass := by
  apply Additive.ofMul.injective
  rw [ofMul_mul]
  exact congrArg Prod.fst (alternating_add hs h₁ _ h₃)

/-- Virtual ranks add along short exact sequences of strictly perfect complexes. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.virtualRank_eq :
    virtualRank ((isStrictlyPerfect X).prop_X₂_of_shortExact hs h₁ h₃) =
      h₁.virtualRank + h₃.virtualRank :=
  congrArg Prod.snd (alternating_add hs h₁ _ h₃)

end ShortExact

end isStrictlyPerfect

end AlgebraicGeometry.Scheme.Modules
