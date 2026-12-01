/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Picard
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import QPainleve.Geometry.Toric.Fan.Boundary.InternalCenter
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

import Mathlib.Data.List.FinRange
import QPainleve.AlgebraicGeometry.Blowup.Tower.Modification
import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Reorder
import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Split
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.Geometry.Toric.Fan.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Ordered internal blowups of a toric surface

An oriented rank-two fan and an ordered list of rays with nonzero center parameters determine
an actual tower of point blowups. Each center is placed on the current strict transform of the
reduced toric boundary. The same ray and parameter can occur repeatedly, giving centers that
are infinitely near. Reordering the centers preserves the model over its original fan scheme.
The Picard marking uses full transforms of the exceptional classes.

The models follow Gross, Hacking and Keel, *Moduli of surfaces with an anti-canonical cycle*,
Definition 1.2. The construction uses `Ray.binomialCenterOnBoundary` and
`QPainleve.BlowupTower.alongBoundary`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory QPainleve.BlowupTower TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

variable [h₀ : Nonempty Φ.cones]

local notation "boundary" => Φ.boundaryIdeal h₀
local notation "comparison" => Φ.boundarySubschemeComplexIso h₀

section BinomialCenters

variable {n : ℕ} (hdim : Module.finrank ℤ N = 2)
  (s : Fin n → Φ.Ray) (m : Fin n → N →+ ℤ)
  (hm : ∀ j, m j (s j).primitiveGenerator = 0) (hprim : ∀ j, Function.Surjective (m j))
  (c : Fin n → ℂˣ)
  (J : Fin n →
    {K : (Φ.boundaryIdeal inferInstance).subscheme.IdealSheafData // K.IsEffectiveCartier})
  (hJ : ∀ j, let q : Spec (.of ℂ) ⟶ (Φ.toricBoundaryIdeal ℂ h₀).subscheme :=
      (s j).binomialCenterOnBoundary hdim (hm j) (hprim j) (c j)
    (J j).val = (q ≫ (Φ.boundarySubschemeComplexIso h₀).hom).ker)

include hJ in
/-- An ordered family of binomial centers gives a tower of reduced closed point blowups. -/
theorem isClosedPointTower_alongBoundary_binomialCenters :
    IsClosedPointTower Φ.algebraicRealization
      (alongBoundary (Φ.boundaryIdeal inferInstance).subschemeι J).2.toTower := by
  refine isClosedPointTower_alongBoundary _ J (fun j ↦ ?_)
  let q : Spec (.of ℂ) ⟶ (Φ.toricBoundaryIdeal ℂ h₀).subscheme :=
    (s j).binomialCenterOnBoundary hdim (hm j) (hprim j) (c j)
  let f : Spec (.of ℂ) ⟶ (boundary).subscheme := q ≫ (Φ.boundarySubschemeComplexIso h₀).hom
  let : IsClosedImmersion q :=
    (s j).isClosedImmersion_binomialCenterOnBoundary hdim (hm j) (hprim j) (c j)
  have : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion (q ≫ (comparison).hom))
  let p := f (IsLocalRing.closedPoint ℂ)
  have hp : Set.range f = {p} :=
    Set.range_eq_singleton fun x ↦ congrArg f (Subsingleton.elim x _)
  have hclosed : IsClosed ({p} : Set (boundary).subscheme) :=
    hp ▸ f.isClosedEmbedding.isClosed_range
  have hf : f.ker = ((boundary).subscheme.fromSpecResidueField p).ker :=
    Scheme.Hom.ker_eq_ker_fromSpecResidueField f
  exact ⟨p, hclosed, (hJ j).trans hf⟩

end BinomialCenters

variable (b : Module.Basis (Fin 2) ℤ N)

local notation "center[" d "," ρ "," a "]" =>
  comapEffectiveCartier (Iso.inv (comparison)) (Ray.internalCenter d ρ a)

local notation "Pic(" X ")" => Additive (LineBundleClass X)
local notation "rankTwo" => (Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2))

private theorem center_comap_eq_map (ρ : Φ.Ray) (a : ℂˣ) :
    (center[b,ρ,a]).val = (ρ.internalCenter b a).val.map (comparison).hom := by
  rw [comapEffectiveCartier_val, map_hom_eq_comap_inv]

private theorem disjoint_centers (ρ τ : Φ.Ray) (a d : ℂˣ)
    (h : (ρ, a) ≠ (τ, d)) :
    Disjoint ((center[b,ρ,a]).val.support : Set (boundary).subscheme)
      ((center[b,τ,d]).val.support : Set (boundary).subscheme) := by
  rw [center_comap_eq_map, center_comap_eq_map]
  exact (disjoint_support_map_internalCenter_iff b (comparison).hom ρ τ a d).mpr h

variable {n : ℕ} (s : Fin n → Φ.Ray) (c : Fin n → ℂˣ)

/-- The ordered internal blowups with the indicated boundary rays and parameters.
At each stage the center is the image of the original binomial point in the current boundary. -/
def internalBlowupTower : Σ Y, WithBoundary (boundary).subschemeι n Y :=
  alongBoundary (boundary).subschemeι fun j ↦ center[b,s j,c j]

/-- The ordered model uses the determinant-character center ideals in the boundary tower. -/
theorem internalBlowupTower_eq_alongBoundary :
    internalBlowupTower b s c =
      alongBoundary (boundary).subschemeι (fun j ↦ center[b,s j,c j]) := (rfl)

/-- Reversing the ordered basis and inverting the center parameters gives the same
ordered tower with strict boundary. In particular the equality retains the order of
infinitely near centers. -/
@[simp]
theorem internalBlowupTower_reindex_swap :
    internalBlowupTower (b.reindex (Equiv.swap 0 1)) s c⁻¹ =
      internalBlowupTower b s c := by
  rw [internalBlowupTower_eq_alongBoundary, internalBlowupTower_eq_alongBoundary]
  congr 1
  ext j : 2
  simp only [comapEffectiveCartier_val]
  change ((s j).internalCenter (b.reindex (Equiv.swap 0 1)) (c j)⁻¹).val.comap
    (comparison).inv = ((s j).internalCenter b (c j)).val.comap (comparison).inv
  rw [(s j).internalCenter_reindex_swap b]

/-- In any lattice basis the same ordered tower is obtained by reparametrizing its
individual centers. Equality retains the intermediate blowups and the strict boundary. -/
theorem exists_internalBlowupTower_eq_of_basis (d : Module.Basis (Fin 2) ℤ N) :
    ∃ a : Fin n → ℂˣ, internalBlowupTower d s a = internalBlowupTower b s c := by
  choose a ha using fun j ↦ (s j).exists_internalCenter_eq_of_basis d b (c j)
  refine ⟨a, congrArg (alongBoundary (boundary).subschemeι) (funext fun j ↦ ?_)⟩
  apply Subtype.ext
  simpa only [comapEffectiveCartier_val] using
    congrArg (fun J ↦ J.val.comap (comparison).inv) (ha j)

/-- The empty list of internal centers leaves the toric model unchanged. -/
@[simp]
theorem internalBlowupTower_zero (s : Fin 0 → Φ.Ray) (c : Fin 0 → ℂˣ) :
    internalBlowupTower b s c = ⟨Φ.algebraicRealization, .nil (boundary).subschemeι⟩ :=
  alongBoundary_zero _ _

/-- The last center is mapped into the model already blown up at the preceding centers. -/
@[simp]
theorem internalBlowupTower_succ (s : Fin (n + 1) → Φ.Ray) (c : Fin (n + 1) → ℂˣ) :
    internalBlowupTower b s c =
      let P := internalBlowupTower b (s ∘ Fin.castSucc) (c ∘ Fin.castSucc)
      let J := center[b,s (Fin.last n),c (Fin.last n)]
      ⟨_, P.2.snoc J.val J.property⟩ :=
  alongBoundary_succ _ _

/-- Reordering the same toric centers gives an isomorphism over the original fan scheme
which identifies the strict boundaries. A repeated ray and parameter still specifies the
same ordered chain of blowups above that point. -/
theorem exists_iso_internalBlowupTower_reindex (σ : Equiv.Perm (Fin n)) :
    let A := internalBlowupTower b s c
    let B := internalBlowupTower b (s ∘ σ) (c ∘ σ)
    ∃ e : A.1 ≅ B.1,
      e.hom ≫ B.2.toTower.toBase = A.2.toTower.toBase ∧ A.2.boundaryι ≫ e.hom = B.2.boundaryι := by
  let J (j : Fin n) := center[b,s j,c j]
  have hd (a b' : Fin n) (hne : J a ≠ J b') :
      Disjoint ((J a).val.support : Set (boundary).subscheme) ((J b').val.support : Set _) := by
    have hpair : (s a, c a) ≠ (s b', c b') := by
      intro h
      apply hne
      have hs := congrArg Prod.fst h
      have hc := congrArg Prod.snd h
      change s a = s b' at hs
      change c a = c b' at hc
      dsimp only [J]
      rw [hs, hc]
    exact disjoint_centers b (s a) (s b') (c a) (c b') hpair
  dsimp only
  rw [internalBlowupTower_eq_alongBoundary, internalBlowupTower_eq_alongBoundary]
  exact exists_iso_alongBoundary_perm_of_disjoint J (J ∘ σ) (σ.ofFn_comp_perm J).symm hd

/-- All internal centers are reduced closed points of their successive ambient surfaces. -/
theorem isClosedPointTower_internalBlowupTower :
    IsClosedPointTower Φ.algebraicRealization (internalBlowupTower b s c).2.toTower := by
  rw [internalBlowupTower_eq_alongBoundary]
  exact isClosedPointTower_alongBoundary_binomialCenters rankTwo s
    (fun j ↦ (b.detDualEquiv (s j).primitiveGenerator).toAddMonoidHom)
    (fun j ↦ b.detDualEquiv_self (s j).primitiveGenerator)
    (fun j ↦ (s j).surjective_detCharacter b) c _ (fun j ↦ by
      rw [center_comap_eq_map, (s j).internalCenter_val b (c j), map_ker])

/-- Ordered internal blowups of a regular toric surface form a smooth surface. -/
theorem smoothOfRelativeDimension_internalBlowupTower (hΦ : Φ.IsRegular) :
    SmoothOfRelativeDimension 2 ((internalBlowupTower b s c).2.toTower.toBase ≫
      Φ.algebraicRealizationStructureMap) := by
  have : SmoothOfRelativeDimension 2 Φ.algebraicRealizationStructureMap :=
    rankTwo ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
  exact (isClosedPointTower_internalBlowupTower b s c).smoothOfRelativeDimension
    Φ.algebraicRealizationStructureMap

/-- The ordered internal blowup model of a regular toric surface is integral. -/
theorem isIntegral_internalBlowupTower (hΦ : Φ.IsRegular) :
    IsIntegral (internalBlowupTower b s c).1 := by
  have : SmoothOfRelativeDimension 2 Φ.algebraicRealizationStructureMap :=
    rankTwo ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
  exact (isClosedPointTower_internalBlowupTower b s c).isIntegral
    Φ.algebraicRealizationStructureMap

/-- The projection of the ordered internal blowups of a regular toric surface
is a modification. -/
theorem isModification_internalBlowupTower_toBase (hΦ : Φ.IsRegular) :
    IsModification (internalBlowupTower b s c).2.toTower.toBase := by
  have : SmoothOfRelativeDimension 2 Φ.algebraicRealizationStructureMap :=
    rankTwo ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
  exact
    (isClosedPointTower_internalBlowupTower b s c).isModification_of_smoothOfRelativeDimension_two
      Φ.algebraicRealizationStructureMap

/-- The Picard group of the model is marked by the original toric classes and the full
transforms of the exceptional classes, with coordinates in the given center order. -/
def internalBlowupPicardMarking (hΦ : Φ.IsRegular) :
    (Pic(Φ.algebraicRealization) × (Fin n → ℤ)) ≃ₗ[ℤ]
      Pic((internalBlowupTower b s c).1) := by
  have : SmoothOfRelativeDimension 2 Φ.algebraicRealizationStructureMap :=
    rankTwo ▸ Φ.smoothOfRelativeDimension_algebraicRealizationStructureMap hΦ
  exact (internalBlowupTower b s c).2.toTower.picardMarking
    (isClosedPointTower_internalBlowupTower b s c) Φ.algebraicRealizationStructureMap

/-- The marking pulls back the toric class and adds the indicated total exceptional classes. -/
@[simp]
theorem internalBlowupPicardMarking_apply (hΦ : Φ.IsRegular)
    (a : Pic(Φ.algebraicRealization) × (Fin n → ℤ)) :
    internalBlowupPicardMarking b s c hΦ a = (internalBlowupTower b s c).2.toTower.picardHom a := by
  simp [internalBlowupPicardMarking]

open LineBundleClass in
/-- Identifying the blowup models for opposite orientations sends the strict
boundary identically to itself, preserves the projection to the fan, and pulls
back every marked Picard class to the class with the same coordinates. -/
theorem internalBlowupTower_reindex_swap_iso {l : N →+ V} {Φ : Fan l} [h₀ : Nonempty Φ.cones]
    (b : Module.Basis (Fin 2) ℤ N) {n : ℕ} (s : Fin n → Φ.Ray) (c : Fin n → ℂˣ)
    (hΦ : Φ.IsRegular) :
    let A := internalBlowupTower b s c
    let B := internalBlowupTower (b.reindex (Equiv.swap 0 1)) s c⁻¹
    let e := eqToIso (congrArg Sigma.fst (internalBlowupTower_reindex_swap b s c).symm)
    e.hom ≫ B.2.toTower.toBase = A.2.toTower.toBase ∧
      A.2.boundaryι ≫ e.hom = B.2.boundaryι ∧
      ∀ a, pullback e.hom
        (internalBlowupPicardMarking (b.reindex (Equiv.swap 0 1)) s c⁻¹ hΦ a).toMul =
          (internalBlowupPicardMarking b s c hΦ a).toMul := by
  dsimp only
  simp only [internalBlowupPicardMarking_apply]
  have compare (A B : Σ Y, WithBoundary (Φ.boundaryIdeal h₀).subschemeι n Y) (h : A = B) :
      let e := eqToIso (congrArg Sigma.fst h)
      e.hom ≫ B.2.toTower.toBase = A.2.toTower.toBase ∧
        A.2.boundaryι ≫ e.hom = B.2.boundaryι ∧
        ∀ a, pullback e.hom (B.2.toTower.picardHom a).toMul =
          (A.2.toTower.picardHom a).toMul := by
    subst B
    simp
  exact compare _ _ (internalBlowupTower_reindex_swap b s c).symm

open LineBundleClass in
/-- Move the first occurrence of a binomial center to the beginning of the marked
toric blowup tower. The other centers keep their relative order, including later
occurrences of the pivot. The isomorphism over the fan scheme sends the strict
boundary to the strict boundary, and its Picard pullback undoes the reindexing
of the exceptional coordinates. -/
theorem exists_iso_internalBlowupTower_move_to_front
    (b : Module.Basis (Fin 2) ℤ N) (s : Fin (n + 1) → Φ.Ray) (c : Fin (n + 1) → ℂˣ)
    (k : Fin (n + 1)) (h : ∀ j < k, (s j, c j) ≠ (s k, c k)) :
    let σ := Fin.cons k k.succAbove
    let A := internalBlowupTower b s c
    let B := internalBlowupTower b (s ∘ σ) (c ∘ σ)
    ∃ e : A.1 ≅ B.1,
      e.hom ≫ B.2.toTower.toBase = A.2.toTower.toBase ∧
      A.2.boundaryι ≫ e.hom = B.2.boundaryι ∧
      ∀ (a : Additive (LineBundleClass Φ.algebraicRealization)) (x : Fin (n + 1) → ℤ),
        pullback e.hom (B.2.toTower.picardHom (a, x ∘ σ)).toMul =
          (A.2.toTower.picardHom (a, x)).toMul := by
  let D := Φ.boundaryIdeal inferInstance
  let J (j : Fin (n + 1)) := center[b,s j,c j]
  have hd (j : Fin (n + 1)) (hj : j < k) :
      Disjoint ((J j).val.support : Set D.subscheme) ((J k).val.support : Set D.subscheme) := by
    exact disjoint_centers b (s j) (s k) (c j) (c k) (h j hj)
  dsimp only
  -- The type of the isomorphism depends on the two ordered models.
  let P (A B : Σ Y, WithBoundary D.subschemeι (n + 1) Y) : Prop :=
    ∃ e : A.1 ≅ B.1,
      e.hom ≫ B.2.toTower.toBase = A.2.toTower.toBase ∧
      A.2.boundaryι ≫ e.hom = B.2.boundaryι ∧
      ∀ (a : Additive (LineBundleClass Φ.algebraicRealization)) (x : Fin (n + 1) → ℤ),
        pullback e.hom (B.2.toTower.picardHom (a, x ∘ Fin.cons k k.succAbove)).toMul =
          (A.2.toTower.picardHom (a, x)).toMul
  change P (internalBlowupTower b s c)
    (internalBlowupTower b (s ∘ Fin.cons k k.succAbove) (c ∘ Fin.cons k k.succAbove))
  rw [internalBlowupTower_eq_alongBoundary, internalBlowupTower_eq_alongBoundary]
  exact exists_iso_alongBoundary_move_to_front (i := D.subschemeι) J k hd

section Split

variable {n : ℕ} (s : Fin (n + 1) → Φ.Ray) (c : Fin (n + 1) → ℂˣ)

local notation "A" => internalBlowupTower b s c

open Scheme.IdealSheafData LineBundleClass in
/-- Split off the first occurrence of a chosen binomial center. The remaining tower
is on its blowup, in the relative order inherited from the original labels.
The comparison preserves the projection and the full Picard marking. -/
theorem exists_iso_internalBlowupTower_split_at
    (k : Fin n.succ) (h : ∀ j < k, (s j, c j) ≠ (s k, c k))
    {I : Φ.algebraicRealization.IdealSheafData}
    (hI : (center[b,s k,c k]).val.map (boundary).subschemeι = I)
    {j : (boundary).subscheme ⟶ I.blowup} [IsClosedImmersion j]
    (hj : j ≫ I.blowupToBase = (boundary).subschemeι) :
    let B := alongBoundary j (fun l ↦ center[b,s (k.succAbove l),c (k.succAbove l)])
    ∃ e : (A).1 ≅ B.1,
      e.hom ≫ B.2.toTower.toBase ≫ I.blowupToBase = (A).2.toTower.toBase ∧
      (A).2.boundaryι ≫ e.hom = B.2.boundaryι ∧
      ∀ (a : Additive (LineBundleClass Φ.algebraicRealization)) (x : Fin (n + 1) → ℤ),
        pullback e.hom (B.2.toTower.picardHom
          ((nil.snoc I).picardHom (a, fun _ ↦ x k), x ∘ k.succAbove)).toMul =
          ((A).2.toTower.picardHom (a, x)).toMul := by
  let σ := Fin.cons (α := fun _ ↦ Fin (n + 1)) k k.succAbove
  let J := fun l ↦ center[b,s (k.succAbove l),c (k.succAbove l)]
  let J₀ := center[b,s k,c k]
  have hmodel : internalBlowupTower b (s ∘ σ) (c ∘ σ) =
      alongBoundary (boundary).subschemeι (Fin.cons J₀ J) := by
    rw [internalBlowupTower_eq_alongBoundary]
    exact congrArg (alongBoundary (boundary).subschemeι)
      (Fin.comp_cons (fun l ↦ center[b,s l,c l]) k k.succAbove)
  have hmove := exists_iso_internalBlowupTower_move_to_front b s c k h
  dsimp only at hmove
  rw [hmodel] at hmove
  obtain ⟨e, he, heb, hep⟩ := hmove
  obtain ⟨f, hf, hfb, hfp⟩ := exists_iso_alongBoundary_cons J₀ hI j hj J
  refine ⟨e ≪≫ f, ?_, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, hf, he]
  · simpa only [Iso.trans_hom, ← Category.assoc, heb] using hfb
  · intro a x
    rw [Iso.trans_hom, ← pullback_comp, hfp, ← Fin.comp_cons, hep]

end Split

end TauCeti.Toric.Fan
