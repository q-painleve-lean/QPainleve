/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Point
public import Mathlib.Algebra.Module.LinearMap.Index
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Picard markings of ordered point blowups

The base Picard group and one integer coordinate for each blowup give coordinates on
the Picard group of the final surface. The exceptional generators are the total
transforms of the exceptional divisors at the stages where they were created. These
coordinates are compatible with concatenation and with isomorphisms matching the
ordered centers. A common resolution compares the stabilized Picard groups and transfers
finite generation and freeness.

The homomorphism is Tau Ceti's `BlowupTower.picardHom`, and its bijectivity is
`BlowupTower.IsRegularPointTower.bijective_picardHom`. The single-blowup decomposition is
P. Hacking, *583C Lecture notes (Compact Complex Surfaces)*, Proposition 7.1.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace TauCeti.AlgebraicGeometry
open LineBundleClass

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

section

variable {K ρ : Type*} [Ring K] {n : ρ → ℕ}
    {V : ∀ r, Fin (n r + 1) → Type*}
    [∀ r j, AddCommGroup (V r j)] [∀ r j, Module K (V r j)]
    (edge : ∀ r (j : Fin (n r)), V r j.succ →ₗ[K] V r j.castSucc)
    {X Y : Scheme.{u}} {m : ℕ} (T : BlowupTower X m Y)
    (σ : (Σ r, Fin (n r)) → Fin m)

/-- The contribution of the marked ray edges to the Picard group of the
blowup. Each edge contributes its forward index times the corresponding
total exceptional class. The index is the negative Euler characteristic
of the edge cofiber. We sum over the edges, so a finite marking suffices
even if infinitely many rays have no edges. As usual for a finitely supported
sum, the value is zero if infinitely many summands are nonzero. -/
noncomputable def markedExceptionalContribution : Additive (LineBundleClass Y) :=
  ∑ᶠ p : Σ r, Fin (n r), (edge p.1 p.2).index • Additive.ofMul (T.exceptionalClass (σ p))

theorem markedExceptionalContribution_eq_finsum :
    markedExceptionalContribution (V := V) edge T σ =
      ∑ᶠ p : Σ r, Fin (n r), (edge p.1 p.2).index • Additive.ofMul (T.exceptionalClass (σ p)) :=
  (rfl)

/-- The negative coefficients at the marked centres give the exceptional
contribution when all unmarked coefficients vanish. -/
theorem picardHom_eq_markedExceptionalContribution
    (σ : (Σ r, Fin (n r)) ↪ Fin m) (d : Fin m → ℤ)
    (hzero : ∀ i ∉ Set.range σ, d i = 0)
    (hd : ∀ r j, d (σ ⟨r, j⟩) = -(edge r j).index) :
    T.picardHom (0, -d) = markedExceptionalContribution (V := V) edge T σ := by
  let := Fintype.ofInjective σ σ.injective
  apply Additive.toMul.injective
  simp only [BlowupTower.picardHom_apply_toMul, toMul_zero, LineBundleClass.pullback_one,
    one_mul, markedExceptionalContribution_eq_finsum, finsum_eq_sum_of_fintype,
    toMul_sum, toMul_zsmul,
    toMul_ofMul]
  refine (Fintype.prod_of_injective σ σ.injective _ _ ?_ ?_).symm
  · intro i hi
    simp [hzero i hi]
  · intro p
    simp [hd]

@[simp] theorem markedExceptionalContribution_eq_zero [∀ r j, Subsingleton (V r j)] :
    markedExceptionalContribution (V := V) edge T σ = 0 := by
  have h (r) (j) : (edge r j).index = 0 := by
    nontriviality K
    simp [LinearMap.index_eq_finrank_sub, Module.finrank_zero_of_subsingleton]
  simp [markedExceptionalContribution_eq_finsum, h]

end

section Marking

variable {X Y Z X' Y' : Scheme.{u}} {m n : ℕ}

/-- Injectivity of a tower marking precludes cancellation among distinct
total exceptional classes, even for infinitely near centers. -/
theorem linearIndependent_exceptionalClass {T : BlowupTower X n Y}
    (hT : Function.Injective T.picardHom) :
    LinearIndependent ℤ (fun j ↦ Additive.ofMul (T.exceptionalClass j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have he : T.picardHom (0, c) = 0 := by
    apply Additive.toMul.injective
    simpa [picardHom_apply_toMul, toMul_sum, toMul_zsmul] using congrArg Additive.toMul hc
  exact congrArg (fun x ↦ x.2 j) (hT (he.trans (map_zero _).symm))

/-- Marking a concatenated tower first uses the coordinates for the initial tower and then
uses the coordinates for the following tower. -/
theorem picardHom_append (T : BlowupTower X m Y) (U : BlowupTower Y n Z)
    (a : Additive (LineBundleClass X)) (b : Fin (m + n) → ℤ) :
    (T.append U).picardHom (a, b) =
      U.picardHom (T.picardHom (a, fun j ↦ b (j.castAdd n)), fun j ↦ b (j.natAdd m)) := by
  apply Additive.toMul.injective
  simp only [picardHom_apply_toMul, toBase_append, Fin.prod_univ_add,
    exceptionalClass_append_castAdd, exceptionalClass_append_natAdd, ← pullback_comp,
    pullback_mul, ← pullback_zpow, mul_assoc]
  rw [← pullbackHom_apply (f := U.toBase) (a := ∏ j : Fin m, _), map_prod]
  simp only [pullbackHom_apply]

/-- A morphism over a base map that preserves the ordered total exceptional classes
pulls back the marked base class and retains the exceptional coefficients. -/
theorem pullback_picardHom {T : BlowupTower X n Y} {T' : BlowupTower X' n Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} (h : g ≫ T'.toBase = T.toBase ≫ f)
    (hE : ∀ j, pullback g (T'.exceptionalClass j) = T.exceptionalClass j)
    (a : Additive (LineBundleClass X')) (b : Fin n → ℤ) :
    pullback g (T'.picardHom (a, b)).toMul =
      (T.picardHom (Additive.ofMul (pullback f a.toMul), b)).toMul := by
  rw [picardHom_apply_toMul, picardHom_apply_toMul, pullback_mul, pullback_comp,
    h, ← pullback_comp, ← pullbackHom_apply (f := g) (a := ∏ j, _)]
  simp only [map_prod, pullbackHom_apply, pullback_zpow, hE, toMul_ofMul]

/-- A lift through two towers pulls back the marked classes by pulling back their base
classes and retaining their ordered exceptional coefficients. -/
theorem IsLift.pullback_picardHom {T : BlowupTower X n Y} {T' : BlowupTower X' n Y'}
    {e : X ≅ X'} {g : Y ≅ Y'} (h : IsLift e T T' g)
    (a : Additive (LineBundleClass X')) (b : Fin n → ℤ) :
    pullback g.hom (T'.picardHom (a, b)).toMul =
      (T.picardHom (Additive.ofMul (pullback e.hom a.toMul), b)).toMul :=
  BlowupTower.pullback_picardHom h.hom_toBase h.pullback_exceptionalClass a b

/-- The tower map is bijective for a tower of closed point blowups of an integral
Noetherian smooth surface over a perfect field. -/
theorem IsClosedPointTower.bijective_picardHom {k : Type u} [Field k]
    [IsIntegral X] [IsNoetherian X] {T : BlowupTower X n Y} (hT : IsClosedPointTower X T)
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f] :
    Function.Bijective T.picardHom := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsRegular X := IsRegular.of_smooth f
  exact (hT.isRegularPointTower f).bijective_picardHom

/-- Pullback along an ordered tower of closed point blowups is injective on Picard classes. -/
theorem IsClosedPointTower.injective_pullback_toBase {k : Type u} [Field k]
    {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y} [IsIntegral X] [IsNoetherian X]
    (hT : IsClosedPointTower X T) (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f] :
    Function.Injective (pullback T.toBase) := by
  intro L M h
  have h' : (T.picardHom (Additive.ofMul L, 0)).toMul =
      (T.picardHom (Additive.ofMul M, 0)).toMul := by
    simpa only [picardHom_apply_zero_right, toMul_ofMul] using h
  exact Additive.ofMul.injective (congrArg Prod.fst
    ((hT.bijective_picardHom f).injective (Additive.toMul.injective h')))

/-- For an automorphism lifting through an ordered point blowup tower, pullback acts
trivially on the final Picard group exactly when it acts trivially on the base Picard group. -/
theorem IsLift.forall_pullback_eq_iff {k : Type u} [Field k]
    {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y} [IsIntegral X] [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f] {a : X ≅ X} {g : Y ≅ Y}
    (h : IsLift a T T g) (hT : IsClosedPointTower X T) :
    (∀ L, pullback g.hom L = L) ↔ ∀ L, pullback a.hom L = L := by
  have hbij := hT.bijective_picardHom f
  constructor
  · intro hg L
    have hpair := hbij.injective (Additive.toMul.injective
      ((h.pullback_picardHom (Additive.ofMul L) 0).symm.trans (hg _)))
    exact congrArg (fun z : Additive (LineBundleClass X) × (Fin n → ℤ) ↦ z.1.toMul) hpair
  · intro ha L
    obtain ⟨⟨b, c⟩, hb⟩ := hbij.surjective (Additive.ofMul L)
    have hb' : (T.picardHom (b, c)).toMul = L := congrArg Additive.toMul hb
    rw [← hb', h.pullback_picardHom, ha, ofMul_toMul]

variable {k : Type u} [Field k] [IsIntegral X] [IsNoetherian X]
  (T : BlowupTower X n Y) (hT : IsClosedPointTower X T)
  (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]

/-- The canonical integral Picard marking for an ordered tower of point blowups. -/
def picardMarking : (Additive (LineBundleClass X) × (Fin n → ℤ)) ≃ₗ[ℤ]
    Additive (LineBundleClass Y) :=
  LinearEquiv.ofBijective T.picardHom.toIntLinearMap (hT.bijective_picardHom f)

@[simp]
theorem picardMarking_apply (a : Additive (LineBundleClass X) × (Fin n → ℤ)) :
    T.picardMarking hT f a = T.picardHom a := (rfl)

/-- Each point blowup contributes one independent Picard coordinate, with no
finiteness or freeness assumption on the initial Picard group. -/
theorem IsRegularPointTower.rank_picard [IsRegular X] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) :
    Module.rank ℤ (Additive (LineBundleClass Y)) =
      Module.rank ℤ (Additive (LineBundleClass X)) + n := by
  let e : ULift.{u + 1} (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := ULift.moduleEquiv
  rw [← hT.picardEquiv.toIntLinearEquiv.rank_eq,
    ← ((LinearEquiv.refl ℤ (Additive (LineBundleClass X))).prodCongr e).rank_eq,
    Module.rank_prod_of_hasRankNullity, rank_ulift, rank_fin_fun, Cardinal.lift_natCast]

end Marking

/-- Pulling a class through a further closed-point tower retains the existing
Picard coordinates and gives zero at each newly appended exceptional class. -/
theorem IsClosedPointTower.picardMarking_symm_pullback_append
    {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y} (hT : IsClosedPointTower X T)
    {r : ℕ} {Z : Scheme.{u}} {R : BlowupTower Y r Z} (hR : IsClosedPointTower Y R)
    {k : Type u} [Field k] [IsIntegral X] [IsNoetherian X]
    (s : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 s] (L : LineBundleClass Y) :
    let a := (T.picardMarking hT s).symm (Additive.ofMul L)
    ((T.append R).picardMarking (hT.append hR) s).symm
        (Additive.ofMul (pullback R.toBase L)) = (a.1, Fin.append a.2 0) := by
  intro a
  apply ((T.append R).picardMarking (hT.append hR) s).injective
  apply Additive.toMul.injective
  rw [LinearEquiv.apply_symm_apply, picardMarking_apply, picardHom_append]
  simp only [Fin.append_left, Fin.append_right, toMul_ofMul]
  rw [← picardMarking_apply T hT s, LinearEquiv.apply_symm_apply, picardHom_apply_zero_right,
    toMul_ofMul, toMul_ofMul]

section CommonResolution

local notation "Pic(" S ")" => Additive (LineBundleClass S)

variable {X Y Z W : Scheme.{u}} {m n : ℕ}
  {T : BlowupTower X m Y} {U : BlowupTower Z n W}
  (k : Type u) [Field k] [X.Over (Spec (.of k))] [Z.Over (Spec (.of k))]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 2 (Z ↘ Spec (.of k))]
  [IsIntegral X] [IsIntegral Z]

local notation "fX" => (X ↘ Spec (CommRingCat.of k))
local notation "fZ" => (Z ↘ Spec (CommRingCat.of k))

variable [IsNoetherian X] [IsNoetherian Z]

/-- The two Picard markings on a common resolution identify the base Picard groups after
adding one integral coordinate for each point blowup on the respective side. -/
def picardEquivOfCommonResolution
    (hT : IsClosedPointTower X T) (hU : IsClosedPointTower Z U) (e : W ≅ Y) :
    (Pic(X) × (Fin m → ℤ)) ≃ₗ[ℤ] (Pic(Z) × (Fin n → ℤ)) :=
  (T.picardMarking hT fX).trans
    (((LineBundleClass.pullbackEquiv e).toAdditive.toIntLinearEquiv).trans
      (U.picardMarking hU fZ).symm)

/-- On the common resolution, the identification of Picard coordinates is pullback
along the isomorphism of the final schemes. -/
@[simp]
theorem picardHom_picardEquivOfCommonResolution
    (hT : IsClosedPointTower X T) (hU : IsClosedPointTower Z U) (e : W ≅ Y)
    (a : Pic(X) × (Fin m → ℤ)) :
    U.picardHom (picardEquivOfCommonResolution k hT hU e a) =
      Additive.ofMul (LineBundleClass.pullback e.hom (T.picardHom a).toMul) := by
  rw [← U.picardMarking_apply hU fZ, ← T.picardMarking_apply hT fX]
  simp [-picardMarking_apply, picardEquivOfCommonResolution,
    LineBundleClass.pullbackEquiv_apply]

include k in
/-- Finite generation of the integral Picard group transfers across a common
resolution by towers of closed point blowups. -/
theorem finite_picard_iff_of_common_resolution
    (hT : IsClosedPointTower X T) (hU : IsClosedPointTower Z U) (e : W ≅ Y) :
    Module.Finite ℤ (Pic(X)) ↔ Module.Finite ℤ (Pic(Z)) := by
  let E := picardEquivOfCommonResolution k hT hU e
  exact ⟨fun _ ↦ Module.Finite.of_surjective ((LinearMap.fst ℤ _ _).comp E.toLinearMap)
    ((LinearMap.fst_surjective (R := ℤ)).comp E.surjective),
    fun _ ↦ Module.Finite.of_surjective ((LinearMap.fst ℤ _ _).comp E.symm.toLinearMap)
      ((LinearMap.fst_surjective (R := ℤ)).comp E.symm.surjective)⟩

include k in
/-- Freeness of the integral Picard group transfers across a common resolution
by towers of closed point blowups. -/
theorem free_picard_iff_of_common_resolution
    (hT : IsClosedPointTower X T) (hU : IsClosedPointTower Z U) (e : W ≅ Y) :
    Module.Free ℤ (Pic(X)) ↔ Module.Free ℤ (Pic(Z)) := by
  let E := picardEquivOfCommonResolution k hT hU e
  exact ⟨fun _ ↦ Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
    (E.symm.toLinearMap.comp (LinearMap.inl ℤ _ _))
    (E.symm.injective.comp LinearMap.inl_injective),
    fun _ ↦ Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
      (E.toLinearMap.comp (LinearMap.inl ℤ _ _))
      (E.injective.comp LinearMap.inl_injective)⟩

include k in
/-- For a finitely generated Picard group, its rank increases by the length of a tower
of closed point blowups. -/
theorem finrank_picard [Module.Finite ℤ (Pic(X))] (hT : IsClosedPointTower X T) :
    Module.finrank ℤ (Pic(Y)) = Module.finrank ℤ (Pic(X)) + m := by
  have : Smooth fX := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegular X := IsRegular.of_smooth fX
  exact (hT.isRegularPointTower fX).finrank_picard

end CommonResolution

end TauCeti.AlgebraicGeometry.BlowupTower
