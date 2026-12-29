/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.SubobjectBound
public import QPainleve.Algebra.Category.ModuleCat.Functor.Saturation
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.WeightedEuler
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! # The subobject criterion for a point sheaf

For a heart in ordinary degrees minus one and zero, realize the ordinary
heart in coherent torsion sheaves on a projective surface. At the numerical
class of a point, the rank bounds for the two truncations and the sign of
a zero-rank quotient imply that the lower truncation destabilizes whenever
it is nonzero. This is the intermediate-heart argument of §5.5.
-/

public noncomputable section

open CategoryTheory Triangulated Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u w

namespace QPainleve.ToricQConnection

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C]
    {v t : TStructure C} (h : v.IsIntermediate t 0) (Y : v.heart.FullSubcategory)
    {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (hX : topologicalKrullDim X = 2)
    (M : t.heart.FullSubcategory ⥤ X.Modules) [M.PreservesZeroMorphisms]
    [∀ Z, (M.obj Z).IsQuasicoherent] [∀ Z, (M.obj Z).IsFiniteType]
    (hM : ∀ Z, genericPoint X ∉ (M.obj Z).stalkSupport)
    {H : LineBundleClass X} (hH : H.IsNef k (X ↘ Spec (.of k))) {d : ℤ} (hd : 0 < d)

local notation "F" => CategoryTheory.Functor.obj (t.homologyZero.shift (0 - 1)) Y.obj
local notation "T" => CategoryTheory.Functor.obj (t.homologyZero.shift 0) Y.obj
local notation "c" => fun Z : t.heart.FullSubcategory ↦ torsionClass (M.obj Z) (hM Z)
local notation "χ" => fun Z : t.heart.FullSubcategory ↦ lengthEulerChar k (M.obj Z)
local notation "ρ" => fun Z : t.heart.FullSubcategory ↦ weightedEulerChar k H d (M.obj Z) (hM Z)

include hX in
/-- At the numerical class of a point, concentration in degree zero
already implies the full graph line condition. -/
theorem graphLineProperty_of_isGE
    (hc : (c) T = (c) F) (hχ : (χ) T - (χ) F = 1) [t.IsGE Y.obj 0] :
    (X ↘ Spec (.of k)).graphLineProperty (Core.mk (M.obj T)) := by
  have hz := M.map_isZero
    (t.isZero_homologyZero_shift_obj_of_isGE Y.obj 0 (0 - 1) (by decide))
  rw [graphLineProperty_iff_torsionClass_eq_zero_and_lengthEulerChar_eq_one _ (hM T) k hX]
  exact ⟨hc.trans (torsionClass_eq_zero_of_isZero _ (hM F) hz),
    by simpa only [lengthEulerChar_eq_zero_of_isZero k hz, sub_zero] using hχ⟩

include h hX hH hd in
/-- Under the sign conditions on the two ordinary truncations, testing the Euler
characteristic on all subobjects of intermediate rank detects point sheaves. -/
theorem subobject_bound_iff_point
    (hc : (c) T = (c) F) (hχ : (χ) T - (χ) F = 1)
    (hl : ¬IsZero F → (ρ) F < 0) (hu : 0 ≤ (ρ) T)
    (hs : (ρ) T = 0 → 0 ≤ (χ) T ∧ ((χ) T = 0 → -(c) T ∈ X.effectiveClasses)) :
    (∀ ⦃Z : v.heart.FullSubcategory⦄ (i : Z ⟶ Y) [Mono i],
      0 < t.cohomologyDifference 0 (ρ) Z.obj → t.cohomologyDifference 0 (ρ) Z.obj < d →
      t.cohomologyDifference 0 (χ) Z.obj ≤ 0) ↔
    t.IsGE Y.obj 0 ∧ (X ↘ Spec (.of k)).graphLineProperty (Core.mk (M.obj T)) := by
  have ht := not_isZero_of_torsionClass_eq_of_lengthEulerChar_lt k _ (hM T) hX
    (hM F) hc (sub_pos.mp (hχ.symm ▸ zero_lt_one))
  have hur := weightedEulerChar_pos_of_nonneg k _ (hM T) hX hH hd ht hu hs
  have htotal : t.cohomologyDifference 0 (ρ) Y.obj = d :=
    weightedEulerChar_sub_eq_of_torsionClass_eq k _ (hM T) (hM F) H d hc hχ
  rw [h.forall_mono_cohomologyDifference_nonpos_iff_isGE Y (ρ) (χ)
    (fun Z hz ↦ weightedEulerChar_eq_zero_of_isZero k H d _ (hM Z) (M.map_isZero hz))
    (fun Z hz ↦ lengthEulerChar_eq_zero_of_isZero k (M.map_isZero hz)) hd
    (fun Z ↦ mul_lengthEulerChar_le_weightedEulerChar k H d _ (hM Z) hX hH)
    (fun {A B} e ↦ weightedEulerChar_eq_of_iso k H d _ (hM A) (M.mapIso e))
    (fun e ↦ lengthEulerChar_congr k (M.mapIso e)) hl hur htotal.le]
  exact ⟨fun hge ↦ ⟨hge, graphLineProperty_of_isGE Y k hX M hM hc hχ⟩, And.left⟩

variable {ι Λ : Type*} (W : v.heart.FullSubcategory ⥤ ModuleCat.{w} k)
    [W.PreservesMonomorphisms] [W.PreservesZeroMorphisms]
    {N : ι → v.heart.FullSubcategory ⥤ ModuleCat.{w} k} (p : ∀ i, N i ⟶ W)
    [∀ i, (N i).PreservesMonomorphisms]
    (A : Λ → (W ⟶ W)) (P : ι → Submodule k (W.obj Y))

local notation "δ" Z:arg => LinearMap.gluingDifference
  (fun i ↦ ModuleCat.Hom.hom (NatTrans.app (p i) Z))
local notation "R" => fun Z : v.heart.FullSubcategory ↦
  t.cohomologyDifference 0 (ρ) (ObjectProperty.FullSubcategory.obj Z)
local notation "E" => fun Z : v.heart.FullSubcategory ↦
  t.cohomologyDifference 0 (χ) (ObjectProperty.FullSubcategory.obj Z)

include h hX hH hd in
/-- The diagonal stability criterion at the numerical class of a point.
The inputs from the diagram description are the saturated lifts, the gluing
formula, and the rank and sign properties. Detection of zero by `W` is
required only on subobjects of this particular ordinary diagram. -/
theorem isIndexStable_iff_point
    [∀ Z, Module.Finite k (LinearMap.ker (δ Z))]
    [∀ Z, Module.Finite k ((ι → W.obj Z) ⧸ LinearMap.range (δ Z))]
    [HasCokernels v.heart.FullSubcategory]
    (hc : (c) T = (c) F) (hχ : (χ) T - (χ) F = 1)
    (lift : W.HasSaturatedLifts Y A P (E))
    (hfin : Submodule.HasFiniteDiagonalDefects (fun l ↦ ((A l).app Y).hom) P)
    (hglue : ∀ Z, (E) Z = (δ Z).index)
    (hpos : ∀ Z, 0 < (R) Z ↔ ¬IsZero (W.obj Z))
    (hnn : ∀ Z, 0 ≤ (R) Z)
    (hpres : ∀ ⦃Z : v.heart.FullSubcategory⦄ (j : Z ⟶ Y) [Mono j],
      PreservesColimit (parallelPair j 0) W)
    (hadd : ∀ ⦃Z : v.heart.FullSubcategory⦄ (j : Z ⟶ Y) [Mono j],
      (R) Y = (R) Z + (R) (cokernel j))
    (hdet : ∀ ⦃Z : v.heart.FullSubcategory⦄ (j : Z ⟶ Y) [Mono j],
      IsZero (W.obj Z) → IsZero Z)
    (hs : ∀ Z : v.heart.FullSubcategory, IsZero (W.obj Z) → (∀ i, IsZero ((N i).obj Z)) →
      -t.cohomologyDifference 0 (c) Z.obj ∈ X.effectiveClasses) :
    Submodule.IsIndexStable (fun l ↦ ((A l).app Y).hom) P ↔
      t.IsGE Y.obj 0 ∧ (X ↘ Spec (.of k)).graphLineProperty (Core.mk (M.obj T)) := by
  have hr : ∀ Z, IsZero Z → (ρ) Z = 0 := fun Z hz ↦
    weightedEulerChar_eq_zero_of_isZero k H d _ (hM Z) (M.map_isZero hz)
  have er : ∀ {Z U}, (Z ≅ U) → (ρ) Z = (ρ) U := fun {Z U} e ↦
    weightedEulerChar_eq_of_iso k H d _ (hM Z) (M.mapIso e)
  have hl := h.neg_of_not_isZero_lowerHomology Y (ρ) hr er
    (fun {Z} j _ hn ↦ (hpos Z).mpr (mt (hdet j) hn))
  let U := (h.truncation.obj Y).X₃
  have he := h.cohomologyDifference_truncation_X₃ Y (ρ) hr er
  have hu := (hnn U).trans_eq he
  refine Iff.trans (lift.isIndexStable_iff hfin (r := R) (d := d) ?_ ?_)
    (subobject_bound_iff_point h Y k hX M hM hH hd hc hχ hl hu ?_)
  · intro Z j _
    have ht : (R) Y = d :=
      weightedEulerChar_sub_eq_of_torsionClass_eq k _ (hM T) (hM F) H d hc hχ
    have := hpres j
    have he := W.rank_pos_and_lt_iff_range_ne_bot_and_ne_top j hpos (hadd j)
    dsimp only at ht
    rwa [ht] at he
  · intro Z U f _ hf
    exact (hglue Z).trans_le
      ((W.index_gluingDifference_le_and_eq_iff_of_bijective_map p hf).1.trans_eq (hglue U).symm)
  · intro hz
    have hw : IsZero (W.obj U) := by
      by_contra hn
      exact ((hpos U).mpr hn).ne' (he.trans hz)
    have hindex : (χ) T = (δ U).index := by
      refine Eq.trans ?_ (hglue U)
      exact (h.cohomologyDifference_truncation_X₃ Y (χ)
        (fun _ hz ↦ lengthEulerChar_eq_zero_of_isZero k (M.map_isZero hz))
        (fun e ↦ lengthEulerChar_congr k (M.mapIso e))).symm
    obtain ⟨hn, heq⟩ := W.index_gluingDifference_nonneg_and_eq_zero_iff_of_isZero p hw
    refine ⟨hn.trans_eq hindex.symm, fun hzero ↦ ?_⟩
    have hc' := h.cohomologyDifference_truncation_X₃ Y (c)
      (fun Z hz ↦ torsionClass_eq_zero_of_isZero _ (hM Z) (M.map_isZero hz))
      (fun {Z _} e ↦ torsionClass_eq_of_iso _ (hM Z) (M.mapIso e))
    dsimp only
    rw [← hc']
    exact hs U hw (heq.mp (hindex.symm.trans hzero))

end QPainleve.ToricQConnection
