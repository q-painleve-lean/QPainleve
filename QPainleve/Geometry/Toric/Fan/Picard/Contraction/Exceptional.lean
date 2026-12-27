/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Picard.Contraction.Marking
import QPainleve.AlgebraicGeometry.Morphisms.Smooth.Factorial
import QPainleve.LinearAlgebra.BilinearForm.NegativeSummand

/-!
# Exceptional labels on a contracted toric model

The strict boundary prime on a ray meets the total exceptional class of label `j`
with intersection one if and only if the label lies on the ray. The contraction lattice
is spanned by the strict classes on its removed rays. This computes which exceptional
classes descend, their self-intersections, and their mutual pairings in the resulting
Picard lattice.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Module TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow (intersectionBilinForm)

universe u

namespace TauCeti.Toric.Fan

variable (k : Type u) [Field k] [IsAlgClosed k]
  {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [h₀ : Nonempty Φ.cones] {n : ℕ}
  (hΦ : Φ.IsRegular) (b : Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)

local notation "S" => Spec (CommRingCat.of k)
local notation "Z" => (Φ.finiteFanScheme k)
local notation "fZ" => (Z ↘ S)
local notation "rankTwo" => Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "smoothZ" =>
  Eq.mpr (congrArg (SmoothOfRelativeDimension 2) (Fan.finiteFanScheme_over k Φ))
    (Eq.mp (congrArg
      (fun m ↦ SmoothOfRelativeDimension m (Fan.finiteFanSchemeToSpec k Φ)) rankTwo)
      (hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k))
local notation "F" =>
  LinearMap.BilinForm.prod (@intersectionBilinForm k _ Z _ _ _ smoothZ)
    (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin n → ℤ)))
variable {X Y : Scheme} [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  {D : X.IdealSheafData} {d : ℕ} {T : TauCeti.AlgebraicGeometry.BlowupTower X d Y}
  (c : Fin n → kˣ)
  (hT : IsNodalBoundaryTower D (X ↘ Spec (.of k)) (𝟙 X) T)
  (u : (internalBlowupTower k b s c).1 ≅ Y)
  (hu : u.hom ≫ T.toBase ≫ (X ↘ Spec (.of k)) =
    (internalBlowupTower k b s c).2.toTower.toBase ≫ (Φ.finiteFanScheme k ↘ Spec (.of k)))
  (hD : (D.comap (u.hom ≫ T.toBase)).support =
    (internalBlowupTower k b s c).2.boundaryι.ker.support)

local notation "hU" => isClosedPointTower_internalBlowupTower k b s c
local notation "I" => picardIsometryOfCommonResolution k hT.isClosedPointTower hU u hu
local notation "E(" j ")" => ((0 : Additive (LineBundleClass Z)), Pi.single j (1 : ℤ))
local notation "R" => contractedRaySet k hΦ b s c hT u hD

variable [(Φ.finiteFanScheme k).IsProjectiveOver k]

/-- An exceptional class from the ordered internal blowups is orthogonal to the
contraction lattice exactly when its marked ray survives. -/
theorem exceptional_mem_orthogonal_markedExceptionalSpan_iff (j : Fin n) :
    let : SmoothOfRelativeDimension 2 fZ := smoothZ
    let : IsNoetherian Z := isNoetherian_of_finiteType fZ
    E(j) ∈ (F).orthogonal (markedExceptionalSpan k hU T u) ↔ s j ∉ R := by
  classical
  intro _ _
  let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
  let : IsNormalScheme X := (X ↘ S).isNormalScheme_of_smoothOfRelativeDimension_two
  let : IsModification (u.hom ≫ T.toBase) := isModification_orderedContraction k hΦ b s c hT u
  rw [markedExceptionalSpan_eq_span_compl_survivingRays k hΦ b s c hT u hD,
    LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span]
  simp only [Set.forall_mem_image, LinearMap.BilinForm.prod_apply,
    markedBoundaryMap_apply, map_zero, LinearMap.neg_apply, dotProductBilin_apply_apply,
    dotProduct_single_one, zero_add, neg_neg, Pi.single_apply]
  rw [mem_contractedRaySet_iff,
    ← mem_range_contractedBoundaryRayEmbedding_iff k hΦ b s c (u.hom ≫ T.toBase) hD]
  simp only [Set.mem_compl_iff]
  constructor
  · intro h hmem
    simpa using h hmem
  intro h ρ hmem
  simp [show s j ≠ ρ from fun he ↦ h (he.symm ▸ hmem)]

/-- The downstairs class of an exceptional label has square minus one precisely
when its marked ray survives. -/
theorem intersectionBilinForm_exceptional_eq_neg_one_iff (j : Fin n) :
    let : SmoothOfRelativeDimension 2 fZ := smoothZ
    intersectionBilinForm k X ((I).symm E(j)).1 ((I).symm E(j)).1 = -1 ↔ s j ∉ R := by
  intro _
  let : IsNoetherian Z := isNoetherian_of_finiteType fZ
  have h := exceptional_mem_orthogonal_markedExceptionalSpan_iff k hΦ b s c hT u hD j
  dsimp only at h
  rw [← h]
  have he := intersectionBilinForm_fst_picardEquivOfCommonResolution_symm_eq_iff k
    hT.isClosedPointTower hU u hu E(j)
  rw [← he]
  have hs : (F) E(j) E(j) = -1 := by
    simp [LinearMap.BilinForm.prod_apply, dotProductBilin_apply_apply]
  rw [hs, picardIsometryOfCommonResolution_symm_apply]

include hu in
/-- The total exceptional class of the labeled internal blowup is the pullback of a
line bundle class on the contracted surface exactly when the marked ray survives. -/
theorem exists_pullback_eq_picardHom_exceptional_iff (j : Fin n) :
    (∃ L : LineBundleClass X, Additive.ofMul (LineBundleClass.pullback (u.hom ≫ T.toBase) L) =
      (internalBlowupTower k b s c).2.toTower.picardHom E(j)) ↔ s j ∉ R := by
  let : SmoothOfRelativeDimension 2 fZ := smoothZ
  have he := exists_pullback_eq_picardHom_iff_mem_orthogonal_markedExceptionalSpan k
    hT.isClosedPointTower hU u hu E(j)
  let : IsNoetherian Z := isNoetherian_of_finiteType fZ
  exact he.trans (exceptional_mem_orthogonal_markedExceptionalSpan_iff k hΦ b s c hT u hD j)

/-- All surviving exceptional labels retain their pairings downstairs. -/
theorem intersectionBilinForm_exceptional_of_notMem_contractedRaySet (j l : Fin n)
    (hj : s j ∉ R) :
    let : SmoothOfRelativeDimension 2 fZ := smoothZ
    intersectionBilinForm k X ((I).symm E(j)).1 ((I).symm E(l)).1 =
      if j = l then -1 else 0 := by
  intro _
  let : IsNoetherian Z := isNoetherian_of_finiteType fZ
  let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
  have hz : ((I).symm.toIsometry E(j)).2 = 0 := by
    change ((I).symm E(j)).2 = 0
    rw [picardIsometryOfCommonResolution_symm_apply,
      ← mem_orthogonal_markedExceptionalSpan_iff k hT.isClosedPointTower hU u hu]
    exact (exceptional_mem_orthogonal_markedExceptionalSpan_iff k hΦ b s c hT u hD j).mpr hj
  have heq := (I).symm.toIsometry.apply_fst_prod_neg_dotProductBilin E(j) E(l)
  rw [hz, zero_dotProduct, add_zero] at heq
  rw [show intersectionBilinForm k X ((I).symm E(j)).1 ((I).symm E(l)).1 = _ from heq]
  simp [LinearMap.BilinForm.prod_apply, dotProductBilin_apply_apply, Pi.single_apply, eq_comm,
    neg_ite]

end TauCeti.Toric.Fan
