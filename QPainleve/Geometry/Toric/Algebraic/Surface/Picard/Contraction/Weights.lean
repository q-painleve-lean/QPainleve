/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Contraction.Order
public import QPainleve.LinearAlgebra.BilinearForm.Cycle.Surviving

/-!
# Weight one at an internal blowup center

The exceptional coordinates of the total weighted boundary are the negatives
of the weights at the marked rays. Primitivity on the internal labels therefore
normalizes the total class. The exceptional coordinate pairs to one with its
own boundary ray, so contracting that ray changes the class.
-/

public section

open LinearMap (BilinForm)
open TauCeti.AlgebraicGeometry AlgebraicGeometry CategoryTheory
namespace TauCeti.Toric.Fan

universe u

variable (K : Type u) [Field K] {N : Type u} {V ι : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones] [Fintype ι]
  [(Φ.finiteFanScheme K).IsProjectiveOver K]
  [SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme K) ↘ Spec (CommRingCat.of K))]
  (hΦ : Φ.IsRegular)
  {α : Type*} [Fintype α] (u : α ≃ Φ.Ray) (s : ι → Φ.Ray)

local notation "A" => Chow.intersectionBilinForm K (Φ.finiteFanScheme K)
local notation "B" => BilinForm.prod A (-(dotProductBilin ℤ ℤ : BilinForm ℤ (ι → ℤ)))
local notation "R" => markedBoundaryMap K hΦ s

open Classical in
/-- In a normalized marked cycle, an exceptional coordinate is fixed by
contraction precisely when its center has multiplicity one. -/
theorem projection_exceptional_eq_self_iff_weight_one [DecidableEq ι]
    {w : α → ℤ}
    (hw : (B).HasPositiveNullWeights (fun j ↦ R (Pi.single (u j) 1)) w)
    (hp : IsPrimitive (fun t ↦ w (u.symm (s t))))
    (P : (B).NegOneContraction (fun j ↦ R (Pi.single (u j) 1)))
    {r : ℕ} [NeZero r] (e : ZMod r ≃ ↥(P.eliminatedᶜ))
    (hGram : ∀ i j : ZMod r, B (P.boundary (e i)).val (P.boundary (e j)).val =
      (-2 : ℤ) * (if i = j then 1 else 0) +
        (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0))
    (t : ι) :
    P.projection (0, Pi.single t 1) = (0, Pi.single t 1) ↔ w (u.symm (s t)) = 1 := by
  have hsymm : (B).IsSymm :=
    Chow.isSymm_intersectionBilinForm_prod_neg_dotProductBilin K (Φ.finiteFanScheme K)
  rw [projection_exceptional_eq_self_iff_notMem K hΦ s u P, Equiv.image_eq_preimage_symm]
  refine hw.notMem_iff_eq_one_of_primitive hsymm P e hGram ?_ (u.symm (s t))
  apply TauCeti.IsPrimitive.of_map (g := LinearMap.snd ℤ _ _)
  convert hp.neg using 1
  ext j
  simp [map_sum, markedBoundaryMap_apply, Pi.single_apply, ← u.symm_apply_eq,
    Finset.sum_apply, mul_ite, zsmul_eq_mul]

end TauCeti.Toric.Fan
