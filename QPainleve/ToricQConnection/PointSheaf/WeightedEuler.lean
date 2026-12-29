/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.WeightedEuler

/-!
# Numerical tests for point sheaves

The zero-weight sign constraint and the two-term test distinguish graph
lines among pairs of torsion sheaves with the given weight and Euler data.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

open AlgebraicGeometry.Scheme.Modules

namespace QPainleve.ToricQConnection

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (k : Type u) [Field k] [X.Over (Spec (.of k))] (H : LineBundleClass X) (d : ℤ)
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (hM : genericPoint X ∉ M.stalkSupport)

local notation "χ" E:arg => lengthEulerChar k E

variable (hX : topologicalKrullDim X = 2) [X.IsProjectiveOver k]
    (hH : H.IsNef k (X ↘ Spec (.of k)))

variable {H d} {F : X.Modules} [F.IsQuasicoherent] [F.IsFiniteType]
    (hF : genericPoint X ∉ F.stalkSupport)

include hX hH in
/-- The zero-rank sign conditions exclude any nonzero ordinary quotient of
rank zero. In particular components contracted by a nef class cause no
exception to the strict inequality. -/
theorem weightedEulerChar_pos_of_nonneg (hd : 0 < d) (hne : ¬IsZero M)
    (hr : 0 ≤ weightedEulerChar k H d M hM)
    (hs : weightedEulerChar k H d M hM = 0 →
      0 ≤ χ M ∧ (χ M = 0 → -M.torsionClass hM ∈ X.effectiveClasses)) :
    0 < weightedEulerChar k H d M hM := by
  refine hr.lt_of_ne fun hz ↦ hne ?_
  have hle := mul_lengthEulerChar_le_weightedEulerChar k H d M hM hX hH
  obtain ⟨hpos, he⟩ := hs hz.symm
  have hnonpos : χ M ≤ 0 := nonpos_of_mul_nonpos_right (hle.trans hz.ge) hd
  exact M.isZero_of_neg_torsionClass_mem_effectiveClasses_of_lengthEulerChar_nonpos
    hM k hX (he (le_antisymm hnonpos hpos)) hnonpos

include hX hH in
/-- The numerical test on a pair of ordinary torsion sheaves. Suppose
a nonzero lower term has strictly negative weight and the upper term has
nonnegative weight with the indicated sign at weight zero. At total class
zero and Euler difference one, the shifted lower term is the only term
one needs to test. If present, it has strictly intermediate weight and
positive signed Euler characteristic. -/
theorem isZero_and_graphLineProperty_iff (hd : 0 < d)
    (hl : ¬IsZero F → weightedEulerChar k H d F hF < 0)
    (hu : 0 ≤ weightedEulerChar k H d M hM)
    (hs : weightedEulerChar k H d M hM = 0 →
      0 ≤ χ M ∧ (χ M = 0 → -M.torsionClass hM ∈ X.effectiveClasses)) :
    IsZero F ∧ (X ↘ Spec (.of k)).graphLineProperty (Core.mk M) ↔
      M.torsionClass hM = F.torsionClass hF ∧ χ M - χ F = 1 ∧
        (-weightedEulerChar k H d F hF ∈ Set.Ioo 0 d → -χ F ≤ 0) := by
  rw [graphLineProperty_iff_torsionClass_eq_zero_and_lengthEulerChar_eq_one M hM k hX]
  constructor
  · rintro ⟨hz, hc, he⟩
    rw [F.torsionClass_eq_zero_of_isZero hF hz, lengthEulerChar_eq_zero_of_isZero k hz, sub_zero]
    exact ⟨hc, he, fun _ ↦ by simp⟩
  · rintro ⟨hc, he, ht⟩
    have hz : IsZero F := by
      by_contra hn
      have hm := not_isZero_of_torsionClass_eq_of_lengthEulerChar_lt M hM k hX hF hc
        (sub_pos.mp (he.symm ▸ zero_lt_one))
      have hp := weightedEulerChar_pos_of_nonneg k M hM hX hH hd hm hu hs
      have hw := weightedEulerChar_sub_eq_of_torsionClass_eq k M hM hF H d hc
      rw [he, mul_one] at hw
      have hf := hl hn
      have hneg := neg_of_mul_neg_right (lt_of_le_of_lt
        (mul_lengthEulerChar_le_weightedEulerChar k H d F hF hX hH) hf) hd.le
      exact (neg_pos.mpr hneg).not_ge (ht ⟨neg_pos.mpr hf, by lia⟩)
    rw [F.torsionClass_eq_zero_of_isZero hF hz] at hc
    rw [lengthEulerChar_eq_zero_of_isZero k hz, sub_zero] at he
    exact ⟨hz, hc, he⟩

end QPainleve.ToricQConnection
