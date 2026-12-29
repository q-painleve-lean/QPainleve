/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Class
public import QPainleve.AlgebraicGeometry.Chow.EffectiveClass
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist

/-! # The surface functional given by a divisor and an Euler characteristic

For a torsion sheaf the functional is the degree of its curve class plus a
multiple of its Euler characteristic. A nef divisor bounds the Euler term
from above by this functional. In the toric application the divisor is a
pullback and may be zero on exceptional curves.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (k : Type u) [Field k] [X.Over (Spec (.of k))] (H : LineBundleClass X) (d : ℤ)
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (hM : genericPoint X ∉ M.stalkSupport)

local notation "χ" E:arg => lengthEulerChar k E

/-- The linear combination of curve degree and Euler characteristic used for
the rank of a toric diagram. -/
@[expose] def weightedEulerChar : ℤ :=
  classIntersectionNumber k X H (M.torsionClass hM).toMul + d * χ M

/-- The weight is invariant under isomorphisms of sheaves. -/
theorem weightedEulerChar_eq_of_iso {N : X.Modules} [N.IsQuasicoherent] [N.IsFiniteType]
    (e : M ≅ N) :
    weightedEulerChar k H d M hM =
      weightedEulerChar k H d N (by rwa [← stalkSupport_eq_of_iso e]) := by
  rw [weightedEulerChar, weightedEulerChar, M.torsionClass_eq_of_iso hM e,
    lengthEulerChar_congr k e]

/-- A zero sheaf has weight zero. -/
theorem weightedEulerChar_eq_zero_of_isZero (hz : IsZero M) :
    weightedEulerChar k H d M hM = 0 := by
  rw [weightedEulerChar, M.torsionClass_eq_zero_of_isZero hM hz, toMul_zero,
    classIntersectionNumber_one_right, lengthEulerChar_eq_zero_of_isZero k hz, mul_zero, add_zero]

/-- Additivity for coherent torsion sheaves on a proper scheme of dimension at most two. -/
theorem weightedEulerChar_eq_add_of_shortExact [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 2) {S : ShortComplex X.Modules}
    [S.X₁.IsFinitePresentation] [S.X₂.IsFinitePresentation]
    [S.X₃.IsQuasicoherent] [S.X₃.IsFiniteType] (hs : S.ShortExact)
    (h₂ : genericPoint X ∉ S.X₂.stalkSupport) :
    weightedEulerChar k H d S.X₂ h₂ =
      weightedEulerChar k H d S.X₁ (fun hx ↦
        h₂ (by rw [stalkSupport_eq_union_of_shortExact hs]; exact Or.inl hx)) +
      weightedEulerChar k H d S.X₃ (fun hx ↦
        h₂ (by rw [stalkSupport_eq_union_of_shortExact hs]; exact Or.inr hx)) := by
  have he := twistedEulerChar_eq_add k hs 1
  simp only [twistedEulerChar_one] at he
  simp only [weightedEulerChar, torsionClass_eq_add_of_shortExact hs h₂, toMul_add,
    classIntersectionNumber_mul_right k hX, he, mul_add]
  abel

variable (hX : topologicalKrullDim X = 2) [X.IsProjectiveOver k]
    (hH : H.IsNef k (X ↘ Spec (.of k)))

include hX hH in
/-- A nef class gives the basic rank bound for an ordinary sheaf. -/
theorem mul_lengthEulerChar_le_weightedEulerChar :
    d * χ M ≤ weightedEulerChar k H d M hM :=
  le_add_of_nonneg_left (intersection_nonneg_of_mem_effectiveClasses k hX hH
    (M.torsionClass_mem_effectiveClasses hM))

variable {H d} {F : X.Modules} [F.IsQuasicoherent] [F.IsFiniteType]
    (hF : genericPoint X ∉ F.stalkSupport)

omit [X.IsProjectiveOver k] in
/-- At the numerical class of a point the weight difference is the Euler coefficient. -/
theorem weightedEulerChar_sub_eq_of_torsionClass_eq (H : LineBundleClass X) (d : ℤ)
    (hc : M.torsionClass hM = F.torsionClass hF) (hχ : χ M - χ F = 1) :
    weightedEulerChar k H d M hM - weightedEulerChar k H d F hF = d := by
  rw [weightedEulerChar, weightedEulerChar, hc, add_sub_add_left_eq_sub, ← mul_sub, hχ, mul_one]

include hX in
/-- In a two-term object of class zero and Euler characteristic one,
the upper sheaf cannot vanish. Otherwise the lower sheaf would have
finite support and Euler characteristic minus one. -/
theorem not_isZero_of_torsionClass_eq_of_lengthEulerChar_lt
    (hc : M.torsionClass hM = F.torsionClass hF) (hχ : χ F < χ M) : ¬IsZero M := by
  intro hz
  rw [lengthEulerChar_eq_zero_of_isZero k hz] at hχ
  have he : -F.torsionClass hF ∈ X.effectiveClasses := by
    rw [← hc, M.torsionClass_eq_zero_of_isZero hM hz, neg_zero]
    exact X.effectiveClasses.zero_mem
  have hzero := F.isZero_of_neg_torsionClass_mem_effectiveClasses_of_lengthEulerChar_nonpos
    hF k hX he hχ.le
  exact hχ.ne (lengthEulerChar_eq_zero_of_isZero k hzero)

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
/-- An ordinary sheaf of weight below the Euler coefficient has
nonpositive Euler characteristic. -/
theorem lengthEulerChar_nonpos_of_weightedEulerChar_lt (hd : 0 < d)
    (hlt : weightedEulerChar k H d M hM < d) : χ M ≤ 0 := by
  by_contra! h
  exact hlt.not_ge ((le_mul_of_one_le_right hd.le (show 1 ≤ χ M by lia)).trans
    (mul_lengthEulerChar_le_weightedEulerChar k H d M hM hX hH))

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
      have hm := not_isZero_of_torsionClass_eq_of_lengthEulerChar_lt k M hM hX hF hc
        (sub_pos.mp (he.symm ▸ zero_lt_one))
      have hp := weightedEulerChar_pos_of_nonneg k M hM hX hH hd hm hu hs
      have hw := weightedEulerChar_sub_eq_of_torsionClass_eq k M hM hF H d hc he
      have hf := hl hn
      have hneg := neg_of_mul_neg_right (lt_of_le_of_lt
        (mul_lengthEulerChar_le_weightedEulerChar k H d F hF hX hH) hf) hd.le
      exact (neg_pos.mpr hneg).not_ge (ht ⟨neg_pos.mpr hf, by lia⟩)
    rw [F.torsionClass_eq_zero_of_isZero hF hz] at hc
    rw [lengthEulerChar_eq_zero_of_isZero k hz, sub_zero] at he
    exact ⟨hz, hc, he⟩

end AlgebraicGeometry.Scheme.Modules
