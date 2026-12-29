/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Class
public import QPainleve.AlgebraicGeometry.Chow.EffectiveClass
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

/-! # The surface functional given by a divisor and an Euler characteristic

For a torsion sheaf the functional is the degree of its curve class plus a
multiple of its Euler characteristic. A nef divisor bounds the Euler term
from above by this functional, including on curves that it contracts.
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
a weighted Euler characteristic. -/
def weightedEulerChar : ℤ :=
  classIntersectionNumber k X H (M.torsionClass hM).toMul + d * χ M

/-- The weight is the intersection degree plus the weighted Euler characteristic term. -/
theorem weightedEulerChar_def :
    weightedEulerChar k H d M hM =
      classIntersectionNumber k X H (M.torsionClass hM).toMul + d * χ M := (rfl)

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
    [S.X₁.IsQuasicoherent] [S.X₁.IsFiniteType] [S.X₂.IsQuasicoherent] [S.X₂.IsFiniteType]
    (hs : S.ShortExact)
    (h₂ : genericPoint X ∉ S.X₂.stalkSupport) :
    letI := hs.epi_g
    letI := hs.exact.isQuasicoherent_and_isFiniteType_X₃.1
    letI := hs.exact.isQuasicoherent_and_isFiniteType_X₃.2
    weightedEulerChar k H d S.X₂ h₂ =
      weightedEulerChar k H d S.X₁ (fun hx ↦
        h₂ (by rw [stalkSupport_eq_union_of_shortExact hs]; exact Or.inl hx)) +
      weightedEulerChar k H d S.X₃ (fun hx ↦
        h₂ (by rw [stalkSupport_eq_union_of_shortExact hs]; exact Or.inr hx)) := by
  have := hs.epi_g
  obtain ⟨_, _⟩ := hs.exact.isQuasicoherent_and_isFiniteType_X₃
  have hfp (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType] : N.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      kernelZeroIsoSource (isFinitePresentation_kernel (0 : N ⟶ N))
  have := hfp S.X₁
  have := hfp S.X₂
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
/-- For equal torsion classes, only the Euler terms contribute to the weight difference. -/
theorem weightedEulerChar_sub_eq_of_torsionClass_eq (H : LineBundleClass X) (d : ℤ)
    (hc : M.torsionClass hM = F.torsionClass hF) :
    weightedEulerChar k H d M hM - weightedEulerChar k H d F hF = d * (χ M - χ F) := by
  rw [weightedEulerChar, weightedEulerChar, hc, add_sub_add_left_eq_sub, ← mul_sub]

include hX hH in
/-- An ordinary sheaf of weight below the Euler coefficient has
nonpositive Euler characteristic. -/
theorem lengthEulerChar_nonpos_of_weightedEulerChar_lt (hd : 0 < d)
    (hlt : weightedEulerChar k H d M hM < d) : χ M ≤ 0 := by
  by_contra! h
  exact hlt.not_ge ((le_mul_of_one_le_right hd.le (show 1 ≤ χ M by lia)).trans
    (mul_lengthEulerChar_le_weightedEulerChar k H d M hM hX hH))

end AlgebraicGeometry.Scheme.Modules
