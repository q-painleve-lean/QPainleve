/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Point
public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Effective

/-! # The Picard class of a torsion sheaf on a surface -/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (hM : genericPoint X ∉ M.stalkSupport)

local notation "Pic" => Additive (LineBundleClass X)

/-- The Picard class of the codimension-one cycle of a coherent torsion sheaf.
The multiplicities are the generic lengths, including on nonreduced curves. -/
def torsionClass : Pic := weilToLineBundleClassHom X (M.torsionDivisor hM)

/-- The torsion class is the Picard image of the stalk-length divisor. -/
theorem torsionClass_def :
    M.torsionClass hM = weilToLineBundleClassHom X (M.torsionDivisor hM) := (rfl)

/-- The class of a torsion sheaf is effective. -/
theorem torsionClass_mem_effectiveClasses : M.torsionClass hM ∈ X.effectiveClasses :=
  weilToLineBundleClassHom_mem_effectiveClasses (M.torsionDivisor_nonneg hM)

/-- The class is independent of the presentation of a sheaf. -/
theorem torsionClass_eq_of_iso {N : X.Modules} [N.IsQuasicoherent] [N.IsFiniteType]
    (e : M ≅ N) :
    M.torsionClass hM = N.torsionClass (by rwa [← stalkSupport_eq_of_iso e]) :=
  congrArg (weilToLineBundleClassHom X) (M.torsionDivisor_eq_of_iso hM e)

/-- The zero sheaf contributes no codimension-one multiplicities. -/
theorem torsionClass_eq_zero_of_isZero (hz : IsZero M) : M.torsionClass hM = 0 := by
  have he : M.torsionDivisor hM = 0 := by
    apply WeilDivisor.ext
    intro p
    rw [WeilDivisor.coeff_zero, coeff_torsionDivisor_eq_zero_iff, mem_stalkSupport,
      not_nontrivial_iff_subsingleton]
    exact (isZero_iff_forall_subsingleton_stalk _).mp hz _
  rw [torsionClass, he, map_zero]

/-- Additivity in a short exact sequence of coherent torsion sheaves. -/
theorem torsionClass_eq_add_of_shortExact {S : ShortComplex X.Modules}
    [S.X₁.IsQuasicoherent] [S.X₁.IsFiniteType] [S.X₂.IsQuasicoherent] [S.X₂.IsFiniteType]
    [S.X₃.IsQuasicoherent] [S.X₃.IsFiniteType] (hs : S.ShortExact)
    (h₂ : genericPoint X ∉ S.X₂.stalkSupport) :
    S.X₂.torsionClass h₂ = S.X₁.torsionClass (fun hx ↦
      h₂ (by rw [stalkSupport_eq_union_of_shortExact hs]; exact Or.inl hx)) +
      S.X₃.torsionClass (fun hx ↦
        h₂ (by rw [stalkSupport_eq_union_of_shortExact hs]; exact Or.inr hx)) := by
  simp only [torsionClass, torsionDivisor_eq_add_of_shortExact hs h₂, map_add]

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    (hX : topologicalKrullDim X = 2)

include k hX in
/-- Passing from the effective cycle to its class does not lose the ability to
detect finite support on a projective surface. -/
theorem torsionClass_eq_zero_iff_finite_stalkSupport :
    M.torsionClass hM = 0 ↔ M.stalkSupport.Finite := by
  rw [torsionClass, weilToLineBundleClassHom_eq_zero_iff_of_nonneg k hX
    (M.torsionDivisor_nonneg hM), torsionDivisor_eq_zero_iff_finite_stalkSupport k M hX]

include hX in
/-- The numerical point condition for an ordinary sheaf. -/
theorem graphLineProperty_iff_torsionClass_eq_zero_and_lengthEulerChar_eq_one :
    (X ↘ Spec (.of k)).graphLineProperty (Core.mk M) ↔
      M.torsionClass hM = 0 ∧ lengthEulerChar k M = 1 := by
  rw [graphLineProperty_iff_finite_stalkSupport_and_eulerCharBelow_eq_one k M 0,
    torsionClass_eq_zero_iff_finite_stalkSupport M hM k hX]
  refine and_congr_right fun h ↦ ?_
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  rw [lengthEulerChar_eq_eulerCharBelow_of_finite_stalkSupport k M h 0]

include hX in
/-- A sheaf whose class is anti-effective cannot contribute a nonpositive Euler
characteristic unless it vanishes. -/
theorem isZero_of_neg_torsionClass_mem_effectiveClasses_of_lengthEulerChar_nonpos
    (he : -M.torsionClass hM ∈ X.effectiveClasses)
    (hχ : lengthEulerChar k M ≤ 0) : IsZero M := by
  have hf := (M.torsionClass_eq_zero_iff_finite_stalkSupport hM k hX).mp
    (eq_zero_of_mem_effectiveClasses_of_neg_mem k hX (M.torsionClass_mem_effectiveClasses hM) he)
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  rw [lengthEulerChar_eq_eulerCharBelow_of_finite_stalkSupport k M hf 0] at hχ
  exact M.isZero_of_finite_stalkSupport_of_eulerCharBelow_nonpos k hf (n := 0) hχ

variable {F : X.Modules} [F.IsQuasicoherent] [F.IsFiniteType]
    (hF : genericPoint X ∉ F.stalkSupport)

include hX in
/-- Of two sheaves with equal torsion class, the one with strictly larger Euler
characteristic cannot vanish. -/
theorem not_isZero_of_torsionClass_eq_of_lengthEulerChar_lt
    (hc : M.torsionClass hM = F.torsionClass hF)
    (hχ : lengthEulerChar k F < lengthEulerChar k M) : ¬IsZero M := by
  intro hz
  rw [lengthEulerChar_eq_zero_of_isZero k hz] at hχ
  have he : -F.torsionClass hF ∈ X.effectiveClasses := by
    rw [← hc, M.torsionClass_eq_zero_of_isZero hM hz, neg_zero]
    exact X.effectiveClasses.zero_mem
  have hzero := F.isZero_of_neg_torsionClass_mem_effectiveClasses_of_lengthEulerChar_nonpos
    hF k hX he hχ.le
  exact hχ.ne (lengthEulerChar_eq_zero_of_isZero k hzero)

end AlgebraicGeometry.Scheme.Modules
