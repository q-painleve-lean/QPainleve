/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Normalization
public import QPainleve.Geometry.Toric.Fan.Boundary.Prime

/-!
# Numbered ray primes of ordered toric blowups

The generic point of a numbered component of the reduced toric boundary gives the
corresponding ray prime of the strict boundary in the ordered internal blowup.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory QPainleve.BlowupTower TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [h₀ : Nonempty Φ.cones]

local notation "D" => Scheme.IdealSheafData.subscheme (Fan.toricBoundaryIdeal k Φ h₀)
local notation "model[" b "," s "," c "]" => internalBlowupModel b s c
local notation "ν" => Scheme.IdealSheafData.blowupToBase (Scheme.singularLocus k D)

variable [PrestableFamily ((Φ.toricBoundaryIdeal k h₀).subscheme ↘ Spec (.of k))] {r : ℕ}

/-- The strict boundary prime indexed by a ray is the image of the generic point
of the corresponding normalization component. -/
theorem internalBlowupModelBoundaryPrime_val (hΦ : Φ.IsRegular) (b : Module.Basis (Fin 2) ℤ N)
    (s : Fin r → Φ.Ray) (c : Fin r → kˣ) (ρ : Φ.Ray) :
    (internalBlowupModelBoundaryPrimeEquiv hΦ b s c ρ).val =
      model[b,s,c].2.boundaryι
        (ν (genericPoints.ofComponent (Φ.boundaryNormalizationComponentEquiv k hΦ ρ))) := by
  let v := Φ.boundaryNormalizationComponentEquiv k hΦ ρ
  let jD := model[b,s,c].2.boundaryι
  have hray := Φ.range_boundaryNormalizationComponentEquiv k hΦ ρ
  have hr : Set.range (((D).blowupComponent (K := k) v).ι ≫ ν ≫ jD) =
      Set.range (ρ.boundaryComponentι k hΦ ≫ jD) := by
    simpa only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.image_comp] using
      congrArg (fun Z ↦ jD '' Z) hray
  rw [(D).range_blowupComponent_comp (k := k) v jD jD.isClosedMap,
    range_rayComponent_internalBlowupModelBoundaryPrimeEquiv] at hr
  exact isGenericPoint_closure.eq (hr ▸ isGenericPoint_closure)

end TauCeti.Toric.Fan


namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [h₀ : Nonempty Φ.cones]

local notation "D" => Scheme.IdealSheafData.subscheme (Fan.boundaryIdeal Φ h₀)
local notation "ν" => Scheme.IdealSheafData.blowupToBase (Scheme.singularLocus ℂ D)
local notation "e" => Fan.boundarySubschemeComplexIso Φ h₀

variable [PrestableFamily ((Φ.boundaryIdeal h₀).subscheme ↘ Spec (.of ℂ))] {r : ℕ}

/-- The strict prime on the comparison model is the image of the generic point
of the corresponding transported normalization component. -/
theorem internalBlowupBoundaryPrime_val (hΦ : Φ.IsRegular) (b : Module.Basis (Fin 2) ℤ N)
    (s : Fin r → Φ.Ray) (c : Fin r → ℂˣ) (ρ : Φ.Ray) :
    (internalBlowupBoundaryPrimeEquiv hΦ b s c ρ).val =
      (internalBlowupTower b s c).2.boundaryι
        (ν (genericPoints.ofComponent (Φ.boundaryNormalizationComponentEquivOfIso ℂ hΦ e ρ))) := by
  let v := Φ.boundaryNormalizationComponentEquivOfIso ℂ hΦ e ρ
  let jD := (internalBlowupTower b s c).2.boundaryι
  let r := Φ.rayDivisorSubschemeComplexIso hΦ ρ
  have hray := Φ.image_boundaryNormalizationComponentEquivOfIso ℂ hΦ e ρ
  have hr : Set.range (((D).blowupComponent (K := ℂ) v).ι ≫ ν ≫ jD) =
      Set.range ((r.inv ≫ ρ.boundaryComponentι ℂ hΦ ≫ (e).hom) ≫ jD) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Hom.comp_base,
      TopCat.coe_comp, Set.image_comp, Scheme.Opens.range_ι,
      Scheme.coe_blowupComponent, hray]
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.mpr r.inv.surjective, Set.image_univ]
  rw [(D).range_blowupComponent_comp (k := ℂ) v jD jD.isClosedMap] at hr
  simp only [Category.assoc] at hr
  rw [range_rayComponent_internalBlowupBoundaryPrimeEquiv hΦ b s c ρ] at hr
  exact isGenericPoint_closure.eq (hr ▸ isGenericPoint_closure)

end TauCeti.Toric.Fan
