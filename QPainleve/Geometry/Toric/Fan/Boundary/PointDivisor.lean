/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.PointDivisor
public import QPainleve.Geometry.Toric.Fan.Boundary.InternalCenter
public import QPainleve.Geometry.Toric.Fan.Boundary.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import QPainleve.AlgebraicGeometry.CartierDivisor.Pullback
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.AlgebraicGeometry.IntersectionNumber.ClosedPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Binomial point divisors on toric boundary components

In the projective coordinate on a proper ray divisor, the restricted ideal of a
binomial center with parameter `c` is cut out by `X₀ + c⁻¹ X₁`. This identifies the
ideal entering the boundary period calculation with the section whose values can
be compared at the two toric nodes.

See [Gross, Hacking and Keel, *Moduli of surfaces with an anti-canonical cycle*,
Proposition 2.9](https://arxiv.org/html/1211.6367v5#S2).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]

section

variable (hΦ : Φ.IsRegular) (ρ : Φ.Ray)
  (hdim : Module.finrank ℤ N = 2) {m : N →+ ℤ}
  (hm : m ρ.primitiveGenerator = 0) (hprim : Function.Surjective m)
  [IsProper ((Φ.rayDivisorIdeal k hΦ ρ).subscheme ↘ Spec (.of k))]

/-- Restrict the binomial center ideal on the full toric boundary to its own ray.
It is the zero ideal of the pullback of the section `X₀ + c⁻¹ X₁` of `𝒪(1)`. -/
theorem Ray.comap_ker_binomialCenterOnBoundary_eq_zeroIdeal (c : kˣ) :
    let e := ρ.boundaryIsoProjectiveLine k hΦ hdim hm hprim
    let L := Proj.symmetricAlgebraTwistingBundle k (Fin 2 → k) 1
    (ρ.binomialCenterOnBoundary hdim hm hprim c).ker.comap (ρ.boundaryComponentι k hΦ) =
      ((InvertibleSheaf.pullback e.hom).obj L).zeroIdeal
        (e.hom.pullbackSections L.obj ⊤ (projectiveLine.binomialSection k (↑c⁻¹ : k))) := by
  dsimp only
  let p := ρ.binomialCenterOnComponent k hΦ hdim hm hprim c
  let e := ρ.boundaryIsoProjectiveLine k hΦ hdim hm hprim
  have hp : p ≫ e.hom = projectiveLine.polynomialPoint k (RingHom.id k) 0 (-(c : k)) := by
    have h :=
      projectiveLine.polynomialPoint_rev (RingHom.id k) 1 ((-1 : kˣ) * c⁻¹)
    rw [ρ.binomialCenterOnComponent_comp_boundaryIsoProjectiveLine k hΦ hdim hm hprim c]
    simpa using h
  rw [← ρ.binomialCenterOnComponent_boundaryComponentι k hΦ hdim hm hprim c,
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion,
    InvertibleSheaf.zeroIdeal_pullbackSections, projectiveLine.zeroIdeal_binomialSection k c⁻¹]
  simp only [inv_inv]
  rw [← hp, Scheme.Hom.comap_ker_comp_of_isClosedImmersion]

end

local notation "C" => Scheme.IdealSheafData.subscheme (Φ.toricBoundaryIdeal k inferInstance)

/-- The internal center ideal has degree `-1` on its own ray divisor and degree
`0` on every other ray divisor. -/
theorem Ray.eulerDegree_pullback_internalCenter (ρ : Φ.Ray)
    [PrestableFamily (C ↘ Spec (.of k))] (hΦ : Φ.IsRegular)
    (b : Module.Basis (Fin 2) ℤ N) (τ : Φ.Ray) (c : kˣ) :
    eulerDegree k (pullback (τ.boundaryComponentι k hΦ)
      (LineBundleClass.mk (ρ.internalCenter b c).property.toInvertibleSheaf)) =
      if ρ = τ then -1 else 0 := by
  classical
  have hdim : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let : IsProper ((Φ.rayDivisorIdeal k hΦ τ).subscheme ↘ Spec (.of k)) := by
    rw [← CategoryTheory.comp_over (τ.boundaryComponentι k hΦ) (Spec (.of k))]
    infer_instance
  have := τ.isCurveOver_boundaryComponent k hΦ hdim (b.detDualEquiv_self _)
    (τ.surjective_detCharacter b)
  by_cases h : ρ = τ
  · subst τ
    rw [ite_eq_left rfl]
    let t := ρ.binomialCenterOnComponent k hΦ hdim (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c
    let x := t (IsLocalRing.closedPoint k)
    have hcomp := ρ.binomialCenterOnComponent_boundaryComponentι k hΦ hdim
      (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c
    have ht : t ≫ ((Φ.rayDivisorIdeal k hΦ ρ).subscheme ↘ Spec (.of k)) = 𝟙 _ := by
      change t ≫ (Φ.rayDivisorIdeal k hΦ ρ).subschemeι ≫ Φ.finiteFanSchemeToSpec k = _
      rw [← ρ.boundaryComponentι_subschemeι k hΦ, ← Category.assoc, ← Category.assoc, hcomp,
        ρ.binomialCenterOnBoundary_comp_subschemeι hdim (b.detDualEquiv_self _)
          (ρ.surjective_detCharacter b) c]
      exact ρ.binomialCenter_comp_structureMap hdim (b.detDualEquiv_self _)
        (ρ.surjective_detCharacter b) c
    have heq : (ρ.internalCenter b c).val.comap (ρ.boundaryComponentι k hΦ) =
        ((Φ.rayDivisorIdeal k hΦ ρ).subscheme.fromSpecResidueField x).ker := by
      rw [Ray.internalCenter_val, ← hcomp, Scheme.Hom.comap_ker_comp_of_isClosedImmersion]
      exact t.ker_eq_ker_fromSpecResidueField
    have hI := ρ.isEffectiveCartier_comap_internalCenter b c hΦ ρ
    rw [(ρ.internalCenter b c).property.pullback_mk_toInvertibleSheaf hI,
      mk_toInvertibleSheaf_congr hI (heq ▸ hI) heq,
      eulerDegree_mk_ker_fromSpecResidueField (isClosed_singleton_of_section ht),
      residueDegree_eq_one_of_section ht (IsLocalRing.closedPoint k), Nat.cast_one]
  · have htop : (ρ.internalCenter b c).val.comap (τ.boundaryComponentι k hΦ) = ⊤ := by
      rw [Ray.internalCenter_val]
      exact ρ.comap_ker_binomialCenterOnBoundary_eq_top_of_ne k hΦ hdim
        (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c τ h
    rw [ite_eq_right h,
      (ρ.internalCenter b c).property.pullback_mk_toInvertibleSheaf_eq_one_of_comap_eq_top htop,
      eulerDegree_one]

end TauCeti.Toric.Fan
