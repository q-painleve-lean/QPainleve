/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Cluster.Word.Chart
public import QPainleve.Geometry.Toric.Fan.Boundary.Transport
public import QPainleve.Geometry.Toric.Fan.Evaluation.ToricIso

/-!
# X evaluation along resolved toric isomorphisms

A specified change between regular toric projections can act by a lattice
equivalence followed by a torus translation. When the ordered presentations
carry the corresponding rays and binomial centers, the independent X map is
the typed relabeling, with the translation absorbed by the center parameters.
The comparison is on the common resolving surface and works for fixed-center
evaluations with nondense image in the X torus.
-/

public section

open AlgebraicGeometry CategoryTheory Module Multiplicative
open QPainleve.Cluster TauCeti.LaurentRing

local notation "translation[" F "," χ "]" =>
  (CategoryTheory.Iso.symm (TauCeti.Toric.Fan.finiteFanSchemeComplexIso F) ≪≫
    TauCeti.Toric.Fan.torusTranslationIso ℂ F χ ≪≫
    TauCeti.Toric.Fan.finiteFanSchemeComplexIso F)

local notation "boundaryTranslationAt[" F "," χ "]" =>
  (CategoryTheory.Iso.symm (TauCeti.Toric.Fan.boundarySubschemeComplexIso F inferInstance) ≪≫
    TauCeti.Toric.Fan.boundaryTranslation (Φ := F) ℂ χ ≪≫
    TauCeti.Toric.Fan.boundarySubschemeComplexIso F inferInstance)

namespace TauCeti.Toric.FanEquiv

open Fan Scheme.RationalMap Scheme.IdealSheafData

variable {N N' V V' : Type} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'}
  [hΦ₀ : Nonempty Φ.cones] [hΨ₀ : Nonempty Ψ.cones]
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "dΦ" => Φ.boundarySubschemeComplexIso hΦ₀
local notation "dΨ" => Ψ.boundarySubschemeComplexIso hΨ₀
local notation "eΦ" => Fan.finiteFanSchemeComplexIso Φ
local notation "eΨ" => Fan.finiteFanSchemeComplexIso Ψ
local notation "center[" E "," b "," r "," a "]" =>
  Subtype.val (comapEffectiveCartier (Iso.inv E) (Ray.internalCenter b r a))

/-- For a resolved toric isomorphism with a translation, matching the center
rays and the binomial center ideals gives the exchange matrix of the
typed relabeling and its fixed-center X evaluation on the original resolving
surface. The permutation reads target labels in the source ordering. -/
theorem comp_xEvaluation_of_resolved_toric_iso (e : FanEquiv Φ Ψ)
    (b : Basis (Fin 2) ℤ N) (b' : Basis (Fin 2) ℤ N')
    (s : ι → Φ.Ray) (t : ι → Ψ.Ray) (σ : Equiv.Perm ι)
    (c d : Multiplicative (ι → ℤ) →* ℂˣ)
    (χ : Multiplicative (N' →+ ℤ) →* ℂˣ)
    (hray : ∀ j, e.rayEquiv (s (σ j)) = t j)
    (hdet : ∀ x y, b'.detDualEquiv (e.latticeEquiv x) (e.latticeEquiv y) = b.detDualEquiv x y)
    (hc : ∀ j, (center[dΨ,b',t j,d (ofAdd (Pi.single j 1))]).comap
      ((Iso.symm dΦ ≪≫ e.boundaryIso ℂ hΦ₀ hΨ₀ ≪≫ dΨ).hom ≫ (boundaryTranslationAt[Ψ,χ]).hom) =
        center[dΦ,b,s (σ j),c (ofAdd (Pi.single (σ j) 1))])
    {Z : Scheme} [IsIntegral Z]
    (p : Z ⟶ Φ.algebraicRealization) [IsDominant p]
    (q : Z ⟶ Ψ.algebraicRealization)
    (hpq : p.toRationalMap.comp
      (e.toFanHom.algebraicMap ≫ (translation[Ψ,χ]).hom).toRationalMap = q.toRationalMap)
    (B : SkewExchangeMatrix ι)
    (hB : B.matrix = chargeExchangeMatrix b.detDualEquiv.toLinearMap (rayChargeMap s)) :
    letI : q.toRationalMap.IsDominant := hpq ▸ inferInstance
    let w := ((Generator.permute σ).toStep B).toPath
    let a := (p ≫ Iso.inv eΦ).toRationalMap.comp (Φ.xEvaluation b s c)
    ((Generator.permute σ).target B).matrix =
      chargeExchangeMatrix b'.detDualEquiv.toLinearMap (rayChargeMap t) ∧
    ∃ hdom : a.fromFunctionField (IsLocalRing.closedPoint Z.functionField) ∈
        (w.xRationalMap ℂ).domain,
      a.compOfDefined (w.xRationalMap ℂ) hdom =
        q.toRationalMap.comp ((Iso.inv eΨ).toRationalMap.comp (Ψ.xEvaluation b' t d)) := by
  intro w a
  refine ⟨?_, ?_⟩
  · ext j k
    simp only [Generator.target_permute, SkewExchangeMatrix.reindex_matrix, Equiv.symm_symm,
      Matrix.submatrix_apply, hB, chargeExchangeMatrix_apply, rayChargeMap_single,
      ← hray j, ← hray k, primitiveGenerator_rayEquiv]
    exact (hdet _ _).symm
  let ρ := Spec.map (CommRingCat.ofHom (rename (R := ℂ) σ).toRingHom)
  have hw : w.xRationalMap ℂ = ρ.toRationalMap := Quiver.Path.xRationalMap_permute ℂ B σ
  obtain ⟨hdom, heval⟩ := a.compOfDefined_toRationalMap ρ
  refine ⟨hw.symm ▸ hdom, ?_⟩
  simp only [hw, heval, a, ← comp_compHom]
  have hparam (j : ι) :
      d (ofAdd (Pi.single j 1)) *
        χ (ofAdd (b'.detDualEquiv (t j).primitiveGenerator).toAddMonoidHom) =
        c (ofAdd (Pi.single (σ j) 1)) := by
    have hj := hc j
    rw [← hray j] at hj ⊢
    exact (e.comap_internalCenter_toricIso_eq_iff b b' hdet (s (σ j)) χ _ _).mp hj
  rw [← e.comp_xEvaluation_of_toric_iso ℂ b b' s t σ c d χ hray hdet hparam]
  have hcomparison : Iso.inv eΦ ≫ e.toFanHom.finiteFanSchemeHom ℂ ≫
      (Ψ.torusTranslationIso ℂ χ).hom =
      e.toFanHom.algebraicMap ≫ (translation[Ψ,χ]).hom ≫ Iso.inv eΨ := by
    simp only [← Category.assoc (Iso.inv eΦ),
      e.toFanHom.finiteFanSchemeComplexIso_inv_comp_finiteFanSchemeHom,
      Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hq := congrArg (fun f ↦ f.compHom (Iso.inv eΨ)) hpq
  simp only [comp_toRationalMap, Scheme.Hom.toRationalMap_compHom, Category.assoc] at hq
  simp only [← comp_assoc, comp_toRationalMap, Scheme.Hom.toRationalMap_compHom,
    Category.assoc, hcomparison, hq]

end TauCeti.Toric.FanEquiv
