/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-! # Fibre ranks of a quasi-coherent module on affine charts -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]

/-- Fibral ranks on affine opens agree at corresponding points under
any change of base for finite flat modules. -/
theorem rankAtStalk_pullback_sections (g : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)
    [Module.Flat Γ(X, U) Γ(M, U)] [Module.Finite Γ(X, U) Γ(M, U)]
    {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) (y : V) :
    Module.rankAtStalk Γ((pullback g).obj M, V) (hV.primeIdealOf y) =
      Module.rankAtStalk Γ(M, U) (hU.primeIdealOf ⟨g y, hVU y.property⟩) := by
  let := (g.appLE U V hVU).hom.toAlgebra
  let := Module.compHom Γ((pullback g).obj M, V) (g.appLE U V hVU).hom
  let := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ((pullback g).obj M, V)
  have h := g.isBaseChange_pullbackSectionsLE_appLE M hU hV hVU
  rw [Module.rankAtStalk_isBaseChange h, RingHom.algebraMap_toAlgebra,
    IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU y.property]

/-- A rank computation after a single pullback through the point of
interest determines the stalk rank on the original chart. -/
theorem rankAtStalk_sections_of_isVectorBundleOfRank_pullback {r : ℕ}
    (g : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U) [Module.Flat Γ(X, U) Γ(M, U)]
    [Module.Finite Γ(X, U) Γ(M, U)] (p : PrimeSpectrum Γ(X, U))
    (y : Y) (hy : g y = hU.fromSpec p)
    (h : isVectorBundleOfRank Y r ((pullback g).obj M)) :
    Module.rankAtStalk Γ(M, U) p = r := by
  obtain ⟨hfree, hrank⟩ := isVectorBundleOfRank_iff.mp h
  let E : FiniteLocallyFreeSheaf Y := ⟨(pullback g).obj M, hfree⟩
  have hym : g y ∈ U := hy.symm ▸ hU.fromSpec_mem p
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ U) hym
  have hr := M.rankAtStalk_pullback_sections g hU hV hVU ⟨y, hyV⟩
  have he : hU.primeIdealOf ⟨g y, hVU hyV⟩ = p := by
    exact (congrArg hU.primeIdealOf (Subtype.ext hy)).trans
      (hU.primeIdealOf_fromSpec p (hU.fromSpec_mem p))
  rw [he, E.rankAtStalk_sections_primeIdealOf, (E.isConstantRank_iff r).mp hrank] at hr
  exact hr.symm

end AlgebraicGeometry.Scheme.Modules
