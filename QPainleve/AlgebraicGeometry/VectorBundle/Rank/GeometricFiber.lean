/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.ResidueField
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

/-- A fixed rank after every geometric pullback computes the rank at
every prime of an affine chart. -/
theorem rankAtStalk_sections_of_geometric {r : ℕ}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ X),
      ∃ E : FiniteLocallyFreeSheaf.FixedRank (Spec (.of K)) r,
        Nonempty (E.obj.obj ≅ (pullback g).obj M))
    {U : X.Opens} (hU : IsAffineOpen U) [Module.Flat Γ(X, U) Γ(M, U)]
    [Module.Finite Γ(X, U) Γ(M, U)] (p : PrimeSpectrum Γ(X, U)) :
    Module.rankAtStalk Γ(M, U) p = r := by
  let x := hU.fromSpec p
  let g := X.fromSpecAlgebraicClosure x
  obtain ⟨E, ⟨e⟩⟩ := h _ g
  have htop : ⊤ ≤ g ⁻¹ᵁ U := fun y _ ↦ by
    rw [Hom.mem_preimage, Scheme.fromSpecAlgebraicClosure_apply]
    exact hU.fromSpec_mem p
  obtain ⟨y, hy⟩ : x ∈ Set.range g := by rw [X.range_fromSpecAlgebraicClosure]; rfl
  have hr := M.rankAtStalk_pullback_sections g hU (isAffineOpen_top _) htop ⟨y, trivial⟩
  have he : hU.primeIdealOf ⟨g y, htop (show y ∈ ⊤ from trivial)⟩ = p := by
    exact (congrArg hU.primeIdealOf (Subtype.ext hy)).trans
      (hU.primeIdealOf_fromSpec p (hU.fromSpec_mem p))
  rw [he, ← Module.rankAtStalk_eq_of_equiv (sectionsLinearEquiv e ⊤),
    E.obj.rankAtStalk_sections_primeIdealOf, E.rank_apply] at hr
  exact hr.symm

end AlgebraicGeometry.Scheme.Modules
