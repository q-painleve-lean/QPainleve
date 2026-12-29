/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport
import QPainleve.AlgebraicGeometry.VectorBundle.Field
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Scheme.PureDimensional

/-!
# Detecting point sheaves by the divisor and Euler characteristic

Over a field, finite support and Euler characteristic one characterize graph
lines. Thus a torsion sheaf with zero divisor on a surface and Euler
characteristic one is a line on a rational point. No properness or algebraic
closure assumption is needed.
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace Order TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] (M : X.Modules)

private theorem eulerCharBelow_eq_finrank (h : M.stalkSupport.Finite) (n : ℕ) :
    eulerCharBelow k X M (n + 1) = Module.finrank k Γ(M, ⊤) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  exact M.eulerCharBelow_eq_finrank_globalSections_of_finite_support k
    (h.subset fun _ hx ↦ mem_stalkSupport.mpr hx) n

variable [M.IsQuasicoherent] [M.IsFiniteType]

/-- For coherent sheaves supported on finitely many points, nonpositive
Euler characteristic forces vanishing. -/
theorem isZero_of_finite_stalkSupport_of_eulerCharBelow_nonpos
    (h : M.stalkSupport.Finite) {n : ℕ} (hχ : eulerCharBelow k X M (n + 1) ≤ 0) : IsZero M := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have hfin : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite :=
    h.subset fun _ hx ↦ mem_stalkSupport.mpr hx
  have := M.moduleFinite_globalSections_of_finite_support k hfin
  have := M.isFlasque_of_finite_support hfin
  rw [eulerCharBelow_eq_finrank k M h] at hχ
  have : Subsingleton Γ(M, ⊤) :=
    (Module.finrank_eq_zero_iff_of_free k _).mp (by omega)
  exact M.isZero_of_subsingleton_globalSections_of_isFlasque

omit [M.IsQuasicoherent] [M.IsFiniteType] in
private theorem isInvertible_pushforward_iff (h : M.stalkSupport.Finite) (n : ℕ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _
      ((pushforward (X ↘ Spec (.of k))).obj M) ↔ eulerCharBelow k X M (n + 1) = 1 := by
  let f := X ↘ Spec (.of k)
  let : f.IsOver (Spec (.of k)) := ⟨by simp [f, specOverSpec_over]⟩
  let e := ((pushforward f).obj M).globalSectionsModuleSpecΓLinearEquiv.symm.trans
    (pushforwardGlobalSectionsBaseLinearEquiv k f M)
  rw [isInvertible_iff_finrank_eq_one, eulerCharBelow_eq_finrank k M h, e.finrank_eq]
  exact_mod_cast Iff.rfl

/-- Over a field a coherent sheaf is the direct image of a line on a
rational point exactly when it has finite support and Euler characteristic one. -/
theorem graphLineProperty_iff_finite_stalkSupport_and_eulerCharBelow_eq_one (n : ℕ) :
    (X ↘ Spec (.of k)).graphLineProperty (Core.mk M) ↔
      M.stalkSupport.Finite ∧ eulerCharBelow k X M (n + 1) = 1 := by
  let f := X ↘ Spec (.of k)
  let hM := fun U : X.affineOpens ↦ M.finite_sections_of_isAffineOpen _ U.property
  constructor
  · intro hg
    have := hg.isIso_support hM
    let i := (M.annihilator hM).subschemeι
    have : Finite (M.annihilator hM).subscheme := Finite.of_injective (i ≫ f)
      (asIso (i ≫ f)).hom.homeomorph.injective
    have h : M.stalkSupport.Finite := by
      rw [← M.range_subschemeι_annihilator hM]
      exact Set.finite_range _
    exact ⟨h, (isInvertible_pushforward_iff k M h n).mp hg.isInvertible_pushforward⟩
  · rintro ⟨h, hχ⟩
    have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
    have := M.isFinite_subschemeι_annihilator_comp hM f
      (h.subset fun _ hx ↦ mem_stalkSupport.mpr hx)
    exact (f.graphLineProperty_iff _).mpr ⟨inferInstance, hM, inferInstance,
      (isInvertible_pushforward_iff k M h n).mpr hχ⟩

variable [IrreducibleSpace X] [IsNoetherian X] (hX : topologicalKrullDim X = 2)
  (hM : genericPoint X ∉ M.stalkSupport)

include k hX in
/-- On an irreducible surface over a field, zero divisor is equivalent to finite
support. The dimension assumption rules out closed points of codimension one. -/
theorem torsionDivisor_eq_zero_iff_finite_stalkSupport :
    M.torsionDivisor hM = 0 ↔ M.stalkSupport.Finite := by
  constructor
  · apply M.finite_stalkSupport_of_torsionDivisor_eq_zero hM
    intro x
    exact WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim x).trans hX.le)
  · intro h
    have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
    have hc : IsClosed M.stalkSupport := by
      rw [stalkSupport_eq_fittingIdeal]
      exact Closeds.isClosed _
    have hs : M.stalkSupport ∩ closedPoints X = M.stalkSupport :=
      ((h.inter_of_left _).isClosed_of_subset_closedPoints
        Set.inter_subset_right).closure_eq.symm.trans
        (closure_inter_closedPoints hc)
    rw [torsionDivisor_eq_zero_iff]
    intro x hx
    have hdim := TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_of_isPureDimensional_of_isClosed k
      ((TauCeti.isPureDimensional_iff_topologicalKrullDim_eq (d := 2)).mpr hX)
      (x := x) (show x ∈ M.stalkSupport ∩ closedPoints X from hs.symm ▸ hx).2
    rw [ringKrullDim_stalk_eq_coheight] at hdim
    exact WithBot.coe_le_coe.mp hdim.ge

include hX in
/-- A coherent torsion sheaf on an irreducible surface over a field is a line
on a rational point exactly when its divisor is zero and its Euler characteristic is one. -/
theorem graphLineProperty_iff_torsionDivisor_eq_zero_and_eulerCharBelow_eq_one (n : ℕ) :
    (X ↘ Spec (.of k)).graphLineProperty (Core.mk M) ↔
      M.torsionDivisor hM = 0 ∧ eulerCharBelow k X M (n + 1) = 1 := by
  rw [graphLineProperty_iff_finite_stalkSupport_and_eulerCharBelow_eq_one,
    torsionDivisor_eq_zero_iff_finite_stalkSupport k M hX]

end AlgebraicGeometry.Scheme.Modules
