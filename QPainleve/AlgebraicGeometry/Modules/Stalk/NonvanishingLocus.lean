/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-! # Invertibility on stalks and nonvanishing of sections -/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

/-- A section of a line bundle trivializes its stalk precisely on its nonvanishing locus. -/
theorem isIso_linearStalkFunctor_map_iff_mem_nonvanishingLocus (s : 𝟙_ X.Modules ⟶ M) (x : X) :
    IsIso ((linearStalkFunctor x).map s) ↔ x ∈ M.nonvanishingLocus (M.unitHomEquivTop s) := by
  let := stalkModule (SheafOfModules.unit X.ringCatSheaf : X.Modules) x
  let g := M.presheaf.germ ⊤ x trivial (M.unitHomEquivTop s)
  have he : s.stalkₗ x ∘ unitStalkLinearEquiv x =
      ⇑(LinearMap.toSpanSingleton (X.presheaf.stalk x) _ g) := by
    have hg : s.stalkₗ x (unitStalkLinearEquiv x 1) = g := by
      erw [← map_one (X.presheaf.germ ⊤ x trivial).hom, unitStalkLinearEquiv_germ, Hom.stalkₗ_germ]
      exact congrArg (M.presheaf.germ ⊤ x trivial) (M.unitHomEquivTop_apply s).symm
    funext a
    change s.stalkₗ x (unitStalkLinearEquiv x a) = a • g
    rw [← hg, ← _root_.map_smul, ← _root_.map_smul, smul_eq_mul, mul_one]
  rw [ConcreteCategory.isIso_iff_bijective,
    mem_nonvanishingLocus_iff_of_mem (show x ∈ ⊤ from trivial)]
  change Function.Bijective ((linearStalkFunctor x).map s).hom ↔
    Submodule.span (X.presheaf.stalk x) {g} = ⊤
  erw [linearStalkFunctor_map_hom, ← (unitStalkLinearEquiv x).bijective.of_comp_iff _, he]
  exact ⟨fun h ↦ (Submodule.span_singleton_eq_top_iff _ _).mpr h.2,
    bijective_toSpanSingleton_of_span_eq_top M x⟩

end AlgebraicGeometry.Scheme.Modules
