/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Picard group injectivity via the projection formula
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

namespace LineBundleClass

/-- If the structure sheaf has direct image isomorphic to the structure
sheaf, pullback detects equality of line bundle classes. -/
theorem pullback_injective_of_pushforward_unit (f : Y ⟶ X)
    (e : (Scheme.Modules.pushforward f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules) :
    Function.Injective (pullback f) := by
  have he (L : InvertibleSheaf X) : L.obj ≅
      (Scheme.Modules.pushforward f).obj ((InvertibleSheaf.pullback f).obj L).obj :=
    (λ_ L.obj).symm ≪≫ (e.symm ▷ᵢ L.obj) ≪≫
      f.pushforwardTensorPullbackIso _ ((InvertibleSheaf.toFiniteLocallyFree X).obj L) ≪≫
      (Scheme.Modules.pushforward f).mapIso (λ_ _)
  intro a b hab
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨M, rfl⟩ := mk_surjective b
  rw [pullback_mk, pullback_mk, mk_eq_mk_iff] at hab
  obtain ⟨i⟩ := hab
  exact mk_eq_mk_iff.mpr ⟨he L ≪≫ (Scheme.Modules.pushforward f).mapIso i ≪≫ (he M).symm⟩

end LineBundleClass

end TauCeti.AlgebraicGeometry
