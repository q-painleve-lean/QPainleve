/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # Generation of a tensor product after pullback -/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Hom

open AlgebraicGeometry.Scheme.Modules

/-- Generation of a tensor product by global sections persists for the
tensor product of the pullbacks along an arbitrary morphism. -/
theorem nonempty_generatingSections_pullback_tensor {X Y : Scheme.{u}} (g : Y ⟶ X)
    {M L : X.Modules} (σ : (M ⊗ L : X.Modules).GeneratingSections) :
    Nonempty (((pullback g).obj M ⊗ (pullback g).obj L : Y.Modules).GeneratingSections) := by
  let G : SheafOfModules X.ringCatSheaf ⥤ SheafOfModules Y.ringCatSheaf := pullback g
  have : Limits.PreservesColimitsOfSize.{u, u} G :=
    (pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
  exact ⟨σ.mapIso G (pullbackObjUnitIso g).symm (Functor.Monoidal.μIso (pullback g) M L).symm⟩

end AlgebraicGeometry.Scheme.Hom
