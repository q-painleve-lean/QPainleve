/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Colimit
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images

/-! # Affine pushforward on the homology of quasi-coherent complexes -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- The three terms can be arbitrary quasi-coherent sheaves. -/
theorem preservesLeftHomologyOf_pushforward_of_isAffineHom (S : ShortComplex X.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    (pushforward f).PreservesLeftHomologyOf S := by
  have : S.cycles.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso S.cyclesIsoKernel.symm inferInstance
  have : S.leftHomologyData.IsPreservedBy (pushforward f) :=
    { g := inferInstance
      f' := f.preservesColimit_pushforward_of_isAffineHom (K := parallelPair S.toCycles 0)
        (by
          rintro (_ | _)
          · exact inferInstanceAs S.X₁.IsQuasicoherent
          · exact inferInstanceAs S.cycles.IsQuasicoherent) }
  exact Functor.PreservesLeftHomologyOf.mk' _ S.leftHomologyData

end AlgebraicGeometry.Scheme.Hom
