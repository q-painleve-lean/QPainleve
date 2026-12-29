/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images

/-! # Affine pushforward on the homology of quasi-coherent complexes -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- Affine pushforward preserves the cokernel computed in all modules
of a map between quasi-coherent sheaves. -/
theorem preservesCokernel_pushforward_of_isAffineHom {M N : X.Modules}
    (φ : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    PreservesColimit (parallelPair φ 0) (pushforward f) := by
  let G := pushforward f
  have h := f.shortExact_pushforward_of_isAffineHom
    (ShortComplex.shortExact_image_ι_cokernel_π φ)
  have := h.epi_g
  have := f.epi_pushforward_map_of_isAffineHom (factorThruImage φ)
  have hcok : IsColimit ((CokernelCofork.ofπ (cokernel.π φ)
      (cokernel.condition φ)).map G) :=
    isCokernelEpiComp h.exact.gIsCokernel (G.map (factorThruImage φ)) (by
      change G.map φ = G.map _ ≫ G.map _
      rw [← G.map_comp, image.fac])
  exact preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel φ)
    ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm hcok)

/-- The three terms can be arbitrary quasi-coherent sheaves. -/
theorem preservesLeftHomologyOf_pushforward_of_isAffineHom (S : ShortComplex X.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    (pushforward f).PreservesLeftHomologyOf S := by
  have : S.cycles.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso S.cyclesIsoKernel.symm inferInstance
  have : S.leftHomologyData.IsPreservedBy (pushforward f) :=
    { g := inferInstance
      f' := f.preservesCokernel_pushforward_of_isAffineHom S.toCycles }
  exact Functor.PreservesLeftHomologyOf.mk' _ S.leftHomologyData

end AlgebraicGeometry.Scheme.Hom
