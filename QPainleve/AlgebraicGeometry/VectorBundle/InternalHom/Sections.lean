/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Sections
public import TauCeti.AlgebraicGeometry.Modules.Linear

/-!
# Linearity of the description of morphisms by sections of a pulled back internal Hom
-/

public noncomputable section

open CategoryTheory MonoidalClosed AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  (E : FiniteLocallyFreeSheaf Y) (f : X ⟶ Y) (F : Y.Modules)

/-- On a scheme over `R`, sections of the pulled back internal Hom correspond
`R`-linearly to morphisms between the pullbacks. Only the source must be a bundle. -/
def pullbackIhomSectionsLinearEquiv :
    Γ((Scheme.Modules.pullback f).obj ((ihom E.obj).obj F), ⊤) ≃ₗ[R]
      ((Scheme.Modules.pullback f).obj E.obj ⟶ (Scheme.Modules.pullback f).obj F) :=
  (cohomologyZeroBaseLinearEquiv R X _).symm ≪≫ₗ
    cohomologyBaseLinearEquivOfIso R ((pullbackIhomIso E f).app F) 0 ≪≫ₗ
    (homLinearEquivCohomologyZeroIhom R _ _).symm

@[simp]
theorem pullbackIhomSectionsLinearEquiv_symm_apply
    (φ : (Scheme.Modules.pullback f).obj E.obj ⟶ (Scheme.Modules.pullback f).obj F) :
    (pullbackIhomSectionsLinearEquiv R E f F).symm φ =
      (pullbackIhomSectionsEquiv E f F).symm φ := by
  simp only [pullbackIhomSectionsLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, cohomologyBaseLinearEquivOfIso_symm_apply,
    pullbackIhomSectionsEquiv_symm_apply, pullbackIhomHomEquiv_symm_apply]
  rw [cohomologyZeroBaseLinearEquiv_naturality, cohomologyZeroBaseLinearEquiv_apply,
    homLinearEquivCohomologyZeroIhom_apply]
  let G := Scheme.Modules.pullback f
  let p : (ihom (G.obj E.obj)).obj (G.obj F) ⟶ G.obj ((ihom E.obj).obj F) :=
    (pullbackIhomIso E f).inv.app F
  have h := unitHomEquivTop_comp ((ihom (G.obj E.obj)).obj (G.obj F))
    (curry' (C := X.Modules) φ) p
  exact (congrArg (p.app ⊤)
    (cohomologyZeroEquiv_homAddEquivCohomologyZeroIhom φ)).trans h.symm

@[simp]
theorem pullbackIhomSectionsLinearEquiv_apply
    (s : Γ((Scheme.Modules.pullback f).obj ((ihom E.obj).obj F), ⊤)) :
    pullbackIhomSectionsLinearEquiv R E f F s = pullbackIhomSectionsEquiv E f F s := by
  apply (pullbackIhomSectionsLinearEquiv R E f F).symm.injective
  rw [LinearEquiv.symm_apply_apply, pullbackIhomSectionsLinearEquiv_symm_apply,
    Equiv.symm_apply_apply]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
