/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections

/-! # Epimorphisms and colimits on an affine scheme -/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} {M N : (Spec R).Modules} (f : M ⟶ N)
local notation "G" => moduleSpecΓFunctor (R := R)

/-- If the target is quasi-coherent then surjectivity on global
sections implies epimorphy, with no restriction on the source. -/
theorem epi_of_epi_moduleSpecΓFunctor_map [N.IsQuasicoherent] [Epi ((G).map f)] :
    Epi f :=
  f.epi_of_forall_surjective_app (V := fun _ : Unit ↦ ⊤)
    (fun _ ↦ isAffineOpen_top (Spec R)) (by simp)
    fun _ ↦ (ModuleCat.epi_iff_surjective ((G).map f)).mp ‹Epi ((G).map f)›

/-- Global sections on an affine scheme preserve the colimit of any small
diagram of quasi-coherent modules. -/
theorem preservesColimit_moduleSpecΓFunctor {J : Type*} [Category* J] [EssentiallySmall.{u} J]
    {K : J ⥤ (Spec R).Modules} (hK : ∀ j, (K.obj j).IsQuasicoherent) :
    PreservesColimit K (moduleSpecΓFunctor (R := R)) := by
  have : PreservesColimit K (sectionsFunctor (⊤ : (Spec R).Opens)) :=
    preservesColimit_sectionsFunctor hK (isAffineOpen_top (Spec R))
  let e : sectionsFunctor (⊤ : (Spec R).Opens) ⋙
      ModuleCat.restrictScalars (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.toRingHom ≅
      moduleSpecΓFunctor (R := R) :=
    NatIso.ofComponents (fun M ↦
      (M.moduleSpecΓAddEquiv.symm.toLinearEquiv fun r x ↦
        M.moduleSpecΓAddEquiv_symm_smul r x).toModuleIso)
      fun ψ ↦ by ext x; exact ψ.moduleSpecΓAddEquiv_symm_naturality x
  exact preservesColimit_of_natIso K e

/-- Global sections preserve the cokernel of any morphism of
quasi-coherent modules on an affine scheme. -/
theorem preservesCokernel_moduleSpecΓFunctor [M.IsQuasicoherent] [N.IsQuasicoherent] :
    PreservesColimit (parallelPair f 0) G :=
  preservesColimit_moduleSpecΓFunctor (by rintro (_ | _) <;> dsimp <;> infer_instance)

end AlgebraicGeometry.Scheme.Modules
