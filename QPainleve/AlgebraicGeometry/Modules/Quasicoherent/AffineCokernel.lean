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
    Epi f := by
  refine f.epi_of_forall_surjective_app (V := fun _ : Unit ↦ ⊤)
    (fun _ ↦ isAffineOpen_top (Spec R)) (by simp) fun _ y ↦ ?_
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).mp ‹Epi ((G).map f)›
    (N.moduleSpecΓAddEquiv.symm y)
  exact ⟨M.moduleSpecΓAddEquiv x,
    ((f.moduleSpecΓAddEquiv_naturality x).symm.trans (congrArg N.moduleSpecΓAddEquiv hx)).trans
      (N.moduleSpecΓAddEquiv.apply_symm_apply y)⟩

/-- Global sections on an affine scheme preserve the colimit of any small
diagram of quasi-coherent modules. -/
theorem preservesColimit_moduleSpecΓFunctor {J : Type*} [Category* J] [EssentiallySmall.{u} J]
    {K : J ⥤ (Spec R).Modules} (hK : ∀ j, (K.obj j).IsQuasicoherent) :
    PreservesColimit K (moduleSpecΓFunctor (R := R)) := by
  let e := (equivSmallModel.{u} J).symm
  have : PreservesColimit (e.functor ⋙ K) (sectionsFunctor (⊤ : (Spec R).Opens)) :=
    preservesColimit_sectionsFunctor (fun j ↦ hK (e.functor.obj j)) (isAffineOpen_top (Spec R))
  have : PreservesColimit (e.functor ⋙ K)
      (moduleSpecΓFunctor (R := R) ⋙ forget₂ (ModuleCat R) AddCommGrpCat) :=
    preservesColimit_of_natIso (e.functor ⋙ K) (moduleSpecΓFunctorCompForget₂Iso R).symm
  have : PreservesColimit (e.functor ⋙ K) (moduleSpecΓFunctor (R := R)) :=
    preservesColimit_of_reflects_of_preserves (moduleSpecΓFunctor (R := R))
      (forget₂ (ModuleCat R) AddCommGrpCat)
  exact ⟨fun hc ↦ ⟨IsColimit.ofWhiskerEquivalence e
    (isColimitOfPreserves (moduleSpecΓFunctor (R := R)) (hc.whiskerEquivalence e))⟩⟩

/-- Global sections preserve the cokernel of any morphism of
quasi-coherent modules on an affine scheme. -/
theorem preservesCokernel_moduleSpecΓFunctor [M.IsQuasicoherent] [N.IsQuasicoherent] :
    PreservesColimit (parallelPair f 0) G :=
  preservesColimit_moduleSpecΓFunctor (by rintro (_ | _) <;> dsimp <;> infer_instance)

end AlgebraicGeometry.Scheme.Modules
