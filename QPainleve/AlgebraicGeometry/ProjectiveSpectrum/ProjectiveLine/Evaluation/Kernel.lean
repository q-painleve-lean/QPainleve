/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Evaluation.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Splitting.Acyclic

/-!
# The kernel of evaluation over a projective-line fiber

When direct image commutes with the change of base, evaluation induces
an isomorphism on sections of the fiber. Its kernel is therefore acyclic.
-/

public section

open CategoryTheory.Limits (kernel)
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

open TauCeti.AlgebraicGeometry.projectiveLine

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "P" => projectiveLine k
local notation "𝒪(" d ")" => Proj.twistingSheaf 𝒜 d

local notation "π" => (P ↘ Spec (CommRingCat.of k))

variable {X S : Scheme.{u}} (f : X ⟶ S)
    {i : projectiveLine k ⟶ X} {q : Spec (.of k) ⟶ S}
    (w : CommSq i (projectiveLine k ↘ Spec (.of k)) f q)

include w in
/-- On a projective line mapping to a fiber, the pullback of a surjective
evaluation has kernel a sum of copies of `𝒪(-1)` if direct image commutes
with this square and the bundle of sections is locally free after pullback. -/
theorem exists_iso_pullback_kernel_counit_tensor_one_free
    (E : FiniteLocallyFreeSheaf X)
    (hV : isFiniteLocallyFree (Spec (.of k)) ((pushforward f ⋙ pullback q).obj E.obj))
    (hb : IsIso ((pushforwardBaseChange w).app E.obj))
    (he : Epi ((pullbackPushforwardAdjunction f).counit.app E.obj)) :
    ∃ n : ℕ, Nonempty ((pullback i).obj (kernel
      ((pullbackPushforwardAdjunction f).counit.app E.obj)) ⊗ 𝒪(1) ≅
        SheafOfModules.free (ULift.{u} (Fin n))) := by
  let V : FiniteLocallyFreeSheaf (Spec (.of k)) := ⟨_, hV⟩
  let ε := (pullbackPushforwardAdjunction f).counit.app E.obj
  have hs := shortExact_map_pullback_of_isFiniteLocallyFree_X₃ i
    (TauCeti.kernelSequence_shortExact ε) E.property
  let a := (pullbackCompIsoOfCommSq w).app ((pushforward f).obj E.obj)
  have h₂ := (isFiniteLocallyFree P).prop_of_iso a.symm (isFiniteLocallyFree_pullback π hV)
  have h₁ := hs.isFiniteLocallyFree_X₁ h₂ (isFiniteLocallyFree_pullback i E.property)
  obtain ⟨r, hr⟩ := V.exists_isConstantRank
  obtain ⟨b⟩ := FiniteLocallyFreeSheaf.nonempty_iso_free_of_finite_maximalSpectrum V
    ((FiniteLocallyFreeSheaf.isConstantRank_iff V r).mp hr)
  have c : V.obj ≅ (FiniteLocallyFreeSheaf.free (Spec (.of k)) (ULift.{u} (Fin r))).obj :=
    (isFiniteLocallyFree (Spec (.of k))).ι.mapIso b
  rw [FiniteLocallyFreeSheaf.free_obj] at c
  refine hs.exists_iso_tensor_one_free_of_bijective_app_top h₁
    (a ≪≫ (pullback π).mapIso c ≪≫
      SheafOfModules.pullbackObjFreeIso (π).toRingCatSheafHom (ULift.{u} (Fin r))) ?_
  have hi := (f.isIso_pushforwardBaseChange_app_iff_of_isIso_app w E.obj hV
    (isIso_app_of_isPullback (IsPullback.id_horiz π))).mp hb
  have ha := Hom.isIso_iff_isIso_app.mp hi ⊤
  change IsIso (((pullback i).map ε).app ((π) ⁻¹ᵁ ⊤)) at ha
  rw [Scheme.Hom.preimage_top] at ha
  exact ConcreteCategory.bijective_of_isIso (((pullback i).map ε).app ⊤)

end AlgebraicGeometry.Scheme.Hom
