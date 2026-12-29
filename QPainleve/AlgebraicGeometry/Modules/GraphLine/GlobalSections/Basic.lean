/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence
public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Affine
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Affine
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine

/-! # Derived global sections of graph lines -/

public noncomputable section

open CategoryTheory DerivedCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Derived global sections of a quasi-coherent module on the affine base,
pushed forward along an affine morphism over that base, in any degree. -/
def derivedGlobalSectionsSinglePushforwardIso
    (s : Spec (.of R) ⟶ X) [IsAffineHom s] [s.IsOver (Spec (.of R))]
    (M : (Spec (.of R)).Modules) [M.IsQuasicoherent] (n : ℤ) :
    (derivedGlobalSections R X).obj ((singleFunctor X.Modules n).obj ((pushforward s).obj M)) ≅
      (singleFunctor (ModuleCat R) n).obj ((moduleSpecΓFunctor (R := .of R)).obj M) := by
  refine derivedGlobalSectionsSingleIsoOfAcyclic R ((pushforward s).obj M) ?_ n ≪≫
    (singleFunctor (ModuleCat R) n).mapIso
      ((pushforwardCompGlobalSectionsBaseIso (R := R) s).app M ≪≫
        (globalSectionsBaseSpecIso R).app M)
  intro k
  have := subsingleton_cohomology_succ_of_isAffine M k
  exact (s.cohomologyPushforwardBaseLinearEquivOfIsAffineHom R M (k + 1)).injective.subsingleton

/-- Derived global sections of a graph line form an invertible module in degree zero. -/
theorem singleDegreeProperty_derivedGlobalSections_of_derivedGraphLineProperty
    {K : DerivedCategory X.Modules} (hK : (X ↘ Spec (.of R)).derivedGraphLineProperty K) :
    singleDegreeProperty R 0 1 ((derivedGlobalSections R X).obj K) := by
  obtain ⟨s, hs, L, ⟨e⟩⟩ :=
    ((X ↘ Spec (.of R)).derivedGraphLineProperty_iff_exists_closed K).mp hK
  have : s.section_.IsOver (Spec (.of R)) := ⟨by rw [s.id]; simp [specOverSpec_over]⟩
  exact (singleDegreeProperty_one_iff _).mpr ⟨_, L.invertible_moduleSpecΓ_of,
    ⟨(derivedGlobalSections R X).mapIso e ≪≫
      derivedGlobalSectionsSinglePushforwardIso R s.section_ L.obj 0⟩⟩

section

omit [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

variable [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]

/-- On an affine scheme over a ring, graph lines are exactly the quasi-coherent
modules whose global sections are invertible over the base ring. -/
theorem graphLineProperty_iff_invertible_globalSections :
    (X ↘ Spec (.of R)).graphLineProperty (Core.mk M) ↔
      Module.Invertible R ((globalSectionsBaseFunctor R X).obj M) := by
  let f := X ↘ Spec (.of R)
  have : f.IsOver (Spec (.of R)) := ⟨by simp [specOverSpec_over, f]⟩
  let N := (pushforward f).obj M
  let e : (globalSectionsBaseFunctor R X).obj M ≅ (moduleSpecΓFunctor (R := .of R)).obj N :=
    ((pushforwardCompGlobalSectionsBaseIso (R := R) f).app M).symm ≪≫
      (globalSectionsBaseSpecIso R).app N
  rw [f.graphLineProperty_iff_isInvertible_pushforward_of_isAffineHom]
  constructor
  · intro h
    have := InvertibleSheaf.invertible_moduleSpecΓ_of (R₀ := R) ⟨N, h⟩
    exact Module.Invertible.congr e.symm.toLinearEquiv
  · intro h
    have := Module.Invertible.congr e.toLinearEquiv
    exact (SheafOfModules.isInvertible _).prop_of_iso (asIso N.fromTildeΓ)
      ((isInvertible_tilde_iff (moduleSpecΓFunctor.obj N)).mpr this)

end

end AlgebraicGeometry.Scheme.Modules
