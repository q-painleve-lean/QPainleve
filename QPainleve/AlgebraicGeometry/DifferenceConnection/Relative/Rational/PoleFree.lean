/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.SingularSupport
public import QPainleve.AlgebraicGeometry.IdealSheaf.Support
public import TauCeti.AlgebraicGeometry.DifferenceConnection.PoleFree
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Rational

/-! # Rationalization of pole-free connections on integral schemes -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

open FiniteLocallyFreeSheaf RelativeDifferenceConnection

variable {X : Scheme.{u}} [IsIntegral X] (σ : X ≅ X)
local notation "I" => (⊤ : X.IdealSheafData)
local notation "G" => genericFiber X

namespace RelativeDifferenceConnection

variable (E : RelativeDifferenceConnection σ.hom (⊤ : X.IdealSheafData))
local notation "A" => Functor.obj (toRational σ I) E

/-- Rationalization of a pole-free connection takes the generic fiber
of the global structure map. -/
@[simp] theorem rationalIso_eq_mapIso_globalIso {τ : X ⟶ X}
    (E : RelativeDifferenceConnection τ (⊤ : X.IdealSheafData)) :
    E.rationalIso = (G).mapIso E.globalIso := by
  have h := rationalIso_mk_mapIso («I» := ⊤) E.sheaf E.globalIso
  rw [← E.iso_eq_mapIso_globalIso] at h
  apply Iso.ext
  simpa only [rationalIso_hom, mk_iso] using congrArg Iso.hom h

/-- Rationalization of a pole-free structure has no singular points. -/
@[simp] theorem singularSupport_toRational :
    (A).singularSupport = ∅ := by
  apply (A).existsUnique_mapIso_eq_connectionIso_iff.mp
  refine ⟨E.globalIso, ?_, ?_⟩
  · exact ((toRational_obj_connectionIso σ I E).trans (rationalIso_eq_mapIso_globalIso E)).symm
  · intro d hd
    apply Iso.ext
    apply (genericFiber X).map_injective
    rw [toRational_obj_connectionIso, rationalIso_eq_mapIso_globalIso] at hd
    exact congrArg Iso.hom hd

open RationalDifferenceConnection in
/-- Recover the action on the generic fiber from pullback of a section
followed by the inverse of the global connection map. -/
theorem frobenius_toRational_sectionsToGenericFiber
    {U V : X.Opens} [Nonempty U] [Nonempty V] (h : V ≤ σ.hom ⁻¹ᵁ U)
    (s : Γ(E.sheaf.obj, U)) :
    (A).toFrobeniusModule.obj.frobenius (E.sheaf.sectionsToGenericFiber U s) =
      E.sheaf.sectionsToGenericFiber V
        (E.globalIso.inv.hom.app V ((eqToHom (pullback_obj_obj σ.hom E.sheaf).symm).app V
          (σ.hom.pullbackSectionsLE E.sheaf.obj U V h s))) := by
  erw [toFrobeniusModule_frobenius_apply_eq_connectionIso_inv_pullbackGenericSemilinear,
    toRational_obj_connectionIso, rationalIso_eq_mapIso_globalIso, Functor.mapIso_inv,
    sectionsToGenericFiber_naturality, sectionsToGenericFiber_pullbackSectionsLE]
  rfl

end RelativeDifferenceConnection

namespace RationalDifferenceConnection

/-- A rational connection is induced by a pole-free connection on this
scheme precisely when its singular support is empty. -/
@[simp↓] theorem mem_range_toRational_top_iff (D : RationalDifferenceConnection σ) :
    D ∈ Set.range (toRational σ I).obj ↔ D.singularSupport = ∅ := by
  constructor
  · rintro ⟨E, rfl⟩
    exact singularSupport_toRational σ E
  · intro h
    obtain ⟨d, hd, -⟩ := (D.existsUnique_mapIso_eq_connectionIso_iff).mpr h
    refine ⟨ofGlobalIso D.bundle d, ?_⟩
    change mk D.bundle (ofGlobalIso D.bundle d).rationalIso = D
    rw [rationalIso_eq_mapIso_globalIso, globalIso_ofGlobalIso, hd, mk_bundle_connectionIso]

end RationalDifferenceConnection

end TauCeti.AlgebraicGeometry
