/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Support
public import TauCeti.AlgebraicGeometry.DifferenceConnection.PoleFree
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Rational
public import TauCeti.AlgebraicGeometry.DifferenceConnection.SingularSupport

/-! # Rationalization of pole-free connections on integral schemes -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

open FiniteLocallyFreeSheaf RelativeDifferenceConnection

variable {X : Scheme.{u}} [IsIntegral X] (σ : X ≅ X)
local notation "I" => (⊤ : X.IdealSheafData)
local notation "G" => genericFiber X
local notation "P" => FiniteLocallyFreeSheaf.pullback (Iso.hom σ)

namespace RationalDifferenceConnection

variable {σ} (A : RationalDifferenceConnection σ)

/-- Empty singular support characterizes the existence of a unique global
linear connection isomorphism on the given bundle. -/
theorem existsUnique_mapIso_eq_connectionIso_iff :
    (∃! d : A.bundle ≅ (P).obj A.bundle, (G).mapIso d = A.connectionIso) ↔
      A.singularSupport = ∅ := by
  rw [existsUnique_genericFiber_mapIso_eq_iff_forall_point, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun x ↦ (connectionIso_map_localLattice_eq_iff_image_frobenius_eq A x).trans
    (A.notMem_singularSupport_iff x).symm

end RationalDifferenceConnection

namespace RelativeDifferenceConnection

variable (E : RelativeDifferenceConnection σ.hom (⊤ : X.IdealSheafData))
local notation "A" => Functor.obj (toRational σ I) E

/-- Rationalization of a pole-free connection takes the generic fiber
of the global structure map. -/
@[simp] theorem rationalIso_eq_mapIso_globalIso {τ : X ⟶ X}
    (E : RelativeDifferenceConnection τ (⊤ : X.IdealSheafData)) :
    E.rationalIso = (G).mapIso E.globalIso := by
  apply Iso.ext
  rw [rationalIso_hom, iso_eq_mapIso_globalIso, Functor.mapIso_hom, Functor.mapIso_hom]
  exact NatIso.naturality_2 (genericFiberOnOpenIso (I).support.compl).symm E.globalIso.hom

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
theorem mem_range_toRational_top_iff (D : RationalDifferenceConnection σ) :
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
