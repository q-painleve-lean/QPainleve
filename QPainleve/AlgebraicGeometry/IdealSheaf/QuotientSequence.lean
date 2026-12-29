/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-! # The unit of the quotient by an ideal sheaf -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- For an embedded structure sheaf of a closed subscheme, the image of the unit
section has exactly the defining ideal as its annihilator on every open. -/
@[simp] theorem torsionOf_unit_eq_sections {M : X.Modules} (f : I.pushforwardSubscheme ⟶ M)
    [Mono f] (U : X.Opens) :
    Ideal.torsionOf Γ(X, U) Γ(M, U)
      (f.app U (I.toPushforwardSubscheme.app U (1 : Γ(X, U)))) = I.sections U := by
  ext r
  have he : r • f.app U (I.toPushforwardSubscheme.app U (1 : Γ(X, U))) =
      f.app U (I.toPushforwardSubscheme.app U r) := by
    erw [← Modules.Hom.app_smul, ← Modules.Hom.app_smul]
    exact congrArg (fun s : Γ(X, U) ↦ f.app U (I.toPushforwardSubscheme.app U s)) (mul_one r)
  rw [Ideal.mem_torsionOf_iff, he, ← map_zero (f.app U).hom, (f.app_injective_of_mono U).eq_iff]
  exact I.subschemeι_app_eq_zero_iff

end AlgebraicGeometry.Scheme.Modules.Hom

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

open Scheme.Modules

section

/-- The usual stalk action, specialized to the unit sheaf to make it available
for compositions with `unitStalkLinearEquiv`. -/
noncomputable local instance unitStalkModule (p : X) : Module (X.presheaf.stalk p)
    ((Scheme.Modules.unit X).presheaf.stalk p) := stalkModule (Scheme.Modules.unit X) p

/-- The kernel of restriction on germs of functions is the stalk ideal. -/
theorem ker_stalkₗ_toPushforwardSubscheme (I : X.IdealSheafData) (p : X) :
    LinearMap.ker (I.toPushforwardSubscheme.stalkₗ p ∘ₗ
      (unitStalkLinearEquiv p).toLinearMap) =
      I.stalkIdeal p := by
  have he : I.toPushforwardSubscheme =
      (pullbackPushforwardAdjunction I.subschemeι).unit.app (Scheme.Modules.unit X) ≫
        (pushforward I.subschemeι).map (pullbackObjUnitIso I.subschemeι).hom := by
    have h := pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom I.subschemeι
    rw [Adjunction.homEquiv_unit] at h
    exact I.toPushforwardSubscheme_def.trans h.symm
  rw [LinearMap.ker_comp, he, Hom.stalkₗ_comp, LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot.mpr (Scheme.Modules.Hom.stalkₗ_injective_of_mono
      ((pushforward I.subschemeι).map (pullbackObjUnitIso I.subschemeι).hom) p)),
    I.subschemeι.ker_stalkₗ_unit_app_of_isClosedImmersion, ker_subschemeι,
    Submodule.comap_equiv_eq_map_symm, Submodule.map_smul'', Submodule.map_top,
    LinearMap.range_eq_top.mpr (unitStalkLinearEquiv p).symm.surjective]
  exact Ideal.mul_top _

/-- Restriction of functions identifies the quotient by the stalk ideal with
the stalk of the direct image of the subscheme structure sheaf. -/
noncomputable def stalkQuotientEquivPushforwardSubscheme (I : X.IdealSheafData) (p : X) :
    (X.presheaf.stalk p ⧸ I.stalkIdeal p) ≃ₗ[X.presheaf.stalk p]
      I.pushforwardSubscheme.presheaf.stalk p :=
  (Submodule.quotEquivOfEq _ _ (I.ker_stalkₗ_toPushforwardSubscheme p).symm).trans
    (LinearMap.quotKerEquivOfSurjective _
      ((I.toPushforwardSubscheme.stalkₗ_surjective_of_epi p).comp
        (unitStalkLinearEquiv p).surjective))

@[simp] theorem stalkQuotientEquivPushforwardSubscheme_mk (I : X.IdealSheafData)
    (p : X) (a : X.presheaf.stalk p) :
    I.stalkQuotientEquivPushforwardSubscheme p (Ideal.Quotient.mk (I.stalkIdeal p) a) =
      I.toPushforwardSubscheme.stalkₗ p (unitStalkLinearEquiv p a) := by
  rfl

end

end AlgebraicGeometry.Scheme.IdealSheafData
