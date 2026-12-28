/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.MonoidAlgebra.Twisted.ActionBaseChange
public import QPainleve.Algebra.MonoidAlgebra.Twisted.Coboundary.Basic
public import QPainleve.Algebra.MonoidAlgebra.Twisted.Character

/-!
# Scalar extension of changes of homogeneous generators

A cochain relating two twists transports along the coefficient map. Both the
coefficient homomorphism and extension of representations respect this change
of generators. For a character the factor set is unchanged.
-/

public noncomputable section

namespace TauCeti.TwistedMonoidAlgebra

variable {R S G : Type*} [CommSemiring R] [CommSemiring S] [Monoid G]
    {α β : G → G → Rˣ} {α' β' : G → G → Sˣ}
    [IsFactorSet α] [IsFactorSet β] [IsFactorSet α'] [IsFactorSet β']

section Map

variable (f : R →+* S) (ha : ∀ a b, f (α a b : R) = (α' a b : S))
    (hb : ∀ a b, f (β a b : R) = (β' a b : S))
    (c : G → Rˣ) (hc : ∀ g h, β g h * c (g * h) = α g h * (c g * c h))

local notation "φ" => Units.map (f : R →* S)

omit [IsFactorSet α] [IsFactorSet β] [IsFactorSet α'] [IsFactorSet β'] in
include ha hb hc in
/-- The transported cochain relates the transported factor sets. -/
theorem map_coboundary (g h : G) :
    β' g h * φ (c (g * h)) = α' g h * (φ (c g) * φ (c h)) := by
  have ha' : φ (α g h) = α' g h := Units.ext (ha g h)
  have hb' : φ (β g h) = β' g h := Units.ext (hb g h)
  rw [← ha', ← hb', ← map_mul, ← map_mul, hc, map_mul, map_mul]

/-- Changing generators before or after mapping coefficients gives the same element. -/
theorem mapRingHom_equivOfCoboundary (x : twistedMonoidAlgebra R G β) :
    mapRingHom α α' f ha (equivOfCoboundary α β c hc x) =
      equivOfCoboundary α' β' (φ ∘ c) (map_coboundary f ha hb c hc)
        (mapRingHom β β' f hb x) := by
  have e : (mapRingHom α α' f ha).comp (equivOfCoboundary α β c hc).toRingEquiv.toRingHom =
      (equivOfCoboundary α' β' (φ ∘ c) (map_coboundary f ha hb c hc)).toRingEquiv.toRingHom.comp
        (mapRingHom β β' f hb) := by
    apply ringHom_ext β
    · intro a
      simp
    · intro m
      simp
  exact DFunLike.congr_fun e x

end Map

variable [Algebra R S] (ha : ∀ a b, algebraMap R S (α a b : R) = (α' a b : S))
    (hb : ∀ a b, algebraMap R S (β a b : R) = (β' a b : S))
    {M : Type*} [AddCommMonoid M] [Module R M] (ρ : twistedMonoidAlgebra R G α →ₐ[R] Module.End R M)

local notation "φ" => Units.map (algebraMap R S : R →* S)

/-- Restriction along a coboundary equivalence commutes with scalar extension. -/
theorem baseChangeAction_comp_equivOfCoboundary (c : G → Rˣ)
    (hc : ∀ g h, β g h * c (g * h) = α g h * (c g * c h)) :
    baseChangeAction hb (ρ.comp (equivOfCoboundary α β c hc).toAlgHom) =
      (baseChangeAction ha ρ).comp (equivOfCoboundary α' β' (φ ∘ c)
        (map_coboundary (algebraMap R S) ha hb c hc)).toAlgHom := by
  apply algHom_ext
  intro m
  rw [baseChangeAction_of, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, equivOfCoboundary_of,
    map_smul, LinearMap.baseChange_smul, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    equivOfCoboundary_of, map_smul, baseChangeAction_of, Function.comp_apply, Units.coe_map]
  exact (algebraMap_smul S (c m : R) _).symm

/-- Scalar extension commutes with twisting a representation by a character. -/
theorem baseChangeAction_comp_characterAction (γ : G →* Rˣ) :
    baseChangeAction ha (ρ.comp (characterAction α γ).toAlgHom) =
      (baseChangeAction ha ρ).comp (characterAction α' ((φ).comp γ)).toAlgHom := by
  rw [characterAction_eq_equivOfCoboundary, characterAction_eq_equivOfCoboundary]
  exact baseChangeAction_comp_equivOfCoboundary ha ha ρ γ (fun g h ↦ by rw [map_mul γ])

end TauCeti.TwistedMonoidAlgebra
