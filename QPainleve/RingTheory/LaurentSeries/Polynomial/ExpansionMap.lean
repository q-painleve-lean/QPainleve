/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Polynomial.Punctured
import QPainleve.LinearAlgebra.Span.Preimage

/-! # Extending morphisms from a polynomial model to its punctured completion -/

public section

open scoped TensorProduct PowerSeries LaurentSeries
open Polynomial QPainleve

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion
  Polynomial.compatibleSMul_powerSeriesModuleAdicCompletion
  isLocalizedModule_puncturedCompletion

namespace LinearMap

variable {R U V W T : Type*} [CommRing R] [AddCommGroup U] [Module R[X] U]
    [AddCommGroup V] [Module R[X] V] [AddCommGroup W] [Module R[X] W]
    [AddCommGroup T] [Module R[X] T]
    (i : U →ₗ[R[X]] W) (j : V →ₗ[R[X]] T)
    [IsLocalizedModule (Submonoid.powers (X : R[X])) i]
    [IsLocalizedModule (Submonoid.powers (X : R[X])) j]

local notation "I" => Ideal.span (singleton (X : R[X]) : Set R[X])
local notation "A(" M ")" => AdicCompletion I M
local notation "E(" M ")" => puncturedCompletion R M
local notation "ι(" M ")" => TensorProduct.mk R⟦X⟧ R⸨X⸩ A(M) 1

/-- A map of localized modules that extends a map on the models induces
a unique Laurent-linear map on the punctured completions. Only the
source expansion is required to span. -/
theorem existsUnique_comp_puncturedExpansion
    (hsp : Submodule.span R⸨X⸩ (Set.range i.puncturedExpansion) = ⊤)
    (f : U →ₗ[R[X]] V) (g : W →ₗ[R[X]] T)
    (h : ∀ x, g (i x) = j (f x)) :
    ∃! p : E(U) →ₗ[R⸨X⸩] E(V), ∀ x, p (i.puncturedExpansion x) = j.puncturedExpansion (g x) := by
  let p := ((AdicCompletion.map I f).restrictScalars R⟦X⟧).baseChange R⸨X⸩
  have he : (p.restrictScalars R[X]).comp i.puncturedExpansion = j.puncturedExpansion.comp g := by
    apply IsLocalizedModule.linearMap_ext (.powers (X : R[X])) i
      ((ι(V)).restrictScalars R[X])
    ext x
    simp only [comp_apply, restrictScalars_apply, h, puncturedExpansion_apply, p,
      baseChange_tmul, AdicCompletion.map_of]
  refine ⟨p, fun x ↦ LinearMap.congr_fun he x, fun q hq ↦ ?_⟩
  apply LinearMap.ext_on_range hsp
  intro x
  exact (hq x).trans (LinearMap.congr_fun he x).symm

/-- For polynomial submodules presenting the two localizations, an
algebraic map preserves the models precisely when it extends to the
punctured completions carrying the integral parts into one another. -/
theorem mapsTo_iff_existsUnique_comp_puncturedExpansion
    (P : Submodule R[X] W) (Q : Submodule R[X] T)
    [IsLocalizedModule (Submonoid.powers (X : R[X])) P.subtype]
    [IsLocalizedModule (Submonoid.powers (X : R[X])) Q.subtype]
    (hsp : Submodule.span R⸨X⸩ (Set.range P.subtype.puncturedExpansion) = ⊤)
    (g : W →ₗ[R[X]] T) :
    Set.MapsTo g P Q ↔
      ∃! p : E(P) →ₗ[R⸨X⸩] E(Q),
        (∀ x, p (P.subtype.puncturedExpansion x) = Q.subtype.puncturedExpansion (g x)) ∧
          Set.MapsTo p (Set.range ι(P)) (Set.range ι(Q)) := by
  have he (p : E(P) →ₗ[R⸨X⸩] E(Q))
      (hp : ∀ x, p (P.subtype.puncturedExpansion x) = Q.subtype.puncturedExpansion (g x)) :
      Set.MapsTo g P Q ↔ Set.MapsTo p (Set.range ι(P)) (Set.range ι(Q)) := by
    have H := mapsTo_preimage_iff_of_commutes (a := g) (b := p.restrictScalars R⟦X⟧)
      (g := Q.subtype.puncturedExpansion) (K := range ι(Q))
      (P.subtype.span_image_puncturedExpansion_range_eq_range_mk_one_iff.mpr hsp)
      (fun x ↦ (hp x).symm)
    have hQ : Q.subtype.puncturedExpansion ⁻¹' (range ι(Q) : Set E(Q)) = Q := by
      exact congrArg (fun S : Submodule R[X] T ↦ (S : Set T))
        (Q.subtype.comap_range_puncturedExpansion.trans Q.range_subtype)
    rw [hQ, ← LinearMap.coe_range, Submodule.range_subtype] at H
    exact H
  constructor
  · intro hg
    obtain ⟨p, hp, hu⟩ := existsUnique_comp_puncturedExpansion P.subtype Q.subtype hsp
      (g.restrict (p := P) (q := Q) hg) g (fun _ ↦ rfl)
    exact ⟨p, ⟨hp, (he p hp).mp hg⟩, fun q hq ↦ hu q hq.1⟩
  · rintro ⟨p, ⟨hp, h⟩, _⟩
    exact (he p hp).mpr h

end LinearMap
