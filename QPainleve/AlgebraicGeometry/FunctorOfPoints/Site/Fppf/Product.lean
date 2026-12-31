/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
import QPainleve.Algebra.Category.CommAlgCat.FiniteProducts
import TauCeti.RingTheory.Localization.Pi
import Mathlib.RingTheory.Finiteness.FinitePresentationLocal

/-! # Finite product covers on the affine fppf site

The projections are principal localizations. Two different factors meet
only over the zero ring, so arbitrary sections on the factors glue.
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}

variable {ι : Type*} {B : ι → CommAlgCat.{u} R}

private theorem finitePresentation_eval (i : ι) :
    (Pi.evalRingHom (fun j ↦ B j) i).FinitePresentation := by
  classical
  let : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom (fun j ↦ B j) i).toAlgebra
  have := Pi.isLocalization_away_single (B := fun j ↦ B j) i
  exact IsLocalization.Away.finitePresentation (S := B i) (Pi.single i (1 : B i) : ∀ j, B j)

variable [_root_.Finite ι] {C : CommAlgCat.{u} R} (π : ∀ i, C ⟶ B i)
    (hπ : Function.Bijective (RingHom.pi fun i ↦ (π i).hom.toRingHom))

include hπ in
/-- The coordinate projections of a finite product form an fppf cover,
including the empty product. -/
theorem ofArrows_mem_fppfPrecoverageAlgebraic_of_bijective :
    Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (π i).op) ∈
      fppfPrecoverageAlgebraic R (op C) :=
  (ofArrows_mem_fppfPrecoverageAlgebraic_iff _).mpr
    ⟨.of_bijective hπ, fun i ↦ (finitePresentation_eval (B := B) i).comp (.of_bijective hπ)⟩

private theorem subsingleton_of_zero (hF : Presieve.IsSheaf (fppfTopologyAlgebraic R) F)
    (X : (CommAlgCat.{u} R)ᵒᵖ) [Subsingleton X.unop] : Subsingleton (F.obj (op X)) := by
  have h : (⊥ : Sieve X) ∈ fppfTopologyAlgebraic R X := by
    let p : ∀ i : Fin 0, X.unop ⟶ (Fin.elim0 i : CommAlgCat.{u} R) := fun i ↦ i.elim0
    have hc := ofArrows_mem_fppfPrecoverageAlgebraic_of_bijective p
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, funext fun i ↦ i.elim0⟩⟩
    rw [fppfTopologyAlgebraic_def]
    simpa only [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot] using
      Precoverage.generate_mem_toGrothendieck hc
  exact ⟨fun _ _ ↦ (hF _ h).isSeparatedFor.ext fun _ _ hf ↦ hf.elim⟩

include hπ in
/-- Sections of an fppf sheaf on a finite product are independent tuples
of sections on its factors. -/
theorem bijective_pi_map_of_isSheaf_fppfTopologyAlgebraic
    (hF : Presieve.IsSheaf (fppfTopologyAlgebraic R) F) :
    Function.Bijective fun (x : F.obj (op (op C))) i ↦ F.map (π i).op.op x := by
  have hs := hF
  rw [fppfTopologyAlgebraic_def] at hF
  have h := hF.isSheafFor _ (Precoverage.generate_mem_toGrothendieck
    (ofArrows_mem_fppfPrecoverageAlgebraic_of_bijective π hπ))
  rw [Presieve.isSheafFor_arrows_iff] at h
  rw [Function.bijective_iff_existsUnique]
  intro x
  suffices hx : Presieve.Arrows.Compatible F (fun i ↦ (π i).op) x by
    simpa only [funext_iff] using h x hx
  intro i j Y f g hfg
  by_cases hij : i = j
  · subst j
    have := ConcreteCategory.epi_of_surjective (π i) ((Function.surjective_eval i).comp hπ.2)
    rw [cancel_mono] at hfg
    rw [hfg]
  · have := subsingleton_of_surjective_pi π hπ.2 hij hfg
    exact (subsingleton_of_zero hs Y).elim _ _

/-- Every fppf sheaf on algebras preserves finite products. -/
theorem preservesFiniteProducts_of_isSheaf_fppfTopologyAlgebraic
    (hF : Presieve.IsSheaf (fppfTopologyAlgebraic R) F) : PreservesFiniteProducts F := by
  apply preservesFiniteProducts_of_bijective_map_eval
  intro n A D p
  exact bijective_pi_map_of_isSheaf_fppfTopologyAlgebraic p Function.bijective_id hF

end TauCeti.CommAlgCat
