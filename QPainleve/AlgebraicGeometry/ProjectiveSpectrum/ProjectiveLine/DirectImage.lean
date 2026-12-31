/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Evaluation.Geometric
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-!
# Sections of a bundle on the affine-base projective line

The trivializations can be supplied on the standard projective lines over
the residue fields of closed points. They are only required to exist and may have different
ranks at different points.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "π" => (projectiveLine R ↘ Spec (CommRingCat.of R))

/-- On the projective line over any commutative ring, triviality over closed
points makes the direct image finite locally free of the same rank, and its
formation commutes with every change of base. -/
theorem exists_pushforward_of_trivial_fibers
    (E : FiniteLocallyFreeSheaf (projectiveLine R))
    (ht : ∀ s : Spec (.of R), s.asIdeal.IsMaximal →
      let A := (Spec (.of R)).residueField s
      let : Algebra R A := (Spec.preimage ((Spec (.of R)).fromSpecResidueField s)).hom.toAlgebra
      ∃ n : ℕ, Nonempty ((Scheme.Modules.pullback (baseChangeProjection R A)).obj E.obj ≅
        SheafOfModules.free (ULift.{u} (Fin n)))) :
    (∃ hp : isFiniteLocallyFree (Spec (.of R)) ((pushforward π).obj E.obj),
      ∀ x : projectiveLine R, FiniteLocallyFreeSheaf.rank ⟨_, hp⟩ ((π) x) = E.rank x) ∧
    ∀ {T Z : Scheme.{u}} {g : T ⟶ Spec (.of R)} {k : Z ⟶ projectiveLine R} {p : Z ⟶ T}
      (H : IsPullback k p π g), IsIso ((pushforwardBaseChange H.toCommSq).app E.obj) := by
  let J := {s : Spec (.of R) // s.asIdeal.IsMaximal}
  let A (s : J) : Type u := (Spec (.of R)).residueField s
  let (s : J) : Field (A s) := inferInstanceAs (Field ((Spec (.of R)).residueField s))
  let (s : J) : Algebra R (A s) :=
    (Spec.preimage ((Spec (.of R)).fromSpecResidueField s)).hom.toAlgebra
  have ha (x : PrimeSpectrum R) (hx : x.asIdeal.IsMaximal) :
      ∃ s, ∃ y : PrimeSpectrum (A s), y.comap (algebraMap R (A s)) = x := by
    let s : J := ⟨x, hx⟩
    refine ⟨s, ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    have h : Spec.map (CommRingCat.ofHom (algebraMap R (A s))) =
        (Spec (.of R)).fromSpecResidueField s := Spec.map_preimage _
    change Spec.map (CommRingCat.ofHom (algebraMap R (A s))) _ = _
    rw [h]
    exact (Spec (.of R)).fromSpecResidueField_apply s _
  obtain ⟨hp, he, hb⟩ :=
    isFiniteLocallyFree_pushforward_and_isIso_counit_and_pushforwardBaseChange_of_pullbacks
      R E A ha fun s ↦ by
        obtain ⟨n, ⟨e⟩⟩ := ht s.val s.property
        exact ⟨FiniteLocallyFreeSheaf.free _ (ULift.{u} (Fin n)),
          ⟨SheafOfModules.pullbackObjFreeIso
            (projectiveLine (A s) ↘ Spec (.of (A s))).toRingCatSheafHom _ ≪≫ e.symm⟩⟩
  refine ⟨⟨hp, fun x ↦ ?_⟩, hb⟩
  rw [← FiniteLocallyFreeSheaf.rank_pullback_apply,
    FiniteLocallyFreeSheaf.rank_eq_of_iso (F := E)
      ((FiniteLocallyFreeSheaf.pullbackCompιIso π).app ⟨_, hp⟩ ≪≫
        asIso ((pullbackPushforwardAdjunction π).counit.app E.obj))]

end TauCeti.AlgebraicGeometry.projectiveLine
