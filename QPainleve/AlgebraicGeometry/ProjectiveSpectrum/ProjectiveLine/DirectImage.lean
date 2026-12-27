/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Fiber.ProjectiveLine

/-!
# Sections of a bundle on the affine-base projective line

The trivializations can be supplied on the standard projective lines over
the residue fields. They are only required to exist and may have different
ranks at different points.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "π" => (projectiveLine R ↘ Spec (CommRingCat.of R))

/-- The projective line over the residue field represents the scheme fiber.
Both projections are specified, to transport coefficient sheaves and the
residue-field action on sections. -/
theorem exists_fiber_iso (s : Spec (.of R)) :
    let := (Spec (.of R)).fromSpecResidueField s
    let A := (Spec (.of R)).residueField s
    let : Algebra R A := (Spec.preimage this).hom.toAlgebra
    ∃ e : projectiveLine A ≅ (π).fiber s,
      e.hom ≫ (π).fiberι s = baseChangeProjection R A ∧
      e.hom ≫ (π).fiberToSpecResidueField s = (projectiveLine A ↘ Spec (.of A)) := by
  intro t A _
  let H := (isPullback_baseChangeProjection_of_spec R t).flip
  let W := IsPullback.of_hasPullback π t
  exact ⟨H.isoIsPullback _ _ W, H.isoIsPullback_hom_fst _ _ W, H.isoIsPullback_hom_snd _ _ W⟩

/-- On the projective line over a Noetherian ring, fiberwise triviality
makes the direct image finite locally free of the same rank, and its
formation commutes with every change of base. -/
theorem exists_pushforward_of_trivial_fibers [IsNoetherianRing R]
    (E : FiniteLocallyFreeSheaf (projectiveLine R))
    (ht : ∀ s : Spec (.of R),
      let A := (Spec (.of R)).residueField s
      let : Algebra R A := (Spec.preimage ((Spec (.of R)).fromSpecResidueField s)).hom.toAlgebra
      ∃ n : ℕ, Nonempty ((Scheme.Modules.pullback (baseChangeProjection R A)).obj E.obj ≅
        SheafOfModules.free (ULift.{u} (Fin n)))) :
    (∃ hp : isFiniteLocallyFree (Spec (.of R)) ((pushforward π).obj E.obj),
      ∀ x : projectiveLine R, FiniteLocallyFreeSheaf.rank ⟨_, hp⟩ ((π) x) = E.rank x) ∧
    ∀ {T Z : Scheme.{u}} {g : T ⟶ Spec (.of R)} {k : Z ⟶ projectiveLine R} {p : Z ⟶ T}
      (H : IsPullback k p π g), IsIso ((pushforwardBaseChange H.toCommSq).app E.obj) := by
  refine (π).exists_pushforward_of_trivial_projectiveLine_fibers E (fun s ↦ ?_) (fun s ↦ ?_)
  · obtain ⟨e, _, he⟩ := exists_fiber_iso R s
    exact ⟨e, he⟩
  obtain ⟨e, hp, _⟩ := exists_fiber_iso R s
  obtain ⟨n, ⟨a⟩⟩ := ht s
  refine ⟨n, ⟨?_⟩⟩
  let : Algebra R ((Spec (.of R)).residueField s) :=
    (Spec.preimage ((Spec (.of R)).fromSpecResidueField s)).hom.toAlgebra
  have hi : e.inv ≫ baseChangeProjection R ((Spec (.of R)).residueField s) = (π).fiberι s := by
    rw [← hp, e.inv_hom_id_assoc]
  exact (pullbackCongr hi).symm.app E.obj ≪≫
    ((pullbackComp e.inv _).app E.obj).symm ≪≫ (pullback e.inv).mapIso a ≪≫
    SheafOfModules.pullbackObjFreeIso e.inv.toRingCatSheafHom _

end TauCeti.AlgebraicGeometry.projectiveLine
