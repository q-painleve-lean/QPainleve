/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic

/-!
# Open neighbourhoods and perfect complexes

Perfection can be checked along arbitrary open immersions. Conversely,
a perfect complex has a bounded finite free model on an open subset
around each point.
-/

public section

open CategoryTheory DerivedCategory

universe w u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- A complex is perfect if it becomes perfect on some open neighbourhood
of each point. The neighbourhoods can be arbitrary open immersions. -/
theorem isPerfect_of_locally_derivedRestrict {E : DerivedCategory X.Modules}
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (j : Y ⟶ X) (_ : IsOpenImmersion j),
      x ∈ j.opensRange ∧
        letI := HasDerivedCategory.standard Y.Modules
        isPerfect Y (j.derivedRestrict.obj E)) :
    isPerfect X E := by
  apply (isPerfect_iff_exists_isOpenImmersion E).mpr
  intro x
  obtain ⟨Y, j, _, ⟨y, rfl⟩, hY⟩ := h x
  let := HasDerivedCategory.standard Y.Modules
  obtain ⟨U, hy, P, hP, ⟨e⟩⟩ := (isPerfect_iff _).mp hY y
  let := HasDerivedCategory.standard U.toScheme.Modules
  exact ⟨U, U.ι ≫ j, inferInstance, ⟨⟨y, hy⟩, rfl⟩, P, hP,
    ⟨e ≪≫ (Scheme.Hom.derivedRestrictComp U.ι j _ rfl).app E⟩⟩

/-- A perfect complex admits a bounded finite free model on an open
neighbourhood of any given point. -/
theorem isPerfect.exists_free_model_on_open {E : DerivedCategory X.Modules}
    (h : isPerfect X E) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ P : CochainComplex V.toScheme.Modules ℤ,
      CochainComplex.bounded _ P ∧
        (∀ n : ℤ, ∃ I : Type u, Finite I ∧ Nonempty (P.X n ≅ SheafOfModules.free I)) ∧
        letI := HasDerivedCategory.standard V.toScheme.Modules
        Nonempty (Q.obj P ≅ V.ι.derivedRestrict.obj E) := by
  obtain ⟨Z, j, _, hx, P, hb, hf, ⟨e⟩⟩ := (isPerfect_iff_exists_free E).mp h x
  let := HasDerivedCategory.standard Z.Modules
  let := HasDerivedCategory.standard j.opensRange.toScheme.Modules
  let g := j.isoOpensRange.inv
  refine ⟨j.opensRange, hx, _,
    (restrictFunctor g).bounded_mapHomologicalComplex hb, ?_,
    ⟨Hom.restrictIsoDerivedRestrict j g _ j.isoOpensRange_inv_comp e⟩⟩
  intro n
  obtain ⟨I, hI, ⟨a⟩⟩ := hf n
  exact ⟨I, hI, ⟨(restrictFunctor g).mapIso a ≪≫ restrictFreeIso g I⟩⟩

end AlgebraicGeometry.Scheme.Modules
