/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Twist.Action
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical

/-!
# Twisted cohomology under change of base

Compare the cohomology of a tensor product to the cohomology of the
tensor product of the pullbacks. The square for the action of a sheaf
map commutes without flatness or invertibility of the comparison.
-/

public noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

open TauCeti.AlgebraicGeometry

namespace CategoryTheory.CommSq

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {g : Y ⟶ X}
    (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (L M : X.Modules) (i : ℕ)

local notation "G" => Scheme.Modules.pullback g

/-- Base change followed by the tensor comparison for pullback. -/
def twistedCohomologyBaseChange :
    S ⊗[R] Cohomology (M ⊗ L) i →ₗ[S] Cohomology ((G).obj M ⊗ (G).obj L) i :=
  (cohomologyMapBaseLinear S Y (Functor.OplaxMonoidal.δ G M L) i).comp
    (cohomologyBaseChange H (M ⊗ L) i)

theorem twistedCohomologyBaseChange_apply (x : S ⊗[R] Cohomology (M ⊗ L) i) :
    twistedCohomologyBaseChange H L M i x =
      cohomologyMapBaseLinear S Y (Functor.OplaxMonoidal.δ G M L) i
        (cohomologyBaseChange H (M ⊗ L) i x) := by
  rfl

theorem bijective_twistedCohomologyBaseChange_iff :
    Function.Bijective (twistedCohomologyBaseChange H L M i) ↔
      Function.Bijective (cohomologyBaseChange H (M ⊗ L) i) := by
  let e := cohomologyBaseLinearEquivOfIso S (Functor.Monoidal.μIso G M L).symm i
  have he : ⇑(twistedCohomologyBaseChange H L M i) =
      e.toEquiv ∘ cohomologyBaseChange H (M ⊗ L) i := by
    funext x
    exact (cohomologyBaseLinearEquivOfIso_apply S (Functor.Monoidal.μIso G M L).symm i _).symm
  rw [he, Equiv.comp_bijective]

variable {M} {N : X.Modules}

/-- The action of a pulled-back map is intertwined with the scalar extension
of the original action by the canonical comparison maps. -/
theorem twistedCohomologyMap_comp_twistedCohomologyBaseChange (f : M ⟶ N) :
    (twistedCohomologyMap S ((G).obj L) ((G).obj M) ((G).obj N) i ((G).map f)).comp
      (twistedCohomologyBaseChange H L M i) =
    (twistedCohomologyBaseChange H L N i).comp
      ((twistedCohomologyMap R L M N i f).baseChange S) := by
  rw [twistedCohomologyMap_apply, twistedCohomologyMap_apply, twistedCohomologyBaseChange,
    twistedCohomologyBaseChange, ← LinearMap.comp_assoc, ← cohomologyMapBaseLinear_comp,
    Functor.OplaxMonoidal.δ_natural_left, cohomologyMapBaseLinear_comp,
    LinearMap.comp_assoc, cohomologyMapBaseLinear_comp_cohomologyBaseChange,
    LinearMap.comp_assoc]

end CategoryTheory.CommSq
