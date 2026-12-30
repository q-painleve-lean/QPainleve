/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.AlgebraicGeometry.VectorBundle.FreeLocus
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear

/-!
# Vector bundle presentations and stalkwise projective dimension

A surjection from a vector bundle onto a coherent sheaf on a locally Noetherian scheme
has vector bundle kernel if the quotient has projective dimension at most one at every stalk.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.ShortComplex.ShortExact

universe u

variable {X : Scheme.{u}} {S : ShortComplex X.Modules}

/-- For a short exact sequence with vector bundle middle term, the quotient
has projective dimension at most one at a point exactly when the kernel
has projective stalk there. -/
theorem stalk_hasProjectiveDimensionLE_one_iff_projective (h : S.ShortExact)
    (h₂ : isFiniteLocallyFree X S.X₂) (x : X) :
    HasProjectiveDimensionLE (ModuleCat.of (X.presheaf.stalk x) (S.X₃.presheaf.stalk x)) 1 ↔
      Module.Projective (X.presheaf.stalk x) (S.X₁.presheaf.stalk x) := by
  have hs := h.map_of_exact (linearStalkFunctor x)
  have : Module.Free (X.presheaf.stalk x) (S.X₂.presheaf.stalk x) :=
    FiniteLocallyFreeSheaf.free_stalk ⟨_, h₂⟩ x
  rw [IsProjective.iff_projective, projective_iff_hasProjectiveDimensionLE_zero]
  exact hs.hasProjectiveDimensionLT_X₃_iff 0
    ((IsProjective.iff_projective _).mp
      (inferInstanceAs (Module.Projective (X.presheaf.stalk x) (S.X₂.presheaf.stalk x))))

/-- A vector bundle presentation bounds projective dimension at each stalk. -/
theorem stalk_hasProjectiveDimensionLE_one_of_isFiniteLocallyFree (h : S.ShortExact)
    (h₁ : isFiniteLocallyFree X S.X₁) (h₂ : isFiniteLocallyFree X S.X₂) (x : X) :
    HasProjectiveDimensionLE (ModuleCat.of (X.presheaf.stalk x) (S.X₃.presheaf.stalk x)) 1 := by
  have : Module.Free (X.presheaf.stalk x) (S.X₁.presheaf.stalk x) :=
    FiniteLocallyFreeSheaf.free_stalk ⟨_, h₁⟩ x
  exact (h.stalk_hasProjectiveDimensionLE_one_iff_projective h₂ x).mpr inferInstance

/-- The kernel of a vector bundle surjection onto a coherent sheaf of stalkwise
projective dimension at most one is finite locally free. -/
theorem isFiniteLocallyFree_X₁_of_stalk_hasProjectiveDimensionLE_one [IsLocallyNoetherian X]
    (h : S.ShortExact) (h₂ : isFiniteLocallyFree X S.X₂) (h₃ : S.X₃.IsFinitePresentation)
    (hd : ∀ x : X,
      HasProjectiveDimensionLE (ModuleCat.of (X.presheaf.stalk x) (S.X₃.presheaf.stalk x)) 1) :
    isFiniteLocallyFree X S.X₁ := by
  have : S.X₁.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_isLimit_kernelFork
      h.fIsKernel h₂.2 h₃
  refine (isFiniteLocallyFree_iff_forall_free_stalk _).mpr fun x ↦ ?_
  have := (h.stalk_hasProjectiveDimensionLE_one_iff_projective h₂ x).mp (hd x)
  exact Module.free_of_flat_of_isLocalRing

end CategoryTheory.ShortComplex.ShortExact
