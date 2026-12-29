/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.Diagonal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Exactness of the simultaneous quotient in module coordinates -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject

open ModuleCat

namespace CategoryTheory.ShortComplex.Exact

universe v

variable {R : Type*} [Ring R] {Γ W : ModuleCat.{v} R} {ι : Type*} [Small.{v} ι]
    {M : ι → ModuleCat.{v} R} {p : ∀ i, M i ⟶ W} {f : Γ ⟶ W}
    {z : f ≫ quotientDiagonal (fun i ↦ imageSubobject (p i)) = 0}

/-- Translate an exact, epic categorical quotient diagonal to the linear
map to the product of quotients by the actual ranges. -/
theorem exact_and_surjective_pi_mkQ
    (hs : (ShortComplex.mk f (quotientDiagonal (fun i ↦ imageSubobject (p i))) z).Exact)
    (hg : Epi (quotientDiagonal (fun i ↦ imageSubobject (p i)))) :
    Function.Exact f.hom (LinearMap.pi fun i ↦ (LinearMap.range (p i).hom).mkQ) ∧
      Function.Surjective (LinearMap.pi fun i ↦ (LinearMap.range (p i).hom).mkQ) := by
  have := preservesLimitsOfShape_of_equiv (Discrete.equivalence (equivShrink.{v} ι).symm)
    (forget (ModuleCat.{v} R))
  let U := fun i ↦ imageSubobject (p i)
  let G := 𝟭 (ModuleCat.{v} R)
  have he : (fun i ↦ LinearMap.range (p i).hom) =
      fun i ↦ LinearMap.range (G.map (U i).arrow).hom :=
    funext fun i ↦ (subobjectModule_imageSubobject W (p i)).symm
  let test (P : ι → Submodule R W) := Function.Exact f.hom (LinearMap.pi fun i ↦ (P i).mkQ) ∧
    Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ)
  change test (fun i ↦ LinearMap.range (p i).hom)
  rw [he]
  unfold test
  constructor
  · rw [← G.quotientProductLinearEquiv_comp U, LinearEquiv.postcomp_exact_iff_exact]
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hs
  · exact (G.epi_map_quotientDiagonal_iff_surjective U).mp hg

end CategoryTheory.ShortComplex.Exact
