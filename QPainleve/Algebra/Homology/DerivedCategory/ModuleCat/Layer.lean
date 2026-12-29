/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Range
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# A derived layer as a flag quotient on the common module

Map the first two terms of a distinguished triangle to a common object.
If the second map is surjective in the chosen degree, then after taking cohomology and
extending scalars, the layer identifies with the quotient of their
images whenever the map to the common module kills only elements of the smaller step.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated LinearMap TensorProduct

open DerivedCategory

namespace QPainleve

universe u v w

section

variable {R : Type u} [Ring R] {d : ℤ} [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {X Y Z : DerivedCategory (ModuleCat.{v} R)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang _)

include hT in
/-- The layer map in a distinguished triangle is onto if the next cohomology of
the first term vanishes. -/
theorem surjective_layer (hz : IsZero ((homologyFunctor _ (d + 1)).obj X)) :
    Function.Surjective ((homologyFunctor _ d).map g).hom :=
  (ModuleCat.epi_iff_surjective _).mp
    ((HomologySequence.epi_homologyMap_mor₂_iff _ hT d (d + 1)).mpr (hz.eq_of_tgt _ _))

end

variable {R : Type u} [CommRing R] {d : ℤ} [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {X Y Z W : DerivedCategory (ModuleCat.{v} R)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧} {i : Y ⟶ W} {j : X ⟶ W}
    (hT : Triangle.mk f g δ ∈ distTriang _)
    (hsur : Function.Surjective ((homologyFunctor _ d).map g).hom) (hj : f ≫ i = j)
    (S : Type*) [Ring S] [Algebra R S]
    (hi : LinearMap.ker (((homologyFunctor _ d).map i).hom.baseChange S) ≤
      LinearMap.range (((homologyFunctor _ d).map f).hom.baseChange S))

local notation "H" => homologyFunctor (ModuleCat R) d
local notation "ext" a:arg =>
  LinearMap.baseChange S (ModuleCat.Hom.hom (CategoryTheory.Functor.map (H) a))

/-- The subquotient is formed inside the extended common module. In
particular, the chosen extension need not preserve arbitrary kernels. -/
def layerEquiv :
    S ⊗[R] (H).obj Z ≃ₗ[S] (LinearMap.range (ext i)).Subquotient (LinearMap.range (ext j)) := by
  have he : Function.Exact ((H).map f).hom ((H).map g).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (HomologySequence.exact₂ _ hT d)
  have h : Function.Exact (ext f) (ext g) := by
    rw [baseChange_eq_lTensor, baseChange_eq_lTensor]
    exact lTensor_exact S he hsur
  exact h.rangeSubquotientEquiv (baseChange_surjective S hsur) hi (by
    rw [← baseChange_comp, ← ModuleCat.hom_comp, ← CategoryTheory.Functor.map_comp, hj])

@[simp] theorem layerEquiv_apply (x : S ⊗[R] (H).obj Y) :
    layerEquiv hT hsur hj S hi ((ext g) x) =
      Submodule.Quotient.mk ((ext i).rangeRestrict x) := by
  unfold layerEquiv
  simp only [Function.Exact.rangeSubquotientEquiv_apply]

@[simp] theorem layerEquiv_symm_mk (x : S ⊗[R] (H).obj Y) :
    (layerEquiv hT hsur hj S hi).symm (Submodule.Quotient.mk ((ext i).rangeRestrict x)) =
      (ext g) x := by
  rw [← layerEquiv_apply hT hsur hj S hi, LinearEquiv.symm_apply_apply]

end QPainleve
