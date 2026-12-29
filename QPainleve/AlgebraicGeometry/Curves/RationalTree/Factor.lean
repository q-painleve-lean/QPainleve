/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Coevaluation
public import QPainleve.CategoryTheory.Triangulated.Filtration.Multiplicity
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Biproduct

/-! # The exceptional factor of a point

In a filtration of the residual object of a point, suppose a twisted
tree sheaf is dual to one generator and orthogonal to the initial term
and every other generator. Its total degree then gives the multiplicity
of that generator, even if the filtration itself has nonsplit extensions.
-/

public section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory DerivedCategory
open CategoryTheory.Pretriangulated CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w z

namespace AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
    [IsLocallyNoetherian X] [HasDerivedCategory.{v} X.Modules]
    {p : X} [IsRegularLocalRing (X.presheaf.stalk p)]
    {N : InvertibleSheaf X} {I : X.IdealSheafData} {d : ℕ}
    (hN : HasNonnegativeTreeDegree k N I d) (D : InvertibleSheaf X)
    (h₀ : Function.Surjective (baseRingToGlobalSections k X))
    (hH : ∀ i : ℕ, Subsingleton (Cohomology (𝟙_ X.Modules) (i + 1)))

local notation "tree(" D ", " N ", " I ")" =>
  Functor.obj (singleFunctor _ (0 : ℤ))
    (ObjectProperty.FullSubcategory.obj D ⊗
      (ObjectProperty.FullSubcategory.obj N ⊗ Scheme.IdealSheafData.pushforwardSubscheme I))

variable
    (hd : ringKrullDim (X.presheaf.stalk p) = 2) (hr : (X ↘ Spec (.of k)).residueDegree p = 1)
    (hI : p ∈ I.support → ∃ x : X.presheaf.stalk p,
      IsSMulRegular (X.presheaf.stalk p) x ∧ I.stalkIdeal p = Ideal.span {x})
    {n : ℕ} {M : ComposableArrows (DerivedCategory X.Modules) n}
    {Y : DerivedCategory X.Modules}
    {π : M.right ⟶ (singleFunctor X.Modules (0 : ℤ)).obj (skyscraperResidueField p)}
    {δ : (singleFunctor X.Modules (0 : ℤ)).obj (skyscraperResidueField p) ⟶ Y}
    {w : Y ⟶ M.right⟦(1 : ℤ)⟧}
    (hT : Triangle.mk π δ w ∈ distTriang _)
    (hA : (singleton ((singleFunctor _ (0 : ℤ)).obj D.obj)).triangEnvelope.leftOrthogonal M.right)
    (hY : (singleton ((singleFunctor _ (0 : ℤ)).obj D.obj)).triangEnvelope Y)
    (T : M.DistinguishedFactors)
    {E : Fin n → DerivedCategory X.Modules} (hE : ∀ j, (singleton (E j)).triangEnvelope (T.obj j))
    (i : Fin n)
    (ht : ∀ t : ℤ, Subsingleton (M.left ⟶ (tree(D, N, I))⟦t⟧))
    (h : ∀ j, j ≠ i → ∀ t : ℤ, Subsingleton (E j ⟶ (tree(D, N, I))⟦t⟧))
    (ho : ∀ t : ℤ, t ≠ 0 → Subsingleton (E i ⟶ (E i)⟦t⟧))
    (hEnd : Function.Surjective (algebraMap k (End (E i))))
    (hQ : ∀ t : ℤ, t ≠ 0 → Subsingleton (E i ⟶ (tree(D, N, I))⟦t⟧))
    (h₁ : Module.finrank k (E i ⟶ tree(D, N, I)) = 1)

include hN h₀ hH hd hr hI hT hA hY hE ht h ho hEnd hQ h₁

/-- The selected factor consists of exactly one more copy than the tree
degree, each shifted by one. -/
theorem nonempty_iso_factor_of_coevaluation :
    Nonempty (T.obj i ≅ ⨁ fun _ : Fin (d + 1) ↦ (E i)⟦(1 : ℤ)⟧) := by
  obtain ⟨hf, hm, hv⟩ :=
    hN.finite_and_finrank_hom_shift_one_and_subsingleton_of_coevaluation
      D h₀ hH hd hr hI hT hA hY
  exact T.nonempty_iso_biproduct_shift_of_dual i (hE i) ht
    (fun j hj ↦ triangEnvelope_le_leftOrthogonal_of_subsingleton (h j hj) _ (hE j))
    ho hEnd hQ h₁ hv hf hm

/-- Any additive coefficient functor taking the shifted generator to
a line gives a rank `d + 1` bundle in the same degree.
This conclusion also works over a general coefficient ring. -/
theorem singleDegreeProperty_factor_of_coevaluation
    {S : Type z} [CommRing S] [HasDerivedCategory.{w} (ModuleCat.{z} S)]
    (G : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{z} S)) [G.Additive]
    {j : ℤ} (hG : singleDegreeProperty S j 1 (G.obj ((E i)⟦(1 : ℤ)⟧))) :
    singleDegreeProperty S j (d + 1) (G.obj (T.obj i)) := by
  obtain ⟨e⟩ := hN.nonempty_iso_factor_of_coevaluation
    D h₀ hH hd hr hI hT hA hY T hE i ht h ho hEnd hQ h₁
  simpa [finsum_eq_sum_of_fintype] using
    singleDegreeProperty.of_iso_biproduct G e (r := fun _ ↦ 1) (fun _ ↦ hG)

end AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree
