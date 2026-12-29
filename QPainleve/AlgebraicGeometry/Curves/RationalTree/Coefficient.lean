/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Triangle
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Dual

/-! # The coefficient complex of a point on the complement of the boundary -/

public section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory DerivedCategory
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.HomShift
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
  [IsLocallyNoetherian X] [HasDerivedCategory.{v} X.Modules]
  {L : InvertibleSheaf X} {I : X.IdealSheafData} {d : ℕ} {p : X}
  (h : HasNonnegativeTreeDegree k L I d) (D : InvertibleSheaf X)

local notation "R" => (X.presheaf.stalk p)
local notation "M" => (L.obj ⊗ I.pushforwardSubscheme)
local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "P" => (Functor.obj F (skyscraperResidueField p))
local notation "B" => (Functor.obj F D.obj)
local notation "Q" => (Functor.obj F (D.obj ⊗ M))

include h in
/-- In the point triangle the left orthogonality to the line forces
the boundary to be nonzero. A coefficient object representing the shifted
dual of the tree test is then a vector space of dimension `d + 1` in degree zero.

The comparison uses maps to the field placed in degree `j`, so the test
on the geometric side has shift `1 - j`. No a priori amplitude or
perfectness is required of the coefficient complex. -/
theorem singleDegreeProperty_of_distTriang_of_hom_equiv
    [IsRegularLocalRing R] (hd : ringKrullDim R = 2)
    (hp : IsClosed {p}) (hr : (X ↘ Spec (.of k)).residueDegree p = 1)
    (hI : p ∈ I.support → ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x})
    {A : DerivedCategory X.Modules} {i : (B)⟦(1 : ℤ)⟧ ⟶ A} {π : A ⟶ P}
    {δ : P ⟶ (B)⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i π δ ∈ distTriang _) (hA : Subsingleton (A ⟶ (B)⟦(1 : ℤ)⟧))
    [HasDerivedCategory.{w} (ModuleCat.{u} k)] (U : DerivedCategory (ModuleCat.{u} k))
    (e : ∀ j : ℤ, (A ⟶ (Q)⟦1 - j⟧) ≃ₗ[k]
      (U ⟶ (singleFunctor _ j).obj (ModuleCat.of k k))) :
    singleDegreeProperty k 0 (d + 1) U := by
  have hδ : δ ≠ 0 := by
    intro hz
    obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (𝟙 _) (by simp [hz])
    have : Nonempty X := ⟨p⟩
    apply not_isZero_of_isInvertible D.obj
    apply Limits.IsZero.of_full_of_faithful_of_isZero (F) D.obj
    apply Limits.IsZero.of_full_of_faithful_of_isZero (shiftFunctor _ (1 : ℤ))
    rw [hA.elim f 0, Limits.comp_zero] at hf
    exact (Limits.IsZero.iff_id_eq_zero _).mpr hf
  obtain ⟨hf, hd, hv⟩ := h.hom_shift_of_distTriang_of_ne_zero D hd hp hr hI hT hδ
  rw [singleDegreeProperty_iff_hom_to_field]
  have e₀ := e 0
  rw [sub_zero] at e₀
  refine ⟨fun j hj ↦ ?_, Module.Finite.equiv e₀, e₀.finrank_eq.symm.trans hd⟩
  have := hv (1 - j) (by lia)
  exact (e j).surjective.subsingleton

end AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree
