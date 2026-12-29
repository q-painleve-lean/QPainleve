/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
import TauCeti.CategoryTheory.Triangulated.CoproductTriangle

/-!
# Recovering a summand of the middle term of a distinguished triangle

In a distinguished triangle `K ⟶ X ⊞ Y ⟶ Z ⟶ K[1]`, the summand `Y` is an extension
of the cone of `X ⟶ Z` by `K`. We also treat a finite direct sum of maps into `Z`
when all the individual cones belong to the same extension-closed class.
-/

public section

open CategoryTheory Limits Pretriangulated ZeroObject

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C]
  (P : ObjectProperty C)

/-- Cones in an extension-closed class containing zero are stable under composition.
No stability under shifts is required. -/
instance (priority := low) [IsTriangulated C] [P.ContainsZero] [P.IsTriangulatedClosed₂] :
    P.trW.IsMultiplicative where
  comp_mem := by
    rw [← trW_isoClosure]
    rintro A B C f g ⟨Z₁, u, v, h₁, hZ₁⟩ ⟨Z₂, p, q, h₂, hZ₂⟩
    obtain ⟨Z, i, δ, h⟩ := distinguished_cocone_triangle (f ≫ g)
    exact ⟨Z, i, δ, h, P.isoClosure.ext_of_isTriangulatedClosed₂ _
      (Triangulated.someOctahedron rfl h₁ h₂ h).mem hZ₁ hZ₂⟩

/-- A finite direct sum of arrows with cones in `P` again has cone in `P` if
`P` is closed under finite products. -/
theorem trW_biproduct_map [P.IsClosedUnderFiniteProducts] {ι : Type*} [Finite ι]
    {X Y : ι → C} (f : ∀ i, X i ⟶ Y i) (h : ∀ i, P.trW (f i)) :
    P.trW (biproduct.map f) := by
  let := Fintype.ofFinite ι
  have : P.IsClosedUnderColimitsOfShape (Discrete ι) := by
    constructor
    rintro W ⟨c⟩
    let hc := (IsColimit.precomposeInvEquiv Discrete.natIsoFunctor _).symm c.isColimit
    exact P.prop_of_isLimit_fan (biconeIsBilimitOfColimitCoconeOfIsColimit hc).isLimit
      (fun i ↦ c.prop_diag_obj ⟨i⟩)
  exact MorphismProperty.IsStableUnderColimitsOfShape.condition
    (W := P.trW) _ _ _ _ (biproduct.isColimit X) (biproduct.isColimit Y)
    (Discrete.natTrans (fun j ↦ f j.as)) (fun j ↦ h j.as) _
    (fun j ↦ biproduct.ι_map f j.as)

variable [P.IsClosedUnderIsomorphisms]

/-- If the fiber and the cofiber of the restriction to the first summand
satisfy `P`, the second summand satisfies `P` by extension closure. -/
theorem prop_summand_of_trW [IsTriangulated C] [P.IsTriangulatedClosed₂]
    {K X Y Z : C} {k : K ⟶ X ⊞ Y} {f : X ⊞ Y ⟶ Z} {δ : Z ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk k f δ ∈ distTriang _) (hK : P K) (hf : P.trW (biprod.inl ≫ f)) :
    P Y := by
  obtain ⟨A, g, a, hA, hp⟩ := hf
  have h := (Triangulated.someOctahedron rfl (binaryBiproductTriangle_distinguished X Y)
    (rot_of_distTriang _ hT) hA).mem
  exact P.ext_of_isTriangulatedClosed₂ _ (inv_rot_of_distTriang _ h)
    (P.prop_of_iso ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by decide)).app K).symm hK) hp

end CategoryTheory.ObjectProperty
