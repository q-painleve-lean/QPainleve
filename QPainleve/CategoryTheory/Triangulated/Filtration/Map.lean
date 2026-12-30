/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Factors
import QPainleve.CategoryTheory.Triangulated.Orthogonal.Desuspension

/-! # Maps of successive factors of a filtration

Orthogonality at one stage suffices for a canonical map on that factor.
The map commutes with both the projection and the boundary, even when the
other stages have no orthogonality properties.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {n : ℕ} {M : ComposableArrows C n}
    {N L : ComposableArrows C n}

namespace DistinguishedFactors

variable (T : M.DistinguishedFactors) (U : N.DistinguishedFactors)
    (V : L.DistinguishedFactors) (i : Fin n)
    {P : ObjectProperty C} [P.IsStableUnderShiftBy (-1 : ℤ)]
    (h : P.leftOrthogonal (M.obj i.castSucc)) (hu : P (U.obj i))

/-- The factor map induced by a morphism of filtrations, characterized by
commutation with the projection from the next stage. -/
def map (h : P.leftOrthogonal (M.obj i.castSucc)) (hu : P (U.obj i)) (f : M ⟶ N) :
    T.obj i ⟶ U.obj i :=
  (Equiv.ofBijective _ ((P.isLocal_of_leftOrthogonal_obj₁ (T.distinguished i) h)
    _ hu)).symm (f.app i.succ ≫ U.π i)

@[reassoc (attr := simp)]
lemma π_map (f : M ⟶ N) :
    T.π i ≫ T.map U i h hu f = f.app i.succ ≫ U.π i :=
  (Equiv.ofBijective _ ((P.isLocal_of_leftOrthogonal_obj₁ (T.distinguished i) h)
    _ hu)).apply_symm_apply _

/-- The projection square determines the factor map. In particular it is
independent of which class witnesses orthogonality. -/
theorem map_eq_iff (f : M ⟶ N) (g : T.obj i ⟶ U.obj i) :
    T.map U i h hu f = g ↔ T.π i ≫ g = f.app i.succ ≫ U.π i := by
  rw [← T.π_map U i h hu f, eq_comm (a := T.π i ≫ g)]
  exact (P.isLocal_of_leftOrthogonal_obj₁ (T.distinguished i) h _ hu).injective.eq_iff.symm

@[reassoc (attr := simp)]
lemma map_δ (f : M ⟶ N) :
    T.map U i h hu f ≫ U.δ i = T.δ i ≫ (f.app i.castSucc)⟦(1 : ℤ)⟧' := by
  obtain ⟨g, hg, hd⟩ := complete_distinguished_triangle_morphism _ _
    (T.distinguished i) (U.distinguished i) _ _ (f.naturality (homOfLE i.castSucc_le_succ))
  rw [(T.map_eq_iff U i h hu f g).mpr hg]
  exact hd.symm

@[simp]
lemma map_id (ht : P (T.obj i)) : T.map T i h ht (𝟙 M) = 𝟙 (T.obj i) := by
  rw [map_eq_iff]
  simp

/-- Composition on the factors can be tested using different orthogonality
classes for the two arrows. -/
lemma map_comp {Q : ObjectProperty C} [Q.IsStableUnderShiftBy (-1 : ℤ)]
    (h' : Q.leftOrthogonal (N.obj i.castSucc)) (hv : Q (V.obj i)) (hv' : P (V.obj i))
    (f : M ⟶ N) (g : N ⟶ L) :
    T.map V i h hv' (f ≫ g) = T.map U i h hu f ≫ U.map V i h' hv g := by
  rw [map_eq_iff]
  simp

end DistinguishedFactors

end CategoryTheory.ComposableArrows
