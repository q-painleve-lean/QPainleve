/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.PullHom
public import TauCeti.AlgebraicGeometry.Modules.Linear
import QPainleve.AlgebraicGeometry.Modules.Pullback.Scalar
import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSections

/-!
# The linear operator for twisted horizontal maps

For maps from the twists of two modules to their pullbacks by an endomorphism,
subtract the two paths around the horizontal square after equivariant base
change. The resulting operator is linear over any affine base fixed by the
new endomorphism. The twist can be any module on the original scheme.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Descent Pseudofunctor
open Functor.OplaxMonoidal Functor.LaxMonoidal

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {p : Y ⟶ X}
    (R : Type u) [CommRing R] [Y.Over (Spec (.of R))] [τ.IsOver (Spec (.of R))]
    (sq : CommSq τ p p σ) {M N L : X.Modules}
    (a : M ⊗ L ⟶ (pullback σ).obj M) (b : N ⊗ L ⟶ (pullback σ).obj N)

local notation "P" => pullback p

/-- The two paths around the horizontal square agree after pullback. The twist
is an arbitrary module, and no affine base is needed for this condition. -/
def IsClearedHorizontal (g : (P).obj M ⟶ (P).obj N) : Prop :=
  (P).map a ≫ pullHomMapObj (F := modulesPseudofunctor) σ g τ p p sq.w sq.w =
    (δ (P) M L ≫ (g ▷ (P).obj L) ≫ μ (P) N L) ≫ (P).map b

/-- Expand the cleared horizontal equation in terms of the two composites. -/
theorem isClearedHorizontal_iff (g : (P).obj M ⟶ (P).obj N) :
    IsClearedHorizontal sq a b g ↔
      (P).map a ≫ pullHomMapObj (F := modulesPseudofunctor) σ g τ p p sq.w sq.w =
        (δ (P) M L ≫ (g ▷ (P).obj L) ≫ μ (P) N L) ≫ (P).map b := Iff.rfl

/-- Difference of the two composites in the horizontal square, evaluated on
an arbitrary morphism of the pulled-back modules. -/
def horizontalOperator :
    ((P).obj M ⟶ (P).obj N) →ₗ[R] ((P).obj (M ⊗ L) ⟶ (P).obj ((pullback σ).obj N)) where
  toFun g := (show (P).obj (M ⊗ L) ⟶ (P).obj ((pullback σ).obj N) from
    (P).map a ≫ pullHomMapObj (F := modulesPseudofunctor) σ g τ p p sq.w sq.w) -
    (δ (P) M L ≫ (g ▷ (P).obj L) ≫ μ (P) N L) ≫ (P).map b
  map_add' g h := by
    simp only [pullHomMapObj_eq_pullbackCompIsoOfCommSq sq, Functor.map_add,
      MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]
    abel
  map_smul' r g := by
    have hτ : (pullback τ).map (r • g) = r • (pullback τ).map g := by
      simpa only [RingHom.id_apply] using pullback_map_smul_of_comp_eq
        (g := τ) (φ := RingHom.id R)
        (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, HomIsOver.comp_over]) r g
    have hL : (r • g) ▷ (P).obj L = r • (g ▷ (P).obj L) := by
      rw [smul_eq_comp_globalSectionsSmul, comp_whiskerRight,
        globalSectionsSmul_whiskerRight, smul_eq_comp_globalSectionsSmul]
    simp only [pullHomMapObj_eq_pullbackCompIsoOfCommSq sq, RingHom.id_apply, hτ, hL,
      Linear.comp_smul, Linear.smul_comp, smul_sub]

/-- Evaluate the operator with the shift expressed by descent of module maps. -/
@[simp] theorem horizontalOperator_apply (g : (P).obj M ⟶ (P).obj N) :
    horizontalOperator R sq a b g =
      (show (P).obj (M ⊗ L) ⟶ (P).obj ((pullback σ).obj N) from
        (P).map a ≫ pullHomMapObj (F := modulesPseudofunctor) σ g τ p p sq.w sq.w) -
      (δ (P) M L ≫ (g ▷ (P).obj L) ≫ μ (P) N L) ≫ (P).map b := by rfl

/-- A map lies in the kernel precisely when the two composites agree. -/
@[simp↓]
theorem mem_ker_horizontalOperator_iff (g : (P).obj M ⟶ (P).obj N) :
    g ∈ LinearMap.ker (horizontalOperator R sq a b) ↔
      IsClearedHorizontal sq a b g := by
  rw [LinearMap.mem_ker, horizontalOperator_apply, sub_eq_zero, isClearedHorizontal_iff]
  rfl

end AlgebraicGeometry.Scheme.Modules
