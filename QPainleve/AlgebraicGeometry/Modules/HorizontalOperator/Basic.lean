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
def horizontalOperatorAddMonoidHom :
    ((P).obj M ⟶ (P).obj N) →+ ((P).obj (M ⊗ L) ⟶ (P).obj ((pullback σ).obj N)) where
  toFun g := (show (P).obj (M ⊗ L) ⟶ (P).obj ((pullback σ).obj N) from
    (P).map a ≫ pullHomMapObj (F := modulesPseudofunctor) σ g τ p p sq.w sq.w) -
    (δ (P) M L ≫ (g ▷ (P).obj L) ≫ μ (P) N L) ≫ (P).map b
  map_zero' := by simp [pullHomMapObj_eq_pullbackCompIsoOfCommSq sq]
  map_add' g h := by
    simp only [pullHomMapObj_eq_pullbackCompIsoOfCommSq sq, Functor.map_add,
      MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]
    abel

/-- Evaluate the operator with the shift expressed by descent of module maps. -/
theorem horizontalOperatorAddMonoidHom_apply (g : (P).obj M ⟶ (P).obj N) :
    horizontalOperatorAddMonoidHom sq a b g =
      (show (P).obj (M ⊗ L) ⟶ (P).obj ((pullback σ).obj N) from
        (P).map a ≫ pullHomMapObj (F := modulesPseudofunctor) σ g τ p p sq.w sq.w) -
      (δ (P) M L ≫ (g ▷ (P).obj L) ≫ μ (P) N L) ≫ (P).map b := by rfl

/-- Vanishing of the additive operator expresses horizontality without a base ring. -/
@[simp] theorem horizontalOperatorAddMonoidHom_eq_zero_iff (g : (P).obj M ⟶ (P).obj N) :
    horizontalOperatorAddMonoidHom sq a b g = 0 ↔ IsClearedHorizontal sq a b g := by
  exact sub_eq_zero

/-- The horizontal equation as a square between the tensor and pullback functors. -/
theorem isClearedHorizontal_iff_commSq (g : (P).obj M ⟶ (P).obj N) :
    IsClearedHorizontal sq a b g ↔
      CommSq (μ (P) M L ≫ (P).map a ≫ (pullbackCompIsoOfCommSq sq).inv.app M)
        (g ▷ (P).obj L) ((pullback τ).map g)
        (μ (P) N L ≫ (P).map b ≫ (pullbackCompIsoOfCommSq sq).inv.app N) := by
  rw [isClearedHorizontal_iff, pullHomMapObj_eq_pullbackCompIsoOfCommSq sq]
  change ((P).map a ≫ (pullbackCompIsoOfCommSq sq).inv.app M ≫
    (pullback τ).map g ≫ (pullbackCompIsoOfCommSq sq).hom.app N =
    (δ (P) M L ≫ (g ▷ (P).obj L) ≫ μ (P) N L) ≫ (P).map b) ↔ _
  rw [← cancel_epi (μ (P) M L), ← cancel_mono ((pullbackCompIsoOfCommSq sq).inv.app N)]
  simp only [Category.assoc, Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id,
    Functor.Monoidal.μ_δ_assoc]
  exact ⟨fun h ↦ ⟨by simpa only [Category.assoc] using h⟩,
    fun h ↦ by simpa only [Category.assoc] using h.w⟩

namespace IsClearedHorizontal

/-- The identity respects any cleared map. -/
@[simp] theorem id : IsClearedHorizontal sq a a (𝟙 _) := by
  rw [isClearedHorizontal_iff_commSq, id_whiskerRight, CategoryTheory.Functor.map_id]
  exact ⟨by simp⟩

/-- The zero map is horizontal. -/
@[simp] theorem zero : IsClearedHorizontal sq a b 0 :=
  (horizontalOperatorAddMonoidHom_eq_zero_iff sq a b _).mp (map_zero _)

variable {sq a b} {g h : (pullback p).obj M ⟶ (pullback p).obj N}

/-- Horizontal maps compose. -/
theorem comp {D : X.Modules} {c : D ⊗ L ⟶ (pullback σ).obj D}
    {f : (P).obj N ⟶ (P).obj D} (hg : IsClearedHorizontal sq a b g)
    (hf : IsClearedHorizontal sq b c f) : IsClearedHorizontal sq a c (g ≫ f) := by
  rw [isClearedHorizontal_iff_commSq, comp_whiskerRight, Functor.map_comp]
  exact ((isClearedHorizontal_iff_commSq sq a b g).mp hg).vert_comp
    ((isClearedHorizontal_iff_commSq sq b c f).mp hf)

/-- Inverting a horizontal isomorphism preserves horizontality. -/
theorem inv [IsIso g] (hg : IsClearedHorizontal sq a b g) :
    IsClearedHorizontal sq b a (CategoryTheory.inv g) := by
  rw [isClearedHorizontal_iff_commSq]
  exact CommSq.vert_inv (g := whiskerRightIso (asIso g) ((P).obj L))
    (h := (pullback τ).mapIso (asIso g)) ((isClearedHorizontal_iff_commSq sq a b g).mp hg)

/-- The sum of horizontal maps is horizontal. -/
theorem add (hg : IsClearedHorizontal sq a b g) (hh : IsClearedHorizontal sq a b h) :
    IsClearedHorizontal sq a b (g + h) := by
  rw [← horizontalOperatorAddMonoidHom_eq_zero_iff] at *
  rw [map_add, hg, hh, add_zero]

/-- The negative of a horizontal map is horizontal. -/
theorem neg (hg : IsClearedHorizontal sq a b g) : IsClearedHorizontal sq a b (-g) := by
  rw [← horizontalOperatorAddMonoidHom_eq_zero_iff] at *
  rw [map_neg, hg, neg_zero]

/-- The difference of horizontal maps is horizontal. -/
theorem sub (hg : IsClearedHorizontal sq a b g) (hh : IsClearedHorizontal sq a b h) :
    IsClearedHorizontal sq a b (g - h) := by
  rw [sub_eq_add_neg]
  exact hg.add hh.neg

end IsClearedHorizontal

/-- The additive horizontal operator is linear over any base fixed by the shift. -/
def horizontalOperator :
    ((P).obj M ⟶ (P).obj N) →ₗ[R] ((P).obj (M ⊗ L) ⟶ (P).obj ((pullback σ).obj N)) where
  toFun := horizontalOperatorAddMonoidHom sq a b
  map_add' := map_add (horizontalOperatorAddMonoidHom sq a b)
  map_smul' r g := by
    rw [horizontalOperatorAddMonoidHom_apply, horizontalOperatorAddMonoidHom_apply]
    have hτ : (pullback τ).map (r • g) = r • (pullback τ).map g := by
      simpa only [RingHom.id_apply] using pullback_map_smul_of_comp_eq
        (g := τ) (φ := RingHom.id R)
        (by rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, HomIsOver.comp_over]) r g
    have hL : (r • g) ▷ (P).obj L = r • (g ▷ (P).obj L) := by
      rw [smul_eq_comp_globalSectionsSmul, comp_whiskerRight,
        globalSectionsSmul_whiskerRight, smul_eq_comp_globalSectionsSmul]
    simp only [pullHomMapObj_eq_pullbackCompIsoOfCommSq sq, RingHom.id_apply, hτ, hL,
      Linear.comp_smul, Linear.smul_comp, smul_sub]

/-- Forgetting the scalar structure recovers the additive operator. -/
@[simp] theorem horizontalOperator_toAddMonoidHom :
    (horizontalOperator R sq a b).toAddMonoidHom = horizontalOperatorAddMonoidHom sq a b := by rfl

/-- Evaluate the operator with the shift expressed by descent of module maps. -/
theorem horizontalOperator_apply (g : (P).obj M ⟶ (P).obj N) :
    horizontalOperator R sq a b g =
      (show (P).obj (M ⊗ L) ⟶ (P).obj ((pullback σ).obj N) from
        (P).map a ≫ pullHomMapObj (F := modulesPseudofunctor) σ g τ p p sq.w sq.w) -
      (δ (P) M L ≫ (g ▷ (P).obj L) ≫ μ (P) N L) ≫ (P).map b := by rfl

/-- The linear operator vanishes precisely on cleared horizontal maps. -/
@[simp] theorem horizontalOperator_eq_zero_iff (g : (P).obj M ⟶ (P).obj N) :
    horizontalOperator R sq a b g = 0 ↔ IsClearedHorizontal sq a b g :=
  horizontalOperatorAddMonoidHom_eq_zero_iff sq a b g

/-- A map lies in the kernel precisely when the two composites agree. -/
@[simp↓]
theorem mem_ker_horizontalOperator_iff (g : (P).obj M ⟶ (P).obj N) :
    g ∈ LinearMap.ker (horizontalOperator R sq a b) ↔
      IsClearedHorizontal sq a b g := by
  rw [LinearMap.mem_ker, horizontalOperator_apply, sub_eq_zero, isClearedHorizontal_iff]
  rfl

variable {R sq a b}

/-- Scalars from a base fixed by the shift preserve cleared horizontality. -/
theorem IsClearedHorizontal.smul {g : (P).obj M ⟶ (P).obj N}
    (hg : IsClearedHorizontal sq a b g) (r : R) : IsClearedHorizontal sq a b (r • g) := by
  rw [← mem_ker_horizontalOperator_iff R] at hg ⊢
  exact Submodule.smul_mem _ r hg

end AlgebraicGeometry.Scheme.Modules
