/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Tensor
-- The body of frameTensor is private to the upstream module.
import all TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Tensor

/-!
# Coherence for tensor products of frames

Tensoring local frames respects the associator, both unitors and the braiding
of the original modules via the monoidal structure of pullback.
-/

public section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S T : Scheme.{u}} (h : T ⟶ S) {M N L : S.Modules}
  (a : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj M)
  (b : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj N)
  (c : (pullback h).obj (𝟙_ S.Modules) ⟶ (pullback h).obj L)

-- Compute after transporting the source unit through the monoidal structure of pullback.
private lemma frameTensor_eq :
    frameTensor h a b = η (pullback h) ≫ (λ_ (𝟙_ T.Modules)).inv ≫
      ((ε (pullback h) ≫ a) ⊗ₘ (ε (pullback h) ≫ b)) ≫ μ (pullback h) M N := by
  simp only [frameTensor, Functor.Monoidal.map_leftUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  rw [← tensorHom_comp_tensorHom_assoc, tensorHom_def'_assoc (ε _) (ε _),
    ← leftUnitor_inv_naturality_assoc, Functor.Monoidal.η_ε_assoc]

/-- Mapping the first factor of a tensor frame postcomposes the first frame. -/
@[reassoc] theorem frameTensor_whiskerRight (f : M ⟶ L) :
    frameTensor h a b ≫ (pullback h).map (f ▷ N) =
      frameTensor h (a ≫ (pullback h).map f) b := by
  simpa using (frameTensor_comp_pullback_map h a b f (𝟙 N)).symm

/-- Mapping the second factor of a tensor frame postcomposes the second frame. -/
@[reassoc] theorem frameTensor_whiskerLeft (f : N ⟶ L) :
    frameTensor h a b ≫ (pullback h).map (M ◁ f) =
      frameTensor h a (b ≫ (pullback h).map f) := by
  simpa using (frameTensor_comp_pullback_map h a b (𝟙 M) f).symm

/-- The identity frame acts on the left through the left unitor. -/
@[reassoc (attr := simp)] theorem frameTensor_leftUnitor :
    frameTensor h (𝟙 _) a ≫ (pullback h).map (λ_ M).hom = a := by
  simp only [frameTensor_eq, Category.assoc, Category.comp_id,
    ← tensorUnit_whiskerLeft_comp_leftUnitor_hom, leftUnitor_naturality,
    Iso.inv_hom_id_assoc, Functor.Monoidal.η_ε_assoc]

/-- The identity frame acts on the right through the right unitor. -/
@[reassoc (attr := simp)] theorem frameTensor_rightUnitor :
    frameTensor h a (𝟙 _) ≫ (pullback h).map (ρ_ M).hom = a := by
  simp only [frameTensor_eq, Category.assoc, Category.comp_id,
    ← whiskerRight_tensorUnit_comp_rightUnitor_hom, rightUnitor_naturality,
    ← unitors_equal, Iso.inv_hom_id_assoc, Functor.Monoidal.η_ε_assoc]

/-- Swapping two tensor factors exchanges the two frames. -/
@[reassoc] theorem frameTensor_braiding :
    frameTensor h a b ≫ (pullback h).map (β_ M N).hom = frameTensor h b a := by
  simp only [frameTensor_eq, Category.assoc, Functor.LaxBraided.braided,
    BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left_assoc,
    Iso.inv_hom_id_assoc, ← unitors_inv_equal]

/-- The pullback of the associator reassociates three frames. -/
@[reassoc] theorem frameTensor_assoc :
    frameTensor h (frameTensor h a b) c ≫ (pullback h).map (α_ M N L).hom =
      frameTensor h a (frameTensor h b c) := by
  simp only [frameTensor_eq, Category.assoc, Functor.Monoidal.ε_η_assoc]
  -- Move the associator past the monoidal structure maps, then past the three frames.
  rw [tensorHom_def' (_ ≫ _ ≫ _) _, tensorHom_def _ (_ ≫ _ ≫ _)]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, μ_whiskerRight_comp_μ_assoc]
  rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id,
    ← whiskerLeft_comp_assoc, ← tensorHom_def'_assoc, tensorHom_comp_whiskerRight_assoc,
    ← whiskerRight_comp_tensorHom_assoc, associator_naturality_assoc,
    ← leftUnitor_tensor_inv_assoc, tensorHom_def_assoc (ε _ ≫ a),
    ← comp_whiskerRight_assoc]
  -- Exchange the two independent arrows on the right and use naturality of the unitor.
  conv_rhs => rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

end AlgebraicGeometry.Scheme.Modules
