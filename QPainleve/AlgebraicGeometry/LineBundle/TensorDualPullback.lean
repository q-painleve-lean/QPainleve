/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.TensorDualFamily
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual

/-! # Pullback of a line normalized by a reference line -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Functor.OplaxMonoidal

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {S T : Scheme.{u}} (g : T ⟶ S) {V : InvertibleSheaf S} {W : InvertibleSheaf T}
    (e : (pullback g).obj V ≅ W)

/-- Cancelling the reference line commutes with arbitrary pullback.
The new reference may be specified up to a given isomorphism. -/
def tensorDualPullbackIso :
    tensorRight V.dual ⋙ pullback g ≅ pullback g ⋙ tensorRight W.dual := by
  let a := pullbackDualIso g V ≪≫ dualCongr e
  refine NatIso.ofComponents (fun M ↦ (Functor.Monoidal.μIso (pullback g) M V.dual).symm ≪≫
    (tensorLeft ((pullback g).obj M)).mapIso a) ?_
  intro M N b
  change (pullback g).map (b ▷ V.dual) ≫
    δ (pullback g) N V.dual ≫ (pullback g).obj N ◁ a.hom =
      (δ (pullback g) M V.dual ≫ (pullback g).obj M ◁ a.hom) ≫ (pullback g).map b ▷ W.dual
  rw [← δ_natural_left_assoc, Category.assoc, whisker_exchange]

@[simp] theorem tensorDualPullbackIso_hom_app (M : InvertibleSheaf S) :
    (tensorDualPullbackIso g e).hom.app M =
      δ (pullback g) M V.dual ≫
        (pullback g).obj M ◁ ((pullbackDualIso g V).hom ≫ (dualCongr e).hom) := by rfl

section Family

variable {I J : Type*} (φ : I → J) (L : I → InvertibleSheaf S) (K : J → InvertibleSheaf T)
    (a : ∀ i, (pullback g).obj (L i) ≅ K (φ i))

local notation "F" => Discrete.functor (fun i ↦ Discrete.mk (φ i))

/-- The change of reference is compatible with pullback of a whole
family. In particular different sections may become equal after base
change, since the map of parameters need not be injective. -/
def tensorDualFamilyPullbackIso :
    (tensorDualFamilyEquivalence L).functor ⋙ (F).prod (pullback g).core ≅
      (F).prod (pullback g).core ⋙ (tensorDualFamilyEquivalence K).functor := by
  rw [tensorDualFamilyEquivalence_functor, tensorDualFamilyEquivalence_functor]
  exact Functor.overDiscreteCompIso _ _ _ _ _ fun i ↦ (tensorDualPullbackIso g (a i)).core

end Family

end TauCeti.AlgebraicGeometry.InvertibleSheaf
