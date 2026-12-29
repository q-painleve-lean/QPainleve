/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Duality by composition on summands of finite sums

Composition with maps to E identifies maps out of E with the linear
dual on a class of objects stable under binary biproducts and retracts.
The class contains E and all objects orthogonal to E in both directions.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace CategoryTheory.Linear

variable {C : Type*} [Category* C] [Preadditive C] {R : Type*} [CommSemiring R] [Linear R C]
    {E : C} (h : Function.Bijective (algebraMap R (End E)))

/-- Where composition realizes the dual of Hom into E. -/
@[expose] def homDuality : ObjectProperty C :=
  fun X ↦ Function.Bijective (homPairingOfBijective h X)

theorem homDuality_self : homDuality h E := by
  constructor
  · intro f g he
    simpa using congrArg (fun c : R ↦ c • 𝟙 E) (LinearMap.congr_fun he (𝟙 E))
  · intro u
    refine ⟨u (𝟙 E) • 𝟙 E, ?_⟩
    ext g
    obtain ⟨c, rfl⟩ := End.exists_smul_id_eq_of_surjective h.surjective g
    rw [homPairingOfBijective_eq_iff]
    simp [smul_smul]

theorem homDuality_of_orthogonal (Y : C) [Subsingleton (Y ⟶ E)] [Subsingleton (E ⟶ Y)] :
    homDuality h Y := by
  refine ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun u ↦ ⟨0, ?_⟩⟩
  ext g
  rw [Subsingleton.elim g 0, map_zero, map_zero]

instance : (homDuality h).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    change Function.Bijective (homPairingOfBijective h Y) at hY
    constructor
    · intro a b hab
      apply (cancel_mono r.i).mp
      apply hY.injective
      ext g
      rw [homPairingOfBijective_comp, homPairingOfBijective_comp, hab]
    · intro u
      obtain ⟨v, hv⟩ := hY.surjective (u ∘ₗ Linear.leftComp R E r.i)
      refine ⟨v ≫ r.r, ?_⟩
      ext g
      rw [homPairingOfBijective_comp, hv]
      change u (r.i ≫ r.r ≫ g) = u g
      simp

instance [HasBinaryBiproducts C] : (homDuality h).IsClosedUnderBinaryProducts := by
  apply ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod
  intro X Y hX hY
  change Function.Bijective (homPairingOfBijective h X) at hX
  change Function.Bijective (homPairingOfBijective h Y) at hY
  constructor
  · intro a b hab
    apply biprod.hom_ext
    · apply hX.injective
      ext g
      rw [homPairingOfBijective_comp, homPairingOfBijective_comp, hab]
    · apply hY.injective
      ext g
      rw [homPairingOfBijective_comp, homPairingOfBijective_comp, hab]
  · intro u
    obtain ⟨x, hx⟩ := hX.surjective (u ∘ₗ Linear.leftComp R E biprod.fst)
    obtain ⟨y, hy⟩ := hY.surjective (u ∘ₗ Linear.leftComp R E biprod.snd)
    refine ⟨x ≫ biprod.inl + y ≫ biprod.inr, ?_⟩
    ext g
    rw [map_add, LinearMap.add_apply, homPairingOfBijective_comp,
      homPairingOfBijective_comp, hx, hy]
    change u (biprod.fst ≫ biprod.inl ≫ g) + u (biprod.snd ≫ biprod.inr ≫ g) = u g
    rw [← map_add, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
      biprod.total, Category.id_comp]

end CategoryTheory.Linear
