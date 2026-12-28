/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.BaseChange

/-!
# Detecting compatibility of homogeneous sections after base change

A weight space is a split summand even when the pulled-back algebra
is defined over a nonflat extension of the base scheme.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Multiplicative TauCeti
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {M : Type} [AddMonoid M] [DecidableEq M] {X Y : Scheme.{u}}
    {L : Discrete M ⥤ Y.Modules} [L.LaxMonoidal]
    {K : Discrete M ⥤ X.Modules} [K.LaxMonoidal]
    (a : Multiplicative M → Multiplicative M → Γ(Y, ⊤)ˣ) [IsFactorSet a]
    (b : Multiplicative M → Multiplicative M → Γ(X, ⊤)ˣ) [IsFactorSet b]
    {f : X ⟶ Y} (h : ∀ i j, f.appTop (a i j) = (b i j : Γ(X, ⊤)))
    (τ : K ⟶ L ⋙ pullback f) [NatTrans.IsMonoidal τ]

/-- Comparison of two homogeneous morphisms can be checked in the total algebra. -/
theorem ιTwistedTotal_baseChange_eq_iff (m : M) {U : X.Modules}
    (s : U ⟶ K.obj ⟨m⟩) (t : U ⟶ (pullback f).obj (L.obj ⟨m⟩)) :
    (s ≫ ιTwistedTotal K b m) ≫ (twistedTotalBaseChange a b h τ).hom =
      t ≫ (pullback f).map (ιTwistedTotal L a m) ↔ s ≫ τ.app ⟨m⟩ = t := by
  have : IsSplitMono (ιTwistedTotal L a m) := ιTwistedTotal_isSplitMono L a m
  erw [Category.assoc, ιTwistedTotal_baseChange, ← Category.assoc]
  exact cancel_mono ((pullback f).map (ιTwistedTotal L a m))

/-- Preservation of normalized sections detects preservation of evaluations. -/
theorem ιTwistedTotal_baseChange_normalized_iff (m : M)
    (p : L.obj ⟨m⟩ ≅ 𝟙_ Y.Modules) (r : K.obj ⟨m⟩ ≅ 𝟙_ X.Modules) :
    (r.inv ≫ ιTwistedTotal K b m) ≫ (twistedTotalBaseChange a b h τ).hom =
      ε (pullback f) ≫ (pullback f).map (p.inv ≫ ιTwistedTotal L a m) ↔
      τ.app ⟨m⟩ ≫ (pullback f).map p.hom = r.hom ≫ ε (pullback f) := by
  erw [Functor.map_comp, ← Category.assoc (ε _), ιTwistedTotal_baseChange_eq_iff,
    Iso.inv_comp_eq, ← Category.assoc]
  exact Iso.eq_comp_inv ((pullback f).mapIso p)

end AlgebraicGeometry.Scheme.Modules
