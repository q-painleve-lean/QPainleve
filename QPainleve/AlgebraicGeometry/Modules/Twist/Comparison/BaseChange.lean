/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Comparison.Basic
public import QPainleve.AlgebraicGeometry.Modules.Twist.BaseChange

/-!
# Pulling back a rescaling of the weight spaces

A rescaling by a cochain commutes with change of base and transport
of weights whenever the two cochains match under pullback.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative TauCeti
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {M : Type} [AddMonoid M] [DecidableEq M] {X Y : Scheme.{u}}
    {L : Discrete M ⥤ Y.Modules} [L.LaxMonoidal]
    {K : Discrete M ⥤ X.Modules} [K.LaxMonoidal]
    (a b : Multiplicative M → Multiplicative M → Γ(Y, ⊤)ˣ) [IsFactorSet a] [IsFactorSet b]
    (a' b' : Multiplicative M → Multiplicative M → Γ(X, ⊤)ˣ) [IsFactorSet a'] [IsFactorSet b']
    (c : Multiplicative M → Γ(Y, ⊤)ˣ) (c' : Multiplicative M → Γ(X, ⊤)ˣ)
    (hc : ∀ i j, a i j * c (i * j) = b i j * (c i * c j))
    (hc' : ∀ i j, a' i j * c' (i * j) = b' i j * (c' i * c' j))
    {f : X ⟶ Y} (ha : ∀ i j, f.appTop (a i j) = (a' i j : Γ(X, ⊤)))
    (hb : ∀ i j, f.appTop (b i j) = (b' i j : Γ(X, ⊤)))
    (h : ∀ i, f.appTop (c i) = (c' i : Γ(X, ⊤)))
    (τ : K ⟶ L ⋙ pullback f) [NatTrans.IsMonoidal τ]

include h in
/-- The rescaling square for the canonical pullback comparison. -/
@[reassoc] theorem twistedTotalIsoOfCoboundary_pullback :
    (pullbackTwistedTotalIso L a f a' ha).inv ≫
      (pullback f).mapMon.map (twistedTotalIsoOfCoboundary L a b c hc).hom =
      (twistedTotalIsoOfCoboundary (L ⋙ pullback f) a' b' c' hc').hom ≫
        (pullbackTwistedTotalIso L b f b' hb).inv := by
  ext1
  apply GradedObject.total_hom_ext (X := (twist (L ⋙ pullback f) a').gradedMon.X)
  intro i
  erw [Mon.comp_hom, Mon.comp_hom, ιTwistedTotal_pullbackTwistedTotalIso_inv_assoc,
    ιTwistedTotal_isoOfCoboundary_hom_assoc, ιTwistedTotal_pullbackTwistedTotalIso_inv,
    ← (pullback f).map_comp, ιTwistedTotal_isoOfCoboundary_hom,
    Functor.map_comp, pullback_map_globalSectionsSmul, h]
  rfl

include h in
/-- The algebra square for a change of weights, base and factor set. -/
@[reassoc] theorem twistedTotalIsoOfCoboundary_baseChange :
    twistedTotalBaseChange a a' ha τ ≫
      (pullback f).mapMon.map (twistedTotalIsoOfCoboundary L a b c hc).hom =
      (twistedTotalIsoOfCoboundary K a' b' c' hc').hom ≫ twistedTotalBaseChange b b' hb τ := by
  rw [twistedTotalBaseChange_eq, twistedTotalBaseChange_eq]
  have hτ := CommSq.mk (twistedTotalIsoOfCoboundary_naturality K a' b' c' hc' τ)
  have hp := CommSq.mk (twistedTotalIsoOfCoboundary_pullback (L := L) a b a' b' c c' hc hc' ha hb h)
  exact (hτ.horiz_comp hp).w

end AlgebraicGeometry.Scheme.Modules
