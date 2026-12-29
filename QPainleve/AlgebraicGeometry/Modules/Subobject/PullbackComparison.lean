/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image

/-! # Comparing a given subobject with the pullback of a subobject -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} (f : T ⟶ Y)
    {M N : Y.Modules} {U : Subobject M} {V : Subobject N}
    {U' : Subobject ((pullback f).obj M)} {V' : Subobject ((pullback f).obj N)}

/-- Two identifications commuting with the pullback of the inclusions
also commute with the restrictions of an ambient morphism. -/
theorem pullback_restriction_naturality
    (e : (U' : T.Modules) ≅ (pullback f).obj U)
    (e' : (V' : T.Modules) ≅ (pullback f).obj V)
    [Mono ((pullback f).map V.arrow)]
    (hp : e.hom ≫ (pullback f).map U.arrow = U'.arrow)
    (hp' : e'.hom ≫ (pullback f).map V.arrow = V'.arrow)
    (a : M ⟶ N) (b : (U : Y.Modules) ⟶ V) (b' : (U' : T.Modules) ⟶ V')
    (hb : b ≫ V.arrow = U.arrow ≫ a) (hb' : b' ≫ V'.arrow = U'.arrow ≫ (pullback f).map a) :
    b' ≫ e'.hom = e.hom ≫ (pullback f).map b := by
  apply (cancel_mono ((pullback f).map V.arrow)).mp
  rw [Category.assoc, hp', hb', Category.assoc, ← Functor.map_comp, hb, Functor.map_comp,
    ← Category.assoc, hp]

end AlgebraicGeometry.Scheme.Modules
