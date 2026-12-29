/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.ResidueField

/-! # The geometric graph-line condition -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (M : X.Modules) (f : X ⟶ S)

/-- Each geometric fibre is a line on a section of the fibre projection.
No choices of sections are part of the family. -/
abbrev HasGeometricGraphLines : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
    ∃ (σ : SplitEpi (Limits.pullback.snd f g)) (L : InvertibleSheaf (Spec (.of K))),
      Nonempty ((pullback (Limits.pullback.fst f g)).obj M ≅
        (pushforward σ.section_).obj L.obj)

end AlgebraicGeometry.Scheme.Modules
