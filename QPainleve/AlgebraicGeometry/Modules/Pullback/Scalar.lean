/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! # Relative scalar multiplication in a commuting square -/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.CommSq

variable {X Y S T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

/-- In a commuting square the two restrictions of a global function agree. -/
theorem appTop_apply (H : CommSq p q f g) (r : Γ(S, ⊤)) :
    p.appTop (f.appTop r) = q.appTop (g.appTop r) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, H.w,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- A commuting square transports scalars by the map on functions,
even when the base change is not flat. -/
theorem pullback_map_globalSectionsSmul (H : CommSq p q f g)
    (M : X.Modules) (r : Γ(S, ⊤)) :
    (pullback p).map (globalSectionsSmul M (f.appTop r)) =
      globalSectionsSmul ((pullback p).obj M) (q.appTop (g.appTop r)) := by
  rw [Scheme.Modules.pullback_map_globalSectionsSmul, H.appTop_apply]

end CategoryTheory.CommSq
