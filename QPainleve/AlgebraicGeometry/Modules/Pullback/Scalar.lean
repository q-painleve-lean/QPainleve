/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Linear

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

namespace AlgebraicGeometry.Scheme.Modules

variable {R S : Type u} [CommRing R] [CommRing S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    {g : Y ⟶ X} {φ : R →+* S}

/-- Pullback carries multiplication by a base scalar to multiplication by its image. -/
theorem pullback_map_smul_of_comp_eq
    (h : g ≫ X ↘ Spec (.of R) = Y ↘ Spec (.of S) ≫ Spec.map (CommRingCat.ofHom φ))
    {M N : X.Modules} (r : R) (f : M ⟶ N) :
    (pullback g).map (r • f) = φ r • (pullback g).map f := by
  rw [smul_eq_comp_globalSectionsSmul, Functor.map_comp, pullback_map_globalSectionsSmul,
    Scheme.Hom.appTop_baseRingToGlobalSections_of_comp_eq h, smul_eq_comp_globalSectionsSmul]

end AlgebraicGeometry.Scheme.Modules
