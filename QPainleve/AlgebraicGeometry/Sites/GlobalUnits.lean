/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc
import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Detecting equality and invertibility on a covering of the big site

Global functions act faithfully on the structure sheaf, and their action is
invertible precisely for units. Both conditions can be tested after pullback
along a covering family for any topology coarser than fpqc.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme

open Modules

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ fpqcTopology)
    {ι : Type*} {Y : ι → Over S} (hY : (J.over S).CoversTop Y)

include hJ hY

/-- Global units agree if they agree on each member of a covering family. -/
theorem units_ext_of_coversTop {x y : Γ(S, ⊤)ˣ}
    (h : ∀ i, Units.map (Y i).hom.appTop.hom.toMonoidHom x =
      Units.map (Y i).hom.appTop.hom.toMonoidHom y) : x = y := by
  apply Units.ext
  apply globalSectionsSmul_injective (𝟙_ S.Modules)
  refine Modules.Hom.ext_of_coversTop hJ _ _ hY fun i ↦ ?_
  rw [pullback_map_globalSectionsSmul, pullback_map_globalSectionsSmul]
  exact congrArg (fun z : Γ((Y i).left, ⊤)ˣ ↦
    globalSectionsSmul ((pullback (Y i).hom).obj (𝟙_ S.Modules)) ↑z) (h i)

/-- A global function is a unit if its pullback to every member of a covering family is. -/
theorem isUnit_of_coversTop {x : Γ(S, ⊤)} (h : ∀ i, IsUnit ((Y i).hom.appTop.hom x)) :
    IsUnit x := by
  let e := globalSectionsActionRingEquiv (𝟙_ S.Modules)
  rw [← isUnit_map_iff e x, show e x = End.of (globalSectionsSmul (𝟙_ S.Modules) x) from
    globalSectionsActionRingEquiv_apply _ _, isUnit_iff_isIso]
  let f (i : ι) := (Y i).hom
  refine Modules.Hom.isIso_of_fpqc _ f (hJ _ ((J.coversTop_over_mk_iff f).mp hY)) fun i ↦ ?_
  rw [pullback_map_globalSectionsSmul]
  exact isIso_globalSectionsSmul_of_isUnit _ (h i)

end AlgebraicGeometry.Scheme
