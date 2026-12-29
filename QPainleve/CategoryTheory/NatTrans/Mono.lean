/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.EpiMono

/-! # Monomorphisms in diagrams -/

public section

namespace CategoryTheory.NatTrans

/-- A monic arrow restricts to a monic arrow if the component at the source is monic. -/
theorem mono_map_of_mono_app {J C : Type*} [Category* J] [Category* C]
    {X Y : J ⥤ C} (f : Y ⟶ X) {k l : J} (a : k ⟶ l)
    [Mono (f.app k)] [Mono (X.map a)] : Mono (Y.map a) :=
  mono_of_mono_fac (f.naturality a)

end CategoryTheory.NatTrans
