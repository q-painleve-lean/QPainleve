/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-! # Flat pullback preserves complexes with quasi-coherent cohomology -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry

universe u v w

namespace TauCeti.AlgebraicGeometry.Coherent.DQCoh

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {K : DerivedCategory X.Modules}

/-- Pullback along a flat map preserves quasi-coherence of cohomology in every degree. -/
theorem mapDerivedCategory_pullback (hK : DQCoh X K) (f : Y ⟶ X) [Flat f] :
    DQCoh Y ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) := by
  rw [mem_iff] at hK ⊢
  exact (homologyIn_iff (P := Scheme.Modules.isQuasicoherent Y) _).mp
    (homologyIn_mapDerivedCategory_obj (P := Scheme.Modules.isQuasicoherent X)
      (Scheme.Modules.pullback f) (fun M (_ : M.IsQuasicoherent) ↦
        Scheme.Modules.isQuasicoherent_pullback f M) ((homologyIn_iff K).mpr hK))

end TauCeti.AlgebraicGeometry.Coherent.DQCoh
