/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-! # Relative flatness of finite locally free sheaves -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} {M : X.Modules}

/-- A finite locally free sheaf is flat over any base over which its
scheme is flat. -/
theorem isFlatOver_of_isFiniteLocallyFree (π : X ⟶ S) [Flat π]
    (h : isFiniteLocallyFree X M) : M.IsFlatOver π := by
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X := ⟨_, h⟩
  have (x : X) : Module.Free (X.presheaf.stalk x) (E.obj.presheaf.stalk x) :=
    E.free_stalk x
  exact IsFlatOver.of_flat (M := E.obj) π

end AlgebraicGeometry.Scheme.Modules
