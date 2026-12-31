/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.Flat.Pi

/-! # Flat quotients by intersections of codisjoint submodules -/

public section

open LinearMap

/-- If two submodules span the ambient module and both quotients are flat
over the base ring, the quotient by their intersection is flat over it too. -/
theorem Submodule.flat_quotient_inf_of_sup_eq_top {R A M : Type*} [CommRing R] [Ring A]
    [SMul R A] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    {U V : Submodule A M} (h : U ⊔ V = ⊤)
    [Module.Flat R (M ⧸ U)] [Module.Flat R (M ⧸ V)] :
    Module.Flat R (M ⧸ (U ⊓ V)) := by
  have hs : Function.Surjective (U.mkQ.prod V.mkQ) := by
    rw [← range_eq_top, range_prod_eq (by rwa [Submodule.ker_mkQ, Submodule.ker_mkQ]),
      Submodule.range_mkQ, Submodule.range_mkQ, Submodule.prod_top]
  rw [← show (U.mkQ.prod V.mkQ).ker = U ⊓ V by rw [ker_prod, Submodule.ker_mkQ,
    Submodule.ker_mkQ]]
  exact Module.Flat.of_linearEquiv ((quotKerEquivOfSurjective _ hs).restrictScalars R)
