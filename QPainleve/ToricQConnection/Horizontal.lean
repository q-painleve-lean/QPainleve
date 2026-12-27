/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Charpoly.Semilinear
public import TauCeti.RingTheory.LaurentSeries.RatFunc
public import QPainleve.LinearAlgebra.End.SemilinearCentralizer

/-!
# Horizontal endomorphisms of a rational q-difference module

For a shift of infinite order the characteristic polynomial of a horizontal
endomorphism has constant coefficients. Over an algebraically closed constant
field the semilinear centralizer gives the scalar endomorphism assertion
of §3.3 for a simple module.
-/

public section

open scoped RatFunc Polynomial
open Module Polynomial

namespace QPainleve.ToricQConnection

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module (RatFunc K) V]
  [FiniteDimensional (RatFunc K) V] {q : Kˣ}
  {F : V ≃ₛₗ[((TauCeti.RatFunc.rescale q).toRingEquiv : RatFunc K →+* RatFunc K)] V}
  {f : End (RatFunc K) V}

/-- All coefficients of a horizontal characteristic polynomial descend to constants. -/
theorem charpoly_mem_lifts_of_horizontal (hq : ¬IsOfFinOrder q) (h : Function.Commute F f) :
    f.charpoly ∈ Polynomial.lifts RatFunc.C := by
  exact Function.Commute.charpoly_mem_lifts_of_semilinear (F := F) (f := f) RatFunc.C
    (fun x hx ↦ (RatFunc.rescale_eq_self_iff_mem_range_C hq x).mp hx) h

/-- Schur's lemma for a simple rational difference module over algebraically
closed constants. Simplicity is expressed by the absence of proper nonzero
shift-stable rational subspaces. -/
theorem exists_eq_smul_one_of_horizontal [IsAlgClosed K] (hq : ¬IsOfFinOrder q)
    (hs : ∀ W : Submodule (RatFunc K) V, Set.MapsTo F W W → W = ⊥ ∨ W = ⊤)
    (h : Function.Commute F f) : ∃ c : K, f = RatFunc.C c • (1 : End (RatFunc K) V) := by
  exact Function.Commute.exists_eq_smul_one_of_semilinear (F := F) (f := f) RatFunc.C
    (RatFunc.rescale_eq_self_iff_mem_range_C hq) hs h

end QPainleve.ToricQConnection
