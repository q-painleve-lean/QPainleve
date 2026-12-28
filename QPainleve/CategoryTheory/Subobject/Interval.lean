/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! # Extension-closed properties of finite filtration intervals -/

public section

open CategoryTheory.Subobject CategoryTheory.Limits

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [Abelian C] (Q : ObjectProperty C)
  [Q.ContainsZero] [Q.IsClosedUnderExtensions]

/-- An extension-closed property containing zero passes from consecutive
subquotients of a decreasing filtration to all its finite intervals. -/
theorem prop_cokernel_ofLE_of_covBy {M : C} {L : Type*} [PartialOrder L] [LocallyFiniteOrder L]
    {P : L → Subobject M} (ha : Antitone P)
    {l c : L} (hg : ∀ i j, l ≤ i → j ≤ c → ∀ h : i ⋖ j, Q (cokernel (ofLE _ _ (ha h.le))))
    (h : l ≤ c) : Q (cokernel (ofLE _ _ (ha h))) := by
  have hc := le_iff_reflTransGen_covBy.mp h
  induction hc with
  | refl =>
    have := Q.isClosedUnderIsomorphisms_of_isClosedUnderExtensions
    rw [ofLE_refl]
    exact Q.prop_of_isZero (isZero_cokernel_of_epi _)
  | @tail i j hi hij ih =>
    have hli := le_iff_reflTransGen_covBy.mpr hi
    rw [← ofLE_comp_ofLE _ (P i) _ (ha hij.le) (ha hli)]
    exact Q.prop_X₂_of_shortExact (TauCeti.cokernelCompSequence_shortExact _ _)
      (hg i j hli le_rfl hij) (ih (fun u v hu hv ↦ hg u v hu (hv.trans hij.le)) hli)

end CategoryTheory.ObjectProperty
