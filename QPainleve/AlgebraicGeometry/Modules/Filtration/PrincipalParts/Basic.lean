/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.Modules.Subobject.Flat.Quotient
public import QPainleve.AlgebraicGeometry.Modules.Flat.Extensions
public import QPainleve.CategoryTheory.Subobject.Interval
public import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Int

/-! # Flat principal parts and universal injectivity from flat grades

For an exhaustive filtration with flat grades, the quotient by any step is
a directed union of flat intervals. Thus the product of principal parts
over finitely many filtrations is flat. Over the identity this gives
universal injectivity of each step, even for nonflat base changes.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {X S : Scheme.{u}} {M : X.Modules} {π : X ⟶ S} {L : Type*}

section Intervals

variable [Preorder L] [IsCodirectedOrder L] {P : L → Subobject M}

/-- Only intervals ending at the specified denominator need be flat. -/
theorem isFlatOver_cokernel_of_intervals (ha : Antitone P) (he : ⨆ l, P l = ⊤)
    (c : L) (hf : ∀ l (h : l ≤ c), IsFlatOver (cokernel (ofLE _ _ (ha h))) π) :
    IsFlatOver (cokernel (P c).arrow) π := by
  refine IsFlatOver.quotient_of_intervals (V := fun l : Set.Iic c ↦ P l)
    (fun l ↦ ha l.property) ?_ ?_ (fun l ↦ hf l l.property)
  · intro i j
    obtain ⟨k, hi, hj⟩ := exists_le_le i.val j.val
    exact ⟨⟨k, hi.trans i.property⟩, ha hi, ha hj⟩
  · apply top_unique
    rw [← he]
    refine iSup_le fun l ↦ ?_
    obtain ⟨k, hl, hc⟩ := exists_le_le l c
    exact le_iSup_of_le (⟨k, hc⟩ : Set.Iic c) (ha hl)

end Intervals

variable [PartialOrder L] [IsCodirectedOrder L] [LocallyFiniteOrder L]

/-- Flatness of principal parts follows from that of the consecutive grades. -/
theorem isFlatOver_cokernel_of_grades {P : L → Subobject M} (ha : Antitone P)
    (he : ⨆ l, P l = ⊤) (c : L)
    (hg : ∀ i j, j ≤ c → ∀ h : i ⋖ j, IsFlatOver (cokernel (ofLE _ _ (ha h.le))) π) :
    IsFlatOver (cokernel (P c).arrow) π :=
  isFlatOver_cokernel_of_intervals ha he c fun _ h ↦
    (flatOver π).prop_cokernel_ofLE_of_covBy ha (fun i j _ ↦ hg i j) h

/-- Flatness of the last quotient propagates down a finite chain with flat grades. -/
theorem isFlatOver_cokernel_of_fin_grades {n : ℕ}
    {L : Fin (n + 1) → Subobject M} (hm : Monotone L)
    (hg : ∀ i : Fin n, IsFlatOver (cokernel (ofLE _ _ (hm i.castSucc_le_succ))) π)
    (hv : IsFlatOver (cokernel (L (Fin.last n)).arrow) π)
    (r : Fin (n + 1)) : IsFlatOver (cokernel (L r).arrow) π := by
  induction r using Fin.reverseInduction with
  | last => exact hv
  | cast r ih =>
    rw [← ofLE_arrow (hm r.castSucc_le_succ)]
    exact (flatOver π).prop_X₂_of_shortExact
      (TauCeti.cokernelCompSequence_shortExact _ _)
      (hg r) ih

/-- For an integer filtration it suffices to check the individual steps
strictly below the cut. The ranks of those steps need not be prescribed. -/
theorem isFlatOver_cokernel_of_int_grades {U : ℤ → Subobject M} (ha : Antitone U)
    (he : ⨆ n, U n = ⊤) (c : ℤ)
    (hg : ∀ i, i < c → IsFlatOver
      (cokernel (ofLE _ _ (ha (Int.le_add_one (le_refl i))))) π) :
    IsFlatOver (cokernel (U c).arrow) π := by
  refine isFlatOver_cokernel_of_grades ha he c fun i j hj h ↦ ?_
  obtain rfl := Order.covBy_iff_add_one_eq.mp h
  exact hg i (h.lt.trans_le hj)

/-- Flat grades suffice for the target of the filtration diagonal to be flat.
No surjectivity of the diagonal is required. -/
theorem isFlatOver_product_of_grades {I : Type*} [Finite I] {P : I → L → Subobject M}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ l, P i l = ⊤)
    (c : I → L)
    (hg : ∀ i l k, k ≤ c i → ∀ h : l ⋖ k, IsFlatOver (cokernel (ofLE _ _ (ha i h.le))) π) :
    IsFlatOver (∏ᶜ fun i ↦ cokernel (P i (c i)).arrow) π :=
  (flatOver π).prop_product fun i ↦ isFlatOver_cokernel_of_grades (ha i) (he i) (c i) (hg i)

/-- Every step remains a subobject after any base change if the grades
are flat over the local rings of the original scheme. -/
theorem mono_pullback_of_flat_grades {P : L → Subobject M} (ha : Antitone P)
    (he : ⨆ l, P l = ⊤) (c : L)
    (hg : ∀ i j, j ≤ c → ∀ h : i ⋖ j, IsFlatOver (cokernel (ofLE _ _ (ha h.le))) (𝟙 X))
    {Y : Scheme.{u}} (g : Y ⟶ X) :
    Mono ((Scheme.Modules.pullback g).map (P c).arrow) :=
  mono_pullback_of_isFlatOver_quotient (isFlatOver_cokernel_of_grades ha he c hg) g

end AlgebraicGeometry.Scheme.Modules.Filtration
