/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Rank
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Subquotient

/-! # Base change of ordered scalar flags -/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding pullback
open TauCeti SubquotientPresentation
open AlgebraicGeometry.Scheme.Modules

universe u

variable {Y T : Scheme.{u}} {M E : Y.Modules} {n : ℕ}
    {b : M ⟶ M} {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ}
    {U V : Subobject M} {L : Fin (n + 1) → Subobject M}

namespace AlgebraicGeometry.Scheme.Modules

@[simp] theorem pulled_bot (f : T ⟶ Y) : pulled f (⊥ : Subobject M) = ⊥ := by
  simp [pulled_eq_imageSubobject]

@[simp] theorem pulled_top (f : T ⟶ Y) : pulled f (⊤ : Subobject M) = ⊤ := by
  rw [pulled_eq_imageSubobject, imageSubobject_eq_top_iff_epi]
  infer_instance

namespace Filtration.IsScalarFlag

/-- Pull back a flag, assuming only that the top step retains its inclusion.
The bottom step and all intermediate inclusions are then preserved. -/
theorem baseChange (h : IsScalarFlag b t d U V L) (f : T ⟶ Y)
    (hv : Mono ((pullback f).map V.arrow)) :
    IsScalarFlag ((pullback f).map b) (fun i ↦ f.appTop (t i)) d (pulled f U) (pulled f V)
      (pulled f ∘ L) where
  first := congrArg (pulled f) h.first
  last := congrArg (pulled f) h.last
  mono := (pulled_mono f).comp h.mono
  rank i := (isVectorBundleOfRank T (d i)).prop_of_iso
    (pulledCokernelIso f (h.mono i.castSucc_le_succ) (h.mono_pullback f hv _)
      (h.mono_pullback f hv _)) (isVectorBundleOfRank_pullback f (h.rank i))
  scalar i := by
    have H := pulled_factors f (h.scalar i)
    rw [Functor.map_sub, pullback_map_globalSectionsSmul] at H
    exact H

/-- A flag of the whole module pulls back along an arbitrary morphism. -/
theorem pullback_flag (h : IsScalarFlag b t d ⊥ ⊤ L) (f : T ⟶ Y) :
    IsScalarFlag ((pullback f).map b) (fun i ↦ f.appTop (t i)) d ⊥ ⊤ (pulled f ∘ L) := by
  simpa only [pulled_bot, pulled_top] using h.baseChange f (by infer_instance)

end Filtration.IsScalarFlag

end AlgebraicGeometry.Scheme.Modules

open AlgebraicGeometry.Scheme.Modules.Filtration

namespace TauCeti.SubquotientPresentation

variable {P : SubquotientPresentation M E} {a : E ⟶ E}

/-- The correspondence commutes with pulling back flags. Both sides live
in the ambient module on the new base. -/
theorem MapsTo.pulled_scalarFlagEquiv (h : P.MapsTo P b a) (f : T ⟶ Y)
    (hb : Mono ((pullback f).map P.B.arrow)) (hz : Mono ((pullback f).map P.Z.arrow))
    (F : {F // IsScalarFlag a t d ⊥ ⊤ F}) :
    pulled f ∘ (h.scalarFlagEquiv t d F).val =
      ((h.pulledPresentation f hb hz hb hz).scalarFlagEquiv (fun i ↦ f.appTop (t i)) d
        ⟨_, F.property.pullback_flag f⟩).val := by
  funext i
  rw [Function.comp_apply, MapsTo.scalarFlagEquiv_apply, MapsTo.scalarFlagEquiv_apply]
  exact P.pulled_preimage f hb hz (F.val i)

end TauCeti.SubquotientPresentation
