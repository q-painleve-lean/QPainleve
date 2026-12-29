/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Basic
public import QPainleve.AlgebraicGeometry.VectorBundle.Tensor
import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSections

/-! # Tensors of ordered scalar flags with a vector bundle -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Subobject hiding pullback
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {L M : Y.Modules}

namespace Filtration.IsScalarFlag

variable {n : ℕ} {b : M ⟶ M} {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ}
    {U V : Subobject M} {F : Fin (n + 1) → Subobject M}

/-- Tensoring by a vector bundle preserves the stages and the scalar
identities, multiplying every grade rank by its rank. -/
theorem tensor {r : ℕ} (h : IsScalarFlag b t d U V F) (hL : isVectorBundleOfRank Y r L) :
    letI : PreservesLimits (tensorLeft L) :=
      SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree L
        (isVectorBundleOfRank_iff.mp hL).choose
    IsScalarFlag (L ◁ b) t (fun i ↦ r * d i)
      (Subobject.mk ((tensorLeft L).map U.arrow))
      (Subobject.mk ((tensorLeft L).map V.arrow))
      (fun i ↦ Subobject.mk ((tensorLeft L).map (F i).arrow)) := by
  let T := tensorLeft L
  have hlim : PreservesLimits T :=
    SheafOfModules.preservesLimits_tensorLeft_of_isFiniteLocallyFree L
      (isVectorBundleOfRank_iff.mp hL).choose
  have he {A B : Subobject M} [Mono (T.map A.arrow)] [Mono (T.map B.arrow)] (e : A = B) :
      Subobject.mk (T.map A.arrow) = Subobject.mk (T.map B.arrow) := by subst B; rfl
  refine ⟨he h.first, he h.last, fun _ _ hab ↦ T.subobjectMk_map_arrow_le (h.mono hab),
    fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := h.mono i.castSucc_le_succ
    exact (isVectorBundleOfRank Y _).prop_of_iso
      (T.mapCokernelOfLEIso hi (T.subobjectMk_map_arrow_le hi)
        (underlyingIso (T.map (F i.castSucc).arrow)).inv
        (underlyingIso (T.map (F i.succ).arrow)).symm
        (underlyingIso_arrow _) (underlyingIso_arrow _))
      (isVectorBundleOfRank_tensor hL (h.rank i))
  · let f := b - M.globalSectionsSmul (t i)
    let A := F i.succ
    let B := F i.castSucc
    have hh : B.Factors (A.arrow ≫ f) := h.scalar i
    have hs : (Subobject.mk (T.map B.arrow)).Factors (T.map (A.arrow ≫ f)) := by
      exact ⟨T.map (B.factorThru _ hh), by erw [← T.map_comp, factorThru_arrow]⟩
    rw [T.map_comp, show T.map f = L ◁ b - (L ⊗ M).globalSectionsSmul (t i) by
      unfold f
      rw [Functor.map_sub]
      exact congrArg (L ◁ b - ·) (whiskerLeft_globalSectionsSmul _ _ _)] at hs
    have hh' := Subobject.factors_of_factors_right (underlyingIso (T.map A.arrow)).hom hs
    rwa [← Category.assoc, underlyingIso_hom_comp_eq_mk] at hh'

end Filtration.IsScalarFlag

end AlgebraicGeometry.Scheme.Modules
