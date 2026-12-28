/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Abelian.SubquotientPresentation
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

/-!
# Scalar flags of sheaves and their inverse images

The scalar condition is an equation of sheaf morphisms. Repeated scalars are
allowed and no decomposition into eigensheaves is required.
-/

public noncomputable section

open CategoryTheory Limits Subobject AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti SubquotientPresentation

universe u

variable {Y : Scheme.{u}} {M E : Y.Modules} {n : ℕ}

namespace TauCeti.SubquotientPresentation

/-- A scalar action on a presented quotient is exactly a lowering condition
on the difference in the ambient module. -/
theorem mapsTo_globalSectionsSmul_iff (P : SubquotientPresentation M E)
    (b : M ⟶ M) (r : Γ(Y, ⊤)) :
    P.MapsTo P b (E.globalSectionsSmul r) ↔
      P.B.Factors (P.Z.arrow ≫ (b - M.globalSectionsSmul r)) := by
  rw [mapsTo_iff]
  constructor
  · rintro ⟨a, ha, hp⟩
    rw [Preadditive.comp_sub, ← ha, ← globalSectionsSmul_naturality,
      ← Preadditive.sub_comp, P.factors_B_iff, Preadditive.sub_comp,
      globalSectionsSmul_naturality, hp, sub_self]
  · intro h
    let a := P.B.factorThru _ h
    refine ⟨a ≫ ofLE _ _ P.le + globalSectionsSmul _ r, ?_, ?_⟩
    · rw [Preadditive.add_comp, Category.assoc, ofLE_arrow, globalSectionsSmul_naturality]
      dsimp only [a]
      rw [factorThru_arrow, Preadditive.comp_sub, sub_add_cancel]
    · rw [Preadditive.add_comp, Category.assoc, ofLE_π, comp_zero, zero_add,
        globalSectionsSmul_naturality]

/-- Subtracting a scalar on both sides preserves the induced action. -/
theorem MapsTo.sub_globalSectionsSmul {P : SubquotientPresentation M E}
    {b : M ⟶ M} {a : E ⟶ E} (h : P.MapsTo P b a) (r : Γ(Y, ⊤)) :
    P.MapsTo P (b - M.globalSectionsSmul r) (a - E.globalSectionsSmul r) := by
  apply mapsTo_iff.mpr
  obtain ⟨c, hc, hp⟩ := mapsTo_iff.mp h
  exact ⟨c - globalSectionsSmul _ r, by rw [Preadditive.sub_comp, hc,
    globalSectionsSmul_naturality, Preadditive.comp_sub], by rw [Preadditive.sub_comp, hp,
    globalSectionsSmul_naturality, Preadditive.comp_sub]⟩

end TauCeti.SubquotientPresentation

namespace AlgebraicGeometry.Scheme.Modules.Filtration

/-- An ordered flag in an interval of subobjects. Each graded piece is a
vector bundle of the specified rank, with the indicated scalar action. -/
structure IsScalarFlag (b : M ⟶ M) (t : Fin n → Γ(Y, ⊤)) (d : Fin n → ℕ)
    (U V : Subobject M) (L : Fin (n + 1) → Subobject M) : Prop where
  first : L 0 = U
  last : L (Fin.last n) = V
  mono : Monotone L
  rank : ∀ i : Fin n, isVectorBundleOfRank Y (d i)
    (cokernel (ofLE _ _ (mono i.castSucc_le_succ)))
  scalar : ∀ i : Fin n,
    (L i.castSucc).Factors ((L i.succ).arrow ≫ (b - M.globalSectionsSmul (t i)))

namespace IsScalarFlag

variable {b : M ⟶ M} {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ}
    {U V : Subobject M} {L : Fin (n + 1) → Subobject M}

/-- The induced action on a successive quotient, including its existence. -/
theorem graded_action (h : IsScalarFlag b t d U V L) (i : Fin n) :
    let Q := quotient _ _ (h.mono i.castSucc_le_succ)
    Q.MapsTo Q b (globalSectionsSmul _ (t i)) :=
  (mapsTo_globalSectionsSmul_iff _ _ _).mpr (h.scalar i)

/-- The bounds supply an inverse to the passage to intermediate steps. -/
theorem mem_Icc (h : IsScalarFlag b t d U V L) (i : Fin (n + 1)) : L i ∈ Set.Icc U V :=
  ⟨h.first ▸ h.mono (Fin.zero_le i), h.last ▸ h.mono (Fin.le_last i)⟩

/-- Transport along an intertwining isomorphism preserves all ranks and
scalar actions. The operator on the target can be specified directly. -/
theorem mapIso {N : Y.Modules} {c : N ⟶ N} (h : IsScalarFlag b t d U V L)
    (e : M ≅ N) (he : b ≫ e.hom = e.hom ≫ c) :
    IsScalarFlag c t d (mapIsoToOrderIso e U) (mapIsoToOrderIso e V)
      (mapIsoToOrderIso e ∘ L) := by
  let m := (mapIsoToOrderIso e).monotone.comp h.mono
  let P := fun i : Fin n ↦ quotient _ _ (h.mono i.castSucc_le_succ)
  let Q := fun i : Fin n ↦ quotient _ _ (m i.castSucc_le_succ)
  refine ⟨congrArg _ h.first, congrArg _ h.last, m, fun i ↦
    (isVectorBundleOfRank Y (d i)).prop_of_iso
      ((P i).isoInduced (Q i) e rfl rfl) (h.rank i), ?_⟩
  intro i
  apply ((Q i).mapsTo_globalSectionsSmul_iff c (t i)).mp
  have H := ((P i).mapsTo_isoInduced_inv (Q i) e rfl rfl).comp
    ((h.graded_action i).comp ((P i).mapsTo_isoInduced (Q i) e rfl rfl))
  rw [he, Iso.inv_hom_id_assoc, globalSectionsSmul_naturality, Iso.inv_hom_id_assoc] at H
  exact H

end IsScalarFlag

end AlgebraicGeometry.Scheme.Modules.Filtration

open AlgebraicGeometry.Scheme.Modules.Filtration

namespace TauCeti.SubquotientPresentation

variable {P : SubquotientPresentation M E} {b : M ⟶ M} {a : E ⟶ E}

/-- An ordered family on the quotient satisfies the flag conditions exactly
when its inverse images do so in the presenting interval. -/
theorem MapsTo.isScalarFlag_preimage_iff (h : P.MapsTo P b a) (t : Fin n → Γ(Y, ⊤))
    (d : Fin n → ℕ) (F : Fin (n + 1) → Subobject E) :
    IsScalarFlag b t d P.B P.Z (P.preimage ∘ F) ↔ IsScalarFlag a t d ⊥ ⊤ F := by
  constructor
  · intro H
    have m : Monotone F := fun _ _ e ↦ P.preimage_le_preimage_iff.mp (H.mono e)
    refine ⟨P.preimage_eq_B_iff.mp H.first, P.preimage_eq_Z_iff.mp H.last, m, ?_, ?_⟩
    · exact fun i ↦ (isVectorBundleOfRank Y (d i)).prop_of_iso
        (P.subquotient _ _ (m i.castSucc_le_succ)).iso (H.rank i)
    · exact fun i ↦ ((h.sub_globalSectionsSmul (t i)).factors_preimage_iff _ _).mp (H.scalar i)
  · intro H
    refine ⟨P.preimage_eq_B_iff.mpr H.first, P.preimage_eq_Z_iff.mpr H.last,
      P.preimage_monotone.comp H.mono, ?_, ?_⟩
    · exact fun i ↦ (isVectorBundleOfRank Y (d i)).prop_of_iso
        (P.subquotient _ _ (H.mono i.castSucc_le_succ)).iso.symm (H.rank i)
    · exact fun i ↦ ((h.sub_globalSectionsSmul (t i)).factors_preimage_iff _ _).mpr (H.scalar i)

/-- The correspondence between flags on the quotient and intermediate
chains, with ordered ranks and scalar actions on both sides. -/
def MapsTo.scalarFlagEquiv (h : P.MapsTo P b a) (t : Fin n → Γ(Y, ⊤)) (d : Fin n → ℕ) :
    {F // IsScalarFlag a t d ⊥ ⊤ F} ≃ {L // IsScalarFlag b t d P.B P.Z L} where
  toFun F := ⟨_, (h.isScalarFlag_preimage_iff t d F.val).mpr F.property⟩
  invFun L := ⟨P.image ∘ L.val, (h.isScalarFlag_preimage_iff t d _).mp (by
    convert L.property using 1
    exact funext fun i ↦ P.preimage_image (L.property.mem_Icc i).1 (L.property.mem_Icc i).2)⟩
  left_inv F := Subtype.ext (funext fun i ↦ P.image_preimage (F.val i))
  right_inv L := Subtype.ext (funext fun i ↦
    P.preimage_image (L.property.mem_Icc i).1 (L.property.mem_Icc i).2)

@[simp] theorem MapsTo.scalarFlagEquiv_apply (h : P.MapsTo P b a)
    (t : Fin n → Γ(Y, ⊤)) (d : Fin n → ℕ) (F : {F // IsScalarFlag a t d ⊥ ⊤ F})
    (i : Fin (n + 1)) :
    (h.scalarFlagEquiv t d F).val i = P.preimage (F.val i) := by rfl

@[simp] theorem MapsTo.scalarFlagEquiv_symm_apply (h : P.MapsTo P b a)
    (t : Fin n → Γ(Y, ⊤)) (d : Fin n → ℕ) (L : {L // IsScalarFlag b t d P.B P.Z L})
    (i : Fin (n + 1)) :
    ((h.scalarFlagEquiv t d).symm L).val i = P.image (L.val i) := by rfl

end TauCeti.SubquotientPresentation
