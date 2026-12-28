/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Descent
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Flat

/-!
# Ordered families of quasi-coherent subobjects under flat descent

The order on subobjects is detected by the covering family. A compatible
family on a cover glues in a way that preserves and reflects every inclusion.
In particular one can descend every level of a filtration at once.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {Y : Scheme.{u}} {I : Type*} {T : I → Scheme.{u}}
    (f : ∀ i, T i ⟶ Y) [∀ i, Flat (f i)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    (M : Y.Modules) [M.IsQuasicoherent]

local notation "img" p:arg U:arg =>
  imageSubobject (CategoryTheory.Functor.map (pullback p) (Subobject.arrow U))

/-- A family of quasi-coherent subobjects whose restrictions agree on overlaps. -/
abbrev MatchingSubobjects :=
  {U : ∀ i, Subobject ((pullback (f i)).obj M) //
    (∀ i, (U i : (T i).Modules).IsQuasicoherent) ∧ SubobjectsAgree f U}

local notation "Loc" => MatchingSubobjects f M

/-- Descent for the poset of quasi-coherent subobjects along a flat fpqc family. -/
def subobjectDescent : {V : Subobject M // (V : Y.Modules).IsQuasicoherent} ≃o Loc := by
  let r : {V : Subobject M // (V : Y.Modules).IsQuasicoherent} → Loc := fun V ↦
    ⟨fun i ↦ img (f i) V.val,
    fun i ↦ by
      have := V.property
      have hm : Mono ((pullback (f i)).map V.val.arrow) := inferInstance
      simp only [imageSubobject_mono]
      exact (SheafOfModules.isQuasicoherent (T i).ringCatSheaf).prop_of_iso
        (Subobject.underlyingIso ((pullback (f i)).map V.val.arrow)).symm
          (isQuasicoherent_pullback (f i) (V.val : Y.Modules)),
      subobjectsAgree_pulled f V.val⟩
  have hr : ∀ V W, r V ≤ r W ↔ V ≤ W := by
    intro V W
    refine ⟨le_of_pulled_le f hf, fun h i ↦ ?_⟩
    change img (f i) V.val ≤ img (f i) W.val
    simp only [imageSubobject_mono, ← Functor.subobjectInfTopHom_apply]
    exact OrderHomClass.mono ((pullback (f i)).subobjectInfTopHom M) h
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff r hr) fun U ↦ ?_
  obtain ⟨V, ⟨hV, h⟩, _⟩ := existsUnique_subobject_of_subobjectsAgree f hf U.val
    U.property.1 U.property.2
  exact ⟨⟨V, hV⟩, Subtype.ext (funext h)⟩

/-- On each member of the cover, restriction takes the image of the inclusion. -/
@[simp] theorem subobjectDescent_apply (V :
    {V : Subobject M // (V : Y.Modules).IsQuasicoherent}) (i : I) :
    (subobjectDescent f hf M V).val i = img (f i) V.val := by rfl

/-- The subobject obtained by descent restricts to the prescribed family. -/
@[simp] theorem subobjectDescent_symm_apply (U : Loc) (i : I) :
    img (f i) ((subobjectDescent f hf M).symm U).val = U.val i := by
  rw [← subobjectDescent_apply f hf M, OrderIso.apply_symm_apply]

section Filtrations

variable {D : Type*} (U : D → MatchingSubobjects f M)
local notation "E" => subobjectDescent f hf M

/-- Descending all steps preserves and reflects the decreasing property at each label. -/
theorem antitone_subobjectDescent_symm_iff [Preorder D] :
    Antitone (fun s ↦ ((E).symm (U s)).val) ↔
      ∀ i, Antitone (fun s ↦ (U s).val i) := by
  constructor
  · intro h i s t hst
    exact ((E).symm.le_iff_le.mp (h hst)) i
  · intro h s t hst
    exact (E).symm.monotone (show U t ≤ U s from fun i ↦ h i hst)

/-- Exhaustion of the steps on the cover implies exhaustion of their descents.
This does not require the covering pullbacks to preserve arbitrary suprema. -/
theorem iSup_subobjectDescent_symm_eq_top
    (h : ∀ i, (⨆ s, (U s).val i) = ⊤) :
    (⨆ s, ((E).symm (U s)).val) = ⊤ := by
  apply top_unique
  apply le_of_pulled_le f hf
  intro i
  refine le_trans (le_top.trans (h i).ge) (iSup_le fun s ↦ ?_)
  rw [← subobjectDescent_symm_apply f hf M (U s) i]
  simp only [imageSubobject_mono, ← Functor.subobjectInfTopHom_apply]
  exact OrderHomClass.mono ((pullback (f i)).subobjectInfTopHom M)
    (le_iSup (fun t ↦ ((E).symm (U t)).val) s)

/-- Separation descends without assuming preservation of the infinite intersection. -/
theorem iInf_subobjectDescent_symm_eq_bot
    (h : ∀ i, (⨅ s, (U s).val i) = ⊥) :
    (⨅ s, ((E).symm (U s)).val) = ⊥ := by
  apply bot_unique
  apply le_of_pulled_le f hf
  intro i
  refine le_trans (le_iInf fun s ↦ ?_) ((h i).le.trans bot_le)
  rw [← subobjectDescent_symm_apply f hf M (U s) i]
  simp only [imageSubobject_mono, ← Functor.subobjectInfTopHom_apply]
  exact OrderHomClass.mono ((pullback (f i)).subobjectInfTopHom M)
    (iInf_le (fun t ↦ ((E).symm (U t)).val) s)

/-- A finite intersection of descended steps has prescribed rank precisely when
each intersection formed on the cover has that rank. -/
theorem isVectorBundleOfRank_iInf_subobjectDescent_symm_iff [Finite D]
    (n : ℕ) :
    isVectorBundleOfRank Y n (⨅ l, ((E).symm (U l)).val : Subobject M) ↔
      ∀ i, isVectorBundleOfRank (T i) n (⨅ l, (U l).val i : Subobject _) := by
  let V := fun l ↦ ((E).symm (U l)).val
  have := isQuasicoherent_iInf_subobject V fun l ↦ ((E).symm (U l)).property
  simpa only [V, subobjectDescent_symm_apply] using isVectorBundleOfRank_iInf_iff V f hf n

end Filtrations

end AlgebraicGeometry.Scheme.Modules
