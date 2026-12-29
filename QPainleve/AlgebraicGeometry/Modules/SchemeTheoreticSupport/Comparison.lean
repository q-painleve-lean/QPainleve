/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Annihilator.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-!
# Comparing scheme-theoretic supports

The annihilator after pullback may be larger than the extended ideal.
The comparison goes from the recomputed support to the base change
of the original one. Its underlying map is a universal homeomorphism.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    (hN : ∀ V : Y.affineOpens, Module.Finite Γ(Y, V) Γ((pullback p).obj M, V))

open IdealSheafData TauCeti.AlgebraicGeometry

section Comparison

local notation "I" => IdealSheafData.comap (annihilator M hM) p
local notation "J" => annihilator (Functor.obj (pullback p) M) hN

/-- The canonical closed immersion from the new support into the
pullback of the old one. -/
def supportComparison : (J).subscheme ⟶ (I).subscheme :=
  inclusion (comap_annihilator_le p M hM hN)

instance : IsClosedImmersion (supportComparison p M hM hN) := by
  unfold supportComparison
  infer_instance

@[reassoc (attr := simp)]
theorem supportComparison_subschemeι :
    supportComparison p M hM hN ≫ (I).subschemeι = (J).subschemeι :=
  inclusion_subschemeι _

/-- The ideal of the comparison in the base-changed support. -/
theorem ker_supportComparison :
    (supportComparison p M hM hN).ker = (J).comap (I).subschemeι :=
  ker_inclusion _

/-- The comparison is invertible exactly when the two ideals agree. -/
theorem isIso_supportComparison_iff :
    IsIso (supportComparison p M hM hN) ↔ (J) = (I) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have he := Scheme.Hom.ker_comp_of_isIso (supportComparison p M hM hN) (I).subschemeι
    rwa [supportComparison_subschemeι, ker_subschemeι, ker_subschemeι] at he
  · rw [IsClosedImmersion.isIso_iff_ker_eq_bot, ker_supportComparison, h]
    simpa only [ker_subschemeι] using (I).subschemeι.comap_ker_self

instance : IsThickening (supportComparison p M hM hN) := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  refine { toIsClosedImmersion := inferInstance, surj := fun y ↦ ?_ }
  have hr : Set.range (J).subschemeι = Set.range (I).subschemeι := by
    rw [range_subschemeι_annihilator, stalkSupport_pullback, range_subschemeι,
      support_comap, ← M.range_subschemeι_annihilator hM, range_subschemeι]
    rfl
  obtain ⟨x, hx⟩ := hr.symm.subset (Set.mem_range_self y)
  exact ⟨x, (I).subschemeι.injective (by rw [← Scheme.Hom.comp_apply,
    supportComparison_subschemeι, hx])⟩

end Comparison

section BaseChange

variable {S T : Scheme.{u}} (f : X ⟶ S) {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)
    [IsClosedImmersion ((M.annihilator hM).subschemeι ≫ f)]
    (he : (((pullback p).obj M).annihilator hN) = ((M.annihilator hM).comap p))

include H he

/-- If the annihilator commutes with the given base change and the support
embeds in the base, its defining ideal pulls back along the map of bases. -/
theorem ker_support_baseChange_of_annihilator_eq :
    ((((pullback p).obj M).annihilator hN).subschemeι ≫ q).ker =
      ((M.annihilator hM).subschemeι ≫ f).ker.comap g :=
  IdealSheafData.ker_eq_comap_of_isPullback _
    (IdealSheafData.isPullback_subschemeMap_of_eq he H).flip

/-- For a closed support over the base, exact pullback of the annihilator
reduces the isomorphism test to vanishing of the defining ideal on the test scheme. -/
theorem isIso_support_baseChange_iff_of_annihilator_eq :
    IsIso ((((pullback p).obj M).annihilator hN).subschemeι ≫ q) ↔
      ((M.annihilator hM).subschemeι ≫ f).ker ≤ g.ker := by
  have : IsClosedImmersion ((((pullback p).obj M).annihilator hN).subschemeι ≫ q) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (IdealSheafData.isPullback_subschemeMap_of_eq he H) inferInstance
  rw [IsClosedImmersion.isIso_iff_ker_eq_bot,
    ker_support_baseChange_of_annihilator_eq p M hM hN f H he,
    IdealSheafData.le_ker_iff_comap_eq_bot]

end BaseChange

end AlgebraicGeometry.Scheme.Modules
