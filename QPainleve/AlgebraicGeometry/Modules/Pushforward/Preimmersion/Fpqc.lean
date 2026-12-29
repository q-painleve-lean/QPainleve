/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Preimmersion.Line
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc

/-! # Fpqc detection of direct images of lines -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} {f : X ⟶ S} {I : Type*}
    {T Y : I → Scheme.{u}} {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : Sieve.ofArrows T g ∈ Scheme.fpqcTopology S)

include H hg

/-- The pullback-pushforward unit is an isomorphism fpqc locally on the target,
provided base change holds on the restriction of the given module. -/
theorem isIso_unit_iff_of_mem_fpqcTopology (M : S.Modules)
    (h : ∀ i, IsIso ((pushforwardBaseChange (H i).toCommSq).app ((pullback f).obj M))) :
    IsIso ((pullbackPushforwardAdjunction f).unit.app M) ↔
      ∀ i, IsIso ((pullbackPushforwardAdjunction (q i)).unit.app ((pullback (g i)).obj M)) := by
  rw [(jointlyFaithful_pullback_of_mem_fpqcTopology g hg).jointlyReflectsIsomorphisms.isIso_iff]
  apply forall_congr'
  intro i
  rw [← isIso_comp_right_iff _ ((pushforwardBaseChange (H i).toCommSq).app ((pullback f).obj M)),
    pullback_map_unit_comp_pushforwardBaseChange_app, isIso_comp_right_iff]

/-- Pullback of a quasi-coherent module is invertible exactly when its
restrictions to the members of the induced covering family are invertible. -/
theorem isInvertible_pullback_iff_of_mem_fpqcTopology (M : S.Modules) [M.IsQuasicoherent] :
    isInvertible X ((pullback f).obj M) ↔
      ∀ i, isInvertible (Y i) ((pullback (q i)).obj ((pullback (g i)).obj M)) := by
  have hp : Sieve.ofArrows Y p ∈ Scheme.fpqcTopology X := by
    rw [Sieve.ofArrows_eq_pullback_of_isPullback g H]
    exact Scheme.fpqcTopology.pullback_stable f hg
  rw [SheafOfModules.isInvertible_iff_forall_pullback_of_mem_fpqcTopology p hp]
  exact forall_congr' fun i ↦ (isInvertible _).prop_iff_of_iso
    ((pullbackCompIsoOfCommSq (H i).toCommSq).app M)

/-- For an affine preimmersion, membership in the essential image of lines
is fpqc local on the ambient scheme. No finite type condition is imposed on the module. -/
theorem mem_essImage_pushforward_line_iff_of_mem_fpqcTopology [IsPreimmersion f]
    [IsAffineHom f] (M : Core S.Modules) [M.of.IsQuasicoherent] :
    ((isInvertible X).ι ⋙ pushforward f).core.essImage M ↔
      ∀ i, ((isInvertible (Y i)).ι ⋙ pushforward (q i)).core.essImage
        ((pullback (g i)).core.obj M) := by
  have (i : I) : IsPreimmersion (q i) := MorphismProperty.of_isPullback (H i) inferInstance
  simp_rw [mem_essImage_pushforward_line_iff]
  rw [isIso_unit_iff_of_mem_fpqcTopology H hg M.of
    (fun i ↦ isIso_pushforwardBaseChange_app_of_isAffineHom (H i) _),
    isInvertible_pullback_iff_of_mem_fpqcTopology H hg M.of, ← forall_and]
  rfl

end AlgebraicGeometry.Scheme.Modules
