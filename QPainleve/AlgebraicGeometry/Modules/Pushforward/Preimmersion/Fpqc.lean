/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Preimmersion.Line
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.Fpqc
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Fpqc
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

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

/-- For an affine preimmersion, membership in the essential image of lines
is fpqc local on the ambient scheme. No finite type condition is imposed on the module. -/
theorem mem_essImage_pushforward_line_iff_of_mem_fpqcTopology [IsPreimmersion f]
    [IsAffineHom f] (M : Core S.Modules) [M.of.IsQuasicoherent] :
    ((isInvertible X).ι ⋙ pushforward f).core.essImage M ↔
      ∀ i, ((isInvertible (Y i)).ι ⋙ pushforward (q i)).core.essImage
        ((pullback (g i)).core.obj M) := by
  have (i : I) : IsPreimmersion (q i) := MorphismProperty.of_isPullback (H i) inferInstance
  simp_rw [mem_essImage_pushforward_line_iff]
  rw [isIso_unit_iff_of_mem_fpqcTopology (fun i ↦ (H i).toCommSq) hg M.of
    (fun i ↦ isIso_pushforwardBaseChange_app_of_isAffineHom (H i) _),
    isInvertible_pullback_iff_of_mem_fpqcTopology H hg M.of, ← forall_and]
  rfl

end AlgebraicGeometry.Scheme.Modules
