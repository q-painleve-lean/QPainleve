/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Cyclic
public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.ClosedImmersion
import QPainleve.AlgebraicGeometry.Modules.Pushforward.Annihilator

/-!
# An individual fibre which is a line on a closed subscheme

Even if the given module on the ambient family is not flat, the original
annihilator specializes to the exact ideal of this fibre.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    (hN : ∀ V : Y.affineOpens, Module.Finite Γ(Y, V) Γ((pullback p).obj M, V))

open TauCeti.AlgebraicGeometry

variable {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] (L : InvertibleSheaf Z)
    (e : (pullback p).obj M ≅ (pushforward i).obj L.obj)

include e in
/-- If a test module is a line on a closed subscheme, the pullback of
the original annihilator cuts out exactly that subscheme. -/
theorem comap_annihilator_of_iso_pushforward_line :
    (M.annihilator hM).comap p = i.ker := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  have hN (V : Y.affineOpens) := finite_sections_of_isAffineOpen ((pullback p).obj M) V V.property
  have hc : Set.range p ⊆ M.generatorLocus 1 := by
    rw [← Scheme.Hom.preimage_eq_top_iff_range_subset, ← generatorLocus_pullback,
      generatorLocus_congr e, generatorLocus_pushforward_line]
  exact ((isIso_supportComparison_iff p M hM hN).mp
    (isIso_supportComparison_of_range_subset p M hM hN hc)).symm.trans
      (i.annihilator_eq_ker_of_iso_pushforward_line L hN e)

variable {S T : Scheme.{u}} {p} (f : X ⟶ S) {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)

include H in
/-- A graph line after a single base change gives an isomorphism
on the corresponding fibre of the original support. -/
theorem isIso_support_baseChange_of_graph_line (s : SplitEpi q) [IsClosedImmersion s.section_]
    (K : InvertibleSheaf T) (a : (pullback p).obj M ≅ (pushforward s.section_).obj K.obj) :
    IsIso (Limits.pullback.snd ((M.annihilator hM).subschemeι ≫ f) g) := by
  have he := comap_annihilator_of_iso_pushforward_line p M hM s.section_ K a
  have hp := IdealSheafData.isPullback_subschemeMap_of_eq he.symm H
  rw [← hp.isoPullback_inv_snd]
  have := s.section_.isIso_ker_subschemeι_comp s.id
  infer_instance

end AlgebraicGeometry.Scheme.Modules
