/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.Annihilator
public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.ClosedImmersion
import QPainleve.AlgebraicGeometry.Modules.Pushforward.Annihilator
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-!
# An individual fibre which is a line on a closed subscheme

Even if the given module on the ambient family is not flat, the original
annihilator specializes to the exact ideal of this fibre.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (p : Y ⟶ X)

local notation "finM" => (fun U ↦ M.finite_sections_of_isAffineOpen U.val U.property)
local notation "finN" =>
  (fun V ↦ finite_sections_of_isAffineOpen (Functor.obj (pullback p) M) V.val V.property)

open TauCeti.AlgebraicGeometry

variable {Z : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i] (L : InvertibleSheaf Z)
    (e : (pullback p).obj M ≅ (pushforward i).obj L.obj)

include e in
/-- If a test module is a line on a closed subscheme, the pullback of
the original annihilator cuts out exactly that subscheme. -/
theorem comap_annihilator_eq_ker_of_iso_pushforward_line :
    (M.annihilator finM).comap p = i.ker := by
  have hc : Set.range p ⊆ M.generatorLocus 1 := by
    rw [← Scheme.Hom.preimage_eq_top_iff_range_subset, ← generatorLocus_pullback,
      generatorLocus_congr e, Scheme.Hom.generatorLocus_pushforward_line_eq_top]
  exact (annihilator_pullback_of_locally_cyclic M p
    ((M.range_subset_generatorLocus_iff p 1).mp hc)).symm.trans
      (i.annihilator_eq_ker_of_iso_pushforward_line L finN e)

variable {S T : Scheme.{u}} {p} (f : X ⟶ S) {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)

include H in
/-- A graph line after a single base change gives an isomorphism
on the corresponding fibre of the original support. -/
theorem isIso_support_baseChange_of_graph_line (s : SplitEpi q) [IsClosedImmersion s.section_]
    (K : InvertibleSheaf T) (a : (pullback p).obj M ≅ (pushforward s.section_).obj K.obj) :
    IsIso (Limits.pullback.snd ((M.annihilator finM).subschemeι ≫ f) g) := by
  have he := comap_annihilator_eq_ker_of_iso_pushforward_line M p s.section_ K a
  have hp := IdealSheafData.isPullback_subschemeMap_of_eq he.symm H
  rw [← hp.isoPullback_inv_snd]
  have := s.section_.isIso_ker_subschemeι_comp s.id
  infer_instance

end AlgebraicGeometry.Scheme.Modules
