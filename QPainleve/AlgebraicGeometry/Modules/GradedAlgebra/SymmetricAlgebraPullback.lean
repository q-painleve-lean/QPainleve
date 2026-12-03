/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback

import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Pullback of graded symmetric algebras

Pullback along a scheme morphism commutes with the graded symmetric algebra of a
quasicoherent sheaf. The comparison extends the canonical map on degree-one
generators. Keeping the grading makes the comparison available to relative Proj.

Tau Ceti supplies the graded comparison. Its inverse is natural in the quasicoherent sheaf.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.AlgebraicGeometry

universe u

open GradedQuasicoherentAlgebra

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

local notation "Sym" => gradedSymmetricAlgebra

/-- The pullback comparison is natural in the quasicoherent sheaf. -/
def pullbackGradedSymmetricAlgebraNatIso :
    QuasicoherentSheaf.pullback f ⋙ Sym Y ≅ Sym X ⋙ GradedQuasicoherentAlgebra.pullback f :=
  NatIso.ofComponents (fun F ↦ (pullbackGradedSymmetricAlgebraIso f F).symm) fun {F G} g ↦ by
    simp only [Functor.comp_map, Iso.symm_hom, pullbackGradedSymmetricAlgebraIso_inv]
    apply gradedSymmetricAlgebra_hom_ext
    rw [← cancel_epi ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app
      ((QuasicoherentSheaf.pullback f).obj F)),
      Functor.map_comp, Functor.map_comp]
    have hY := (gradedSymmetricAlgebraDegreeOneIso Y).inv.naturality
      ((QuasicoherentSheaf.pullback f).map g)
    simp only [Functor.id_map, Functor.comp_map] at hY
    rw [← reassoc_of% hY, symmetricAlgebraPullbackToPullback_degreeOne,
      symmetricAlgebraPullbackToPullback_degreeOne_assoc]
    have h := (pullbackDegreeIso f 1).inv.naturality ((Sym X).map g)
    simp only [Functor.comp_map] at h
    rw [← h]
    have h' := (gradedSymmetricAlgebraDegreeOneIso X).inv.naturality g
    simp only [Functor.id_map, Functor.comp_map] at h'
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h']

/-- Each component of the natural comparison is the graded pullback isomorphism. -/
@[simp]
theorem pullbackGradedSymmetricAlgebraNatIso_app (F : QuasicoherentSheaf X) :
    (pullbackGradedSymmetricAlgebraNatIso f).app F = (pullbackGradedSymmetricAlgebraIso f F).symm :=
  (rfl)

end TauCeti.AlgebraicGeometry
