/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Basic
public import TauCeti.AlgebraicGeometry.Modules.PoleBound
import TauCeti.AlgebraicGeometry.VectorBundle.PoleBound

/-!
# Clearing the poles of a relative difference connection

A denominator is an ideal sheaf. A global map out of the corresponding
twist clears the poles if it represents the connection on the original
open. For a locally finitely generated pole ideal, all sufficiently high
powers work simultaneously for any finite list of connections.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open Filter

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {X : Scheme.{u}} {σ : X ⟶ X} {I : X.IdealSheafData}
    (E : RelativeDifferenceConnection σ I)

local notation "j" => Scheme.Opens.ι I.support.compl
local notation "J" => Scheme.Modules.pullback (Scheme.Opens.ι I.support.compl)
local notation "S" => Scheme.Modules.pullback σ

/-- The connection on the pole complement as a map of pulled-back modules. -/
def openMap : (J).obj E.sheaf.obj ⟶ (J).obj ((S).obj E.sheaf.obj) :=
  FiniteLocallyFreeSheaf.toModuleHom E.iso.hom ≫
    (J).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E.sheaf))

/-- Express the open connection map using the bundle isomorphism. -/
theorem openMap_def :
    E.openMap = FiniteLocallyFreeSheaf.toModuleHom E.iso.hom ≫
      (J).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E.sheaf)) := (rfl)

instance : IsIso E.openMap := by
  rw [openMap_def]
  infer_instance

variable {D : X.IdealSheafData}

/-- The global map restricts to the connection composed with the inclusion
of the source twist. -/
def ClearsPoles
    (a : E.sheaf.obj ⊗ D.sheaf ⟶ (S).obj E.sheaf.obj) : Prop :=
  (J).map a = (J).map (D.tensorSheafι E.sheaf.obj) ≫ E.openMap

/-- Clearing poles amounts to a factorization on the pole complement. -/
theorem clearsPoles_iff (a : E.sheaf.obj ⊗ D.sheaf ⟶ (S).obj E.sheaf.obj) :
    E.ClearsPoles (D := D) a ↔
      (J).map a = (J).map (D.tensorSheafι E.sheaf.obj) ≫ E.openMap := Iff.rfl

variable [QuasiCompact (Scheme.Opens.ι I.support.compl)]
    [IsSchemeTheoreticallyDominant (Scheme.Opens.ι I.support.compl)]

/-- On a schematically dense open the clearing is unique for each denominator. -/
theorem ClearsPoles.unique {a b : E.sheaf.obj ⊗ D.sheaf ⟶ (S).obj E.sheaf.obj}
    (ha : E.ClearsPoles (D := D) a) (hb : E.ClearsPoles (D := D) b) : a = b :=
  hom_ext_of_pullback_map_eq (j) (isFiniteLocallyFree_pullback σ E.sheaf.property)
    (Eq.trans ha (Eq.symm hb))

/-- Over a quasi-compact scheme every sufficiently high power of the
pole ideal gives a unique global representative. -/
theorem eventually_existsUnique_clearsPoles_pow [CompactSpace X]
    (hI : ∀ W : X.affineOpens, (I.ideal W).FG) :
    ∀ᶠ n : ℕ in atTop, ∃! a, E.ClearsPoles (D := I ^ n) a := by
  filter_upwards [FiniteLocallyFreeSheaf.eventually_hasPolesBoundedBy_pow hI le_rfl
    E.iso.hom] with n hn
  have hb : E.openMap.HasPolesBoundedBy (I ^ n) := by
    rw [openMap_def]
    exact hn.comp_map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj σ E.sheaf))
  obtain ⟨a, ha⟩ := (Hom.hasPolesBoundedBy_iff ..).mp hb
  exact ⟨a, ha, fun _ hb ↦ ClearsPoles.unique E hb ha⟩

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
