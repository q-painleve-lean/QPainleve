/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Composition
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Point
public import TauCeti.AlgebraicGeometry.Birational.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

import QPainleve.AlgebraicGeometry.AffineSpace.Dimension
import QPainleve.AlgebraicGeometry.Blowup.Modification
import QPainleve.AlgebraicGeometry.Blowup.Tower.Descent
import QPainleve.AlgebraicGeometry.Morphisms.Modification.Birational
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-!
# Birational morphisms from closed point blowup towers

A tower of closed point blowups of a locally Noetherian irreducible scheme with at least
two points gives a modification of the original scheme. When the tower resolves
a specified birational map over a base, the resulting morphism to the target
is also a modification if the original scheme is proper and the target is
separated over the base.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

variable {X Y Z S : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}

namespace IsClosedPointTower

section

variable [IsLocallyNoetherian X] [IrreducibleSpace X] [Nontrivial X]

/-- The projection from a tower of blowups at closed points is a modification.
The base has at least two points, so each center on the succeeding models has dense complement. -/
theorem isModification
    (hT : IsClosedPointTower X T) : IsModification T.toBase := by
  induction hT with
  | nil =>
    rw [toBase_nil]
    infer_instance
  | @snoc _ W V I _ x hx hI ih =>
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian V.toBase
    have : IrreducibleSpace W := (IsModification.birational V.toBase).irreducibleSpace
    have : Nontrivial W := V.toBase.surjective.nontrivial
    have := I.isModification_blowupToBase_of_closedPoint hx hI
    rw [toBase_snoc]
    infer_instance

/-- A morphism over the base that resolves a specified partial isomorphism by closed point
blowups is a modification of the target. Properness comes from the tower and the source
structure morphism. -/
theorem isModification_of_resolved_partialIso (hT : IsClosedPointTower X T)
    (sX : X ⟶ S) [IsProper sX] (sZ : Z ⟶ S) [IsSeparated sZ]
    (a : X.PartialIso Z) (f : Y ⟶ Z) (hf : f ≫ sZ = T.toBase ≫ sX)
    (h : letI := hT.isModification
      letI := (IsModification.birational T.toBase).irreducibleSpace
      T.toBase.toRationalMap.comp a.toRationalMap = f.toRationalMap) : IsModification f := by
  have := hT.isModification
  have : IrreducibleSpace Y := (IsModification.birational T.toBase).irreducibleSpace
  have : IsProper (f ≫ sZ) := hf.symm ▸ inferInstanceAs (IsProper (T.toBase ≫ sX))
  have : IsProper f := IsProper.of_comp f sZ
  exact IsModification.of_resolved_partialIso T.toBase a f h

end

/-- A closed point blowup tower over an irreducible smooth surface is a modification. -/
theorem isModification_of_smoothOfRelativeDimension_two
    (hT : IsClosedPointTower X T) {k : Type u} [Field k] [IrreducibleSpace X]
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f] : IsModification T.toBase := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : Nontrivial X := f.nontrivial_of_smoothOfRelativeDimension (n := 2) two_ne_zero
  exact hT.isModification

/-- The projection of a closed-point blowup tower over a nontrivial, locally Noetherian,
irreducible scheme is surjective. -/
theorem surjective [IsLocallyNoetherian X] [IrreducibleSpace X]
    (hT : IsClosedPointTower X T) (hX : Nontrivial X) : Surjective T.toBase := by
  let := hX
  have := hT.isModification
  infer_instance

/-- Blowing up another closed point on a smooth surface tower preserves birationality. -/
theorem birationalOver_blowupToBase_comp {k : Type u} [Field k] [PerfectField k]
    [IsIntegral X] [IsNoetherian X] (hT : IsClosedPointTower X T)
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f] {A : Y.IdealSheafData}
    {q : Y} (hq : IsClosed ({q} : Set Y)) (hA : A = (Y.fromSpecResidueField q).ker)
    {g : Y ⟶ Z} (hg : Scheme.BirationalOver g (𝟙 Z)) :
    Scheme.BirationalOver (A.blowupToBase ≫ g) (𝟙 Z) := by
  have : IsIntegral Y := hT.isIntegral f
  have : IsNoetherian Y := T.isNoetherian
  have := hT.smoothOfRelativeDimension f
  have : Nontrivial Y :=
    (T.toBase ≫ f).nontrivial_of_smoothOfRelativeDimension (n := 2) two_ne_zero
  exact A.birationalOver_blowupToBase_comp hq hA hg

/-- The final surface of a closed point blowup tower over a rational smooth surface is
rational over the same field. -/
theorem isRationalOver (hT : IsClosedPointTower X T)
    {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] [hRat : Scheme.IsRationalOver f] :
    Scheme.IsRationalOver (T.toBase ≫ f) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsIntegral X := hRat.isIntegral_of_smooth
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact (hT.isRegularPointTower f).isRationalOver f

end IsClosedPointTower

/-- Rationality over a common base transfers across an isomorphism of regular
point towers over locally Noetherian schemes. Only the rational side needs to
be known integral. -/
theorem IsRegularPointTower.isRationalOver_of_common_resolution
    {m : ℕ} {W : Scheme.{u}} {U : BlowupTower Z m W}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z] [IsIntegral X]
    (hT : IsRegularPointTower X T) (hU : IsRegularPointTower Z U)
    {s : X ⟶ S} {t : Z ⟶ S} [Scheme.IsRationalOver s] (e : W ≅ Y)
    (he : e.inv ≫ U.toBase ≫ t = T.toBase ≫ s) : Scheme.IsRationalOver t := by
  have : IsIntegral Y := hT.isIntegral
  have : IsIntegral W := IsIntegral.of_isIso e.inv
  have : IsIntegral Z := hU.isIntegral_base
  have : IsModification U.toBase := hU.isModification_toBase
  have : IsModification (e.inv ≫ U.toBase) := inferInstance
  have : Scheme.IsRationalOver ((e.inv ≫ U.toBase) ≫ t) := by
    rw [Category.assoc, he]
    exact hT.isRationalOver s
  obtain ⟨p, hp⟩ := IsModification.birationalOver (e.inv ≫ U.toBase)
  have h : Scheme.BirationalOver ((e.inv ≫ U.toBase) ≫ t) t :=
    ⟨p, by simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ t) hp⟩
  exact h.symm.isRationalOver _ _

/-- Rationality descends across an identification of closed point blowup towers
on smooth surfaces over a field. -/
theorem IsClosedPointTower.isRationalOver_of_common_resolution
    {m : ℕ} {W : Scheme.{u}} {U : BlowupTower Z m W}
    (hT : IsClosedPointTower X T) (hU : IsClosedPointTower Z U)
    {k : Type u} [Field k] {s : X ⟶ Spec (.of k)} {t : Z ⟶ Spec (.of k)}
    [SmoothOfRelativeDimension 2 s] [SmoothOfRelativeDimension 2 t]
    [hRat : Scheme.IsRationalOver s] (e : W ≅ Y)
    (he : e.inv ≫ U.toBase ≫ t = T.toBase ≫ s) : Scheme.IsRationalOver t := by
  have : Smooth s := SmoothOfRelativeDimension.smooth 2 s
  have : Smooth t := SmoothOfRelativeDimension.smooth 2 t
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := LocallyOfFiniteType.isLocallyNoetherian t
  have := hRat.isIntegral_of_smooth
  exact (hT.isRegularPointTower s).isRationalOver_of_common_resolution
    (hU.isRegularPointTower t) (s := s) e he

end TauCeti.AlgebraicGeometry.BlowupTower
