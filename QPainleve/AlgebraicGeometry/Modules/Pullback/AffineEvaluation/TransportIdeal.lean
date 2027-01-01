/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Equations
public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineEvaluation.Subobject
public import QPainleve.RingTheory.FittingIdeal.Inclusion
import QPainleve.AlgebraicGeometry.Modules.Sections.Finite
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite

/-! # Equations for transport of subobjects by a fixed morphism -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (j : Y ⟶ X) (R : Type u) [CommRing R] [Y.Over (Spec (.of R))]
    {M N : X.Modules} (f : M ⟶ N) (U : Subobject M) (V : Subobject N)

local notation "b" g:arg => Scheme.Modules.Hom.globalSectionsMap
  (CategoryTheory.Functor.map (pullback j) g) R
local notation "A" P:arg => LinearMap.range (b (Subobject.arrow P))

/-- Equations for transport of the two ranges on the restriction, formed
without choosing generators or bases. -/
def restrictionTransportIdeal : Ideal R :=
  ((A U).map (b f)).inclusionIdeal (A V)

/-- The defining inclusion ideal uses the image of the source range. -/
theorem restrictionTransportIdeal_def :
    j.restrictionTransportIdeal R f U V = ((A U).map (b f)).inclusionIdeal (A V) := by
  rfl

/-- The transport ideal consists of finite linear combinations of values of
functionals vanishing on the target range, evaluated on transported source sections. -/
theorem mem_restrictionTransportIdeal_iff {r : R} :
    r ∈ j.restrictionTransportIdeal R f U V ↔
      ∃ l : {a : R | ∃ φ : Γ((pullback j).obj N, ⊤) →ₗ[R] R, A V ≤ LinearMap.ker φ ∧
        ∃ x, φ ((b f) ((b U.arrow) x)) = a} →₀ R,
        Finsupp.linearCombination R (↑) l = r := by
  rw [restrictionTransportIdeal_def, ← LinearMap.range_comp, Submodule.mem_inclusionIdeal_iff,
    ← Finsupp.mem_span_iff_linearCombination, ← Finsupp.mem_span_iff_linearCombination]
  refine SetLike.ext_iff.mp ?_ r
  congr 1
  ext a
  exact exists_congr fun φ ↦ and_congr_right fun _ ↦ Set.exists_range_iff

/-- Finiteness of the restricted source step suffices when the dual of the
target quotient is finite. The ambient modules need not be of finite type. -/
theorem restrictionTransportIdeal_fg_of_isFiniteType [IsFinite (Y ↘ Spec (.of R))]
    [((pullback j).obj U).IsQuasicoherent] [((pullback j).obj U).IsFiniteType]
    [Module.Finite R (Module.Dual R (Γ((pullback j).obj N, ⊤) ⧸ (A V)))] :
    (j.restrictionTransportIdeal R f U V).FG := by
  have := finite_globalSections_of_isFiniteType_pushforward R ((pullback j).obj U)
  rw [restrictionTransportIdeal_def]
  exact Submodule.inclusionIdeal_fg _ _ ((Submodule.fg_range _).map _)

variable [IsClosedImmersion j] [IsAffine Y]
    [X.Over (Spec (.of R))] [j.IsOver (Spec (.of R))] [N.IsQuasicoherent]
    [((pullback j).obj U).IsQuasicoherent] [((pullback j).obj V).IsQuasicoherent]
    (hV : kernelSubobject ((pullbackPushforwardAdjunction j).unit.app N) ≤ V)
    [Module.Projective R (Γ((pullback j).obj N, ⊤) ⧸
      LinearMap.range (((pullback j).map V.arrow).globalSectionsMap R))]

include hV

/-- Only the target quotient needs to be recovered on the restriction and
projective on sections to detect transport over every test algebra. -/
theorem restrictionTransportIdeal_le_ker_iff
    {S : Type u} [CommRing S] [Algebra R S] {X' : Scheme.{u}} [X'.Over (Spec (.of S))]
    {p : X' ⟶ X}
    (H : IsPullback p (X' ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S)) :
    j.restrictionTransportIdeal R f U V ≤ RingHom.ker (algebraMap R S) ↔
      (pulled p V).Factors ((pulled p U).arrow ≫ (pullback p).map f) := by
  rw [restrictionTransportIdeal_def, Submodule.inclusionIdeal_le_ker_iff,
    Submodule.baseChange_map, j.pulled_factors_iff_map_evaluateAffineRestriction_le H U V hV,
    evaluateAffineRestriction_map]

/-- The incidence ideal cuts out a condition independent of the chosen restriction.
In particular, two different closed restrictions carrying the quotients give the
same ideal by uniqueness. -/
theorem cutsOutOn_restrictionTransportIdeal :
    (j.restrictionTransportIdeal R f U V).CutsOutOn
      (R := R) (fun S _ _ ↦
        let p := Limits.pullback.fst (X ↘ Spec (.of R)) (Spec.algebraMap R S)
        (pulled p V).Factors ((pulled p U).arrow ≫ (pullback p).map f)) := by
  rw [Ideal.CutsOutOn.self_iff]
  intro S _ _
  let g := X ↘ Spec (.of R)
  let t := Spec.algebraMap R S
  let : (Limits.pullback g t).Over (Spec (.of S)) := ⟨Limits.pullback.snd g t⟩
  exact (j.restrictionTransportIdeal_le_ker_iff R f U V hV
    (IsPullback.of_hasPullback g t)).symm

end AlgebraicGeometry.Scheme.Hom
