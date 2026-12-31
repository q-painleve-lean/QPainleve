/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.BoundaryRestriction
public import QPainleve.AlgebraicGeometry.Curves.Node.Period.CycleAction

/-!
# The boundary period character of a surface

Restriction takes a line bundle orthogonal to the boundary curves to a multidegree-zero
line bundle on the boundary. For an oriented nodal cycle the product of its gluing
ratios gives a character on the boundary orthogonal lattice. This is the period in
[Gross, Hacking and Keel, *Moduli of surfaces with an anti-canonical cycle*, §2](https://arxiv.org/html/1211.6367v5#S2).

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.boundaryPeriod`: oriented boundary
  period character on `D^⊥`.
* `boundaryPeriod_reindex`, `boundaryPeriod_rotate`, `boundaryPeriod_reverse`,
  `boundaryPeriod_injective_iff`, `boundaryPeriod_eq_one_iff`, and `boundaryPeriod_pullback`:
  dihedral equivariance, triviality criterion, and pullback naturality.
-/

public noncomputable section

open CategoryTheory TopologicalSpace TauCeti TauCeti.AlgebraicGeometry LineBundleClass

universe u v v'

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  {D : X.IdealSheafData} [PrestableFamily (D.subscheme ↘ Spec (.of k))]
  (hD : D.IsEffectiveCartier)

local notation "C" => IdealSheafData.subscheme D

local notation "K[" S "," J "]" =>
  Scheme.IdealSheafData.boundaryOrthogonal (X := S) J k

variable (hgenus : ∀ v : irreducibleComponents (D.subscheme.singularLocus k).blowup,
    (D.subscheme.blowupComponent (K := k) v).toScheme.genus k = 0)

variable {ι : Type v} {p : ι → (D.subscheme ↘ Spec (.of k)).smoothLocus} {n : ℕ} [NeZero n]
  (A : NodalCycleNumbering p n)

/-- The boundary period character takes the oriented gluing product of the
restriction of a boundary-orthogonal class. -/
def boundaryPeriod : Multiplicative K[X,D] →* kˣ :=
  (Scheme.nodalPicardCycleMulEquiv A.endpoint_eq).toMonoidHom.comp
    (hD.restrictBoundaryOrthogonal hgenus)

/-- Evaluate the boundary period by restriction followed by the oriented Picard equivalence. -/
theorem boundaryPeriod_apply (a : Multiplicative K[X,D]) :
    hD.boundaryPeriod hgenus A a =
      Scheme.nodalPicardCycleMulEquiv A.endpoint_eq (hD.restrictBoundaryOrthogonal hgenus a) :=
  (rfl)

/-- Reindexing a cycle acts on the entire character through the orientation sign. -/
@[simp] theorem boundaryPeriod_reindex (g : DihedralGroup n) :
    hD.boundaryPeriod hgenus (A.reindex g) =
      hD.boundaryPeriod hgenus A ^ (DihedralGroup.cycleOrientationSign g : ℤ) := by
  apply MonoidHom.ext
  intro a
  rw [pow_apply, boundaryPeriod_apply, boundaryPeriod_apply,
    A.nodalPicardCycleMulEquiv_reindex]

@[simp] theorem boundaryPeriod_rotate (j : ZMod n) :
    hD.boundaryPeriod hgenus (A.rotate j) = hD.boundaryPeriod hgenus A := by
  apply MonoidHom.ext
  intro a
  rw [boundaryPeriod_apply, boundaryPeriod_apply, A.nodalPicardCycleMulEquiv_rotate]

@[simp] theorem boundaryPeriod_reverse :
    hD.boundaryPeriod hgenus A.reverse = (hD.boundaryPeriod hgenus A)⁻¹ := by
  apply MonoidHom.ext
  intro a
  rw [inv_apply, boundaryPeriod_apply, boundaryPeriod_apply,
    A.nodalPicardCycleMulEquiv_reverse]

/-- Injectivity depends only on restriction to the boundary, independently of
the chosen cycle numbering. -/
theorem boundaryPeriod_injective_iff :
    Function.Injective (hD.boundaryPeriod hgenus A) ↔
      Function.Injective (hD.restrictBoundaryOrthogonal hgenus) :=
  (Scheme.nodalPicardCycleMulEquiv A.endpoint_eq).injective.of_comp_iff _

/-- A boundary-orthogonal class has period one exactly when its restriction to
the boundary is trivial. -/
@[simp]
theorem boundaryPeriod_eq_one_iff (a : Multiplicative K[X,D]) :
    hD.boundaryPeriod hgenus A a = 1 ↔ pullback D.subschemeι a.toAdd.val.toMul = 1 := by
  rw [boundaryPeriod_apply, ← map_one (Scheme.nodalPicardCycleMulEquiv A.endpoint_eq),
    (Scheme.nodalPicardCycleMulEquiv A.endpoint_eq).injective.eq_iff,
    restrictBoundaryOrthogonal_eq_one_iff]

section Pullback

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k] [IsIntegral Y]
  [SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))]
  {E : Y.IdealSheafData} [PrestableFamily (E.subscheme ↘ Spec (.of k))]
  (hE : E.IsEffectiveCartier)

local notation "C'" => IdealSheafData.subscheme E

variable (hgenus' : ∀ v : irreducibleComponents (E.subscheme.singularLocus k).blowup,
    (E.subscheme.blowupComponent (K := k) v).toScheme.genus k = 0)

variable {ι' : Type v'} {p' : ι' → (E.subscheme ↘ Spec (.of k)).smoothLocus}
  (B : NodalCycleNumbering p' n)

/-- A morphism inducing an isomorphism of numbered boundaries pulls back the
period with exponent the orientation sign of the induced branch permutation. -/
theorem boundaryPeriod_pullback (f : X ⟶ Y) (g : C ≅ C') [g.hom.IsOver (Spec (.of k))]
    (hcomm : D.subschemeι ≫ f = g.hom ≫ E.subschemeι) (a : K[Y,E]) :
    hD.boundaryPeriod hgenus A (Multiplicative.ofAdd
      (hD.boundaryOrthogonalPullback hgenus hE hgenus' f hcomm
        (g.singularLocusBlowupCommSq (R := k)) a)) =
      hE.boundaryPeriod hgenus' B (Multiplicative.ofAdd a) ^
        (DihedralGroup.cycleOrientationSign (g.boundaryCycleAction A B) : ℤ) := by
  rw [boundaryPeriod_apply, restrictBoundaryOrthogonal_pullback, boundaryPeriod_apply]
  exact g.nodalPicardCycleMulEquiv_pullback_boundaryCycleAction A B _

end Pullback

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
