/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Mutation.Tropical
public import QPainleve.SignedClusterModularGroup.Realization.NumberedRays

/-!
# Boundary labels from tropical words

The tropical action on the orders of the independent X coordinates computes the
forward action on the numbered components of a marked boundary. In an ordered
toric presentation the order vectors use the surviving rays. With finite-index
target charges, a finite search among these rays recovers the target label.

The valuation transport is `Fan.rayBoundaryOrders_eq_tropical_of_comp_contractedXEvaluation`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory DihedralGroup Multiplicative Quiver
open QPainleve.Cluster TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric

namespace QPainleve.SignedClusterModularGroup

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀]

local notation "S" => Spec (CommRingCat.of k₀)
local notation "Xtor[" r "]" => Spec (CommRingCat.of (LaurentRing k₀ (Fin r)))
local notation "Dtor[" k "," Φ "]" =>
  Scheme.IdealSheafData.subscheme (Fan.boundaryIdealSheaf Φ k)
local notation "Pic[" Φ "," r "]" =>
  Additive (LineBundleClass (Fan.finiteFanScheme k₀ Φ)) × (Fin r → ℤ)
local notation "center" c:arg => (fun j : Fin _ ↦ c (ofAdd (Pi.single j 1)))

section Source

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [hΦ₀ : Nonempty Φ.cones]
  {r m n : ℕ} [NeZero m] [NeZero n] {L : Type} [AddCommGroup L]
  {B : LinearMap.BilinForm ℤ L}
  {M : MarkedSurface k₀ n B (Spec (.of (LaurentRing k₀ (Fin r))))}
  {b : Module.Basis (Fin 2) ℤ N} {s : Fin r → Φ.Ray} {hΦ : Φ.IsRegular}
  [PrestableFamily (Dtor[k₀,Φ] ↘ Spec (.of k₀))]
  {α : Type*} {a : α → (Dtor[k₀,Φ] ↘ Spec (.of k₀)).smoothLocus}
  {T : Scheme.NodalCycleNumbering a m} {o : ZMod m}
  {μ : L →ₗ[ℤ] Additive (LineBundleClass (Φ.finiteFanScheme k₀)) × (Fin r → ℤ)}
  {c : Multiplicative (Fin r → ℤ) →* k₀ˣ}
  (p : ContractedToricFiber b s hΦ T o μ c M)

variable {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
  {i' : N' →+ V'} {Ψ : Fan i'} [hΨ₀ : Nonempty Ψ.cones]
  {m' : ℕ} [NeZero m'] {L' : Type} [AddCommGroup L']
  {B' : LinearMap.BilinForm ℤ L'}
  {M' : MarkedSurface k₀ n B' (Spec (.of (LaurentRing k₀ (Fin r))))}
  {b' : Module.Basis (Fin 2) ℤ N'} {s' : Fin r → Ψ.Ray} {hΨ : Ψ.IsRegular}
  [PrestableFamily (Dtor[k₀,Ψ] ↘ Spec (.of k₀))]
  {α' : Type*} {a' : α' → (Dtor[k₀,Ψ] ↘ Spec (.of k₀)).smoothLocus}
  {T' : Scheme.NodalCycleNumbering a' m'} {o' : ZMod m'}
  {μ' : L' →ₗ[ℤ] Additive (LineBundleClass (Ψ.finiteFanScheme k₀)) × (Fin r → ℤ)}
  {c' : Multiplicative (Fin r → ℤ) →* k₀ˣ}
  (q : ContractedToricFiber b' s' hΨ T' o' μ' c' M')
  {E E' : SkewExchangeMatrix (Fin r)} {w : Word E E'}

local notation "trop[" w "]" =>
  DFunLike.coe (F := Equiv.Perm (Fin r → ℤ))
    (CategoryTheory.Functor.map (Paths.lift (tropicalPrefunctor (A := ℤ) (Fin r))) w)

namespace FiberRealization

variable {p q}
variable {I : B'.IsometryEquiv B} {g : DihedralGroup n}
  (R : FiberRealization M M' (w.xRationalMap k₀) I g)
  (hcΦ : Φ.IsComplete)
  (hE : E.matrix = chargeExchangeMatrix b.detDualEquiv.toLinearMap (Fan.rayChargeMap s))

include R hcΦ hE in
/-- The order vector of the image of a numbered component under a signed word
is the tropical word applied to the source vector. This formula applies at every
center with a fiber realization, including for charges of deficient rank. -/
theorem rayBoundaryOrders_tropical (j : ZMod n) :
    Fan.rayBoundaryOrders b' s' (q.numberedBoundaryRays (cycleVertexPerm g j)) =
      trop[w] (Fan.rayBoundaryOrders b s (p.numberedBoundaryRays j)) := by
  have heval := R.evaluation_eq
  rw [p.evaluation_eq, q.evaluation_eq] at heval
  have hpoint := M.map_boundaryPrime R.iso j
  rw [R.boundaryAction_eq] at hpoint
  have himage :
      (SurfacePair.surfaceIso R.iso).hom
        (M.imageCycle.boundaryPrimeEquiv M.isEffectiveCartier_boundaryIdeal j).val =
        (M'.imageCycle.boundaryPrimeEquiv M'.isEffectiveCartier_boundaryIdeal
          (cycleVertexPerm g j)).val := by
    simpa only [NumberedSurfacePair.coe_boundaryPrime,
      Scheme.NodalCycleNumbering.boundaryPrimeEquiv_apply_val,
      NumberedSurfacePair.imageCycle_genericPoint,
      CodimensionOnePoint.coe_mapOfIsOpenImmersion] using
      congrArg Subtype.val hpoint
  simpa only [ContractedToricFiber.numberedBoundaryRays_apply,
    ContractedToricFiber.boundaryRayEmbedding_def] using
    Fan.rayBoundaryOrders_eq_tropical_of_comp_contractedXEvaluation
      k₀ b b' s s' hΦ hΨ c c' p.projection q.projection w (SurfacePair.surfaceIso R.iso)
      p.support_comap q.support_comap hcΦ hE heval _ _ himage

include R hcΦ hE in
/-- Searching the surviving target rays at the tropical order vector returns the
forward label of the source component, read as an element of `Fin n`. -/
theorem boundaryRayOfOrders_eq_some_cycleVertexPerm
    (hindex : (Fan.rayChargeMap s').range.toAddSubgroup.index ≠ 0) (j : ZMod n) :
    Fan.boundaryRayOfOrders b' s'
      ((ZMod.finEquiv n).toEquiv.toEmbedding.trans (q.numberedBoundaryRays))
      (trop[w] (Fan.rayBoundaryOrders b s (p.numberedBoundaryRays j))) =
        some ((ZMod.finEquiv n).toEquiv.symm (cycleVertexPerm g j)) := by
  apply (Fan.boundaryRayOfOrders_eq_some_iff _ _ _ _ hindex _).mpr
  simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
      R.rayBoundaryOrders_tropical (p := p) (q := q) hcΦ hE j

end FiberRealization

namespace GeometricRealization

variable {U₀ U₁ : Over (Spec (.of k₀))} [Nonempty U₀.left] [Smooth U₀.hom]
  {P₀ : Point U₀ → MarkedSurface k₀ n B (Spec (.of (LaurentRing k₀ (Fin r))))}
  {P₁ : Point U₁ → MarkedSurface k₀ n B' (Spec (.of (LaurentRing k₀ (Fin r))))}
  {C : U₀.left.PartialMap U₁.left} [IsDominant C.hom] [C.IsOver U₀.hom U₁.hom]

/-- Start the signed tropical word at the fixed toric origin and search the surviving
target rays at any center in the realization domain. The result is the forward image of
component zero in the marked boundary numbering. -/
theorem boundaryRayOfOrders_eq_some_boundaryPerm
    (R : GeometricRealization P₀ P₁ C (w.xRationalMap k₀)) (x : CenterPoint C)
    (p₀ : ContractedToricFiber b s hΦ T o μ c (P₀ (x ≫ C.domainSource)))
    (p₁ : ContractedToricFiber b' s' hΨ T' o' μ' c' (P₁ (x ≫ C.domainTarget)))
    (hcΦ : Φ.IsComplete)
    (hE : E.matrix = chargeExchangeMatrix b.detDualEquiv.toLinearMap (Fan.rayChargeMap s))
    (hindex : (Fan.rayChargeMap s').range.toAddSubgroup.index ≠ 0) :
    Fan.boundaryRayOfOrders b' s'
      ((ZMod.finEquiv n).toEquiv.toEmbedding.trans (p₁.numberedBoundaryRays))
      (trop[w] (Fan.rayBoundaryOrders b s
        ((Φ.boundaryNormalizationComponentEquiv k₀).symm (T.component o)))) =
      some ((ZMod.finEquiv n).toEquiv.symm (R.boundaryPerm 0)) := by
  have h := (R.fiber x).boundaryRayOfOrders_eq_some_cycleVertexPerm
    (p := p₀) (q := p₁) hcΦ hE hindex 0
  simpa only [p₀.numberedBoundaryRays_zero, R.boundaryPerm_def] using h

end GeometricRealization

end Source

end QPainleve.SignedClusterModularGroup
