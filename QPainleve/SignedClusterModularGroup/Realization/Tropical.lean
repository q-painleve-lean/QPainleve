/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Mutation.Tropical
public import QPainleve.SignedClusterModularGroup.Realization.Models

import QPainleve.Geometry.Toric.Fan.Boundary.NumberedPrime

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

namespace ContractedToricFiber

/-- Each numbered component of a contracted boundary determines its surviving toric ray. -/
def numberedBoundaryRays (hM : M.boundaryIdeal.IsEffectiveCartier) : ZMod n ↪ Φ.Ray :=
  (M.imageCycle.boundaryPrimeEquiv hM).toEmbedding.trans p.boundaryRayEmbedding

/-- The ray at a numbered component is the strict transform of its boundary prime. -/
theorem numberedBoundaryRays_apply (hM : M.boundaryIdeal.IsEffectiveCartier) (j : ZMod n) :
    p.numberedBoundaryRays hM j =
      p.boundaryRayEmbedding (M.imageCycle.boundaryPrimeEquiv hM j) :=
  (rfl)

/-- The numbered rays are exactly the surviving rays of the contraction. -/
theorem range_numberedBoundaryRays (hM : M.boundaryIdeal.IsEffectiveCartier) :
    Set.range (p.numberedBoundaryRays hM) =
      Set.range p.boundaryRayEmbedding := by
  rw [numberedBoundaryRays, Function.Embedding.coe_trans,
    Equiv.coe_toEmbedding, (M.imageCycle.boundaryPrimeEquiv hM).surjective.range_comp]

/-- A ray occurs in the boundary numbering exactly when its strict prime
projects to a boundary prime of the contracted surface. -/
theorem mem_range_numberedBoundaryRays_iff (hM : M.boundaryIdeal.IsEffectiveCartier) (ρ : Φ.Ray) :
    ρ ∈ Set.range (p.numberedBoundaryRays hM) ↔
      p.projection (Fan.internalBlowupBoundaryPrimeEquiv k₀ hΦ b s (center c) ρ).val ∈
        M.boundaryIdeal.boundaryPrimes := by
  rw [p.range_numberedBoundaryRays, boundaryRayEmbedding_def,
    Fan.mem_range_contractedBoundaryRayEmbedding_iff]

/-- A numbered toric component gives the ray of a contracted component exactly
when its generic point maps to that contracted component's generic point. -/
theorem numberedBoundaryRays_eq_iff (hM : M.boundaryIdeal.IsEffectiveCartier)
    (j : ZMod n) (k : ZMod m) :
    p.numberedBoundaryRays hM j =
        (Φ.boundaryNormalizationComponentEquiv k₀).symm (T.component k) ↔
      p.boundaryMap (T.componentGenericPoint k) = M.cycle.componentGenericPoint j := by
  rw [numberedBoundaryRays, Function.Embedding.trans_apply, boundaryRayEmbedding_def,
    Fan.contractedBoundaryRayEmbedding_eq_iff, Fan.internalBlowupBoundaryPrime_val,
    Equiv.apply_symm_apply, ← T.componentGenericPoint_def,
    ← Scheme.Hom.comp_apply, ← p.boundary_comp, Scheme.Hom.comp_apply,
    Equiv.toEmbedding_apply, Scheme.NodalCycleNumbering.boundaryPrimeEquiv_apply_val,
    M.imageCycle_genericPoint]
  exact M.pair.hom.left.isClosedEmbedding.injective.eq_iff

/-- The starting ray is determined by the toric numbering and the chosen origin,
independently of the center parameters. -/
@[simp]
theorem numberedBoundaryRays_zero (hM : M.boundaryIdeal.IsEffectiveCartier) :
    p.numberedBoundaryRays hM 0 =
      (Φ.boundaryNormalizationComponentEquiv k₀).symm (T.component o) :=
  (p.numberedBoundaryRays_eq_iff hM 0 o).mpr p.component_zero

/-- The orders of the independent X coordinates along the numbered boundary
components, indexed by `Fin n` for finite searches. Each row uses the surviving
toric ray of that component. -/
def numberedBoundaryOrders (hM : M.boundaryIdeal.IsEffectiveCartier) : Fin n → Fin r → ℤ :=
  Fan.rayBoundaryOrders b s ∘ p.numberedBoundaryRays hM ∘ (ZMod.finEquiv n).toEquiv

/-- The order vector of a numbered component is the order vector of its surviving ray. -/
theorem numberedBoundaryOrders_apply (hM : M.boundaryIdeal.IsEffectiveCartier) (j : Fin n) :
    p.numberedBoundaryOrders hM j =
      Fan.rayBoundaryOrders b s (p.numberedBoundaryRays hM ((ZMod.finEquiv n).toEquiv j)) :=
  (rfl)

/-- The order vector at component zero is determined by the toric origin. -/
@[simp]
theorem numberedBoundaryOrders_zero (hM : M.boundaryIdeal.IsEffectiveCartier) :
    p.numberedBoundaryOrders hM 0 =
      Fan.rayBoundaryOrders b s
        ((Φ.boundaryNormalizationComponentEquiv k₀).symm (T.component o)) := by
  have hz : (ZMod.finEquiv n).toEquiv 0 = 0 := (ZMod.finEquiv n).map_zero
  simp only [numberedBoundaryOrders_apply, hz, numberedBoundaryRays_zero]

/-- When the charges span a finite-index sublattice, distinct boundary components
have distinct order vectors. -/
theorem numberedBoundaryOrders_injective (hM : M.boundaryIdeal.IsEffectiveCartier)
    (hindex : (Fan.rayChargeMap s).range.toAddSubgroup.index ≠ 0) :
    Function.Injective (p.numberedBoundaryOrders hM) :=
  (Fan.rayBoundaryOrders_injective b s hindex).comp
    ((p.numberedBoundaryRays hM).injective.comp (ZMod.finEquiv n).injective)

end ContractedToricFiber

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
  (hM : (Scheme.Hom.ker M.pair.hom.left).IsEffectiveCartier)
  (hM' : (Scheme.Hom.ker M'.pair.hom.left).IsEffectiveCartier)
  (hcΦ : Φ.IsComplete)
  (hE : E.matrix = chargeExchangeMatrix b.detDualEquiv.toLinearMap (Fan.rayChargeMap s))

include R hcΦ hE in
/-- The order vector of the image of a numbered component under a signed word
is the tropical word applied to the source vector. This formula applies at every
center with a fiber realization, including for charges of deficient rank. -/
theorem rayBoundaryOrders_tropical (j : ZMod n) :
    Fan.rayBoundaryOrders b' s' (q.numberedBoundaryRays hM' (cycleVertexPerm g j)) =
      trop[w] (Fan.rayBoundaryOrders b s (p.numberedBoundaryRays hM j)) := by
  have heval := R.evaluation_eq
  rw [p.evaluation_eq, q.evaluation_eq] at heval
  have hpoint := M.map_boundaryPrime hM hM' R.iso j
  rw [R.boundaryAction_eq] at hpoint
  have himage :
      (SurfacePair.surfaceIso R.iso).hom (M.imageCycle.boundaryPrimeEquiv hM j).val =
        (M'.imageCycle.boundaryPrimeEquiv hM' (cycleVertexPerm g j)).val := by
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
      ((ZMod.finEquiv n).toEquiv.toEmbedding.trans (q.numberedBoundaryRays hM'))
      (trop[w] (Fan.rayBoundaryOrders b s (p.numberedBoundaryRays hM j))) =
        some ((ZMod.finEquiv n).toEquiv.symm (cycleVertexPerm g j)) := by
  apply (Fan.boundaryRayOfOrders_eq_some_iff _ _ _ _ hindex _).mpr
  simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
      R.rayBoundaryOrders_tropical (p := p) (q := q) hM hM' hcΦ hE j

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
    (h₀ : (P₀ (x ≫ C.domainSource)).boundaryIdeal.IsEffectiveCartier)
    (h₁ : (P₁ (x ≫ C.domainTarget)).boundaryIdeal.IsEffectiveCartier)
    (hcΦ : Φ.IsComplete)
    (hE : E.matrix = chargeExchangeMatrix b.detDualEquiv.toLinearMap (Fan.rayChargeMap s))
    (hindex : (Fan.rayChargeMap s').range.toAddSubgroup.index ≠ 0) :
    Fan.boundaryRayOfOrders b' s'
      ((ZMod.finEquiv n).toEquiv.toEmbedding.trans (p₁.numberedBoundaryRays h₁))
      (trop[w] (Fan.rayBoundaryOrders b s
        ((Φ.boundaryNormalizationComponentEquiv k₀).symm (T.component o)))) =
      some ((ZMod.finEquiv n).toEquiv.symm (R.boundaryPerm 0)) := by
  have h := (R.fiber x).boundaryRayOfOrders_eq_some_cycleVertexPerm
    (p := p₀) (q := p₁) h₀ h₁ hcΦ hE hindex 0
  simpa only [p₀.numberedBoundaryRays_zero, R.boundaryPerm_def] using h

end GeometricRealization

end Source

end QPainleve.SignedClusterModularGroup
