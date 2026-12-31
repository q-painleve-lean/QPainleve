/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.CyclicOrder.RayCycle
public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.ChargeKernel
public import TauCeti.Geometry.Toric.Algebraic.Surface.BoundaryOrthogonal

/-!
# Geometric–combinatorial bridge for the boundary orthogonal complement

For a complete regular toric surface `X_Φ` over a field `k` equipped with a positively oriented
cyclic ray numbering `u : ZMod n ≃ Φ.Ray` and a finite family of internal blow-up centers on rays
`s : κ → Φ.Ray`, this file bridges QPainleve's geometric marked Picard group
`Additive (LineBundleClass (Φ.finiteFanScheme k)) × (κ → ℤ)` directly to Tau Ceti's combinatorial
blow-up model `ClassGroup c.ray × (κ → ℤ)` in
`TauCeti.Geometry.Toric.Algebraic.Surface.BoundaryOrthogonal`.

## Main declarations

* `TauCeti.Toric.Fan.rayCycleBlowupPicardIsometry`: isometry identifying Tau Ceti's
  `RayCycle.blowupIntersectionForm` with the geometric marked intersection form
  `Chow.intersectionBilinForm.prod (-dotProductBilin)`.
* `TauCeti.Toric.Fan.rayCycleBlowupPicardIsometry_strictBoundaryClass`: maps each combinatorial
  strict boundary class `c.strictBoundaryClass (u.symm ∘ s) l` to the geometric marked boundary
  class `markedBoundaryMap k hΦ s (Pi.single (u l) 1)`.
* `TauCeti.Toric.Fan.rayCycleBoundaryOrthogonalIsometry`: isometry between Tau Ceti's
  `RayCycle.boundaryOrthogonal` and the geometric boundary orthogonal complement.
* `TauCeti.Toric.Fan.val_boundaryOrthogonalToRelation_rayCycleBoundaryOrthogonalIsometry`:
  identifies QPainleve's `boundaryOrthogonalToRelation` with Tau Ceti's
  `RayCycle.toricCoordEquiv`.
* `TauCeti.Toric.Fan.finrank_markedBoundary_orthogonal_of_span_baseChange`,
  `TauCeti.Toric.Fan.markedBoundary_orthogonal_eq_bot_of_card_le_one`, and
  `TauCeti.Toric.Fan.orderedForm_boundaryOrthogonalToRelation`: rank formula, triviality for
  `#κ ≤ 1`, and the clockwise ordered-form identity transported directly from Tau Ceti.
-/

public noncomputable section

open AlgebraicGeometry
open TauCeti.AlgebraicGeometry (LineBundleClass)
open TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V κ : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Fintype κ]

variable (k : Type u) [Field k] [Nonempty Φ.cones]
  [(Φ.finiteFanScheme k).IsProjectiveOver k]
  [SmoothOfRelativeDimension 2 (Φ.finiteFanScheme k ↘ Spec (.of k))]

local notation "X" => Φ.finiteFanScheme k
local notation "B" => intersectionBilinForm k X
local notation "Q" =>
  LinearMap.BilinForm.prod B (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (κ → ℤ)))

/-- The product of `rayCyclePicardIsometry` with the identity on exceptional coordinates gives an
isometry between Tau Ceti's combinatorial `RayCycle.blowupIntersectionForm` and the geometric
marked Picard intersection form `B × (-dotProduct)`. -/
def rayCycleBlowupPicardIsometry (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Module.Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ) :
    letI : Module.Free ℤ N := Module.Free.of_basis b
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
    (c.blowupIntersectionForm hN κ).IsometryEquiv Q where
  toLinearEquiv :=
    (Φ.rayCycleClassGroupEquivPicard k hΦ b u (fun j ↦ (hu j).1)).prodCongr
      (LinearEquiv.refl ℤ (κ → ℤ))
  map_app' p q := by
    let : Module.Free ℤ N := Module.Free.of_basis b
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    change (Q) (Φ.rayCycleClassGroupEquivPicard k hΦ b u (fun j ↦ (hu j).1) p.1, p.2)
        (Φ.rayCycleClassGroupEquivPicard k hΦ b u (fun j ↦ (hu j).1) q.1, q.2) =
      (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).blowupIntersectionForm hN κ p q
    simp only [LinearMap.BilinForm.prod_apply, LinearMap.neg_apply, dotProductBilin_apply_apply,
      dotProduct, RayCycle.blowupIntersectionForm_apply,
      Φ.intersectionBilinForm_rayCycleClassGroupEquivPicard k hΦ hc b u hu, sub_eq_add_neg]

@[simp]
theorem rayCycleBlowupPicardIsometry_apply (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Module.Basis (Fin 2) ℤ N) {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (p : Toric.ClassGroup (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).ray × (κ → ℤ)) :
    Φ.rayCycleBlowupPicardIsometry k hΦ hc b u hu p =
      (Φ.rayCycleClassGroupEquivPicard k hΦ b u (fun j ↦ (hu j).1) p.1, p.2) :=
  (rfl)

/-- `rayCycleBlowupPicardIsometry` maps each combinatorial strict boundary class to the
corresponding geometric marked boundary class. -/
theorem rayCycleBlowupPicardIsometry_strictBoundaryClass [DecidableEq Φ.Ray]
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (s : κ → Φ.Ray) (l : ZMod n) :
    Φ.rayCycleBlowupPicardIsometry k hΦ hc b u hu
        ((Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).strictBoundaryClass (u.symm ∘ s) l) =
      markedBoundaryMap k hΦ s (Pi.single (u l) 1) := by
  let : Module.Free ℤ N := Module.Free.of_basis b
  let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  rw [Φ.rayCycleBlowupPicardIsometry_apply k hΦ hc b u hu, markedBoundaryMap_apply]
  apply Prod.ext
  · simp only [RayCycle.strictBoundaryClass_fst, RayCycle.rayDivisorClass_eq_divisorClass_single,
      Φ.rayCycleClassGroupEquivPicard_divisorClass]
    congr 1
    funext ρ
    obtain ⟨m, rfl⟩ := u.surjective ρ
    simp [Pi.single_apply]
  · funext a
    simp [RayCycle.strictBoundaryClass_snd, Pi.single_apply, Equiv.symm_apply_eq, apply_ite]

/-- Under `rayCycleBlowupPicardIsometry`, the span of Tau Ceti's combinatorial strict boundary
classes maps onto the range of `markedBoundaryMap`. -/
theorem map_span_strictBoundaryClass_eq_range_markedBoundaryMap
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (s : κ → Φ.Ray) :
    let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
    (Submodule.span ℤ (Set.range (c.strictBoundaryClass (u.symm ∘ s)))).map
        (Φ.rayCycleBlowupPicardIsometry k hΦ hc b u hu).toLinearEquiv.toLinearMap =
      LinearMap.range (markedBoundaryMap k hΦ s) := by
  classical
  dsimp only
  let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  rw [Submodule.map_span, ← Set.range_comp, range_markedBoundaryMap_eq_span k hΦ s]
  congr 1
  ext y
  simp only [Set.mem_range, Function.comp_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨l, rfl⟩
    refine ⟨u l, ?_⟩
    change (Φ.rayChartDivisorToPicard k hΦ (Pi.single (u l) 1),
        fun j ↦ if s j = u l then -1 else 0) =
      Φ.rayCycleBlowupPicardIsometry k hΦ hc b u hu (c.strictBoundaryClass (u.symm ∘ s) l)
    rw [Φ.rayCycleBlowupPicardIsometry_strictBoundaryClass k hΦ hc b u hu s l,
      markedBoundaryMap_apply]
    exact Prod.ext rfl (funext fun a ↦ by simp [Pi.single_apply, apply_ite])
  · rintro ⟨ρ, rfl⟩
    obtain ⟨l, rfl⟩ := u.surjective ρ
    refine ⟨l, ?_⟩
    change Φ.rayCycleBlowupPicardIsometry k hΦ hc b u hu (c.strictBoundaryClass (u.symm ∘ s) l) =
      (Φ.rayChartDivisorToPicard k hΦ (Pi.single (u l) 1),
        fun j ↦ if s j = u l then -1 else 0)
    rw [Φ.rayCycleBlowupPicardIsometry_strictBoundaryClass k hΦ hc b u hu s l,
      markedBoundaryMap_apply]
    exact Prod.ext rfl (funext fun a ↦ by simp [Pi.single_apply, apply_ite])

/-- Membership in Tau Ceti's combinatorial `RayCycle.boundaryOrthogonal` is equivalent to
membership of its image in the geometric boundary orthogonal complement. -/
theorem rayCycleBlowupPicardIsometry_mem_orthogonal_iff
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (s : κ → Φ.Ray)
    (p : Toric.ClassGroup (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).ray × (κ → ℤ)) :
    letI : Module.Free ℤ N := Module.Free.of_basis b
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
    Φ.rayCycleBlowupPicardIsometry k hΦ hc b u hu p ∈
        (Q).orthogonal (LinearMap.range (markedBoundaryMap k hΦ s)) ↔
      p ∈ c.boundaryOrthogonal hN (u.symm ∘ s) := by
  dsimp only
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  let e := Φ.rayCycleBlowupPicardIsometry (κ := κ) k hΦ hc b u hu
  rw [c.boundaryOrthogonal_def hN (κ := κ) (u.symm ∘ s),
    ← Φ.map_span_strictBoundaryClass_eq_range_markedBoundaryMap k hΦ hc b u hu s]
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  constructor
  · intro h z hz
    have h' := h (e z) ⟨z, hz, rfl⟩
    rwa [e.map_app p z] at h'
  · rintro h _ ⟨z, hz, rfl⟩
    exact (e.map_app p z).trans (h z hz)

/-- **Boundary-orthogonal isometry.** Restricting `rayCycleBlowupPicardIsometry` identifies Tau
Ceti's combinatorial `RayCycle.boundaryOrthogonal` with the geometric boundary orthogonal
complement, preserving the restricted intersection pairings. -/
def rayCycleBoundaryOrthogonalIsometry
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (s : κ → Φ.Ray) :
    letI : Module.Free ℤ N := Module.Free.of_basis b
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
    ((c.blowupIntersectionForm hN κ).restrict (c.boundaryOrthogonal hN (u.symm ∘ s))).IsometryEquiv
      ((Q).restrict ((Q).orthogonal (LinearMap.range (markedBoundaryMap k hΦ s)))) where
  toLinearEquiv :=
    letI : Module.Free ℤ N := Module.Free.of_basis b
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
    (Φ.rayCycleBlowupPicardIsometry k hΦ hc b u hu).toLinearEquiv.ofSubmodules
      (c.boundaryOrthogonal hN (u.symm ∘ s))
      ((Q).orthogonal (LinearMap.range (markedBoundaryMap k hΦ s)))
      (Submodule.ext fun y ↦ by
        obtain ⟨p, rfl⟩ :=
          (Φ.rayCycleBlowupPicardIsometry k hΦ hc b u hu).toLinearEquiv.surjective y
        rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
        exact (Φ.rayCycleBlowupPicardIsometry_mem_orthogonal_iff k hΦ hc b u hu s p).symm)
  map_app' p q :=
    (Φ.rayCycleBlowupPicardIsometry k hΦ hc b u hu).map_app q.val p.val

@[simp]
theorem coe_rayCycleBoundaryOrthogonalIsometry_apply
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (s : κ → Φ.Ray)
    (p : letI : Module.Free ℤ N := Module.Free.of_basis b
      let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
      (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).boundaryOrthogonal hN (u.symm ∘ s)) :
    (Φ.rayCycleBoundaryOrthogonalIsometry k hΦ hc b u hu s p).val =
      Φ.rayCycleBlowupPicardIsometry k hΦ hc b u hu p.val :=
  (rfl)

/-- Under `rayCycleBoundaryOrthogonalIsometry`, QPainleve's `boundaryOrthogonalToRelation` agrees
coordinatewise with Tau Ceti's `RayCycle.toricCoordEquiv`. -/
@[simp]
theorem val_boundaryOrthogonalToRelation_rayCycleBoundaryOrthogonalIsometry
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (s : κ → Φ.Ray)
    (p : letI : Module.Free ℤ N := Module.Free.of_basis b
      let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
      (Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)).boundaryOrthogonal hN (u.symm ∘ s)) :
    letI : Module.Free ℤ N := Module.Free.of_basis b
    let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
    let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
    (boundaryOrthogonalToRelation k hΦ s B
        (Φ.rayCycleBoundaryOrthogonalIsometry k hΦ hc b u hu s p)).val =
      (c.toricCoordEquiv hN (u.symm ∘ s) p).val := by
  dsimp only
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  rw [boundaryOrthogonalToRelation_apply, coe_rayCycleBoundaryOrthogonalIsometry_apply,
    rayCycleBlowupPicardIsometry_apply, RayCycle.coe_toricCoordEquiv_apply]

/-- **Rank formula for `D^⊥`.** When the primitive generators of the center rays span `ℚ ⊗[ℤ] N`,
the geometric boundary orthogonal complement has rank `#κ - 2`. -/
theorem finrank_markedBoundary_orthogonal_of_span_baseChange
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N) (s : κ → Φ.Ray)
    (hspan : Submodule.span ℚ
      (Set.range fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] (s j).primitiveGenerator) = ⊤) :
    Module.finrank ℤ ((Q).orthogonal (LinearMap.range (markedBoundaryMap k hΦ s))) =
      Fintype.card κ - 2 := by
  obtain ⟨n, hn, u, hu⟩ := exists_cyclicRayNumbering b hΦ hc
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  have hcspan : Submodule.span ℚ (Set.range fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] c ((u.symm ∘ s) j)) = ⊤ := by
    simpa [c, Function.comp_apply, Equiv.apply_symm_apply] using hspan
  rw [← (Φ.rayCycleBoundaryOrthogonalIsometry k hΦ hc b u hu s).toLinearEquiv.finrank_eq]
  exact c.finrank_boundaryOrthogonal_of_span_baseChange hN (u.symm ∘ s) hcspan

/-- With at most one internal blow-up center (`#κ ≤ 1`), the geometric boundary orthogonal
complement is trivial. -/
theorem markedBoundary_orthogonal_eq_bot_of_card_le_one
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N) (s : κ → Φ.Ray)
    (hκ : Fintype.card κ ≤ 1) :
    (Q).orthogonal (LinearMap.range (markedBoundaryMap k hΦ s)) = ⊥ := by
  obtain ⟨n, hn, u, hu⟩ := exists_cyclicRayNumbering b hΦ hc
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨p, hp⟩ :=
    (Φ.rayCycleBoundaryOrthogonalIsometry k hΦ hc b u hu s).toLinearEquiv.surjective ⟨y, hy⟩
  have hp0 : p = 0 := Subtype.ext ((Submodule.mem_bot ℤ).mp
    (c.boundaryOrthogonal_eq_bot_of_card_le_one hN (u.symm ∘ s) hκ ▸ p.property))
  have hy0 : (⟨y, hy⟩ : (Q).orthogonal (LinearMap.range (markedBoundaryMap k hΦ s))) = 0 := by
    rw [← hp, hp0, map_zero]
  exact (Submodule.mem_bot ℤ).mpr (congrArg Subtype.val hy0)

/-- **Clockwise ordered-form identity.** When `κ` is linearly ordered so that the center rays
appear in clockwise order along the cyclic numbering starting at `i₀`, Tau Ceti's ordered form on
`ker V` evaluated on `boundaryOrthogonalToRelation` is the negative of the geometric marked
intersection form. -/
theorem orderedForm_boundaryOrthogonalToRelation [LinearOrder κ]
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
    {n : ℕ} [NeZero n] (u : ZMod n ≃ Φ.Ray)
    (hu : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ)
    (s : κ → Φ.Ray) (i₀ : ZMod n)
    (hs : Monotone ((TauCeti.zmodTorsorClockwiseEquiv i₀).symm ∘ u.symm ∘ s))
    (x y : (Q).orthogonal (LinearMap.range (markedBoundaryMap k hΦ s))) :
    LinearMap.BilinForm.orderedForm b.det.toMultilinearMap.toBilinMap
        (Ray.primitiveGenerator (Phi := Φ) ∘ s)
        (boundaryOrthogonalToRelation k hΦ s B x).val
        (boundaryOrthogonalToRelation k hΦ s B y).val = -Q x.val y.val := by
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  let e := Φ.rayCycleBoundaryOrthogonalIsometry k hΦ hc b u hu s
  obtain ⟨p, rfl⟩ := e.toLinearEquiv.surjective x
  obtain ⟨q, rfl⟩ := e.toLinearEquiv.surjective y
  have hccomp : c ∘ (u.symm ∘ s) = Ray.primitiveGenerator (Phi := Φ) ∘ s := by
    funext j
    simp [c]
  have hord := c.orderedForm_toricCoordEquiv hN (u.symm ∘ s) i₀ hs p q
  change LinearMap.BilinForm.orderedForm b.det.toMultilinearMap.toBilinMap
      (Ray.primitiveGenerator (Phi := Φ) ∘ s)
      (boundaryOrthogonalToRelation k hΦ s B (e p)).val
      (boundaryOrthogonalToRelation k hΦ s B (e q)).val = -Q (e p).val (e q).val
  rw [Φ.val_boundaryOrthogonalToRelation_rayCycleBoundaryOrthogonalIsometry k hΦ hc b u hu s p,
    Φ.val_boundaryOrthogonalToRelation_rayCycleBoundaryOrthogonalIsometry k hΦ hc b u hu s q]
  rw [← hccomp, hord]
  exact congrArg Neg.neg (e.map_app q p).symm

/-- The geometric boundary orthogonal complement is saturated in the marked Picard group. -/
theorem isClosed_saturation_markedBoundary_orthogonal
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N) (s : κ → Φ.Ray) :
    (Submodule.saturation (nonZeroDivisors ℤ)).IsClosed
      ((Q).orthogonal (LinearMap.range (markedBoundaryMap k hΦ s))) := by
  obtain ⟨n, hn, u, hu⟩ := exists_cyclicRayNumbering b hΦ hc
  let : Module.Free ℤ N := Module.Free.of_basis b
  let hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let c := Φ.rayCycleOfCyclicRays b u (fun j ↦ (hu j).1)
  let e := Φ.rayCycleBlowupPicardIsometry (κ := κ) k hΦ hc b u hu
  rw [Submodule.isClosed_saturation_iff]
  intro r hr y hy
  obtain ⟨p, rfl⟩ := e.toLinearEquiv.surjective y
  have hy' : e (r • p) ∈ (Q).orthogonal (LinearMap.range (markedBoundaryMap k hΦ s)) := by
    rw [map_smul]
    exact hy
  exact (Φ.rayCycleBlowupPicardIsometry_mem_orthogonal_iff k hΦ hc b u hu s p).mpr
    (Submodule.isClosed_saturation_iff.mp
      (c.isClosed_saturation_boundaryOrthogonal hN (u.symm ∘ s)) r hr p
      ((Φ.rayCycleBlowupPicardIsometry_mem_orthogonal_iff k hΦ hc b u hu s (r • p)).mp hy'))

end TauCeti.Toric.Fan
