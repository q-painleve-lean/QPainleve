/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Exceptional.Degree
public import QPainleve.ToricQConnection.Exceptional.Vanishing
import QPainleve.ToricQConnection.Ray.Marked.Degree
import QPainleve.LinearAlgebra.Exact.Finiteness

/-!
# The shifted class of a marked diagram on an internal blowup

The marking `σ` assigns each edge to one center in the blowup order.
The ray labels `ρ` need not exhaust the fan. Assume the shifted class
is orthogonal to the strict boundary and has exceptional degrees equal
to the negatives of the edge indices. Then the diagram weight computes
its pullback degree. At zero weight its exceptional coordinates determine
the entire class. The reverse order on repeated centers controls the sign
when the Euler shift vanishes.
-/

public section

open AlgebraicGeometry CategoryTheory
open QPainleve TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry
open Filter.TendstoCofinite TauCeti.AlgebraicGeometry.Chow

open TauCeti.Toric TauCeti.Toric.Fan

namespace QPainleve.ToricQConnection.LocalizedRay

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}
  {n : ℕ} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)
  (c : Fin n → kˣ)

local notation "Pic" Y:arg => Additive (LineBundleClass Y)
local notation "d₂" => Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "model" => internalBlowupTower k b s c
local notation "U" => WithBoundary.toTower (Sigma.snd model)
local notation "hU" => isClosedPointTower_internalBlowupTower k b s c
local notation "D" ρ:arg =>
  @strictRayBoundaryClass k _ _ N V _ _ _ i Φ hc.nonempty_cones n hΦ d₂ _ U hU ρ
local notation "E" j:arg => Additive.ofMul (BlowupTower.exceptionalClass U j)
local notation "H" a:arg => Φ.rayChartDivisorToPicard k (h₀ := hc.nonempty_cones) hΦ a
local notation "π" => BlowupTower.toBase U

local notation "Y" => Sigma.fst (internalBlowupTower k b s c)
local notation "fZ" => ((Φ.finiteFanScheme k) ↘ Spec (CommRingCat.of k))
local notation "B" => (@classIntersectionNumber k _ Y ⟨π ≫ fZ⟩)
local notation "⟪" x ", " y "⟫" => B (Additive.toMul x) (Additive.toMul y)
local notation "degE" y:arg => (fun j ↦ ⟪E j, y⟫)

variable {K R W ι : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] (A : ι → LocalizedRay K R W)
    (ρ : ι → Φ.Ray) (σ : (Σ r, Fin (A r).length) ≃ Fin n)
    (hs : ∀ r j, s (σ ⟨r, j⟩) = ρ r)

local notation "wt" a:arg => (∑ r, a (ρ r) * multiplicity (A r))
local notation "degH" a:arg x:arg =>
  B (LineBundleClass.pullback π (Additive.toMul (H a))) (Additive.toMul x)
local notation "χA" => LinearMap.index (LinearMap.gluingDifference (fun r ↦ toTorus (A r)))
local notation "ind" r:arg j:arg => LinearMap.index (edge (A r) j)

local notation "exc" =>
  markedExceptionalContribution (V := fun r j ↦ (vertex (A r) j : Type _))
    (fun r ↦ edge (A r)) U σ.toEmbedding

include hc hs

/-- The diagram weight is the pullback degree of the class plus the
Euler shift. This identity does not require the weights to be positive. -/
theorem sum_mul_multiplicity_eq_degree_add_mul [Fintype ι] [PerfectField k] (C δ : Pic Y) (χ : ℤ)
    (hy : ∀ p, ⟪D p, C + χ • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = -ind r j)
    (a : Φ.Ray → ℤ) :
    wt a = degH a C + χ * degH a δ := by
  have := hc.nonempty_cones
  let := Fintype.ofFinite Φ.Ray
  rw [sum_mul_mapDomain ρ a (fun r ↦ (A r).multiplicity),
    ← mapDomain_eq_mapDomain_multiplicity A σ.toEmbedding s ρ hs
      (degE (C + χ • δ)) (fun i hi ↦ (hi (σ.surjective i)).elim) he]
  exact dotProduct_mapDomain_exceptional_eq_add_mul k hΦ hc b s c C δ χ hy a

variable [IsAlgClosed k]
    (hk : ∀ r j, Module.Finite K (LinearMap.ker ((A r).edge j)))

include hk in
/-- A finite-dimensional torus leaves no component from the base surface
in a boundary-orthogonal class with the given marked degrees. Only the
individual localization kernels need be finite-dimensional. -/
theorem eq_markedExceptionalContribution_of_finite [Module.Finite K W]
    [∀ r, Module.Finite K (LinearMap.ker (A r).toTorus)]
    (y : Pic Y) (hy : ∀ p, ⟪D p, y⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), y⟫ = -ind r j) :
    y = exc := by
  have hf (r) : (A r).FiniteEdges := by
    have : Module.Finite K ((A r).vertex 0) :=
      Module.Finite.of_exact (A r).toTorus.exact_subtype_rangeRestrict
        (A r).toTorus.surjective_rangeRestrict
    have hv (j) : Module.Finite K ((A r).vertex j) :=
      LinearMap.finite_of_forall_finite_ker (V := fun j ↦ ↥((A r).vertex j)) (A r).edge (hk r) j
    exact (A r).finiteEdges_iff.mpr fun j ↦ ⟨hk r j, inferInstance⟩
  let r : Fin n → ι := fun i ↦ (σ.symm i).1
  have hr : ∀ i j, r (σ ⟨i, j⟩) = i := fun i j ↦ by simp [r]
  have hzero : ∀ i ∉ Set.range σ.toEmbedding, (degE y) i = 0 :=
    fun i hi ↦ (hi (σ.surjective i)).elim
  have hz : mapDomain r (degE y) = 0 :=
    (mapDomain_eq_multiplicity A r σ.toEmbedding hr (degE y) hzero he).trans
      (funext fun i ↦ ((A i).multiplicity_nonneg_and_eq_zero_iff_of_finite_ker (hf i)).2.mpr
        (A i).surjective_toTorus_of_finite)
  have hs' : s = ρ ∘ r := by
    funext j
    obtain ⟨⟨a, l⟩, rfl⟩ := σ.surjective j
    rw [Function.comp_apply, hr, hs]
  have hdeg : mapDomain s (degE y) = 0 :=
    (congrArg (fun f : Fin n → Φ.Ray ↦ mapDomain f (degE y)) hs').trans
      (mapDomain_comp_eq_zero_of_mapDomain_eq_zero r ρ _ hz)
  have := hc.nonempty_cones
  exact (eq_picardHom_of_mapDomain_eq_zero k hΦ hc b s c y hy hdeg).trans
    (picardHom_eq_markedExceptionalContribution (V := fun r j ↦ ↥((A r).vertex j))
      (fun r ↦ (A r).edge) (U) σ.toEmbedding (degE y) hzero he)

variable [Module.Finite K (LinearMap.ker (LinearMap.gluingDifference (fun r ↦ (A r).toTorus)))]
    (hf : ∀ r, (A r).FiniteEdges)
    {t : ∀ r, Fin (A r).length → K}
    (L : ∀ r, BoundaryChain (t r) (fun j ↦ ↥((A r).vertex j)))
    (hedge : ∀ r, (L r).forward = (A r).edge)
    (hord : ∀ r a b, ConsecutiveCenters (t r) a b → σ ⟨r, b⟩ < σ ⟨r, a⟩)
    (hlabel : ∀ r a b, t r a = t r b → c (σ ⟨r, a⟩) = c (σ ⟨r, b⟩))

include hedge hord hlabel

include hk in
/-- A boundary-orthogonal class with the marked edge degrees is anti-effective
when the torus is finite-dimensional and the gluing index is nonpositive.
It is nonzero as soon as one vertex is nonzero. -/
theorem subsingleton_and_class_sign_of_finite_of_index_nonpos
    [Module.Finite K W] (y : Pic Y) (hy : ∀ p, ⟪D p, y⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), y⟫ = -ind r j) (hχ : χA ≤ 0) :
    letI := isIntegral_internalBlowupTower k b s c (h₀ := hc.nonempty_cones) hΦ
    Subsingleton W ∧ (-y) ∈ (Y).effectiveClasses ∧
      (y = 0 ↔ ∀ r j, Subsingleton ((A r).vertex j)) := by
  have := hc.nonempty_cones
  let f := Φ.finiteFanSchemeToSpec k
  have : SmoothOfRelativeDimension 2 f := by
    exact d₂ ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  have : IsNoetherian (Φ.finiteFanScheme k) := isNoetherian_of_finiteType f
  let Z := Φ.boundaryIdealSheaf k
  let J := fun j ↦ (s j).internalCenter k b (c j)
  have hJ (j : Fin n) : ∃ p : Z.subscheme, IsClosed ({p} : Set Z.subscheme) ∧
      (J j).val = (Z.subscheme.fromSpecResidueField p).ker := by
    obtain ⟨p, hp, -, hpJ⟩ := (s j).exists_closedPoint_formallySmooth_internalCenter k b (c j)
    exact ⟨p, hp, hpJ⟩
  have hj (r a b') (h : t r a = t r b') : J (σ ⟨r, a⟩) = J (σ ⟨r, b'⟩) := by
    dsimp only [J]
    rw [hs, hs, hlabel r a b' h]
  have hker (r) : Module.Finite K (LinearMap.ker (A r).toTorus) := by
    have := LinearMap.isNoetherian_ker_of_gluingDifference (fun i ↦ (A i).toTorus) r
    infer_instance
  rw [eq_markedExceptionalContribution_of_finite k hΦ hc b s c A ρ σ hs hk y hy he]
  suffices ∀ [IsIntegral Y], Subsingleton W ∧ -exc ∈ (Y).effectiveClasses ∧
      (exc = 0 ↔ ∀ r j, Subsingleton ((A r).vertex j)) from
    @this (isIntegral_internalBlowupTower k b s c hΦ)
  rw [internalBlowupTower_eq_alongBoundary]
  intro
  exact exceptional_sign_of_index_nonpos A hk L hedge Z.subschemeι J σ.toEmbedding
    hJ hord hj f hχ

include hf in
/-- Zero weight forces nonnegative Euler characteristic. In the equality
case the original class is anti-effective and detects all nonzero vertices.
Only rays indexed by the diagram need positive weights.
The torus twist can have any order. -/
theorem index_nonneg_and_class_sign_of_weight_eq_zero [Finite ι] (C δ : Pic Y)
    (hy : ∀ p, ⟪D p, C + χA • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χA • δ⟫ = -ind r j)
    (a : Φ.Ray → ℤ) (ha : ∀ r, 0 < a (ρ r))
    (hz : degH a C + χA * degH a δ = 0) :
    letI := isIntegral_internalBlowupTower k b s c (h₀ := hc.nonempty_cones) hΦ
    0 ≤ χA ∧ (χA = 0 → Subsingleton W ∧ (-C) ∈ (Y).effectiveClasses ∧
      (C = 0 ↔ ∀ r j, Subsingleton ((A r).vertex j))) := by
  let := Fintype.ofFinite ι
  rw [← sum_mul_multiplicity_eq_degree_add_mul k hΦ hc b s c A ρ σ hs C δ χA hy he] at hz
  have := (sum_mul_multiplicity_eq_zero_iff_finite A hf (a ∘ ρ) ha).mp hz
  refine ⟨index_gluingDifference_nonneg_of_finite A, fun hχ ↦ ?_⟩
  have hk := fun r j ↦ ((A r).finiteEdges_iff.mp (hf r) j).1
  have hsign := subsingleton_and_class_sign_of_finite_of_index_nonpos
    k hΦ hc b s c A ρ σ hs hk L hedge hord hlabel _ hy he hχ.le
  simpa only [hχ, zero_smul, add_zero] using hsign

end QPainleve.ToricQConnection.LocalizedRay
