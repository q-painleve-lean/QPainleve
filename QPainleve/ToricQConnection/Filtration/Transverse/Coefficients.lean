/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
public import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Coefficients
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.BaseChange
import QPainleve.Algebra.Ring.Units
import QPainleve.LinearAlgebra.Dual.Primitive

/-!
# Transverse lattices over a new coefficient ring

At the reference cut we extend the finite projective kernel. At an
arbitrary cut the entire diagonal need no longer be surjective. We
instead work on the two open half-spaces separately, so both chart
lattices agree with recomputation, even over a nonflat algebra.
-/

public noncomputable section

open scoped TensorProduct
open Module Submodule LaurentPolynomial TauCeti
open TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Finite ι] {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0)

variable (S : Type*) [CommRing S] [Algebra R S]

local notation "qS" => Units.map (algebraMap R S : R →* S) q
local notation "X" => Units.map a.toMonoidHom (o.projectionX h q x)

attribute [local instance] Submodule.extendedGroup

local notation "aS" => baseChangeAction a S
local notation "Mₛ" => S ⊗[R] M
local notation "XS" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom aS))
  (Orientation.projectionX o h qS x)
local notation "actS" => Module.compHom Mₛ (AlgHom.toRingHom (laurentEval (R := S) XS))
local notation "Q" => fun i n ↦ Submodule.baseChange S (P i n)

/-- Rebuild the transverse lattices on the tensor product using the extended
quantum torus action and the image of each step. The original reference
cut works without any further hypothesis on the coefficient ring. -/
def tensorTransverseLattices (c : ι → ℤ) :
    letI := actS
    PolynomialLattices S Mₛ := by
  have H := surjective_finite_projective_filtrationDiagonal_baseChange
    ha hex he (fun i ↦ isPrimitive_def.mp (hu i)) S (fun i ↦ inferInstance) hD
  have := H.2.1
  have := H.2.2
  have hg (i : ι) := (he i).finite_projective_grade_baseChange S
    (ha i) (hex i) (isPrimitive_def.mp (hu i)) 0
  exact transverseLattices (P := Q) (fun i _ _ hle ↦ baseChange_mono S (ha i hle))
    (fun i ↦ by rw [← baseChange_iSup, hex i, baseChange_top]) H.1
    (q := qS) (fun n hn ↦ Units.isUnit_pow_sub_one_map n (hq n hn) (algebraMap R S))
    (fun i ↦ (he i).baseChange a S) hu (fun i ↦ (hg i).1) (fun i ↦ (hg i).2) hx hb c

local notation "K" => tensorTransverseLattices ha hex hD hq he hu hf hp hx hb S
variable (c : ι → ℤ)

/-- In any realization of the extended Laurent module, the image span
of a chart is computed by extending its ray bounds separately. -/
theorem mem_span_image_transverseLattices_chart_iff
    {W : Type*} [AddCommMonoid W] [Module R W] [Module S W] [IsScalarTower R S W]
    {f : M →ₗ[R] W} (hsc : IsBaseChange S f) (j : Fin 2) (z : W) :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    z ∈ span S (f '' (transverseLattices ha hex hD hq he hu hf hp hx hb c).chart j) ↔
      if j = 0 then ∀ i, 0 < x (v i) → z ∈ span S (f '' P i (c i))
      else ∀ i, x (v i) < 0 → z ∈ span S (f '' P i (c i)) := by
  rw [coe_transverseLattices_chart]
  split
  · exact mem_span_image_halfSpace_iff hD hsc x (fun i _ ↦ he i) (fun i _ ↦ ha i) c z
  · simpa using mem_span_image_halfSpace_iff hD hsc (-x) (fun i _ ↦ he i) (fun i _ ↦ ha i) c z

/-- The diagonal description holds simultaneously at all cuts. -/
@[simp] theorem isDiagonal_tensorTransverseLattices :
    letI := actS
    PolynomialLattices.IsDiagonal K Q (fun i ↦ x (v i)) := by
  let := actS
  intro c j
  unfold tensorTransverseLattices
  erw [coe_transverseLattices_chart]

/-- Any witnesses for the extended hypotheses give the same lattice pair
as recomputation from the original data, even at a different reference cut. -/
theorem tensorTransverseLattices_eq
    (ha' : ∀ i, Antitone (Q i)) (hex' : ∀ i, ⨆ n, Q i n = ⊤)
    {d' : ι → ℤ} (hD' : Function.Surjective (filtrationDiagonal Q d'))
    [Module.Finite S (intersectionStep Q d')] [Projective S (intersectionStep Q d')]
    (hq' : ∀ n : ℕ, 0 < n → IsUnit ((qS : S) ^ n - 1))
    (he' : ∀ i, IsRayEquivariant (baseChangeAction a S) (v i) (Q i))
    (hf' : ∀ i, Module.Finite S ((Q i 0).Subquotient (Q i 1)))
    (hp' : ∀ i, Projective S ((Q i 0).Subquotient (Q i 1))) :
    letI := actS
    tensorTransverseLattices ha hex hD hq he hu hf hp hx hb S c =
      transverseLattices ha' hex' hD' hq' he' hu hf' hp' hx hb c := by
  let := actS
  apply PolynomialLattices.ext
  intro j
  apply SetLike.ext'
  rw [isDiagonal_tensorTransverseLattices ha hex hD hq he hu hf hp hx hb S c j,
    coe_transverseLattices_chart]

/-- Recomputing a transverse chart gives precisely the span of the old chart. -/
theorem coe_tensorTransverseLattices_chart_eq_span (j : Fin 2) :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    letI := actS
    ((tensorTransverseLattices ha hex hD hq he hu hf hp hx hb S c).chart j :
        Set (S ⊗[R] M)) =
      (span S (TensorProduct.mk R S M 1 ''
        (transverseLattices ha hex hD hq he hu hf hp hx hb c).chart j) : Set (S ⊗[R] M)) := by
  ext z
  rw [SetLike.mem_coe, SetLike.mem_coe,
    mem_span_image_transverseLattices_chart_iff ha hex hD hq he hu hf hp hx hb S c
      (TensorProduct.isBaseChange R M S)]
  rw [← SetLike.mem_coe,
    isDiagonal_tensorTransverseLattices ha hex hD hq he hu hf hp hx hb S c j]
  split <;> simp only [Set.mem_ofPred, baseChange_eq_span, Submodule.map_coe]

end QPainleve.IntegralTorus
