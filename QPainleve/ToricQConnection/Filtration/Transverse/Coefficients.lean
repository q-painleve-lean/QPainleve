/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
public import QPainleve.Algebra.QuantumTorus.Projection.BaseChange
public import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Coefficients
import QPainleve.Algebra.QuantumTorus.Ray.PrincipalParts.Flat
import QPainleve.Algebra.Ring.Units
import QPainleve.LinearAlgebra.Dual.Primitive
import QPainleve.RingTheory.Pure.Basic
import TauCeti.RingTheory.Flat.Pi
import TauCeti.LinearAlgebra.TensorProduct.Subquotient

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
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

variable (S : Type*) [CommRing S] [Algebra R S]

local notation "qS" => Units.map (algebraMap R S : R →* S) q
local notation "X" => Units.map a.toMonoidHom (o.projectionX h q x)

attribute [local instance] Submodule.extendedGroup

/-- Recompute both polynomial lattices from the extended ray filtrations
and the extended torus action. All hypotheses are checked over the
original ring, including projectivity at the reference cut. -/
def transverseLatticesBaseChange :
    letI := Module.compHom (S ⊗[R] M) (laurentEval (R := S)
      (Units.map (baseChangeAction a S).toMonoidHom (o.projectionX h qS x))).toRingHom
    PolynomialLattices S (S ⊗[R] M) := by
  let G i n := (P i n).baseChange S
  have ha' (i) : Antitone (G i) := fun _ _ h ↦ baseChange_mono S (ha i h)
  have hex' (i) : ⨆ j, G i j = ⊤ := by
    unfold G
    rw [← baseChange_iSup, hex, baseChange_top]
  have hflat (i j) := (he i).flat_quotient (ha i) (hex i) (isPrimitive_def.mp (hu i)) j
  have hflatD (i) := hflat i (d i)
  have hd := finite_projective_intersectionStep_baseChange S hD
  have := hd.2.1
  have := hd.2.2
  have hi i : Function.Injective ((P i 0).subtype.lTensor S) :=
    (isPure_subtype_restrictScalars_of_flat_quotient (R := R) (P i 0)).lTensor_injective S
  let e i := baseChangeSubquotientEquiv (hi i) (Or.inl (ha i zero_le_one))
  exact transverseLattices ha' hex' hd.1
    (fun n hn ↦ Units.isUnit_pow_sub_one_map n (hq n hn) (algebraMap R S))
    (fun i ↦ (he i).baseChange a S) hu (fun i ↦ Module.Finite.equiv (e i))
    (fun i ↦ Projective.of_equiv (e i)) hx hb c

/-- In any realization of the extended Laurent module, the image span
of a chart is computed by extending its ray bounds separately. -/
theorem mem_span_image_transverseLattices_chart_iff
    {W : Type*} [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]
    {f : M →ₗ[R] W} (hsc : IsBaseChange S f) (j : Fin 2) (z : W) :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    z ∈ span S (f '' (transverseLattices ha hex hD hq he hu hf hp hx hb c).chart j) ↔
      if j = 0 then ∀ i, 0 < x (v i) → z ∈ span S (f '' P i (c i))
      else ∀ i, x (v i) < 0 → z ∈ span S (f '' P i (c i)) := by
  rw [coe_transverseLattices_chart]
  split
  · exact mem_span_image_halfSpace_iff hD he ha hsc x c z
  · simpa using mem_span_image_halfSpace_iff hD he ha hsc (-x) c z

/-- Recomputing a transverse chart gives precisely the span of the old
chart. Together with `one_tmul_T_one_smul_projection` this identifies
the lattices in the same Laurent module. -/
@[simp] theorem coe_transverseLatticesBaseChange_chart (j : Fin 2) :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    letI := Module.compHom (S ⊗[R] M) (laurentEval (R := S)
      (Units.map (baseChangeAction a S).toMonoidHom (o.projectionX h qS x))).toRingHom
    ((transverseLatticesBaseChange ha hex hD hq he hu hf hp hx hb c S).chart j :
        Set (S ⊗[R] M)) =
      (span S (TensorProduct.mk R S M 1 ''
        (transverseLattices ha hex hD hq he hu hf hp hx hb c).chart j) : Set (S ⊗[R] M)) := by
  ext z
  rw [SetLike.mem_coe, SetLike.mem_coe,
    mem_span_image_transverseLattices_chart_iff ha hex hD hq he hu hf hp hx hb c S
      (TensorProduct.isBaseChange R M S)]
  dsimp only [transverseLatticesBaseChange]
  erw [← SetLike.mem_coe, coe_transverseLattices_chart]
  split <;> simp only [Set.mem_ofPred, baseChange_eq_span, Submodule.map_coe]

end QPainleve.IntegralTorus
