/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.QuantumTorus.Projection.Laurent
import QPainleve.Algebra.Module.Filtration.Polynomial.Punctured
import QPainleve.Algebra.Module.Filtration.Grade.Lattice
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.Algebra.Algebra.Tower

/-!
# Vector bundles from a transverse projection

A single surjective diagonal with finite projective kernel controls both
affine charts at all cuts. At infinity use the inverse coordinate and the
inverse shift together, so that the commutation parameter is still `q`.
The two chart images in the original module are exactly the simultaneous
bounds on the positive and negative rays respectively.
-/

public section

open scoped Pointwise
open Module Submodule LaurentPolynomial AlgebraicGeometry TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Finite ι] {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] laurentModule

namespace Operators

variable (p : Operators q (Module.End R M)) {b : ι → ℤ}
    (hs : ∀ i n, p.X • P i n = P i (n + b i))
    (hb : ∀ i, b i ≠ 0)
    (hf : ∀ i j, d i - |b i| ≤ j → j < d i →
      Module.Finite R ((P i j).Subquotient (P i (j + 1))))
    (hp : ∀ i j, d i - |b i| ≤ j → j < d i →
      Projective R ((P i j).Subquotient (P i (j + 1))))

include ha hex hD hq hs hb hf hp

private theorem exists_chart [Module (Polynomial R) M] [IsScalarTower R (Polynomial R) M]
    (k : ℤ) (hk : k * k = 1) (hz : ∀ x : M, (Polynomial.X : Polynomial R) • x = p.X ^ k • x)
    (c : ι → ℤ) :
    ∃ A : Submodule (Polynomial R) M, (A : Set M) = {x | ∀ i, 0 < k * b i → x ∈ P i (c i)} ∧
      Module.Finite (Polynomial R) A ∧ Projective (Polynomial R) A ∧
      IsLocalizedModule (Submonoid.powers Polynomial.X) A.subtype := by
  let z := (Polynomial.X : Polynomial R)
  let a := fun i ↦ k * b i
  have ht (i n) (x : M) : z • x ∈ P i (n + a i) ↔ x ∈ P i n := by
    rw [hz, show P i (n + a i) = p.X ^ k • P i n from
      (zpow_smul_eq_add_zsmul (hs i) k n).symm]
    erw [mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
  have hk' : |k| = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hk with h | h <;> simp [h.1]
  have hbound i (hi : 0 < a i) : a i = |b i| := by
    rw [← abs_of_pos hi, show a i = k * b i from rfl, abs_mul, hk', one_mul]
  -- Use the Laurent action in the local parameter to apply the one-sided band theorem.
  let := Module.compHom M (laurentEval (R := R) (p.X ^ k)).toRingHom
  have htw : IsScalarTower (Polynomial R) R[T;T⁻¹] M := by
    apply IsScalarTower.of_algebraMap_smul
    intro f x
    rw [algebraMap_eq_toLaurent]
    change laurentEval (R := R) (p.X ^ k) (Polynomial.toLaurent f) x = f • x
    rw [laurentEval_toLaurent]
    have he : Polynomial.aeval (R := R) (p.X ^ k).val =
        Algebra.lsmul R R M (A := Polynomial R) := by
      apply Polynomial.algHom_ext
      rw [Polynomial.aeval_X]
      exact LinearMap.ext fun y ↦ (hz y).symm
    rw [he, Algebra.lsmul_apply]
  have hcomm (x : M) : (p.F ^ k).val (z • x) = (q : R) • z • (p.F ^ k).val x := by
    rw [hz, hz]
    have he := p.zpow_comm k k
    rw [hk, zpow_one] at he
    exact DFunLike.congr_fun (congrArg Units.val he) x
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv R M (p.F ^ k)
  have he (i) : a i ≠ 0 := mul_ne_zero (abs_ne_zero.mp (by simp [hk'])) (hb i)
  let cut (i : {i // 0 < a i}) := c i
  obtain ⟨⟨hfin, hproj⟩, -⟩ := finite_projective_of_diagonal_of_twisted_commute ha ht he hD
    (fun i hi j h ↦ hf i j (by rwa [← hbound i hi]))
    (fun i hi j h ↦ hp i j (by rwa [← hbound i hi])) hex R[T;T⁻¹] cut hq
    (T := (p.F ^ k).val) (fun K _ _ _ ↦ e.isPure.lTensor_injective K) hcomm
  refine ⟨_, ?_, hfin, hproj, isLocalizedModule_iInf_positiveStep
    (fun i _ ↦ ha i) (fun i _ ↦ ht i)
    (bijective_smul_of_localizationAwayModule R[T;T⁻¹]) (fun i ↦ hex i) cut⟩
  ext x
  simp only [SetLike.mem_coe, mem_iInf, mem_positiveStep, Set.mem_ofPred_eq, Subtype.forall, a, cut]

/-- At every simultaneous cut the regular sections on the two charts are given by
the positive and negative rows. One period of grades on each row suffices. The
shift need not preserve the filtrations. -/
theorem exists_vectorBundle_of_diagonal (c : ι → ℤ) :
    letI := Module.compHom M (laurentEval (R := R) p.X).toRingHom
    ∃ E : FiniteLocallyFreeSheaf (projectiveLine R), ∃ f : Γ(E.obj, U) ≃ₗ[R[T;T⁻¹]] M,
      f '' chartRange R E.obj 0 = {x | ∀ i, 0 < b i → x ∈ P i (c i)} ∧
      f '' chartRange R E.obj 1 = {x | ∀ i, b i < 0 → x ∈ P i (c i)} := by
  let := Module.compHom M (laurentEval (R := R) p.X).toRingHom
  have := (laurentEval (R := R) p.X).isScalarTower_compHom (M := M)
  let k (j : Fin 2) : ℤ := if j = 0 then 1 else -1
  let L (j : Fin 2) := {x | ∀ i, 0 < k j * b i → x ∈ P i (c i)}
  suffices hh : ∃ E : FiniteLocallyFreeSheaf (projectiveLine R),
      ∃ f : Γ(E.obj, U) ≃ₗ[R[T;T⁻¹]] M, ∀ j, f '' chartRange R E.obj j = L j by
    obtain ⟨E, f, h⟩ := hh
    exact ⟨E, f, by simpa [L, k] using h 0, by simpa [L, k] using h 1⟩
  apply exists_vectorBundle_of_polynomial_lattices R L
  intro j
  let r := Polynomial.aeval (R := R) (T (k j) : R[T;T⁻¹])
  let := Module.compHom M r.toRingHom
  have := r.isScalarTower_compHom (M := M)
  refine exists_chart ha hex hD hq p hs hb hf hp (k j) (by unfold k; split <;> decide) ?_ c
  intro x
  change laurentEval (R := R) p.X (r Polynomial.X) x = _
  rw [show r Polynomial.X = T (k j) from Polynomial.aeval_X _, laurentEval_T]
  rfl

end Operators

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))

include ha hex hD hq he hu hf hp in
/-- Gluing at a transverse projection of a torus representation. With the
normalized Laurent variable `projectionX`, the sections regular at either end
are exactly the prescribed ray intersections. In particular `c = 0` gives
the two unshifted lattices, without a stability assumption. -/
theorem exists_vectorBundle_of_transverse {x : Dual ℤ N} (hx : IsPrimitive x)
    (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ) :
    letI := Module.compHom M
      (laurentEval (R := R) (Units.map a.toMonoidHom (o.projectionX h q x))).toRingHom
    ∃ E : FiniteLocallyFreeSheaf (projectiveLine R), ∃ f : Γ(E.obj, U) ≃ₗ[R[T;T⁻¹]] M,
      f '' chartRange R E.obj 0 = {s | ∀ i, 0 < x (v i) → s ∈ P i (c i)} ∧
      f '' chartRange R E.obj 1 = {s | ∀ i, x (v i) < 0 → s ∈ P i (c i)} := by
  obtain ⟨w, hw⟩ := Dual.isPrimitive_iff_exists_apply_eq_one.mp hx
  have ht i (m : Dual ℤ N) := (exists_ray_shift he m).imp fun _ h ↦ h.1 i
  erw [← o.rayOperatorEquiv_X_eq_map_projectionX h q hw a]
  exact Operators.exists_vectorBundle_of_diagonal ha hex hD hq (rayOperatorEquiv o h q hw a)
    (fun i ↦ (he i).X_smul a hw) hb
    (fun i j _ _ ↦ finite_grade_of_lattice_shifts (ht i) (isPrimitive_def.mp (hu i)) j)
    (fun i j _ _ ↦ projective_grade_of_lattice_shifts (ht i) (isPrimitive_def.mp (hu i)) j) c

end QPainleve.IntegralTorus
