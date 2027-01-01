/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Polynomial.Punctured
import QPainleve.Algebra.Polynomial.Laurent.Action
import TauCeti.Algebra.Algebra.Tower

/-!
# Projective-line lattices from one simultaneous diagonal

For a projective Laurent module only the coordinate has to shift the rows.
The two polynomial actions correspond to opposite signs of the same shift.
No action of a second operator is needed.
-/

public noncomputable section

open scoped Pointwise
open Module Submodule LaurentPolynomial TauCeti QPainleve

variable {ι : Type*} [Finite ι] {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {P : ι → ℤ → Submodule R M} {d b : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)]
    (hb : ∀ i, b i ≠ 0)

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable (X : (Module.End R M)ˣ)
    (hs : ∀ i n, X • P i n = P i (n + b i))
    (hf : ∀ i j, d i - |b i| ≤ j → j < d i →
      Module.Finite R ((P i j).Subquotient (P i (j + 1))))
    (hp : ∀ i j, d i - |b i| ≤ j → j < d i →
      Projective R ((P i j).Subquotient (P i (j + 1))))
    (hproj : letI := Module.compHom M (laurentEval (R := R) X).toRingHom
             Projective R[T;T⁻¹] M)
    (c : ι → ℤ)

include ha hex hD hb hs hf hp hproj in
private theorem exists_chart (j : Fin 2) :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    letI := chartPolynomialModule R M j
    ∃ A : Submodule (Polynomial R) M,
      (∀ s, s ∈ A ↔ ∀ i, 0 < (if j = 0 then 1 else -1) * b i → s ∈ P i (c i)) ∧
      Module.Finite (Polynomial R) A ∧ Projective (Polynomial R) A ∧
      IsLocalizedModule (Submonoid.powers Polynomial.X) A.subtype := by
  let k : ℤ := if j = 0 then 1 else -1
  let a i := k * b i
  have hk : |k| = 1 := by unfold k; split <;> simp
  have he (i) : a i ≠ 0 := mul_ne_zero (abs_ne_zero.mp (by simp [hk])) (hb i)
  have hbound i (hi : 0 < a i) : a i = |b i| := by
    rw [← abs_of_pos hi, show a i = k * b i from rfl, abs_mul, hk, one_mul]
  let := Module.compHom M (laurentEval (R := R) X).toRingHom
  have := (laurentEval (R := R) X).isScalarTower_compHom (M := M)
  let := chartPolynomialModule R M j
  have := (Polynomial.aeval (R := R) (T k : R[T;T⁻¹])).isScalarTower_compHom (M := M)
  have ht (i n) (x : M) : (Polynomial.X : Polynomial R) • x ∈ P i (n + a i) ↔ x ∈ P i n := by
    rw [chartPolynomialModule_smul_X]
    change laurentEval (R := R) X (T k) x ∈ _ ↔ _
    rw [laurentEval_T, show P i (n + a i) = X ^ k • P i n from
      (zpow_smul_eq_add_zsmul (hs i) k n).symm]
    change X ^ k • x ∈ X ^ k • P i n ↔ _
    erw [mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
  let coord : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹] := if j = 0 then AlgEquiv.refl else invert
  have hloc := (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers (Polynomial.X : Polynomial R)) coord.toRingEquiv).mp inferInstance
  let := (coord.toRingEquiv.toRingHom.comp (algebraMap (Polynomial R) R[T;T⁻¹])).toAlgebra
  have : IsScalarTower (Polynomial R) R[T;T⁻¹] M := by
    apply IsScalarTower.of_algebraMap_smul
    intro f x
    change coord (Polynomial.toLaurent f) • x =
      Polynomial.aeval (T k : R[T;T⁻¹]) f • x
    by_cases hj : j = 0 <;> simp [coord, hj, k]
  have : Projective R[T;T⁻¹] M := hproj
  let cut (i : {i // 0 < a i}) := c i
  have h := finite_projective_isLocalizedModule_of_diagonal ha ht he hD
    (fun i hi j h ↦ hf i j (by rwa [← hbound i hi]))
    (fun i hi j h ↦ hp i j (by rwa [← hbound i hi])) hex R[T;T⁻¹] cut
  refine ⟨_, ?_, h⟩
  intro x
  simp only [mem_iInf, mem_positiveStep, Subtype.forall, a, k, cut]

/-- At each simultaneous cut of a projective Laurent module, the positive and
negative rows define the two polynomial lattices. Only one period of grades on
each row has to be finite projective. -/
def ofDiagonal :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    PolynomialLattices R M :=
  letI := Module.compHom M (laurentEval (R := R) X).toRingHom
  let h := exists_chart ha hex hD hb X hs hf hp hproj c
  { chart := fun i ↦ (h i).choose
    finite := fun i ↦ (h i).choose_spec.2.1
    projective := fun i ↦ (h i).choose_spec.2.2.1
    localized := fun i ↦ (h i).choose_spec.2.2.2 }

@[simp] theorem mem_ofDiagonal_chart (j : Fin 2) (s : M) :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    s ∈ (ofDiagonal ha hex hD hb X hs hf hp hproj c).chart j ↔
      ∀ i, 0 < (if j = 0 then 1 else -1) * b i → s ∈ P i (c i) :=
  (exists_chart ha hex hD hb X hs hf hp hproj c j).choose_spec.1 s

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
