/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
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
  have := isScalarTower_chartPolynomialModule R M j
  have ht (i n) (x : M) : (Polynomial.X : Polynomial R) • x ∈ P i (n + a i) ↔ x ∈ P i n := by
    rw [chartPolynomialModule_X_smul]
    exact Submodule.laurentEval_T_mem_iff_of_shift (hs i) k n x
  let coord : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹] := if j = 0 then AlgEquiv.refl else invert
  have hloc := (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers (Polynomial.X : Polynomial R)) coord.toRingEquiv).mp inferInstance
  let := (coord.toRingEquiv.toRingHom.comp (algebraMap (Polynomial R) R[T;T⁻¹])).toAlgebra
  have : IsScalarTower (Polynomial R) R[T;T⁻¹] M := by
    apply IsScalarTower.of_algebraMap_smul
    intro f x
    rw [chartPolynomialModule_smul]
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

section

variable {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {P : ι → ℤ → Submodule R M} {b : ι → ℤ}

variable [Module R[T;T⁻¹] M] (L : (ι → ℤ) → PolynomialLattices R M)

/-- A family whose two charts impose the positive and negative rows at each cut. -/
abbrev IsDiagonal (P : ι → ℤ → Submodule R M) (b : ι → ℤ) : Prop :=
  ∀ c j, ((L c).chart j : Set M) =
    if j = 0 then {s | ∀ i, 0 < b i → s ∈ P i (c i)}
    else {s | ∀ i, b i < 0 → s ∈ P i (c i)}

variable {L} (hL : IsDiagonal L P b)

include hL in
theorem IsDiagonal.forall_mem_iff_mem_chart_zero (c : ι → ℤ) (s : M) :
    (∀ i, 0 < b i → s ∈ P i (c i)) ↔ s ∈ (L c).chart 0 := by
  rw [← SetLike.mem_coe (p := (L c).chart 0), hL, ite_eq_left rfl]
  rfl

include hL in
theorem IsDiagonal.forall_mem_iff_mem_chart_one (hb : ∀ i, b i ≠ 0) (c : ι → ℤ) (s : M) :
    (∀ i, ¬0 < b i → s ∈ P i (c i)) ↔ s ∈ (L c).chart 1 := by
  rw [← SetLike.mem_coe (p := (L c).chart 1), hL, ite_eq_right one_ne_zero]
  exact forall_congr' fun i ↦ by rw [not_lt, le_iff_lt_or_eq, or_iff_left (hb i)]

include hL in
theorem IsDiagonal.chart_le {c l : ι → ℤ} (h : ∀ i, P i (c i) ≤ P i (l i)) (j : Fin 2) :
    letI := chartPolynomialModule R M j
    (L c).chart j ≤ (L l).chart j := by
  let := chartPolynomialModule R M j
  rw [← SetLike.coe_subset_coe, hL, hL]
  split <;> exact fun _ hy i hi ↦ h i (hy i hi)

end

/-- A diagonal chart matches any polynomial lattice whose two charts impose
the same positive and negative rows, even under another Laurent action. -/
theorem IsDiagonal.coe_chart_eq_of_mem_chart_iff {ι R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {P : ι → ℤ → Submodule R M} {b : ι → ℤ}
    {A : Module R[T;T⁻¹] M} [B : Module R[T;T⁻¹] M]
    {L : letI := A
         (ι → ℤ) → PolynomialLattices R M}
    (hL : @IsDiagonal ι R M _ _ _ A L P b)
    (K : PolynomialLattices R M) (c : ι → ℤ)
    (h₀ : ∀ x, x ∈ K.chart 0 ↔ ∀ i, 0 < b i → x ∈ P i (c i))
    (h₁ : ∀ x, x ∈ K.chart 1 ↔ ∀ i, b i < 0 → x ∈ P i (c i)) (j : Fin 2) :
    (letI := A
     ((L c).chart j : Set M)) = (K.chart j : Set M) := by
  rw [hL]
  ext x
  fin_cases j
  · exact (h₀ x).symm
  · exact (h₁ x).symm

section

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} {b : ι → ℤ}

theorem isDiagonal_ofDiagonal [Finite ι] {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)]
    (hb : ∀ i, b i ≠ 0) (X : (Module.End R M)ˣ)
    (hs : ∀ i n, X • P i n = P i (n + b i))
    (hf : ∀ i j, d i - |b i| ≤ j → j < d i →
      Module.Finite R ((P i j).Subquotient (P i (j + 1))))
    (hp : ∀ i j, d i - |b i| ≤ j → j < d i →
      Projective R ((P i j).Subquotient (P i (j + 1))))
    (hproj : letI := Module.compHom M (laurentEval (R := R) X).toRingHom
             Projective R[T;T⁻¹] M) :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    IsDiagonal (ofDiagonal ha hex hD hb X hs hf hp hproj) P b := by
  let := Module.compHom M (laurentEval (R := R) X).toRingHom
  intro c j
  ext s
  by_cases hj : j = 0 <;> simp [hj]

end

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
