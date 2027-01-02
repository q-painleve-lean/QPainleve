/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Ordered
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Period
public import QPainleve.ToricQConnection.Filtration.RayModule
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.DiagonalGluing.Basic
import QPainleve.LinearAlgebra.Pi.Basic
import QPainleve.LinearAlgebra.Quotient.Subquotient.Map
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Splitting
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion
import QPainleve.ToricQConnection.Cyclic.Flag.PeriodRank

/-!
# From two cyclic ends to an ordered ray module

Use the original index of the rays, with a predicate selecting the
positive end. The expansions intertwine the coordinate and shift,
and jointly span the factors on each side. Only one pair of polynomial
charts is needed, at arbitrary degrees and ordered positions. In
particular no diagonal witness is required as input.

The last flag positions give the integral filtrations: at degree zero
the positive bound is the given lattice, and the negative bound is its
coordinate multiple. The ordered rows between consecutive bounds have
the original boundary values on both sides.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open LaurentPolynomial Submodule TauCeti TauCeti.LaurentSeries Module Module.Basis
open TauCeti.AlgebraicGeometry.projectiveLine QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

section

variable {R : Type*} {ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    {W : Type*} [AddCommGroup W] [Module R W]
    {f : ∀ i, W →ₗ[R] M i} (e : ι → Prop) [DecidablePred e]
    {q : Rˣ} {B : Operators q (Module.End R W)}
    (hp : ∀ i, p i ^ (if e i then (1 : ℤ) else -1) = q)
    (hf : ∀ i, f i ∈ B.intertwiners (Operators.ofRescale (D i).semilinear (hp i)))
    (h₀ : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : Subtype e ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤)
    (h₁ : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : {i // ¬e i} ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤)

local notation "δ(" i ")" => ite (e i) (0 : ℤ) (m i : ℤ)
local notation "C(" i "," n ")" => expansionStep (D i) (f i) (n + δ(i))

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {v : ι → N} {u : ∀ i, Fin (r i) → R}
    (hx : ∀ i, b.repr (v i) 0 = m i * (if e i then (1 : ℤ) else -1))
    (hy : ∀ i, b.repr (v i) 1 = a i)
    (ht : ∀ i, e i → t i = u i) (hu : ∀ i, ¬e i → ∀ j, u i j * t i j = 1)

local notation "α" => AlgHom.comp (Operators.lift B) (AlgEquiv.toAlgHom (coordinateEquiv o h q hb))

include hf h₀ h₁ hx hy ht hu in
/-- A spanning expansion at each end gives ordered flags on the original rays. -/
theorem isRayScalarFlag_of_joint_span (i : ι) :
    IsRayScalarFlag α (v i) (fun n ↦ C(i,n) (Fin.last (r i))) (u i) (d i)
      (fun n ↦ C(i,n)) :=
  (D i).isRayScalarFlag_expansionStep h hb (e i) (hp i) (hx i) (hy i) (hf i)
    (if hi : e i then span_range_of_span_range_pi h₀ ⟨i, hi⟩
      else span_range_of_span_range_pi h₁ ⟨i, hi⟩) (ht i) (hu i)

end

section

variable {R : Type u} {ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    {W : Type u} [AddCommGroup W] [Module R W]
    [Finite ι] {f : ∀ i, W →ₗ[R] M i} (e : ι → Prop) [DecidablePred e]
    [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W]
    (h₀ : ∀ i, e i → ∀ x, f i ((T 1 : R[T;T⁻¹]) • x) = (unitX : R⸨X⸩ˣ) • f i x)
    (h₁ : ∀ i, ¬e i → ∀ x, f i ((T 1 : R[T;T⁻¹]) • x) = (unitX : R⸨X⸩ˣ)⁻¹ • f i x)
    (c : ι → ℤ) (s : ∀ i, Fin (r i + 1)) (K : PolynomialLattices R W)
    (hc : ∀ x, x ∈ K.chart 0 ↔ ∀ i, e i → x ∈ (D i).expansionStep (f i) (c i) (s i))
    (hd : ∀ x, x ∈ K.chart 1 ↔ ∀ i, ¬e i → x ∈ (D i).expansionStep (f i) (c i) (s i))

local notation "δ(" i ")" => ite (e i) (0 : ℤ) (m i : ℤ)
local notation "C(" i "," n ")" => expansionStep (D i) (f i) (n + δ(i))
local notation "row(" j ")" => fun i n ↦ C(i,n) (j i)

include h₀ h₁ hc hd in
/-- The simultaneous diagonal at the given positions is surjective with
finite projective kernel at some global cut. The positive image needs
only to split as a product, and no shift operator is required. -/
theorem exists_surjective_finite_projective_filtrationDiagonal_of_charts
    (hp : let H := span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : Subtype e ↦ M i.val)
      (fun i ↦ f i.val)))
      H = Submodule.pi Set.univ (fun i ↦ H.map (LinearMap.proj i)))
    (hm : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : {i // ¬e i} ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤) :
    ∃ l : ι → ℤ, Function.Surjective (filtrationDiagonal row(s) l) ∧
      Module.Finite R (intersectionStep row(s) l) ∧
      Projective R (intersectionStep row(s) l) := by
  obtain ⟨n, hn⟩ := (eventually_surjective_filtrationDiagonal_and_finite_projective_of_chart
    D e h₀ h₁ c s K hc hd hp hm).exists
  let k := fun i ↦ c i - (m i : ℤ) * (if e i then n else 0 : ℕ)
  let l := fun i ↦ k i - δ(i)
  let G := fun i n ↦ (D i).expansionStep (f i) n (s i)
  have he (i) : C(i,l i) (s i) = G i (k i) := by simp only [l, sub_add_cancel, G]
  refine ⟨l, ?_⟩
  rw [surjective_filtrationDiagonal_iff_of_eq _ (G := G) (l := k) he,
    intersectionStep_eq_of_eq _ (G := G) (l := k) he]
  exact hn 0

end

variable {R : Type u} {ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    {W : Type u} [AddCommGroup W] [Module R W]
    [Finite ι] {f : ∀ i, W →ₗ[R] M i} (e : ι → Prop) [DecidablePred e]
    {A : Module R[T;T⁻¹] W}
    [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W]
    {q : Rˣ} {B : Operators q (Module.End R W)}
    (hB : Algebra.lsmul R R W (T 1 : R[T;T⁻¹]) = B.X.val)
    (hp : ∀ i, p i ^ (if e i then (1 : ℤ) else -1) = q)
    (hf : ∀ i, f i ∈ B.intertwiners (Operators.ofRescale (D i).semilinear (hp i)))
    (h₀ : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : Subtype e ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤)
    (h₁ : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : {i // ¬e i} ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤)
    (c : ι → ℤ) (s : ∀ i, Fin (r i + 1)) (K : PolynomialLattices R W)
    (hc : ∀ x, x ∈ K.chart 0 ↔ ∀ i, e i → x ∈ (D i).expansionStep (f i) (c i) (s i))
    (hd : ∀ x, x ∈ K.chart 1 ↔ ∀ i, ¬e i → x ∈ (D i).expansionStep (f i) (c i) (s i))

local notation "δ(" i ")" => ite (e i) (0 : ℤ) (m i : ℤ)
local notation "C(" i "," n ")" => expansionStep (D i) (f i) (n + δ(i))

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {v : ι → N}
    (hx : ∀ i, b.repr (v i) 0 = m i * (if e i then (1 : ℤ) else -1))
    (hy : ∀ i, b.repr (v i) 1 = a i)

local notation "α" => AlgHom.comp (Operators.lift B) (AlgEquiv.toAlgHom (coordinateEquiv o h q hb))

omit [Finite ι] [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W] in
include hp hf h₀ h₁ in
private theorem step_subquotient (i : ι) (k : ℤ) (a₁ a₂ : Fin (r i + 1)) :
    C(i, k + 1) a₂ ≤ C(i, k) a₁ ∧
      Module.Finite R ((C(i, k) a₁).Subquotient (C(i, k + 1) a₂)) ∧
      Projective R ((C(i, k) a₁).Subquotient (C(i, k + 1) a₂)) ∧
      ∀ x : PrimeSpectrum R,
        rankAtStalk ((C(i, k) a₁).Subquotient (C(i, k + 1) a₂)) x =
          cyclicJetRank (d i) 1 a₁ a₂ := by
  have hsp : span R⸨X⸩ (Set.range (f i)) = ⊤ :=
    if hi : e i then span_range_of_span_range_pi h₀ ⟨i, hi⟩
    else span_range_of_span_range_pi h₁ ⟨i, hi⟩
  have hz := Operators.unitX_smul_range_of_mem_intertwiners (hf i) (by split <;> decide)
  have H := (D i).finite_projective_rankAtStalk_lattice_subquotient
    (k + δ(i)) 1 a₁ a₂ (by omega)
  dsimp only at H
  rw [Nat.cast_one] at H
  have hle : ((D i).lattice (k + δ(i) + 1) a₂).toSubmodule.restrictScalars R ≤
      ((D i).lattice (k + δ(i)) a₁).toSubmodule.restrictScalars R :=
    (restrictScalars_le R).mpr (ProjectiveLattice.toSubmodule_le_toSubmodule.mpr H.1)
  have htop := (f i).range_sup_restrictScalars_eq_top_of_span_eq_top hz hsp
    ((D i).lattice (k + δ(i) + 1) a₂).span_eq_top
  let E := Subquotient.comapEquivOfLeSup (f i) hle (by rw [sup_comm, htop]; exact le_top)
  have : Module.Finite R _ := H.2.1
  have : Projective R _ := H.2.2.1
  have hstep : C(i, k + 1) a₂ =
      (((D i).lattice (k + δ(i) + 1) a₂).toSubmodule.restrictScalars R).comap (f i) := by
    rw [expansionStep_eq_comap, add_right_comm]
  rw [hstep, expansionStep_eq_comap]
  refine ⟨comap_mono hle, Module.Finite.equiv E.symm, Projective.of_equiv E.symm, fun x ↦ ?_⟩
  rw [rankAtStalk_eq_of_equiv E]
  exact H.2.2.2 x

/-- The ray module of Laurent sections at arbitrary ordered stages.
The reference charts may use different positions from the output. -/
@[expose] def rayModule (j : ∀ i, Fin (r i + 1)) : RayModule o h q v where
  carrier := ModuleCat.of R W
  action := α
  step i n := C(i,n) (j i)
  antitone i _ _ hle := (D i).expansionStep_antitone (f i) (j i) (by omega)
  exhaustive i :=
    (Equiv.iSup_comp (g := fun n ↦ (D i).expansionStep (f i) n (j i))
      (Equiv.addRight δ(i))).trans ((D i).iSup_expansionStep (f i) (j i))
  equivariant i :=
    (D i).isRayEquivariant_expansionStep h hb (hp i) (hx i) (hy i) (hf i) δ(i) (j i)
  finite i := by
    have H := (step_subquotient D e hp hf h₀ h₁ i 0 (j i) (j i)).2.1
    rwa [show (0 : ℤ) + 1 = 1 from zero_add 1] at H
  projective i := by
    have H := (step_subquotient D e hp hf h₀ h₁ i 0 (j i) (j i)).2.2.1
    rwa [show (0 : ℤ) + 1 = 1 from zero_add 1] at H
  exists_cut := by
    have hX (i : ι) (x : W) : f i ((T 1 : R[T;T⁻¹]) • x) =
        (unitX : R⸨X⸩ˣ) ^ (if e i then (1 : ℤ) else -1) • f i x := by
      rw [← Operators.ofRescale_X_apply (D i).semilinear (hp i),
        ← ((B.mem_intertwiners_iff _ _).mp (hf i)).2 x, ← hB, Algebra.lsmul_apply]
    obtain ⟨l, hs, hfin, hproj⟩ :=
      exists_surjective_finite_projective_filtrationDiagonal_of_charts D e (f := f)
        (fun i hi x ↦ by simpa [hi] using hX i x)
        (fun i hi x ↦ by simpa [hi] using hX i x) c s K hc hd (by
          simp only [h₀, Submodule.map_top,
            LinearMap.range_eq_top.mpr (LinearMap.proj_surjective _), Submodule.pi_top]) h₁
    refine ⟨l - 1, ?_⟩
    let U := fun i ↦ C(i, l i - 1) (j i)
    let V := fun i ↦ C(i, l i) (s i)
    have hstep (i : ι) : V i ≤ U i ∧
        Module.Finite R ((U i).Subquotient (V i)) ∧
        Projective R ((U i).Subquotient (V i)) := by
      have H := step_subquotient D e hp hf h₀ h₁ i (l i - 1) (j i) (s i)
      rw [sub_add_cancel] at H
      exact ⟨H.1, H.2.1, H.2.2.1⟩
    have hVU : V ≤ U := fun i ↦ (hstep i).1
    have : ∀ i, Module.Finite R ((U i).Subquotient (V i)) := fun i ↦ (hstep i).2.1
    have : ∀ i, Projective R ((U i).Subquotient (V i)) := fun i ↦ (hstep i).2.2
    rw [filtrationDiagonal_def] at hs ⊢
    rw [intersectionStep_def] at hfin hproj ⊢
    have hr := Subquotient.surjective_restriction_of_surjective_pi_mkQ U V hVU hs
    exact ⟨Subquotient.surjective_pi_mkQ_of_le U V hVU hs,
      Subquotient.finite_iInf_of_surjective_restriction U V hVU hr,
      Subquotient.projective_iInf_of_surjective_restriction U V hVU hr⟩

local notation "Y(" j ")" => rayModule D e hB hp hf h₀ h₁ c s K hc hd h hb hx hy j
local notation "lastStage" => fun i ↦ Fin.last (r i)

variable (j : ∀ i, Fin (r i + 1))

@[simp] theorem rayModule_carrier : Y(j).carrier = ModuleCat.of R W := by rfl

@[simp] theorem rayModule_step (i : ι) (n : ℤ) :
    Y(j).step i n = C(i,n) (j i) := by rfl

@[simp] theorem rayModule_action : Y(j).action = α := by rfl

/-- Every grade has the full row multiplicity at every prime of the base. -/
@[simp] theorem rankAtStalk_rayModule_grade (i : ι) (n : ℤ) (x : PrimeSpectrum R) :
    rankAtStalk ((Y(j).step i n).Subquotient (Y(j).step i (n + 1))) x = ∑ l, d i l := by
  change rankAtStalk ((C(i,n) (j i)).Subquotient (C(i, n + 1) (j i))) x = ∑ l, d i l
  simpa only [cyclicJetRank_self, one_mul] using
    (step_subquotient D e hp hf h₀ h₁ i n (j i) (j i)).2.2.2 x

/-- Recover any formal lattice by expanding a single step and taking its
power series span. No test on the other rays is needed. -/
theorem span_image_rayModule_step (i : ι) (n : ℤ) :
    span R⟦X⟧ (f i '' (SetLike.coe (Y(j).step i n))) =
      ((D i).lattice (n + δ(i)) (j i)).toSubmodule := by
  rw [rayModule_step]
  exact (D i).span_image_expansionStep
    (Operators.unitX_smul_range_of_mem_intertwiners (hf i) (by split <;> decide))
    (if hi : e i then span_range_of_span_range_pi h₀ ⟨i, hi⟩
      else span_range_of_span_range_pi h₁ ⟨i, hi⟩) _ _

/-- The power series span at degree zero recovers the original formal
lattice at zero and its coordinate multiple at infinity. -/
theorem span_image_rayModule_step_zero (i : ι) :
    span R⟦X⟧ (f i '' (SetLike.coe (Y(lastStage).step i 0))) =
      if e i then (L i).toSubmodule else (PowerSeries.X : R⟦X⟧) • (L i).toSubmodule := by
  rw [span_image_rayModule_step]
  by_cases hi : e i <;> simp only [hi, ↓reduceIte, add_zero, lattice_add_period, lattice_zero,
    stage_last]

/-- Reading off the charts of a diagonal family at the original bounds
recovers the initial polynomial lattices as sets of Laurent sections.
The reconstructed Laurent action need not be definitionally the input
one. The transverse gluing uses the first coordinate as weight. -/
theorem coe_chart_eq_of_isDiagonal_rayModule
    (J : letI := A
         (ι → ℤ) → PolynomialLattices R W)
    (hJ : @PolynomialLattices.IsDiagonal ι R W _ _ _ A J
      Y(s).step (fun i ↦ b.repr (v i) 0))
    (l : Fin 2) :
    (letI := A
     ((J (fun i ↦ c i - δ(i))).chart l : Set W)) = (K.chart l : Set W) := by
  rw [hJ]
  ext x
  have pos (i : ι) : 0 < b.repr (v i) 0 ↔ e i := by
    have := (D i).m_pos
    rw [hx]
    by_cases hi : e i <;> simp [hi, this]
  have neg (i : ι) : b.repr (v i) 0 < 0 ↔ ¬e i := by
    have := (D i).m_pos
    rw [hx]
    by_cases hi : e i <;> simp [hi, this]
  fin_cases l
  · simp [pos, hc, -mem_expansionStep]
    rfl
  · simp [neg, hd, -mem_expansionStep]
    rfl

end QPainleve.ToricQConnection.CyclicEndFlag
