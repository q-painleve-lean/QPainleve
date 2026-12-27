/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.UnitEquations.Walk
import TauCeti.LinearAlgebra.Dimension.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Solutions of equations with unit multipliers

A coordinate pinned to zero kills its component. A loop of weight `u` kills
its component if `1 - u` is a unit. In every remaining component, when all
loops have weight one, any value at a representative extends uniquely.
The solution equalizer and evaluation work for semimodules. Over rings,
`ker_differential` identifies this equalizer with the kernel of the difference.
-/

public noncomputable section

namespace QPainleve.UnitEquations

open LinearMap

variable {ι E : Type*}

section Semiring

variable {R : Type*} [CommSemiring R] (D : UnitEquations ι E Rˣ)
  (M : Type*) [AddCommMonoid M] [Module R M]

private def lhs : (ι → M) →ₗ[R] (E ⊕ D.pinned → M) :=
  LinearMap.pi (Sum.elim (fun e ↦ proj (D.dst e)) (fun i ↦ proj i.val))

private def rhs : (ι → M) →ₗ[R] (E ⊕ D.pinned → M) :=
  LinearMap.pi (Sum.elim (fun e ↦ (D.weight e : R) • proj (D.src e)) (fun _ ↦ 0))

/-- The equalizer gives simultaneous solutions without requiring subtraction. -/
def solutions : Submodule R (ι → M) := eqLocus (D.lhs M) (D.rhs M)

variable {D M}

theorem mem_solutions {x : ι → M} : x ∈ D.solutions M ↔
    (∀ e, x (D.dst e) = (D.weight e : R) • x (D.src e)) ∧
    ∀ i ∈ D.pinned, x i = 0 := by
  simp [solutions, mem_eqLocus, funext_iff, Sum.forall, Subtype.forall, lhs, rhs]

/-- Solutions propagate in both directions along every walk. -/
theorem Walk.apply_eq_smul {i j : ι} {u : Rˣ} (h : D.Walk i j u) (x : D.solutions M) :
    x.val j = (u : R) • x.val i :=
  h.transport rfl x.val (fun e _ ↦ (mem_solutions.mp x.property).1 e)

/-- Record the values on the chosen representatives of all free components. -/
def evaluate (D : UnitEquations ι E Rˣ) (M : Type*) [AddCommMonoid M] [Module R M] :
    D.solutions M →ₗ[R] (D.FreeComponent → M) :=
  LinearMap.funLeft R M (fun c : D.FreeComponent ↦ c.val.out) ∘ₗ (D.solutions M).subtype

@[simp] theorem evaluate_apply (x : D.solutions M) (c : D.FreeComponent) :
    D.evaluate M x c = x.val c.val.out := by rfl

/-- Every tuple of free values extends, even in the presence of other,
possibly nonseparated, components. -/
theorem surjective_evaluate : Function.Surjective (D.evaluate M) := by
  classical
  intro y
  let a (c : D.Component) := if h : D.IsFree c then y ⟨c, h⟩ else 0
  have he (i : ι) : ∃ v : M, ∀ (c : D.Component) (u : Rˣ), D.Walk c.out i u →
      v = (u : R) • a c := by
    obtain ⟨u, hu⟩ := component_eq_iff.mp (component_out (D.component i))
    refine ⟨(u : R) • a (D.component i), fun c v hv ↦ ?_⟩
    have hc : c = D.component i := (component_out c).symm.trans hv.component_eq
    subst c
    by_cases h : D.IsFree (D.component i)
    · have h' : D.IsFree (D.component (D.component i).out) := by simpa using h
      rw [h'.weight_eq hu hv]
    · simp [a, h]
  choose x hx using he
  have hx' : x ∈ D.solutions M := by
    refine mem_solutions.mpr ⟨fun e ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨u, hu⟩ := component_eq_iff.mp (component_out (D.component (D.src e)))
      rw [hx _ _ _ (hu.trans (.edge e)), hx _ _ _ hu, Units.val_mul, mul_smul]
    · have h : ¬ D.IsFree (D.component i) := fun hc ↦ (isFree_iff.mp hc).1 i rfl hi
      obtain ⟨u, hu⟩ := component_eq_iff.mp (component_out (D.component i))
      rw [hx _ _ _ hu]
      simp [a, h]
  refine ⟨⟨x, hx'⟩, ?_⟩
  funext c
  change x c.val.out = _
  rw [hx _ c.val 1 (.refl _)]
  simp [a, c.property]

/-- Solutions are functorial in their coefficient module. -/
def mapSolutions (D : UnitEquations ι E Rˣ) {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) : D.solutions M →ₗ[R] D.solutions N :=
  (f.compLeft ι).restrict fun x hx ↦ mem_solutions.mpr
    ⟨fun e ↦ by simp [(mem_solutions.mp hx).1 e], fun i hi ↦ by simp [(mem_solutions.mp hx).2 i hi]⟩

@[simp] theorem mapSolutions_id (D : UnitEquations ι E Rˣ) :
    D.mapSolutions (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by rfl

theorem mapSolutions_comp (D : UnitEquations ι E Rˣ)
    {N L : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid L] [Module R L]
    (g : N →ₗ[R] L) (f : M →ₗ[R] N) :
    D.mapSolutions (g ∘ₗ f) = D.mapSolutions g ∘ₗ D.mapSolutions f := by rfl

@[simp] theorem mapSolutions_apply {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (x : D.solutions M) (i : ι) :
    (D.mapSolutions f x).val i = f (x.val i) := by rfl

end Semiring

variable {R : Type*} [CommRing R] (D : UnitEquations ι E Rˣ)
  (M : Type*) [AddCommGroup M] [Module R M]

/-- Over a ring the two sides can be subtracted to form the differential. -/
def differential : (ι → M) →ₗ[R] (E ⊕ D.pinned → M) := D.lhs M - D.rhs M

@[simp] theorem differential_inl (x : ι → M) (e : E) :
    D.differential M x (.inl e) = x (D.dst e) - (D.weight e : R) • x (D.src e) := by rfl

@[simp] theorem differential_inr (x : ι → M) (i : D.pinned) :
    D.differential M x (.inr i) = x i.val := by
  simp [differential, lhs, rhs]

@[simp] theorem ker_differential : ker (D.differential M) = D.solutions M :=
  (eqLocus_eq_ker_sub (D.lhs M) (D.rhs M)).symm

variable {D M}

/-- A component must either be free, contain a pinned vertex, or have
one loop whose multiplier differs from one by a unit. -/
def Separated (D : UnitEquations ι E Rˣ) : Prop :=
  ∀ c : D.Component, D.IsFree c ∨ (∃ i ∈ D.pinned, D.component i = c) ∨
    ∃ (i : ι) (u : Rˣ), D.component i = c ∧ D.Walk i i u ∧ IsUnit (1 - (u : R))

theorem separated_iff : D.Separated ↔
    ∀ c : D.Component, D.IsFree c ∨ (∃ i ∈ D.pinned, D.component i = c) ∨
      ∃ (i : ι) (u : Rˣ), D.component i = c ∧ D.Walk i i u ∧ IsUnit (1 - (u : R)) := by rfl

/-- Every coordinate of a nonfree component vanishes in every solution. -/
theorem Separated.eq_zero (hs : D.Separated) (x : D.solutions M)
    {j : ι} (hc : ¬ D.IsFree (D.component j)) : x.val j = 0 := by
  rcases (hs _).resolve_left hc with ⟨i, hi, he⟩ | ⟨i, u, he, hu, hunit⟩
  · obtain ⟨v, hv⟩ := component_eq_iff.mp he
    rw [hv.apply_eq_smul x, (mem_solutions.mp x.property).2 i hi, smul_zero]
  · apply hunit.smul_left_cancel.mp
    rw [smul_zero, sub_smul, one_smul, ← (hu.move_loop he).apply_eq_smul x, sub_self]

/-- A separated system has at most one solution for each tuple of free values. -/
theorem Separated.injective_evaluate (hs : D.Separated) :
    Function.Injective (D.evaluate M) := by
  intro x y he
  ext i
  let c := D.component i
  have hc : x.val c.out = y.val c.out := by
    by_cases h : D.IsFree c
    · exact congrFun he ⟨c, h⟩
    · have h' : ¬ D.IsFree (D.component c.out) := by simpa using h
      rw [hs.eq_zero x h', hs.eq_zero y h']
  obtain ⟨u, hu⟩ := component_eq_iff.mp
    (show D.component c.out = D.component i from component_out c)
  rw [hu.apply_eq_smul x, hu.apply_eq_smul y, hc]

/-- A separated system has one independent value per free component. The
same component set works for all coefficient modules, including nonflat ones. -/
def solutionEquiv (hs : D.Separated) : D.solutions M ≃ₗ[R] (D.FreeComponent → M) :=
  LinearEquiv.ofBijective _ ⟨hs.injective_evaluate, surjective_evaluate⟩

@[simp] theorem solutionEquiv_apply (hs : D.Separated) (x : D.solutions M) (c : D.FreeComponent) :
    solutionEquiv hs x c = x.val c.val.out := evaluate_apply x c

@[simp] theorem solutionEquiv_symm_apply (hs : D.Separated) (y : D.FreeComponent → M)
    (c : D.FreeComponent) : ((solutionEquiv hs).symm y).val c.val.out = y c := by
  rw [← solutionEquiv_apply hs, LinearEquiv.apply_symm_apply]

/-- If all loop multipliers are either one or separated from one by a unit,
then the system is separated, regardless of which vertices are pinned. -/
theorem separated_of_loop (h : ∀ i u, D.Walk i i u → u = 1 ∨ IsUnit (1 - (u : R))) :
    D.Separated := by
  intro c
  by_cases hp : ∃ i ∈ D.pinned, D.component i = c
  · exact Or.inr (Or.inl hp)
  by_cases hl : ∃ (i : ι) (u : Rˣ), D.component i = c ∧ D.Walk i i u ∧ IsUnit (1 - (u : R))
  · exact Or.inr (Or.inr hl)
  exact Or.inl (isFree_iff.mpr ⟨fun i hi hi' ↦ hp ⟨i, hi', hi⟩,
    fun u hu ↦ (h _ _ hu).resolve_right fun he ↦ hl ⟨_, _, component_out c, hu, he⟩⟩)

open TensorProduct TensorProduct.AlgebraTensorModule
variable {N : Type*} [AddCommGroup N] [Module R N]

/-- For finitely many free components, tensoring the solution module with any
module gives the solutions with tensored coefficients. -/
def tensorEquiv [Finite D.FreeComponent] (hs : D.Separated) :
    N ⊗[R] D.solutions M ≃ₗ[R] D.solutions (N ⊗[R] M) :=
  letI := Fintype.ofFinite D.FreeComponent
  letI := Classical.decEq D.FreeComponent
  ((solutionEquiv hs).lTensor N).trans
    ((piRight R R N _).trans (solutionEquiv hs).symm)

@[simp] theorem tensorEquiv_tmul [Finite D.FreeComponent] (hs : D.Separated)
    (v : N) (x : D.solutions M) (i : ι) :
    (tensorEquiv hs (v ⊗ₜ[R] x)).val i = v ⊗ₜ[R] x.val i := by
  suffices tensorEquiv hs (v ⊗ₜ[R] x) = D.mapSolutions (TensorProduct.mk R N M v) x by
    rw [this, mapSolutions_apply]
    rfl
  apply (solutionEquiv hs).injective
  rw [tensorEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  funext c
  simp [piRight_apply]
  rfl

/-- Tensoring the solution inclusion agrees with coordinatewise evaluation on every tensor. -/
theorem tensorEquiv_val [Finite D.FreeComponent] (hs : D.Separated) (z : N ⊗[R] D.solutions M) :
    (tensorEquiv hs z).val = piRightHom R R N _ ((D.solutions M).subtype.lTensor N z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, Submodule.coe_add, h, h']
  | tmul v x => funext i; simp

/-- Each free component contributes one copy of the coefficient module to the rank. -/
theorem finrank_solutions [Nontrivial R]
    [Module.Free R M] (hs : D.Separated) :
    Module.finrank R (D.solutions M) = Nat.card D.FreeComponent * Module.finrank R M := by
  rw [(solutionEquiv hs).finrank_eq, Module.finrank_fun_eq_nat_card_mul]

end QPainleve.UnitEquations
