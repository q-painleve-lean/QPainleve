/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.UnitEquations.Walk
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Solutions of equations with unit multipliers

A coordinate pinned to zero kills its component. A loop of weight `u` kills
its component if `1 - u` is a unit. In every remaining component, when all
loops have weight one, any value at a representative extends uniquely.
The values can lie in any module over the coefficient ring.
-/

public noncomputable section

namespace QPainleve.UnitEquations

instance {ι E G : Type*} [Finite ι] (D : UnitEquations ι E G) : Finite D.Component :=
  Finite.of_surjective D.component fun c ↦ ⟨c.out, component_out c⟩

variable {ι E R : Type*} [CommRing R] (D : UnitEquations ι E Rˣ)
  (M : Type*) [AddCommGroup M] [Module R M]

/-- Simultaneous solutions of the edge equations and the zero conditions. -/
def solutions : Submodule R (ι → M) where
  carrier := {x | (∀ e, x (D.dst e) = (D.weight e : R) • x (D.src e)) ∧
    ∀ i ∈ D.pinned, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨fun e ↦ by simp [hx, hy, smul_add], fun i hi ↦ by simp [hx' i hi, hy' i hi]⟩
  smul_mem' := by
    rintro r x ⟨hx, hx'⟩
    exact ⟨fun e ↦ by simp [hx, smul_comm r], fun i hi ↦ by simp [hx' i hi]⟩

variable {D M}

theorem mem_solutions {x : ι → M} : x ∈ D.solutions M ↔
    (∀ e, x (D.dst e) = (D.weight e : R) • x (D.src e)) ∧
    ∀ i ∈ D.pinned, x i = 0 := by rfl

/-- Solutions propagate in both directions along every walk. -/
theorem Walk.apply_eq_smul {i j : ι} {u : Rˣ} (h : D.Walk i j u) (x : D.solutions M) :
    x.val j = (u : R) • x.val i :=
  h.transport rfl x.val (fun e _ ↦ x.property.1 e)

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
    rw [hv.apply_eq_smul x, x.property.2 i hi, smul_zero]
  · apply hunit.smul_left_cancel.mp
    rw [smul_zero, sub_smul, one_smul, ← (hu.move_loop he).apply_eq_smul x, sub_self]

/-- Record the values on the chosen representatives of all free components. -/
def evaluate (D : UnitEquations ι E Rˣ) (M : Type*) [AddCommGroup M] [Module R M] :
    D.solutions M →ₗ[R] (D.FreeComponent → M) :=
  LinearMap.funLeft R M (fun c : D.FreeComponent ↦ c.val.out) ∘ₗ (D.solutions M).subtype

@[simp] theorem evaluate_apply (x : D.solutions M) (c : D.FreeComponent) :
    D.evaluate M x c = x.val c.val.out := by rfl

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

/-- A separated system has one independent value per free component. The
same component set works for all coefficient modules, including nonflat ones. -/
def solutionEquiv (hs : D.Separated) : D.solutions M ≃ₗ[R] (D.FreeComponent → M) :=
  LinearEquiv.ofBijective _ ⟨hs.injective_evaluate, surjective_evaluate⟩

@[simp] theorem solutionEquiv_apply (hs : D.Separated) (x : D.solutions M) (c : D.FreeComponent) :
    solutionEquiv hs x c = x.val c.val.out := evaluate_apply x c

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

/-- Solutions are functorial in their coefficient module. -/
def mapSolutions (D : UnitEquations ι E Rˣ) {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : D.solutions M →ₗ[R] D.solutions N :=
  (f.compLeft ι).restrict fun x hx ↦ mem_solutions.mpr
    ⟨fun e ↦ by simp [hx.1 e], fun i hi ↦ by simp [hx.2 i hi]⟩

@[simp] theorem mapSolutions_id (D : UnitEquations ι E Rˣ) :
    D.mapSolutions (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by rfl

theorem mapSolutions_comp (D : UnitEquations ι E Rˣ)
    {N L : Type*} [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    (g : N →ₗ[R] L) (f : M →ₗ[R] N) :
    D.mapSolutions (g ∘ₗ f) = D.mapSolutions g ∘ₗ D.mapSolutions f := by rfl

@[simp] theorem mapSolutions_apply {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x : D.solutions M) (i : ι) :
    (D.mapSolutions f x).val i = f (x.val i) := by rfl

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

/-- Each free component contributes one copy of the coefficient module to the rank. -/
theorem finrank_solutions [Finite D.FreeComponent] [Nontrivial R]
    [Module.Free R M] [Module.Finite R M] (hs : D.Separated) :
    Module.finrank R (D.solutions M) = Nat.card D.FreeComponent * Module.finrank R M := by
  let := Fintype.ofFinite D.FreeComponent
  rw [(solutionEquiv hs).finrank_eq, Module.finrank_pi_fintype, Nat.card_eq_fintype_card]
  simp

end QPainleve.UnitEquations
