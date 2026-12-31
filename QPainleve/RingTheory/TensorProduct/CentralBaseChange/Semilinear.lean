/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.CentralBaseChange.Action
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
import TauCeti.LinearAlgebra.Span.AddMonoidHom
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-! # Semilinear maps after extending the coefficient ring -/

public section

open TensorProduct

namespace TauCeti.CentralBaseChange

attribute [local instance low] TauCeti.CentralBaseChange.module

variable {R : Type*} [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]
    {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    {M N P : Type*} [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P]

variable [Module B N] [IsScalarTower R B N]

/-- Scalar extension carries a semilinear map to one semilinear along
the extended algebra homomorphism. -/
theorem _root_.LinearMap.baseChange_apply_smul_of_semilinear {σ : A →ₐ[R] B}
    (f : M →ₗ[R] N)
    (h : ∀ a : A, ∀ x, f (a • x) = σ a • f x) (t : S ⊗[R] A) (y : S ⊗[R] M) :
    f.baseChange S (t • y) =
      Algebra.TensorProduct.map (AlgHom.id S S) σ t • f.baseChange S y := by
  have he := intertwines_baseChangeAction R S (Algebra.lsmul R R M (A := A))
    ((Algebra.lsmul R R N).comp σ) f (fun a x ↦ h a x) t
  rw [baseChangeAction_comp, baseChangeAction_lsmul, baseChangeAction_lsmul] at he
  exact he y

/-- Semilinearity in the second argument holds at every extended
parameter, including sums of pure tensors. -/
theorem _root_.LinearMap.baseChange₂_apply_smul_of_semilinear
    {σ : A →ₐ[R] B} (f : P →ₗ[R] M →ₗ[R] N)
    (h : ∀ p, ∀ a : A, ∀ x, f p (a • x) = σ a • f p x)
    (z : S ⊗[R] P) (t : S ⊗[R] A) (y : S ⊗[R] M) :
    f.baseChange₂ S z (t • y) =
      Algebra.TensorProduct.map (AlgHom.id S S) σ t • f.baseChange₂ S z y := by
  induction z using TensorProduct.inductionOn with
  | tmul s p =>
    rw [LinearMap.baseChange₂_tmul, LinearMap.smul_apply, LinearMap.smul_apply,
      (f p).baseChange_apply_smul_of_semilinear S (h p), smul_comm]
  | add z z' hz hz' => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hz, hz', smul_add]

/-- A semilinear family vanishes at an extended parameter exactly when the
extended evaluations on any set of generators vanish there. -/
theorem _root_.LinearMap.baseChange₂_apply_eq_zero_iff_of_span_eq_top
    {σ : A →ₐ[R] B} (f : P →ₗ[R] M →ₗ[R] N)
    (h : ∀ p, ∀ a : A, ∀ x, f p (a • x) = σ a • f p x)
    {s : Set M} (hs : Submodule.span A s = ⊤) (z : S ⊗[R] P) :
    f.baseChange₂ S z = 0 ↔ ∀ m ∈ s, (f.flip m).baseChange S z = 0 := by
  have he (m : M) : (f.flip m).baseChange S z =
      f.baseChange₂ S z ((1 : S) ⊗ₜ[R] m) := by
    rw [← LinearMap.flip_apply, LinearMap.flip_baseChange₂, LinearMap.baseChange₂_tmul, one_smul]
  simp_rw [he]
  refine ⟨fun hz _ _ ↦ by rw [hz, LinearMap.zero_apply], fun hz ↦ ?_⟩
  let g := (f.baseChange₂ S z).toAddMonoidHom.comp (TensorProduct.mk R S M 1).toAddMonoidHom
  have hg : g = 0 := by
    refine AddMonoidHom.ext_of_span_eq_top hs fun a m hm ↦ ?_
    change f.baseChange₂ S z ((1 : S) ⊗ₜ[R] (a • m)) = 0
    rw [← one_mul (1 : S), ← tmul_smul_tmul, f.baseChange₂_apply_smul_of_semilinear S h,
      hz m hm, smul_zero]
  exact LinearMap.ext_one_tmul fun m ↦ DFunLike.congr_fun hg m

end TauCeti.CentralBaseChange

namespace LinearMap

section

variable {R : Type*} [CommSemiring R] {A B : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] {M N P : Type*}
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommMonoid N] [Module R N] [Module B N] [IsScalarTower R B N]
    [AddCommMonoid P] [Module R P]

/-- Evaluation on generators presents the kernel of the extended family as
the kernel of the extension of a single linear map. No flatness is needed. -/
theorem ker_baseChange₂_eq_ker_baseChange_pi_of_span_eq_top
    (S : Type*) [CommSemiring S] [Algebra R S]
    {σ : A →ₐ[R] B} (f : P →ₗ[R] M →ₗ[R] N)
    (h : ∀ p, ∀ a : A, ∀ x, f p (a • x) = σ a • f p x)
    {ι : Type*} [Finite ι] {m : ι → M} (hm : Submodule.span A (Set.range m) = ⊤) :
    ker (f.baseChange₂ S) = ker ((LinearMap.pi fun i ↦ f.flip (m i)).baseChange S) := by
  ext z
  rw [mem_ker, mem_ker, f.baseChange₂_apply_eq_zero_iff_of_span_eq_top S h hm,
    Set.forall_mem_range, baseChange_eq_lTensor]
  simpa only [zero_tmul, baseChange_eq_lTensor] using
    (lTensor_pi_eq_tmul_iff (fun i ↦ f.flip (m i)) z (0 : S) (fun _ ↦ 0)).symm

end

/-- Flat extension preserves the kernel of a semilinear family when
its second argument is finite over the acting algebra. No finiteness
over the ground ring or projectivity of the target is required. -/
theorem ker_baseChange₂_of_flat_of_semilinear
    {R A B M N P : Type*} [CommRing R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    [AddCommGroup P] [Module R P] (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S]
    {σ : A →ₐ[R] B} (f : P →ₗ[R] M →ₗ[R] N)
    (h : ∀ p, ∀ a : A, ∀ x, f p (a • x) = σ a • f p x) :
    ker (f.baseChange₂ S) = (ker f).baseChange S := by
  obtain ⟨k, m, hm⟩ := Module.Finite.exists_fin (R := A) (M := M)
  rw [f.ker_baseChange₂_eq_ker_baseChange_pi_of_span_eq_top S h hm, ker_baseChange_of_flat]
  congr 1
  ext p
  rw [mem_ker, mem_ker]
  constructor
  · intro hp
    have he : (f p).toAddMonoidHom = 0 := by
      refine AddMonoidHom.ext_of_span_eq_top hm ?_
      rintro a _ ⟨i, rfl⟩
      have hi : f p (m i) = 0 := congrFun hp i
      change f p (a • m i) = 0
      rw [h, hi, smul_zero]
    exact LinearMap.ext fun x ↦ DFunLike.congr_fun he x
  · intro hp
    funext i
    change f p (m i) = 0
    rw [hp, LinearMap.zero_apply]

end LinearMap
