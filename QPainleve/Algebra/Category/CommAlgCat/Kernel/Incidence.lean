/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel.Tensor
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import QPainleve.LinearAlgebra.TensorProduct.Kernel.FiniteEquations
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# Finite incidence conditions on solutions after base change

For maps defined on the kernel over each test algebra, there need not be
a given map on the ambient variables. We lift the images of finitely many
generators modulo the target submodules. This avoids base change of a Hom
module and works for finitely generated source submodules without projectivity.
-/

public section

open CategoryTheory Module TensorProduct

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R] {P : Type v} [AddCommGroup P] [Module R P]
    {Q : Type*} [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Projective R P] [Projective R Q] (d : P →ₗ[R] Q)
    {ι : Type*} [Finite ι]

/-- Finitely many homogeneous natural tests on solutions, valued in extensions
of projective modules of arbitrary rank, admit a common finite list of scalar
equations. The same list works over every test algebra. -/
theorem exists_baseChange_apply_eq_zero_iff_forall_eq_zero
    {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
    [∀ i, Projective R (W i)]
    (F : ∀ i (S : CommAlgCat.{max u v} R), ker (d.baseChange S) → S ⊗[R] W i)
    (hn : ∀ i {S T : CommAlgCat.{max u v} R} (f : S ⟶ T) (x : ker (d.baseChange S)),
      F i T (d.kerBaseChangeFunctor.map f x) = f.hom.toLinearMap.rTensor (W i) (F i S x))
    (hs : ∀ i (S : CommAlgCat.{max u v} R) (s : S) (x : ker (d.baseChange S)),
      F i S (s • x) = s • F i S x) :
    ∃ (m : ℕ) (a : P →ₗ[R] Fin m → R),
      ∀ (S : CommAlgCat.{max u v} R) (x : ker (d.baseChange S)),
        a.baseChange S x.val = 0 ↔ ∀ i, F i S x = 0 := by
  choose b hb using fun i ↦ d.exists_baseChange_apply_eq_of_kerBaseChangeFunctor_smul
    (F i) (hn i) (hs i)
  obtain ⟨m, a, ha⟩ := (LinearMap.pi b).exists_ker_baseChange_eq_of_projective.{max u v}
  refine ⟨m, a, fun S x ↦ ?_⟩
  rw [← mem_ker, ha, mem_ker]
  simp_rw [← hb]
  simpa only [zero_tmul, baseChange_eq_lTensor] using
    lTensor_pi_eq_tmul_iff b x.val (0 : S) (fun _ ↦ 0)

variable {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- Incidence of submodules under a family of maps on solutions is given by
finite linear equations on the original variables. Naturality and scalar
compatibility are needed only on the source steps modulo the target steps.
The source steps can have relations, and the quotients need not be finite. -/
theorem exists_baseChange_apply_eq_zero_iff_forall_map_le
    (U : ∀ i, Submodule R (M i)) (V : ∀ i, Submodule R (N i))
    (hu : ∀ i, (U i).FG) [∀ i, Projective R (N i ⧸ V i)]
    (F : ∀ i (S : CommAlgCat.{max u v} R), ker (d.baseChange S) →
      S ⊗[R] M i →ₗ[S] S ⊗[R] N i)
    (hn : ∀ i {S T : CommAlgCat.{max u v} R} (f : S ⟶ T) (x : ker (d.baseChange S)),
      ∀ m ∈ U i, (V i).mkQ.baseChange T
        (F i T (d.kerBaseChangeFunctor.map f x) (1 ⊗ₜ[R] m)) =
          f.hom.toLinearMap.rTensor _ ((V i).mkQ.baseChange S (F i S x (1 ⊗ₜ[R] m))))
    (hs : ∀ i (S : CommAlgCat.{max u v} R) (s : S) (x : ker (d.baseChange S)),
      ∀ m ∈ U i, (V i).mkQ.baseChange S (F i S (s • x) (1 ⊗ₜ[R] m)) =
        s • (V i).mkQ.baseChange S (F i S x (1 ⊗ₜ[R] m))) :
    ∃ (k : ℕ) (a : P →ₗ[R] Fin k → R),
      ∀ (S : CommAlgCat.{max u v} R) (x : ker (d.baseChange S)),
        a.baseChange S x.val = 0 ↔
          ∀ i, ((U i).baseChange S).map (F i S x) ≤ (V i).baseChange S := by
  choose n y hy using fun i ↦ Submodule.fg_iff_exists_fin_generating_family.mp (hu i)
  have hym (i) (j : Fin (n i)) : y i j ∈ U i := by
    rw [← hy]
    exact Submodule.subset_span (Set.mem_range_self j)
  let G (p : Σ i, Fin (n i)) (S : CommAlgCat.{max u v} R) (x : ker (d.baseChange S)) :=
    (V p.1).mkQ.baseChange S (F p.1 S x (1 ⊗ₜ[R] y p.1 p.2))
  obtain ⟨k, a, ha⟩ := d.exists_baseChange_apply_eq_zero_iff_forall_eq_zero
    (W := fun p : Σ i, Fin (n i) ↦ N p.1 ⧸ V p.1) G (by
      rintro ⟨i, j⟩ S T f x
      exact hn i f x _ (hym i j)) (by
      rintro ⟨i, j⟩ S s x
      exact hs i S s x _ (hym i j))
  refine ⟨k, a, fun S x ↦ ?_⟩
  rw [ha, Sigma.forall]
  refine forall_congr' fun i ↦ ?_
  rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_le_iff_le_comap, ← hy,
    Submodule.span_le, Set.range_subset_iff]
  refine forall_congr' fun j ↦ ?_
  change (V i).mkQ.baseChange S (F i S x (1 ⊗ₜ[R] y i j)) = 0 ↔
    F i S x (1 ⊗ₜ[R] y i j) ∈ (V i).baseChange S
  rw [← mem_ker, ker_baseChange_of_surjective S _ (V i).mkQ_surjective, Submodule.ker_mkQ]

end LinearMap
