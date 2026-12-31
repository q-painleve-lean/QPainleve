/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel.Incidence
public import QPainleve.Algebra.Category.CommAlgCat.Kernel.Map
public import TauCeti.RingTheory.Grassmannian.BaseChange
import QPainleve.RingTheory.Grassmannian.Comap

/-!
# Strict incidence over a solution functor

In the applications to flags, a solution inducing isomorphisms on the finite
ambient modules must carry the source steps *onto* the target steps. At equal
corank even surjectivity suffices. Thus the original linear incidence equations
work over nonreduced algebras as well.
-/

public section

open CategoryTheory Module TensorProduct
open scoped Module.Grassmannian

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R] {P : Type v} [AddCommGroup P] [Module R P]
    {Q : Type*} [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Projective R P] [Projective R Q] (d : P →ₗ[R] Q)
    {ι : Type*} [Finite ι] {M N : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- Append finite equations so that among solutions acting surjectively on
the ambient modules, the image of the enlarged solution functor consists
exactly of those carrying each source step onto its target. Surjectivity
is tested on the particular solution, not on all solutions. -/
theorem exists_mem_range_kerBaseChangeFunctorProdι_app_iff_forall_map_eq
    {k : ι → ℕ} (U : ∀ i, G(k i, M i; R)) (V : ∀ i, G(k i, N i; R))
    (hu : ∀ i, (U i).toSubmodule.FG)
    (F : ∀ i (S : CommAlgCat.{max u v} R), ker (d.baseChange S) →
      S ⊗[R] M i →ₗ[S] S ⊗[R] N i)
    (hn : ∀ i {S T : CommAlgCat.{max u v} R} (f : S ⟶ T) (x : ker (d.baseChange S)),
      ∀ m ∈ (U i).toSubmodule, (V i).toSubmodule.mkQ.baseChange T
        (F i T (d.kerBaseChangeFunctor.map f x) (1 ⊗ₜ[R] m)) =
          f.hom.toLinearMap.rTensor _ ((V i).toSubmodule.mkQ.baseChange S (F i S x (1 ⊗ₜ[R] m))))
    (hs : ∀ i (S : CommAlgCat.{max u v} R) (s : S) (x : ker (d.baseChange S)),
      ∀ m ∈ (U i).toSubmodule, (V i).toSubmodule.mkQ.baseChange S (F i S (s • x) (1 ⊗ₜ[R] m)) =
        s • (V i).toSubmodule.mkQ.baseChange S (F i S x (1 ⊗ₜ[R] m))) :
    ∃ (n : ℕ) (a : P →ₗ[R] Fin n → R),
      ∀ (S : CommAlgCat.{max u v} R) (x : ker (d.baseChange S)),
        (∀ i, Function.Surjective (F i S x)) →
          (x ∈ Set.range ((d.kerBaseChangeFunctorProdι a).app S) ↔
            ∀ i, ((U i).toSubmodule.baseChange S).map (F i S x) =
              (V i).toSubmodule.baseChange S) := by
  obtain ⟨n, a, ha⟩ := d.exists_baseChange_apply_eq_zero_iff_forall_map_le
    (fun i ↦ (U i).toSubmodule) (fun i ↦ (V i).toSubmodule) hu F hn hs
  refine ⟨n, a, fun S x hx ↦ ?_⟩
  rw [mem_range_kerBaseChangeFunctorProdι_app, ha]
  refine forall_congr' fun i ↦ ?_
  simpa only [Grassmannian.toSubmodule_baseChange] using
    ((U i).baseChange S).map_le_iff_map_eq_of_surjective ((V i).baseChange S) (hx i)

end LinearMap
