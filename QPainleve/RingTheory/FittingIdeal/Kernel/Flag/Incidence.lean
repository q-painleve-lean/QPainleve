/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel.Incidence
public import QPainleve.RingTheory.FittingIdeal.Kernel.Column
import QPainleve.LinearAlgebra.Dual.FinitePresentation
import TauCeti.RingTheory.FittingIdeal.Matrix

/-!
# The closed incidence locus for maps defined only on solutions

The source variables may include auxiliary parameters on which the maps
are not defined away from the solution space. Appending a finite system
defines a Fitting ideal. Even though the system depends on lifts and
generators, the ideal is characterized on all test algebras.
-/

public section

open CategoryTheory Module TensorProduct TauCeti

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R] {P : Type v} [AddCommGroup P] [Module R P]
    {Q : Type*} [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Projective R P] [Projective R Q] (d : P →ₗ[R] Q)
    {ι : Type*} [Finite ι]

variable {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- If all closed-fibre solution spaces have dimension at most one, the
locus where the solution module is a line and carries every source step
into its target is cut out by a unique finitely generated ideal.
All tests are on the actual kernel after extending scalars. -/
theorem existsUnique_fg_ideal_le_ker_iff_invertible_and_forall_map_le
    (hd : ∀ (I : Ideal R) [I.IsMaximal],
      finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1)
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
    ∃! I : Ideal R, I.FG ∧ ∀ (S : CommAlgCat.{max u v} R),
      I ≤ RingHom.ker (algebraMap R S) ↔ Module.Invertible S (ker (d.baseChange S)) ∧
        ∀ x : ker (d.baseChange S), ∀ i,
          ((U i).baseChange S).map (F i S x) ≤ (V i).baseChange S := by
  obtain ⟨k, a, ha⟩ := d.exists_baseChange_apply_eq_zero_iff_forall_map_le U V hu F hn hs
  have := (d.prod a).finitePresentation_coker_dualMap
  let I := fittingIdeal R (Dual R P ⧸ range (d.prod a).dualMap) 0
  have hI (S : CommAlgCat.{max u v} R) :
      I ≤ RingHom.ker (algebraMap R S) ↔ Module.Invertible S (ker (d.baseChange S)) ∧
        ∀ x : ker (d.baseChange S), ∀ i,
          ((U i).baseChange S).map (F i S x) ≤ (V i).baseChange S := by
    rw [fittingIdeal_coker_dualMap_prod_le_ker_iff_invertible_and_ker_le d a S (by
      rw [← map_fittingIdeal_coker_dualMap_eq_top_iff,
        (d.fittingIdeal_coker_dualMap_eq_top_iff 1).mpr hd, Ideal.map_top])]
    refine and_congr_right fun _ ↦ ⟨fun h x ↦ (ha S x).mp (h x.property), ?_⟩
    exact fun h x hx ↦ (ha S ⟨x, hx⟩).mpr (h ⟨x, hx⟩)
  refine ⟨I, ⟨fittingIdeal_fg 0, hI⟩, fun J hJ ↦ ?_⟩
  apply eq_of_forall_ge_iff
  intro K
  let S := CommAlgCat.of R (ULift.{v} (R ⧸ K))
  have he : RingHom.ker (algebraMap R S) = K := by
    ext x
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    exact ULift.ext_iff
  exact he ▸ (hJ.2 S).trans (hI S).symm

end LinearMap
