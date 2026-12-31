/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel
public import TauCeti.LinearAlgebra.SymmetricAlgebra.DualCokernel
public import QPainleve.LinearAlgebra.Dual.Kernel.Congr
import QPainleve.LinearAlgebra.SymmetricAlgebra.Linearization

/-! # The affine scheme of solutions of a linear system -/

public noncomputable section

open CategoryTheory Module TauCeti

namespace LinearMap

universe u v

variable {R : Type u} [CommRing R] {M : Type v} {N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N)

local notation "C" => (Dual R M ⧸ range d.dualMap)

/-- The solution functor on commutative algebras is corepresented by the
symmetric algebra on the dual cokernel. -/
def kerBaseChangeCorepresentableBy :
    (d.kerBaseChangeFunctor).CorepresentableBy (CommAlgCat.of R (SymmetricAlgebra R C)) where
  homEquiv {S} := ConcreteCategory.homEquiv.trans
    ((symmetricAlgebraDualCokernelPointsEquiv S d).trans
      ((TensorProduct.comm R M S).toEquiv.subtypeEquiv fun x ↦ by
        change x ∈ ker (d.rTensor S) ↔ TensorProduct.comm R M S x ∈ ker (d.baseChange S)
        rw [mem_ker, mem_ker, baseChange_eq_lTensor, lTensor_comm,
          LinearEquiv.map_eq_zero_iff]))
  homEquiv_comp {S T} f g := by
    apply Subtype.ext
    exact (congrArg (TensorProduct.comm R M T)
      (symmetricAlgebraDualCokernelPointsEquiv_comp S d f.hom g.hom)).trans
        (rTensor_comm f.hom.toLinearMap _).symm

@[simp] theorem coe_kerBaseChangeCorepresentableBy_homEquiv
    {S : CommAlgCat.{max u v} R} (g : CommAlgCat.of R (SymmetricAlgebra R C) ⟶ S) :
    (d.kerBaseChangeCorepresentableBy.homEquiv g : ker (d.baseChange S)).val =
      TensorProduct.comm R M S (symmetricAlgebraDualCokernelPointsEquiv S d g.hom).val := by rfl

@[simp] theorem kerBaseChangeCorepresentableBy_homEquiv_symm
    {S : CommAlgCat.{max u v} R} (x : ker (d.baseChange S)) :
    (d.kerBaseChangeCorepresentableBy.homEquiv (Y := S)).symm x =
      CommAlgCat.ofHom ((symmetricAlgebraDualCokernelPointsEquiv S d).symm
        ⟨TensorProduct.comm R S M x.val, by
          rw [mem_ker, rTensor_comm, ← baseChange_eq_lTensor, mem_ker.mp x.property,
            map_zero]⟩) := by rfl

variable {M' : Type v} {N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] [Module.Finite R M'] [Projective R M'] [Projective R N']
    (d' : M' →ₗ[R] N')

/-- The set-valued functor of solutions determines the dual cokernel up to
linear equivalence. Natural bijections need not respect addition, scalar
multiplication or the zero section. -/
theorem nonempty_kerBaseChangeFunctor_iso_iff :
    Nonempty (d.kerBaseChangeFunctor.{max u v} ≅ d'.kerBaseChangeFunctor.{max u v}) ↔
      Nonempty (C ≃ₗ[R] (Dual R M' ⧸ range d'.dualMap)) := by
  rw [← SymmetricAlgebra.nonempty_algEquiv_iff, ← CommAlgCat.isoEquivAlgEquiv.nonempty_congr]
  let a := d.kerBaseChangeCorepresentableBy
  let b := d'.kerBaseChangeCorepresentableBy
  constructor
  · rintro ⟨e⟩
    exact ⟨(a.ofIso e).uniqueUpToIso b⟩
  · rintro ⟨e⟩
    exact ⟨a.toIso.symm ≪≫ (b.ofIsoObj e).toIso⟩

/-- A natural isomorphism of solution sets can be replaced by a family of
linear equivalences natural in all test algebras. The linear equivalences
need not induce the original bijections. -/
theorem exists_linearEquiv_ker_baseChange_of_kerBaseChangeFunctor_iso
    (i : d.kerBaseChangeFunctor.{max u v} ≅ d'.kerBaseChangeFunctor.{max u v}) :
    ∃ E : ∀ (S : Type*) [CommRing S] [Algebra R S],
        ker (d.baseChange S) ≃ₗ[S] ker (d'.baseChange S),
      ∀ {S T} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
        (f : S →ₐ[R] T) (x : ker (d.baseChange S)) (y : ker (d.baseChange T)),
        y.val = f.toLinearMap.rTensor M x.val →
          (E T y).val = f.toLinearMap.rTensor M' (E S x).val := by
  obtain ⟨e⟩ := (d'.nonempty_kerBaseChangeFunctor_iso_iff d).mp ⟨i.symm⟩
  exact ⟨fun S _ _ ↦ d.kerBaseChangeCongr d' e S,
    fun f _ _ h ↦ d.kerBaseChangeCongr_naturality d' e f h⟩

end LinearMap
