/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel
import QPainleve.LinearAlgebra.TensorProduct.Kernel.Prod

/-!
# Maps of systems of linear equations

A commuting square acts on solutions over every algebra by the map on
variables. This requires no finiteness or projectivity.
-/

public noncomputable section

open CategoryTheory

universe u v

namespace LinearMap

section

variable {R : Type*} [CommRing R] {M M' M'' : Type v} {N N' N'' : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    [AddCommMonoid M''] [Module R M''] [AddCommMonoid N''] [Module R N'']
    {d : M →ₗ[R] N} {d' : M' →ₗ[R] N'} {d'' : M'' →ₗ[R] N''}
    {a : M →ₗ[R] M'} {b : N →ₗ[R] N'} (h : b ∘ₗ d = d' ∘ₗ a)

/-- The map of solution functors induced by a commuting square. -/
def kerBaseChangeFunctorMap :
    d.kerBaseChangeFunctor.{u} ⟶ d'.kerBaseChangeFunctor.{u} where
  app S := ↾fun x ↦ ⟨a.baseChange S x.val, by
    rw [mem_ker, ← comp_apply, ← baseChange_comp, ← h, baseChange_comp,
      comp_apply, mem_ker.mp x.property, map_zero]⟩
  naturality {S T} f := ConcreteCategory.ext_apply fun x ↦ Subtype.ext
    (rTensor_baseChange f.hom (x : ker (d.baseChange S)).val a).symm

@[simp]
theorem coe_kerBaseChangeFunctorMap_app (S : CommAlgCat.{u} R) (x : ker (d.baseChange S)) :
    ((kerBaseChangeFunctorMap h).app S x : ker (d'.baseChange S)).val =
      a.baseChange S x.val := by rfl

/-- A commuting square acts linearly with respect to the new scalars. -/
@[simp]
theorem kerBaseChangeFunctorMap_app_smul (S : CommAlgCat.{u} R) (s : S)
    (x : ker (d.baseChange S)) :
    (kerBaseChangeFunctorMap h).app S (s • x) =
      s • (show ker (d'.baseChange S) from (kerBaseChangeFunctorMap h).app S x) := by
  apply Subtype.ext
  rw [coe_kerBaseChangeFunctorMap_app, Submodule.coe_smul, map_smul, Submodule.coe_smul,
    coe_kerBaseChangeFunctorMap_app]

@[simp]
theorem kerBaseChangeFunctorMap_id (d : M →ₗ[R] N) :
    kerBaseChangeFunctorMap.{u} ((id_comp d).trans (comp_id d).symm) =
      𝟙 (d.kerBaseChangeFunctor.{u}) := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_)
  change LinearMap.id.baseChange S (x : ker (d.baseChange S)).val = _
  rw [baseChange_id, id_apply]
  rfl

@[reassoc (attr := simp)]
theorem kerBaseChangeFunctorMap_comp {a' : M' →ₗ[R] M''} {b' : N' →ₗ[R] N''}
    (h' : b' ∘ₗ d' = d'' ∘ₗ a') :
    kerBaseChangeFunctorMap.{u} h ≫ kerBaseChangeFunctorMap h' =
      kerBaseChangeFunctorMap (show (b' ∘ₗ b) ∘ₗ d = d'' ∘ₗ (a' ∘ₗ a) by
        rw [comp_assoc, h, ← comp_assoc, h', comp_assoc]) := by
  refine NatTrans.ext (funext fun S ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_)
  change a'.baseChange S (a.baseChange S (x : ker (d.baseChange S)).val) =
    (a' ∘ₗ a).baseChange S (x : ker (d.baseChange S)).val
  rw [baseChange_comp, comp_apply]

end

section

variable {R : Type*} [CommRing R] {M N P : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] (d : M →ₗ[R] N) (a : M →ₗ[R] P)

/-- Forget the extra equations, without changing the solution tensor. -/
def kerBaseChangeFunctorProdι :
    (d.prod a).kerBaseChangeFunctor.{u} ⟶ d.kerBaseChangeFunctor :=
  kerBaseChangeFunctorMap (show fst R N P ∘ₗ d.prod a = d ∘ₗ id by simp)

@[simp]
theorem coe_kerBaseChangeFunctorProdι_app (S : CommAlgCat.{u} R)
    (x : ker ((d.prod a).baseChange S)) :
    ((d.kerBaseChangeFunctorProdι a).app S x : ker (d.baseChange S)).val = x.val := by
  rw [kerBaseChangeFunctorProdι, coe_kerBaseChangeFunctorMap_app, baseChange_id, id_apply]

/-- Forgetting the extra equations is injective on solutions. -/
theorem kerBaseChangeFunctorProdι_app_injective (S : CommAlgCat.{u} R) :
    Function.Injective ((d.kerBaseChangeFunctorProdι a).app S) := by
  intro x y h
  apply Subtype.ext
  exact (coe_kerBaseChangeFunctorProdι_app d a S x).symm.trans
    ((congrArg Subtype.val h).trans (coe_kerBaseChangeFunctorProdι_app d a S y))

/-- A solution of the original system lifts to a solution of the enlarged
system exactly when it satisfies the additional equations. -/
@[simp]
theorem mem_range_kerBaseChangeFunctorProdι_app (S : CommAlgCat.{u} R)
    (x : ker (d.baseChange S)) :
    x ∈ Set.range ((d.kerBaseChangeFunctorProdι a).app S) ↔ a.baseChange S x.val = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [coe_kerBaseChangeFunctorProdι_app d a S y]
    exact ((d.prod_baseChange_apply_eq_zero_iff a S _).mp
      (mem_ker.mp (y : ker ((d.prod a).baseChange S)).property)).2
  · intro hx
    refine ⟨⟨x.val, ?_⟩, Subtype.ext (coe_kerBaseChangeFunctorProdι_app d a S _)⟩
    exact (d.prod_baseChange_apply_eq_zero_iff a S _).mpr ⟨x.property, hx⟩

end

end LinearMap
