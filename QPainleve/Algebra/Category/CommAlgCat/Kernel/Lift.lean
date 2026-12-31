/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel.LinearPoints
public import QPainleve.LinearAlgebra.Dual.Kernel.Factorization
public import QPainleve.Algebra.Category.CommAlgCat.Kernel.Map
import QPainleve.LinearAlgebra.Dual.Lift

/-!
# Lifting scalar-compatible transformations of solution functors

A natural map between the solution functors is induced by a commuting
square of the original systems if and only if it respects multiplication
by scalars in every test algebra. The lift on variables is determined
modulo maps factoring through the equations.
-/

public section

open CategoryTheory Module TensorProduct TauCeti

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R] {M M' : Type v} {N N' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    [Module.Finite R M] [Projective R M] [Projective R N]
    [Module.Finite R M'] [Projective R M'] [Projective R N']
    (d : M →ₗ[R] N) (d' : M' →ₗ[R] N')
    (τ : d.kerBaseChangeFunctor.{max u v} ⟶ d'.kerBaseChangeFunctor)

private theorem exists_baseChange_apply_eq_of_smul
    (h : ∀ (S : CommAlgCat.{max u v} R) (s : S) (x : ker (d.baseChange S)),
      τ.app S (s • x) = s • (show ker (d'.baseChange S) from τ.app S x)) :
    ∃ a : M →ₗ[R] M', ∀ (S : CommAlgCat.{max u v} R) (x : ker (d.baseChange S)),
      (τ.app S x : ker (d'.baseChange S)).val = a.baseChange S x.val := by
  obtain ⟨g, hg, _⟩ := d.existsUnique_cokerDualMap_of_kerBaseChangeFunctor_smul d' τ h
  obtain ⟨a, ha⟩ := exists_comp_dualMap_eq_of_surjective (range d.dualMap).mkQ
    (range d.dualMap).mkQ_surjective
    (g ∘ₗ (range d'.dualMap).mkQ)
  refine ⟨a, fun S x ↦ ?_⟩
  apply tensorComponentEquiv.injective
  rw [tensorComponentEquiv_eq_flip_baseChange, tensorComponentEquiv_eq_flip_baseChange]
  ext φ
  rw [flip_apply, flip_apply, ← Module.Dual.baseChangeEvaluation_one_tmul,
    Module.Dual.baseChangeEvaluation_one_tmul_baseChange,
    ← d'.kerBaseChangeEquivLinearPoints_apply_mk S (τ.app S x),
    ← d.kerBaseChangeEquivLinearPoints_apply_mk S x, hg, comp_apply]
  exact congrArg (d.kerBaseChangeEquivLinearPoints S x) (LinearMap.congr_fun ha φ).symm

omit [Projective R N'] in
/-- The given transformation, with no change of its components, lifts to
a commuting square exactly when it commutes with the test-algebra scalars. -/
theorem exists_kerBaseChangeFunctorMap_eq_iff_smul :
    (∃ (a : M →ₗ[R] M') (b : N →ₗ[R] N') (h : b ∘ₗ d = d' ∘ₗ a),
      kerBaseChangeFunctorMap h = τ) ↔
      ∀ (S : CommAlgCat.{max u v} R) (s : S) (x : ker (d.baseChange S)),
        τ.app S (s • x) = s • (show ker (d'.baseChange S) from τ.app S x) := by
  constructor
  · rintro ⟨a, b, h, rfl⟩
    exact kerBaseChangeFunctorMap_app_smul h
  · intro h
    -- Forget the target equations to lift the map on variables.
    let z : M' →ₗ[R] M' := 0
    have hz : (0 : N' →ₗ[R] M') ∘ₗ d' = z ∘ₗ id := by simp [z]
    let i := kerBaseChangeFunctorMap.{max u v} hz
    obtain ⟨a, ha⟩ := d.exists_baseChange_apply_eq_of_smul z (τ ≫ i) (by
      intro S s x
      exact (congrArg (i.app S) (h S s x)).trans
        (kerBaseChangeFunctorMap_app_smul hz S s (τ.app S x)))
    have he (S : CommAlgCat.{max u v} R) (x : ker (d.baseChange S)) :
        (τ.app S x : ker (d'.baseChange S)).val = a.baseChange S x.val := by
      refine Eq.trans ?_ (ha S x)
      refine Eq.trans ?_ (coe_kerBaseChangeFunctorMap_app hz S (τ.app S x)).symm
      rw [baseChange_id, id_apply]
    obtain ⟨b, hb⟩ := (d.exists_comp_eq_iff_forall_ker_baseChange_le (d' ∘ₗ a)).mpr (by
      intro S _ _ x hx
      rw [mem_ker, baseChange_comp, comp_apply, ← he (CommAlgCat.of R S) ⟨x, hx⟩]
      exact mem_ker.mp (τ.app (CommAlgCat.of R S) ⟨x, hx⟩ : ker (d'.baseChange S)).property)
    exact ⟨a, b, hb, NatTrans.ext (funext fun S ↦
      ConcreteCategory.ext_apply fun x ↦ Subtype.ext
        ((coe_kerBaseChangeFunctorMap_app hb S x).trans (he S x).symm))⟩

omit [Module.Finite R M'] [Projective R M'] [Projective R N'] in
/-- Equality of square-induced transformations only depends on the
variable maps modulo those factoring through the equations. -/
theorem kerBaseChangeFunctorMap_eq_iff_exists_comp_eq_sub
    {a a' : M →ₗ[R] M'} {b b' : N →ₗ[R] N'}
    (h : b ∘ₗ d = d' ∘ₗ a) (h' : b' ∘ₗ d = d' ∘ₗ a') :
    kerBaseChangeFunctorMap.{max u v} h = kerBaseChangeFunctorMap h' ↔
      ∃ c : N →ₗ[R] M', c ∘ₗ d = a - a' := by
  rw [exists_comp_eq_sub_iff_forall_mem_ker_baseChange_apply_eq]
  constructor
  · intro e S _ _ x
    rw [← coe_kerBaseChangeFunctorMap_app h (CommAlgCat.of R S) x,
      ← coe_kerBaseChangeFunctorMap_app h' (CommAlgCat.of R S) x, e]
  · intro e
    refine NatTrans.ext (funext fun S ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_)
    exact (coe_kerBaseChangeFunctorMap_app h S x).trans
      ((e S x).trans (coe_kerBaseChangeFunctorMap_app h' S x).symm)

variable {a : M →ₗ[R] M'} {b : N →ₗ[R] N'} (h : b ∘ₗ d = d' ∘ₗ a)

omit [Module.Finite R M'] [Projective R M'] [Projective R N'] in
/-- The composite acts as the identity on solutions exactly when the
error on variables factors through the original equations. -/
theorem kerBaseChangeFunctorMap_comp_eq_id_iff
    {a' : M' →ₗ[R] M} {b' : N' →ₗ[R] N} (h' : b' ∘ₗ d' = d ∘ₗ a') :
    kerBaseChangeFunctorMap.{max u v} h ≫ kerBaseChangeFunctorMap h' = 𝟙 _ ↔
      ∃ c : N →ₗ[R] M, c ∘ₗ d = a' ∘ₗ a - id := by
  rw [kerBaseChangeFunctorMap_comp, ← kerBaseChangeFunctorMap_id,
    kerBaseChangeFunctorMap_eq_iff_exists_comp_eq_sub]

/-- A square is invertible on solution functors precisely when there is
a reverse square whose composites on variables are the identity modulo
the equations. No inverse on either space of equations is required. -/
theorem isIso_kerBaseChangeFunctorMap_iff :
    IsIso (kerBaseChangeFunctorMap.{max u v} h) ↔
      ∃ (a' : M' →ₗ[R] M) (b' : N' →ₗ[R] N), b' ∘ₗ d' = d ∘ₗ a' ∧
        (∃ c : N →ₗ[R] M, c ∘ₗ d = a' ∘ₗ a - id) ∧
        (∃ c' : N' →ₗ[R] M', c' ∘ₗ d' = a ∘ₗ a' - id) := by
  constructor
  · intro hi
    let i := asIso (kerBaseChangeFunctorMap.{max u v} h)
    have hsmul (S : CommAlgCat.{max u v} R) (s : S) (x : ker (d'.baseChange S)) :
        i.inv.app S (s • x) = s • (show ker (d.baseChange S) from i.inv.app S x) := by
      apply (i.app S).toEquiv.injective
      exact ((i.app S).toEquiv.apply_symm_apply (s • x)).trans
        ((congrArg (fun y : ker (d'.baseChange S) ↦ s • y)
          ((i.app S).toEquiv.apply_symm_apply x).symm).trans
            (kerBaseChangeFunctorMap_app_smul h S s (i.inv.app S x)).symm)
    obtain ⟨a', b', h', he⟩ :=
      (d'.exists_kerBaseChangeFunctorMap_eq_iff_smul d i.inv).mpr hsmul
    refine ⟨a', b', h', (d.kerBaseChangeFunctorMap_comp_eq_id_iff d' h h').mp ?_,
      (d'.kerBaseChangeFunctorMap_comp_eq_id_iff d h' h).mp ?_⟩
    · rw [he]
      exact i.hom_inv_id
    · rw [he]
      exact i.inv_hom_id
  · rintro ⟨a', b', h', hl, hr⟩
    exact ⟨kerBaseChangeFunctorMap h',
      (d.kerBaseChangeFunctorMap_comp_eq_id_iff d' h h').mpr hl,
      (d'.kerBaseChangeFunctorMap_comp_eq_id_iff d h' h).mpr hr⟩

end LinearMap
