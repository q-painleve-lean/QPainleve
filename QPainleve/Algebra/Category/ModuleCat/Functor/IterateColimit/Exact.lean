/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Basic
public import QPainleve.Algebra.Colimit.Module.Iterate
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Exactness and invertibility for pointwise iterate colimits -/

public section

open CategoryTheory CategoryTheory.Limits Module.End Module.End.IterateColimit

universe u

namespace CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [Ring R]
    {F G : C ⥤ ModuleCat.{u} R} (τ : F ⟶ F) (σ : G ⟶ G)

section Exact

variable [Abelian C] [F.Additive] [F.PreservesHomology]

instance : τ.iterateColimit.PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S h
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact map_exact (τ.app S.X₁).hom (τ.app S.X₂).hom (τ.app S.X₃).hom
    (F.map S.f).hom (congrArg ModuleCat.Hom.hom (τ.naturality S.f))
    (F.map S.g).hom (congrArg ModuleCat.Hom.hom (τ.naturality S.g))
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (h.map F))

instance : PreservesFiniteLimits τ.iterateColimit :=
  τ.iterateColimit.preservesFiniteLimits_of_preservesHomology

instance : PreservesFiniteColimits τ.iterateColimit :=
  τ.iterateColimit.preservesFiniteColimits_of_preservesHomology

end Exact

@[simp↓] theorem isIso_iterateColimitι_zero_app_iff (X : C) :
    IsIso ((τ.iterateColimitι 0).app X) ↔ IsIso (τ.app X) := by
  rw [ConcreteCategory.isIso_iff_bijective, ConcreteCategory.isIso_iff_bijective,
    iterateColimitι_app, mk_zero]
  exact of_bijective_iff (τ.app X).hom

@[simp] theorem isIso_iterateColimitι_zero_iff :
    IsIso (τ.iterateColimitι 0) ↔ IsIso τ := by
  simp only [NatTrans.isIso_iff_isIso_app, isIso_iterateColimitι_zero_app_iff]

instance [IsIso τ] (n : ℕ) : IsIso (τ.iterateColimitι n) := by
  induction n with
  | zero => exact (isIso_iterateColimitι_zero_iff τ).mpr inferInstance
  | succ n ih =>
    rw [← isIso_comp_left_iff τ, comp_iterateColimitι_succ]
    exact ih

/-- The endomorphism inverted by the colimit acts by an isomorphism on it. -/
instance : IsIso (τ.mapIterateColimit τ τ rfl) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  rw [ConcreteCategory.isIso_iff_bijective]
  suffices ((τ.mapIterateColimit τ τ rfl).app X).hom =
      (linearEquiv (τ.app X).hom).toLinearMap by
    change Function.Bijective ((τ.mapIterateColimit τ τ rfl).app X).hom
    rw [this]
    exact (linearEquiv (τ.app X).hom).bijective
  apply LinearMap.ext
  intro z
  obtain ⟨n, x, rfl⟩ := exists_eq_mk (T := (τ.app X).hom) z
  rw [mapIterateColimit_app_mk]
  exact (linearEquiv_mk n x).symm

variable (f : F ⟶ G) (hf : f ≫ σ = τ ≫ f) (X : C)

/-- Inverting the endomorphisms kills precisely the elementwise torsion
in the kernel and cokernel. -/
theorem isIso_mapIterateColimit_app_iff :
    IsIso ((τ.mapIterateColimit σ f hf).app X) ↔
      (∀ x, (f.app X).hom x = 0 → ∃ k : ℕ, ((τ.app X).hom ^ k) x = 0) ∧
        ∀ y, ∃ k : ℕ, ((σ.app X).hom ^ k) y ∈ LinearMap.range (f.app X).hom := by
  rw [ConcreteCategory.isIso_iff_bijective, mapIterateColimit_app]
  exact map_bijective_iff_ker _ _ (f.app X).hom (congrArg ModuleCat.Hom.hom (congr_app hf X))

end CategoryTheory.NatTrans
