/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Basic
public import QPainleve.Algebra.Colimit.Module.Iterate
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Exactness and invertibility for pointwise iterate colimits -/

public section

open CategoryTheory CategoryTheory.Limits Module.End Module.End.IterateColimit

universe u

namespace CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [Ring R]
    {F G : C ⥤ ModuleCat.{u} R} (τ : F ⟶ F) (σ : G ⟶ G)

section Exact

variable [Preadditive C] [F.Additive]

/-- Exactness of the image of a single complex passes to the iterate colimit. -/
theorem exact_map_iterateColimit (S : ShortComplex C) (h : (S.map F).Exact) :
    (S.map τ.iterateColimit).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
    ShortComplex.map_f, ShortComplex.map_g, iterateColimit_map, iterateColimit_map]
  exact map_exact (τ.app S.X₁).hom (τ.app S.X₂).hom (τ.app S.X₃).hom
    (F.map S.f).hom (congrArg ModuleCat.Hom.hom (τ.naturality S.f))
    (F.map S.g).hom (congrArg ModuleCat.Hom.hom (τ.naturality S.g))
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h)

end Exact

section Abelian

variable [Abelian C] [F.Additive]

instance [F.PreservesHomology] : τ.iterateColimit.PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun S h ↦ τ.exact_map_iterateColimit S (h.map F)

instance [PreservesFiniteLimits F] : PreservesFiniteLimits τ.iterateColimit := by
  refine τ.iterateColimit.preservesFiniteLimits_iff_forall_exact_map_and_mono.mpr fun S h ↦ ?_
  obtain ⟨he, hm⟩ := F.preservesFiniteLimits_iff_forall_exact_map_and_mono.mp inferInstance S h
  exact ⟨τ.exact_map_iterateColimit S he, τ.mono_iterateColimit_map S.f⟩

instance [PreservesFiniteColimits F] : PreservesFiniteColimits τ.iterateColimit := by
  refine τ.iterateColimit.preservesFiniteColimits_iff_forall_exact_map_and_epi.mpr fun S h ↦ ?_
  obtain ⟨he, hepi⟩ := F.preservesFiniteColimits_iff_forall_exact_map_and_epi.mp inferInstance S h
  exact ⟨τ.exact_map_iterateColimit S he, τ.epi_iterateColimit_map S.g⟩

end Abelian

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

variable (f : F ⟶ G) (hf : f ≫ σ = τ ≫ f) (X : C)

/-- Inverting the endomorphisms kills precisely the elementwise torsion
in the kernel and cokernel. -/
theorem isIso_mapIterateColimit_app_iff :
    IsIso ((τ.mapIterateColimit σ f hf).app X) ↔
      (∀ x, (f.app X).hom x = 0 → ∃ k : ℕ, ((τ.app X).hom ^ k) x = 0) ∧
        ∀ y, ∃ k : ℕ, ((σ.app X).hom ^ k) y ∈ LinearMap.range (f.app X).hom := by
  rw [ConcreteCategory.isIso_iff_bijective, mapIterateColimit_app]
  have h := congrArg ModuleCat.Hom.hom (congr_app hf X)
  exact and_congr (map_injective_iff_ker _ _ (f.app X).hom h)
    (map_surjective_iff _ _ (f.app X).hom h)

/-- A single application kills the kernel and takes every element into the range. -/
instance : IsIso (τ.mapIterateColimit τ τ rfl) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  rw [isIso_mapIterateColimit_app_iff]
  exact ⟨fun x hx ↦ ⟨1, by rwa [pow_one]⟩, fun y ↦ ⟨1, y, by rw [pow_one]⟩⟩

@[reassoc (attr := simp)] theorem iterateColimitι_inv_mapIterateColimit (n : ℕ) :
    τ.iterateColimitι n ≫ inv (τ.mapIterateColimit τ τ rfl) = τ.iterateColimitι (n + 1) := by
  rw [IsIso.comp_inv_eq, iterateColimitι_mapIterateColimit, comp_iterateColimitι_succ]

end CategoryTheory.NatTrans
