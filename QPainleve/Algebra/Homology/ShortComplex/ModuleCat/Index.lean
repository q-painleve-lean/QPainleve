/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import QPainleve.Algebra.Module.LinearMap.Gluing
import TauCeti.Algebra.Exact.Pi
import TauCeti.Algebra.Module.SnakeLemma

/-!
# Gluing defects of subobjects and quotients

For a middle diagram with finite gluing defects, finiteness of the
obstructions on the left detects finiteness of sections on the right.
In this case the two outer indices add up to the middle index.
-/

public section

universe u

open LinearMap Function

/-- For a map of short exact sequences with finite-dimensional middle kernel and
cokernel, the left kernel and right cokernel are finite-dimensional. The other
two defects are finite-dimensional together, in which case the indices add. -/
private theorem finiteDimensional_and_index_of_exact {K : Type*} [Field K]
    {U V D L M N : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup D]
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module K U] [Module K V] [Module K D] [Module K L] [Module K M] [Module K N]
    {f₁ : U →ₗ[K] V} {f₂ : V →ₗ[K] D} {g₁ : L →ₗ[K] M} {g₂ : M →ₗ[K] N}
    {i₁ : U →ₗ[K] L} {i₂ : V →ₗ[K] M} {i₃ : D →ₗ[K] N}
    [FiniteDimensional K (ker i₂)] [FiniteDimensional K (M ⧸ range i₂)]
    (hf : Function.Exact f₁ f₂) (hg : Function.Exact g₁ g₂)
    (hf₁ : Function.Injective f₁) (hf₂ : Surjective f₂)
    (hg₁ : Function.Injective g₁) (hg₂ : Surjective g₂)
    (h₁ : g₁ ∘ₗ i₁ = i₂ ∘ₗ f₁) (h₂ : g₂ ∘ₗ i₂ = i₃ ∘ₗ f₂) :
    FiniteDimensional K (ker i₁) ∧ FiniteDimensional K (N ⧸ range i₃) ∧
    (FiniteDimensional K (L ⧸ range i₁) ↔ FiniteDimensional K (ker i₃)) ∧
    (FiniteDimensional K (L ⧸ range i₁) → i₂.index = i₁.index + i₃.index) := by
  have ha := finiteDimensional_ker₁_of_finiteDimensional_ker₂ hf₁ h₁
  have hb := finiteDimensional_coker₃_of_finiteDimensional_coker₂ hg₂ h₂
  have hc : FiniteDimensional K (L ⧸ range i₁) ↔ FiniteDimensional K (ker i₃) :=
    ⟨fun _ ↦ finiteDimensional_ker₃_of_finiteDimensional_ker₂_coker₁ hf hg hf₂ hg₁ h₁ h₂,
      fun _ ↦ finiteDimensional_coker₁_of_finiteDimensional_ker₃_coker₂ hf hg hf₂ hg₁ h₁ h₂⟩
  refine ⟨ha, hb, hc, fun h ↦ ?_⟩
  have := hc.mp h
  exact index_eq_add_of_exact hf hg hf₁ hf₂ hg₁ hg₂ h₁ h₂

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] {K : Type*} [Field K]
    {W : C ⥤ ModuleCat.{u} K} [W.PreservesZeroMorphisms]

section

variable {M : C ⥤ ModuleCat.{u} K} [M.PreservesZeroMorphisms]
    (S : ShortComplex C) (p : M ⟶ W)

/-- For an edge in a short exact sequence after evaluation, finite
middle defects and a finite quotient kernel give finite defects
on both sides and additivity of the edge index. -/
theorem finiteDimensional_and_index_app_of_finiteDimensional_ker
    (hw : (S.map W).ShortExact) (hm : (S.map M).ShortExact)
    (hk : FiniteDimensional K (ker (p.app S.X₂).hom))
    (hc : FiniteDimensional K (W.obj S.X₂ ⧸ range (p.app S.X₂).hom))
    (hi : FiniteDimensional K (ker (p.app S.X₃).hom)) :
    FiniteDimensional K (ker (p.app S.X₁).hom) ∧
    FiniteDimensional K (W.obj S.X₁ ⧸ range (p.app S.X₁).hom) ∧
    FiniteDimensional K (W.obj S.X₃ ⧸ range (p.app S.X₃).hom) ∧
    (p.app S.X₂).hom.index = (p.app S.X₁).hom.index + (p.app S.X₃).hom.index := by
  obtain ⟨hl, hr, hf, ha⟩ := finiteDimensional_and_index_of_exact
    (i₁ := (p.app S.X₁).hom)
    (i₂ := (p.app S.X₂).hom) (i₃ := (p.app S.X₃).hom)
    (f₁ := (M.map S.f).hom) (f₂ := (M.map S.g).hom)
    (g₁ := (W.map S.f).hom) (g₂ := (W.map S.g).hom)
    ((ShortExact.moduleCat_exact_iff_function_exact _).mp hm.exact)
    ((ShortExact.moduleCat_exact_iff_function_exact _).mp hw.exact)
    hm.moduleCat_injective_f hm.moduleCat_surjective_g
    hw.moduleCat_injective_f hw.moduleCat_surjective_g
    (congrArg ModuleCat.Hom.hom (p.naturality S.f).symm)
    (congrArg ModuleCat.Hom.hom (p.naturality S.g).symm)
  have h := hf.mpr hi
  exact ⟨hl, h, hr, ha h⟩

end

variable {ι : Type*} {M : ι → C ⥤ ModuleCat.{u} K} [∀ i, (M i).PreservesZeroMorphisms]
    (p : ∀ i, M i ⟶ W) (S : ShortComplex C)

local notation "G₁" => gluingDifference fun i ↦ ModuleCat.Hom.hom (NatTrans.app (p i) S.X₁)
local notation "G₂" => gluingDifference fun i ↦ ModuleCat.Hom.hom (NatTrans.app (p i) S.X₂)
local notation "G₃" => gluingDifference fun i ↦ ModuleCat.Hom.hom (NatTrans.app (p i) S.X₃)

/-- For a short exact sequence after evaluation, the left gluing kernel
and right gluing cokernel inherit finiteness from the middle. The remaining
defects are finite simultaneously, in which case the indices add. -/
theorem finiteDimensional_and_index_gluingDifference_of_shortExact
    (hw : (S.map W).ShortExact) (hm : ∀ i, (S.map (M i)).ShortExact)
    (hk : FiniteDimensional K (ker G₂)) (hc : FiniteDimensional K ((ι → W.obj S.X₂) ⧸ range G₂)) :
    FiniteDimensional K (ker G₁) ∧ FiniteDimensional K ((ι → W.obj S.X₃) ⧸ range G₃) ∧
    (FiniteDimensional K ((ι → W.obj S.X₁) ⧸ range G₁) ↔ FiniteDimensional K (ker G₃)) ∧
    (FiniteDimensional K ((ι → W.obj S.X₁) ⧸ range G₁) →
      (G₂).index = (G₁).index + (G₃).index) := by
  have he : Function.Exact (W.map S.f).hom (W.map S.g).hom :=
    (ShortExact.moduleCat_exact_iff_function_exact _).mp hw.exact
  have hi : ∀ i, Function.Exact ((M i).map S.f).hom ((M i).map S.g).hom :=
    fun i ↦ (ShortExact.moduleCat_exact_iff_function_exact _).mp (hm i).exact
  exact finiteDimensional_and_index_of_exact
    (f₁ := (W.map S.f).hom.prodMap (piMap fun i ↦ ((M i).map S.f).hom))
    (f₂ := (W.map S.g).hom.prodMap (piMap fun i ↦ ((M i).map S.g).hom))
    (g₁ := piMap fun _ : ι ↦ (W.map S.f).hom)
    (g₂ := piMap fun _ : ι ↦ (W.map S.g).hom)
    (he.prodMap (exact_piMap_iff.mpr hi)) (exact_piMap_iff.mpr fun _ ↦ he)
    (hw.moduleCat_injective_f.prodMap (Function.Injective.piMap fun i ↦
      (hm i).moduleCat_injective_f))
    (hw.moduleCat_surjective_g.prodMap (Function.Surjective.piMap fun i ↦
      (hm i).moduleCat_surjective_g))
    (Function.Injective.piMap fun _ ↦ hw.moduleCat_injective_f)
    (Function.Surjective.piMap fun _ ↦ hw.moduleCat_surjective_g)
    (gluingDifference_comp_prodMap fun i ↦
      congrArg ModuleCat.Hom.hom ((p i).naturality S.f).symm).symm
    (gluingDifference_comp_prodMap fun i ↦
      congrArg ModuleCat.Hom.hom ((p i).naturality S.g).symm).symm

end CategoryTheory.ShortComplex
