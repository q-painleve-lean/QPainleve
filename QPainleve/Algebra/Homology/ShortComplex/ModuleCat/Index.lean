/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import QPainleve.Algebra.Module.LinearMap.Gluing
import TauCeti.Algebra.Exact.Pi
import TauCeti.LinearAlgebra.Exact
import QPainleve.Algebra.Module.LinearMap.Index

/-!
# Gluing defects of subobjects and quotients

For a middle diagram with finite gluing defects, finiteness of the
obstructions on the left detects finiteness of sections on the right.
In this case the two outer indices add up to the middle index.
-/

public section

universe u

open LinearMap Function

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
