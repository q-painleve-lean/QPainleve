/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Pair
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Induced
import QPainleve.Algebra.Module.LinearMap.Index

/-! # The transverse diagonal index on a rational subspace

In the two charts the intersections of the filtration steps are the
extendible sections. Within either block one needs simultaneous
approximation on the chosen submodule. No simultaneous approximation
between the blocks is assumed.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction LinearMap
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

open FiniteLocallyFreeSheaf

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {R : Type u} [Field R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "N" => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf 𝒜 1) inferInstance : InvertibleSheaf (projectiveLine R))
local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine R) R)

variable {E : FiniteLocallyFreeSheaf (projectiveLine R)}
    (L : Submodule (projectiveLine R).functionField
      ((genericFiber (projectiveLine R)).obj E).obj)
    {U V : (projectiveLine R).Opens}
    [Nonempty (U ⊓ V : (projectiveLine R).Opens)] {W ι : Type*}
    [AddCommGroup W] [Module R W]
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (e : W ≃ₗ[R] Γ(E.obj, U ⊓ V)) {S : Submodule R W}
    (hS : ∀ w, w ∈ S ↔ E.sectionsToGenericFiber (U ⊓ V) (e w) ∈ L)
    (A : ι → Submodule R W) (p : ι → Prop)
    (hu : ∀ w : S, (∀ i, p i → w.val ∈ A i) ↔ e w.val ∈ LinearMap.range
      (sectionsRestrictionLinear E.obj (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hv : ∀ w : S, (∀ i, ¬p i → w.val ∈ A i) ↔ e w.val ∈ LinearMap.range
      (sectionsRestrictionLinear E.obj (homOfLE (inf_le_right : U ⊓ V ≤ V))))
    (su : Function.Surjective (LinearMap.pi fun i : Subtype p ↦ ((A i).comap S.subtype).mkQ))
    (sv : Function.Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ ((A i).comap S.subtype).mkQ))

include hUV hU hV hS hu hv su sv in
/-- Both defects are finite and the induced diagonal index equals the
degree of the saturation in the degree-one twist. The result also
applies to the zero subspace and to the whole generic fiber. -/
theorem finite_and_diagonalIndex_eq_degree :
    let a := LinearMap.pi fun i ↦ ((A i).comap S.subtype).mkQ
    Module.Finite R (ker a) ∧
    Module.Finite R ((∀ i, S ⧸ (A i).comap S.subtype) ⧸ LinearMap.range a) ∧
    Submodule.diagonalIndex A S =
      degree R (((N) ⊙ₗ E).saturatedSubbundle
        (LinearMap.range ((genericFiber (projectiveLine R)).map ((N) ⊴ₗ
          E.saturatedSubbundleι L hX)).hom.hom) hX) := by
  intro a
  obtain ⟨hb, hi⟩ := finite_iff_and_index_pi_of_partition p (fun i ↦ ((A i).comap S.subtype).mkQ)
  rw [← and_assoc, hb, Submodule.diagonalIndex_def, hi, and_assoc]
  refine finite_and_index_prod_eq_degree L hUV hU hV e hS ?_ ?_ su sv
  · intro w
    rw [← hu]
    simp [funext_iff]
  · intro w
    rw [← hv]
    simp [funext_iff]

end TauCeti.AlgebraicGeometry.projectiveLine
