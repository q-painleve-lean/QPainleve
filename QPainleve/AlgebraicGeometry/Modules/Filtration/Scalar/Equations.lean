/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Faithful
public import QPainleve.RingTheory.LocalProperties.Fiber.Action
import QPainleve.AlgebraicGeometry.Modules.Scalar.Affine
import TauCeti.CategoryTheory.Monoidal.Mod.Basic

/-! # Scalar automorphisms of labelled modules from affine equations

The equations only have to account for the actions of automorphisms.
They may have other solutions and may be chosen separately on each affine
open. Applying the scalar criterion to an automorphism and its inverse
gives a unit without any finite generation hypothesis on the ambient sheaf.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {A : X.Modules} [MonObj A] {I G : Type*}
    (P : ObjectProperty (Mod.Labelled I G A)) (V : P.FullSubcategory)

local notation "M" => V.obj.W.X
local notation "F" => P.ι ⋙ Mod.Labelled.forget ⋙ Mod.forget A
local notation "φ" a:arg => CategoryTheory.Functor.map (F) (Iso.hom (Aut.asIso a))

/-- Faithfulness on affine sections makes the global unit action faithful. -/
theorem injective_labelledScalars_of_affine
    (hf : ∀ U : X.affineOpens, FaithfulSMul Γ(X, U.val) Γ(M, U.val)) :
    Function.Injective (labelledScalars P V) := by
  intro u v h
  apply Units.ext
  apply injective_globalSectionsSmul_of_affine hf
  rw [← labelledScalars_hom P V u, ← labelledScalars_hom P V v, h]

/-- If every automorphism acts by a scalar on each affine open, the
automorphism group is exactly the group of global units. -/
theorem bijective_labelledScalars_of_affine [(M).IsQuasicoherent]
    (hf : ∀ U : X.affineOpens, FaithfulSMul Γ(X, U.val) Γ(M, U.val))
    (h : ∀ (a : Aut V) (U : X.affineOpens),
      (φ a).appₗ U.val ∈ Submodule.span Γ(X, U.val) {LinearMap.id}) :
    Function.Bijective (labelledScalars P V) := by
  refine ⟨injective_labelledScalars_of_affine P V hf, fun a ↦ ?_⟩
  obtain ⟨r, hr, _⟩ := Hom.existsUnique_globalSectionsSmul_of_affine hf (φ a) (h a)
  obtain ⟨s, hs, _⟩ := Hom.existsUnique_globalSectionsSmul_of_affine hf (φ (a⁻¹)) (h a⁻¹)
  have hrs : r * s = 1 := by
    apply injective_globalSectionsSmul_of_affine hf
    rw [globalSectionsSmul_mul, globalSectionsSmul_one, ← hr, ← hs, Aut.inv_asIso]
    exact ((F).mapIso a.asIso).inv_hom_id
  let u := Units.mkOfMulEqOne r s hrs
  refine ⟨u, (F).mapAut_injective V (Aut.ext (Iso.ext ?_))⟩
  change (labelledScalars P V u).asIso.hom.hom.iso.hom.hom = φ a
  rw [labelledScalars_hom]
  exact hr.symm

local notation "K" J:arg => AlgebraicClosure (Ideal.ResidueField J)

/-- On every affine open, a linear system with finitely generated source
and flat target accounts for the actions of automorphisms. On each closed
geometric fibre its solution space has dimension at most one. -/
structure HasGeometricAutomorphismBound : Prop where
  /-- A solution system controlling all vertical automorphisms on the given affine open. -/
  exists_equations :
    ∀ U : X.affineOpens, ∃ (E N : ModuleCat.{u} Γ(X, U.val))
      (d : E →ₗ[Γ(X, U.val)] N) (b : E →ₗ[Γ(X, U.val)] Module.End Γ(X, U.val) Γ(M, U.val)),
      Module.Finite Γ(X, U.val) E ∧ Module.Flat Γ(X, U.val) N ∧
      (∀ (J : Ideal Γ(X, U.val)) [J.IsMaximal],
        Module.finrank (K J) (LinearMap.ker (d.baseChange (K J))) ≤ 1) ∧
      ∀ a : Aut V, (φ a).appₗ U.val ∈ (LinearMap.ker d).map b

variable {P V}

/-- A fibrewise bound on affine equations suffices for scalarity when
scalars act faithfully on affine sections and their closed fibres. -/
theorem HasGeometricAutomorphismBound.bijective_labelledScalars [(M).IsQuasicoherent]
    (h : HasGeometricAutomorphismBound P V)
    (hf : ∀ U : X.affineOpens, FaithfulSMul Γ(X, U.val) Γ(M, U.val))
    (hw : ∀ (U : X.affineOpens) (J : Ideal Γ(X, U.val)) [J.IsMaximal],
      FaithfulSMul J.ResidueField (J.ResidueField ⊗[Γ(X, U.val)] Γ(M, U.val))) :
    Function.Bijective (labelledScalars P V) := by
  refine bijective_labelledScalars_of_affine P V hf fun a U ↦ ?_
  obtain ⟨E, N, d, b, _, _, hd, hb⟩ := h.exists_equations U
  have he : LinearMap.id ∈ (LinearMap.ker d).map b := by
    rw [← Hom.appₗ_id M U.val]
    exact hb 1
  have ha := hb a
  rw [LinearMap.map_ker_eq_span_id hd (hw U) he] at ha
  exact ha

/-- For an ambient filtration of positive local diagonal index, faithfulness
follows from the index on the affine opens and on their residue fields. -/
theorem HasGeometricAutomorphismBound.bijective_labelledScalars_of_localIndex
    [(M).IsQuasicoherent] (h : HasGeometricAutomorphismBound P V)
    {J : Type*} [Fintype J] {L : J → ℤ → Subobject M} {d : J → ℕ} {e : ℤ}
    (hi : Filtration.HasLocalDiagonalIndex L d e) (he : 0 < e) :
    Function.Bijective (labelledScalars P V) :=
  h.bijective_labelledScalars
    (fun U ↦ hi.faithfulSMul_sections he U.property)
    (fun U p _ ↦ hi.faithfulSMul_baseChange_sections he U.property p.ResidueField)

end AlgebraicGeometry.Scheme.Modules
