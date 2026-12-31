/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-! # Gluing scalar actions on affine opens -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Proportionality of maps out of a quasi-coherent module restricts to
smaller affine opens, with the restricted coefficient. -/
theorem Hom.appₗ_eq_smul_of_le [M.IsQuasicoherent] {φ ψ : M ⟶ N} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) {r : Γ(X, U)}
    (hr : φ.appₗ U = r • ψ.appₗ U) :
    φ.appₗ V = X.presheaf.map (homOfLE h).op r • ψ.appₗ V := by
  let := Scheme.restrictionAlgebra h
  let := M.restrictionModule h
  have := M.isScalarTower_restriction h
  have hA := DFunLike.congr_fun (Scheme.algebraMap_restrictionAlgebra h)
  apply LinearMap.ext_on (M.isBaseChange_sectionsRestrictionLinearMap hU hV h hA).span_range_eq_top
  rintro _ ⟨x, rfl⟩
  rw [sectionsRestrictionLinearMap_apply, Hom.appₗ_apply, Hom.naturality_apply,
    ← Hom.appₗ_apply, hr, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    Hom.appₗ_apply, Hom.appₗ_apply, Hom.naturality_apply]

variable (hf : ∀ U : X.affineOpens, FaithfulSMul Γ(X, U.val) Γ(M, U.val))

include hf

/-- Faithfulness on affine sections detects equality of global scalars. -/
theorem injective_globalSectionsSmul_of_affine :
    Function.Injective M.globalSectionsSmul := by
  intro r s h
  apply X.eq_of_forall_affineOpens_map_eq
  intro U
  have := hf U
  apply FaithfulSMul.eq_of_smul_eq_smul (α := Γ(M, U.val))
  intro x
  have h₀ := congrArg (fun f : M ⟶ M ↦ f.app U.val x) h
  simp only [globalSectionsSmul_app_apply] at h₀
  exact h₀

/-- A scalar action on each affine open comes from a unique global function.
The local coefficients need not be given compatibly. -/
theorem Hom.existsUnique_globalSectionsSmul_of_affine [M.IsQuasicoherent] (φ : M ⟶ M)
    (h : ∀ U : X.affineOpens, φ.appₗ U.val ∈ Submodule.span Γ(X, U.val) {LinearMap.id}) :
    ∃! r : Γ(X, ⊤), φ = M.globalSectionsSmul r := by
  choose r hr using fun U ↦ Submodule.mem_span_singleton.mp (h U)
  have hc (U V : X.affineOpens) (j : V.val ≤ U.val) :
      X.presheaf.map (homOfLE j).op (r U) = r V := by
    have := hf V
    have eq := Hom.appₗ_eq_smul_of_le (φ := φ) (ψ := 𝟙 M) U.property V.property j (r := r U)
      (by rw [Hom.appₗ_id, hr U])
    rw [Hom.appₗ_id] at eq
    exact FaithfulSMul.eq_of_smul_eq_smul fun x : Γ(M, V.val) ↦
      LinearMap.congr_fun (eq.symm.trans (hr V).symm) x
  obtain ⟨t, ht, _⟩ := X.existsUnique_gluing_affineOpens r hc
  suffices he : φ = M.globalSectionsSmul t from
    ⟨t, he, fun s hs ↦ injective_globalSectionsSmul_of_affine hf (hs.symm.trans he)⟩
  refine hom_ext_of_isAffineOpen fun U hU ↦ ?_
  ext x
  rw [globalSectionsSmul_app_apply, ← Hom.appₗ_apply, ← hr ⟨U, hU⟩,
    LinearMap.smul_apply, LinearMap.id_apply, ← ht ⟨U, hU⟩]
  rfl

end AlgebraicGeometry.Scheme.Modules
