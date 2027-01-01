/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Pulling back maps on sections of affine opens

The map need only be given over the original affine open. Its pullback
is defined over any affine open above it. Only the source module needs
to be quasicoherent.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (p : Y ⟶ X) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ p ⁻¹ᵁ U)
    {M N P : X.Modules} [M.IsQuasicoherent]

local notation "B(" E ")" => Functor.obj (pullback p) E
local notation "j(" E ")" => pullbackSectionsLE p E U V h

/-- Extend a map of sections over an affine pair along the induced map of rings. -/
def pullbackSectionsHom :
    (Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) →ₛₗ[(p.appLE U V h).hom]
      (Γ(B(M), V) →ₗ[Γ(Y, V)] Γ(B(N), V)) := by
  letI := (p.appLE U V h).hom.toAlgebra
  letI := Module.compHom Γ(B(M), V) (p.appLE U V h).hom
  letI := Module.compHom Γ(B(N), V) (p.appLE U V h).hom
  letI := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ(B(M), V)
  letI := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ(B(N), V)
  let hbase := (p.isBaseChange_pullbackSectionsLE_appLE M hU hV h).linearMapLeftRightHom
    ((j(N)).toLinearMapOfCompHom fun _ _ ↦ rfl)
  exact
    { toFun := hbase
      map_add' := hbase.map_add
      map_smul' := fun r f ↦ by
        ext x
        exact DFunLike.congr_fun (hbase.map_smul r f) x }

local notation "bc" => pullbackSectionsHom p hU hV h

@[simp] theorem pullbackSectionsHom_apply
    (f : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) (x : Γ(M, U)) :
    bc f (j(M) x) = j(N) (f x) := by
  let := (p.appLE U V h).hom.toAlgebra
  let := Module.compHom Γ(B(M), V) (p.appLE U V h).hom
  let := Module.compHom Γ(B(N), V) (p.appLE U V h).hom
  have := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ(B(M), V)
  have := IsScalarTower.of_compHom Γ(X, U) Γ(Y, V) Γ(B(N), V)
  have e := IsBaseChange.linearMapLeftRightHom_comp_apply
    (p.isBaseChange_pullbackSectionsLE_appLE M hU hV h)
    ((j(N)).toLinearMapOfCompHom fun _ _ ↦ rfl) f x
  rw [LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_toLinearMapOfCompHom] at e
  exact e

/-- A pulled-back section map is uniquely determined by its values on
sections pulled back from `U`. -/
theorem eq_pullbackSectionsHom_iff
    (f : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) (g : Γ(B(M), V) →ₗ[Γ(Y, V)] Γ(B(N), V)) :
    g = bc f ↔ ∀ x, g (j(M) x) = j(N) (f x) :=
  ⟨fun hg x ↦ by rw [hg, pullbackSectionsHom_apply], fun hg ↦
    LinearMap.ext_on_range (p.span_range_pullbackSectionsLE M hU hV h) fun x ↦ by
      rw [hg, pullbackSectionsHom_apply]⟩

@[simp] theorem pullbackSectionsHom_id (M : X.Modules) [M.IsQuasicoherent] :
    bc (LinearMap.id (M := Γ(M, U))) = LinearMap.id := by
  apply LinearMap.ext_on_range (p.span_range_pullbackSectionsLE M hU hV h)
  simp

@[simp] theorem pullbackSectionsHom_comp [N.IsQuasicoherent]
    (g : Γ(N, U) →ₗ[Γ(X, U)] Γ(P, U)) (f : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) :
    bc (g.comp f) = (bc g).comp (bc f) := by
  apply LinearMap.ext_on_range (p.span_range_pullbackSectionsLE M hU hV h)
  simp

@[simp] theorem pullbackSectionsHom_appₗ (φ : M ⟶ N) :
    bc (φ.appₗ U) = ((pullback p).map φ).appₗ V := by
  apply LinearMap.ext_on_range (p.span_range_pullbackSectionsLE M hU hV h)
  simp [pullbackSectionsLE_naturality]

/-- Pull back an isomorphism of sections, retaining both directions. -/
def pullbackSectionsLinearEquiv [N.IsQuasicoherent] (e : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U)) :
    Γ(B(M), V) ≃ₗ[Γ(Y, V)] Γ(B(N), V) :=
  LinearEquiv.ofLinearMap (bc e.toLinearMap) (bc e.symm.toLinearMap)
    (by rw [← pullbackSectionsHom_comp, e.comp_symm, pullbackSectionsHom_id])
    (by rw [← pullbackSectionsHom_comp, e.symm_comp, pullbackSectionsHom_id])

section

variable [N.IsQuasicoherent] (e : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U))

@[simp] theorem pullbackSectionsLinearEquiv_toLinearMap :
    (p.pullbackSectionsLinearEquiv hU hV h e).toLinearMap = bc e.toLinearMap := by rfl

@[simp] theorem pullbackSectionsLinearEquiv_symm :
    (p.pullbackSectionsLinearEquiv hU hV h e).symm =
      p.pullbackSectionsLinearEquiv hU hV h e.symm := by
  rfl

@[simp] theorem pullbackSectionsLinearEquiv_apply (x : Γ(M, U)) :
    p.pullbackSectionsLinearEquiv hU hV h e (j(M) x) = j(N) (e x) :=
  p.pullbackSectionsHom_apply hU hV h e.toLinearMap x

end

/-- Pulling a section map back twice agrees with direct pullback via the
canonical comparison on sheaves, even when the intermediate open is
smaller than the inverse image. -/
theorem pullbackSectionsHom_pullbackCompIsoOfEq {Z : Scheme.{u}} (q : Z ⟶ Y)
    {r : Z ⟶ X} (w : q ≫ p = r) {W : Z.Opens} (hW : IsAffineOpen W)
    (k : W ≤ q ⁻¹ᵁ V) (l : W ≤ r ⁻¹ᵁ U)
    (f : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) :
    (q.pullbackSectionsHom hV hW k (bc f)).comp
      (((pullbackCompIsoOfEq w).inv.app M).appₗ W) =
    (((pullbackCompIsoOfEq w).inv.app N).appₗ W).comp
      (r.pullbackSectionsHom hU hW l f) := by
  have inv (E : X.Modules) (s : Γ(E, U)) :
      ((pullbackCompIsoOfEq w).inv.app E).app W (r.pullbackSectionsLE E U W l s) =
        q.pullbackSectionsLE _ V W k (j(E) s) := by
    rw [← pullbackCompIsoOfEq_hom_app_pullbackSectionsLE w E U V h W k s]
    exact ((pullbackCompIsoOfEq w).app E).modules_hom_inv_id_app_apply W _
  apply LinearMap.ext_on_range (r.span_range_pullbackSectionsLE M hU hW l)
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Hom.appₗ_apply, Hom.appₗ_apply,
    inv, pullbackSectionsHom_apply, pullbackSectionsHom_apply, pullbackSectionsHom_apply, inv]

end AlgebraicGeometry.Scheme.Hom
