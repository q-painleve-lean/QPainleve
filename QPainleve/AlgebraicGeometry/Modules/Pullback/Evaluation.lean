/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Sites.Big.Module
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Local evaluations of tensors after pullback

Suppose linear maps from a module to sections on members of an open cover
are given. A tensor over a test algebra need not come from compatible
sections over the base. If its local evaluations glue on the test scheme,
their global section is unique and pulls back to the section of the
transported tensor.
-/

public noncomputable section

open CategoryTheory Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {ι : Type*} (U : ι → X.Opens) (M : X.Modules)
  {P : Type*} [AddCommMonoid P] [Module R P]
  (a : ∀ i, P →ₗ[R] ((sectionsBasePresheafFunctor R).obj M).obj (op (U i)))
  (S : Type u) [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
  (g : Y ⟶ X)

/-- The section `s` is obtained by evaluating `a` locally at the tensor `x`.
The maps `b` are determined by their values on the tensors `1 ⊗ p`. -/
def IsLocalEvaluation (x : S ⊗[R] P) (s : Γ((pullback g).obj M, ⊤)) : Prop :=
  ∀ i, ∃ b : S ⊗[R] P →ₗ[S]
      ((sectionsBasePresheafFunctor S).obj ((pullback g).obj M)).obj (op (g ⁻¹ᵁ U i)),
    (∀ p, b (1 ⊗ₜ[R] p) = g.pullbackSections M (U i) (a i p)) ∧
    b x = ((pullback g).obj M).presheaf.map (homOfLE le_top).op s

variable {U M a S g} {x : S ⊗[R] P} {s : Γ((pullback g).obj M, ⊤)}

/-- Local evaluation is characterized by the formulas on the opens `U i`. -/
theorem isLocalEvaluation_iff :
    IsLocalEvaluation U M a S g x s ↔
    ∀ i, ∃ b : S ⊗[R] P →ₗ[S]
        ((sectionsBasePresheafFunctor S).obj ((pullback g).obj M)).obj (op (g ⁻¹ᵁ U i)),
      (∀ p, b (1 ⊗ₜ[R] p) = g.pullbackSections M (U i) (a i p)) ∧
      b x = ((pullback g).obj M).presheaf.map (homOfLE le_top).op s := Iff.rfl

/-- On the chosen open, recover the linear extension of the pulled back
evaluation and its value at the given tensor. -/
theorem IsLocalEvaluation.exists_linearMap (hs : IsLocalEvaluation U M a S g x s) (i : ι) :
    ∃ b : S ⊗[R] P →ₗ[S]
        ((sectionsBasePresheafFunctor S).obj ((pullback g).obj M)).obj (op (g ⁻¹ᵁ U i)),
      (∀ p, b (1 ⊗ₜ[R] p) = g.pullbackSections M (U i) (a i p)) ∧
      b x = ((pullback g).obj M).presheaf.map (homOfLE le_top).op s :=
  isLocalEvaluation_iff.mp hs i

/-- Local evaluations on a cover determine at most one global section. -/
theorem IsLocalEvaluation.unique (hs : IsLocalEvaluation U M a S g x s)
    (hc : ⨆ i, g ⁻¹ᵁ U i = ⊤) {t : Γ((pullback g).obj M, ⊤)}
    (ht : IsLocalEvaluation U M a S g x t) : s = t := by
  let N := (pullback g).obj M
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Y)
    (fun i ↦ g ⁻¹ᵁ U i) ⊤ (fun _ ↦ homOfLE le_top) hc.ge s t fun i ↦ ?_
  obtain ⟨b, hb, h⟩ := hs.exists_linearMap i
  obtain ⟨c, hc, h'⟩ := ht.exists_linearMap i
  have he : b = c := LinearMap.ext_one_tmul fun p ↦ (hb p).trans (hc p).symm
  exact h.symm.trans ((DFunLike.congr_fun he x).trans h')

variable {T : Type u} [CommRing T] [Algebra R T] {Z : Scheme.{u}} [Z.Over (Spec (.of T))]
  {g' : Z ⟶ X} (φ : S →ₐ[R] T) (f : Z ⟶ Y) (w : f ≫ g = g')
  (H : CommSq f (Z ↘ Spec (.of T)) (Y ↘ Spec (.of S))
    (Spec.map (CommRingCat.ofHom φ.toRingHom)))

include H in
/-- Restricting along a morphism over a map of coefficient algebras
acts on local evaluations through the coefficient factor of the tensor. -/
theorem IsLocalEvaluation.bigSectionsRestrictLE_eq
    (hs : IsLocalEvaluation U M a S g x s) (hc : ⨆ i, g' ⁻¹ᵁ U i = ⊤)
    {t : Γ((pullback g').obj M, ⊤)}
    (ht : IsLocalEvaluation U M a T g' (φ.toLinearMap.rTensor P x) t) :
    bigSectionsRestrictLE M f w ⊤ ⊤ f.preimage_top.ge s = t := by
  let : Algebra S T := φ.toRingHom.toAlgebra
  refine IsLocalEvaluation.unique ?_ hc ht
  rw [isLocalEvaluation_iff]
  intro i
  obtain ⟨b, hb, hx⟩ := hs.exists_linearMap i
  obtain ⟨c, hc, -⟩ := ht.exists_linearMap i
  refine ⟨c, hc, ?_⟩
  symm
  have h : g' ⁻¹ᵁ U i ≤ f ⁻¹ᵁ (g ⁻¹ᵁ U i) := by rw [← w]; exact le_rfl
  let l := bigSectionsRestrictLESemilinear M f w _ _ h H
  let k : S ⊗[R] P →ₛₗ[algebraMap S T] T ⊗[R] P :=
    (LinearMap.id : P →ₗ[R] P).baseChangeₛₗ (τ := φ.toRingHom) φ.commutes
  have eq : l.comp b = c.comp k := by
    refine LinearMap.ext_one_tmul fun p ↦ ?_
    have hk : k (1 ⊗ₜ[R] p) = 1 ⊗ₜ[R] p := by
      dsimp only [k]
      rw [LinearMap.baseChangeₛₗ_tmul, map_one, LinearMap.id_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hk, hc]
    refine (congrArg l (hb p)).trans ?_
    refine (bigSectionsRestrictLESemilinear_apply M f w _ _ h H _).trans ?_
    have he := bigSectionsRestrictLE_pullbackSectionsLE M f w (U i) _ _ le_rfl h le_rfl (a i p)
    exact (congrArg (bigSectionsRestrictLE M f w _ _ h)
      (g.pullbackSectionsLE_self M (U i) (a i p)).symm).trans <|
        he.trans (g'.pullbackSectionsLE_self M (U i) (a i p))
  rw [presheaf_map_bigSectionsRestrictLE]
  refine Eq.trans (bigSectionsRestrictLE_map M f w (homOfLE le_top) _ h s).symm ?_
  exact (congrArg (bigSectionsRestrictLE M f w _ _ h) hx.symm).trans <|
    (bigSectionsRestrictLESemilinear_apply M f w _ _ h H _).symm.trans <|
      (DFunLike.congr_fun eq x).trans <|
        congrArg c (congrFun (LinearMap.coe_baseChangeₛₗ_id φ) x)

end AlgebraicGeometry.Scheme.Modules
