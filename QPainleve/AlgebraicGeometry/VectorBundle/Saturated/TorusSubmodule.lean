/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.Torus.Submodule
public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic

/-! # Recovering torus submodules by saturation on a normal curve -/

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace QPainleve.IntegralTorus.Operators

attribute [local instance] Scheme.Modules.sectionsBaseModule

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of K))]
    (E : FiniteLocallyFreeSheaf X) (j : Spec (.of K[T;T⁻¹]) ⟶ X)
    [IsOpenImmersion j] [Nonempty (j ''ᵁ ⊤)]
    (hj : j ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K K[T;T⁻¹])))
    {q : Kˣ} (p : Operators q (Module.End K Γ(E.obj, j ''ᵁ ⊤)))
    (hx : ∀ x, j.chartRingEquiv (T 1) • x = p.X.val x)
    (hq : ¬ IsOfFinOrder q) {τ : X.functionField →+* X.functionField}
    {G : ((genericFiber X).obj E).obj →ₛₗ[τ] ((genericFiber X).obj E).obj}
    (he : Function.Semiconj (E.sectionsToGenericFiber (j ''ᵁ ⊤)) p.F.val G)
    (S : {S : Submodule K Γ(E.obj, j ''ᵁ ⊤) // ∀ a, Set.MapsTo (p.lift a) S S})
    [IsLocallyNoetherian X] [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1)

/-- Sections of the saturated subbundle are exactly the original torus
submodule, including uniqueness of the lifts. -/
theorem bijOn_saturatedSubbundleι_genericFiberOrderIso :
    Set.BijOn ((E.saturatedSubbundleι (p.genericFiberOrderIso E j hj hx hq he S).val hX).hom.app
      (j ''ᵁ ⊤)) Set.univ S.val := by
  let L := (p.genericFiberOrderIso E j hj hx hq he S).val
  have hm (x : Γ(E.obj, j ''ᵁ ⊤)) :
      (∃ t, (E.saturatedSubbundleι L hX).hom.app (j ''ᵁ ⊤) t = x) ↔ x ∈ S.val :=
    (E.exists_saturatedSubbundleι_app_eq_iff L hX).trans
      (p.sectionsToGenericFiber_mem_genericFiberOrderIso_iff E j hj hx hq he S x)
  have him : (E.saturatedSubbundleι L hX).hom.app (j ''ᵁ ⊤) '' Set.univ = S.val := by
    rw [Set.image_univ]
    exact Set.ext hm
  rw [← him]
  exact ((E.saturatedSubbundleι L hX).hom.app_injective_of_mono _).bijOn_image

/-- Stability tests are exactly the saturated subbundles obtained this way
whose ranks are strictly between zero and the rank of the ambient bundle. -/
theorem rank_saturatedSubbundle_genericFiberOrderIso_iff (x : X) :
    let V := E.saturatedSubbundle (p.genericFiberOrderIso E j hj hx hq he S).val hX
    (0 < V.rank x ∧ V.rank x < E.rank x) ↔ S.val ≠ ⊥ ∧ S.val ≠ ⊤ := by
  dsimp only
  rw [rank_saturatedSubbundle, E.rank.apply_eq_of_preconnectedSpace x (genericPoint X),
    ← finrank_genericFiber, genericFiberOrderIso_finrank_iff]

end QPainleve.IntegralTorus.Operators
