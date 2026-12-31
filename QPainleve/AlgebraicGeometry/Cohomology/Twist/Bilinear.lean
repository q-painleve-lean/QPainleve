/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.Twist.Naturality
public import QPainleve.Algebra.Category.CommAlgCat.Kernel.Bilinear

/-! # Bilinear actions on twisted cohomology in solution coordinates -/

public section

open CategoryTheory CategoryTheory.CommSq MonoidalCategory TensorProduct AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

universe u

namespace CategoryTheory.CommSq

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules} {P : Type u} {Q : Type*}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- With bijective comparison maps for both twisted modules, an isomorphism
acts bijectively on the extended cohomology groups. -/
theorem bijective_pullbackTwistedCohomologyMap_of_isIso
    {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
    {g : Y ⟶ X}
    (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    (L : X.Modules) (i : ℕ)
    (hM : Function.Bijective (cohomologyBaseChange H (M ⊗ L) i))
    (hN : Function.Bijective (cohomologyBaseChange H (N ⊗ L) i))
    (a : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N) [IsIso a] :
    Function.Bijective (pullbackTwistedCohomologyMap H L i hN a) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨pullbackTwistedCohomologyMap H L i hM (inv a), fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← LinearMap.comp_apply, ← pullbackTwistedCohomologyMap_comp, IsIso.hom_inv_id,
      pullbackTwistedCohomologyMap_id, LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← pullbackTwistedCohomologyMap_comp, IsIso.inv_hom_id,
      pullbackTwistedCohomologyMap_id, LinearMap.id_apply]

variable [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]

/-- A homogeneous family of morphisms on the solution functor acts on twisted
cohomology by a bilinear map on the original variables. It suffices to have
compatible transition squares between the chosen test schemes. -/
theorem exists_baseChange₂_eq_pullbackTwistedCohomologyMap
    (d : P →ₗ[R] Q) {Y : CommAlgCat.{u} R → Scheme.{u}}
    [∀ S, (Y S).Over (Spec (.of S))]
    {g : ∀ S, Y S ⟶ X}
    (H : ∀ S, CommSq (g S) (Y S ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    (L : X.Modules) (i : ℕ)
    [Module.Projective R (Cohomology (M ⊗ L) i)]
    [Module.Finite R (Cohomology (N ⊗ L) i)] [Module.Projective R (Cohomology (N ⊗ L) i)]
    (hN : ∀ S, Function.Bijective (cohomologyBaseChange (H S) (N ⊗ L) i))
    (e : ∀ S : CommAlgCat.{u} R, LinearMap.ker (d.baseChange S) →
      ((Scheme.Modules.pullback (g S)).obj M ⟶ (Scheme.Modules.pullback (g S)).obj N))
    (hn : ∀ {S T : CommAlgCat.{u} R} (φ : S ⟶ T), ∃ (f : Y T ⟶ Y S) (w : f ≫ g S = g T),
      CommSq f (Y T ↘ Spec (.of T)) (Y S ↘ Spec (.of S))
        (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)) ∧
      ∀ x, modulesPullHom (e S x) f (g T) (g T) w w = e T (d.kerBaseChangeFunctor.map φ x))
    (hs : ∀ (S : CommAlgCat.{u} R) (s : S) x, e S (s • x) = s • e S x) :
    ∃ b : P →ₗ[R] Cohomology (M ⊗ L) i →ₗ[R] Cohomology (N ⊗ L) i,
      ∀ (S : CommAlgCat.{u} R) (x : LinearMap.ker (d.baseChange S)), b.baseChange₂ S x.val =
        pullbackTwistedCohomologyMap (H S) L i (hN S) (e S x) := by
  refine d.exists_baseChange₂_eq_of_kerBaseChangeFunctor_smul
    (fun S x ↦ pullbackTwistedCohomologyMap (H S) L i (hN S) (e S x)) ?_ ?_
  · intro S T φ x v
    obtain ⟨f, w, W, hf⟩ := hn φ
    have h := pullbackTwistedCohomologyMap_modulesPullHom_rTensor (H S) φ.hom f W w (H T)
      L i (hN S) (hN T) (e S x) (1 ⊗ₜ[R] v)
    rw [hf, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h
    exact h
  · intro S s x
    rw [hs, LinearMap.map_smul]

end CategoryTheory.CommSq
