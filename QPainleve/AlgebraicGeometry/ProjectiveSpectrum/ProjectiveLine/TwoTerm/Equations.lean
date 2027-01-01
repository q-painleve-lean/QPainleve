/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Bilinear
public import QPainleve.AlgebraicGeometry.VectorBundle.InternalHom.Presentation
import QPainleve.Algebra.Category.CommAlgCat.Kernel.Map
import QPainleve.LinearAlgebra.TensorProduct.Kernel.Prod
import QPainleve.RingTheory.TensorProduct.CentralBaseChange.FiniteEquations

/-! # Uniform equations for vanishing on a system of bundle maps -/

public section

open CategoryTheory TensorProduct AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {E F : FiniteLocallyFreeSheaf (projectiveLine R)}
    {P : Type u} {Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]

local notation "G(" S ")" => pullback (baseChangeProjection R S)

/-- Vanishing of a homogeneous family of bundle maps compatible with scalar
extension is tested on all solutions by finitely many linear equations on the
original variables. The equations work over non-flat test algebras as well. -/
theorem exists_baseChange_apply_eq_zero_iff_of_modulesPullHom
    (d : P →ₗ[R] Q)
    (e : ∀ (S : Type u) [CommRing S] [Algebra R S],
      LinearMap.ker (d.baseChange S) → ((G(S)).obj E.obj ⟶ (G(S)).obj F.obj))
    (hn : ∀ (S T : Type u) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
      [Algebra S T] [IsScalarTower R S T] (x : LinearMap.ker (d.baseChange S))
      (y : LinearMap.ker (d.baseChange T)),
      y.val = (IsScalarTower.toAlgHom R S T).toLinearMap.rTensor P x.val →
      let w := baseChangeProjection_comp_baseChangeProjection R S T
      modulesPullHom (e S x) (baseChangeProjection S T) (baseChangeProjection R T)
        (baseChangeProjection R T) w w = e T y)
    (hs : ∀ (S : Type u) [CommRing S] [Algebra R S] (s : S) x, e S (s • x) = s • e S x) :
    ∃ (m : ℕ) (a : P →ₗ[R] Fin m → R),
      ∀ (S : Type u) [CommRing S] [Algebra R S] (x : LinearMap.ker (d.baseChange S)),
        a.baseChange S x.val = 0 ↔ e S x = 0 := by
  obtain ⟨_, _, _, _, _, b, hb⟩ :=
    (eventually_exists_baseChange₂_eq_pullbackTwistedCohomologyMap
      (E := E) (F := F) d e hn hs).exists
  obtain ⟨m, a, ha⟩ := b.exists_baseChange_apply_eq_zero_iff_of_semilinear
    (σ := AlgHom.id R R) (fun p r v ↦ map_smul (b p) r v)
  refine ⟨m, a, fun S _ _ x ↦ ?_⟩
  obtain ⟨_, hinj, h⟩ := hb S
  rw [ha, (h x).1, map_eq_zero_iff _ hinj]

variable {N : (projectiveLine R).Modules} {ι : Type*} {U : ι → (projectiveLine R).Opens}
    {d : P →ₗ[R] Q} {B C : FiniteLocallyFreeSheaf (projectiveLine R)}

/-- Add a homogeneous condition on bundle morphisms to a presentation of Hom.
The enlarged kernel maps linearly and injectively onto precisely the morphisms
satisfying the condition, compatibly with further base change. -/
theorem exists_range_ker_prod_eq_of_presentsPullbackHom
    (h : PresentsPullbackHom U E N d) (hc : ⨆ i, U i = ⊤)
    (D : ∀ (S : Type u) [CommRing S] [Algebra R S],
      ((G(S)).obj E.obj ⟶ (G(S)).obj N) → ((G(S)).obj B.obj ⟶ (G(S)).obj C.obj))
    (hn : ∀ (S T : Type u) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
      [Algebra S T] [IsScalarTower R S T] (f : ((G(S)).obj E.obj ⟶ (G(S)).obj N)),
      let p := baseChangeProjection R T
      let g := baseChangeProjection S T
      let w := baseChangeProjection_comp_baseChangeProjection R S T
      modulesPullHom (D S f) g p p w w = D T (modulesPullHom f g p p w w))
    (hs : ∀ (S : Type u) [CommRing S] [Algebra R S] (s : S) f, D S (s • f) = s • D S f) :
    ∃ (m : ℕ) (a : P →ₗ[R] Fin m → R)
      (e : ∀ (S : Type u) [CommRing S] [Algebra R S],
        LinearMap.ker ((d.prod a).baseChange S) →ₗ[S] ((G(S)).obj E.obj ⟶ (G(S)).obj N)),
      (∀ (S : Type u) [CommRing S] [Algebra R S], Function.Injective (e S)) ∧
      (∀ (S : Type u) [CommRing S] [Algebra R S],
        Set.range (e S) = {f | D S f = 0}) ∧
      ∀ (S T : Type u) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
        [Algebra S T] [IsScalarTower R S T] (x : LinearMap.ker ((d.prod a).baseChange S))
        (y : LinearMap.ker ((d.prod a).baseChange T)),
        y.val = (IsScalarTower.toAlgHom R S T).toLinearMap.rTensor P x.val →
        let w := baseChangeProjection_comp_baseChangeProjection R S T
        modulesPullHom (e S x) (baseChangeProjection S T) (baseChangeProjection R T)
          (baseChangeProjection R T) w w = e T y := by
  obtain ⟨_, e, -, he⟩ := h.exists_linearEquiv_modulesPullHom hc
    (fun S _ _ ↦ projectiveLine S) (fun S _ _ ↦ baseChangeProjection R S)
    (fun S _ _ ↦ isPullback_baseChangeProjection R S)
  obtain ⟨m, a, ha⟩ := exists_baseChange_apply_eq_zero_iff_of_modulesPullHom
    (E := B) (F := C) d (fun S _ _ x ↦ D S (e S x)) (by
      intro S T _ _ _ _ _ _ x y hxy
      refine (hn S T _).trans (congrArg (D T) ?_)
      exact he (IsScalarTower.toAlgHom R S T) _ _ (isPullback_baseChangeProjection S T).toCommSq
        x y hxy) (by
      intro S _ _ s x
      rw [LinearEquiv.map_smul, hs])
  have hk (S : Type u) [CommRing S] [Algebra R S] :
      LinearMap.ker ((d.prod a).baseChange S) ≤ LinearMap.ker (d.baseChange S) :=
    fun z hz ↦ ((d.prod_baseChange_apply_eq_zero_iff a S z).mp hz).1
  refine ⟨m, a, fun S _ _ ↦ (e S).toLinearMap.comp (Submodule.inclusion (hk S)),
    fun S _ _ ↦ (e S).injective.comp (Submodule.inclusion_injective _), ?_, ?_⟩
  · intro S _ _
    let A := CommAlgCat.of R S
    have hι : ⇑(Submodule.inclusion (hk S)) = ⇑((d.kerBaseChangeFunctorProdι a).app A) :=
      funext fun x ↦ Subtype.ext (d.coe_kerBaseChangeFunctorProdι_app a A x).symm
    ext f
    obtain ⟨x, rfl⟩ := (e S).surjective f
    change e S x ∈ Set.range (e S ∘ Submodule.inclusion (hk S)) ↔ D S (e S x) = 0
    rw [Set.range_comp, (e S).injective.mem_set_image, hι]
    exact (d.mem_range_kerBaseChangeFunctorProdι_app a A x).trans (ha S x)
  · intro S T _ _ _ _ _ _ x y hxy
    exact he (IsScalarTower.toAlgHom R S T) _ _ (isPullback_baseChangeProjection S T).toCommSq
      (Submodule.inclusion (hk S) x) (Submodule.inclusion (hk T) y) hxy

end TauCeti.AlgebraicGeometry.projectiveLine
