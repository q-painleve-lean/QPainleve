/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-! # Extending a map on an affine open across an affine cover -/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {T : X.Opens} (hT : IsAffineOpen T)
    (M N : X.Modules) [M.IsQuasicoherent]

/-- Sections on an affine open give all morphisms between restrictions
to its affine chart, provided the source is quasi-coherent. -/
noncomputable def fromSpecHomEquiv :
    ((restrictFunctor hT.fromSpec).obj M ⟶ (restrictFunctor hT.fromSpec).obj N) ≃
      (Γ(M, T) →ₗ[Γ(X, T)] Γ(N, T)) :=
  let e := hT.restrictFromSpecCompModuleSpecΓFunctorIso
  (Equiv.ofBijective _ (moduleSpecΓFunctor_map_bijective _ _)).trans
    ((Iso.homCongr (e.app M) (e.app N)).trans ModuleCat.homEquiv)

variable {M N}

/-- The linear map on sections is given by the map on global
sections of the affine chart in the usual identifications. -/
theorem fromSpecHomEquiv_apply
    (g : (restrictFunctor hT.fromSpec).obj M ⟶ (restrictFunctor hT.fromSpec).obj N)
    (x : Γ(M, T)) :
    fromSpecHomEquiv hT M N g x =
      (N.fromSpecSectionsEquiv hT).symm (g.app ⊤ (M.fromSpecSectionsEquiv hT x)) := by
  change ((hT.restrictFromSpecCompModuleSpecΓFunctorIso.hom.app N).hom
    (moduleSpecΓFunctor.map g
      ((hT.restrictFromSpecCompModuleSpecΓFunctorIso.inv.app M).hom x))) = _
  rw [IsAffineOpen.restrictFromSpecCompModuleSpecΓFunctorIso_hom_app,
    IsAffineOpen.restrictFromSpecCompModuleSpecΓFunctorIso_inv_app]
  rfl

@[simp] theorem fromSpecHomEquiv_symm_app
    (f : Γ(M, T) →ₗ[Γ(X, T)] Γ(N, T)) (x : Γ(M, T)) :
    ((fromSpecHomEquiv hT M N).symm f).app ⊤ (M.fromSpecSectionsEquiv hT x) =
      N.fromSpecSectionsEquiv hT (f x) := by
  apply (N.fromSpecSectionsEquiv hT).symm_apply_eq.mp
  rw [← fromSpecHomEquiv_apply, Equiv.apply_symm_apply]

@[simp] theorem fromSpecHomEquiv_map (φ : M ⟶ N) :
    fromSpecHomEquiv hT M N ((restrictFunctor hT.fromSpec).map φ) = φ.appₗ T := by
  ext x
  rw [fromSpecHomEquiv_apply, Hom.fromSpecSectionsEquiv_naturality,
    LinearEquiv.symm_apply_apply, Hom.appₗ_apply]

private theorem injective_unit_app {U : X.Opens} (h : T ≤ U)
    (hi : Function.Injective (N.presheaf.map (homOfLE h).op)) :
    Function.Injective (((restrictAdjunction hT.fromSpec).unit.app N).app U) := by
  rw [restrictAdjunction_unit_app_app]
  have hw : hT.fromSpec ''ᵁ (hT.fromSpec ⁻¹ᵁ U) = T := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hT.opensRange_fromSpec, inf_eq_left.mpr h]
  exact (show ∀ {V : X.Opens} (hV : V ≤ U), V = T →
      Function.Injective (N.presheaf.map (homOfLE hV).op) from by
    rintro V hV rfl
    exact hi) _ hw

private theorem homEquiv_app_eq_unit_app {U : X.Opens} (h : T ≤ U)
    (g : (restrictFunctor hT.fromSpec).obj M ⟶ (restrictFunctor hT.fromSpec).obj N)
    (x : Γ(M, U)) (y : Γ(N, U))
    (hf : fromSpecHomEquiv hT M N g (M.presheaf.map (homOfLE h).op x) =
      N.presheaf.map (homOfLE h).op y) :
    (((restrictAdjunction hT.fromSpec).homEquiv M _ g).app U) x =
      ((restrictAdjunction hT.fromSpec).unit.app N).app U y := by
  rw [fromSpecHomEquiv_apply, LinearEquiv.symm_apply_eq] at hf
  rw [Adjunction.homEquiv_apply, Hom.comp_app, ConcreteCategory.comp_apply,
    pushforward_map_app, restrictAdjunction_unit_app_app, restrictAdjunction_unit_app_app]
  suffices ∀ (W : (Spec Γ(X, T)).Opens) (hw : hT.fromSpec ''ᵁ W ≤ U), W = ⊤ →
      g.app W (M.presheaf.map (homOfLE hw).op x) =
        N.presheaf.map (homOfLE hw).op y from
    this _ _ (hT.fromSpec.preimage_eq_top_of_opensRange_le (hT.opensRange_fromSpec.trans_le h))
  rintro _ hw rfl
  have he (P : X.Modules) (s : Γ(P, U)) :
      P.fromSpecSectionsEquiv hT (P.presheaf.map (homOfLE h).op s) =
        P.presheaf.map (homOfLE hw).op s := by
    rw [fromSpecSectionsEquiv_apply, ← ConcreteCategory.comp_apply (P.presheaf.map (homOfLE h).op),
      ← Functor.map_comp]
    rfl
  rw [he M, he N] at hf
  exact hf

/-- A common affine open contained in every member of an affine cover
defines an affine morphism from the spectrum of its sections. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.isAffineHom_fromSpec_of_iSup_eq_top
    (hT : IsAffineOpen T) {ι : Type*} {U : ι → X.Opens} (hu : ∀ i, IsAffineOpen (U i))
    (hc : ⨆ i, U i = ⊤) (hle : ∀ i, T ≤ U i) : IsAffineHom hT.fromSpec := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x ∈ ⨆ i, U i by rw [hc]; trivial)
  refine ⟨U i, hi, hu i, ?_⟩
  rw [hT.fromSpec.preimage_eq_top_of_opensRange_le (hT.opensRange_fromSpec.trans_le (hle i))]
  exact isAffineOpen_top _

variable [N.IsQuasicoherent] {ι : Type*} {U : ι → X.Opens}
  (hu : ∀ i, IsAffineOpen (U i)) (hc : ⨆ i, U i = ⊤)
  (ht : ∀ i, T ≤ U i)

include hT hu hc in
/-- A linear map over the common affine open extends uniquely iff it
preserves the images of sections over the covering affines. Only the
target needs injective restrictions to the common open. -/
theorem existsUnique_appₗ_eq_iff_mapsTo
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (ht i)).op))
    (f : Γ(M, T) →ₗ[Γ(X, T)] Γ(N, T)) :
    (∃! φ : M ⟶ N, φ.appₗ T = f) ↔
      ∀ i, Set.MapsTo f (Set.range (M.presheaf.map (homOfLE (ht i)).op))
        (Set.range (N.presheaf.map (homOfLE (ht i)).op)) := by
  constructor
  · rintro ⟨φ, rfl, -⟩ i _ ⟨x, rfl⟩
    rw [Hom.appₗ_apply]
    exact ⟨φ.app (U i) x, (φ.naturality_apply (homOfLE (ht i)) x).symm⟩
  intro hf
  let e := fromSpecHomEquiv hT M N
  let F := restrictFunctor hT.fromSpec
  let a := restrictAdjunction hT.fromSpec
  have := hT.isAffineHom_fromSpec_of_iSup_eq_top hu hc ht
  have := isQuasicoherent_pushforward (F.obj N) hT.fromSpec
  have := isQuasicoherent_kernel (M := N) (N := (pushforward hT.fromSpec).obj (F.obj N))
    (a.unit.app N)
  have : Mono (a.unit.app N) :=
    Hom.mono_of_forall_injective_app _ hu hc fun i ↦ injective_unit_app hT (ht i) (hn i)
  let g := a.homEquiv M (F.obj N) (e.symm f)
  have he (φ : M ⟶ N) : φ.appₗ T = f ↔ φ ≫ a.unit.app N = g := by
    rw [← fromSpecHomEquiv_map hT, ← Equiv.eq_symm_apply,
      ← (a.homEquiv M (F.obj N)).injective.eq_iff, Adjunction.homEquiv_apply]
    exact iff_of_eq (congrArg (· = g) (a.unit.naturality φ).symm)
  obtain ⟨φ, hφ⟩ := exists_comp_eq_of_forall_range_app_subset (a.unit.app N) g hu hc (by
    rintro i _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hf i (Set.mem_range_self x)
    refine ⟨y, (homEquiv_app_eq_unit_app hT (ht i) (e.symm f) x y ?_).symm⟩
    rw [e.apply_symm_apply, hy])
  exact ⟨φ, (he φ).mpr hφ, fun ψ hψ ↦ (cancel_mono (a.unit.app N)).mp
    (((he ψ).mp hψ).trans hφ.symm)⟩

include hT hu hc in
/-- If both modules embed into their sections on the common open,
an isomorphism amounts to bijections on all the chart images. -/
theorem existsUnique_iso_appₗ_eq_iff_bijOn
    (hm : ∀ i, Function.Injective (M.presheaf.map (homOfLE (ht i)).op))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (ht i)).op))
    (f : Γ(M, T) →ₗ[Γ(X, T)] Γ(N, T)) :
    (∃! φ : M ≅ N, φ.hom.appₗ T = f) ↔
      ∀ i, Set.BijOn f (Set.range (M.presheaf.map (homOfLE (ht i)).op))
        (Set.range (N.presheaf.map (homOfLE (ht i)).op)) := by
  constructor
  · rintro ⟨φ, rfl, -⟩ i
    have hb (W : X.Opens) := ConcreteCategory.bijective_of_isIso (φ.hom.app W)
    rw [Hom.coe_appₗ, ← Set.image_univ, ← Set.image_univ]
    exact Set.bijOn_image_image (fun x ↦ (φ.hom.naturality_apply (homOfLE (ht i)) x).symm)
      (hb (U i)).bijOn_univ (hb T).injective.injOn
  intro hf
  obtain ⟨φ, rfl, hφ⟩ := (existsUnique_appₗ_eq_iff_mapsTo hT hu hc ht hn f).mpr
    fun i ↦ (hf i).mapsTo
  have : IsIso φ := by
    refine φ.isIso_of_bijective_app hu hc fun i ↦ ?_
    have he (x : Γ(M, U i)) : φ.appₗ T (M.presheaf.map (homOfLE (ht i)).op x) =
        N.presheaf.map (homOfLE (ht i)).op (φ.app (U i) x) := by
      rw [Hom.appₗ_apply]
      exact φ.naturality_apply (homOfLE (ht i)) x
    constructor
    · intro x y heq
      apply hm i
      exact (hf i).injOn (Set.mem_range_self x) (Set.mem_range_self y)
        (by rw [he, he, heq])
    · intro y
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (hf i).surjOn (Set.mem_range_self y)
      exact ⟨x, hn i ((he x).symm.trans hx)⟩
  exact ⟨asIso φ, rfl, fun ψ hψ ↦ Iso.ext (hφ ψ.hom hψ)⟩

end AlgebraicGeometry.Scheme.Modules
