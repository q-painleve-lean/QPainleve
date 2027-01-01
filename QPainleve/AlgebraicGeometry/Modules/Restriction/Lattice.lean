/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.Gluing
import QPainleve.AlgebraicGeometry.Modules.Restriction.AffineCover
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward.Basic

/-! # Modules specified by lattices on a common affine open -/

public section

open CategoryTheory Function

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {T : X.Opens} {H : Type u} [AddCommGroup H] [Module Γ(X, T) H]

private theorem exists_chart_submodule {M : X.Modules} (e : Γ(M, T) ≃ₗ[Γ(X, T)] H)
    {V : X.Opens} (h : T ≤ V) (hb : Bijective (M.presheaf.map (homOfLE h).op))
    (L : ModuleCat.{u} Γ(X, V)) (f : L →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] H)
    (hi : Injective f) (hs : Submodule.span Γ(X, T) (Set.range f) = ⊤) :
    ∃ (S : Submodule Γ(X, V) Γ(M, V)) (a : L ≃ₗ[Γ(X, V)] S),
      (∀ y, e (M.presheaf.map (homOfLE h).op (a y).val) = f y) ∧
        Submodule.span Γ(X, T) (M.presheaf.map (homOfLE h).op '' S) = ⊤ := by
  let r := M.presheaf.map (homOfLE h).op
  let := M.restrictionModule h
  let := Scheme.restrictionAlgebra h
  have := M.isScalarTower_restriction h
  let a := M.sectionsRestrictionLinearMap h (fun _ ↦ rfl)
  have he : ⇑a = ⇑r := funext (M.sectionsRestrictionLinearMap_apply h (fun _ ↦ rfl))
  let d := LinearEquiv.ofBijective a (by rwa [he])
  let g := (e.symm.toLinearMap.comp f).toLinearMapOfCompHom (fun _ _ ↦ rfl)
  let b := d.symm.toLinearMap.comp g
  have hg (y) : r (b y) = e.symm (f y) := by
    rw [← he]
    exact (d.apply_symm_apply (g y)).trans
      (congrFun (LinearMap.coe_toLinearMapOfCompHom _ _) y)
  have hr (y) : e (r (b y)) = f y := by rw [hg, e.apply_symm_apply]
  have hi' : Injective b := by
    intro x y he
    apply hi
    rw [← hr, ← hr]
    exact congrArg (e ∘ r) he
  refine ⟨LinearMap.range b, LinearEquiv.ofInjective b hi', hr, ?_⟩
  have he : r '' (LinearMap.range b : Set _) = e.symm '' Set.range f := by
    rw [LinearMap.coe_range, ← Set.range_comp, ← Set.range_comp]
    exact congrArg Set.range (funext hg)
  rw [he, Submodule.span_image_linearEquiv, hs, Submodule.map_top,
    LinearEquiv.range]

variable {ι : Type*} {U : ι → X.Opens} (hu : ∀ i, IsAffineOpen (U i)) (hc : ⨆ i, U i = ⊤)
    (ht : ∀ i, T ≤ U i) (hp : ∀ i j, i ≠ j → U i ⊓ U j = T)

include hu hc hp in
/-- Glue modules embedded in the module over the common intersection. It suffices
that each image span over the overlap ring. In particular no flatness, finiteness
or choice of bases for the modules is required. The isomorphisms recover the
given maps on the nose. -/
theorem exists_isQuasicoherent_of_span_range_eq_top (hT : IsAffineOpen T)
    (L : ∀ i, ModuleCat.{u} Γ(X, U i))
    (f : ∀ i, L i →ₛₗ[(X.presheaf.map (homOfLE (ht i)).op).hom] H)
    (hi : ∀ i, Injective (f i)) (hs : ∀ i, Submodule.span Γ(X, T) (Set.range (f i)) = ⊤) :
    ∃ (E : X.Modules) (_ : E.IsQuasicoherent) (e : Γ(E, T) ≃ₗ[Γ(X, T)] H)
      (a : ∀ i, L i ≃ₗ[Γ(X, U i)] Γ(E, U i)),
      ∀ i y, e (E.presheaf.map (homOfLE (ht i)).op (a i y)) = f i y := by
  have := hT.isAffineHom_fromSpec_of_iSup_eq_top hu hc ht
  let B := tilde (ModuleCat.of Γ(X, T) H)
  let M := (pushforward hT.fromSpec).obj B
  have : M.IsQuasicoherent := isQuasicoherent_pushforward B hT.fromSpec
  let e : Γ(M, T) ≃ₗ[Γ(X, T)] H :=
    hT.sectionsEquivOfTilde (M := ModuleCat.of Γ(X, T) H) (𝟙 M)
      (ConcreteCategory.bijective_of_isIso _)
  have hr (i) : Bijective (M.presheaf.map (homOfLE (ht i)).op) := by
    have he : hT.fromSpec ⁻¹ᵁ T = hT.fromSpec ⁻¹ᵁ U i := by
      rw [hT.fromSpec_preimage_self, hT.fromSpec.preimage_eq_top_of_opensRange_le
        (hT.opensRange_fromSpec.trans_le (ht i))]
    change Bijective (B.presheaf.map (eqToHom he).op)
    exact ConcreteCategory.bijective_of_isIso _
  choose S b hb hspan using
    fun i ↦ exists_chart_submodule e (ht i) (hr i) (L i) (f i) (hi i) (hs i)
  let A (i) : X.affineOpens := ⟨U i, hu i⟩
  have ha (i j) : IsAffineOpen ((A i).val ⊓ (A j).val) := by
    change IsAffineOpen (U i ⊓ U j)
    by_cases hij : i = j
    · simpa [hij] using hu j
    · rwa [hp i j hij]
  obtain ⟨D, hd, -⟩ :=
    (AffineSubmoduleData.existsUnique_submodule_eq_iff_of_iSup_eq_top (M := M) A hc ha S).mpr
      (by
        intro i j hij x _
        have hh (W : X.Opens) (hw : W = T) (hle : W ≤ U i) :
            Submodule.span Γ(X, W) (M.presheaf.map (homOfLE hle).op '' S i) = ⊤ := by
          subst W
          exact hspan i
        rw [hh _ (hp i j hij)]
        exact Submodule.mem_top)
  have hf : Function.Surjective (D.ι.app T) := by
    rw [← Set.range_eq_univ, D.range_ι_app]
    refine Set.eq_univ_of_forall fun x ↦ D.mem_sections_of_forall_exists fun p hpT ↦ ?_
    obtain ⟨i, _⟩ := TopologicalSpace.Opens.mem_iSup.mp (show p ∈ ⨆ i, U i by rw [hc]; trivial)
    refine ⟨T, 𝟙 _, hpT, ?_⟩
    rw [D.sections_eq ⟨_, hT⟩, D.submodule_eq_span (U := A i) (ht i), hd, hspan]
    exact Submodule.mem_top
  let d := LinearEquiv.ofBijective (D.ι.appₗ T)
    (by rw [Hom.coe_appₗ]; exact ⟨D.ι_app_injective T, hf⟩)
  let a i := b i ≪≫ₗ LinearEquiv.ofEq _ _ (hd i).symm ≪≫ₗ (D.sectionsEquiv (A i)).symm
  refine ⟨D.sheaf, inferInstance, d ≪≫ₗ e, a, fun i y ↦ ?_⟩
  rw [LinearEquiv.trans_apply, show ⇑d = ⇑(D.ι.app T) from Hom.coe_appₗ D.ι T]
  rw [Hom.naturality_apply]
  simp only [a, LinearEquiv.trans_apply]
  rw [D.ι_app_sectionsEquiv_symm_apply (A i)]
  exact hb i y

end AlgebraicGeometry.Scheme.Modules
