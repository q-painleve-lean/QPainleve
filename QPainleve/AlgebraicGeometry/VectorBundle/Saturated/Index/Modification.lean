/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Index
public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Colength
public import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.Colength
import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.PrincipalParts
import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.FiniteColength
import QPainleve.AlgebraicGeometry.VectorBundle.DimensionOne
import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.Restriction
import TauCeti.AlgebraicGeometry.Cohomology.DimensionOne
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Noetherian

/-! # Principal parts of a submodule on the overlap of two affine opens

Let `S` be any submodule on the overlap. In the saturation of its
generic span, modify the bundle on the overlap to have sections `S`.
The two extension tests for these sections can still be performed
in the original ambient bundle. This identifies the diagonal index
with the Euler characteristic of the modification.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) {E : FiniteLocallyFreeSheaf X}
    (L : Submodule X.functionField ((genericFiber X).obj E).obj)
    (D : (E.saturatedSubbundle L hX).obj.AffineSubmoduleData)

attribute [local instance 50] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

local notation "B" => E.saturatedSubbundle L hX

section

variable {k : Type u} [CommRing k] [X.Over (Spec (.of k))]
    {U V : X.Opens} [Nonempty (U ⊓ V : X.Opens)]
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (T : Submodule Γ(X, U ⊓ V) Γ(E.obj, U ⊓ V))
    {W P Q : Type*} [AddCommGroup W] [Module k W] [AddCommGroup P] [Module k P]
    [AddCommGroup Q] [Module k Q] (e : W ≃ₗ[k] T)
    {f : W →ₗ[k] P} {g : W →ₗ[k] Q}
    (hf : ∀ w, f w = 0 ↔ (e w).val ∈ LinearMap.range
      (sectionsRestrictionLinear E.obj (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hg : ∀ w, g w = 0 ↔ (e w).val ∈ LinearMap.range
      (sectionsRestrictionLinear E.obj (homOfLE (inf_le_right : U ⊓ V ≤ V))))
    (sf : Function.Surjective f) (sg : Function.Surjective g)

include hUV hU hV hf hg sf sg in
/-- For a modification on the overlap, finiteness of both defects is
equivalent to finiteness of the first two cohomology modules, and the
index is their alternating rank. -/
theorem finite_iff_and_index_prod_of_modification
    (hT : Submodule.span X.functionField (E.sectionsToGenericFiber (U ⊓ V) '' T) ≤ L)
    (hd : D.sections (U ⊓ V) = T.comap ((E.saturatedSubbundleι L hX).hom.appₗ (U ⊓ V)))
    (hc : closure D.quotient.stalkSupport ⊆ U ⊓ V) :
    (Module.Finite k (LinearMap.ker (f.prod g)) ∧
      Module.Finite k ((P × Q) ⧸ LinearMap.range (f.prod g)) ↔
      Module.Finite k (Cohomology D.sheaf 0) ∧ Module.Finite k (Cohomology D.sheaf 1)) ∧
    (f.prod g).index = (Module.finrank k (Cohomology D.sheaf 0) : ℤ) -
      Module.finrank k (Cohomology D.sheaf 1) := by
  let i := D.ι ≫ (E.saturatedSubbundleι L hX).hom
  let R := i.appₗ (U ⊓ V)
  have hi : Function.Injective R := fun x y h ↦
    i.app_injective_of_mono _ (by rwa [← Hom.appₗ_apply, ← Hom.appₗ_apply])
  have hr : LinearMap.range R = T :=
    range_appₗ_ι_comp_saturatedSubbundleι hX L T hT D hd
  let b := LinearEquiv.ofInjective R hi ≪≫ₗ LinearEquiv.ofEq _ _ hr
  let a := e ≪≫ₗ (b.symm.restrictScalars k)
  have ha (w : W) : R (a w) = (e w).val := by
    exact LinearEquiv.ofInjective_symm_apply R (h := hi) (LinearEquiv.ofEq _ _ hr.symm (e w))
  have hext {Y : X.Opens} (r : U ⊓ V ⟶ Y) (w : W) :
      a w ∈ LinearMap.range (sectionsRestrictionLinear D.sheaf r) ↔
        (e w).val ∈ LinearMap.range (sectionsRestrictionLinear E.obj r) := by
    rw [D.mem_range_sectionsRestrictionLinear_iff r inf_le_left hc,
      mem_range_sectionsRestrictionLinear_saturatedSubbundle_iff, ← ha]
    simp only [R, i, Hom.appₗ_apply, Hom.comp_app, ConcreteCategory.comp_apply]
  exact finite_iff_and_index_prod_eq_finrank_cohomology_sub hUV a
    (fun w ↦ (hf w).trans (hext _ w).symm) (fun w ↦ (hg w).trans (hext _ w).symm)
    (fun x y h ↦ D.ι.app_injective_of_mono _ ((B).presheaf_map_injective (U ⊓ V).leTop
      (by rw [← D.ι.naturality_apply, ← D.ι.naturality_apply, h])))
    (mayerVietorisBoundaryLinear_surjective D.sheaf U V hUV
      (subsingleton_cohomologyOn_succ_of_isAffineOpen D.sheaf hU 0)
      (subsingleton_cohomologyOn_succ_of_isAffineOpen D.sheaf hV 0))
    sf sg

end

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {U V : X.Opens} [Nonempty (U ⊓ V : X.Opens)]
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (T : Submodule Γ(X, U ⊓ V) Γ(E.obj, U ⊓ V))
    {W P Q : Type*} [AddCommGroup W] [Module k W] [AddCommGroup P] [Module k P]
    [AddCommGroup Q] [Module k Q] (e : W ≃ₗ[k] T)
    {f : W →ₗ[k] P} {g : W →ₗ[k] Q}
    (hf : ∀ w, f w = 0 ↔ (e w).val ∈ LinearMap.range
      (sectionsRestrictionLinear E.obj (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hg : ∀ w, g w = 0 ↔ (e w).val ∈ LinearMap.range
      (sectionsRestrictionLinear E.obj (homOfLE (inf_le_right : U ⊓ V ≤ V))))
    (sf : Function.Surjective f) (sg : Function.Surjective g)

include hUV hU hV hf hg sf sg in
/-- For any modification on the overlap with the prescribed sections
and unchanged ends, both defects are finite and the index computes
the Euler characteristic of the modified bundle. -/
theorem finite_and_index_prod_eq_eulerCharBelow_of_modification
    (hT : Submodule.span X.functionField (E.sectionsToGenericFiber (U ⊓ V) '' T) ≤ L)
    (hd : D.sections (U ⊓ V) = T.comap ((E.saturatedSubbundleι L hX).hom.appₗ (U ⊓ V)))
    (hc : closure D.quotient.stalkSupport ⊆ U ⊓ V) :
    Module.Finite k (LinearMap.ker (f.prod g)) ∧
    Module.Finite k ((P × Q) ⧸ LinearMap.range (f.prod g)) ∧
    (f.prod g).index = eulerCharBelow k X D.sheaf 2 := by
  obtain ⟨hb, he⟩ := finite_iff_and_index_prod_of_modification
    hX L D hUV hU hV T e hf hg sf sg hT hd hc
  have : D.sheaf.IsFinitePresentation :=
    (isFiniteLocallyFree_of_mono_of_topologicalKrullDim_le_one hX (B).property D.ι).2
  rw [← and_assoc, hb, eulerCharBelow_two]
  exact ⟨⟨finite_cohomology_of_isProper k _ 0, finite_cohomology_of_isProper k _ 1⟩, he⟩

include hUV hU hV hf hg sf sg in
/-- The diagonal index of an arbitrary lattice on the overlap is the
Euler characteristic of the saturation of its generic span minus the
colength there. All three dimensions in the formula are finite. -/
theorem finite_and_index_prod_eq_eulerCharBelow_sub_finrank
    (hT : Submodule.span X.functionField (E.sectionsToGenericFiber (U ⊓ V) '' T) = L) :
    let N := T.comap ((E.saturatedSubbundleι L hX).hom.appₗ (U ⊓ V))
    Module.Finite k (LinearMap.ker (f.prod g)) ∧
    Module.Finite k ((P × Q) ⧸ LinearMap.range (f.prod g)) ∧
    Module.Finite k (Γ((B).obj, U ⊓ V) ⧸ N) ∧
    (f.prod g).index = eulerCharBelow k X (B).obj 2 -
      Module.finrank k (Γ((B).obj, U ⊓ V) ⧸ N) := by
  intro N
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  let A : X.affineOpens := ⟨U ⊓ V, hU.inf hV⟩
  have hn := isFiniteLength_quotient_comap_saturatedSubbundleι A.property T hX L hT.ge
  let D := ofFiniteColength A N hn
  have hd := ofFiniteColength_submodule A N hn
  have hc := closure_stalkSupport_quotient_ofFiniteColength_subset A N hn
  have hlen : IsFiniteLength Γ(X, A) (Γ((B).obj, A) ⧸ D.submodule A) := hd.symm ▸ hn
  obtain ⟨hk, hq, hi⟩ := finite_and_index_prod_eq_eulerCharBelow_of_modification
    hX L D hUV hU hV T e hf hg sf sg hT.le ((D.sections_eq A).trans hd) hc
  have : D.sheaf.IsFinitePresentation :=
    (isFiniteLocallyFree_of_mono_of_topologicalKrullDim_le_one hX (B).property D.ι).2
  have he : eulerCharBelow k X (B).obj 2 =
      eulerCharBelow k X D.sheaf 2 + eulerCharBelow k X D.quotient 2 :=
    eulerCharBelow_eq_add k D.shortExact_ι_π 2
      (fun i _ _ ↦ finite_cohomology_of_isProper k D.sheaf i)
      (fun i _ ↦ finite_cohomology_of_isProper k (B).obj i)
      (subsingleton_cohomology_of_two_le_of_topologicalKrullDim_le_one D.sheaf hX 2 le_rfl)
  refine ⟨hk, hq, finite_quotient_comap_saturatedSubbundleι A.property T hX L hT.ge k, ?_⟩
  rw [D.eulerCharBelow_quotient_eq_finrank k A (subset_closure.trans hc) hlen 1, hd] at he
  exact hi.trans (eq_sub_of_add_eq he.symm)

include hUV hU hV hf hg sf sg in
/-- The diagonal index is bounded by the Euler characteristic of the
saturation, with equality exactly for its full module of sections. -/
theorem index_prod_le_eulerCharBelow_and_eq_iff
    (hT : Submodule.span X.functionField (E.sectionsToGenericFiber (U ⊓ V) '' T) = L) :
    (f.prod g).index ≤ eulerCharBelow k X (B).obj 2 ∧
    ((f.prod g).index = eulerCharBelow k X (B).obj 2 ↔
      T = LinearMap.range ((E.saturatedSubbundleι L hX).hom.appₗ (U ⊓ V))) := by
  obtain ⟨-, -, hfin, hi⟩ :=
    finite_and_index_prod_eq_eulerCharBelow_sub_finrank hX L hUV hU hV T e hf hg sf sg hT
  have ht := (le_range_appₗ_saturatedSubbundleι_iff hX L T).mpr hT.le
  rw [hi, sub_eq_self, Nat.cast_eq_zero, Module.finrank_eq_zero_iff_of_free,
    Submodule.Quotient.subsingleton_iff, ← LinearMap.range_le_iff_comap]
  exact ⟨sub_le_self _ (Int.natCast_nonneg _), ⟨le_antisymm ht, Eq.ge⟩⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
