/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.GlobalSections.Coefficient
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.GlobalSections.Recognition
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.SingleDegree

/-!
# Graph lines and the simultaneous quotient map

Compare a diagram with a complex over an affine base by realizing the
derived global sections as a gluing fibre. The second component of the
graph is the common intersection, without trivializing the line.
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v v₁ v₂ z

namespace CategoryTheory.Functor.IsGluingFiber

variable {J : Type*} [Category* J] {R : Type u} [CommRing R]
    [HasDerivedCategory.{v₁} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{v₂} (ModuleCat.{u} R)]
    {ι : Type u} {w : J} {j : ι → J} {p : ∀ i, j i ⟶ w} {A : J ⥤ ModuleCat.{u} R}
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [HasDerivedCategory.{v} X.Modules]
    {K : DerivedCategory X.Modules}
    (h : A.IsGluingFiber p ((derivedGlobalSections R X).obj K))
    (hp : ∀ i, Function.Injective (A.map (p i)).hom)

local notation "S" => Spec (CommRingCat.of R)
local notation "f" => X ↘ (S)
local notation "P" => fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map A (p i)))
local notation "D" => LinearMap.pi fun i ↦ Submodule.mkQ ((P) i)
local notation "I" => ⨅ i, (P) i

include h hp

/-- A graph line forces surjectivity of the simultaneous quotient
map and invertibility of the common intersection over the base ring. -/
theorem surjective_and_invertible_of_derivedGraphLineProperty
    (hK : (f).derivedGraphLineProperty K) :
    Function.Surjective (D) ∧ Module.Invertible R ↥(I) :=
  (h.singleDegreeProperty_one_iff_of_injective hp).mp
    (singleDegreeProperty_derivedGlobalSections_of_derivedGraphLineProperty R hK)

/-- For an object presented on a closed section, the common intersection
recovers precisely the coefficient module of that presentation. -/
theorem nonempty_iInfIsoModuleSpecΓ (s : SplitEpi (f)) [IsClosedImmersion s.section_]
    (M : (S).Modules) [M.IsQuasicoherent]
    (e : K ≅ (singleFunctor X.Modules 0).obj ((pushforward s.section_).obj M)) :
    Nonempty (ModuleCat.of R ↥(I) ≅ (moduleSpecΓFunctor (R := .of R)).obj M) := by
  obtain ⟨a⟩ := h.nonempty_homologyIsoIInf hp
  obtain ⟨b⟩ := nonempty_homology_derivedGlobalSections_iso_of_pushforward R s M e
  exact ⟨a.symm ≪≫ b⟩

variable {U V : X.Opens} [HasDerivedCategory.{z} U.toScheme.Modules]
    [HasDerivedCategory.{z} V.toScheme.Modules] (hUV : U ⊔ V = ⊤)
    (hU : IsZero (U.ι.derivedRestrict.obj K)) [IsAffine V.toScheme]
    (hV : DQCoh V.toScheme (V.ι.derivedRestrict.obj K))

include hUV hU hV

/-- On an affine neighborhood of the support the simultaneous quotient
test also suffices to recognize a graph line. -/
theorem derivedGraphLineProperty_iff_surjective_and_invertible :
    (f).derivedGraphLineProperty K ↔ Function.Surjective (D) ∧ Module.Invertible R ↥(I) :=
  (derivedGraphLineProperty_iff_singleDegreeProperty_of_isZero_restrict R hUV hU hV).trans
    (h.singleDegreeProperty_one_iff_of_injective hp)

/-- Recover a unique closed section with a prescribed line precisely when
the simultaneous quotient is surjective and the intersection gives that line. -/
theorem existsUnique_closed_section_iff_surjective_and_nonempty_iso
    (L : InvertibleSheaf (S)) :
    (∃! s : SplitEpi (f), IsClosedImmersion s.section_ ∧ Nonempty (K ≅
      (singleFunctor X.Modules 0).obj ((pushforward s.section_).obj L.obj))) ↔
      Function.Surjective (D) ∧
        Nonempty (ModuleCat.of R ↥(I) ≅ (moduleSpecΓFunctor (R := .of R)).obj L.obj) := by
  rw [existsUnique_closed_section_iff_derivedGraphLineProperty_and_nonempty_iso,
    h.derivedGraphLineProperty_iff_surjective_and_invertible hp hUV hU hV]
  obtain ⟨a⟩ := h.nonempty_homologyIsoIInf hp
  constructor
  · rintro ⟨⟨hs, -⟩, ⟨b⟩⟩
    exact ⟨hs, ⟨a.symm ≪≫ b⟩⟩
  · rintro ⟨hs, ⟨b⟩⟩
    have := L.invertible_moduleSpecΓ_of
    exact ⟨⟨hs, Module.Invertible.congr b.symm.toLinearEquiv⟩, ⟨a ≪≫ b⟩⟩

end CategoryTheory.Functor.IsGluingFiber
