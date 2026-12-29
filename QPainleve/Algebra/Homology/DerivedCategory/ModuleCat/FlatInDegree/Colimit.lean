/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatInDegree.Basic

import QPainleve.Algebra.Category.ModuleCat.FlatColimit
import QPainleve.Algebra.Homology.MappingConeColimit
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits

/-!
# Flat stages and their filtered colimits

Consider a filtered diagram of complexes of modules with successive cofibers flat
and concentrated in degree `d`. Flatness in degree `d` propagates from an initial
stage to the colimit. Conversely, if the colimit is flat in degree `d`, the only
possible obstruction to recovering flat stages is their cohomology in degree
`d + 1`. Its vanishing gives universally injective transition maps in degree `d`.
The induced maps to the colimit are then universally injective too.

We form the colimit of the cochain complexes before passing to the derived category.
Exactness of filtered colimits computes its cohomology, with no boundedness hypothesis.
-/

public section

open CategoryTheory Limits

universe w u r v v'

namespace DerivedCategory

variable {R : Type r} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {d : ℤ}

local notation "H" => homologyFunctor (ModuleCat R)

namespace flatInDegree

section Filtered

variable {J : Type v} [Category.{v'} J] [IsFiltered J] [UnivLE.{v', u}]
  {D : J ⥤ CochainComplex (ModuleCat.{u} R) ℤ} {c : Cocone D}

private noncomputable def homologyColimit [UnivLE.{v, u}] (hc : IsColimit c) (i : ℤ) :
    IsColimit ((Q ⋙ H i).mapCocone c) := by
  have : PreservesColimitsOfShape J (Q ⋙ H i) :=
    preservesColimitsOfShape_of_natIso (homologyFunctorFactors _ i).symm
  exact isColimitOfPreserves _ hc

/-- A filtered colimit of complexes representing flat modules in degree `d`
represents a flat module in that degree. -/
theorem of_isColimit [UnivLE.{v, u}] (hc : IsColimit c)
    (h : ∀ j, flatInDegree R d (Q.obj (D.obj j))) : flatInDegree R d (Q.obj c.pt) := by
  refine iff.mpr ⟨fun i hi ↦ (homologyColimit hc i).isZero_pt (Functor.isZero _ fun j ↦
    (h j).isZero_homology i hi), ?_⟩
  have := preservesFilteredColimitsOfSize_of_univLE.{u, u, v', v}
    (forget (ModuleCat.{u} R))
  exact Module.Flat.of_isColimit_of_eventually_flat (homologyColimit hc d)
    fun j ↦ ⟨j, ⟨𝟙 j⟩, (h j).flat_homology⟩

/-- Every leg to a filtered colimit has flat cofiber in degree `d` if all
transition maps do. For a fixed stage `j`, take the colimit of the mapping
cones indexed by the arrows out of `j`. The forgetful functor on this index
category is final. No concentration of the endpoints is needed. -/
theorem trW_ι_of_isColimit [UnivLE.{max v v', u}] (hc : IsColimit c)
    (ht : ∀ ⦃j k⦄ (f : j ⟶ k), (flatInDegree R d).trW (Q.map (D.map f))) (j : J) :
    (flatInDegree R d).trW (Q.map (c.ι.app j)) := by
  let τ : (Functor.const (Under j)).obj (D.obj j) ⟶ Under.forget j ⋙ D :=
    { app k := D.map k.hom
      naturality k l f := by dsimp; rw [Category.id_comp, ← D.map_comp, Under.w] }
  let c₀ := constCocone (Under j) (D.obj j)
  let c₁ := c.whisker (Under.forget j)
  have w (k : Under j) : τ.app k ≫ c₁.ι.app k = c₀.ι.app k ≫ c.ι.app j := by
    simp [τ, c₀, c₁]
  have := IsFiltered.isConnected (Under j)
  have := hasColimitsOfSizeOfUnivLE.{u, u, v', max v v'} (ModuleCat.{u} R)
  have hl := CochainComplex.mappingCone.isColimitCocone τ (c.ι.app j) w
    (isColimitConstCocone (Under j) (D.obj j))
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget j) c).symm hc)
  apply ((flatInDegree R d).trW_iff_of_distinguished _
    (mappingCone_triangle_distinguished (c.ι.app j))).mpr
  apply of_isColimit hl
  intro k
  exact ((flatInDegree R d).trW_iff_of_distinguished _
    (mappingCone_triangle_distinguished (τ.app k))).mp (ht k.hom)

end Filtered

section Sequence

variable {D : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ} {c : Cocone D}
  (hc : IsColimit c)
  (ht : ∀ j, (flatInDegree R d).trW (Q.map (D.map (homOfLE (Nat.le_succ j)))))

include ht

/-- Elementary extensions along a sequence give an extension of the same kind
between any two comparable stages. -/
theorem trW_map_of_succ {j k : ℕ} (f : j ⟶ k) :
    (flatInDegree R d).trW (Q.map (D.map f)) := by
  obtain ⟨h, rfl⟩ : ∃ h : j ≤ k, f = homOfLE h := ⟨leOfHom f, rfl⟩
  induction h with
  | refl =>
    change (flatInDegree R d).trW (Q.map (D.map (𝟙 j)))
    rw [D.map_id, Q.map_id]
    exact (flatInDegree R d).trW.id_mem _
  | @step k h ih =>
    rw [← homOfLE_comp h (Nat.le_succ k), D.map_comp, Q.map_comp]
    exact (flatInDegree R d).trW.comp_mem _ _ ih (ht k)

include hc

/-- A sequence starting from a flat module and adding flat layers in the
same degree has colimit a flat module in that degree. -/
theorem of_isColimit_of_succ (h₀ : flatInDegree R d (Q.obj (D.obj 0))) :
    flatInDegree R d (Q.obj c.pt) :=
  of_isColimit (R := R) (D := D) hc fun j ↦
    of_source (trW_map_of_succ ht (homOfLE (Nat.zero_le j))) h₀

/-- Descent from a flat colimit along elementary extensions only needs the
vanishing of the following degree at the initial stage. -/
theorem stages_of_isColimit_of_succ (hlim : flatInDegree R d (Q.obj c.pt))
    (h₀ : IsZero ((H (d + 1)).obj (Q.obj (D.obj 0)))) (j : ℕ) :
    flatInDegree R d (Q.obj (D.obj j)) ∧ ((H d).map (Q.map (c.ι.app j))).hom.IsPure ∧
      (flatInDegree R d).trW (Q.map (c.ι.app j)) := by
  have hl := trW_ι_of_isColimit hc (fun _ _ f ↦ trW_map_of_succ ht f) j
  have := epi_homologyMap (trW_map_of_succ ht (homOfLE (Nat.zero_le j))) (d + 1) (by lia)
  have hz := IsZero.of_epi ((H (d + 1)).map (Q.map (D.map (homOfLE (Nat.zero_le j))))) h₀
  exact ⟨of_target hl hlim hz, isPure_homologyMap hl hz, hl⟩

end Sequence

end flatInDegree

end DerivedCategory
