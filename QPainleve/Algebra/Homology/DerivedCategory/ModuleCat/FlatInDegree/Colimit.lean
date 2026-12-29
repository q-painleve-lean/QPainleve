/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatInDegree.Basic

import QPainleve.RingTheory.Flat.Colimit
import QPainleve.Algebra.Homology.MappingConeColimit
import QPainleve.Algebra.Homology.DerivedCategory.Colimit
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
import TauCeti.CategoryTheory.Functor.InverseSystem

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

open DerivedCategory flatInDegree

variable {R : Type r} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {d : ℤ}

local notation "H" => homologyFunctor (ModuleCat R)

namespace CategoryTheory.Limits.IsColimit

section Filtered

variable {J : Type v} [Category.{v'} J] [IsFiltered J] [UnivLE.{v', u}]
  {D : J ⥤ CochainComplex (ModuleCat.{u} R) ℤ} {c : Cocone D}

/-- A filtered colimit of complexes representing flat modules in degree `d`
represents a flat module in that degree. -/
theorem flatInDegree_of_obj [UnivLE.{v, u}] (hc : IsColimit c)
    (h : ∀ j, flatInDegree R d (Q.obj (D.obj j))) : flatInDegree R d (Q.obj c.pt) := by
  refine iff.mpr ⟨fun i hi ↦ (hc.derivedHomology i).isZero_pt (Functor.isZero _ fun j ↦
    (h j).isZero_homology i hi), ?_⟩
  have := preservesFilteredColimitsOfSize_of_univLE.{u, u, v', v}
    (forget (ModuleCat.{u} R))
  exact (hc.derivedHomology d).flat_of_cofinally_flat
    fun j ↦ ⟨j, ⟨𝟙 j⟩, (h j).flat_homology⟩

/-- The leg from `j` to a filtered colimit has flat cofiber in degree `d` if the
transitions out of `j` do. Take the colimit of the mapping cones indexed by these
arrows. The forgetful functor on this index category is final. No concentration
of the endpoints is needed. -/
theorem trW_ι_of_trW_map [UnivLE.{max v v', u}] (hc : IsColimit c) (j : J)
    (ht : ∀ ⦃k⦄ (f : j ⟶ k), (flatInDegree R d).trW (Q.map (D.map f))) :
    (flatInDegree R d).trW (Q.map (c.ι.app j)) := by
  let τ := (D.mapCone (Under.forgetCone j)).π
  let c₀ := constCocone (Under j) (D.obj j)
  let c₁ := c.whisker (Under.forget j)
  have w (k : Under j) : τ.app k ≫ c₁.ι.app k = c₀.ι.app k ≫ c.ι.app j := by
    simp [τ, c₀, c₁]
  have := IsFiltered.isConnected (Under j)
  have := hasColimitsOfSizeOfUnivLE.{u, u, v', max v v'} (ModuleCat.{u} R)
  have hl := τ.isColimitMappingConeCocone (c.ι.app j) w
    (isColimitConstCocone (Under j) (D.obj j))
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget j) c).symm hc)
  apply ((flatInDegree R d).trW_iff_of_distinguished _
    (mappingCone_triangle_distinguished (c.ι.app j))).mpr
  apply hl.flatInDegree_of_obj
  intro k
  exact ((flatInDegree R d).trW_iff_of_distinguished _
    (mappingCone_triangle_distinguished (τ.app k))).mp (ht k.hom)

end Filtered

section Sequence

variable {D : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ} {c : Cocone D}

/-- If each successor map in `[j, k)` has flat cofiber in degree `d`, so does
the transition from `j` to `k`. -/
theorem _root_.DerivedCategory.flatInDegree.trW_map_of_succ {j k : ℕ} (f : j ⟶ k)
    (ht : ∀ m, j ≤ m → m < k →
      (flatInDegree R d).trW (Q.map (D.map (homOfLE (Nat.le_succ m))))) :
    (flatInDegree R d).trW (Q.map (D.map f)) :=
  Functor.map_homOfLE_op_mem (F := (D ⋙ Q).op) (flatInDegree R d).trW.op (leOfHom f) ht

/-- Vanishing one degree above the layers propagates along any finite segment. -/
theorem _root_.DerivedCategory.flatInDegree.isZero_homology_stage_of_succ
    {i j : ℕ} (hij : i ≤ j) (hi : IsZero ((H (d + 1)).obj (Q.obj (D.obj i))))
    (ht : ∀ m, i ≤ m → m < j →
      (flatInDegree R d).trW (Q.map (D.map (homOfLE (Nat.le_succ m))))) :
    IsZero ((H (d + 1)).obj (Q.obj (D.obj j))) := by
  have := epi_homologyMap (trW_map_of_succ (homOfLE hij) ht) (d + 1) (by lia)
  exact IsZero.of_epi ((H (d + 1)).map (Q.map (D.map (homOfLE hij)))) hi

variable (hc : IsColimit c)
  (ht : ∀ j, (flatInDegree R d).trW (Q.map (D.map (homOfLE (Nat.le_succ j)))))

include hc ht

/-- Every stage maps to the colimit with flat cofiber in the common degree. -/
theorem trW_ι_of_succ (j : ℕ) : (flatInDegree R d).trW (Q.map (c.ι.app j)) :=
  hc.trW_ι_of_trW_map j fun _ f ↦ trW_map_of_succ f (fun m _ _ ↦ ht m)

/-- A sequence starting from a flat module and adding flat layers in the
same degree has colimit a flat module in that degree. -/
theorem flatInDegree_of_succ (h₀ : flatInDegree R d (Q.obj (D.obj 0))) :
    flatInDegree R d (Q.obj c.pt) :=
  hc.flatInDegree_of_obj fun j ↦
    of_source (trW_map_of_succ (homOfLE (Nat.zero_le j)) (fun m _ _ ↦ ht m)) h₀

/-- Descent from a flat colimit along elementary extensions only needs the
vanishing of the following degree at the initial stage. -/
theorem flatInDegree_stages_of_succ (hlim : flatInDegree R d (Q.obj c.pt))
    (h₀ : IsZero ((H (d + 1)).obj (Q.obj (D.obj 0)))) (j : ℕ) :
    flatInDegree R d (Q.obj (D.obj j)) ∧ ((H d).map (Q.map (c.ι.app j))).hom.IsPure ∧
      (flatInDegree R d).trW (Q.map (c.ι.app j)) := by
  have hl := hc.trW_ι_of_succ ht j
  have hz := isZero_homology_stage_of_succ (Nat.zero_le j) h₀ (fun m _ _ ↦ ht m)
  obtain ⟨hv, hp⟩ := of_target hl hlim hz
  exact ⟨hv, hp, hl⟩

end Sequence

end CategoryTheory.Limits.IsColimit

namespace QPainleve

variable {ι : Type*} {W : DerivedCategory (ModuleCat.{u} R)}
  {D : ι → ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ} {c : ∀ i, Cocone (D i)}

/-- Each stage maps to the common target with flat cofiber in the supporting degree. -/
theorem trW_of_layers (hc : ∀ i, IsColimit (c i)) (e : ∀ i, Q.obj (c i).pt ≅ W)
    (ht : ∀ i j, (flatInDegree R d).trW (Q.map ((D i).map (homOfLE (Nat.le_succ j)))))
    (j : ℕ) (i : ι) : (flatInDegree R d).trW (Q.map ((c i).ι.app j) ≫ (e i).hom) :=
  (flatInDegree R d).trW.comp_mem _ _ ((hc i).trW_ι_of_succ (ht i) j)
    ((flatInDegree R d).trW.of_isIso (e i).hom)

end QPainleve
