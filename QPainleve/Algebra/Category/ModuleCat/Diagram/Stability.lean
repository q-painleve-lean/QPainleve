/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Intersection
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Saturation
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Index stability on diagrams of vector spaces

A family of arrows into a common vertex gives the gluing map. Invariance
under the loops at the common vertex gives a largest lift. If each selected
arrow generates the maps into that vertex up to loops, the lift realizes
exactly the induced diagonal, including both finite defects.
-/

public section

open LinearMap Submodule Function

universe u

namespace CategoryTheory.Functor

variable {J K ι : Type*} [Category* J] [DivisionRing K] {w : J} {j : ι → J}
    (X : J ⥤ ModuleCat.{u} K) (p : ∀ i, j i ⟶ w)

local notation "A" => (fun g : w ⟶ w ↦ ModuleCat.Hom.hom (Functor.map X g))
local notation "P" => (fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i))))
local notation "G" Y:arg => (gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map Y (p i)))

variable {Y : J ⥤ ModuleCat.{u} K} (f : Y ⟶ X) [Mono f]

private theorem injective_app (k : J) : Injective (f.app k).hom :=
  (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f).mp inferInstance k)

include f in
private theorem injective_map_of_mono (hq : ∀ i, Injective (X.map (p i)).hom)
    (i : ι) : Injective (Y.map (p i)).hom := by
  apply Injective.of_comp (f := (f.app w).hom)
  change Injective ((f.app w).hom ∘ₗ (Y.map (p i)).hom)
  rw [← ModuleCat.hom_comp, f.naturality, ModuleCat.hom_comp]
  exact (hq i).comp (injective_app X f _)

/-- For a saturated subdiagram, finite diagonal defects of its common
image give finite gluing defects, and the two indices agree. -/
theorem finiteDimensional_and_index_gluingDifference_of_saturated
    (hq : ∀ i, Injective (X.map (p i)).hom)
    (hs : ∀ i, range (f.app (j i)).hom = (range (f.app w).hom).comap (X.map (p i)).hom)
    (S : Submodule K (X.obj w)) (he : range (f.app w).hom = S)
    [FiniteDimensional K (ker (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ))]
    [FiniteDimensional K ((∀ i, S ⧸ (P i).comap S.subtype) ⧸
      range (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ))] :
    FiniteDimensional K (ker (G Y)) ∧ FiniteDimensional K ((ι → Y.obj w) ⧸ range (G Y)) ∧
      (G Y).index = diagonalIndex P S := by
  subst S
  let e := LinearEquiv.ofInjective _ (injective_app X f w)
  let Q := fun i ↦ (P i).comap (range (f.app w).hom).subtype
  have heq : (fun i ↦ range (Y.map (p i)).hom) = fun i ↦ (Q i).comap e.toLinearMap :=
    funext fun i ↦ X.range_map_eq_comap_of_range_app_eq f (p i) (hs i)
  have hy := injective_map_of_mono X p f hq
  unfold FiniteDimensional
  rw [Module.Finite.equiv_iff (kerGluingDifferenceEquiv _ hy),
    Module.Finite.equiv_iff (cokernelGluingDifferenceEquiv _),
    index_gluingDifference_of_injective _ hy, diagonalIndex_def]
  let test (L : ι → Submodule K (Y.obj w)) :=
    Module.Finite K (ker (LinearMap.pi fun i ↦ (L i).mkQ)) ∧
    Module.Finite K ((∀ i, Y.obj w ⧸ L i) ⧸ range (LinearMap.pi fun i ↦ (L i).mkQ)) ∧
    (LinearMap.pi fun i ↦ (L i).mkQ).index = (LinearMap.pi fun i ↦ (Q i).mkQ).index
  change test (fun i ↦ range (Y.map (p i)).hom)
  rw [heq]
  refine ⟨finiteDimensional_ker_pi_mkQ_comap Q e.injective, ?_, index_pi_mkQ_comap_equiv Q e⟩
  have hm : (fun i ↦ (Q i).comap e.toLinearMap) = fun i ↦ (Q i).map e.symm.toLinearMap :=
    funext fun i ↦ ((Q i).map_equiv_eq_comap_symm e.symm).symm
  let finiteCoker (L : ι → Submodule K (Y.obj w)) :=
    Module.Finite K ((∀ i, Y.obj w ⧸ L i) ⧸ range (LinearMap.pi fun i ↦ (L i).mkQ))
  change finiteCoker (fun i ↦ (Q i).comap e.toLinearMap)
  rw [hm]
  exact finiteDimensional_coker_pi_mkQ_map Q (g := e.symm.toLinearMap) e.symm.surjective

/-- For monic selected arrows generating the maps to the common vertex
under loops, index stability tests exactly the monomorphisms of diagrams
saturated at the selected edges, with proper common image and finite
gluing cokernel. Finiteness for the induced diagonals is retained on
the right. Vertices may be infinite-dimensional. -/
theorem isIndexStable_iff_forall_mono
    (D : MorphismProperty J)
    (hd : ∀ ⦃k l : J⦄ (a : k ⟶ l), D a → ∀ b : k ⟶ w, ∃ c : l ⟶ w,
      X.map b = X.map a ≫ X.map c)
    (hq : ∀ i, Injective (X.map (p i)).hom)
    (hp : ∀ i (a : j i ⟶ w), ∃ g : w ⟶ w, X.map a = X.map (p i) ≫ X.map g) :
    IsIndexStable A P ↔ HasFiniteDiagonalDefects A P ∧
      ∀ (Z : J ⥤ ModuleCat.{u} K) (i : Z ⟶ X), Mono i → ¬ Surjective (i.app w).hom →
        (∀ ⦃k l : J⦄ (a : k ⟶ l), D a →
          range (i.app k).hom = (range (i.app l).hom).comap (X.map a).hom) →
        FiniteDimensional K ((ι → Z.obj w) ⧸ range (G Z)) → (G Z).index ≤ 0 := by
  constructor
  · intro hs
    refine ⟨hs.finiteDefects, ?_⟩
    intro Z i hi hn _ hc
    exact hs.index_gluingDifference_nonpos (injective_app X i w)
      (range_app_mem_invtSubmodule i) (fun l ↦ LinearMap.range_le_comap_range_of_comp_eq
        (congrArg ModuleCat.Hom.hom (i.naturality (p l))))
      (injective_map_of_mono X p i hq) hn
  · rintro ⟨hf, ht⟩
    rw [isIndexStable_iff]
    intro S hb hs hv
    obtain ⟨hk, hc⟩ := hasFiniteDiagonalDefects_iff.mp hf S hb hs hv
    obtain ⟨Z, i, hi, he, hs', -⟩ := (X.invariant_iff_exists_saturated_subdiagram S).mp hv
    have hu (l : ι) : range (i.app (j l)).hom = (range (i.app w).hom).comap (X.map (p l)).hom :=
      hs' _ _ (p l) (hp l)
    obtain ⟨-, hcz, hi'⟩ :=
      X.finiteDimensional_and_index_gluingDifference_of_saturated p i hq hu S he
    have hn : ¬ Surjective (i.app w).hom := fun h ↦ hs (he.symm.trans (range_eq_top.mpr h))
    exact ⟨hk, hc, hi'.symm.trans_le
      (ht Z i hi hn (fun _ _ a ha ↦ hs' _ _ a (hd a ha)) hcz)⟩

end CategoryTheory.Functor
