/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Equivalence.Comparison
public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Functor

/-!
# Changing a transverse projection on its essential image

Each transverse realization identifies its essential image with the same
category of ray modules. We compute the transition on horizontal arrows,
including when the objects are only isomorphic to constructed bundles.
After both identifications the map of Laurent modules is unchanged.

For three projections the comparison is `Equivalence.cancelMiddleIso` on
the middle realization, with the inverse of the first and the functor of
the last at the ends. Its four-projection law is
`Equivalence.cancelMiddleIso_assoc`. These comparisons concern the essential
images only. They do not assert that every connection comes from a ray module.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Module Submodule TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus.RayModule

universe u

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}

variable [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i))
    {x y : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hy : y (o.transverse h x) = 1) (c : ι → ℤ)
    {I : (projectiveLine R).IdealSheafData}
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

variable (hv : Function.Injective v)

local notation "F" => transverseFunctor hq hu hb hy c hI hv
local notation "e" => Functor.asEquivalence (Functor.toEssImage F)

variable {x' y' : Dual ℤ N} (hb' : ∀ i, x' (v i) ≠ 0)
    (hy' : y' (o.transverse h x') = 1) (c' : ι → ℤ)
    {J : (projectiveLine R).IdealSheafData}
    (hJ : J.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

local notation "G" => transverseFunctor hq hu hb' hy' c' hJ hv
local notation "f" => Functor.asEquivalence (Functor.toEssImage G)

/-- Compare the two essential images through the original ray module.
The projection, complementary character, cut and pole ideal can all change. -/
def transverseComparison : (F).EssImageSubcategory ≌ (G).EssImageSubcategory :=
  (e).symm.trans f

local notation "T" => transverseComparison hq hu hb hy c hI hv hb' hy' c' hJ

@[simp] theorem transverseComparison_functor :
    (T).functor = (e).inverse ⋙ (G).toEssImage := by rfl

@[simp] theorem transverseComparison_inverse :
    (T).inverse = (f).inverse ⋙ (F).toEssImage := by rfl

local notation "τ" => eqToIso (transverseComparison_functor hq hu hb hy c hI hv hb' hy' c' hJ)
local notation "α" => Equivalence.funInvIdAssoc e (Functor.toEssImage G)

variable {X Y : RayModule.{u, u} o h q v}

/-- On realized objects the comparison acts on arrows by restricting
to the old torus coordinates and extending in the new ones. -/
theorem transverseComparison_map (u : (F).toEssImage.obj X ⟶ (F).toEssImage.obj Y) :
    (α).inv.app X ≫ (τ).inv.app _ ≫ (T).functor.map u ≫ (τ).hom.app _ ≫ (α).hom.app Y =
      (G).toEssImage.map ((fullyFaithfulTransverseFunctor hq hu hb hy c hI hv).preimage u.hom) := by
  rw [NatIso.naturality_1_assoc (τ)]
  let g := (fullyFaithfulTransverseFunctor hq hu hb hy c hI hv).preimage u.hom
  have he : (F).toEssImage.map g = u := by
    apply ObjectProperty.hom_ext
    exact (fullyFaithfulTransverseFunctor hq hu hb hy c hI hv).map_preimage u.hom
  change _ = (G).toEssImage.map g
  rw [← he]
  exact NatIso.naturality_1 (α) g

local notation "β(" i ")" => Equivalence.inverseCompObjIso e (Functor.toEssImage G) i

/-- With arbitrary identifications on the essential image, transition
preserves the full filtered intertwiner. -/
theorem preimage_transverseComparison_map
    {P Q : (F).EssImageSubcategory}
    (i : (F).toEssImage.obj X ≅ P) (j : (F).toEssImage.obj Y ≅ Q) (u : P ⟶ Q) :
    (fullyFaithfulTransverseFunctor hq hu hb' hy' c' hJ hv).preimage
      ((β(i)).hom ≫ (τ).inv.app _ ≫ (T).functor.map u ≫ (τ).hom.app _ ≫ (β(j)).inv).hom =
    (fullyFaithfulTransverseFunctor hq hu hb hy c hI hv).preimage (i.hom ≫ u ≫ j.inv).hom := by
  have h := transverseComparison_map hq hu hb hy c hI hv hb' hy' c' hJ (i.hom ≫ u ≫ j.inv)
  rw [NatIso.naturality_1_assoc (τ)] at h ⊢
  rw [Equivalence.inverseCompObjIso_hom, Equivalence.inverseCompObjIso_inv]
  change (fullyFaithfulTransverseFunctor hq hu hb' hy' c' hJ hv).preimage
    (((α).inv.app X ≫ ((e).inverse ⋙ (G).toEssImage).map i.hom) ≫
      ((e).inverse ⋙ (G).toEssImage).map u ≫
      ((e).inverse ⋙ (G).toEssImage).map j.inv ≫ (α).hom.app Y).hom = _
  rw [Category.assoc]
  simp only [Functor.map_comp, Category.assoc] at h
  erw [h]
  exact (fullyFaithfulTransverseFunctor hq hu hb' hy' c' hJ hv).preimage_map _

end QPainleve.IntegralTorus.RayModule
