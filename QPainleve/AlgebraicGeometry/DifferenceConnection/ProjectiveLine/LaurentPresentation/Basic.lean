/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Laurent presentations of q-connections

The bijective shift acts on the common Laurent module. Its two polynomial
lattices specify the extension of the bundle across the ends. We impose no
invariance of these lattices under the shift, so that the connection and
its inverse may have poles there.
-/

public noncomputable section

open CategoryTheory LaurentPolynomial

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u v

variable {R : Type u} [CommRing R]

/-- A Laurent module with its two polynomial lattices and a bijective
semilinear shift for the chosen unit. -/
structure LaurentPresentation (q : Rˣ) where
  /-- The module over the open torus in the coordinate at zero. -/
  carrier : ModuleCat.{v} R[T;T⁻¹]
  /-- The polynomial lattices in the two opposite coordinates. -/
  lattices : PolynomialLattices R carrier
  /-- The operator corresponding to the inverse linearization followed on the right
  by pullback of sections. -/
  shift : carrier →ₛₗ[(rescaleEquiv q).toRingEquiv.toRingHom] carrier
  bijective : Function.Bijective shift

namespace LaurentPresentation

variable {q : Rˣ} {X Y Z : LaurentPresentation.{u, v} q}

/-- Laurent-linear intertwiners preserving the two polynomial lattices. -/
@[ext]
structure Hom (X Y : LaurentPresentation.{u, v} q) where
  /-- The map on the common Laurent modules. -/
  linear : X.carrier →ₗ[R[T;T⁻¹]] Y.carrier
  intertwine : Function.Semiconj linear X.shift Y.shift
  mapsTo : ∀ i, Set.MapsTo linear (X.lattices.chart i) (Y.lattices.chart i)

instance : Category (LaurentPresentation.{u, v} q) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ ↦ rfl, fun _ ↦ Set.mapsTo_id _⟩
  comp f g := ⟨g.linear.comp f.linear, g.intertwine.comp_left f.intertwine,
    fun i ↦ (g.mapsTo i).comp (f.mapsTo i)⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.linear = g.linear) : f = g := Hom.ext h

@[simp] theorem id_linear (X : LaurentPresentation.{u, v} q) :
    (𝟙 X : X ⟶ X).linear = LinearMap.id := (rfl)

@[simp] theorem comp_linear (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).linear = g.linear.comp f.linear := (rfl)

variable (e : X.carrier ≃ₗ[R[T;T⁻¹]] Y.carrier)
    (hs : Function.Semiconj e X.shift Y.shift)
    (he : ∀ i, e '' (X.lattices.chart i : Set X.carrier) = Y.lattices.chart i)

/-- A Laurent identification intertwining the shifts and identifying both
lattices gives an isomorphism of presentations. -/
def isoMk : X ≅ Y where
  hom := ⟨e.toLinearMap, hs, fun i ↦ Set.mapsTo_iff_image_subset.mpr (he i).le⟩
  inv := ⟨e.symm.toLinearMap,
    Function.Semiconj.inverse_left hs e.symm_apply_apply e.apply_symm_apply, fun i ↦ by
      rw [← he i]
      exact fun _ hx ↦ (Set.mem_image_iff_of_inverse e.symm_apply_apply
        e.apply_symm_apply).mp hx⟩
  hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply)

@[simp] theorem isoMk_hom_linear :
    (isoMk e hs he).hom.linear = e.toLinearMap := by rfl

@[simp] theorem isoMk_inv_linear :
    (isoMk e hs he).inv.linear = e.symm.toLinearMap := by rfl

/-- An isomorphism of presentations takes each lattice onto the corresponding one. -/
@[simp] theorem image_hom_linear_chart (φ : X ≅ Y) (i : Fin 2) :
    φ.hom.linear '' (X.lattices.chart i : Set X.carrier) = Y.lattices.chart i := by
  refine Set.Subset.antisymm (φ.hom.mapsTo i).image_subset fun y hy ↦
    ⟨_, φ.inv.mapsTo i hy, ?_⟩
  have h := congrArg Hom.linear φ.inv_hom_id
  rw [comp_linear, id_linear] at h
  exact LinearMap.congr_fun h y

/-- A specified Laurent equivalence lifts precisely when it intertwines
the operators and identifies the two pairs of polynomial lattices. -/
theorem existsUnique_iso_iff :
    (∃! φ : X ≅ Y, φ.hom.linear = e.toLinearMap) ↔
      Function.Semiconj e X.shift Y.shift ∧
        ∀ i, e '' (X.lattices.chart i : Set X.carrier) = Y.lattices.chart i := by
  constructor
  · rintro ⟨φ, hφ, -⟩
    have hu := φ.hom.intertwine
    have hi := image_hom_linear_chart φ
    rw [hφ] at hu hi
    exact ⟨hu, hi⟩
  · rintro ⟨h, h'⟩
    refine ⟨isoMk e h h', isoMk_hom_linear e h h', fun ψ hψ ↦ ?_⟩
    exact Iso.ext (hom_ext (hψ.trans (isoMk_hom_linear e h h').symm))

end LaurentPresentation

end TauCeti.AlgebraicGeometry.projectiveLine
