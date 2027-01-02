/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Basic
import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.Restriction
import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Factorization

/-!
# Morphisms of q-connections with cyclic flags

A horizontal map preserves the decomposition if it induces maps on
the labelled factors. The maps are determined by the horizontal map.
Only preservation of the stages at degree zero enters the definition.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection

universe u v w

variable {R : Type u} [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

variable {I : (projectiveLine R).IdealSheafData}
    {ι : Fin 2 → Type w} {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
variable {q : Rˣ} {hI : I.support.compl =
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1)}

namespace CyclicConnection

local notation "M(" E ")" => ObjectProperty.FullSubcategory.obj (sheaf (connection E))
local notation "H(" E ")" => Γ(M(E), U)
local notation "A(" E ")" => torusAction R q hI (connection E)
local notation "V(" E "," i "," j ")" => CyclicFactor.carrier (factor E i j)
local notation "F(" E "," i "," j ")" => CyclicFactor.shift (factor E i j)
local notation "C(" E "," i "," j ")" => CyclicFactor.flag (factor E i j)
local notation "J(" i "," j ")" => Fin (r i j + 1)

variable {E F G : CyclicConnection.{u, v, w} q hI m a r}

local notation "res(" f ")" => AlgebraicGeometry.Scheme.Modules.Hom.appₗ f U
local notation "lin(" f ")" => LinearMap.restrictScalars R (res(f))
local notation "pr(" E "," i "," j ")" => projection E i j

/-- A horizontal map preserving the labelled decompositions and flags.
The factor maps need not be invertible. -/
structure Hom (E F : CyclicConnection.{u, v, w} q hI m a r) where
  /-- The underlying horizontal bundle map. -/
  hom : E.connection ⟶ F.connection
  /-- Induced maps between the labelled punctured factors. -/
  factorMap : ∀ i j, V(E,i,j) →ₗ[R⸨X⸩] V(F,i,j)
  comm : ∀ i j, (factorMap i j).comp pr(E,i,j) =
    (pr(F,i,j)).comp (torusExpansionMap R i res(hom.hom.hom.hom))
  mapsTo : ∀ i j l, Set.MapsTo (factorMap i j) ((C(E,i,j)).stage l) ((C(F,i,j)).stage l)

@[ext] theorem Hom.ext {f g : Hom E F} (h : f.hom = g.hom) : f = g := by
  have he : f.factorMap = g.factorMap := by
    funext i j
    apply (LinearMap.cancel_right (E.projection_surjective i j)).mp
    rw [f.comm, g.comm, h]
  cases f
  cases g
  congr

instance : Category (CyclicConnection.{u, v, w} q hI m a r) where
  Hom := Hom
  id E :=
    { hom := 𝟙 _
      factorMap := fun _ _ ↦ LinearMap.id
      comm := fun i j ↦ by
        have h : res((𝟙 E.connection : E.connection ⟶ E.connection).hom.hom.hom) =
            LinearMap.id := AlgebraicGeometry.Scheme.Modules.Hom.appₗ_id M(E) U
        rw [h, torusExpansionMap_id, LinearMap.id_comp, LinearMap.comp_id]
      mapsTo := fun _ _ _ ↦ Set.mapsTo_id _ }
  comp {E F G} f g :=
    { hom := f.hom ≫ g.hom
      factorMap := fun i j ↦ (g.factorMap i j).comp (f.factorMap i j)
      comm := fun i j ↦ by
        have h : res((f.hom ≫ g.hom).hom.hom.hom) =
            (res(g.hom.hom.hom.hom)).comp res(f.hom.hom.hom.hom) :=
          AlgebraicGeometry.Scheme.Modules.Hom.appₗ_comp f.hom.hom.hom.hom g.hom.hom.hom.hom U
        rw [h, torusExpansionMap_comp, LinearMap.comp_assoc, f.comm,
          ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]
      mapsTo := fun i j l ↦ (g.mapsTo i j l).comp (f.mapsTo i j l) }
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

@[simp] theorem id_hom (E : CyclicConnection.{u, v, w} q hI m a r) :
    (𝟙 E : E ⟶ E).hom = 𝟙 E.connection := (rfl)

@[simp] theorem comp_hom (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).hom = f.hom ≫ g.hom := (rfl)

@[simp] theorem id_factorMap (E : CyclicConnection.{u, v, w} q hI m a r) (i : Fin 2) (j : ι i) :
    (𝟙 E : E ⟶ E).factorMap i j = LinearMap.id := (rfl)

@[simp] theorem comp_factorMap (f : E ⟶ F) (g : F ⟶ G) (i : Fin 2) (j : ι i) :
    (f ≫ g).factorMap i j = (g.factorMap i j).comp (f.factorMap i j) := (rfl)

/-- Forget the cyclic flags, retaining the relative q-connection. -/
def forget : CyclicConnection.{u, v, w} q hI m a r ⥤
    RelativeDifferenceConnection (qShift R q).hom I where
  obj := connection
  map f := f.hom

@[simp] theorem forget_obj (E : CyclicConnection.{u, v, w} q hI m a r) :
    forget.obj E = E.connection := (rfl)

@[simp] theorem forget_map (f : E ⟶ F) :
    forget.map f = eqToHom (forget_obj E) ≫ f.hom ≫ eqToHom (forget_obj F).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

instance : (forget (q := q) (hI := hI) (m := m) (a := a) (r := r)).Faithful where
  map_injective := Hom.ext

/-- The base-linear map on torus sections. -/
def Hom.linear (f : E ⟶ F) : H(E) →ₗ[R] H(F) :=
  lin(f.hom.hom.hom.hom)

theorem Hom.linear_eq (f : E ⟶ F) : f.linear = lin(f.hom.hom.hom.hom) := by rfl

@[simp] theorem Hom.linear_apply (f : E ⟶ F) (x : H(E)) :
    f.linear x = f.hom.hom.hom.hom.app U x :=
  AlgebraicGeometry.Scheme.Modules.Hom.appₗ_apply _ _ _

theorem Hom.mem_intertwiners (f : E ⟶ F) :
    f.linear ∈ A(E).intertwiners A(F) :=
  (comm_iff_mem_intertwiners_torusAction R q hI E.connection F.connection _).mp
    (RelativeDifferenceConnection.comm f.hom)

theorem linear_injective : Function.Injective (Hom.linear (E := E) (F := F)) := by
  intro f g h
  apply Hom.ext
  apply (torusHomEquiv R q hI E.connection F.connection).injective
  apply Subtype.ext
  rw [torusHomEquiv_apply, torusHomEquiv_apply]
  exact h

@[simp] theorem id_linear (E : CyclicConnection.{u, v, w} q hI m a r) :
    (𝟙 E : E ⟶ E).linear = LinearMap.id := by
  ext x
  rw [Hom.linear_apply, id_hom]
  rfl

@[simp] theorem comp_linear (f : E ⟶ F) (g : F ⟶ G) :
    (f ≫ g).linear = g.linear.comp f.linear := by
  ext x
  simp only [Hom.linear_apply, comp_hom, LinearMap.comp_apply,
    ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply]

variable (i : Fin 2) (j : ι i)

local notation "c(" E "," F ")" => V(E,i,j) →ₗ[R⸨X⸩] V(F,i,j)

/-- A square with the factor projections can be tested on sections. -/
theorem comp_projection_eq_iff (g : H(E) →ₗ[Γ(P, U)] H(F)) (b : c(E,F)) :
    b.comp pr(E,i,j) = (pr(F,i,j)).comp (torusExpansionMap R i g) ↔
      ∀ x, b (E.expansion i j x) = F.expansion i j (g x) := by
  rw [eq_iff_comp_torusExpansion]
  simp only [LinearMap.comp_apply, torusExpansionMap_torusExpansion,
    projection_apply, expansion_apply]

/-- On sections a factor map acts by expanding after the horizontal map. -/
@[simp↓] theorem Hom.factorMap_expansion (f : E ⟶ F) (x : H(E)) :
    f.factorMap i j (E.expansion i j x) = F.expansion i j (f.linear x) := by
  rw [Hom.linear_eq, LinearMap.restrictScalars_apply]
  exact (comp_projection_eq_iff i j _ _).mp (f.comm i j) x

/-- The factor maps automatically intertwine the two local shifts. -/
theorem Hom.semiconj_factorMap (f : E ⟶ F) :
    Function.Semiconj (f.factorMap i j) F(E,i,j) F(F,i,j) := by
  have hs := ((A(E)).mem_intertwiners_iff _ _).mp f.mem_intertwiners |>.1
  exact CyclicEndFlag.semiconj_of_comp_eq R i (E.projection_surjective i j)
    C(E,i,j) C(F,i,j) (shift := A(E).F.val)
    (fun x ↦ by simpa only [projection_apply, ← expansion_apply] using E.semiconj_expansion i j x)
    (fun x ↦ by simpa only [projection_apply, ← expansion_apply, Function.comp_apply,
      Hom.linear_eq, LinearMap.restrictScalars_apply] using
        (F.semiconj_expansion i j).comp_left hs x)
    (f.comm i j)

/-- Preservation of the original stages implies preservation of all their translates. -/
theorem Hom.mapsTo_lattice (f : E ⟶ F) (n : ℤ) (l : J(i,j)) :
    Set.MapsTo (f.factorMap i j) ((C(E,i,j)).lattice n l) ((C(F,i,j)).lattice n l) :=
  ((C(E,i,j)).mapsTo_lattice_iff C(F,i,j)
    (fun x ↦ (f.factorMap i j).map_smul_of_tower _ x) (f.semiconj_factorMap i j) n l).mpr
      (f.mapsTo i j l)

theorem Hom.mapsTo_step (f : E ⟶ F) (n : ℤ) (l : J(i,j)) :
    Set.MapsTo f.linear (E.step i j n l) (F.step i j n l) := by
  intro x hx
  simp only [SetLike.mem_coe, mem_step] at hx ⊢
  rw [← f.factorMap_expansion]
  exact f.mapsTo_lattice i j n l hx

end CyclicConnection

end QPainleve.ToricQConnection
