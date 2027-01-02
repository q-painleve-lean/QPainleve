/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Restriction
public import QPainleve.Algebra.QuantumTorus.OperatorsWithSubmodules

/-!
# Full faithfulness of the cyclic expansion functor

A choice of a single translate for each stage gives a faithful record
of all the horizontal maps preserving the flags. Every intertwiner
respecting this record lifts uniquely, including between families with
different graded ranks or scalar values.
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
local notation "J(" i "," j ")" => Fin (r i j + 1)

variable (k : ∀ i j, Fin (r i j + 1) → ℤ)

local notation "labels" => Σ i, Σ j, J(i,j)

/-- Take the quantum torus action on sections with one selected translate
of each flag stage at each end. -/
def stepFunctor :
    CyclicConnection.{u, v, w} q hI m a r ⥤ OperatorsWithSubmodules.{u, u, w} q labels where
  obj E :=
    { carrier := SemimoduleCat.of R H(E)
      operators := A(E)
      bound := fun x ↦ E.step x.1 x.2.1 (k x.1 x.2.1 x.2.2) x.2.2 }
  map f :=
    ⟨f.linear, f.mem_intertwiners, fun x ↦ f.mapsTo_step x.1 x.2.1 (k x.1 x.2.1 x.2.2) x.2.2⟩
  map_id E := OperatorsWithSubmodules.Hom.ext (id_linear E)
  map_comp f g := OperatorsWithSubmodules.Hom.ext (comp_linear f g)

local notation "S" => stepFunctor (q := q) (hI := hI) (m := m) (a := a) k
local notation "Y(" E ")" => Functor.obj S E

variable (E F : CyclicConnection.{u, v, w} q hI m a r)

@[simp] theorem stepFunctor_obj :
    Y(E) = ⟨SemimoduleCat.of R H(E), A(E),
      fun x ↦ E.step x.1 x.2.1 (k x.1 x.2.1 x.2.2) x.2.2⟩ := (rfl)

variable {E F}

@[simp] theorem stepFunctor_map (f : E ⟶ F) :
    (S).map f = eqToHom (stepFunctor_obj k E) ≫
      ⟨f.linear, f.mem_intertwiners,
        fun x ↦ f.mapsTo_step x.1 x.2.1 (k x.1 x.2.1 x.2.2) x.2.2⟩ ≫
      eqToHom (stepFunctor_obj k F).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

@[simp↓] theorem stepFunctor_map_linear (f : E ⟶ F) :
    (eqToHom (stepFunctor_obj k E).symm ≫ (S).map f ≫ eqToHom (stepFunctor_obj k F)).linear =
      f.linear := by
  simp only [stepFunctor_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.assoc, eqToHom_trans, Category.comp_id]

/-- Full faithfulness for any independent choice of translates. The
preimage reconstructs the bundle map and all maps of punctured factors. -/
def fullyFaithfulStepFunctor : (S).FullyFaithful where
  preimage {E F} f :=
    ((E.existsUnique_linear_eq_iff F k f.linear).mpr
      ⟨f.intertwine, fun i j l ↦ f.mapsTo ⟨i, j, l⟩⟩).choose
  map_preimage {E F} f := by
    apply OperatorsWithSubmodules.Hom.ext
    exact ((E.existsUnique_linear_eq_iff F k f.linear).mpr
      ⟨f.intertwine, fun i j l ↦ f.mapsTo ⟨i, j, l⟩⟩).choose_spec.1
  preimage_map {E F} f := by
    apply linear_injective
    exact ((E.existsUnique_linear_eq_iff F k f.linear).mpr
      ⟨f.mem_intertwiners, fun i j l ↦ f.mapsTo_step i j (k i j l) l⟩).choose_spec.1

local notation "ff" => fullyFaithfulStepFunctor (q := q) (hI := hI) (m := m) (a := a) k

instance : (S).Full := (ff).full

instance : (S).Faithful := (ff).faithful

@[simp] theorem fullyFaithfulStepFunctor_preimage_linear (f : Y(E) ⟶ Y(F)) :
    ((ff).preimage f).linear =
      (eqToHom (stepFunctor_obj k E).symm ≫ f ≫ eqToHom (stepFunctor_obj k F)).linear := by
  rw [← stepFunctor_map_linear k ((ff).preimage f), (ff).map_preimage]

end CyclicConnection

end QPainleve.ToricQConnection
