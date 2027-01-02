/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Morphism
import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Connection

/-!
# Restriction and extension of cyclic connection morphisms

For each labelled factor choose one degree per ordered flag position.
A quantum torus intertwiner extends if and only if it preserves those
steps. The degrees can be chosen independently, and the extension
transports every translate of every stage.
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

local notation "aff" => IsAffineOpen.inf (isAffineOpen_basicOpen_coord R 0)
  (isAffineOpen_basicOpen_coord R 1)
local notation "α(" Z ")" => affineSectionsEquiv (σ := Iso.hom (qShift R q)) aff hI
  (sheaf (connection Z)) (RelativeDifferenceConnection.iso (connection Z))

variable (i : Fin 2) (j : ι i)

local notation "c(" E "," F ")" => V(E,i,j) →ₗ[R⸨X⸩] V(F,i,j)

variable (E F)

/-- A torus intertwiner preserves one translate per stage exactly when
it induces a map of the local factors carrying the entire periodic flag. -/
theorem forall_mapsTo_step_iff {u : H(E) →ₗ[R] H(F)} (hu : u ∈ A(E).intertwiners A(F))
    (k : J(i,j) → ℤ) :
    (∀ l, Set.MapsTo u (E.step i j (k l) l) (F.step i j (k l) l)) ↔
      ∃! b : c(E,F), (∀ x, b (E.expansion i j x) = F.expansion i j (u x)) ∧
        Function.Semiconj b F(E,i,j) F(F,i,j) ∧ ∀ n l,
          Set.MapsTo b ((C(E,i,j)).lattice n l) ((C(F,i,j)).lattice n l) := by
  obtain ⟨hl, hs⟩ := (mem_intertwiners_torusAction_iff R q hI E.connection F.connection u).mp hu
  let g : H(E) →ₗ[Γ(P, U)] H(F) := { toFun := u, map_add' := map_add u, map_smul' := hl }
  have h := CyclicEndFlag.forall_mem_imp_iff_existsUnique_map_lattice R i
    (E.projection_surjective i j) (ρ := F.projection i j) C(E,i,j) C(F,i,j)
    g (shift := A(E).F.val)
    (fun x ↦ by simpa only [projection_apply, ← expansion_apply] using E.semiconj_expansion i j x)
    (fun x ↦ by
      simpa only [projection_apply, ← expansion_apply, Function.comp_apply, g, LinearMap.coe_mk,
        AddHom.coe_mk] using (F.semiconj_expansion i j).comp_left hs x) k
  simp only [comp_projection_eq_iff, projection_apply] at h
  simp only [Set.MapsTo, SetLike.mem_coe, mem_step, expansion_apply] at h ⊢
  exact h

variable (k : ∀ i j, Fin (r i j + 1) → ℤ)

/-- A base-linear map extends uniquely to a horizontal morphism preserving
the ordered cyclic flags if and only if it intertwines both generators and
preserves the indicated translates. No polynomial chart tests are needed. -/
theorem existsUnique_linear_eq_iff (u : H(E) →ₗ[R] H(F)) :
    (∃! f : E ⟶ F, f.linear = u) ↔ u ∈ A(E).intertwiners A(F) ∧
      ∀ i j l, Set.MapsTo u (E.step i j (k i j l) l) (F.step i j (k i j l) l) := by
  constructor
  · rintro ⟨f, rfl, _⟩
    exact ⟨f.mem_intertwiners, fun i j l ↦ f.mapsTo_step i j (k i j l) l⟩
  rintro ⟨hu, ht⟩
  have chart (Z : CyclicConnection.{u, v, w} q hI m a r) (i : Fin 2) (y : H(Z)) :
      y ∈ chartRange R M(Z) i ↔ ∀ j,
        Z.projection i j (torusExpansion R M(Z) i y) ∈ (Z.factor i j).lattice := by
    simpa only [mem_step, expansion_apply, projection_apply, CyclicEndFlag.lattice_zero,
      CyclicEndFlag.stage_last] using Z.mem_chartRange_iff i y
  have shift (Z : CyclicConnection.{u, v, w} q hI m a r) (i : Fin 2) (j : ι i) (x : H(Z)) :
      Z.projection i j (torusExpansion R M(Z) i ((α(Z)).symm (qShiftTorusSections R q M(Z) x))) =
        F(Z,i,j) (Z.projection i j (torusExpansion R M(Z) i x)) := by
    simpa only [projection_apply, expansion_apply, torusAction_F_apply] using
      Z.semiconj_expansion i j x
  have := E.connection.sheaf.property.1
  have := F.connection.sheaf.property.1
  have ext := CyclicEndFlag.forall_mem_imp_iff_existsUnique_horizontal_extension R q
    E.projection_surjective (ρ := F.projection)
    (fun i y ↦ (chart E i y).mp) (fun i y ↦ (chart F i y).mpr)
    (fun i j ↦ C(E,i,j)) (fun i j ↦ C(F,i,j))
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R
      F.connection.sheaf.property)
    α(E) α(F) u (shift E) (shift F) k
  rw [torusAction_eq, torusAction_eq] at hu
  obtain ⟨φ, ⟨hlin, hcomm, hfac⟩, _⟩ := ext.mp ⟨hu, by
    simpa only [Set.MapsTo, SetLike.mem_coe, projection_apply, mem_step, expansion_apply] using ht⟩
  let ψ : E.connection ⟶ F.connection :=
    homMk (ObjectProperty.homMk φ) ((comm_iff_affineSectionsEquiv aff hI
      E.connection F.connection _).mpr hcomm)
  let f : E ⟶ F :=
    { hom := ψ
      factorMap := fun i j ↦ (hfac i j).choose
      comm := fun i j ↦ (hfac i j).choose_spec.1.1
      mapsTo := fun i j l ↦ by
        simpa only [CyclicEndFlag.lattice_zero] using (hfac i j).choose_spec.1.2.2 0 l }
  have hf : f.linear = u := f.linear_eq.trans hlin
  exact ⟨f, hf, fun g' hg' ↦ linear_injective (hg'.trans hf.symm)⟩

end CyclicConnection

end QPainleve.ToricQConnection
