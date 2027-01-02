/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.Expansion
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.Relative
public import QPainleve.ToricQConnection.Cyclic.Flag.Factor
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Preimage
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Splitting

/-!
# Relative q-connections with cyclic flags at both ends

In a fixed torus coordinate we retain the decomposition of each punctured
completion, with its lattice and ordered cyclic flag on each factor.
The Laurent modules and flags are allowed to vary. No basis is chosen.
The expansion steps on sections include all the intermediate stages.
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

/-- A relative q-connection on the projective line, with cyclic flags on
the factors of the two ends. The product coordinates identify the given
formal charts with the products of the reference lattices. The parameter
is inverted at infinity, where the local coordinate is the reciprocal. -/
structure CyclicConnection (q : Rˣ) (hI : I.support.compl = U)
    (m : ∀ i, ι i → ℕ) (a : ∀ i, ι i → ℤ) (r : ∀ i, ι i → ℕ) where
  /-- The bundle with its horizontal structure on the torus. -/
  connection : RelativeDifferenceConnection (qShift R q).hom I
  /-- Labelled punctured factors at zero and infinity. -/
  factor : ∀ i j, CyclicFactor.{u, v} (if i = 0 then q else q⁻¹) (m i j) (a i j) (r i j)
  /-- The simultaneous decomposition at each end. -/
  decomp : ∀ i, torusExpansionModule R connection.sheaf.obj i ≃ₗ[R⸨X⸩]
    ∀ j, (factor i j).carrier
  chart : ∀ i x, x ∈ formalChart R connection.sheaf.obj i ↔
    ∀ j, decomp i x j ∈ (factor i j).lattice
  horizontal : ∀ i j x, decomp i (torusExpansion R connection.sheaf.obj i
    ((torusAction R q hI connection).F.val x)) j =
      (factor i j).shift (decomp i (torusExpansion R connection.sheaf.obj i x) j)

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

variable (E : CyclicConnection.{u, v, w} q hI m a r) (i : Fin 2) (j : ι i)

/-- The projection of the punctured completion onto one labelled factor. -/
def projection : torusExpansionModule R M(E) i →ₗ[R⸨X⸩] V(E,i,j) :=
  (LinearMap.proj j).comp (E.decomp i).toLinearMap

@[simp] theorem projection_apply (x : torusExpansionModule R M(E) i) :
    E.projection i j x = E.decomp i x j := by rfl

theorem projection_surjective : Function.Surjective (E.projection i j) :=
  (LinearMap.proj_surjective (R := R⸨X⸩) j).comp (E.decomp i).surjective

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

/-- Expansion of a torus section at a single labelled factor. -/
def expansion : H(E) →ₗ[R] V(E,i,j) := by
  let := laurentModuleAt R M(E) i
  have := isScalarTower_laurentModule R M(E) i
  exact ((E.projection i j).restrictScalars R).comp ((torusExpansion R M(E) i).restrictScalars R)

@[simp] theorem expansion_apply (x : H(E)) :
    E.expansion i j x = E.decomp i (torusExpansion R M(E) i x) j := by rfl

theorem semiconj_expansion :
    Function.Semiconj (E.expansion i j) A(E).F.val F(E,i,j) :=
  fun x ↦ by rw [expansion_apply, expansion_apply, E.horizontal]

open scoped TorusAtZero

local notation "aff" => IsAffineOpen.inf (isAffineOpen_basicOpen_coord R 0)
  (isAffineOpen_basicOpen_coord R 1)
local notation "α" => affineSectionsEquiv (σ := Iso.hom (qShift R q)) aff hI
  (sheaf (connection E)) (RelativeDifferenceConnection.iso (connection E))
local notation "op" => Subtype.val (qShiftTorusConnectionEquiv R q M(E) M(E) α)

/-- The equation on torus sections already makes the entire decomposition
horizontal on each punctured completion. -/
theorem semiconj_projection :
    Function.Semiconj (E.projection i j) (semilinearTorusExpansion R q i op) F(E,i,j) := by
  let σ : R⸨X⸩ →+* R⸨X⸩ :=
    (TauCeti.LaurentSeries.rescale (if i = 0 then q else q⁻¹)).toRingEquiv
  let G : V(E,i,j) →ₛₗ[σ] V(E,i,j) :=
    { toFun := F(E,i,j), map_add' := map_add _, map_smul' := (C(E,i,j)).semilinear }
  refine (semiconj_semilinearTorusExpansion_iff R q i op G (E.projection i j)).mpr ?_
  intro x
  have h := E.semiconj_expansion i j x
  erw [torusAction_F_apply, ← qShiftTorusConnectionEquiv_apply] at h
  simp only [projection_apply, expansion_apply] at h ⊢
  exact h

local notation "ε" => ite (i = 0) (1 : ℤ) (-1)

/-- The expansion intertwines both quantum torus generators, using
the inverse coordinate at infinity, and spans its punctured factor. -/
theorem expansion_mem_intertwiners_and_span_eq_top :
    E.expansion i j ∈ A(E).intertwiners
      (Operators.ofRescale (C(E,i,j)).semilinear (s := ε) (by split <;> simp)) ∧
        Submodule.span R⸨X⸩ (Set.range (E.expansion i j)) = ⊤ := by
  rw [torusAction_eq, mem_intertwiners_torusOperatorsEquiv_and_span_eq_top_iff R q i]
  refine ⟨E.projection i j, ⟨⟨fun x ↦ ?_, E.semiconj_projection i j⟩,
    E.projection_surjective i j⟩, ?_⟩
  · rw [projection_apply, expansion_apply]
  · intro π h
    apply (eq_iff_comp_torusExpansion R M(E) i _ _).mpr
    intro x
    rw [h.1.1 x, expansion_apply, projection_apply]

/-- Pull back a translated flag stage to the common module of sections. -/
def step (n : ℤ) (l : J(i,j)) : Submodule R H(E) :=
  (C(E,i,j)).expansionStep (E.expansion i j) n l

theorem step_eq_expansionStep (n : ℤ) (l : J(i,j)) :
    E.step i j n l = (C(E,i,j)).expansionStep (E.expansion i j) n l := by rfl

@[simp] theorem mem_step {n : ℤ} {l : J(i,j)} {x : H(E)} :
    x ∈ E.step i j n l ↔ E.expansion i j x ∈ (C(E,i,j)).lattice n l := by
  rw [step, CyclicEndFlag.mem_expansionStep]

/-- The last stage at degree zero on every factor detects the image
of the polynomial chart. -/
theorem mem_chartRange_iff (x : H(E)) :
    x ∈ chartRange R M(E) i ↔ ∀ j, x ∈ E.step i j 0 (Fin.last (r i j)) := by
  have := E.connection.sheaf.property.2
  rw [← torusExpansion_mem_formalChart_iff, E.chart]
  simp only [mem_step, expansion_apply, CyclicEndFlag.lattice_zero, CyclicEndFlag.stage_last]

/-- All components at one end span simultaneously. The predicate may
describe the end either by equality or by excluding the opposite end. -/
theorem span_range_pi_expansion {p : (Σ k, ι k) → Prop} (hp : ∀ b, p b ↔ b.1 = i) :
    Submodule.span R⸨X⸩ (Set.range (LinearMap.pi
      (φ := fun b : Subtype p ↦ V(E,b.val.1,b.val.2))
      (fun b ↦ E.expansion b.val.1 b.val.2))) = ⊤ :=
  span_range_pi_torusExpansionComponents R (A := fun k j ↦ V(E,k,j)) i
    (E.decomp i).toLinearMap (E.decomp i).surjective hp
    (fun b ↦ E.expansion b.val.1 b.val.2) fun j x ↦ E.expansion_apply i j x

/-- The chart bound is a simultaneous bound on the same fibre of labels. -/
theorem mem_chartRange_iff_forall {p : (Σ k, ι k) → Prop}
    (hp : ∀ b, p b ↔ b.1 = i) (x : H(E)) :
    x ∈ chartRange R M(E) i ↔ ∀ b, p b →
      x ∈ (E.factor b.1 b.2).flag.expansionStep (E.expansion b.1 b.2) 0
        (Fin.last (r b.1 b.2)) := by
  rw [E.mem_chartRange_iff]
  simp only [hp, Sigma.forall, step_eq_expansionStep]
  constructor
  · rintro h _ j rfl
    exact h j
  · exact fun h j ↦ h i j rfl

end CyclicConnection

end QPainleve.ToricQConnection
