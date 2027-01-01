/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.LaurentPresentation.Equivalence
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Twist

/-!
# Horizontal recovery from cyclic cuts

Use the shift of a relative connection on the original Laurent sections,
and replace its two lattices by the simultaneous cuts. The gluing recovers
the connection in the prescribed coordinates exactly when the selected
stages recover the original formal charts.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.projectiveLine.LaurentPresentation

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

variable {R : Type u} [CommRing R] {q : Rˣ}

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "aff" => IsAffineOpen.inf (isAffineOpen_basicOpen_coord R 0)
  (isAffineOpen_basicOpen_coord R 1)

attribute [local instance] Scheme.algebraOfOver

variable {I : (projectiveLine R).IdealSheafData} (hI : I.support.compl =
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))
    (E : RelativeDifferenceConnection (qShift R q).hom I)

open scoped TorusAtZero

local notation "M" => E.sheaf.obj
local notation "H" => Γ(M, U)
local notation "orig" => Functor.obj (restriction q hI) E

local instance : Module.Finite Γ(P, U) H :=
  have := E.sheaf.property.2
  ((M).isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.sheaf.property U aff).1

local instance : Module.Projective Γ(P, U) H :=
  have := E.sheaf.property.2
  ((M).isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.sheaf.property U aff).2

variable {ι : Fin 2 → Type*} [∀ i, Finite (ι i)] {A : ∀ i, ι i → Type*}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]
    [∀ i j, Module R⟦X⟧ (A i j)] [∀ i j, Module R⸨X⸩ (A i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (A i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (A i j)]
    {L : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A i j)}
    {p : ∀ i, ι i → Rˣ} {F : ∀ i j, A i j ≃ₗ[R] A i j}
    {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {t : ∀ i j, Fin (r i j) → R} {d : ∀ i j, Fin (r i j) → ℕ}
    (D : ∀ i j, CyclicEndFlag (p i j) (F i j) (m i j) (a i j) (t i j) (d i j) (L i j))
    (π : ∀ i, torusExpansionModule R E.sheaf.obj i ≃ₗ[R⸨X⸩] ∀ j, A i j)
    (k : ∀ i, ι i → ℤ) (s : ∀ i j, Fin (r i j + 1))

local notation "C" => cutPolynomialLattices R D π k s

/-- The selected pair of lattices with the shift induced by the
original connection on the common Laurent module. -/
@[expose] def cutPresentation : LaurentPresentation.{u, u} q :=
  { orig with lattices := C }

local notation "Y" => cutPresentation hI E D π k s
local notation "G" => glue q hI Y
local notation "g" => PolynomialLattices.gluedLaurentEquiv C

@[simp] theorem cutPresentation_lattices : (Y).lattices = C := by rfl

@[simp] theorem cutPresentation_shift : (Y).shift = (orig).shift := by rfl

/-- The identity on the common torus lifts uniquely to a horizontal
isomorphism exactly when both formal charts are the prescribed cuts. -/
theorem existsUnique_iso_glue_cutPresentation_iff :
    (∃! φ : G ≅ E, ∀ x, φ.hom.hom.hom.hom.app U x = g x) ↔
      ∀ i x, x ∈ formalChart R M i ↔
        ∀ j, π i x j ∈ (D i j).lattice (k i j) (s i j) := by
  have := E.sheaf.property.2
  have h := existsUnique_iso_glue_iff q hI (X := Y) E (LinearEquiv.refl R[T;T⁻¹] H)
  refine h.trans ((and_iff_right (show Function.Semiconj (LinearEquiv.refl R[T;T⁻¹] H)
    (Y).shift (orig).shift from fun _ ↦ rfl)).trans ?_)
  refine forall_congr' fun i ↦ ?_
  change id '' ((C).chart i : Set H) = chartRange R M i ↔ _
  rw [Set.image_id]
  constructor
  · intro he
    have hc := toSubmodule_formalLatticeEquiv R M C i
    rw [formalLatticeEquiv_cutPolynomialLattices, he, ← formalChart_eq_span] at hc
    intro x
    simp only [← hc, ProjectiveLattice.mem_toSubmodule, mem_cutLattice]
  · intro he
    ext x
    rw [SetLike.mem_coe, mem_cutPolynomialLattices_chart, ← he, torusExpansion_mem_formalChart_iff]

local notation "forgetQ" => RelativeDifferenceConnection.forget (Iso.hom (qShift R q)) I ⋙
  (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree P))

section Recovery

variable (h : ∀ i x, x ∈ formalChart R E.sheaf.obj i ↔
  ∀ j, π i x j ∈ (D i j).lattice (k i j) (s i j))

/-- The horizontal identification supplied by a match of formal charts. -/
def horizontalRecoveryIso : G ≅ E :=
  ((existsUnique_iso_glue_cutPresentation_iff hI E D π k s).mpr h).choose

local notation "φ" => horizontalRecoveryIso hI E D π k s h

@[simp] theorem horizontalRecoveryIso_hom_app (x : Γ((G).sheaf.obj, U)) :
    (φ).hom.hom.hom.hom.app U x = g x :=
  ((existsUnique_iso_glue_cutPresentation_iff hI E D π k s).mpr h).choose_spec.1 x

@[simp] theorem horizontalRecoveryIso_inv_app (x : H) :
    (φ).inv.hom.hom.hom.app U x = (g).symm x := by
  erw [LinearEquiv.eq_symm_apply, ← horizontalRecoveryIso_hom_app hI E D π k s h]
  exact Iso.modules_inv_hom_id_app_apply ((forgetQ).mapIso φ) U x

end Recovery

local notation "zeroDeg" => fun (i : Fin 2) (_ : ι i) ↦ (0 : ℤ)
local notation "lastPos" => fun i j ↦ Fin.last (r i j)
local notation "infDeg" => fun i j ↦ ite (i = (0 : Fin 2)) (0 : ℤ) (m i j : ℤ)

variable (hL : ∀ i x, x ∈ formalChart R E.sheaf.obj i ↔ ∀ j, π i x j ∈ L i j)

local instance : (M).IsQuasicoherent :=
  have := E.sheaf.property.2
  inferInstance

local notation "hinj" =>
  injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R E.sheaf.property

/-- After adding one period at infinity and twisting by infinity, the
horizontal reconstruction induces the original bundle recovery map. -/
theorem cutTwistIso_trans_horizontalRecoveryIso :
    cutTwistIso R D π zeroDeg lastPos 0 1 infDeg (by
      intro i j
      by_cases hi : i = 0 <;> simp [hi]) ≪≫
      (forgetQ).mapIso (horizontalRecoveryIso hI E D π zeroDeg lastPos
        (by simpa only [lattice_zero, stage_last] using hL)) =
      recoveryIso R D π hinj hL := by
  apply ((existsUnique_iso_cutPolynomialLattices_infty_iff R D π hinj).mpr hL).unique
  · ext x
    erw [Hom.appₗ_apply, Iso.trans_hom, Hom.comp_app_apply]
    change (horizontalRecoveryIso hI E D π zeroDeg lastPos _).hom.hom.hom.hom.app U _ = _
    erw [horizontalRecoveryIso_hom_app, gluedLaurentEquiv_cutTwistIso_hom_app,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      PolynomialLattices.gluedSectionsEquiv_apply]
  · exact recoveryIso_hom_appₗ R D π hinj hL

end QPainleve.ToricQConnection.CyclicEndFlag
