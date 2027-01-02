/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.LaurentPresentation.Equivalence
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
open QPainleve.AlgebraicGeometry.projectiveLine
open QPainleve.AlgebraicGeometry.projectiveLine.LaurentPresentation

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

section Formal

variable (K : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (torusExpansionModule R E.sheaf.obj i))

local notation "poly" => Equiv.symm (formalLatticeEquiv R M) K

/-- Keep the Laurent shift of the connection and prescribe its two formal lattices. -/
@[expose] def formalPresentation : LaurentPresentation.{u, u} q :=
  { orig with lattices := (formalLatticeEquiv R M).symm K }

local notation "Y₀" => formalPresentation hI E K

/-- The identity on Laurent sections extends uniquely to a horizontal isomorphism
precisely when the prescribed formal lattices are the charts of the connection. -/
theorem existsUnique_iso_glue_formalPresentation_app_eq_iff :
    (∃! φ : glue q hI Y₀ ≅ E, ∀ x, φ.hom.hom.hom.hom.app U x =
      PolynomialLattices.gluedLaurentEquiv poly x) ↔
      ∀ i, formalChart R M i = (K i).toSubmodule := by
  have := E.sheaf.property.2
  have h := existsUnique_iso_glue_app_eq_iff q hI (X := Y₀) E (LinearEquiv.refl R[T;T⁻¹] H)
  refine h.trans ((and_iff_right (show Function.Semiconj (LinearEquiv.refl R[T;T⁻¹] H)
    (Y₀).shift (orig).shift from fun _ ↦ rfl)).trans ?_)
  refine forall_congr' fun i ↦ ?_
  change id '' ((poly).chart i : Set H) = chartRange R M i ↔ _
  rw [Set.image_id]
  constructor
  · intro he
    have hc := toSubmodule_formalLatticeEquiv R M poly i
    rw [Equiv.apply_symm_apply, he, ← formalChart_eq_span] at hc
    exact hc.symm
  · intro he
    ext x
    rw [SetLike.mem_coe, mem_formalLatticeEquiv_symm_chart, ← torusExpansion_mem_formalChart_iff,
      he, ProjectiveLattice.mem_toSubmodule]

end Formal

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
  formalPresentation hI E (cutLattice R D π k s)

local notation "Y" => cutPresentation hI E D π k s
local notation "G" => glue q hI Y
local notation "g" => PolynomialLattices.gluedLaurentEquiv C

@[simp] theorem cutPresentation_lattices : (Y).lattices = C := by rfl

@[simp] theorem cutPresentation_shift : (Y).shift = (orig).shift := by rfl

/-- The identity on the common torus lifts uniquely to a horizontal
isomorphism exactly when both formal charts are the prescribed cuts. -/
theorem existsUnique_iso_glue_cutPresentation_app_eq_iff :
    (∃! φ : G ≅ E, ∀ x, φ.hom.hom.hom.hom.app U x = g x) ↔
      ∀ i x, x ∈ formalChart R M i ↔
        ∀ j, π i x j ∈ (D i j).lattice (k i j) (s i j) := by
  refine (existsUnique_iso_glue_formalPresentation_app_eq_iff hI E
    (cutLattice R D π k s)).trans ?_
  refine forall_congr' fun i ↦ ?_
  rw [SetLike.ext_iff]
  simp only [ProjectiveLattice.mem_toSubmodule, mem_cutLattice]

local notation "forgetQ" => RelativeDifferenceConnection.forget (Iso.hom (qShift R q)) I ⋙
  (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree P))

section Recovery

variable (h : ∀ i x, x ∈ formalChart R E.sheaf.obj i ↔
  ∀ j, π i x j ∈ (D i j).lattice (k i j) (s i j))

/-- The horizontal identification supplied by a match of formal charts. -/
def horizontalRecoveryIso : G ≅ E :=
  ((existsUnique_iso_glue_cutPresentation_app_eq_iff hI E D π k s).mpr h).choose

local notation "φ" => horizontalRecoveryIso hI E D π k s h

@[simp] theorem horizontalRecoveryIso_hom_app (x : Γ((G).sheaf.obj, U)) :
    (φ).hom.hom.hom.hom.app U x = g x :=
  ((existsUnique_iso_glue_cutPresentation_app_eq_iff hI E D π k s).mpr h).choose_spec.1 x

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

/-- For any period shifts and flag positions, the twisted horizontal identification
is the unique bundle recovery inducing the prescribed coordinates on the torus. -/
theorem cutTwistIso_trans_horizontalRecoveryIso_eq
    (h : ∀ i x, x ∈ formalChart R E.sheaf.obj i ↔
      ∀ j, π i x j ∈ (D i j).lattice (k i j) (s i j))
    (b c : ℤ) (l : ∀ i, ι i → ℤ)
    (hl : ∀ i j, l i j = k i j + m i j * (if i = 0 then b else c))
    (ψ : (cutPolynomialLattices R D π l s).bundle.obj ⊗ Proj.twistingSheaf 𝒜 (b + c) ≅ M)
    (hψ : ψ.hom.appₗ U =
      ((untwistOnTorus R (cutPolynomialLattices R D π l s).bundle.obj b c).trans
        (PolynomialLattices.gluedSectionsEquiv R (cutPolynomialLattices R D π l s))).toLinearMap) :
    cutTwistIso R D π k s b c l hl ≪≫
      (forgetQ).mapIso (horizontalRecoveryIso hI E D π k s h) = ψ := by
  have ht := (existsUnique_iso_cutPolynomialLattices_twist_iff R D π l s hinj b c).mpr
    (by
      intro i x
      rw [h i x]
      refine forall_congr' fun j ↦ ?_
      rw [hl, show (if i = 0 then -b else -c) = -(if i = 0 then b else c) by
        split <;> rfl, mul_neg, add_neg_cancel_right])
  refine ht.unique ?_ hψ
  ext x
  erw [Hom.appₗ_apply, Iso.trans_hom, Hom.comp_app_apply]
  change (horizontalRecoveryIso hI E D π k s _).hom.hom.hom.hom.app U _ = _
  erw [horizontalRecoveryIso_hom_app, cutTwistIso,
    PolynomialLattices.gluedLaurentEquiv_twistIso_hom_app, LinearEquiv.refl_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    PolynomialLattices.gluedSectionsEquiv_apply]

/-- After adding one period at infinity and twisting by infinity, the
horizontal reconstruction induces the original bundle recovery map. -/
theorem cutTwistIso_trans_horizontalRecoveryIso :
    cutTwistIso R D π zeroDeg lastPos 0 1 infDeg (by
      intro i j
      by_cases hi : i = 0 <;> simp [hi]) ≪≫
      (forgetQ).mapIso (horizontalRecoveryIso hI E D π zeroDeg lastPos
        (by simpa only [lattice_zero, stage_last] using hL)) =
      recoveryIso R D π hinj hL := by
  refine cutTwistIso_trans_horizontalRecoveryIso_eq hI E D π zeroDeg lastPos
    (by simpa only [lattice_zero, stage_last] using hL) 0 1 infDeg
    (by intro i j; by_cases hi : i = 0 <;> simp [hi]) _ ?_
  exact recoveryIso_hom_appₗ R D π hinj hL

end QPainleve.ToricQConnection.CyclicEndFlag
