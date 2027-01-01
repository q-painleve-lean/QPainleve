/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Algebraization
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Maps

/-!
# Twisting the algebraization of cyclic cuts

A simultaneous translation by multiples of the periods can be undone
by a twist. The comparison is the identity in the Laurent coordinates
after trivializing the twist on the open torus.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory MonoidalCategory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.LaurentSeries
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

variable (R : Type u) [CommRing R]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)
local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable {M : (projectiveLine R).Modules}
    {ι : Fin 2 → Type*} [∀ i, Finite (ι i)] {A : ∀ i, ι i → Type*}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]
    [∀ i j, Module R⟦X⟧ (A i j)] [∀ i j, Module R⸨X⸩ (A i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (A i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (A i j)]
    {L : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A i j)}
    {p : ∀ i, ι i → Rˣ} {F : ∀ i j, A i j ≃ₗ[R] A i j}
    {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {t : ∀ i j, Fin (r i j) → R} {d : ∀ i j, Fin (r i j) → ℕ}
    (D : ∀ i j, CyclicEndFlag (p i j) (F i j) (m i j) (a i j) (t i j) (d i j) (L i j))
    (π : ∀ i, torusExpansionModule R M i ≃ₗ[R⸨X⸩] ∀ j, A i j)
    (k : ∀ i, ι i → ℤ) (s : ∀ i j, Fin (r i j + 1))

variable [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]

local notation "C(" l "," v ")" => cutPolynomialLattices R D π l v
local notation "E(" l "," v ")" =>
  ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle C(l,v))

local notation "deg(" b "," c ")" => fun i j ↦ k i j + m i j * ite (i = (0 : Fin 2)) b c

variable (b c : ℤ)

/-- Removing full local periods is multiplication by a Laurent monomial
on the polynomial chart, with opposite exponents on the two charts. -/
theorem image_cutPolynomialLattices_chart_add_mul_period (i : Fin 2) :
    (fun z ↦ (T (if i = 0 then -b else c) : R[T;T⁻¹]) • z) ''
      ((C(deg(b,c),s)).chart i : Set Γ(M, U(R))) =
        ((C(k,s)).chart i : Set Γ(M, U(R))) := by
  let n := if i = 0 then -b else c
  ext x
  rw [Set.mem_image_iff_of_inverse (g := fun z ↦ (T (-n) : R[T;T⁻¹]) • z)
    (fun y ↦ by
      change (T (-n) : R[T;T⁻¹]) • ((T n : R[T;T⁻¹]) • y) = y
      rw [← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul])
    (fun y ↦ by
      change (T n : R[T;T⁻¹]) • ((T (-n) : R[T;T⁻¹]) • y) = y
      rw [← mul_smul, ← T_add, add_neg_cancel, T_zero, one_smul])]
  simp only [SetLike.mem_coe, ← torusExpansion_mem_formalLatticeEquiv_iff,
    formalLatticeEquiv_cutPolynomialLattices, ← ProjectiveLattice.mem_toSubmodule]
  rw [cutLattice_add_mul_period R D π k s i (fun z ↦ if z = 0 then b else c),
    laurentModule_T_smul R M]
  erw [mem_pointwise_smul_iff_inv_smul_mem
      (g := (unitX : R⸨X⸩ˣ) ^ (if i = 0 then b else c))]
  have he : torusExpansion R M i
      (affineCoordinateUnit R (V := U(R)) inf_le_left inf_le_right ^ (-n) • x) =
      (unitX : R⸨X⸩ˣ) ^ (if i = 0 then b else c) • torusExpansion R M i x := by
    rw [← torusExpansion_T_smul]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp [n, torusCoordinateAlgEquiv_zero_T, Units.smul_def]
    · simp [n, torusCoordinateAlgEquiv_one_T, Units.smul_def]
  rw [he, inv_smul_smul]

variable (l : ∀ i, ι i → ℤ)
    (hl : ∀ i j, l i j = k i j + m i j * (if i = 0 then b else c))

include hl in
/-- The twist by `b[0]+c[∞]` removes `b` periods at zero and `c` at
infinity, keeping every intermediate flag position fixed. -/
def cutTwistIso : E(l,s) ⊗ 𝒪(b + c) ≅ E(k,s) := by
  have hd : l = deg(b,c) := funext fun i ↦ funext (hl i)
  apply (C(l,s)).twistIso C(k,s) (LinearEquiv.refl _ _) b c
  · simpa only [hd, ite_true, LinearEquiv.refl_apply] using
      image_cutPolynomialLattices_chart_add_mul_period R D π k s b c 0
  · simpa only [hd, one_ne_zero, ite_false, LinearEquiv.refl_apply] using
      image_cutPolynomialLattices_chart_add_mul_period R D π k s b c 1

local notation "g(" l ")" => PolynomialLattices.gluedLaurentEquiv C(l,s)
local notation "u" => untwistOnTorus R E(l,s) b c
local notation "φ" => cutTwistIso R D π k s b c l hl

@[simp] theorem gluedLaurentEquiv_cutTwistIso_hom_app (x : Γ(E(l,s) ⊗ 𝒪(b + c), U(R))) :
    g(k) ((φ).hom.app U(R) x) = g(l) (u x) := by
  rw [cutTwistIso, PolynomialLattices.gluedLaurentEquiv_twistIso_hom_app]
  rfl

@[simp] theorem gluedLaurentEquiv_untwistOnTorus_cutTwistIso_inv_app (x : Γ(E(k,s), U(R))) :
    g(l) (u ((φ).inv.app U(R) x)) = g(k) x := by
  rw [← gluedLaurentEquiv_cutTwistIso_hom_app R D π k s b c l hl,
    Iso.modules_inv_hom_id_app_apply]

end QPainleve.ToricQConnection.CyclicEndFlag
