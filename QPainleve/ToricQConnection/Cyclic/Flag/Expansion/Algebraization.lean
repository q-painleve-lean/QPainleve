/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Algebraization.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Twist
public import QPainleve.Algebra.Module.ProjectiveLattice.Pi
public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic

/-!
# Algebraization of simultaneous cyclic cuts at both ends

Fix a decomposition of each punctured module. A degree and a flag position
can be chosen independently on every ray. The induced polynomial pair is
characterized by the corresponding tests on actual sections. Twisting
the resulting bundle changes each local degree by a multiple of its own
period. In particular we can undo the shift by one full period at infinity.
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

/-- The selected stages regarded as a single formal bound by the
decomposition of the punctured module. -/
def cutLattice (i : Fin 2) :
    ProjectiveLattice R⟦X⟧ R⸨X⸩ (torusExpansionModule R M i) :=
  (ProjectiveLattice.pi fun j ↦ (D i j).lattice (k i j) (s i j)).map (π i).symm

@[simp] theorem mem_cutLattice (i : Fin 2) (x : torusExpansionModule R M i) :
    x ∈ cutLattice R D π k s i ↔ ∀ j, π i x j ∈ (D i j).lattice (k i j) (s i j) := by
  simp only [cutLattice, ProjectiveLattice.mem_map, LinearEquiv.symm_symm,
    ProjectiveLattice.mem_pi]

/-- In punctured coordinates a cut is the product of its chosen stages. -/
@[simp] theorem image_cutLattice (i : Fin 2) :
    π i '' (cutLattice R D π k s i) =
      Set.pi Set.univ (fun j ↦ ((D i j).lattice (k i j) (s i j) : Set (A i j))) := by
  ext x
  simp only [Set.mem_image, (π i).symm.surjective.exists, LinearEquiv.apply_symm_apply,
    SetLike.mem_coe, mem_cutLattice, exists_eq_right,
    Set.mem_pi, Set.mem_univ, forall_const]

/-- Translation of every factor by the corresponding multiple of its
own period is a single shift of the joint formal lattice. -/
theorem cutLattice_add_mul_period (i : Fin 2) (n : Fin 2 → ℤ) :
    (cutLattice R D π (fun e j ↦ k e j + m e j * n e) s i).toSubmodule =
      (unitX : R⸨X⸩ˣ) ^ n i • (cutLattice R D π k s i).toSubmodule := by
  ext x
  erw [mem_pointwise_smul_iff_inv_smul_mem (g := (unitX : R⸨X⸩ˣ) ^ n i),
    ProjectiveLattice.mem_toSubmodule, ProjectiveLattice.mem_toSubmodule,
    mem_cutLattice, mem_cutLattice, Units.smul_def, (π i).map_smul]
  refine forall_congr' fun j ↦ ?_
  erw [← ProjectiveLattice.mem_toSubmodule, lattice_add_mul_period,
    mem_pointwise_smul_iff_inv_smul_mem (g := (unitX : R⸨X⸩ˣ) ^ n i),
    ProjectiveLattice.mem_toSubmodule]

variable [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]

/-- The polynomial lattices whose gluing realizes the given stages at both
ends. The common module is unchanged. -/
def cutPolynomialLattices : PolynomialLattices R Γ(M, U(R)) :=
  (formalLatticeEquiv R M).symm (cutLattice R D π k s)

theorem cutPolynomialLattices_def :
    cutPolynomialLattices R D π k s = (formalLatticeEquiv R M).symm (cutLattice R D π k s) := by rfl

local notation "C(" l "," v ")" => cutPolynomialLattices R D π l v
local notation "E(" l "," v ")" =>
  ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle C(l,v))

@[simp] theorem mem_cutPolynomialLattices_chart (i : Fin 2) (x : Γ(M, U(R))) :
    x ∈ (C(k,s)).chart i ↔
      ∀ j, π i (torusExpansion R M i x) j ∈ (D i j).lattice (k i j) (s i j) := by
  simp only [cutPolynomialLattices, mem_formalLatticeEquiv_symm_chart, mem_cutLattice]

@[simp] theorem formalLatticeEquiv_cutPolynomialLattices :
    formalLatticeEquiv R M C(k,s) = cutLattice R D π k s :=
  (formalLatticeEquiv R M).apply_symm_apply _

/-- Inclusion of the actual polynomial charts detects every factor
inclusion at that end, including when some of the ranks vanish. -/
@[simp] theorem cutPolynomialLattices_chart_le_iff
    {L' : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A i j)}
    {p' : ∀ i, ι i → Rˣ} {F' : ∀ i j, A i j ≃ₗ[R] A i j}
    {m' r' : ∀ i, ι i → ℕ} {a' : ∀ i, ι i → ℤ}
    {t' : ∀ i j, Fin (r' i j) → R} {d' : ∀ i j, Fin (r' i j) → ℕ}
    (E : ∀ i j, CyclicEndFlag (p' i j) (F' i j) (m' i j) (a' i j) (t' i j) (d' i j) (L' i j))
    (l : ∀ i, ι i → ℤ) (v : ∀ i j, Fin (r' i j + 1)) (i : Fin 2) :
    (C(k,s)).chart i ≤ (cutPolynomialLattices R E π l v).chart i ↔
      ∀ j, (D i j).lattice (k i j) (s i j) ≤ (E i j).lattice (l i j) (v i j) := by
  have he : cutLattice R D π k s i ≤ cutLattice R E π l v i ↔
      ∀ j, (D i j).lattice (k i j) (s i j) ≤ (E i j).lattice (l i j) (v i j) := by
    rw [cutLattice, cutLattice, ProjectiveLattice.map_le_map_iff, ProjectiveLattice.pi_le_pi_iff]
  rw [← he, cutPolynomialLattices, cutPolynomialLattices,
    formalLatticeEquiv_symm_chart_le_iff]

local notation "g" => PolynomialLattices.gluedSectionsEquiv R C(k,s)
local notation "u(" b "," c ")" => untwistOnTorus R E(k,s) b c
local notation "e(" b "," c ")" => LinearEquiv.trans u(b,c) g

/-- After twisting by `b[0]+c[∞]`, each degree is reduced by the
corresponding multiple of the period at that end. The statement concerns
the formal charts of the algebraized bundle itself. -/
theorem map_formalChart_cutPolynomialLattices_twist (b c : ℤ) (i : Fin 2) :
    (formalChart R (E(k,s) ⊗ 𝒪(b + c)) i).map
      ((torusExpansionMap R i (e(b,c)).toLinearMap).restrictScalars R⟦X⟧) =
      (cutLattice R D π (fun z j ↦
        k z j + m z j * (if z = 0 then -b else -c)) s i).toSubmodule := by
  rw [LinearEquiv.coe_trans, torusExpansionMap_comp, LinearMap.restrictScalars_comp,
    Submodule.map_comp, map_formalChart_untwistOnTorus,
    cutLattice_add_mul_period R D π k s i (fun z ↦ if z = 0 then -b else -c)]
  have h : (formalChart R E(k,s) i).map
      ((torusExpansionMap R i (g).toLinearMap).restrictScalars R⟦X⟧) =
      (cutLattice R D π k s i).toSubmodule :=
    map_formalChart_gluedSectionsEquiv R (cutLattice R D π k s) i
  rw [← h]
  let f := torusExpansionMap R i (g).toLinearMap
  let z := (unitX : R⸨X⸩ˣ) ^ (if i = 0 then -b else -c)
  exact (smul_map_restrictScalars_of_forall (S := R⟦X⟧)
    (f.restrictScalars R⟦X⟧) z z (fun x ↦ (f.map_smul _ x).symm)
    (formalChart R E(k,s) i)).symm

variable [M.IsQuasicoherent]
    (hinj : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))

include hinj in
/-- The prescribed identification on the torus recovers the original sheaf
from a twisted cut exactly when the formal charts match the shifted stages. -/
theorem existsUnique_iso_cutPolynomialLattices_twist_iff (b c : ℤ) :
    (∃! φ : E(k,s) ⊗ 𝒪(b + c) ≅ M, φ.hom.appₗ U(R) = (e(b,c)).toLinearMap) ↔
      ∀ i x, x ∈ formalChart R M i ↔ ∀ j, π i x j ∈
        (D i j).lattice (k i j + m i j * (if i = 0 then -b else -c)) (s i j) := by
  have ht := isFiniteLocallyFree_tensor_twistingSheaf R (C(k,s)).bundle.property (b + c)
  have := ht.2
  rw [existsUnique_iso_appₗ_inf_eq_iff_map_formalChart_eq R
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R ht) hinj]
  refine forall_congr' fun i ↦ ?_
  rw [map_formalChart_cutPolynomialLattices_twist, eq_comm, SetLike.ext_iff]
  simp only [ProjectiveLattice.mem_toSubmodule, mem_cutLattice]

local notation "k₀" => fun i j ↦ ite (i = (0 : Fin 2)) (0 : ℤ) (m i j : ℤ)
local notation "s₀" => fun i j ↦ Fin.last (r i j)
local notation "E₀" => E(k₀,s₀)
local notation "g₀" => PolynomialLattices.gluedSectionsEquiv R C(k₀,s₀)
local notation "u₀" => untwistOnTorus R E₀ 0 1

include hinj in
/-- The extra period at infinity corresponds to using the lattice
`X⁻¹ Mᵨ` on that side. The positive side uses `Mᵨ` itself. -/
theorem existsUnique_iso_cutPolynomialLattices_infty_iff :
    (∃! φ : E₀ ⊗ 𝒪(1) ≅ M, φ.hom.appₗ U(R) = ((u₀).trans (g₀)).toLinearMap) ↔
      ∀ i x, x ∈ formalChart R M i ↔ ∀ j, π i x j ∈ L i j := by
  refine (existsUnique_iso_cutPolynomialLattices_twist_iff R D π k₀ s₀ hinj 0 1).trans ?_
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i = 0 <;> simp [hi]

variable (hL : ∀ i x, x ∈ formalChart R M i ↔ ∀ j, π i x j ∈ L i j)

/-- Recover the given bundle as `E(∞)` from the cuts supplied by
the cyclic decomposition of its two formal charts. -/
def recoveryIso : E₀ ⊗ 𝒪(1) ≅ M :=
  ((existsUnique_iso_cutPolynomialLattices_infty_iff R D π hinj).mpr hL).exists.choose

@[simp] theorem recoveryIso_hom_appₗ :
    (recoveryIso R D π hinj hL).hom.appₗ U(R) = ((u₀).trans (g₀)).toLinearMap :=
  ((existsUnique_iso_cutPolynomialLattices_infty_iff R D π hinj).mpr hL).exists.choose_spec

@[simp] theorem recoveryIso_hom_app (x : Γ(E₀ ⊗ 𝒪(1), U(R))) :
    (recoveryIso R D π hinj hL).hom.app U(R) x =
      (C(k₀,s₀)).gluedLaurentEquiv (u₀ x) := by
  rw [← Hom.appₗ_apply, recoveryIso_hom_appₗ, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, PolynomialLattices.gluedSectionsEquiv_apply]

@[simp] theorem recoveryIso_inv_app (x : Γ(M, U(R))) :
    (recoveryIso R D π hinj hL).inv.app U(R) x =
      (u₀).symm ((C(k₀,s₀)).gluedLaurentEquiv.symm x) := by
  rw [LinearEquiv.eq_symm_apply, LinearEquiv.eq_symm_apply,
    ← recoveryIso_hom_app R D π hinj hL]
  simp

@[simp] theorem recoveryIso_inv_appₗ :
    (recoveryIso R D π hinj hL).inv.appₗ U(R) = ((u₀).trans (g₀)).symm.toLinearMap := by
  ext x
  simp only [Hom.appₗ_apply, recoveryIso_inv_app, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_trans_apply, PolynomialLattices.gluedSectionsEquiv_symm_apply]

end QPainleve.ToricQConnection.CyclicEndFlag
