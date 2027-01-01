/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Algebraization
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.AlgebraizationBaseChange
import QPainleve.LinearAlgebra.Pi.Span
import QPainleve.LinearAlgebra.Pi.Semilinear
import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint
import QPainleve.ToricQConnection.Cyclic.Flag.Span
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Pulling back bundles of cyclic cuts

A comparison of torus modules and punctured factors is fixed. For a
change of coefficients to identify the two glued bundles, it is necessary
and sufficient that the selected stages generate their counterparts.
Transporting the same stages through any number of cyclic shifts gives
the same test. No flatness is required.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.LaurentSeries
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "B(" M ")" => Functor.obj (pullback (baseChangeProjection R S)) M

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

open scoped TorusAtZero

variable {M : (projectiveLine R).Modules} {N : (projectiveLine S).Modules}
    {ι : Fin 2 → Type*} [∀ i, Finite (ι i)] {A B : ∀ i, ι i → Type*}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]
    [∀ i j, Module R⟦X⟧ (A i j)] [∀ i j, Module R⸨X⸩ (A i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (A i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (A i j)]
    [∀ i j, AddCommGroup (B i j)] [∀ i j, Module S (B i j)]
    [∀ i j, Module S⟦X⟧ (B i j)] [∀ i j, Module S⸨X⸩ (B i j)]
    [∀ i j, IsScalarTower S S⟦X⟧ (B i j)] [∀ i j, IsScalarTower S⟦X⟧ S⸨X⸩ (B i j)]
    (π : ∀ i, torusExpansionModule R M i ≃ₗ[R⸨X⸩] ∀ j, A i j)
    (ρ : ∀ i, torusExpansionModule S N i ≃ₗ[S⸨X⸩] ∀ j, B i j)
    {L : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A i j)}
    {K : ∀ i j, ProjectiveLattice S⟦X⟧ S⸨X⸩ (B i j)}
    {p : ∀ i, ι i → Rˣ} {q : ∀ i, ι i → Sˣ}
    {F : ∀ i j, A i j ≃ₗ[R] A i j} {G : ∀ i j, B i j ≃ₗ[S] B i j}
    {m r r' : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {t : ∀ i j, Fin (r i j) → R} {d : ∀ i j, Fin (r i j) → ℕ}
    {t' : ∀ i j, Fin (r' i j) → S} {d' : ∀ i j, Fin (r' i j) → ℕ}
    (D : ∀ i j, CyclicEndFlag (p i j) (F i j) (m i j) (a i j) (t i j) (d i j) (L i j))
    (E : ∀ i j, CyclicEndFlag (q i j) (G i j) (m i j) (a i j) (t' i j) (d' i j) (K i j))
    (k : ∀ i, ι i → ℤ) (s : ∀ i j, Fin (r i j + 1)) (v : ∀ i j, Fin (r' i j + 1))

local notation "τ" => algebraMap R⟦X⟧ S⟦X⟧
local notation "C" => cutPolynomialLattices R D π k s
local notation "C'" => cutPolynomialLattices S E ρ k v

/-- In punctured coordinates a cut is the product of its chosen stages. -/
@[simp] theorem image_cutLattice (i : Fin 2) :
    π i '' (cutLattice R D π k s i) =
      Set.pi Set.univ (fun j ↦ ((D i j).lattice (k i j) (s i j) : Set (A i j))) := by
  ext x
  simp only [Set.mem_image, (π i).symm.surjective.exists, LinearEquiv.apply_symm_apply,
    SetLike.mem_coe, mem_cutLattice, exists_eq_right,
    Set.mem_pi, Set.mem_univ, forall_const]

variable (b : ∀ i j, A i j →ₛₗ[algebraMap R⟦X⟧ S⟦X⟧] B i j)
    (hF : ∀ i j x, b i j (F i j x) = G i j (b i j x))

omit [Algebra R S] in
/-- Generation of the entire formal cut detects generation already
in degree zero, even if the two flags have different lengths. -/
theorem span_image_cutLattice_eq_iff (i : Fin 2)
    (c : ∀ j, A i j → B i j) (h0 : ∀ j, c j 0 = 0)
    (hz : ∀ j x, c j ((unitX : R⸨X⸩ˣ) • x) = (unitX : S⸨X⸩ˣ) • c j x)
    (hc : ∀ j x, c j (F i j x) = G i j (c j x))
    (g : torusExpansionModule R M i → torusExpansionModule S N i)
    (hg : ∀ x j, ρ i (g x) j = c j (π i x j)) :
    span S⟦X⟧ (g '' (cutLattice R D π k s i)) =
      (cutLattice S E ρ k v i).toSubmodule ↔
      ∀ j : ι i, span S⟦X⟧ (c j '' ((D i j).stage (s i j)).toSubmodule) =
        ((E i j).stage (v i j)).toSubmodule := by
  let e := (ρ i).restrictScalars S⟦X⟧
  have he : ⇑e.toLinearMap = ρ i := rfl
  have h : (fun x ↦ ρ i (g x)) = Pi.map c ∘ (π i) :=
    funext fun x ↦ funext (hg x)
  rw [← (Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective).eq_iff,
    Submodule.map_span, he, Set.image_image, h, Set.image_comp, image_cutLattice]
  have ht : (cutLattice S E ρ k v i).toSubmodule.map e.toLinearMap =
      Submodule.pi Set.univ (fun j ↦ ((E i j).lattice (k i j) (v i j)).toSubmodule) := by
    apply SetLike.coe_injective
    exact image_cutLattice ρ E k v i
  rw [ht, span_piMap_image_univ_pi_eq_iff _ (fun j ↦ ⟨0, zero_mem _, h0 j⟩)]
  exact forall_congr' fun j ↦ (D i j).span_image_lattice_eq_iff (E i j) (hz j) (hc j) _ _ _

variable
    [Module.Finite Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Projective Γ(projectiveLine R, U(R)) Γ(M, U(R))]
    [Module.Finite Γ(projectiveLine S, U(S)) Γ(N, U(S))]
    [Module.Projective Γ(projectiveLine S, U(S)) Γ(N, U(S))]
    [Module R Γ(N, U(S))] [IsScalarTower R S Γ(N, U(S))]
    {f : Γ(M, U(R)) →ₗ[R] Γ(N, U(S))} (hf : IsBaseChange S f)
    (ht : ∀ x, f ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • f x)
    (hb : ∀ i j x, ρ i (torusExpansion S N i (f x)) j = b i j (π i (torusExpansion R M i x) j))

local notation "V(" L ")" => ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle L)

section

variable {m' : ∀ i, ι i → ℕ} {a' : ∀ i, ι i → ℤ}
    (J : ∀ i j, CyclicEndFlag (q i j) (G i j) (m' i j) (a' i j) (t' i j) (d' i j) (K i j))
    (l : ∀ i, ι i → ℤ) {σ : R⟦X⟧ →+* S⟦X⟧}

local notation "C₂" => cutPolynomialLattices S J ρ l v

omit [Algebra R S] [Module R Γ(N, U(S))] [IsScalarTower R S Γ(N, U(S))] in
open scoped Pointwise in
attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries in
/-- A comparison on sections preserves a chart of simultaneous cuts
exactly when each component respects its own bound. The two cuts can
involve unrelated degrees, slopes and flag positions. -/
theorem mapsTo_cutPolynomialLattices_chart_iff (i : Fin 2)
    {u : Γ(M, U(R)) → Γ(N, U(S))} {c : ∀ j, A i j →ₛₗ[σ] B i j}
    (hc : ∀ x j, ρ i (torusExpansion S N i (u x)) j = c j (π i (torusExpansion R M i x) j)) :
    Set.MapsTo u ((C).chart i) ((C₂).chart i) ↔
      ∀ j, Set.MapsTo (c j) ((D i j).lattice (k i j) (s i j))
        ((J i j).lattice (l i j) (v i j)) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt S N i
  have := isScalarTower_laurentModule R M i
  have := isScalarTower_laurentModule S N i
  let x := ((π i).restrictScalars R).toLinearMap.comp ((torusExpansion R M i).restrictScalars R)
  let y := ((ρ i).restrictScalars S).toLinearMap.comp ((torusExpansion S N i).restrictScalars S)
  have he : Set.range x = π i '' Set.range (torusExpansion R M i) :=
    Set.range_comp (π i) (torusExpansion R M i)
  have hz : (unitX : R⸨X⸩ˣ) • Set.range x = Set.range x := by
    have hu (z) : (unitX : R⸨X⸩ˣ) • π i z = π i ((unitX : R⸨X⸩ˣ) • z) :=
      ((π i).map_smul_of_tower _ z).symm
    rw [he, ← Set.image_smul, Set.image_comm hu, Set.image_smul, unitX_smul_range_torusExpansion]
  have hx : span R⸨X⸩ (Set.range x) = ⊤ := by
    rw [he]
    exact Submodule.span_image_eq_top_of_surjective
      (isBaseChange_torusExpansion R M i).span_range_eq_top (π i).surjective
  have h := mapsTo_jointPreimage_iff (D i) hz hx (J i) (g := y) (u := u) (b := c) hc
    (k i) (s i) (l i) (v i)
  simpa only [Set.MapsTo, SetLike.mem_coe, mem_jointPreimage,
    mem_cutPolynomialLattices_chart] using! h

include ht in
/-- A Laurent map from the original module lifts uniquely from the
pullback of a cut bundle if and only if the given maps on punctured
factors preserve the selected stages. Scalar extension of the target
and compatibility with the shifts are unnecessary for this test. -/
theorem existsUnique_app_pullback_cutPolynomialLattices_iff
    {c : ∀ i j, A i j →ₛₗ[σ] B i j}
    (hc : ∀ i x j, ρ i (torusExpansion S N i (f x)) j = c i j (π i (torusExpansion R M i x) j)) :
    (∃! φ : B(V(C)) ⟶ V(C₂), ∀ x,
      (C₂).gluedLaurentEquiv (φ.app U(S) ((C).pullbackLaurent S x)) = f x) ↔
      ∀ i j, Set.MapsTo (c i j) ((D i j).lattice (k i j) (s i j))
        ((J i j).lattice (l i j) (v i j)) := by
  refine ((C).existsUnique_app_pullbackLaurent_iff S ht C₂).trans ?_
  exact forall_congr' fun i ↦
    mapsTo_cutPolynomialLattices_chart_iff S π ρ D k s v J l i (u := f) (c := c i) (hc i)

end

include hF hb hf ht

/-- A single pair of polynomial charts detects whether each selected
stage generates the target after extension of coefficients. No base
change hypothesis is needed on the individual punctured factors. -/
theorem baseChange_cutPolynomialLattices_eq_iff :
    (C).baseChange S hf ht = C' ↔
      ∀ i j, span S⟦X⟧ ((fun x ↦ b i j x) '' ((D i j).stage (s i j)).toSubmodule) =
        ((E i j).stage (v i j)).toSubmodule := by
  let g (i : Fin 2) : torusExpansionModule R M i →ₛₗ[τ] torusExpansionModule S N i :=
    (LinearEquiv.arrowCongr ((π i).restrictScalars R⟦X⟧) ((ρ i).restrictScalars S⟦X⟧)).symm
      (LinearMap.piMapₛₗ (b i))
  have he (i x j) : ρ i (g i x) j = b i j (π i x j) := by
    dsimp only [g, LinearEquiv.arrowCongr_symm_apply]
    change ρ i ((ρ i).symm (LinearMap.piMapₛₗ (b i) (π i x))) j = _
    rw [LinearEquiv.apply_symm_apply, LinearMap.coe_piMapₛₗ]
    rfl
  have hg (i x) : torusExpansion S N i (f x) = g i (torusExpansion R M i x) := by
    apply (ρ i).injective
    funext j
    rw [he, hb]
  rw [baseChange_eq_iff_forall_span_image_formalLatticeEquiv S C C' hf ht g hg]
  simp only [formalLatticeEquiv_cutPolynomialLattices]
  refine forall_congr' fun i ↦ span_image_cutLattice_eq_iff S π ρ D E k s v i
    (fun j ↦ b i j) (fun j ↦ map_zero _) ?_ (hF i) (g i) (he i)
  intro j x
  rw [Units.smul_def, Units.smul_def, ← algebraMap_isUnit_X_unit_eq_unitX,
    ← algebraMap_isUnit_X_unit_eq_unitX, IsUnit.unit_spec, IsUnit.unit_spec,
    algebraMap_smul, algebraMap_smul, map_smulₛₗ, PowerSeries.algebraMap_X]

/-- The comparison on Laurent sections extends uniquely to the pullback
of the glued bundle if and only if each stage comparison holds. -/
theorem existsUnique_iso_pullback_cutPolynomialLattices_iff :
    (∃! φ : B(V(C)) ≅ V(C'), ∀ x,
      (C').gluedLaurentEquiv (φ.hom.app U(S) ((C).pullbackLaurent S x)) = f x) ↔
      ∀ i j, span S⟦X⟧ ((fun x ↦ b i j x) '' ((D i j).stage (s i j)).toSubmodule) =
        ((E i j).stage (v i j)).toSubmodule := by
  exact (PolynomialLattices.existsUnique_iso_pullbackLaurent_iff_baseChange_eq S C hf ht C').trans
    (baseChange_cutPolynomialLattices_eq_iff S π ρ D E k s v b hF hf ht hb)

end QPainleve.ToricQConnection.CyclicEndFlag
