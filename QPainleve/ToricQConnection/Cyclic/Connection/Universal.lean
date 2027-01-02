/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Reconstruction
import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Separation
import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Interval
import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Vanishing
import QPainleve.Algebra.Module.Filtration.Diagonal.BaseChange
import QPainleve.Order.Int

/-!
# Purity and joint separation of normalized expansions
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.CyclicConnection

universe u v w

variable {R : Type u} [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule
attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

variable {I : (projectiveLine R).IdealSheafData}
    {ι : Fin 2 → Type w} {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {q : Rˣ} {hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1)}
    (E : CyclicConnection.{u, v, w} q hI m a r)

local notation "M" => ObjectProperty.FullSubcategory.obj (sheaf (connection E))
local notation "H" => Γ(M, U)
local notation "J" => Σ i, ι i
open Module Module.Basis QPainleve.AlgebraicGeometry.projectiveLine
open scoped TorusAtZero

variable [∀ i, Finite (ι i)]
    {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {ρ : (Σ i, ι i) → N}
    (hx : ∀ l, b.repr (ρ l) 0 = m l.1 l.2 * (if l.1 = 0 then (1 : ℤ) else -1))
    (hy : ∀ l, b.repr (ρ l) 1 = a l.1 l.2)

local notation "lastStage" => fun l : (Σ i, ι i) ↦ Fin.last (r (Sigma.fst l) (Sigma.snd l))

open Submodule Module

local notation "flags" => fun i j ↦ CyclicFactor.flag (factor E i j)
local notation "Y(" s ")" => rayModule E h hb hx hy s
local notation "δ(" l ")" => ite (Sigma.fst l = 0) (0 : ℤ)
  (m (Sigma.fst l) (Sigma.snd l) : ℤ)

variable (s : ∀ l : (Σ i, ι i), Fin (r l.1 l.2 + 1))

/-- Each selected step stays embedded after arbitrary tensor products.
This includes the intermediate stages, without hypotheses on the labels. -/
theorem isPure_rayModule_step (l : J) (n : ℤ) :
    (Y(s).step l n).subtype.IsPure := by
  have := CyclicEndFlag.flat_quotient_cutRow R flags E.decomp
    (fun i j ↦ s ⟨i, j⟩) l (n + δ(l))
  change (show Submodule R H from Y(s).step l n).subtype.IsPure
  rw [rayModule_step_eq_cutRow]
  exact LinearMap.isPure_of_exact_of_flat (Submodule.subtype_injective _)
    (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _)

/-- After arbitrary base change the common intersection is zero.
Either end alone suffices, even if the labels at the other end are kept
at fixed degrees. The tests on different rays need not be simultaneous. -/
theorem iInf_iInf_baseChange_rayModule_step_eq_bot
    (S : Type*) [Semiring S] [Algebra R S] (i : Fin 2)
    {κ : Type*} (k : κ → (Σ i, ι i) → ℤ)
    (hk : ∀ j (n : ℤ), ∃ x, n ≤ k x ⟨i, j⟩) :
    ⨅ l : J, ⨅ x, (show Submodule R H from Y(s).step l (k x l)).baseChange S = ⊥ := by
  let c (x : κ) (l : J) := k x l + δ(l)
  have hc (j : ι i) (n : ℤ) : ∃ x, n ≤ c x ⟨i, j⟩ := by
    obtain ⟨x, hx⟩ := hk j (n - δ(⟨i, j⟩))
    exact ⟨x, sub_le_iff_le_add.mp hx⟩
  have he := CyclicEndFlag.iInf_iInf_range_lTensor_cutRow_eq_bot R flags E.decomp i
    (finite_projective_laurentModule R M E.connection.sheaf.property i).2
    c (fun _ i j ↦ s ⟨i, j⟩) hc S
  rw [← Submodule.restrictScalars_eq_bot_iff R, restrictScalars_iInf]
  refine eq_bot_iff.mpr (le_trans ?_ he.le)
  refine le_iInf fun x ↦ le_iInf fun j ↦ le_trans (iInf_le _ ⟨i, j⟩) ?_
  rw [restrictScalars_iInf]
  refine le_trans (iInf_le _ x) ?_
  dsimp only
  rw [rayModule_step_eq_cutRow]
  exact le_rfl

attribute [local instance] Submodule.extendedGroup

/-- A single bound on the normalized degrees works for every ordered
position and every coefficient algebra, including nonflat ones. The
diagonal remains onto and its kernel remains finite projective. -/
theorem exists_forall_surjective_finite_projective_rayModule_baseChange :
    ∃ n : ℕ, ∀ c : J → ℤ, (∀ l, c l ≤ -(n : ℤ)) →
      ∀ (s : ∀ l : J, Fin (r l.1 l.2 + 1)) (S : Type*) [Ring S] [Algebra R S],
      let Q l j := (show Submodule R H from Y(s).step l j).baseChange S
      Function.Surjective (filtrationDiagonal Q c) ∧
        Module.Finite S (intersectionStep Q c) ∧ Module.Projective S (intersectionStep Q c) := by
  obtain ⟨hf, hp⟩ := (M).isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.connection.sheaf.property
    _ ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))
  obtain ⟨z, hz⟩ :=
    CyclicEndFlag.exists_surjective_filtrationDiagonal_and_finite_projective_intersectionStep_cutRow
      R flags E.decomp
  obtain ⟨n, hn⟩ := Int.exists_uniform_lower (fun l : J ↦ -(z : ℤ) - δ(l))
  refine ⟨n, ?_⟩
  intro c hc s S _ _
  let k (l : J) := c l + δ(l)
  have hk (l) : k l ≤ -(z : ℤ) := le_sub_iff_add_le.mp ((hc l).trans (hn l))
  obtain ⟨hu, hfin, hproj⟩ := hz k hk (fun i j ↦ s ⟨i, j⟩)
  have ht := surjective_finite_projective_filtrationDiagonal_baseChange_of_flat S
    (fun l ↦ CyclicEndFlag.flat_quotient_cutRow R flags E.decomp
      (fun i j ↦ s ⟨i, j⟩) l (k l)) hu
  have he : Y(s).step = fun l j ↦ CyclicEndFlag.cutRow R flags E.decomp
      (fun i j ↦ s ⟨i, j⟩) l (j + δ(l)) :=
    funext fun l ↦ funext fun n ↦ E.rayModule_step_eq_cutRow h hb hx hy s l n
  rw [he]
  dsimp only at ht ⊢
  rw [filtrationDiagonal_def, intersectionStep_def] at ht ⊢
  exact ht

end QPainleve.ToricQConnection.CyclicConnection
