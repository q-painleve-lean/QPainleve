/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Ray.Basic
public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Index

/-!
# Degree and the index of normalized ray modules

A uniform affine rank condition is equivalent to the index test after
extension to all field-valued points. The corrections on the negative
end cancel because the reference lattice is shifted by one period.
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

variable [∀ i, Fintype (ι i)]
    {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {ρ : (Σ i, ι i) → N}
    (hx : ∀ l, b.repr (ρ l) 0 = m l.1 l.2 * (if l.1 = 0 then (1 : ℤ) else -1))
    (hy : ∀ l, b.repr (ρ l) 1 = a l.1 l.2)

local notation "lastStage" => fun l : (Σ i, ι i) ↦ Fin.last (r (Sigma.fst l) (Sigma.snd l))

open Submodule Module
attribute [local instance] Submodule.extendedGroup

local notation "Y" => rayModule E h hb hx hy lastStage
local notation "P" => RayModule.step Y
local notation "D₀" => fun i j ↦ CyclicFactor.flag (factor E i j)
local notation "wt" => fun l : J ↦ Finset.sum Finset.univ
  (CyclicFactor.weight (factor E (Sigma.fst l) (Sigma.snd l)))
local notation "V₀" => sheaf (connection E)

/-- On normalized rows the diagonal at a geometric or field-valued point
has finite defects at every cut. Its index at zero is the degree of the
original bundle, with no residual correction from the negative end. -/
theorem finite_and_index_filtrationDiagonal_rayModule_baseChange (c : (Σ i, ι i) → ℤ)
    (K : Type*) [Field K] [Algebra R K] :
    let x := PrimeSpectrum.comap (algebraMap R K) ⟨⊥, Ideal.isPrime_bot⟩
    let G l n := (show Submodule R H from P l n).baseChange K
    Module.Finite K (intersectionStep G c) ∧
      Module.Finite K ((∀ l, TensorProduct R K H ⧸ G l (c l)) ⧸
        LinearMap.range (filtrationDiagonal G c)) ∧
      (filtrationDiagonal G c).index = fiberDegree V₀ x - ∑ l, c l * wt l := by
  let k (l : J) : ℤ := if l.1 = 0 then 0 else Int.ofNat (m l.1 l.2)
  have H₀ := CyclicEndFlag.finite_and_index_filtrationDiagonal_cutRow_baseChange
    R V₀ D₀ E.decomp E.chart (fun l ↦ c l + k l) K
  have hs : P = fun l n ↦ CyclicEndFlag.cutRow R D₀ E.decomp
      (fun i j ↦ Fin.last (r i j)) l (n + k l) :=
    funext fun l ↦ funext fun n ↦ E.rayModule_step_eq_cutRow h hb hx hy lastStage l n
  rw [hs]
  simp only [k, add_sub_cancel_right] at H₀
  dsimp only
  rw [intersectionStep_def, filtrationDiagonal_def] at H₀ ⊢
  exact H₀

end QPainleve.ToricQConnection.CyclicConnection
