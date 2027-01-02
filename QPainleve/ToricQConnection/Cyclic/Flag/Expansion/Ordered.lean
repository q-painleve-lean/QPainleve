/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Ray.Basic
public import QPainleve.Algebra.QuantumTorus.Ray.Scalar.Flag
public import QPainleve.Algebra.QuantumTorus.Laurent.Expansion
import QPainleve.LinearAlgebra.Pi.Span
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Expansion

/-!
# Ordered rows with a single convention for both ends

The degree on the torus is the local degree at zero. At infinity it
is the local degree minus a full period. Thus taking a preimage on
the negative side uses the coordinate multiple of the lattice, and
the boundary scalar is the inverse of the local label.
-/

public section

open scoped PowerSeries LaurentSeries
open TauCeti Submodule Module Module.Basis QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.CyclicEndFlag

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

section

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {w : N} {R M W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R⟦X⟧ M] [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup W] [Module R W] {p q : Rˣ} {F : M ≃ₗ[R] M} {m r : ℕ} {a : ℤ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M} {B : Operators q (Module.End R W)}
    {t u : Fin r → R} {d : Fin r → ℕ} {f : W →ₗ[R] M}
    (D : CyclicEndFlag p F m a t d L)

local notation "α" => AlgHom.comp (Operators.lift B) (AlgEquiv.toAlgHom (coordinateEquiv o h q hb))

/-- The normalized expansions form an ordered equivariant ray filtration.
At zero even nonunit labels are allowed. At infinity the two sets of
labels are required to be mutual inverses only in the coefficient ring. -/
theorem isRayScalarFlag_expansionStep (e : Prop) [Decidable e]
    (hp : p ^ (if e then (1 : ℤ) else -1) = q)
    (hx : b.repr w 0 = m * (if e then (1 : ℤ) else -1)) (hy : b.repr w 1 = a)
    (hf : f ∈ B.intertwiners (Operators.ofRescale D.semilinear hp))
    (hd : L.toSubmodule.restrictScalars R ≤
      (D.stage 0).toSubmodule.restrictScalars R ⊔ f.range)
    (ht : e → t = u) (hu : ¬e → ∀ i, u i * t i = 1) :
    let C := fun n : ℤ ↦ D.expansionStep f (n + if e then 0 else (m : ℤ))
    IsRayScalarFlag α w (fun n ↦ C n (Fin.last r)) u d C := by
  obtain ⟨hX, hY⟩ := (Operators.mem_intertwiners_ofRescale_iff D.semilinear hp B f).mp hf
  refine ⟨fun j ↦ D.isRayEquivariant_expansionStep h hb hx hy hX hY _ j, fun n ↦ ?_⟩
  by_cases he : e
  · have hq : p = q := by simpa [he] using hp
    have hu' := ht he
    subst p u
    simp only [ite_eq_left he, add_zero]
    exact D.isScalarFlag_expansionStep_zero h hb (by simpa [he] using hx) hy
      (by simpa [he] using hX) hY hd n
  · have hq : p = q⁻¹ := by rw [← hp, ite_eq_right he, zpow_neg_one, inv_inv]
    subst p
    let v := fun i ↦ Units.mkOfMulEqOne (u i) (t i) (hu he i)
    simp only [ite_eq_right he, add_right_comm n 1 (m : ℤ)]
    exact isScalarFlag_expansionStep_infty h hb (t := v) D
      (by simpa [he] using hx) hy (by simpa [he] using hX) hY hd n

/-- If a single expansion map spans the ambient Laurent module, the
normalized preimages form an ordered equivariant ray filtration. -/
theorem isRayScalarFlag_expansionStep_of_span_range_eq_top (e : Prop) [Decidable e]
    (hp : p ^ (if e then (1 : ℤ) else -1) = q)
    (hx : b.repr w 0 = m * (if e then (1 : ℤ) else -1)) (hy : b.repr w 1 = a)
    (hf : f ∈ B.intertwiners (Operators.ofRescale D.semilinear hp))
    (hsp : span R⸨X⸩ (Set.range f) = ⊤)
    (ht : e → t = u) (hu : ¬e → ∀ i, u i * t i = 1) :
    let C := fun n : ℤ ↦ D.expansionStep f (n + if e then 0 else (m : ℤ))
    IsRayScalarFlag α w (fun n ↦ C n (Fin.last r)) u d C := by
  have hz := Operators.unitX_smul_range_of_mem_intertwiners hf (by split <;> decide)
  apply D.isRayScalarFlag_expansionStep h hb e hp hx hy hf _ ht hu
  rw [sup_comm, LinearMap.range_sup_restrictScalars_eq_top_of_span_eq_top hz hsp
    (D.stage 0).span_eq_top]
  exact le_top

end

section

variable {R : Type*} {ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    {W : Type*} [AddCommGroup W] [Module R W]
    {f : ∀ i, W →ₗ[R] M i} (e : ι → Prop) [DecidablePred e]
    {q : Rˣ} {B : Operators q (Module.End R W)}
    (hp : ∀ i, p i ^ (if e i then (1 : ℤ) else -1) = q)
    (hf : ∀ i, f i ∈ B.intertwiners (Operators.ofRescale (D i).semilinear (hp i)))
    (h₀ : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : Subtype e ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤)
    (h₁ : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : {i // ¬e i} ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤)

local notation "δ(" i ")" => ite (e i) (0 : ℤ) (m i : ℤ)
local notation "C(" i "," n ")" => expansionStep (D i) (f i) (n + δ(i))

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {v : ι → N} {u : ∀ i, Fin (r i) → R}
    (hx : ∀ i, b.repr (v i) 0 = m i * (if e i then (1 : ℤ) else -1))
    (hy : ∀ i, b.repr (v i) 1 = a i)
    (ht : ∀ i, e i → t i = u i) (hu : ∀ i, ¬e i → ∀ j, u i j * t i j = 1)

local notation "α" => AlgHom.comp (Operators.lift B) (AlgEquiv.toAlgHom (coordinateEquiv o h q hb))

include hf h₀ h₁ hx hy ht hu in
/-- A spanning expansion at each end gives ordered flags on the original rays. -/
theorem isRayScalarFlag_expansionStep_of_span_each_end (i : ι) :
    IsRayScalarFlag α (v i) (fun n ↦ C(i,n) (Fin.last (r i))) (u i) (d i)
      (fun n ↦ C(i,n)) :=
  (D i).isRayScalarFlag_expansionStep_of_span_range_eq_top h hb (e i) (hp i) (hx i) (hy i) (hf i)
    (span_range_eq_top_of_span_range_pi_and_compl_eq_top (fun i ↦ f i) e h₀ h₁ i)
    (ht i) (hu i)

end

end QPainleve.ToricQConnection.CyclicEndFlag
