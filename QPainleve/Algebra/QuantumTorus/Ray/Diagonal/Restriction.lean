/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
import QPainleve.Algebra.QuantumTorus.Intertwiner.Diagonal
import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Morphism
import QPainleve.Algebra.Module.Filtration.Diagonal.Translates

/-!
# Detecting filtered torus intertwiners on one intersection

The shifting character need not be primitive for detection. For extension
we take a pair of torus coordinates and require one extra margin so that
the coordinate relation can also be tested inside the chosen intersection.
-/

public section

open scoped Pointwise
open Module Submodule Function LinearMap.GeneralLinearGroup
open Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {ι L : Type*} [Finite ι] [AddCommGroup L] [Free ℤ L] {o : Orientation ℤ L (Fin 2)}
    {h : finrank ℤ L = 2} {R M N : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
    {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {b : OrientedTorus o h q →ₐ[R] Module.End R N}
    {v : ι → L} {P : ι → ℤ → Submodule R M} {Q : ι → ℤ → Submodule R N}
    {c d : ι → ℤ} (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (ht : ∀ i, IsRayEquivariant a (v i) (P i)) (hs : Surjective (filtrationDiagonal P d))

include ha he ht hs

/-- A single cut detects preservation of every row with arbitrary offsets.
The target can have nonexhaustive rows and arbitrary graded pieces, and the
source grades need not be finitely generated. -/
theorem mapsTo_intersectionStep_iff_of_surjective
    (hv : Injective v) (hu : ∀ i, IsPrimitive (v i))
    (ha' : ∀ i, Antitone (Q i)) (ht' : ∀ i, IsRayEquivariant b (v i) (Q i))
    {x : Dual ℤ L} (hb : ∀ i, x (v i) ≠ 0) (hd : c ⊔ (c + x ∘ v) ≤ d)
    {g : M →ₗ[R] N} (hg : ∀ z, Semiconj g (a z) (b z)) (c' : ι → ℤ) :
    Set.MapsTo g (intersectionStep P c) (intersectionStep Q c') ↔
      ∀ i n, Set.MapsTo g (P i (c i + n)) (Q i (c' i + n)) := by
  constructor
  · intro H
    let u := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd x)).unit
    let T := generalLinearEquiv R M (Units.map a.toMonoidHom u)
    let G := generalLinearEquiv R N (Units.map b.toMonoidHom u)
    have hT : ∀ i n, (P i n).map T.toLinearMap = P i (n + x (v i)) :=
      fun i ↦ (isRayEquivariant_def _ _ _).mp (ht i) x
    have hG : ∀ i n, (Q i n).map G.toLinearMap = Q i (n + x (v i)) :=
      fun i ↦ (isRayEquivariant_def _ _ _).mp (ht' i) x
    obtain ⟨Hpos, Hneg⟩ := mapsTo_halfSpaces_of_mapsTo_intersectionStep
      ha hT hb hd hs he ha' hG (show Semiconj g T G from hg _) H
    have half (y : Dual ℤ L)
        (Hy : Set.MapsTo g {z | ∀ j, 0 < y (v j) → z ∈ P j (c j)}
          {z | ∀ j, 0 < y (v j) → z ∈ Q j (c' j)}) :
        ∀ i, 0 < y (v i) → ∀ n : ℤ, Set.MapsTo g (P i (c i + n)) (Q i (c' i + n)) := by
      let I := {j // 0 < y (v j)}
      have hsurj (r : I → ℤ) : Surjective (LinearMap.pi fun j : I ↦ (P j.val (r j)).mkQ) :=
        surjective_pi_mkQ_of_positive_character hs (e := fun j : I ↦ j.val)
          Subtype.val_injective (w := fun j : I ↦ v j.val) (fun j ↦ ht j.val)
          (fun j ↦ ha j.val) y (fun j ↦ j.property) r
      exact (mapsTo_halfSpace_iff_of_surjective_pi_mkQ hg y hv.injOn
        (fun i _ ↦ hu i) (fun i _ ↦ ht i) (fun i _ ↦ ht' i)
        (fun i _ ↦ ha i) (fun i _ ↦ he i) hsurj c c').mp Hy
    intro i n
    rcases (hb i).lt_or_gt with hlt | hgt
    · exact half (-x) (by simpa only [LinearMap.neg_apply, neg_pos] using Hneg) i
        (by simpa using hlt) n
    · exact half x Hpos i hgt n
  · intro H z hz
    refine (mem_intersectionStep _).mpr fun i ↦ ?_
    have h := H i 0
    rw [add_zero, add_zero] at h
    exact h (intersectionStep_le P i hz)

variable {w : L} {m : Dual ℤ L} (hm : m w = 1)

local notation "p" => rayOperatorEquiv o h q hm a
local notation "β" => o.intersectionForm w
local notation "U" => intersectionStep P c

/-- Extension in a pair of coordinates. The two overlaps are tested
inside the given cut, without choosing any splitting of the rows. -/
theorem existsUnique_intertwiner_of_intersectionStep_iff
    {N : Type*} [AddCommGroup N] [Module R N]
    (b : OrientedTorus o h q →ₐ[R] Module.End R N)
    (hb : ∀ i, β (v i) ≠ 0)
    {e : ι → ℤ} (hc : c ≤ e) (hx : c ≤ e + m ∘ v) (hd : e ⊔ (e + β ∘ v) ≤ d)
    (f : U →ₗ[R] N) :
    (∃! g : M →ₗ[R] N, (∀ x : U, g x.val = f x) ∧ ∀ z, Semiconj g (a z) (b z)) ↔
      (∀ x y : U, (p).X • x.val = y.val → f y = (rayOperatorEquiv o h q hm b).X • f x) ∧
        ∀ x y : U, (p).F • x.val = y.val → f y = (rayOperatorEquiv o h q hm b).F • f x := by
  have hX : (intersectionStep P e).map (p).X.val ≤ U := by
    have hT : ∀ i n, (P i n).map (toLinearEquiv (p).X).toLinearMap = P i (n + m (v i)) :=
      fun i ↦ (ht i).X_smul a hm
    exact (map_intersectionStep hT e).le.trans (antitone_intersectionStep P ha hx)
  have H := (p).existsUnique_semiconj_lift_of_surjective_filtrationDiagonal_iff
    (rayOperatorEquiv o h q hm b) ha he (fun i ↦ (ht i).F_smul a hm) hb hs hc hd hX f
  simp_rw [Operators.semiconj_lift_iff, semiconj_rayOperatorEquiv_iff] at H
  exact H

end QPainleve.IntegralTorus
