/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Basic
public import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Family.Fiber

/-!
# Index of an ordered ray module

The flags determine the ranks at every degree, including on nonprimitive
rays. The affine family condition can be checked at one arbitrary cut on
all field-valued fibres. Neither stability nor separation is needed.
-/

public section

open CategoryTheory Module Submodule

namespace QPainleve.IntegralTorus.FlaggedRayModule

universe u w

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    {r : ι → ℕ} {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    (X : FlaggedRayModule.{u, w} o h q v t d)

local notation "P" => RayModule.step (underlying X)
local notation "D" => fun i ↦ Finset.sum Finset.univ (d i)

variable [Fintype ι]

/-- Affine families of index `e`, using a common nonpositive bound. -/
def hasIndex (e : ℤ) : ObjectProperty (FlaggedRayModule.{u, w} o h q v t d) :=
  fun W ↦ HasDiagonalIndex W.underlying.step D e

theorem hasIndex_iff (e : ℤ) :
    hasIndex e X ↔ HasDiagonalIndex X.underlying.step D e := by rfl

local notation "I(" e ")" => hasIndex (o := o) (h := h) (q := q) (v := v) (t := t) (d := d) e

instance (e : ℤ) : (I(e)).IsClosedUnderIsomorphisms where
  of_iso {X Y} f hX := by
    let g := f.inv.val
    have : IsIso g := inferInstanceAs (IsIso (forget.mapIso f).inv)
    obtain ⟨hb, hg⟩ := (RayModule.isIso_iff g).mp inferInstance
    let E := LinearEquiv.ofBijective g.linear hb
    have H := HasDiagonalIndex.comap_equiv ((hasIndex_iff X e).mp hX) E
    have hstep i n : (X.underlying.step i n).comap E.toLinearMap = Y.underlying.step i n := by
      rw [← hg i n]
      exact comap_map_eq_of_injective hb.1 _
    rw [show (fun i n ↦ (X.underlying.step i n).comap E.toLinearMap) = Y.underlying.step from
      funext fun i ↦ funext (hstep i)] at H
    exact (hasIndex_iff Y e).mpr H

attribute [local instance] Submodule.extendedGroup

/-- Test the signed index at an arbitrary cut on field-valued fibres.
Over the zero ring there are no such fibres, so the kernel rank must
still be nonnegative for some bound. -/
theorem hasIndex_iff_forall_index (e : ℤ) (a : ι → ℤ) :
    hasIndex e X ↔ (Subsingleton R → ∃ n : ℕ, 0 ≤ e + n * ∑ i, (D i : ℤ)) ∧
      ∀ (K : Type u) [Field K] [Algebra R K],
        (filtrationDiagonal (fun i j ↦ (P i j).baseChange K) a).index =
          e - ∑ i, a i * (∑ j, d i j : ℕ) := by
  obtain ⟨c, hs, hf, hp⟩ := X.underlying.exists_cut
  exact hasDiagonalIndex_iff_forall_index_baseChange X.underlying.antitone
    X.underlying.exhaustive hs hf hp a
    (fun i n _ ↦
      have h := ((X.flag i).flag n).finite_projective_rankAtStalk_endpoints
      ⟨h.1, by have := h.2.1; infer_instance, h.2.2⟩)
    (fun i n _ ↦ ((X.flag i).flag n).finite_projective_rankAtStalk_endpoints.2.1)

end QPainleve.IntegralTorus.FlaggedRayModule
