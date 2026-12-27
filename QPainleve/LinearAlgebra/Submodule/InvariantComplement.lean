/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Projection
import Mathlib.Order.Zorn

/-!
# Invariant complements for sums of simple submodules

The action is merely additive. In particular it can be semilinear over the
coefficient ring, and the argument allows several simultaneous operators.
-/

public section

namespace Submodule

/-- An additive map carrying each summand into a target submodule carries the sum
into the corresponding sum. -/
theorem mapsTo_sup_of_additive {R S M N F : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    [FunLike F M N] [AddHomClass F M N] {f : F}
    {W V : Submodule R M} {W' V' : Submodule S N}
    (hw : Set.MapsTo f W W') (hv : Set.MapsTo f V V') :
    Set.MapsTo f (W ⊔ V : Submodule R M) (W' ⊔ V' : Submodule S N) := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
  rw [map_add]
  exact mem_sup.mpr ⟨_, hw hy, _, hv hz, rfl⟩

variable {R M ι α : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {F : α → M →+ M} {W : Submodule R M} {E : ι → Submodule R M}

/-- A stable submodule complementary to part of a sum of simple invariant
submodules can be extended to a stable complement in the whole module. -/
theorem exists_invariant_complement_of_iSup_eq_top
    (he : ⨆ i, E i = ⊤) (hs : ∀ i a, Set.MapsTo (F a) (E i) (E i))
    (hi : ∀ i, ∀ U : Submodule R M, U ≤ E i →
      (∀ a, Set.MapsTo (F a) U U) → U = ⊥ ∨ U = E i)
    (hw : ∀ a, Set.MapsTo (F a) W W) {D : Submodule R M}
    (hd : ∀ a, Set.MapsTo (F a) D D) (hwD : Disjoint W D) :
    ∃ V : Submodule R M, D ≤ V ∧ IsCompl W V ∧ ∀ a, Set.MapsTo (F a) V V := by
  let s := {V : Submodule R M | Disjoint W V ∧ ∀ a, Set.MapsTo (F a) V V}
  have hub (c : Set (Submodule R M)) (hc : c ⊆ s) (h : IsChain (· ≤ ·) c)
      (y : Submodule R M) (hy : y ∈ c) : ∃ V ∈ s, ∀ z ∈ c, z ≤ V := by
    refine ⟨sSup c, ⟨disjoint_def.mpr ?_, ?_⟩, fun _ hz ↦ le_sSup hz⟩
    · intro x hx hv
      obtain ⟨z, hz, hxz⟩ := (mem_sSup_of_directed ⟨y, hy⟩ h.directedOn).mp hv
      exact disjoint_def.mp (hc hz).1 x hx hxz
    · intro a x hx
      obtain ⟨z, hz, hxz⟩ := (mem_sSup_of_directed ⟨y, hy⟩ h.directedOn).mp hx
      exact le_sSup hz ((hc hz).2 a hxz)
  obtain ⟨V, hDV, ⟨hv, hv'⟩, hmax⟩ := zorn_le_nonempty₀ s hub D ⟨hwD, hd⟩
  refine ⟨V, hDV, ⟨hv, ?_⟩, hv'⟩
  rw [codisjoint_iff, eq_top_iff, ← he]
  apply iSup_le
  intro i
  rcases hi i ((W ⊔ V) ⊓ E i) inf_le_right
      (fun a _ hx ↦ ⟨mapsTo_sup_of_additive (hw a) (hv' a) hx.1, hs i a hx.2⟩) with h | h
  · have hle : V ⊔ E i ≤ V := hmax
      ⟨hv.disjoint_sup_right_of_disjoint_sup_left (disjoint_iff.mpr h),
        fun a ↦ mapsTo_sup_of_additive (hv' a) (hs i a)⟩ le_sup_left
    exact (le_sup_right.trans hle).trans le_sup_right
  · exact h.ge.trans inf_le_left

/-- Every invariant submodule of a sum of simple invariant submodules is
the image of an idempotent commuting with all the operators. -/
theorem exists_commuting_projection_of_iSup_eq_top
    (he : ⨆ i, E i = ⊤) (hs : ∀ i a, Set.MapsTo (F a) (E i) (E i))
    (hi : ∀ i, ∀ U : Submodule R M, U ≤ E i →
      (∀ a, Set.MapsTo (F a) U U) → U = ⊥ ∨ U = E i)
    (hw : ∀ a, Set.MapsTo (F a) W W) :
    ∃ P : Module.End R M, IsIdempotentElem P ∧ LinearMap.range P = W ∧
      ∀ a, Function.Commute P (F a) := by
  obtain ⟨V, -, hv, hV⟩ := exists_invariant_complement_of_iSup_eq_top he hs hi hw
    (D := ⊥) (by simp [Set.MapsTo])
    disjoint_bot_right
  exact ⟨_, isIdempotentElem_projection hv, range_projection hv, fun a ↦
    projection_map_apply_of_mem hv hv (F a) (fun _ hx ↦ hw a hx) (fun _ hx ↦ hV a hx)⟩

/-- For a finite family it suffices to check simplicity on each individual
factor with its own additive action. -/
theorem exists_commuting_projection_pi [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (f : ∀ i, V i →+ V i)
    (hi : ∀ i, ∀ U : Submodule R (V i), Set.MapsTo (f i) U U → U = ⊥ ∨ U = ⊤)
    (W : Submodule R (∀ i, V i)) (hw : Set.MapsTo (AddMonoidHom.piMap f) W W) :
    ∃ P : Module.End R (∀ i, V i), IsIdempotentElem P ∧ LinearMap.range P = W ∧
      Function.Commute P (AddMonoidHom.piMap f) := by
  classical
  have he (i : ι) (x) : AddMonoidHom.piMap f (LinearMap.single R V i x) =
      LinearMap.single R V i (f i x) := by
    exact (Pi.single_op (fun j ↦ ⇑(f j)) (fun j ↦ map_zero (f j)) i x).symm
  suffices hh : ∃ P : Module.End R (∀ i, V i), IsIdempotentElem P ∧ LinearMap.range P = W ∧
      ∀ _ : Unit, Function.Commute P (AddMonoidHom.piMap f) by
    simpa using hh
  refine exists_commuting_projection_of_iSup_eq_top (LinearMap.iSup_range_single R V)
    ?_ ?_ (fun _ : Unit ↦ hw)
  · rintro i _ _ ⟨x, rfl⟩
    exact ⟨_, (he i x).symm⟩
  · intro i U hu hs
    have h : Set.MapsTo (f i) (U.comap (LinearMap.single R V i))
        (U.comap (LinearMap.single R V i)) := by
      intro x hx
      rw [SetLike.mem_coe, mem_comap, ← he]
      exact hs () hx
    rcases hi i _ h with h | h
    · left
      rw [← map_comap_eq_of_le hu, h, Submodule.map_bot]
    · right
      rw [← map_comap_eq_of_le hu, h, Submodule.map_top]

end Submodule
