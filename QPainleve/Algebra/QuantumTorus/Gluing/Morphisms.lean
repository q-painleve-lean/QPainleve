/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Gluing.Intertwiner
public import QPainleve.LinearAlgebra.DirectSum.Gluing.SpanMap
import QPainleve.LinearAlgebra.DirectSum.Gluing.Adjacent
import Mathlib.Order.SuccPred.Int

/-!
# Morphisms between two gluings

A map of the original spans induces an intertwiner preserving every vertex
span. In the converse direction it suffices to preserve the two half-lines
at zero. Recovering a vertex map only requires an embedded target vertex.
Recovering a valley map additionally uses the legs of the target span.
-/

public section

open Module QPainleve.DirectSum QPainleve.DirectSum.Gluing
open QPainleve QPainleve.IntegralTorus

namespace Units

open LinearMap (compatibleVertexMaps mem_compatibleVertexMaps_iff)

variable {R H K H' K' : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [AddCommGroup K] [Module R K] [AddCommGroup H'] [Module R H']
    [AddCommGroup K'] [Module R K'] (q : Rˣ) (l r : K →ₗ[R] H) (l' r' : K' →ₗ[R] H')
    (U : (End R H)ˣ) {B : (End R K)ˣ} (U' : (End R H')ˣ) {B' : (End R K')ˣ}
    (hu : ∀ x, U.val (l x) = l (B.val x))
    (hv : ∀ x, U.val (r x) = (q : R) • r (B.val x))
    (hu' : ∀ x, U'.val (l' x) = l' (B'.val x))
    (hv' : ∀ x, U'.val (r' x) = (q : R) • r' (B'.val x))

local notation "V" => (fun _ : ℤ ↦ H)
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "V'" => (fun _ : ℤ ↦ H')
local notation "L'" => (fun _ : ℤ ↦ l')
local notation "D'" => (fun _ : ℤ ↦ r')
local notation "ι" => vertex V id (· + 1) L D
local notation "ι'" => vertex V' id (· + 1) L' D'
local notation "P" => vertexSpan V id (· + 1) L D
local notation "Q" => vertexSpan V' id (· + 1) L' D'
local notation "p" => gluingOperators q l r U hu hv
local notation "p'" => gluingOperators q l' r' U' hu' hv'
local notation "A" => Operators.intertwiners (p) (p')

/-- A map on the shoulder preserving the edge relation extends uniquely.
The edge witnesses may be chosen separately for each element. -/
theorem existsUnique_gluingIntertwiner (f : H →ₗ[R] H')
    (hx : Function.Semiconj f U.val U'.val)
    (h : ∀ x, ∃ y, l' y = f (l x) ∧ r' y = f (r x)) :
    ∃! g : A, (∀ i x, g.val (ι i x) = ι' i (f x)) ∧ ∀ S, (P S).map g.val ≤ Q S := by
  let e := gluingIntertwinerEquiv q l r U hu hv (p')
  have hf : (ι' 0).comp f ∈ compatibleVertexMaps l r U.val (p').X.val (p').F.val := by
    rw [mem_compatibleVertexMaps_iff]
    constructor
    · intro x
      simp [hx x]
    · intro y
      obtain ⟨t, ha, hb⟩ := h y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, gluingOperators_F_vertex, ← ha, ← hb]
      exact vertex_left_eq_vertex_right V' id (· + 1) L' D' 0 t
  let g := e.symm ⟨_, hf⟩
  have he (i : ℤ) (x : H) : g.val (ι i x) = ι' i (f x) := by
    dsimp only [g, e]
    rw [gluingIntertwinerEquiv_symm_vertex, LinearMap.comp_apply,
      gluingOperators_F_zpow_vertex, zero_add]
  refine ⟨g, ⟨he, fun S ↦ g.val.map_vertexSpan_le S fun i _ x ↦ ⟨f x, (he i x).symm⟩⟩, ?_⟩
  rintro b ⟨hb, -⟩
  exact Subtype.ext (DirectSum.Gluing.hom_ext V id (· + 1) L D
    (fun i x ↦ (hb i x).trans (he i x).symm))

/-- The two cuts determine the action on all vertices as soon as the
target vertex at zero embeds. No injectivity of the edge maps is needed. -/
theorem existsUnique_vertexMap_of_map_Iic_le_of_map_Ici_le
    (hi : Function.Injective (ι' 0)) (g : A)
    (hL : (P (Set.Iic 0)).map g.val ≤ Q (Set.Iic 0))
    (hR : (P (Set.Ici 0)).map g.val ≤ Q (Set.Ici 0)) :
    ∃! f : H →ₗ[R] H', (∀ i x, g.val (ι i x) = ι' i (f x)) ∧
      Function.Semiconj f U.val U'.val := by
  have he := g.val.map_range_vertex_le_of_map_Iic_le_of_map_Ici_le
    (fun i ↦ Order.wcovBy_succ i) 0 hL hR
  have hm (x : H) : (g.val.comp (ι 0)) x ∈ Set.range (ι' 0) :=
    he (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x))
  let f := (g.val.comp (ι 0)).codLift (ι' 0) hi hm
  have hf (x : H) : g.val (ι 0 x) = ι' 0 (f x) :=
    (DFunLike.congr_fun (LinearMap.comp_codLift _ _ _ hm) x).symm
  have h := (gluingIntertwinerEquiv q l r U hu hv (p') g).property
  obtain ⟨hX, -⟩ := (mem_compatibleVertexMaps_iff _ _ _ _ _ _).mp h
  have hx : Function.Semiconj f U.val U'.val := by
    intro x
    apply hi
    simpa only [gluingIntertwinerEquiv_apply, hf, gluingOperators_X_vertex, neg_zero,
      zpow_zero, Units.val_one, one_smul] using hX x
  have hall (i : ℤ) (x : H) : g.val (ι i x) = ι' i (f x) := by
    have e := gluingIntertwinerEquiv_symm_vertex q l r U hu hv (p')
      (gluingIntertwinerEquiv q l r U hu hv (p') g) i x
    rwa [LinearEquiv.symm_apply_apply, gluingIntertwinerEquiv_apply, hf,
      gluingOperators_F_zpow_vertex, zero_add] at e
  refine ⟨f, ⟨hall, hx⟩, ?_⟩
  rintro f' ⟨hf', -⟩
  exact LinearMap.ext fun x ↦ hi ((hf' 0 x).symm.trans (hf x))

/-- The two cuts at zero recover a unique compatible pair, including
the action on the valley. No injectivity in the source is required. -/
theorem existsUnique_vertexMaps_of_map_Iic_le_of_map_Ici_le (hl : Function.Injective l')
    (hr : Function.Injective r') (g : A)
    (hL : (P (Set.Iic 0)).map g.val ≤ Q (Set.Iic 0))
    (hR : (P (Set.Ici 0)).map g.val ≤ Q (Set.Ici 0)) :
    ∃! z : (H →ₗ[R] H') × (K →ₗ[R] K'),
      (∀ i x, g.val (ι i x) = ι' i (z.1 x)) ∧
      Function.Semiconj z.1 U.val U'.val ∧ Function.Semiconj z.2 B.val B'.val ∧
      l' ∘ₗ z.2 = z.1 ∘ₗ l ∧ r' ∘ₗ z.2 = z.1 ∘ₗ r := by
  have hi (i : ℤ) : Function.Injective (ι' i) :=
    vertex_injective_int V' L' D' i (fun _ _ ↦ hl) (fun _ _ ↦ hr)
  obtain ⟨f, ⟨hall, hx⟩, _⟩ :=
    q.existsUnique_vertexMap_of_map_Iic_le_of_map_Ici_le l r l' r' U U' hu hv hu' hv'
      (hi 0) g hL hR
  have hfg : ι' 0 ∘ₗ (f ∘ₗ l) = ι' (0 + 1) ∘ₗ (f ∘ₗ r) := by
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, ← hall]
    exact congrArg g.val (vertex_left_eq_vertex_right V id (· + 1) L D 0 y)
  obtain ⟨k, ⟨h₁, h₂⟩, hk⟩ :=
    (existsUnique_comp_eq_iff_vertex_comp_eq V' L' D' 0 (hi 0) (hi 1)
      (fun _ _ h ↦ hl (congrArg Prod.fst h)) _ _).mpr hfg
  have hy : Function.Semiconj k B.val B'.val := by
    have e (x : K) : l' (k x) = f (l x) := DFunLike.congr_fun h₁ x
    intro x
    apply hl
    rw [e, ← hu, hx (l x), ← e, hu']
  refine ⟨(f, k), ⟨hall, hx, hy, h₁, h₂⟩, ?_⟩
  rintro ⟨f', k'⟩ ⟨hf', -, -, h₁', h₂'⟩
  have hff : f' = f := LinearMap.ext fun x ↦ hi 0 ((hf' 0 x).symm.trans (hall 0 x))
  subst f'
  exact Prod.ext rfl (hk _ ⟨h₁', h₂'⟩)

end Units
