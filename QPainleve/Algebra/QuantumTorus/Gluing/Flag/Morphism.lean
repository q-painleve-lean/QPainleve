/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Gluing.Morphisms
import QPainleve.Algebra.QuantumTorus.Gluing.Span
import QPainleve.LinearAlgebra.DirectSum.Gluing.Integer
import QPainleve.LinearAlgebra.Submodule.MapSup
import TauCeti.Algebra.Group.Action.Pow
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Order.SuccPred.Int

/-! # Morphisms preserving the refined cuts

We test the images of the individual flag stages at vertex zero. The
tests apply to arbitrary families of intermediate submodules. They
include the refinements computed by `gluingIciFlagEquiv` and
`gluingIicFlagEquiv` without using their rank or scalar conditions.
-/

public noncomputable section

open Set Module Submodule QPainleve.DirectSum QPainleve.DirectSum.Gluing
open QPainleve QPainleve.IntegralTorus

namespace Units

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

private theorem map_gluingOperators_F_zpow_vertexSpan_sup_map (a : ℤ)
    (S : Set ℤ) (C : Submodule R H) :
    (P S ⊔ C.map (ι 0)).map ((p).F ^ a).val = P ((a + ·) '' S) ⊔ C.map (ι a) := by
  have he : ((p).F ^ a).val ∘ₗ ι 0 = ι a := by
    ext x
    rw [LinearMap.comp_apply, gluingOperators_F_zpow_vertex, zero_add]
  rw [Submodule.map_sup, map_gluingOperators_F_zpow_vertexSpan q l r U hu hv,
    ← Submodule.map_comp, he]

/-- An intertwiner preserves a vertex span enlarged at zero exactly when
it preserves the corresponding enlargement at any translate. -/
theorem map_gluing_vertexSpan_sup_map_le_iff (g : A) (S : Set ℤ)
    (C : Submodule R H) (C' : Submodule R H') (a : ℤ) :
    (P ((a + ·) '' S) ⊔ C.map (ι a)).map g.val ≤ Q ((a + ·) '' S) ⊔ C'.map (ι' a) ↔
      (P S ⊔ C.map (ι 0)).map g.val ≤ Q S ⊔ C'.map (ι' 0) := by
  have hf := (((p).mem_intertwiners_iff (p') g.val).mp g.property).1
  have he : g.val ∘ₗ ((p).F ^ a).val = ((p').F ^ a).val ∘ₗ g.val :=
    LinearMap.ext (TauCeti.apply_zpow_smul (a := (p).F) (b := (p').F) (f := g.val) hf a)
  have hi : Function.Injective ((p').F ^ a).val := MulAction.injective ((p').F ^ a)
  rw [← map_gluingOperators_F_zpow_vertexSpan_sup_map q l r U hu hv,
    ← map_gluingOperators_F_zpow_vertexSpan_sup_map q l' r' U' hu' hv',
    ← Submodule.map_comp, he, Submodule.map_comp, map_le_map_iff_of_injective hi]

variable {I J : Type*} (F : I → Submodule R H) (G : J → Submodule R H)
    (F' : I → Submodule R H') (G' : J → Submodule R H')
    (hl : Function.Injective l') (hr : Function.Injective r')
    (hf : ∃ i, l.range ⊔ F i = ⊤) (hg : ∃ j, r.range ⊔ G j = ⊤)
    (hf' : ∀ i, l'.range ≤ F' i) (hg' : ∀ j, r'.range ≤ G' j)

local notation "pairs" => {z : (H →ₗ[R] H') × (K →ₗ[R] K') //
  Function.Semiconj (fun x ↦ Prod.fst z x) (fun x ↦ val U x) (fun x ↦ val U' x) ∧
  Function.Semiconj (fun x ↦ Prod.snd z x) (fun x ↦ val B x) (fun x ↦ val B' x) ∧
  l' ∘ₗ Prod.snd z = Prod.fst z ∘ₗ l ∧ r' ∘ₗ Prod.snd z = Prod.fst z ∘ₗ r ∧
  (fun i ↦ Submodule.map (Prod.fst z) (F i)) ≤ F' ∧
  (fun j ↦ Submodule.map (Prod.fst z) (G j)) ≤ G'}

local notation "maps" => {g : A //
  (fun i ↦ Submodule.map (Subtype.val g) (P (Ici 1) ⊔ Submodule.map (ι 0) (F i))) ≤
    (fun i ↦ Q (Ici 1) ⊔ Submodule.map (ι' 0) (F' i)) ∧
  (fun j ↦ Submodule.map (Subtype.val g) (P (Iic (-1)) ⊔ Submodule.map (ι 0) (G j))) ≤
    (fun j ↦ Q (Iic (-1)) ⊔ Submodule.map (ι' 0) (G' j))}

include hl hr hf' hg'

/-- For an intertwiner induced by a vertex map, testing all the stages at
any one vertex is equivalent to testing the original two families. -/
private theorem map_gluing_refinements_le_iff (g : A) (f : H →ₗ[R] H')
    (he : ∀ i x, g.val (ι i x) = ι' i (f x)) (a : ℤ) :
    ((∀ i, (P (Ici (a + 1)) ⊔ (F i).map (ι a)).map g.val ≤
        Q (Ici (a + 1)) ⊔ (F' i).map (ι' a)) ∧
      ∀ j, (P (Iic (a - 1)) ⊔ (G j).map (ι a)).map g.val ≤
        Q (Iic (a - 1)) ⊔ (G' j).map (ι' a)) ↔
      (∀ i, (F i).map f ≤ F' i) ∧ ∀ j, (G j).map f ≤ G' j := by
  have hk := LinearMap.ker_eq_bot.mpr
    (vertex_injective_int V' L' D' a (fun _ _ ↦ hl) (fun _ _ ↦ hr))
  have side (S : Set ℤ) (C : Submodule R H) (C' : Submodule R H')
      (hc : (Q S).comap (ι' a) ≤ C') :
      (P S ⊔ C.map (ι a)).map g.val ≤ Q S ⊔ C'.map (ι' a) ↔ C.map f ≤ C' := by
    exact map_sup_map_le_iff (ι a) (ι' a) f g.val
      (g.val.map_vertexSpan_le S fun i _ x ↦ ⟨f x, (he i x).symm⟩) hc
      (fun x _ ↦ by rw [he, sub_self]; exact zero_mem _)
  refine and_congr (forall_congr' fun i ↦ side _ _ _ ?_)
    (forall_congr' fun j ↦ side _ _ _ ?_)
  · rw [comap_vertexSpan_right V' L' D' (Subset.refl _) self_mem_Ici, hk, sup_bot_eq]
    exact hf' i
  · have hb := comap_vertexSpan_left V' L' D' (i := a - 1) (Subset.refl _) self_mem_Iic
    rw [sub_add_cancel, hk, sup_bot_eq] at hb
    exact hb.le.trans (hg' j)

private theorem existsUnique_gluing_refinement_map (z : pairs) :
    ∃! g : maps, ∀ i x, g.val.val (ι i x) = ι' i (z.val.1 x) := by
  obtain ⟨g, ⟨he, -⟩, h⟩ := existsUnique_gluingIntertwiner q l r l' r' U U' hu hv hu' hv'
    z.val.1 z.val.2 z.property.1 z.property.2.2.1 z.property.2.2.2.1
  have ha := (map_gluing_refinements_le_iff q l r l' r' U U' hu hv hu' hv'
    F G F' G' hl hr hf' hg' g z.val.1 he 0).mpr z.property.2.2.2.2
  refine ⟨⟨g, ha⟩, he, fun b hb ↦ Subtype.ext (h b.val ⟨hb, fun S ↦ ?_⟩)⟩
  exact b.val.val.map_vertexSpan_le S fun i _ x ↦ ⟨z.val.1 x, (hb i x).symm⟩

include hf hg in
private theorem existsUnique_gluing_refinement_pair (g : maps) :
    ∃! z : pairs, ∀ i x, g.val.val (ι i x) = ι' i (z.val.1 x) := by
  have cut (S T : Set ℤ) (hs : insert 0 S = T) {C : Submodule R H} {C' : Submodule R H'}
      {Z : Submodule R H} (hc : Z ⊔ C = ⊤) (hz : Z ≤ (P S).comap (ι 0))
      (hm : (P S ⊔ C.map (ι 0)).map g.val.val ≤ Q S ⊔ C'.map (ι' 0)) :
      (P T).map g.val.val ≤ Q T := by
    rw [← hs, vertexSpan_insert, vertexSpan_insert]
    refine le_trans (map_mono (sup_le le_sup_left ?_))
      (hm.trans (sup_le_sup_left LinearMap.map_le_range _))
    rw [LinearMap.range_eq_map (ι 0), ← hc, Submodule.map_sup]
    exact sup_le_sup_right (map_le_iff_le_comap.mpr hz) _
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  have hL := cut _ (Iic 0)
    (by change insert 0 (Iic (Order.pred (0 : ℤ))) = _; rw [Iic_pred_eq_Iio, insert_Iio])
    hj (by
      have hb := comap_vertexSpan_left V L D (i := -1) (Subset.refl _) self_mem_Iic
      rw [neg_add_cancel] at hb
      exact le_sup_left.trans hb.ge) (g.property.2 j)
  have hR := cut _ (Ici 0)
    (by change insert 0 (Ici (Order.succ (0 : ℤ))) = _; rw [Ici_succ_eq_Ioi, insert_Ioi])
    hi (by
      have hb := comap_vertexSpan_right V L D (i := 0) (Subset.refl _) self_mem_Ici
      rw [zero_add] at hb
      exact le_sup_left.trans hb.ge) (g.property.1 i)
  obtain ⟨z, ⟨he, hX, hY, hlz, hrz⟩, h⟩ :=
    existsUnique_vertexMaps_of_map_Iic_le_of_map_Ici_le q l r l' r' U U' hu hv hu' hv'
      hl hr g.val hL hR
  have ha := (map_gluing_refinements_le_iff q l r l' r' U U' hu hv hu' hv'
    F G F' G' hl hr hf' hg' g.val z.1 he 0).mp g.property
  refine ⟨⟨z, hX, hY, hlz, hrz, ha⟩, he, fun b hb ↦ Subtype.ext (h b.val ?_)⟩
  exact ⟨hb, b.property.1, b.property.2.1, b.property.2.2.1, b.property.2.2.2.1⟩

local notation "forward" => existsUnique_gluing_refinement_map q l r l' r' U U' hu hv hu' hv'
  F G F' G' hl hr hf' hg'
local notation "backward" => existsUnique_gluing_refinement_pair q l r l' r' U U' hu hv hu' hv'
  F G F' G' hl hr hf hg hf' hg'

/-- Compatible pairs preserving both families on the vertex correspond
bijectively to intertwiners preserving their refinements at zero. It
suffices that each source family reaches the whole vertex modulo the
respective edge and that each target stage contains the corresponding
edge image. Only the target legs must be injective. -/
def gluingRefinementHomEquiv : pairs ≃ maps where
  toFun z := (forward z).exists.choose
  invFun g := (backward g).exists.choose
  left_inv z := (backward _).unique (backward _).exists.choose_spec (forward z).exists.choose_spec
  right_inv g := (forward _).unique (forward _).exists.choose_spec (backward g).exists.choose_spec

local notation "e" => gluingRefinementHomEquiv q l r l' r' U U' hu hv hu' hv'
  F G F' G' hl hr hf hg hf' hg'

include hf hg in
@[simp] theorem gluingRefinementHomEquiv_apply_vertex (z : pairs) (a : ℤ) (x : H) :
    (e z).val.val (ι a x) = ι' a (z.val.1 x) :=
  (forward z).exists.choose_spec a x

include hf hg in
@[simp] theorem gluingRefinementHomEquiv_symm_apply_vertex (g : maps) (a : ℤ) (x : H) :
    ι' a (((e).symm g).val.1 x) = g.val.val (ι a x) :=
  ((backward g).exists.choose_spec a x).symm

include hf hg in
/-- The extension respects both families at every integer translate,
although its type only tests the two refinements at zero. -/
theorem gluingRefinementHomEquiv_map_le (z : pairs) (a : ℤ) :
    (∀ i, (P (Ici (a + 1)) ⊔ (F i).map (ι a)).map (e z).val.val ≤
        Q (Ici (a + 1)) ⊔ (F' i).map (ι' a)) ∧
    ∀ j, (P (Iic (a - 1)) ⊔ (G j).map (ι a)).map (e z).val.val ≤
        Q (Iic (a - 1)) ⊔ (G' j).map (ι' a) := by
  have h := map_gluing_vertexSpan_sup_map_le_iff q l r l' r' U U' hu hv hu' hv' (e z).val
  constructor
  · intro i
    simpa only [Set.image_const_add_Ici] using
      (h (Ici 1) (F i) (F' i) a).mpr ((e z).property.1 i)
  · intro j
    simpa only [Set.image_const_add_Iic, sub_eq_add_neg] using
      (h (Iic (-1)) (G j) (G' j) a).mpr ((e z).property.2 j)

end Units
