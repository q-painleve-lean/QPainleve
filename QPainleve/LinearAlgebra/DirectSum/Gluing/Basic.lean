/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.DirectSum.Module
import Mathlib.Algebra.Exact.Basic
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Gluing vertex modules along edge modules

Each edge has a module mapping to the modules at both endpoints. The gluing
identifies the two images by quotienting the direct sum of vertex modules
by the range of the boundary. The universal property and spanning formula
apply without injectivity or finiteness hypotheses.
-/

public noncomputable section

open scoped DirectSum
open LinearMap
open _root_.DirectSum

namespace QPainleve.DirectSum

variable {R : Type*} [Ring R] {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : V → Type*) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    {K : E → Type*} [∀ e, AddCommGroup (K e)] [∀ e, Module R (K e)]
    (s t : E → V) (l : ∀ e, K e →ₗ[R] H (s e)) (r : ∀ e, K e →ₗ[R] H (t e))

/-- The signed difference between the two endpoint maps on each edge. -/
def gluingBoundary : (⨁ e, K e) →ₗ[R] ⨁ i, H i :=
  toModule R E _ fun e ↦ (lof R V H (s e)).comp (l e) - (lof R V H (t e)).comp (r e)

theorem gluingBoundary_def :
    gluingBoundary H s t l r =
      toModule R E _ fun e ↦ (lof R V H (s e)).comp (l e) - (lof R V H (t e)).comp (r e) :=
  (rfl)

@[simp] theorem gluingBoundary_lof (e : E) (x : K e) :
    gluingBoundary H s t l r (lof R E K e x) =
      lof R V H (s e) (l e x) - lof R V H (t e) (r e x) := by
  rw [gluingBoundary_def, toModule_lof, LinearMap.sub_apply, comp_apply, comp_apply]

/-- The module obtained by identifying the two images of each edge module. -/
abbrev Gluing := (⨁ i, H i) ⧸ (gluingBoundary H s t l r).range

namespace Gluing

local notation "W" => Gluing H s t l r
local notation "δ" => gluingBoundary H s t l r

/-- The canonical map from a vertex module to the gluing. -/
def vertex (i : V) : H i →ₗ[R] W := (δ).range.mkQ.comp (lof R V H i)

local notation "ι" => vertex H s t l r

theorem vertex_def (i : V) : ι i = (δ).range.mkQ.comp (lof R V H i) := (rfl)

-- Use the vertex before the general Submodule.mkQ_apply rule unfolds the representative.
@[simp high] theorem mkQ_lof (i : V) (x : H i) :
    (δ).range.mkQ (lof R V H i x) = ι i x := (rfl)

/-- A vertex element vanishes precisely when it is a boundary. -/
theorem vertex_eq_zero_iff (i : V) (x : H i) :
    ι i x = 0 ↔ lof R V H i x ∈ (δ).range :=
  Submodule.Quotient.mk_eq_zero _

/-- The two endpoint maps agree in the gluing. -/
theorem vertex_left_eq_vertex_right (e : E) (x : K e) :
    ι (s e) (l e x) = ι (t e) (r e x) := by
  rw [← mkQ_lof, ← mkQ_lof, ← sub_eq_zero, ← map_sub,
    ← gluingBoundary_lof H s t l r, ← mem_ker, Submodule.ker_mkQ]
  exact mem_range_self _ _

/-- The common map from an edge module to the gluing. -/
def edge (e : E) : K e →ₗ[R] W := (ι (s e)).comp (l e)

@[simp] theorem edge_apply (e : E) (x : K e) : edge H s t l r e x = ι (s e) (l e x) := by rfl

/-- The edge map factors through its source vertex. -/
theorem edge_eq_vertex_comp_left (e : E) : edge H s t l r e = (ι (s e)).comp (l e) := (rfl)

theorem edge_eq_vertex_comp_right (e : E) : edge H s t l r e = (ι (t e)).comp (r e) :=
  LinearMap.ext (vertex_left_eq_vertex_right H s t l r e)

/-- The vertex images generate the gluing. -/
theorem iSup_range_vertex : ⨆ i, (ι i).range = ⊤ := by
  rw [← range_toModule, range_eq_top]
  have he : toModule R V _ (ι) = (δ).range.mkQ :=
    LinearMap.ext fun z ↦ (toModule.unique R (δ).range.mkQ z).symm
  rw [he]
  exact (δ).range.mkQ_surjective

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A map out of the gluing is determined by its restrictions to the vertices. -/
@[ext high + 1] theorem hom_ext {a b : W →ₗ[R] M}
    (h : ∀ i x, a (ι i x) = b (ι i x)) : a = b := by
  apply Submodule.hom_ext_of_iSup_eq_top (iSup_range_vertex H s t l r)
  rintro i _ ⟨x, rfl⟩
  exact h i x

section

variable {H s t l r}

/-- If a map acts vertex by vertex, its value on any representative is
given by applying those maps componentwise. The edge sets may differ. -/
theorem map_mk_eq_mk_lmap {S F : Type*} [Ring S] [SMul R S] [DecidableEq F]
    {T : V → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module S (T i)]
    [∀ i, Module R (T i)] [∀ i, IsScalarTower R S (T i)]
    {J : F → Type*} [∀ e, AddCommGroup (J e)] [∀ e, Module S (J e)]
    {a b : F → V} {p : ∀ e, J e →ₗ[S] T (a e)} {q : ∀ e, J e →ₗ[S] T (b e)}
    (g : Gluing H s t l r →ₗ[R] Gluing T a b p q)
    (f : ∀ i, H i →ₗ[R] T i)
    (h : ∀ i x, g (vertex H s t l r i x) = vertex T a b p q i (f i x))
    (z : ⨁ i, H i) :
    g (Submodule.Quotient.mk z) = Submodule.Quotient.mk (_root_.DirectSum.lmap f z) := by
  have he : g.comp (gluingBoundary H s t l r).range.mkQ =
      ((gluingBoundary T a b p q).range.mkQ.restrictScalars R).comp
        (_root_.DirectSum.lmap f) := by
    apply _root_.DirectSum.linearMap_ext R
    intro i
    apply LinearMap.ext
    intro x
    simp only [comp_apply, mkQ_lof, restrictScalars_apply, _root_.DirectSum.lmap_lof, h]
    erw [mkQ_lof T a b p q]
  exact DFunLike.congr_fun he z

end

variable (f : ∀ i, H i →ₗ[R] M)
    (hf : ∀ e x, f (s e) (l e x) = f (t e) (r e x))

/-- Extend a compatible family of maps from the vertices. -/
def lift : W →ₗ[R] M :=
  (δ).range.liftQ (toModule R V M f) (by
    rw [range_le_ker_iff]
    apply _root_.DirectSum.linearMap_ext R
    intro e
    apply LinearMap.ext
    intro x
    rw [comp_apply, comp_apply, gluingBoundary_lof, map_sub, toModule_lof, toModule_lof,
      hf, sub_self, comp_apply, LinearMap.zero_apply])

/-- Evaluate the lift on a direct-sum representative. -/
@[simp] theorem lift_mk (z : ⨁ i, H i) :
    lift H s t l r f hf (Submodule.Quotient.mk z) = toModule R V M f z := (rfl)

@[simp] theorem lift_vertex (i : V) (x : H i) :
    lift H s t l r f hf (ι i x) = f i x := by
  change (toModule R V M f) (lof R V H i x) = _
  rw [toModule_lof]

/-- A lift is injective exactly when the edge relations generate the kernel
of the induced map on the direct sum. -/
theorem injective_lift_iff_ker_eq_range :
    Function.Injective (lift H s t l r f hf) ↔ ker (toModule R V M f) = (δ).range := by
  rw [← ker_eq_bot, lift, ker_eq_bot_range_liftQ_iff]

theorem range_lift : (lift H s t l r f hf).range = ⨆ i, (f i).range := by
  rw [lift, Submodule.range_liftQ, range_toModule]

section

open Submodule

variable {H s t l r} {H' : V → Type*} [∀ i, AddCommGroup (H' i)] [∀ i, Module R (H' i)]
    {K' : E → Type*} [∀ i, AddCommGroup (K' i)] [∀ i, Module R (K' i)]
    {l' : ∀ i, K' i →ₗ[R] H' (s i)} {r' : ∀ i, K' i →ₗ[R] H' (t i)}

local notation "ι'" => vertex H' s t l' r'

/-- The vertexwise inverse descends if each target left leg lifts to the
source left leg and the opposite vertices embed in the target gluing. -/
theorem bijective_of_comap_range_le (g : Gluing H s t l r →ₗ[R] Gluing H' s t l' r')
    (f : ∀ i, H i ≃ₗ[R] H' i) (hg : ∀ i x, g (ι i x) = ι' i (f i x))
    (hi : ∀ e, Function.Injective (ι' (t e)))
    (hl : ∀ e, (range (l' e)).comap (f (s e)).toLinearMap ≤ range (l e)) :
    Function.Bijective g := by
  let m := fun i ↦ (ι i).comp (f i).symm.toLinearMap
  have hm (e) (x) : m (s e) (l' e x) = m (t e) (r' e x) := by
    have hu : (f (s e)).symm (l' e x) ∈ (range (l' e)).comap (f (s e)).toLinearMap := by
      rw [mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      exact mem_range_self _ _
    obtain ⟨y, hy⟩ := hl e hu
    have h : ι (s e) (l e y) = ι (t e) (r e y) := vertex_left_eq_vertex_right H s t l r e y
    have hr : r e y = (f (t e)).symm (r' e x) := by
      apply (f (t e)).injective
      apply hi e
      rw [LinearEquiv.apply_symm_apply, ← hg, ← h, hg, hy, LinearEquiv.apply_symm_apply]
      exact vertex_left_eq_vertex_right H' s t l' r' e x
    simp only [m, comp_apply, LinearEquiv.coe_toLinearMap, ← hy, ← hr, h]
  let d := lift H' s t l' r' m hm
  have hd : d.comp g = LinearMap.id := by
    apply hom_ext H s t l r
    intro i x
    simp [d, m, hg]
  have hd' : g.comp d = LinearMap.id := by
    apply hom_ext H' s t l' r'
    intro i x
    simp [d, m, hg]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨d, DFunLike.congr_fun hd, DFunLike.congr_fun hd'⟩

end

end Gluing

end QPainleve.DirectSum
