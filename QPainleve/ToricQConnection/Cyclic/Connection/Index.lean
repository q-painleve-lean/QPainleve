/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Ordered
public import QPainleve.ToricQConnection.Filtration.FlaggedRayModule.Index
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.Invariants
import QPainleve.ToricQConnection.Cyclic.Connection.Degree
import QPainleve.RingTheory.Spectrum.Prime.RingHom
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# From fixed degree to fixed index

On the full subcategory of cyclic connections with prescribed boundary
parameters, the inverse image of the index condition is exactly the
degree condition. This restricts fully faithful reconstruction before
imposing stability.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.CyclicConnection

universe u v w

variable {R : Type u} [CommRing R]

variable {I : (projectiveLine R).IdealSheafData}
    {ι : Fin 2 → Type w} {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {q : Rˣ} {hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1)}
open Module Module.Basis QPainleve.AlgebraicGeometry.projectiveLine

section

variable (t : ∀ l : (Σ i, ι i), Fin (r l.1 l.2) → R)
    (d : ∀ l : (Σ i, ι i), Fin (r l.1 l.2) → ℕ)

local notation "P" => rayParameters (q := q) (hI := hI) (m := m) (a := a) (r := r) t d

/-- The degree stratum inside the category with prescribed boundary data. -/
def hasFiberDegree (e : ℤ) : ObjectProperty (P).FullSubcategory :=
  fun E ↦ ∀ x, fiberDegree E.obj.connection.sheaf x = e

theorem hasFiberDegree_iff (e : ℤ) (E : (P).FullSubcategory) :
    hasFiberDegree (q := q) (hI := hI) (m := m) (a := a) (r := r) t d e E ↔
      ∀ x, fiberDegree E.obj.connection.sheaf x = e := by rfl

instance (e : ℤ) :
    (hasFiberDegree (q := q) (hI := hI) (m := m) (a := a) (r := r) t d e).IsClosedUnderIsomorphisms
      where
  of_iso {E F} f hE x := by
    let φ : E.obj.connection.sheaf.obj ≅ F.obj.connection.sheaf.obj :=
      { hom := f.hom.hom.hom.hom.hom.hom
        inv := f.inv.hom.hom.hom.hom.hom
        hom_inv_id := congrArg (fun g : E ⟶ E ↦ g.hom.hom.hom.hom.hom) f.hom_inv_id
        inv_hom_id := congrArg (fun g : F ⟶ F ↦ g.hom.hom.hom.hom.hom) f.inv_hom_id }
    rw [← congrFun (fiberDegree_eq_of_iso φ) x]
    exact hE x

end

variable [∀ i, Fintype (ι i)]
    {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {ρ : (Σ i, ι i) → N}
    (hx : ∀ l, b.repr (ρ l) 0 = m l.1 l.2 * (if l.1 = 0 then (1 : ℤ) else -1))
    (hy : ∀ l, b.repr (ρ l) 1 = a l.1 l.2)

variable (t : ∀ l : (Σ i, ι i), Fin (r l.1 l.2) → R)
    (d : ∀ l : (Σ i, ι i), Fin (r l.1 l.2) → ℕ)

local notation "P" => rayParameters (q := q) (hI := hI) (m := m) (a := a) (r := r) t d
local notation "G" => flaggedRayFunctor (q := q) (hI := hI) (r := r) h hb hx hy t d

local notation "A(" e ")" => hasFiberDegree (q := q) (hI := hI) (m := m) (a := a) (r := r) t d e
local notation "L(" e ")" =>
  FlaggedRayModule.hasIndex (o := o) (h := h) (q := q) (v := ρ) (t := t) (d := d) e

attribute [local instance] Submodule.extendedGroup

/-- For arbitrary signed degree there is one numerical proviso over the
zero ring. On any nonempty base, the index is exactly the fibre degree. -/
theorem hasIndex_flaggedRayFunctor_obj_iff (E : (P).FullSubcategory) (e : ℤ) :
    L(e) ((G).obj E) ↔
      (Subsingleton R → ∃ n : ℕ, 0 ≤ e + n * ∑ i, ((∑ j, d i j : ℕ) : ℤ)) ∧ A(e) E := by
  rw [FlaggedRayModule.hasIndex_iff_forall_index _ e 0, hasFiberDegree_iff,
    flaggedRayFunctor_obj, flaggedRayModule_underlying]
  refine and_congr_right fun _ ↦ ?_
  rw [PrimeSpectrum.forall_iff_forall_comap_bot]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  have hi := (E.obj.finite_and_index_filtrationDiagonal_rayModule_baseChange h hb hx hy 0 K).2.2
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at hi ⊢
  exact iff_of_eq (congrArg (· = e) hi)

/-- The nonnegative degree strata pull back from the corresponding
index strata, including over the empty affine scheme. -/
theorem inverseImage_hasIndex_flaggedRayFunctor (e : ℕ) :
    (L(e)).inverseImage G = A(e) := by
  ext E
  rw [ObjectProperty.prop_inverseImage_iff, hasIndex_flaggedRayFunctor_obj_iff,
    and_iff_right (fun _ ↦ ⟨0, by simp⟩)]

/-- Recover the ordered affine family of a cyclic connection of fixed degree. -/
def fixedDegreeFunctor (e : ℕ) :
    (A(e)).FullSubcategory ⥤ (L(e)).FullSubcategory :=
  (L(e)).lift ((A(e)).ι ⋙ G) (by
    intro E
    change (L(e)).inverseImage G E.obj
    rw [inverseImage_hasIndex_flaggedRayFunctor]
    exact E.property)

local notation "F(" e ")" => fixedDegreeFunctor (q := q) (hI := hI) (r := r) h hb hx hy t d e

/-- Forgetting the index stratum recovers the ordered ray functor on the
degree stratum. -/
theorem fixedDegreeFunctor_comp_ι (e : ℕ) :
    (F(e)) ⋙ (L(e)).ι = (A(e)).ι ⋙ G :=
  ObjectProperty.lift_comp_ι _ _ _

@[simp] theorem fixedDegreeFunctor_obj_obj (e : ℕ) (E : (A(e)).FullSubcategory) :
    ((F(e)).obj E).obj = (G).obj E.obj := by rfl

@[simp] theorem fixedDegreeFunctor_map_hom (e : ℕ) {E F : (A(e)).FullSubcategory} (f : E ⟶ F) :
    ((F(e)).map f).hom =
      eqToHom (fixedDegreeFunctor_obj_obj h hb hx hy t d e E) ≫
        (G).map f.hom ≫
        eqToHom (fixedDegreeFunctor_obj_obj h hb hx hy t d e F).symm :=
  ObjectProperty.map_hom_of_comp_ι_eq (fixedDegreeFunctor_comp_ι h hb hx hy t d e) f
    (fixedDegreeFunctor_obj_obj h hb hx hy t d e E)
    (fixedDegreeFunctor_obj_obj h hb hx hy t d e F)

instance (e : ℕ) : (F(e)).Faithful := by unfold fixedDegreeFunctor; infer_instance

instance (e : ℕ) : (F(e)).Full := by unfold fixedDegreeFunctor; infer_instance

end QPainleve.ToricQConnection.CyclicConnection
