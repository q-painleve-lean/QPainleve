/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.Rigidity
import TauCeti.CategoryTheory.Aut.Torsor

/-!
# Scalar automorphisms of stable index-one ray modules

All endomorphisms are scalars over the given field. In particular any
nonzero morphism between stable objects of the same type trivializes
their space of intertwiners, and the units act simply transitively
on the isomorphisms.
-/

public noncomputable section

open CategoryTheory Module Submodule TauCeti

namespace QPainleve.IntegralTorus.RayModule

universe u w

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {K : Type u} [Field K]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Kˣ} {v : ι → N}
    {X Y : RayModule.{u, w} o h q v}

local notation "st(" X ")" => IsIndexStable (action X) (fun i ↦ step X i 0)
local notation "idx(" X ")" => LinearMap.index (filtrationDiagonal (step X) 0)
local notation "gr(" X "," i ")" => Submodule.Subquotient (step X i 0) (step X i 1)

variable [Finite ι] (hq : ¬ IsOfFinOrder q) (hu : ∀ i, IsPrimitive (v i))
    (hX : st(X)) (hi : idx(X) = 1)

include hq hu hX hi in
/-- The natural algebra map from the ground field is bijective. -/
theorem bijective_algebraMap_end :
    Function.Bijective (algebraMap K (CategoryTheory.End X)) := by
  have hn := LinearMap.finrank_ker_pos_of_index_pos
    (show 0 < idx(X) by rw [hi]; exact zero_lt_one)
  have := Module.finite_of_finrank_pos hn
  have := Module.finrank_pos_iff.mp hn
  have : Nontrivial X.carrier :=
    (LinearMap.ker (filtrationDiagonal X.step 0)).subtype_injective.nontrivial
  have : Nontrivial (CategoryTheory.End X) := by
    refine ⟨0, 1, fun h ↦ ?_⟩
    have he := congrArg (fun e : CategoryTheory.End X ↦ e.asHom.linear) h
    change (0 : X ⟶ X).linear = (𝟙 X : X ⟶ X).linear at he
    rw [zero_linear, id_linear] at he
    obtain ⟨x, hx⟩ := exists_ne (0 : X.carrier)
    exact hx (DFunLike.congr_fun he.symm x)
  refine ⟨(algebraMap K (CategoryTheory.End X)).injective, fun f ↦ ?_⟩
  obtain ⟨r, hr⟩ := Module.End.filteredCentralizer_eq_bot_iff.mp
    (filteredCentralizer_eq_bot hq hu hX hi) f.asHom.linear
    (fun z ↦ LinearMap.ext (f.asHom.intertwine z))
    (fun i ↦ map_le_iff_le_comap.mpr (f.asHom.mapsTo i 0))
  refine ⟨r, CategoryTheory.End.ext (hom_ext ?_)⟩
  rw [Algebra.algebraMap_eq_smul_one, CategoryTheory.End.smul_asHom, smul_linear]
  exact hr.symm

/-- Scalar multiplication identifies the ground field with the endomorphism algebra. -/
def scalarEndEquiv : K ≃ₐ[K] CategoryTheory.End X :=
  AlgEquiv.ofBijective (Algebra.ofId K _) (bijective_algebraMap_end hq hu hX hi)

local notation "E" => scalarEndEquiv hq hu hX hi

@[simp] theorem scalarEndEquiv_apply (r : K) :
    E r = algebraMap K (CategoryTheory.End X) r := by rfl

/-- The automorphism group over the ground field consists of the scalar units. -/
def scalarAutEquiv : Kˣ ≃* Aut X :=
  (Units.mapEquiv (E).toMulEquiv).trans (Aut.unitsEndEquivAut X)

local notation "U" => scalarAutEquiv hq hu hX hi

@[simp] theorem scalarAutEquiv_hom (r : Kˣ) :
    (U r).asIso.hom = (r : K) • 𝟙 X := by rfl

@[simp] theorem scalarAutEquiv_inv (r : Kˣ) :
    (U r).asIso.inv = (↑r⁻¹ : K) • 𝟙 X := by rfl

@[simp] theorem scalarAutEquiv_symm_smul (e : Aut X) :
    (↑((U).symm e) : K) • 𝟙 X = e.asIso.hom := by
  rw [← scalarAutEquiv_hom hq hu hX hi, MulEquiv.apply_symm_apply]

include hq hu hX hi in
/-- Each pair of isomorphisms differs by a unique scalar unit. -/
theorem existsUnique_unit_smul (f g : X ≅ Y) :
    ∃! r : Kˣ, (r : K) • f.hom = g.hom := by
  refine ((U).toEquiv.existsUnique_congr fun r ↦ ?_).mpr (Iso.existsUnique_op_smul_eq f g)
  rw [Iso.ext_iff, Aut.op_smul_iso_hom, MulOpposite.unop_op, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv, scalarAutEquiv_hom, Linear.smul_comp, Category.id_comp]

/-- Trivialize the Hom space using a specified isomorphism. Stability
and index one need only be known for its source. -/
def scalarHomEquiv (e : X ≅ Y) : K ≃ₗ[K] (X ⟶ Y) :=
  (E).toLinearEquiv.trans (CategoryTheory.End.linearEquiv.trans
    (Linear.homCongr K (Iso.refl X) e))

@[simp] theorem scalarHomEquiv_apply (e : X ≅ Y) (r : K) :
    scalarHomEquiv hq hu hX hi e r = r • e.hom := by
  change (𝟙 X ≫ (r • 𝟙 X)) ≫ e.hom = _
  rw [Category.id_comp, Linear.smul_comp, Category.id_comp]

@[simp] theorem scalarHomEquiv_symm_hom (e : X ≅ Y) :
    (scalarHomEquiv hq hu hX hi e).symm e.hom = 1 := by
  rw [LinearEquiv.symm_apply_eq, scalarHomEquiv_apply, one_smul]

include hq hu hX hi in
/-- Each nonzero morphism generates the Hom space between stable
index-one objects of the same grade dimensions. -/
theorem existsUnique_smul (hY : st(Y)) (hj : idx(Y) = 1)
    (hd : ∀ i, finrank K gr(X,i) = finrank K gr(Y,i))
    {f : X ⟶ Y} (hf : f ≠ 0) (g : X ⟶ Y) :
    ∃! r : K, r • f = g := by
  have := isIso_of_ne_zero hq hu hX hY hd (by rw [hi]; exact zero_lt_one) (hi.trans hj.symm) hf
  simpa only [scalarHomEquiv_apply, asIso_hom] using
    (scalarHomEquiv hq hu hX hi (asIso f)).bijective.existsUnique g

include hq hu hX hi in
/-- The Hom space has rank one on isomorphic pairs and rank zero
elsewhere. This does not presuppose finite dimensionality of the Hom space. -/
theorem rank_hom (hY : st(Y)) (hj : idx(Y) = 1)
    (hd : ∀ i, finrank K gr(X,i) = finrank K gr(Y,i)) [Decidable (Nonempty (X ≅ Y))] :
    Module.rank K (X ⟶ Y) = if Nonempty (X ≅ Y) then 1 else 0 := by
  split
  · next he =>
      obtain ⟨e⟩ := he
      simpa using (scalarHomEquiv hq hu hX hi e).lift_rank_eq.symm
  · next he =>
      have : Subsingleton (X ⟶ Y) := subsingleton_of_forall_eq (0 : X ⟶ Y) fun f ↦ by
        by_contra hf
        have := isIso_of_ne_zero hq hu hX hY hd (by omega) (hi.trans hj.symm) hf
        exact he ⟨asIso f⟩
      exact rank_subsingleton' _ _

end QPainleve.IntegralTorus.RayModule
