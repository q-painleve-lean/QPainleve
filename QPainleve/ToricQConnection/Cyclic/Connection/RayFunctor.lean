/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Reconstruction
public import QPainleve.ToricQConnection.Cyclic.Connection.Restriction
public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.LaurentFunctor

/-!
# Functorial reconstruction from the expansions at both ends

The ordered positions can be chosen independently on the rays.
A morphism of the resulting ray modules automatically preserves these
positions. Only the omitted positions remain to be tested.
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

variable {I : (projectiveLine R).IdealSheafData}
    {ι : Fin 2 → Type w} {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {q : Rˣ} {hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1)}
open Module Module.Basis QPainleve.AlgebraicGeometry.projectiveLine
open scoped TorusAtZero

variable [∀ i, Finite (ι i)]
    {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    (h : finrank ℤ N = 2) {b : Basis (Fin 2) ℤ N} (hb : b.orientation = o)
    {ρ : (Σ i, ι i) → N}
    (hx : ∀ l, b.repr (ρ l) 0 = m l.1 l.2 * (if l.1 = 0 then (1 : ℤ) else -1))
    (hy : ∀ l, b.repr (ρ l) 1 = a l.1 l.2)

local notation "lastStage" => fun l : (Σ i, ι i) ↦ Fin.last (r (Sigma.fst l) (Sigma.snd l))

variable (s : ∀ l : (Σ i, ι i), Fin (r l.1 l.2 + 1))

local notation "Y(" E ")" => rayModule E h hb hx hy s
local notation "A(" E ")" => torusAction R q hI (connection E)

variable {E F : CyclicConnection.{u, v, w} q hI m a r}

/-- Read off one integral filtration per ray at the chosen ordered positions.
A horizontal map preserves every translate, so the construction works for
any position, including the first and last. -/
@[expose] def rayFunctor :
    CyclicConnection.{u, v, w} q hI m a r ⥤ RayModule.{u, u} o h q ρ where
  obj E := Y(E)
  map {E F} f :=
    ⟨f.linear, fun z ↦ ((A(E)).mem_intertwiners_iff_semiconj_lift A(F) f.linear).mp
      f.mem_intertwiners (coordinateEquiv o h q hb z), by
        intro l n
        simp only [rayModule_step_eq_cutRow, cutRow_eq_step]
        exact f.mapsTo_step _ _ _ _⟩
  map_id E := RayModule.hom_ext (id_linear E)
  map_comp f g := RayModule.hom_ext (comp_linear f g)

local notation "T" => rayFunctor (q := q) (hI := hI) (r := r) h hb hx hy s

@[simp] theorem rayFunctor_obj (E : CyclicConnection.{u, v, w} q hI m a r) :
    (T).obj E = Y(E) := by rfl

@[simp] theorem rayFunctor_map_linear (f : E ⟶ F) :
    ((T).map f).linear = f.linear := by rfl

instance : (T).Faithful where
  map_injective hf := linear_injective (congrArg RayModule.Hom.linear hf)

local notation "M(" E ")" => ObjectProperty.FullSubcategory.obj (sheaf (connection E))
local notation "H(" E ")" => Γ(M(E), U)

/-- A morphism at selected positions lifts uniquely to the ordered
flags precisely when it preserves one translate at each remaining stage.
The translates may be prescribed separately. -/
theorem existsUnique_rayFunctor_map_eq_iff (g : Y(E) ⟶ Y(F))
    (k : ∀ i j, Fin (r i j + 1) → ℤ) :
    (∃! f : E ⟶ F, (T).map f = g) ↔
      ∀ i j l, l ≠ s ⟨i, j⟩ →
        Set.MapsTo (show H(E) →ₗ[R] H(F) from g.linear)
          (E.step i j (k i j l) l) (F.step i j (k i j l) l) := by
  let u : H(E) →ₗ[R] H(F) := g.linear
  have ht : u ∈ (A(E)).intertwiners A(F) := by
    rw [Operators.mem_intertwiners_iff_semiconj_lift]
    intro z
    obtain ⟨z, rfl⟩ := (coordinateEquiv o h q hb).surjective z
    exact g.intertwine z
  refine Iff.trans (b := ∃! f : E ⟶ F, f.linear = u) (existsUnique_congr fun f ↦
    ⟨fun hfg ↦ (rayFunctor_map_linear h hb hx hy s f).symm.trans
      (congrArg RayModule.Hom.linear hfg), fun hfg ↦ RayModule.hom_ext hfg⟩) ?_
  rw [existsUnique_linear_eq_iff E F k, and_iff_right ht]
  refine ⟨fun H i j l _ ↦ H i j l, fun H i j l ↦ ?_⟩
  by_cases hl : l = s ⟨i, j⟩
  · subst l
    have hm := g.mapsTo ⟨i, j⟩ (k i j (s ⟨i, j⟩) -
      (if i = 0 then 0 else (m i j : ℤ)))
    simp only [rayModule_step_eq_cutRow, cutRow_eq_step, sub_add_cancel] at hm
    exact hm
  · exact H i j l hl

local notation "hc" => Orientation.coord_one_transverse_coord_zero o h hb

variable (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hv : ∀ l, IsPrimitive (ρ l))
    (hn : ∀ l, b.coord 0 (ρ l) ≠ 0)
    (hi : Function.Injective ρ)

local notation "cut" => fun l : (Σ i, ι i) ↦ (0 : ℤ) - ite (Sigma.fst l = 0) 0
  (m (Sigma.fst l) (Sigma.snd l) : ℤ)
local notation "X(" E ")" => rayModule E h hb hx hy lastStage
local notation "T₀" => rayFunctor (q := q) (hI := hI) (r := r) h hb hx hy lastStage
local notation "G" => RayModule.transverseFunctor hq hv hn hc cut hI hi
local notation "η(" E ")" =>
  RayModule.transverseFunctor_obj hq hv hn hc cut hI hi (Functor.obj T₀ E)
local notation "recover(" E ")" =>
  existsUnique_iso_connection E h hb hx hy hq
local notation "ε(" E ")" => Exists.choose (ExistsUnique.exists recover(E))

private theorem comparison_naturality (f : E ⟶ F) :
    (RayModule.connectionHomEquiv hq hv hn hc cut hI hi X(E) X(F)).symm
      ((T₀).map f) ≫ (ε(F)).hom = (ε(E)).hom ≫ f.hom := by
  apply (torusHomEquiv R q hI _ _).injective
  apply Subtype.ext
  rw [torusHomEquiv_apply, torusHomEquiv_apply]
  apply LinearMap.ext
  intro z
  simp only [LinearMap.restrictScalars_apply, AlgebraicGeometry.Scheme.Modules.Hom.appₗ_apply,
    ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
    AlgebraicGeometry.Scheme.Modules.Hom.comp_app_apply]
  have he := RayModule.connectionSectionsEquiv_app hq hv hn hc cut hI hi
    ((RayModule.connectionHomEquiv hq hv hn hc cut hI hi X(E) X(F)).symm
      ((T₀).map f)) z
  erw [Equiv.apply_symm_apply] at he
  erw [(recover(F)).exists.choose_spec, (recover(E)).exists.choose_spec]
  exact he.trans (f.linear_apply _)

/-- The comparison with the input connection is natural on all
flag-preserving maps. The end positions are the last positions, and
the compensating negative cut restores the original infinity chart. -/
def reconstructionIso :
    (T₀ ⋙ G) ≅ forget (q := q) (hI := hI) (m := m) (a := a) (r := r) :=
  NatIso.ofComponents (fun E ↦ eqToIso η(E) ≪≫ ε(E) ≪≫ (eqToIso (forget_obj E)).symm) (by
    intro E F f
    dsimp only [Functor.comp_obj, Functor.comp_map]
    simp only [RayModule.transverseFunctor_map, forget_map,
      Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    rw [← Category.assoc, ← Category.assoc, cancel_mono]
    exact comparison_naturality h hb hx hy hq hv hn hi f)

@[simp] theorem reconstructionIso_app (E : CyclicConnection.{u, v, w} q hI m a r) :
    (reconstructionIso h hb hx hy hq hv hn hi).app E =
      eqToIso η(E) ≪≫ ε(E) ≪≫ (eqToIso (forget_obj E)).symm := by rfl

@[simp] theorem reconstructionIso_hom_app (E : CyclicConnection.{u, v, w} q hI m a r) :
    (reconstructionIso h hb hx hy hq hv hn hi).hom.app E =
      eqToHom η(E) ≫ (ε(E)).hom ≫ eqToHom (forget_obj E).symm := by rfl

@[simp] theorem reconstructionIso_inv_app (E : CyclicConnection.{u, v, w} q hI m a r) :
    (reconstructionIso h hb hx hy hq hv hn hi).inv.app E =
      eqToHom (forget_obj E) ≫ (ε(E)).inv ≫ eqToHom (η(E)).symm := by
  exact Category.assoc _ _ _

end QPainleve.ToricQConnection.CyclicConnection
