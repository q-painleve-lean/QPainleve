/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Connection.Ray.Basic
public import QPainleve.ToricQConnection.Cyclic.Connection.Restriction

/-!
# The sections functor to affine ray modules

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

variable (s : ∀ l : (Σ i, ι i), Fin (r l.1 l.2 + 1))

local notation "Y(" E ")" => rayModule E h hb hx hy s
local notation "A(" E ")" => torusAction R q hI (connection E)

variable {E F : CyclicConnection.{u, v, w} q hI m a r}

/-- Read off one integral filtration per ray at the chosen ordered positions.
A horizontal map preserves every translate, so the construction works for
any position, including the first and last. -/
def rayFunctor :
    CyclicConnection.{u, v, w} q hI m a r ⥤ RayModule.{u, u} o h q ρ where
  obj E := Y(E)
  map {E F} f :=
    ⟨f.linear, fun z ↦ ((A(E)).mem_intertwiners_iff_semiconj_lift A(F) f.linear).mp
      f.mem_intertwiners (coordinateEquiv o h q hb z), by
        intro l n
        simp only [rayModule_step]
        exact f.mapsTo_step _ _ _ _⟩
  map_id E := RayModule.hom_ext (id_linear E)
  map_comp f g := RayModule.hom_ext (comp_linear f g)

local notation "T" => rayFunctor (q := q) (hI := hI) (r := r) h hb hx hy s

@[simp] theorem rayFunctor_obj (E : CyclicConnection.{u, v, w} q hI m a r) :
    (T).obj E = Y(E) := by rfl

@[simp↓] theorem rayFunctor_map_linear (f : E ⟶ F) :
    (eqToHom (rayFunctor_obj h hb hx hy s E).symm ≫ (T).map f ≫
      eqToHom (rayFunctor_obj h hb hx hy s F)).linear = f.linear := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

instance : (T).Faithful where
  map_injective {E F} f g hfg := by
    apply linear_injective
    rw [← rayFunctor_map_linear h hb hx hy s f, ← rayFunctor_map_linear h hb hx hy s g, hfg]

local notation "M(" E ")" => ObjectProperty.FullSubcategory.obj (sheaf (connection E))
local notation "H(" E ")" => Γ(M(E), U)

/-- A morphism at selected positions lifts uniquely to the ordered
flags precisely when it preserves one translate at each remaining stage.
The translates may be prescribed separately. -/
theorem existsUnique_rayFunctor_map_eq_iff (g : (T).obj E ⟶ (T).obj F)
    (k : ∀ i j, Fin (r i j + 1) → ℤ) :
    (∃! f : E ⟶ F, (T).map f = g) ↔
      ∀ i j l, l ≠ s ⟨i, j⟩ →
        Set.MapsTo (show H(E) →ₗ[R] H(F) from
          (eqToHom (rayFunctor_obj h hb hx hy s E).symm ≫ g ≫
            eqToHom (rayFunctor_obj h hb hx hy s F)).linear)
          (E.step i j (k i j l) l) (F.step i j (k i j l) l) := by
  let g' : Y(E) ⟶ Y(F) :=
    eqToHom (rayFunctor_obj h hb hx hy s E).symm ≫ g ≫ eqToHom (rayFunctor_obj h hb hx hy s F)
  let u : H(E) →ₗ[R] H(F) := g'.linear
  have ht : u ∈ (A(E)).intertwiners A(F) := by
    rw [Operators.mem_intertwiners_iff_semiconj_lift]
    intro z
    obtain ⟨z, rfl⟩ := (coordinateEquiv o h q hb).surjective z
    exact g'.intertwine z
  refine Iff.trans (b := ∃! f : E ⟶ F, f.linear = u) (existsUnique_congr fun f ↦ ⟨?_, ?_⟩) ?_
  · intro hfg
    rw [← rayFunctor_map_linear h hb hx hy s f, hfg]
  · intro hfg
    have heq : eqToHom (rayFunctor_obj h hb hx hy s E).symm ≫ (T).map f ≫
        eqToHom (rayFunctor_obj h hb hx hy s F) = g' :=
      RayModule.hom_ext ((rayFunctor_map_linear h hb hx hy s f).trans hfg)
    simpa only [g', Category.assoc, cancel_epi, cancel_mono] using heq
  rw [existsUnique_linear_eq_iff E F k, and_iff_right ht]
  refine ⟨fun H i j l _ ↦ H i j l, fun H i j l ↦ ?_⟩
  by_cases hl : l = s ⟨i, j⟩
  · subst l
    have hm := g'.mapsTo ⟨i, j⟩ (k i j (s ⟨i, j⟩) -
      (if i = 0 then 0 else (m i j : ℤ)))
    simp only [rayModule_step, sub_add_cancel] at hm
    exact hm
  · exact H i j l hl

end QPainleve.ToricQConnection.CyclicConnection
