/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Arrows
public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Interval

/-! # The flag on the degree-zero quotient and its isomorphisms -/

public noncomputable section

open CategoryTheory MonoidalCategory Subobject
open CategoryTheory.Limits hiding pullback
open TauCeti SubquotientPresentation

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram

variable {Y : Scheme.{u}} {I D : Type*} {A : Y.Modules} [MonObj A] {n : I → ℕ}
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}

namespace Ordered

variable (X : Ordered j w b t d) (i : I)

/-- The inclusion defining the degree-zero piece. -/
theorem one_le_zero : filtration X.obj i 1 ≤ filtration X.obj i 0 :=
  X.property.steps.antitone i (by decide)

/-- The degree-zero quotient on a ray. -/
abbrev grade := cokernel (ofLE _ _ (one_le_zero X i))

/-- The canonical presentation inside the original sheaf. -/
abbrev presentation : SubquotientPresentation X.obj.W.X (grade X i) :=
  quotient _ _ (one_le_zero X i)

/-- The flag in the degree-zero quotient, obtained from the finite chain. -/
def gradeFlag : Fin (n i + 1) → Subobject (grade X i) :=
  (presentation X i).image ∘ flag X.obj i

theorem gradeFlag_apply (r : Fin (n i + 1)) :
    gradeFlag X i r = (presentation X i).image (flag X.obj i r) := by rfl

/-- All intermediate labels can be recovered from the flag on the quotient. -/
@[simp] theorem preimage_gradeFlag (r : Fin (n i + 1)) :
    (presentation X i).preimage (gradeFlag X i r) = flag X.obj i r := by
  rw [gradeFlag_apply]
  have hr := (X.property.flags i).mem_Icc r
  exact (presentation X i).preimage_image hr.1 hr.2

/-- The induced boundary operator acts by the ordered scalars on the factors. -/
theorem gradeFlag_scalar :
    IsScalarFlag ((X.property.flags i).intervalOperator (presentation X i)) (t i) (d i)
      ⊥ ⊤ (gradeFlag X i) :=
  (X.property.flags i).on_quotient (presentation X i)

@[simp] theorem gradeFlag_zero : gradeFlag X i 0 = ⊥ :=
  (gradeFlag_scalar X i).first

@[simp] theorem gradeFlag_last : gradeFlag X i (Fin.last (n i)) = ⊤ :=
  (gradeFlag_scalar X i).last

/-- Total multiplicity on the ray, without any condition on the scalar differences. -/
theorem grade_rank :
    isVectorBundleOfRank Y (∑ r, d i r) (grade X i) :=
  (X.property.flags i).interval_rank (presentation X i)

variable {X} {Z : Ordered j w b t d} (g : X.obj.W ≅ Z.obj.W)

/-- The comparison on the quotients intertwines the boundary operators,
even before requiring that the flags correspond. -/
theorem grade_operator_naturality
    (hp₀ : mapIsoToOrderIso ((Mod.forget A).mapIso g)
      (filtration X.obj i 0) = filtration Z.obj i 0)
    (hp₁ : mapIsoToOrderIso ((Mod.forget A).mapIso g)
      (filtration X.obj i 1) = filtration Z.obj i 1) :
    let e := (presentation X i).isoInduced (presentation Z i)
      ((Mod.forget A).mapIso g) hp₀ hp₁
    (X.property.flags i).intervalOperator (presentation X i) ≫ e.hom =
      e.hom ≫ (Z.property.flags i).intervalOperator (presentation Z i) := by
  by_cases hn : n i = 0
  · exact ((Z.property.flags i).isZero_interval (presentation Z i) hn).eq_of_tgt _ _
  have : NeZero (n i) := ⟨hn⟩
  have he := (presentation X i).mapsTo_isoInduced (presentation Z i)
    ((Mod.forget A).mapIso g) hp₀ hp₁
  have h := ((X.property.flags i).mapsTo_intervalOperator (presentation X i)).comp he
  have hg : Action.operator X.obj.W (b i) ≫ ((Mod.forget A).mapIso g).hom =
      ((Mod.forget A).mapIso g).hom ≫ Action.operator Z.obj.W (b i) :=
    Action.operator_hom g.hom (b i)
  erw [hg] at h
  exact h.unique (he.comp ((Z.property.flags i).mapsTo_intervalOperator (presentation Z i)))

/-- The arrow on the degree-zero quotients induced by an ordered isomorphism. -/
def gradeIso (f : X ⟶ Z) (i : I) : grade X i ≅ grade Z i :=
  (presentation X i).isoInduced (presentation Z i) ((Mod.forget A).mapIso f.hom.iso)
    (map_filtration f.hom i 0) (map_filtration f.hom i 1)

/-- The arrow induced by an ordered isomorphism respects the boundary action. -/
@[reassoc] theorem intervalOperator_gradeIso_hom (f : X ⟶ Z) :
    (X.property.flags i).intervalOperator (presentation X i) ≫ (gradeIso f i).hom =
      (gradeIso f i).hom ≫ (Z.property.flags i).intervalOperator (presentation Z i) :=
  grade_operator_naturality i f.hom.iso (map_filtration f.hom i 0) (map_filtration f.hom i 1)

theorem mapsTo_gradeIso (f : X ⟶ Z) :
    (presentation X i).MapsTo (presentation Z i) ((Mod.forget A).mapIso f.hom.iso).hom
      (gradeIso f i).hom :=
  (presentation X i).mapsTo_isoInduced (presentation Z i) ((Mod.forget A).mapIso f.hom.iso)
    (map_filtration f.hom i 0) (map_filtration f.hom i 1)

@[simp] theorem gradeIso_id (X : Ordered j w b t d) :
    gradeIso (𝟙 X) i = Iso.refl (grade X i) := by
  apply Iso.ext
  exact (mapsTo_gradeIso i (𝟙 X)).unique (presentation X i).mapsTo_id

@[simp] theorem gradeIso_comp {W : Ordered j w b t d} (f : X ⟶ Z) (g' : Z ⟶ W) :
    gradeIso (f ≫ g') i = gradeIso f i ≪≫ gradeIso g' i := by
  apply Iso.ext
  exact (mapsTo_gradeIso i (f ≫ g')).unique
    ((mapsTo_gradeIso i f).comp (mapsTo_gradeIso i g'))

@[simp] theorem map_gradeFlag (f : X ⟶ Z) (r : Fin (n i + 1)) :
    (Subobject.map (gradeIso f i).hom).obj (gradeFlag X i r) = gradeFlag Z i r := by
  apply ((presentation X i).mapIso_preimage_eq_iff (presentation Z i)
    ((Mod.forget A).mapIso f.hom.iso) (map_filtration f.hom i 0) (map_filtration f.hom i 1)
    (gradeFlag X i r) (gradeFlag Z i r)).mp
  rw [preimage_gradeFlag, preimage_gradeFlag]
  exact map_flag f.hom i r

variable (hp : ∀ i k, mapIsoToOrderIso ((Mod.forget A).mapIso g)
      (filtration X.obj i k) = filtration Z.obj i k)

/-- For an isomorphism identifying the integer filtrations, preservation of
the flags on the quotients is exactly the condition for a unique lift. -/
theorem existsUnique_hom_iff_gradeFlag :
    (∃! a : X ⟶ Z, a.hom.iso = g) ↔
      ∀ i r, mapIsoToOrderIso ((presentation X i).isoInduced (presentation Z i)
        ((Mod.forget A).mapIso g) (hp i 0) (hp i 1)) (gradeFlag X i r) = gradeFlag Z i r := by
  rw [existsUnique_hom_iff, and_iff_right hp]
  refine forall_congr' fun i ↦ forall_congr' fun r ↦ ?_
  have e := (presentation X i).mapIso_preimage_eq_iff (presentation Z i)
    ((Mod.forget A).mapIso g) (hp i 0) (hp i 1) (gradeFlag X i r) (gradeFlag Z i r)
  rwa [preimage_gradeFlag, preimage_gradeFlag] at e

end Ordered

end AlgebraicGeometry.Scheme.Modules.Filtration
