/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Arrows
public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Interval
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Quotient

/-! # The flag on the degree-zero quotient and its isomorphisms -/

public noncomputable section

open CategoryTheory MonoidalCategory Subobject
open CategoryTheory.Mod (weightAction)
open CategoryTheory.Limits hiding pullback
open TauCeti SubquotientPresentation

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram Action

variable {Y : Scheme.{u}} {I D : Type*} {A : Y.Modules} [MonObj A] {n : I → ℕ}
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}

namespace Ordered

variable (X : Ordered j w b t d) (i : I)

/-- Adjacent stages of the decreasing integer filtration. -/
theorem succ_le (k : ℤ) : filtration X.obj i (k + 1) ≤ filtration X.obj i k :=
  X.property.steps.antitone i (Int.le_add_one (le_refl k))

/-- The grade at any integer degree on a ray. -/
abbrev grade (k : ℤ) := cokernel (ofLE _ _ (succ_le X i k))

/-- The projection from the filtration stage to the corresponding grade. -/
abbrev gradeπ (k : ℤ) : (filtration X.obj i k : Y.Modules) ⟶ grade X i k :=
  cokernel.π (ofLE _ _ (succ_le X i k))

section

variable (m : D) [IsIso (weightAction X.obj.W (j m))]
    [Mono ((tensorLeft (L m)).map (filtration X.obj i (0 + 1)).arrow)]
    [Mono ((tensorLeft (L m)).map (filtration X.obj i 0).arrow)]

/-- Comparison from the degree-zero piece tensored with a homogeneous line
to the grade at its degree. -/
def gradeShiftIso (k : ℤ) (hk : w m i = k) :
    L m ⊗ grade X i 0 ≅ grade X i k :=
  actionIntervalIso X.obj.W (j m) (succ_le X i 0) _
    (by rw [X.property.homogeneous, hk, zero_add, add_comm])
    (by rw [X.property.homogeneous, hk, zero_add])

/-- On the quotient projections the grade shift is the homogeneous
action restricted to the degree-zero stage. -/
@[reassoc (attr := simp)] theorem whiskerLeft_π_gradeShiftIso_hom (k : ℤ) (hk : w m i = k) :
    L m ◁ gradeπ X i 0 ≫ (gradeShiftIso X i m k hk).hom =
      (filtration X.obj i k).factorThru _ (factors_weightAction X.obj.W (j m)
        (V := filtration X.obj i 0) (by rw [X.property.homogeneous, hk, zero_add])) ≫
          gradeπ X i k := by
  rw [gradeShiftIso, gradeπ, gradeπ, whiskerLeft_π_actionIntervalIso_hom]

end

/-- The canonical presentation inside the original sheaf. -/
abbrev presentation : SubquotientPresentation X.obj.W.X (grade X i 0) :=
  quotient _ _ (succ_le X i 0)

/-- The flag in the degree-zero quotient, obtained from the finite chain. -/
def gradeFlag : Fin (n i + 1) → Subobject (grade X i 0) :=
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
    isVectorBundleOfRank Y (∑ r, d i r) (grade X i 0) :=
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
  exact (X.property.flags i).intervalOperator_comp (presentation X i) (Z.property.flags i)
    ((presentation X i).mapsTo_isoInduced (presentation Z i)
      ((Mod.forget A).mapIso g) hp₀ hp₁) (Mod.operator_hom g.hom (b i))

/-- The arrow on the degree-zero quotients induced by an ordered isomorphism. -/
def gradeIso (f : X ⟶ Z) (i : I) : grade X i 0 ≅ grade Z i 0 :=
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
    gradeIso (𝟙 X) i = Iso.refl (grade X i 0) := by
  exact (presentation X i).isoInduced_refl

@[simp] theorem gradeIso_comp {W : Ordered j w b t d} (f : X ⟶ Z) (g' : Z ⟶ W) :
    gradeIso (f ≫ g') i = gradeIso f i ≪≫ gradeIso g' i := by
  exact ((presentation X i).isoInduced_trans (presentation Z i)
    ((Mod.forget A).mapIso f.hom.iso) (map_filtration f.hom i 0) (map_filtration f.hom i 1)
    (presentation W i) ((Mod.forget A).mapIso g'.hom.iso)
    (map_filtration g'.hom i 0) (map_filtration g'.hom i 1)).symm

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
