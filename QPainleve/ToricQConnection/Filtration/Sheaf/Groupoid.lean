/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action
public import QPainleve.ToricQConnection.Filtration.Sheaf.Window
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic

/-!
# Filtered modules over a sheaf of algebras

The algebra has specified families of homogeneous elements and distinguished
sections. The action conditions do not use the numerical constraints on intersections.
Both conditions cut out full subgroupoids of modules with labelled steps.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y : Scheme.{u}} {I D : Type*} {A : Y.Modules} [MonObj A]
    {L : D → Y.Modules} (j : ∀ m, L m ⟶ A) (w : D → I → ℤ)
    (q : Γ(Y, ⊤)ˣ) (c : I → (𝟙_ Y.Modules ⟶ A))

/-- The action of a homogeneous family has the specified image on each step.
The distinguished sections act on the successive quotients by powers of q. -/
structure Compatible (X : Labelled I ℤ A) : Prop where
  quasi : X.W.X.IsQuasicoherent
  universal : StepConditions X.step
  homogeneous : ∀ m i n, Action.actionImage X.W (j m) (X.step i n) = X.step i (n + w m i)
  scalar : ∀ i (n : ℤ), (X.step i (n + 1)).Factors ((X.step i n).arrow ≫
    (Action.operator X.W (c i) - X.W.X.globalSectionsSmul ↑(q ^ n)))

/-- The Euler constant and the normal class enter only through the conditions
on intersections. -/
def filteredAt [Fintype I] (d : I → ℤ) (e : ℤ) : ObjectProperty (Labelled I ℤ A) :=
  fun X ↦ Compatible j w q c X ∧ AllWindows e d X.step

variable {j w q c} {X Z : Labelled I ℤ A}

/-- Compatibility is invariant under isomorphisms of labelled modules. -/
theorem Compatible.map (hx : Compatible j w q c X) (f : X ⟶ Z) : Compatible j w q c Z := by
  let g := (Mod.forget _).mapIso f.iso
  have hu : Z.step = fun i n ↦ Subobject.mapIsoToOrderIso g (X.step i n) :=
    funext fun i ↦ funext fun n ↦ (f.map_step i n).symm
  refine ⟨(SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso g hx.quasi,
    hu.symm ▸ hx.universal.mapIso g, ?_, ?_⟩
  · intro m i n
    rw [hu]
    exact (Action.actionImage_iso f.iso (j m) _).trans
      (congrArg (Subobject.mapIsoToOrderIso g) (hx.homogeneous m i n))
  · intro i n
    rw [hu]
    exact Action.scalar_iso f.iso (hx.scalar i n)

variable [Fintype I] {d : I → ℤ} {e : ℤ}

instance : (filteredAt j w q c d e).IsClosedUnderIsomorphisms where
  of_iso {X Z} f hx := by
    refine ⟨hx.1.map f.hom, allWindows_iff.mpr fun t ↦ ?_⟩
    have hu : Z.step = fun i n ↦ Subobject.mapIsoToOrderIso ((Mod.forget _).mapIso f.hom.iso)
        (X.step i n) := funext fun i ↦ funext fun n ↦ (f.hom.map_step i n).symm
    rw [hu]
    exact (allWindows_iff.mp hx.2 t).mapIso _

/-- The groupoid at Euler constant e. -/
abbrev Filtered (j : ∀ m, L m ⟶ A) (w : D → I → ℤ)
    (q : Γ(Y, ⊤)ˣ) (c : I → (𝟙_ Y.Modules ⟶ A)) (d : I → ℤ) (e : ℤ) :=
  (filteredAt j w q c d e).FullSubcategory

/-- The two conditions defining a filtered object. -/
theorem filteredAt_iff : filteredAt j w q c d e X ↔
    Compatible j w q c X ∧ AllWindows e d X.step := Iff.rfl

namespace Filtered

/-- The faithful projection to the underlying sheaf of modules.
The map equation compares arrows whose domains and codomains must agree definitionally. -/
@[expose] def underlying : Filtered j w q c d e ⥤ Y.Modules :=
  (filteredAt j w q c d e).ι ⋙ Labelled.forget ⋙ Mod.forget A

instance : (underlying (j := j) (w := w) (q := q) (c := c) (d := d) (e := e)).Faithful := by
  unfold underlying
  infer_instance

/-- The projection takes each filtered object to the carrier of its module. -/
@[simp] theorem underlying_obj (X : Filtered j w q c d e) :
    underlying.obj X = X.obj.W.X := by rfl

@[simp] theorem underlying_map {V W : Filtered j w q c d e} (f : V ⟶ W) :
    underlying.map f = f.hom.iso.hom.hom := by rfl

/-- The intersection at any index, including Euler characteristic zero. -/
def window (V : Filtered j w q c d e) (t : I → ℤ) : Subobject V.obj.W.X :=
  ⨅ i, V.obj.step i (t i)

theorem window_eq_iInf (V : Filtered j w q c d e) (t : I → ℤ) :
    window V t = ⨅ i, V.obj.step i (t i) := by rfl

section

variable {B : Y.Modules} [MonObj B] {b : I → (𝟙_ Y.Modules ⟶ B)}

/-- Keep the carrier and its family of subobjects together, so that comparing
actions on different algebras does not require reducing the transported module. -/
def underlyingSteps (V : Filtered j w q c d e) :
    Σ W : Y.Modules, I → ℤ → Subobject W := ⟨V.obj.W.X, V.obj.step⟩

/-- Recover the carrier and the steps from a filtered object. -/
theorem underlyingSteps_eq (V : Filtered j w q c d e) :
    underlyingSteps V = ⟨V.obj.W.X, V.obj.step⟩ := by rfl

/-- An intersection packaged with its carrier is determined by the steps.
The statement also applies when two presentations use distinct algebras. -/
theorem window_of_underlyingSteps {D' : Type*} {H : D' → Y.Modules}
    {l : ∀ m, H m ⟶ B} {w' : D' → I → ℤ} {q' : Γ(Y, ⊤)ˣ} {d' : I → ℤ} {e' : ℤ}
    {V : Filtered j w q c d e} {W : Filtered l w' q' b d' e'}
    (h : underlyingSteps V = underlyingSteps W) (t : I → ℤ) :
    (⟨V.obj.W.X, window V t⟩ : Σ T : Y.Modules, Subobject T) = ⟨W.obj.W.X, window W t⟩ := by
  rw [window_eq_iInf, window_eq_iInf]
  exact congrArg (fun s : Σ T : Y.Modules, I → ℤ → Subobject T ↦
    (⟨s.1, ⨅ i, s.2 i (t i)⟩ : Σ T : Y.Modules, Subobject T)) h

end

/-- Morphisms carry recomputed intersections onto the corresponding intersections. -/
theorem map_window {V W : Filtered j w q c d e} (f : V ⟶ W) (t : I → ℤ) :
    Subobject.mapIsoToOrderIso ((Mod.forget _).mapIso f.hom.iso) (window V t) =
      window W t := by
  erw [window, window, OrderIso.map_iInf]
  exact iInf_congr fun i ↦ f.hom.map_step i (t i)

/-- A module isomorphism lifts uniquely to the filtered groupoid precisely when
it carries every step onto the corresponding step. -/
theorem existsUnique_hom_iff {X Z : Filtered j w q c d e} (g : X.obj.W ≅ Z.obj.W) :
    (∃! a : X ⟶ Z, a.hom.iso = g) ↔
      ∀ i n, Subobject.mapIsoToOrderIso ((Mod.forget A).mapIso g)
        (X.obj.step i n) = Z.obj.step i n := by
  rw [← Labelled.existsUnique_hom_iff (X := X.obj) (Z := Z.obj)]
  constructor
  · rintro ⟨a, ha, _⟩
    exact ⟨a.hom, ha, fun _ h ↦ Labelled.hom_ext (h.trans ha.symm)⟩
  · rintro ⟨a, ha, hu⟩
    exact ⟨ObjectProperty.homMk a, ha, fun b h ↦ ObjectProperty.hom_ext _ (hu b.hom h)⟩

/-- The window of positive Euler characteristic has that rank. -/
theorem window_rank (V : Filtered j w q c d e) {t : I → ℤ} (ht : 0 < e - t ⬝ᵥ d) :
    isVectorBundleOfRank Y (e - t ⬝ᵥ d).toNat (window V t : Y.Modules) :=
  (allWindows_iff.mp V.property.2 t).fixedRank ht

/-- Any intersection with negative Euler characteristic vanishes. -/
theorem window_eq_bot (V : Filtered j w q c d e) {t : I → ℤ} (ht : e - t ⬝ᵥ d < 0) :
    window V t = ⊥ := by
  have h := (allWindows_iff.mp V.property.2 t).vanish ht (𝟙 Y)
  apply_fun Subobject.mapIsoToOrderIso ((pullbackId Y).app V.obj.W.X) at h
  rw [OrderIso.map_iInf, OrderIso.map_bot] at h
  simpa only [Subobject.mapIsoToOrderIso_apply, Iso.app_hom, pulled_id, window_eq_iInf] using h

end Filtered

end AlgebraicGeometry.Scheme.Modules.Filtration
