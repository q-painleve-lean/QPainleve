/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Arrows
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Weight
import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Product
import QPainleve.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic

/-! # The translated ordered flag on a ray -/

public noncomputable section

open CategoryTheory MonoidalCategory Subobject
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj
open CategoryTheory.Limits hiding pullback
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram Action

variable {Y : Scheme.{u}} {I D : Type*} {A : Y.Modules} [MonObj A] {n : I → ℕ}
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}

namespace RayDiagram

variable (X : RayDiagram n A) (i : I) {H : Y.Modules} (j₀ : H ⟶ A)

/-- Translate every stage, including the endpoints, by a homogeneous family. -/
def shiftedFlag := actionImage X.W j₀ ∘ flag X i

theorem shiftedFlag_apply (s : Fin (n i + 1)) :
    shiftedFlag X i j₀ s = actionImage X.W j₀ (flag X i s) := by rfl

@[simp↓] theorem map_shiftedFlag {Z : RayDiagram n A} (f : X ⟶ Z) (s : Fin (n i + 1)) :
    (Subobject.map ((Mod.forget A).mapIso f.iso).hom).obj (shiftedFlag X i j₀ s) =
      shiftedFlag Z i j₀ s := by
  rw [shiftedFlag_apply, shiftedFlag_apply, ← map_flag f]
  exact (actionImage_iso f.iso _ _).symm

/-- Translated stages commute with arbitrary pullback and restriction of
scalars. Only equality of the two images is required in the algebra. -/
theorem shiftedFlag_baseChange {T : Scheme.{u}} (f : T ⟶ Y)
    {B : T.Modules} [MonObj B] (a : B ⟶ (pullback f).obj A) [IsMonHom a]
    {K : T.Modules} (k : K ⟶ B) (h : imageSubobject (k ≫ a) =
      imageSubobject ((pullback f).map j₀)) :
    shiftedFlag ((Mod.Labelled.restrict a).obj ((pullback f).mapLabelled.obj X)) i k =
      pulled f ∘ shiftedFlag X i j₀ := by
  funext s
  rw [shiftedFlag_apply, flag_restrict, flag_mapLabelled, Function.comp_apply,
    Function.comp_apply, shiftedFlag_apply]
  exact (actionImage_restrict (((pullback f).mapMod A).obj X.W) a h _).trans
    (actionImage_map f X.W j₀ _)

end RayDiagram

namespace Ordered

variable (X : Ordered j w b t d) (i : I) (m : D)
@[simp] theorem shiftedFlag_zero :
    X.obj.shiftedFlag i (j m) 0 = filtration X.obj i (w m i + 1) := by
  rw [shiftedFlag_apply, (X.property.flags i).first, X.property.homogeneous, add_comm]

@[simp] theorem shiftedFlag_last :
    X.obj.shiftedFlag i (j m) (Fin.last (n i)) = filtration X.obj i (w m i) := by
  rw [shiftedFlag_apply, (X.property.flags i).last, X.property.homogeneous, zero_add]

variable [SheafOfModules.isInvertible Y (L m)] [IsIso (weightAction X.obj.W (j m))]

/-- A homogeneous family of degree `k` transports the flag to the interval
from step `k + 1` to step `k`, with the same ranks and rescaled eigenvalues. -/
theorem shiftedFlag_scalar (r : Γ(Y, ⊤))
    (h : (L m ⊗ X.obj.W.X).globalSectionsSmul r ≫
      L m ◁ operator X.obj.W (b i) ≫ weightAction X.obj.W (j m) =
        weightAction X.obj.W (j m) ≫ operator X.obj.W (b i)) :
    IsScalarFlag (operator X.obj.W (b i)) (fun s ↦ t i s * r) (d i)
      (filtration X.obj i (w m i + 1)) (filtration X.obj i (w m i))
        (shiftedFlag X.obj i (j m)) := by
  simpa only [shiftedFlag, X.property.homogeneous, zero_add,
    show 1 + w m i = w m i + 1 from add_comm _ _] using
    isScalarFlag_actionImage X.obj.W (j m) (X.property.flags i) r h

/-- The ordered pullback functor transports each translated stage. -/
@[simp] theorem baseChange_shiftedFlag {T : Scheme.{u}} (f : T ⟶ Y)
    {B : T.Modules} [MonObj B] (a : B ⟶ (pullback f).obj A) [IsMonHom a]
    {K : D → T.Modules} {k : ∀ m, K m ⟶ B} {c : I → (𝟙_ T.Modules ⟶ B)}
    {s : ∀ i, Fin (n i) → Γ(T, ⊤)}
    (hp : ∀ m, imageSubobject (k m ≫ a) = imageSubobject ((pullback f).map (j m)))
    (hbt : ∀ i, ∃ u : Γ(T, ⊤),
      c i ≫ a = globalSectionsSmul _ u ≫ ε (pullback f) ≫ (pullback f).map (b i) ∧
        ∀ r, s i r = f.appTop (t i r) * u)
    (X : Ordered j w b t d) (i : I) (m : D) (r : Fin (n i + 1)) :
    shiftedFlag ((baseChange (w := w) (d := d) f a hp hbt).obj X).obj i (k m) r =
      pulled f (shiftedFlag X.obj i (j m) r) :=
  congrFun (RayDiagram.shiftedFlag_baseChange X.obj i (j m) f a (k m) (hp m)) r

end Ordered

section

open AlgebraicGeometry

variable {K : Type u} [Field K]

local notation "Y₀" => Spec (CommRingCat.of K)
local notation "G" => moduleSpecΓFunctor (R := CommRingCat.of K)

variable {A L : (Spec (.of K)).Modules} [MonObj A] (W : Mod (Spec (.of K)).Modules A)
    (j : L ⟶ A) {F : I → ℤ → Subobject W.X} {w : I → ℤ}
    (h : ∀ i k, actionImage W j (F i k) = F i (k + w i))

local notation "Fₛ" => fun i k ↦
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G (Subobject.arrow (F i k))))

include h

/-- Each weight line gives a simultaneous shift preserving every invariant
subspace. Only the regular action is required to be invertible. -/
theorem exists_shift
    [SheafOfModules.isInvertible (Y₀) L] [IsIso (weightAction (Mod.regular A) j)] :
    ∃ T : (G).obj W.X ≃ₗ[K] (G).obj W.X,
      (∀ i k, ((Fₛ) i k).map T.toLinearMap = (Fₛ) i (k + w i)) ∧
      ∀ S : Submodule K ((G).obj W.X),
        (∀ a, S ∈ Module.End.invtSubmodule ((G).map (operator W a)).hom) →
          S.map T.toLinearMap = S := by
  let B : InvertibleSheaf (Y₀) := ⟨L, inferInstance⟩
  obtain ⟨f⟩ := (InvertibleSheaf.nonempty_iso_trivial_iff_free B).mpr (by infer_instance)
  let e : 𝟙_ (Y₀).Modules ≅ L :=
    ((SheafOfModules.isInvertible _).ι.mapIso f ≪≫ InvertibleSheaf.trivialObjIsoUnit _).symm
  let c := e.hom ≫ j
  have : IsIso (operator (Mod.regular A) c) := CategoryTheory.Mod.isIso_operator_of_weight _ j e
  have : IsIso (operator W c) := CategoryTheory.Mod.isIso_operator_of_regular _ c
  obtain ⟨z, hz⟩ := CategoryTheory.Mod.exists_inverse_section c
  let a := asIso (operator W c)
  let T := ((G).mapIso a).toLinearEquiv
  refine ⟨T, ?_, ?_⟩
  · intro i k
    have he : Subobject.mapIsoToOrderIso a (F i k) = F i (k + w i) := by
      rw [Subobject.mapIsoToOrderIso_apply, ← Subobject.exists_iso_map, ← h]
      change (Subobject.exists (operator W c)).obj _ = _
      rw [← actionImage_section]
      exact actionImage_congr _ (imageSubobject_comp_eq_of_epi e.hom j) _
    dsimp only
    rw [← he, CategoryTheory.Functor.range_map_mapIsoToOrderIso]
    rfl
  · intro S hs
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (hs c)) ?_
    intro x hx
    refine ⟨_, hs z hx, ?_⟩
    change ((G).map (operator W z) ≫ (G).map (operator W c)) x = x
    rw [← CategoryTheory.Functor.map_comp, (hz W).1, CategoryTheory.Functor.map_id]
    rfl

/-- A single shift works simultaneously on all rays of the induced filtration. -/
theorem exists_shift_of_invariant
    {S : Submodule K ((G).obj W.X)}
    (hs : ∀ a, S ∈ Module.End.invtSubmodule ((G).map (operator W a)).hom)
    [SheafOfModules.isInvertible (Y₀) L]
    [IsIso (weightAction (Mod.regular A) j)] :
    ∃ T : S ≃ₗ[K] S, ∀ i k, (((Fₛ) i k).comap S.subtype).map T.toLinearMap =
      ((Fₛ) i (k + w i)).comap S.subtype := by
  obtain ⟨T, ht, hS⟩ := exists_shift W j h
  exact ⟨T.ofSubmodules S S (hS S hs), fun i k ↦
    T.map_comap_subtype_ofSubmodules (hS S hs) (ht i k)⟩

end

end AlgebraicGeometry.Scheme.Modules.Filtration
