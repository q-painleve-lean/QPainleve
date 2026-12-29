/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Range
public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Away
public import QPainleve.CategoryTheory.NatTrans.IsoLocus
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Localizing edges of module diagrams along loops

The comparison inverts the two specified loops at each edge. They need
only commute with the given edge. Different edges may use different loops
even when they have the same target.
-/

public noncomputable section

open CategoryTheory LinearMap

universe u

namespace CategoryTheory.NatTrans

variable {J R K : Type*} [Category* J] [Ring R]
    {a b : K → J} (s : ∀ l, a l ⟶ a l) (t : ∀ l, b l ⟶ b l)
    (r : ∀ l, a l ⟶ b l) (h : ∀ l, r l ≫ t l = s l ≫ r l)

local notation "ev" => evaluation J (ModuleCat R)

/-- The map from the localized source to the localized target of an edge. -/
def iterateEdgeComparison (l : K) :
    ((evaluation J (ModuleCat.{u} R)).map (s l)).iterateColimit ⟶
      ((evaluation J (ModuleCat.{u} R)).map (t l)).iterateColimit :=
  ((ev).map (s l)).mapIterateColimit ((ev).map (t l)) ((ev).map (r l))
    (by rw [← Functor.map_comp, h, Functor.map_comp])

theorem iterateEdgeComparison_eq (l : K) :
    iterateEdgeComparison (R := R) s t r h l =
      ((evaluation J (ModuleCat.{u} R)).map (s l)).mapIterateColimit
        ((ev).map (t l)) ((ev).map (r l)) (by rw [← Functor.map_comp, h, Functor.map_comp]) :=
  (rfl)

theorem iterateEdgeComparison_app (l : K) (X : J ⥤ ModuleCat.{u} R) :
    (iterateEdgeComparison (R := R) s t r h l).app X = ModuleCat.ofHom
      (Module.End.IterateColimit.map (X.map (s l)).hom (X.map (t l)).hom (X.map (r l)).hom
        (congrArg ModuleCat.Hom.hom (show X.map (r l) ≫ X.map (t l) =
          X.map (s l) ≫ X.map (r l) by rw [← X.map_comp, h, X.map_comp]))) := by
  rw [iterateEdgeComparison_eq, mapIterateColimit_app]

@[simp] theorem iterateEdgeComparison_app_mk (l : K) (X : J ⥤ ModuleCat.{u} R)
    (n : ℕ) (x : X.obj (a l)) :
    ((iterateEdgeComparison (R := R) s t r h l).app X).hom
        (Module.End.IterateColimit.mk (X.map (s l)).hom n x) =
      Module.End.IterateColimit.mk (X.map (t l)).hom n ((X.map (r l)).hom x) := by
  rw [iterateEdgeComparison_eq]
  exact mapIterateColimit_app_mk ((ev).map (s l)) ((ev).map (t l)) ((ev).map (r l))
    (by rw [← Functor.map_comp, h, Functor.map_comp]) X n x

@[simp] theorem iterateEdgeComparison_app_of (l : K) (X : J ⥤ ModuleCat.{u} R)
    (x : X.obj (a l)) :
    ((iterateEdgeComparison (R := R) s t r h l).app X).hom
        (Module.End.IterateColimit.of (X.map (s l)).hom x) =
      Module.End.IterateColimit.of (X.map (t l)).hom ((X.map (r l)).hom x) := by
  simpa only [Module.End.IterateColimit.mk_zero] using
    iterateEdgeComparison_app_mk s t r h l X 0 x

theorem commonIsoLocus_iterateEdgeComparison_iff (X : J ⥤ ModuleCat.{u} R) :
    commonIsoLocus (iterateEdgeComparison (R := R) s t r h) X ↔
      ∀ l, (∀ x, (X.map (r l)).hom x = 0 → ∃ k : ℕ, ((X.map (s l)).hom ^ k) x = 0) ∧
        ∀ y, ∃ k : ℕ, ((X.map (t l)).hom ^ k) y ∈ range (X.map (r l)).hom := by
  rw [commonIsoLocus_iff]
  refine forall_congr' fun l ↦ ?_
  rw [iterateEdgeComparison_eq]
  exact isIso_mapIterateColimit_app_iff _ _ _ _ X

/-- When the target loops are invertible, a family of actions at this
one diagram identifies the comparison locus with ordinary localization. -/
theorem commonIsoLocus_iterateEdgeComparison_iff_forall_isLocalizedModule
    (X : J ⥤ ModuleCat.{u} R) [∀ l, IsIso (X.map (t l))]
    {A : K → Type*} [∀ l, CommSemiring (A l)]
    [∀ l, Module (A l) (X.obj (a l))] [∀ l, Module (A l) (X.obj (b l))]
    (z : ∀ l, A l) (g : ∀ l, X.obj (a l) →ₗ[A l] X.obj (b l))
    (hs : ∀ l x, (X.map (s l)).hom x = z l • x)
    (ht : ∀ l y, (X.map (t l)).hom y = z l • y)
    (he : ∀ l x, (X.map (r l)).hom x = g l x) :
    commonIsoLocus (iterateEdgeComparison (R := R) s t r h) X ↔
      ∀ l, IsLocalizedModule.Away (z l) (g l) := by
  rw [commonIsoLocus_iff]
  refine forall_congr' fun l ↦ ?_
  rw [iterateEdgeComparison_eq]
  let : Module (A l) (((ev).obj (a l)).obj X) :=
    inferInstanceAs (Module (A l) (X.obj (a l)))
  let : Module (A l) (((ev).obj (b l)).obj X) :=
    inferInstanceAs (Module (A l) (X.obj (b l)))
  have hi : IsIso (((ev).map (t l)).app X) := inferInstanceAs (IsIso (X.map (t l)))
  exact (and_iff_right hi).symm.trans
    (isLocalizedModule_away_iff_isIso_and_isIso_mapIterateColimit_app
      ((ev).map (s l)) ((ev).map (t l)) ((ev).map (r l))
      (by rw [← Functor.map_comp, h, Functor.map_comp]) X (z l) (g l) (hs l) (ht l) (he l)).symm

variable {X Y : J ⥤ ModuleCat.{u} R} (i : Y ⟶ X) [Mono i]

theorem commonIsoLocus_iterateEdgeComparison_iff_of_mono
    (hX : commonIsoLocus (iterateEdgeComparison (R := R) s t r h) X) :
    commonIsoLocus (iterateEdgeComparison (R := R) s t r h) Y ↔
      ∀ l x, (X.map (r l)).hom x ∈ range (i.app (b l)).hom →
        ∃ k : ℕ, ((X.map (s l)).hom ^ k) x ∈ range (i.app (a l)).hom := by
  simp only [commonIsoLocus_iff, iterateEdgeComparison_eq] at hX ⊢
  refine forall_congr' fun l ↦ ?_
  exact isIso_mapIterateColimit_app_iff_of_mono _ _ _ _ i

/-- Full inverse images preserve the localization comparisons. -/
theorem commonIsoLocus_iterateEdgeComparison_of_range_eq_comap
    (hX : commonIsoLocus (iterateEdgeComparison (R := R) s t r h) X)
    (hi : ∀ l, range (i.app (a l)).hom = (range (i.app (b l)).hom).comap (X.map (r l)).hom) :
    commonIsoLocus (iterateEdgeComparison (R := R) s t r h) Y := by
  rw [commonIsoLocus_iterateEdgeComparison_iff_of_mono s t r h i hX]
  intro l x hx
  rw [hi]
  exact ⟨0, hx⟩

end CategoryTheory.NatTrans
