/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.GlobalSections.Gluing
public import QPainleve.ToricQConnection.PointSheaf.Index.Stability
public import QPainleve.ToricQConnection.PointSheaf.VertexWeight

/-!
# The point-sheaf criterion for an ordinary diagram of index one

Use a comparison of the diagram category with the intermediate heart and
gluing triangles for the diagram and subobjects of weight strictly between
zero and the total weight. Evaluation at the distinguished vertex must be exact,
but may kill nonzero quotients. Only the upper truncation needs the sign
condition at weight zero.
-/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory
open DerivedCategory.TStructure AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.Coherent TauCeti.AlgebraicGeometry.Scheme.Modules
open LinearMap Submodule

universe u v₁ v₂ v₃

namespace QPainleve.ToricQConnection

variable {J : Type*} [Category* J] {k : Type u} [Field k]
    [HasDerivedCategory.{v₁} (J ⥤ ModuleCat.{u} k)] [HasDerivedCategory.{v₂} (ModuleCat.{u} k)]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} k)} [P.ι.PreservesMonomorphisms]
    (Y : P.FullSubcategory)
    {X : Scheme.{u}} [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [X.Over (Spec (.of k))] [HasDerivedCategory.{v₃} X.Modules]
    {D : ObjectProperty (DerivedCategory X.Modules)} [D.IsTriangulated]
    [D.HasInducedTStructure t] {v : Triangulated.TStructure D.FullSubcategory}
    (E : P.FullSubcategory ≌ v.heart.FullSubcategory)
    {H : LineBundleClass X} {d : ℤ}

local notation "K " A:arg => ObjectProperty.FullSubcategory.obj
  (ObjectProperty.FullSubcategory.obj (E.functor.obj A))
local notation "χ " A:arg => derivedLengthEulerChar k A
local notation "r " A:arg => derivedWeightedEulerChar k H d A
local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map X (p i)))
local notation "Loops" X:arg w:arg =>
  fun g : w ⟶ w ↦ ModuleCat.Hom.hom (CategoryTheory.Functor.map X g)

variable (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, Y.obj.map f = Y.obj.map (p i) ≫ Y.obj.map g)

variable [X.IsProjectiveOver k]
    [PreservesFiniteLimits (P.ι ⋙ (evaluation J (ModuleCat k)).obj w)]
    [PreservesFiniteColimits (P.ι ⋙ (evaluation J (ModuleCat k)).obj w)]
    (hX : topologicalKrullDim X = 2) (hH : H.IsNef k (X ↘ Spec (.of k)))
    (h : Y.HasVertexIntersections w) (hI : v.IsIntermediate (D.tStructure t) 0)

include hp hX hH h hI in
/-- For an index-one diagram with vertex injections, the graph-line
condition is equivalent to vanishing of the torsion class and stability
against all loop-invariant subspaces. Gluing is required only for the diagram
itself and subobjects of weight strictly between zero and d. -/
theorem derivedGraphLineProperty_iff_derivedTorsionClass_eq_zero_and_isIndexStable
    (hD : ∀ A : P.FullSubcategory, homologyIn (coherentTorsion X) (K A))
    (hi : ∀ a : J, ∃ g : a ⟶ w, Mono (Y.obj.map g))
    (hind : diagonalIndex (Steps Y.obj p) ⊤ = 1) (hd : 0 < d)
    (hw : letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
          ∀ A : P.FullSubcategory, 0 ≤ r (K A) ∧ (r (K A) = 0 ↔ IsZero (A.obj.obj w)))
    (hs : letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
          let U := (hI.truncation.obj (E.functor.obj Y)).X₃.obj.obj
          r U = 0 → 0 ≤ χ U ∧ (χ U = 0 → -derivedTorsionClass U ∈ X.effectiveClasses))
    (hGY : Y.obj.IsGluingFiber p ((derivedGlobalSections k X).obj (K Y)))
    (hG : letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
          ∀ ⦃A : P.FullSubcategory⦄ (f : A ⟶ Y), Mono f → r (K A) ∈ Set.Ioo 0 d →
            A.obj.IsGluingFiber p ((derivedGlobalSections k X).obj (K A))) :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    (X ↘ Spec (.of k)).derivedGraphLineProperty (K Y) ↔
      derivedTorsionClass (K Y) = 0 ∧ IsIndexStable (Loops Y.obj w) (Steps Y.obj p) := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hcoh (A : P.FullSubcategory) : DCohBounded X (K A) :=
    mem_DCohBounded_of_homologyIn_coherentTorsion (hD A)
      (hI.bounded_obj_obj (E.functor.obj A))
  have hpw (A : P.FullSubcategory) : 0 < r (K A) ↔ ¬IsZero (A.obj.obj w) := by
    rw [← (hw A).2, lt_iff_le_and_ne, and_iff_right (hw A).1, ne_comm]
  have hq (i : ι) : Function.Injective (Y.obj.map (p i)).hom := by
    obtain ⟨f, hf⟩ := hi (j i)
    obtain ⟨g, hg⟩ := hp i f
    exact (ModuleCat.mono_iff_injective _).mp (mono_of_mono_fac hg.symm)
  have he : χ (K Y) = 1 :=
    (Y.obj.derivedLengthEulerChar_eq_diagonalIndex_top p hq (hcoh Y) hGY).trans hind
  have hl := Y.derivedWeightedEulerChar_pos_of_mono w E hi (fun A ↦ (hpw A).mpr)
    (hI.truncation.obj (E.functor.obj Y)).f (hI.shortExact_truncation _).mono_f
  have hu : 0 ≤ r (hI.truncation.obj (E.functor.obj Y)).X₃.obj.obj := by
    let U := (hI.truncation.obj (E.functor.obj Y)).X₃
    let e : K (E.inverse.obj U) ≅ U.obj.obj := D.ι.mapIso (v.heart.ι.mapIso (E.counitIso.app U))
    rw [← derivedWeightedEulerChar_eq_of_iso k H d e]
    exact (hw _).1
  rw [derivedGraphLineProperty_iff_of_isIntermediate k hX hH hI _ (hD Y) hd hl hu hs,
    and_iff_right he]
  refine and_congr_right fun hc ↦ ?_
  have hY : r (K Y) = d := by
    rw [derivedWeightedEulerChar_eq_of_derivedTorsionClass_eq_zero k H d hc, he, mul_one]
  exact (isIndexStable_iff_passesEulerTest p Y E hq hp h
    (fun _ f hf ↦ Y.derivedWeightedEulerChar_mem_Ioo_iff_range w E hX.le
      (fun A ↦ hI.bounded_obj_obj (E.functor.obj A)) hD hY hpw f)
    (fun A f hf ha ↦ ⟨hcoh A, hG f hf ha⟩)).symm

end QPainleve.ToricQConnection
