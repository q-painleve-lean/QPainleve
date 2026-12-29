/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Specialization
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic

/-! # Closed stalks detect cohomological bounds on a quasi-compact scheme -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Scheme.Modules

universe u w

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
  {K : DerivedCategory X.Modules}

namespace AlgebraicGeometry.Scheme.Modules

/-- In a single degree it suffices to assume quasi-coherence in that degree. -/
theorem isZero_homology_iff_forall_isZero_derivedStalk_of_isClosed [CompactSpace X]
    (i : ℤ) [((homologyFunctor X.Modules i).obj K).IsQuasicoherent] :
    IsZero ((homologyFunctor X.Modules i).obj K) ↔
      ∀ x : X, IsClosed ({x} : Set X) →
        letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
        IsZero ((homologyFunctor _ i).obj ((linearStalkFunctor x).mapDerivedCategory.obj K)) := by
  rw [isZero_iff_forall_subsingleton_stalk_of_isClosed]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  exact (((linearStalkFunctor x).mapDerivedCategoryCompHomologyFunctorIso i).app K).isZero_iff.trans
    ModuleCat.isZero_iff_subsingleton |>.symm

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.Coherent.DQCoh

variable [CompactSpace X]

/-- Vanishing in a prescribed collection of degrees can be tested at closed points. -/
theorem isZero_homology_on_iff_forall_isZero_derivedStalk_of_isClosed (hK : DQCoh X K)
    (S : Set ℤ) :
    (∀ i ∈ S, IsZero ((homologyFunctor X.Modules i).obj K)) ↔
      ∀ x : X, IsClosed ({x} : Set X) →
        letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
        ∀ i ∈ S, IsZero ((homologyFunctor _ i).obj
          ((linearStalkFunctor x).mapDerivedCategory.obj K)) := by
  have := DQCoh.mem_iff.mp hK
  simp only [isZero_homology_iff_forall_isZero_derivedStalk_of_isClosed]
  exact ⟨fun h x hx i hi ↦ h i hi x hx, fun h i hi x hx ↦ h x hx i hi⟩

/-- The nonpositive half of the usual t-structure is detected at closed points. -/
theorem isLE_iff_forall_isLE_derivedStalk_of_isClosed (hK : DQCoh X K) (b : ℤ) :
    K.IsLE b ↔ ∀ x : X, IsClosed ({x} : Set X) →
      letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
      ((linearStalkFunctor x).mapDerivedCategory.obj K).IsLE b := by
  simp only [isLE_iff]
  exact hK.isZero_homology_on_iff_forall_isZero_derivedStalk_of_isClosed (Set.Ioi b)

/-- The nonnegative half of the usual t-structure is detected at closed points. -/
theorem isGE_iff_forall_isGE_derivedStalk_of_isClosed (hK : DQCoh X K) (a : ℤ) :
    K.IsGE a ↔ ∀ x : X, IsClosed ({x} : Set X) →
      letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
      ((linearStalkFunctor x).mapDerivedCategory.obj K).IsGE a := by
  simp only [isGE_iff]
  exact hK.isZero_homology_on_iff_forall_isZero_derivedStalk_of_isClosed (Set.Iio a)

/-- Closed stalks jointly detect zero objects with quasi-coherent cohomology. -/
theorem isZero_iff_forall_isZero_derivedStalk_of_isClosed (hK : DQCoh X K) :
    IsZero K ↔ ∀ x : X, IsClosed ({x} : Set X) →
      letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
      IsZero ((linearStalkFunctor x).mapDerivedCategory.obj K) := by
  simpa only [isZero_iff_forall_isZero_homologyFunctor_obj, Set.mem_univ, forall_true_left]
    using hK.isZero_homology_on_iff_forall_isZero_derivedStalk_of_isClosed Set.univ

/-- A morphism in the quasi-coherent derived category is invertible exactly when
it is invertible on the derived stalk at every closed point. -/
theorem isIso_iff_forall_isIso_derivedStalk_of_isClosed {L : DerivedCategory X.Modules}
    (hK : DQCoh X K) (hL : DQCoh X L) (f : K ⟶ L) :
    IsIso f ↔ ∀ x : X, IsClosed ({x} : Set X) →
      letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
      IsIso ((linearStalkFunctor x).mapDerivedCategory.map f) := by
  obtain ⟨M, g, h, hT⟩ := distinguished_cocone_triangle f
  have hM : DQCoh X M := (DQCoh X).ext_of_isTriangulatedClosed₃ _ hT hK hL
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).symm.trans
    (hM.isZero_iff_forall_isZero_derivedStalk_of_isClosed.trans ?_)
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  exact Triangle.isZero₃_iff_isIso₁ _ ((linearStalkFunctor x).mapDerivedCategory.map_distinguished
    _ hT)

end TauCeti.AlgebraicGeometry.Coherent.DQCoh
