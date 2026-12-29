/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Grade
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Diagram.Local

/-! # Fppf detection of stability for arbitrary families of configurations

No chart, section of a torsor or constancy of the reference labels
is needed. The eigenvalues come from actual evaluation isomorphisms,
and primitivity supplies the ranks required to descend the local index.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)
open TauCeti (IsPrimitive)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "Ω" => configurationStack k o v d roots
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val

variable (s : FiberOrder v) (r : I → ℕ)
    (a : (∫ᶜ (configurationStack k o v d roots)) → ∀ ρ : Set.range v, {i // v i = ρ.val})

local notation "D" => rayDiagram k o v d roots s
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

local notation "A" => integralAlgebra k o v d roots
local notation "S" => baseScheme k o v d roots

private theorem unit_on_ray (X : ∫ᶜ Ω) (ρ : Set.range v) :
    ∃ l, IsUnit ((D a).eigenvalue X ρ l) :=
  ⟨⟨0, (Function.occCount_pos v ρ.val).mpr ρ.property⟩,
    rayDiagram_eigenvalue_isUnit k o v d roots s a X ρ _⟩

private theorem grade_on_ray (hv : ∀ i, IsPrimitive (v i))
    (X : ∫ᶜ Ω) (M : (D a).Fibre (wt) (rk) X) (ρ : Set.range v) (m : ℤ) :
    isVectorBundleOfRank X.base.left (∑ l, r (s ρ l).val) (Ordered.grade M ρ m) := by
  obtain ⟨i, hi⟩ := ρ.property
  exact rayDiagram_grade_rank k o v d roots s r a X M ρ (hi ▸ hv i) m

variable [Fintype (Set.range v)]

/-- Detect all stable ordered conditions for a quasi-coherent labelled
module on any flat family generating an fppf covering sieve downstairs. -/
theorem rayDiagram_stableProperty_iff_of_cover (hv : ∀ i, IsPrimitive (v i))
    {Y : ∫ᶜ Ω} {J : Type*} {T : J → ∫ᶜ Ω} (f : ∀ l, T l ⟶ Y)
    [hflat : ∀ l, Flat (f l).base.left]
    (hf : Sieve.ofArrows _ (fun l ↦ (f l).base.left) ∈ fppfTopology Y.base.left)
    (M : RayDiagram (fun ρ : Set.range v ↦ occCount v ρ.val) (algebraAt A Y).X)
    [M.W.X.IsQuasicoherent] :
    ((D a).stableProperty (wt) (rk)).prop ⟨op Y⟩ M ↔
      ∀ l, ((D a).stableProperty (wt) (rk)).prop ⟨op (T l)⟩
        (((A).labelledMap _ Unit (f l).op.toLoc).obj M) := by
  have (l : J) : Flat ((S).map (f l)) := hflat l
  exact (D a).stableProperty_iff_of_cover (wt) (rk) f hf
    (fun l ↦ unit_on_ray k o v d roots s a (T l)) M
    (fun h ↦ grade_on_ray k o v d roots s r a hv Y ⟨M, h⟩)

/-- The stable essential image is local on every site of configurations
whose generating covers are fppf covers on the underlying schemes. -/
theorem rayDiagram_isLocal_essImageObjectProperty_whiskerLeft_stableToOrdered
    (hv : ∀ i, IsPrimitive (v i))
    {C : Type*} [Category* C]
    (F : C ⥤ ∫ᶜ Ω) (K : Precoverage C) [K.HasPullbacks] [K.IsStableUnderComposition]
    [K.IsStableUnderBaseChange] [K.HasIsos]
    (hk : K ≤ fppfPrecoverage.comap (F ⋙ S)) :
    (F.op.toPseudofunctor.whiskerLeft ((D a).stableToOrdered (wt)
      (rk))).essImageObjectProperty.IsLocal K.toGrothendieck :=
  (D a).isLocal_essImageObjectProperty_whiskerLeft_stableToOrdered (wt) (rk) F K hk
    (fun X ↦ unit_on_ray k o v d roots s a (F.obj X))
    (fun Y ↦ grade_on_ray k o v d roots s r a hv (F.obj Y))

end QPainleve.ToricQConnection.configurationStack
