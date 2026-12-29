/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Diagram
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Independence

/-! # The pseudofunctor of ordered filtrations over configurations -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules.Filtration RayDiagram
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Obj
open Function (FiberOrder occCount)

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "E" => rayEvaluation k o v d roots

local notation "Ω" => configurationStack k o v d roots
local notation "wt" => fun (m : Module.Dual ℤ N) (ρ : Set.range v) ↦ m ρ.val

variable (s : FiberOrder v) (r : I → ℕ)

local notation "D" => rayDiagram k o v d roots s
local notation "rk" => fun (ρ : Set.range v) (l : Fin (occCount v ρ.val)) ↦ r (Subtype.val (s ρ l))

/-- The order on each ray supplies a default reference label. The
pseudofunctor is unchanged by any other system of references. -/
abbrev orderedOver := (D (fun _ ↦ s.first)).ordered (wt) (rk)

private theorem rayDiagram_units (a : (∫ᶜ Ω) → ∀ ρ : Set.range v, {i // v i = ρ.val})
    (X : ∫ᶜ Ω) (ρ : Set.range v) :
    ∃ u : Γ((baseScheme k o v d roots).obj X, ⊤)ˣ,
      (D a).sectionMap X ρ = globalSectionsSmul _ ↑u ≫ (D (fun _ ↦ s.first)).sectionMap X ρ ∧
        ∀ l, (D a).eigenvalue X ρ l = (D (fun _ ↦ s.first)).eigenvalue X ρ l * ↑u := by
  let u := relativeUnit (E X.fiber ρ.val (a X ρ).val (a X ρ).property)
    (E X.fiber ρ.val (s.first ρ).val (s.first ρ).property)
  refine ⟨u, ?_, ?_⟩
  · rw [rayDiagram_sectionMap, rayDiagram_sectionMap]
    exact boundarySection_eq_ratio k o v d roots X (a X ρ).property (s.first ρ).property
  · intro l
    rw [rayDiagram_eigenvalue, rayDiagram_eigenvalue]
    exact rayScalar_change k o v d roots s X s.first (a X) ρ l

/-- The subcategory is independent of the reference chosen at each vertex. -/
theorem rayDiagram_property_eq (a : (∫ᶜ Ω) → ∀ ρ : Set.range v, {i // v i = ρ.val}) :
    (D a).property (wt) (rk) = (D (fun _ ↦ s.first)).property (wt) (rk) :=
  OrderedDiagram.property_eq_of_normalization _ _ _ _
    (fun X ↦ rayDiagram_image k o v d roots s a X _)
    (rayDiagram_units k o v d roots s a)

/-- Even when references vary from object to object, we obtain the
same pseudofunctor, including its identity and composition comparisons. -/
theorem ordered_eq_orderedOver (a : (∫ᶜ Ω) → ∀ ρ : Set.range v, {i // v i = ρ.val}) :
    (D a).ordered (wt) (rk) = orderedOver k o v d roots s r :=
  OrderedDiagram.ordered_eq_of_normalization _ _ _ _
    (fun X ↦ rayDiagram_image k o v d roots s a X _)
    (rayDiagram_units k o v d roots s a)

end QPainleve.ToricQConnection.configurationStack
