/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Arrows
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Geometric

/-! # The stable groupoid of ordered ray diagrams -/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram

variable {Y : Scheme.{u}} {I D : Type*} [Fintype I] {A : Y.Modules} [MonObj A]
    {n : I → ℕ} {L : D → Y.Modules} (j : ∀ m, L m ⟶ A) (w : D → I → ℤ)
    (b : I → (𝟙_ Y.Modules ⟶ A)) (t : ∀ i, Fin (n i) → Γ(Y, ⊤)) (d : ∀ i, Fin (n i) → ℕ)

/-- The ordered conditions together with the local index-one condition
on the whole module and the geometric stability test on proper submodules.
Only the latter uses the zero steps. The flags can have coincident scalars. -/
@[mk_iff] structure IsStableOrdered (X : RayDiagram n A) : Prop extends IsOrdered j w b t d X where
  index : HasLocalDiagonalIndex (filtration X) (fun i ↦ ∑ r, d i r) 1
  stable : GeometricallyIndexStable X.W (fun i ↦ filtration X i 0)

/-- Stable filtered modules with ordered flags and isomorphisms preserving
all integer and intermediate steps. -/
abbrev StableOrdered := ObjectProperty.FullSubcategory (IsStableOrdered j w b t d)

variable {j w b t d}

/-- Full inclusion into the ordered groupoid, keeping all the labels. -/
abbrev StableOrdered.forget : StableOrdered j w b t d ⥤ Ordered j w b t d :=
  ObjectProperty.ιOfLE (fun _ h ↦ h.toIsOrdered)

/-- Both index conditions are intrinsic to the labelled module. -/
instance : ObjectProperty.IsClosedUnderIsomorphisms (IsStableOrdered j w b t d) where
  of_iso {X Z} e h := by
    refine ⟨h.toIsOrdered.map e.hom, ?_, ?_⟩
    · exact (hasLocalDiagonalIndex_iff_of_iso ((Mod.forget A).mapIso e.hom.iso)
        (P := filtration X) (Q := filtration Z) (map_filtration e.hom)).mp h.index
    · have he : (fun i ↦ filtration Z i 0) = fun i ↦ Subobject.mapIsoToOrderIso
          (id (α := X.W.X ≅ Z.W.X) ((Mod.forget A).mapIso e.hom.iso)) (filtration X i 0) :=
        funext fun i ↦ (map_filtration e.hom i 0).symm
      rw [he]
      exact h.stable.mapIso e.hom.iso

end AlgebraicGeometry.Scheme.Modules.Filtration
