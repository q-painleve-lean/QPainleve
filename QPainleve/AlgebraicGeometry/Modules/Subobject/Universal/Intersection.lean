/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Family
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Flat
import QPainleve.CategoryTheory.Subobject.Image

/-!
# Universal base change for intersections

Local intersections that commute with pullback to the overlaps themselves
form a matching family. If they are quasi-coherent, they descend even for
an infinite index type. For finite intersections one can instead use flatness
directly, without a quasi-coherence assumption.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

local notation "img(" f ", " U ")" =>
  imageSubobject (CategoryTheory.Functor.map (pullback f) (Subobject.arrow U))

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {M : Y.Modules} {I : Type*} (U : I → Subobject M)

/-- The image of the intersection is the recomputed intersection on every
test scheme. Monicity of the pulled inclusion is a separate condition. -/
def PreservesIntersection : Prop :=
  ∀ {S : Scheme.{u}} (g : S ⟶ Y), img(g, ⨅ i, U i) = ⨅ i, img(g, U i)

/-- Test the comparison by mapping the intersection inclusion on every base change. -/
theorem preservesIntersection_iff :
    PreservesIntersection U ↔
      ∀ {S : Scheme.{u}} (g : S ⟶ Y), img(g, ⨅ i, U i) = ⨅ i, img(g, U i) := Iff.rfl

/-- If every base change preserves an intersection then the recomputed
intersection after any base change has the same property. -/
theorem PreservesIntersection.pullback {U : I → Subobject M} (h : PreservesIntersection U)
    {S : Scheme.{u}} (g : S ⟶ Y) : PreservesIntersection (fun i ↦ img(g, U i)) := by
  rw [preservesIntersection_iff] at h ⊢
  intro Z b
  rw [← h g]
  apply (Subobject.mapIsoToOrderIso ((Scheme.Modules.pullbackComp b g).app M)).injective
  simp only [OrderIso.map_iInf, Functor.imageSubobject_map_comp_of_iso]
  exact h (b ≫ g)

local notation "V " j:arg => fun i ↦ img(f j, U i)

include hf

/-- Once a cover carries the original intersection to the local ones, the
universal comparison is equivalent to the local universal comparisons. -/
theorem preservesIntersection_iff_of_pulled_eq
    (h : ∀ j, img(f j, ⨅ i, U i) = ⨅ i, (V j) i) :
    PreservesIntersection U ↔ ∀ j, PreservesIntersection (V j) := by
  rw [preservesIntersection_iff, forall_pullback_eq_iInf_iff f hf]
  exact forall_congr' fun j ↦ by rw [h, preservesIntersection_iff]

/-- The comparison for finite intersections is local on a flat fpqc family. -/
theorem preservesIntersection_iff_of_flat [∀ j, Flat (f j)] [Finite I] :
    PreservesIntersection U ↔ ∀ j, PreservesIntersection (V j) :=
  preservesIntersection_iff_of_pulled_eq f hf U fun j ↦
    (pullback (f j)).imageSubobject_map_iInf_arrow U

/-- Descent of the universal comparison for arbitrary intersections provided the
local intersections are quasi-coherent. -/
theorem preservesIntersection_of_pulled [M.IsQuasicoherent] [∀ j, Flat (f j)]
    (hq : ∀ j, ((⨅ i, (V j) i : Subobject _) : (T j).Modules).IsQuasicoherent)
    (h : ∀ j, PreservesIntersection (V j)) :
    ((⨅ i, U i : Subobject M) : Y.Modules).IsQuasicoherent ∧ PreservesIntersection U := by
  have ha := subobjectsAgree_iInf_of_comparison f U
    (fun j k ↦ (preservesIntersection_iff _).mp (h j) _)
    (fun j k ↦ (preservesIntersection_iff _).mp (h k) _)
  obtain ⟨hq', he⟩ := iInf_of_subobjectsAgree f hf U hq ha
  exact ⟨hq', (preservesIntersection_iff_of_pulled_eq f hf U he).mpr h⟩

end AlgebraicGeometry.Scheme.Modules
