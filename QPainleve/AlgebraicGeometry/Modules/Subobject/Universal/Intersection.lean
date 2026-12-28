/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Family
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Flat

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
abbrev PreservesIntersection : Prop :=
  ∀ {S : Scheme.{u}} (g : S ⟶ Y), img(g, ⨅ i, U i) = ⨅ i, img(g, U i)

local notation "V " j:arg => fun i ↦ img(f j, U i)
local notation "p₁" => fun i j ↦ Limits.pullback.fst (f i) (f j)
local notation "p₂" => fun i j ↦ Limits.pullback.snd (f i) (f j)

/-- To match the recomputed intersections it suffices to compare them
on both projections of every overlap. -/
theorem subobjectsAgree_iInf_of_comparison
    (hl : ∀ j k, img((p₁) j k, ⨅ i, (V j) i) = ⨅ i, img((p₁) j k, (V j) i))
    (hr : ∀ j k, img((p₂) j k, ⨅ i, (V k) i) = ⨅ i, img((p₂) j k, (V k) i)) :
    SubobjectsAgree f (M := M) (fun j ↦ ⨅ i, (V j) i) := by
  rw [subobjectsAgree_iff]
  intro j k
  rw [hl, hr, OrderIso.map_iInf]
  exact iInf_congr fun i ↦ (subobjectsAgree_iff f _).mp (subobjectsAgree_pulled f (U i)) j k

include hf

/-- Once a cover carries the original intersection to the local ones, the
universal comparison is equivalent to the local universal comparisons. -/
theorem preservesIntersection_iff_of_pulled_eq
    (h : ∀ j, img(f j, ⨅ i, U i) = ⨅ i, (V j) i) :
    PreservesIntersection U ↔ ∀ j, PreservesIntersection (V j) := by
  unfold PreservesIntersection
  rw [forall_pullback_eq_iInf_iff f hf]
  exact forall_congr' fun j ↦ by rw [h]

/-- The comparison for finite intersections is local on a flat fpqc family. -/
theorem preservesIntersection_iff_of_flat [∀ j, Flat (f j)] [Finite I] :
    PreservesIntersection U ↔ ∀ j, PreservesIntersection (V j) :=
  preservesIntersection_iff_of_pulled_eq f hf U fun j ↦
    (pullback (f j)).imageSubobject_map_iInf_arrow U

/-- Matching quasi-coherent intersections give the global intersection,
without any finiteness assumption on the number of subobjects. -/
theorem iInf_of_subobjectsAgree [M.IsQuasicoherent] [∀ j, Flat (f j)]
    (hq : ∀ j, ((⨅ i, (V j) i : Subobject _) : (T j).Modules).IsQuasicoherent)
    (h : SubobjectsAgree f (M := M) (fun j ↦ ⨅ i, (V j) i)) :
    ((⨅ i, U i : Subobject M) : Y.Modules).IsQuasicoherent ∧
      ∀ j, img(f j, ⨅ i, U i) = ⨅ i, (V j) i := by
  obtain ⟨W, hw, _⟩ := existsUnique_subobject_of_subobjectsAgree f hf _ hq h
  rw [← eq_iInf_of_pulled_eq_iInf f hf U W hw.2]
  exact hw

/-- Descent of the universal comparison for arbitrary intersections provided the
local intersections are quasi-coherent. -/
theorem preservesIntersection_of_pulled [M.IsQuasicoherent] [∀ j, Flat (f j)]
    (hq : ∀ j, ((⨅ i, (V j) i : Subobject _) : (T j).Modules).IsQuasicoherent)
    (h : ∀ j, PreservesIntersection (V j)) :
    ((⨅ i, U i : Subobject M) : Y.Modules).IsQuasicoherent ∧ PreservesIntersection U := by
  have ha := subobjectsAgree_iInf_of_comparison f U
    (fun j k ↦ h j _) (fun j k ↦ h k _)
  obtain ⟨hq', he⟩ := iInf_of_subobjectsAgree f hf U hq ha
  exact ⟨hq', (preservesIntersection_iff_of_pulled_eq f hf U he).mpr h⟩

end AlgebraicGeometry.Scheme.Modules
