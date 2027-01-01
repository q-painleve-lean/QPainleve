/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.Basic

import QPainleve.AlgebraicGeometry.IdealSheaf.Restriction
import QPainleve.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Subfan

/-!
# Toric boundary ideals under subdivision

The reduced inverse image is the boundary of the subdividing fan.
Surviving ray divisors retain their generic points under the subdivision map.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Toric

namespace Fan.IsSubdivision

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N]
  [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ Ψ : Fan i}
  (h : Φ.IsSubdivision Ψ)

section Reduced

variable [IsReduced R]

/-- Taking the reduced inverse image of the toric boundary gives the subdividing fan's boundary. -/
theorem radical_comap_boundaryIdealSheaf :
    ((Ψ.boundaryIdealSheaf R).comap (h.toFanHom.schemeMap R)).radical =
      Φ.boundaryIdealSheaf R := by
  rcases isEmpty_or_nonempty Φ.cones with hΦ | hΦ
  · have : IsEmpty (Φ.finiteFanScheme R) := ⟨fun x ↦
      hΦ.false (Φ.exists_affineChartι_apply_eq R x).choose⟩
    exact Subsingleton.elim _ _
  have hΨ : Nonempty Ψ.cones := ⟨⟨_, h.toFanHom.leastCone_mem hΦ.some.property⟩⟩
  rw [Ψ.boundaryIdealSheaf_eq_vanishingIdeal R, Φ.boundaryIdealSheaf_eq_vanishingIdeal R,
    radical_comap_vanishingIdeal]
  exact congrArg vanishingIdeal (Closeds.ext (congrArg (·ᶜ) (h.preimage_range_affineChartι R
    (Φ.bot_mem hΦ.some.property) (Ψ.bot_mem hΨ.some.property))))

/-- An isomorphism over a subdivision identifies the reduced inverse image of the
original toric boundary with the boundary of the subdividing fan. -/
theorem radical_comap_boundaryIdealSheaf_of_iso {Y : Scheme.{u}}
    (f : Y ⟶ Ψ.finiteFanScheme R) (e : Φ.finiteFanScheme R ≅ Y)
    (he : e.hom ≫ f = h.toFanHom.schemeMap R) :
    (((Ψ.boundaryIdealSheaf R).comap f).radical).comap e.hom = Φ.boundaryIdealSheaf R := by
  rw [← radical_comap_of_isOpenImmersion, ← comap_comp, he,
    h.radical_comap_boundaryIdealSheaf R]

end Reduced

variable [IsDomain R] [IsNoetherianRing R]

/-- The generic point of a surviving ray maps to the original ray point. -/
theorem schemeMap_rayGenericPoint_rayEmbedding (ρ : Ψ.Ray) :
    h.toFanHom.schemeMap R (Φ.rayGenericPoint R (h.rayEmbedding ρ)).val =
      (Ψ.rayGenericPoint R ρ).val := by
  have hchart : Φ.affineChartι R ⟨ρ.toCone.val, h.ray_mem_cones ρ⟩ ≫ h.toFanHom.schemeMap R =
      Ψ.affineChartι R ρ.toCone :=
    h.affineChartι_comp_schemeMap R (h.ray_mem_cones ρ) ρ.toCone.property
  have hle : (h.rayEmbedding ρ).toCone ≤ ⟨ρ.toCone.val, h.ray_mem_cones ρ⟩ :=
    (h.toCone_rayEmbedding ρ).le
  rw [Fan.coe_rayGenericPoint_eq_affineChartι R _ _ hle,
    Fan.coe_rayGenericPoint_eq_affineChartι R _ _ le_rfl]
  refine (congrArg (fun f : affineChart R Φ.lattice ρ.toCone.val ⟶
    Ψ.finiteFanScheme R ↦ f _) hchart).trans ?_
  have htor : (h.rayEmbedding ρ).toToricRay Φ ⟨ρ.toCone.val, h.ray_mem_cones ρ⟩ hle =
      ρ.toToricRay Ψ ρ.toCone le_rfl :=
    ToricRay.eq_of_toPointedCone_le (Ψ.isToricCone ρ.toCone.property).salient (by
      rw [Fan.Ray.toPointedCone_toToricRay, Fan.Ray.toPointedCone_toToricRay,
        h.toCone_rayEmbedding])
  simp only [htor]

end Fan.IsSubdivision

end TauCeti.Toric
