/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Rescale
import QPainleve.RingTheory.PowerSeries.Rescale.Semilinear
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-! # Automatic semilinearity of bounded maps over Laurent series -/

public section

open scoped PowerSeries LaurentSeries
open TauCeti.LaurentSeries Submodule

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module R N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R R⟦X⟧ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {b : Rˣ} (f : M →ₗ[R] N)
    (hX : ∀ x, f ((PowerSeries.X : R⟦X⟧) • x) = (b : R) • (PowerSeries.X : R⟦X⟧) • f x)

include hX

local notation "ι" => algebraMap R⟦X⟧ R⸨X⸩
local notation "X₀" => (PowerSeries.X : R⟦X⟧)

omit [IsScalarTower R R⟦X⟧ M] in
private theorem map_smul_X_pow (n : ℕ) (x : M) :
    f (ι (X₀ ^ n) • x) = rescale b (ι (X₀ ^ n)) • f x := by
  have H : Function.Semiconj f (ι X₀ • ·) (rescale b (ι X₀) • ·) := by
    intro w
    dsimp only
    rw [IsScalarTower.algebraMap_smul, hX, LaurentSeries.coe_algebraMap, rescale_coe,
      PowerSeries.rescale_X, ← LaurentSeries.coe_algebraMap, IsScalarTower.algebraMap_smul,
      mul_smul, ← PowerSeries.algebraMap_eq, IsScalarTower.algebraMap_smul]
  simpa only [smul_iterate, map_pow] using H.iterate_right n x

/-- A coefficient-linear map which rescales `X` and sends a spanning
power series submodule into a separated one is semilinear on the whole
punctured module. Neither submodule needs to be finite or free. -/
theorem map_laurentSeries_smul_of_mapsTo {L : Submodule R⟦X⟧ M} {P : Submodule R⟦X⟧ N}
    (hL : span R⸨X⸩ (L : Set M) = ⊤)
    (hs : IsHausdorff (Ideal.span {X₀}) P)
    (hf : Set.MapsTo f L P) (s : R⸨X⸩) (x : M) :
    f (s • x) = rescale b s • f x := by
  let g : L →ₗ[R] P := (f.domRestrict (L.restrictScalars R)).codRestrict
    (P.restrictScalars R) (fun x ↦ hf x.property)
  have hg (x : L) : g (X₀ • x) = (b : R) • X₀ • g x := Subtype.ext (hX x)
  have H (x : M) (hx : x ∈ L) (a : R⟦X⟧) :
      f (ι a • x) = rescale b (ι a) • f x := by
    rw [IsScalarTower.algebraMap_smul, LaurentSeries.coe_algebraMap, rescale_coe,
      ← LaurentSeries.coe_algebraMap, IsScalarTower.algebraMap_smul]
    exact congrArg Subtype.val (g.map_powerSeries_smul_of_X_smul hg hs a ⟨x, hx⟩)
  obtain ⟨_, ⟨m, rfl⟩, hx⟩ :=
    (span_eq_top_iff_forall_exists_smul_mem (Submonoid.powers X₀)).mp hL x
  obtain ⟨⟨a, z⟩, ha⟩ := IsLocalization.surj (Submonoid.powers X₀) s
  obtain ⟨z, n, rfl⟩ := z
  change s * ι (X₀ ^ n) = ι a at ha
  have hd : ι (X₀ ^ (n + m)) * s = ι a * ι (X₀ ^ m) := by
    rw [pow_add, map_mul, mul_comm _ s, ← mul_assoc, ha]
  have hu := (IsLocalization.map_units R⸨X⸩
    (⟨X₀ ^ (n + m), n + m, rfl⟩ : Submonoid.powers X₀)).map (rescale b)
  apply hu.smul_left_cancel.mp
  change rescale b (ι (X₀ ^ (n + m))) • _ = rescale b (ι (X₀ ^ (n + m))) • _
  rw [← map_smul_X_pow f hX, ← mul_smul, ← mul_smul, ← map_mul, hd, map_mul, mul_smul,
    mul_smul, ← map_smul_X_pow f hX]
  exact H _ (by rw [IsScalarTower.algebraMap_smul]; exact hx) a

end LinearMap
