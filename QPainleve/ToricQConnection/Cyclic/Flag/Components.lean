/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint.Basic
public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.Components
import QPainleve.LinearAlgebra.Pi.Semiconj
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Recovering the maps of cyclic flags from a single Laurent comparison

The map on the whole punctured end is given, as is a compatible map on
sections. When slopes distinguish the rays, horizontality forces the
component maps. Joint bounds in degree zero then detect preservation of
the entire periodic flags, with no density assumption on target sections.
-/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule Function LinearMap

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R⸨X⸩ S⸨X⸩] [Finite ι]
    {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (M i)] [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R R⟦X⟧ (M i)] [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    [∀ i, Module S (N i)] [∀ i, Module S⸨X⸩ (N i)]
    [∀ i, Module R⸨X⸩ (N i)] [∀ i, Module S⟦X⟧ (N i)]
    [∀ i, IsScalarTower S S⟦X⟧ (N i)]
    [∀ i, IsScalarTower R⸨X⸩ S⸨X⸩ (N i)] [∀ i, IsScalarTower S⟦X⟧ S⸨X⸩ (N i)]
    {W W' : Type*} [AddCommMonoid W] [Module R W] [AddCommMonoid W']
    [Module S W']
    {p : ι → Rˣ} {q : ι → Sˣ} {F : ∀ i, M i ≃ₗ[R] M i} {G : ∀ i, N i ≃ₗ[S] N i}
    {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {t' : ∀ i, Fin (r i) → S} {d' : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    {L' : ∀ i, ProjectiveLattice S⟦X⟧ S⸨X⸩ (N i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    (E : ∀ i, CyclicEndFlag (q i) (G i) (m i) (a i) (t' i) (d' i) (L' i))
    {φ : R⟦X⟧ →+* S⟦X⟧} (hx : φ PowerSeries.X = PowerSeries.X)
    (hφ : ∀ c, algebraMap R⸨X⸩ S⸨X⸩ (algebraMap R⟦X⟧ R⸨X⸩ c) =
      algebraMap S⟦X⟧ S⸨X⸩ (φ c))
    {f : W →ₗ[R] ∀ i, M i} {g : W' →ₗ[S] ∀ i, N i} {u : W → W'}
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)

include hx hφ hz hf

private theorem mapsTo_iff_of_components {b : ∀ i, M i →ₗ[R⸨X⸩] N i}
    (h : ∀ w i, g (u w) i = b i (f w i)) (hb : ∀ i, Semiconj (b i) (F i) (G i)) :
    (∀ j, Set.MapsTo u (jointPreimage D f 0 j) (jointPreimage E g 0 j)) ↔
      ∀ i k j, Set.MapsTo (b i) ((D i).lattice k j) ((E i).lattice k j) := by
  let c (i : ι) := ((b i).toSemilinearMapOfCompHom (σ := algebraMap R⸨X⸩ S⸨X⸩)
    (fun a x ↦ (algebraMap_smul S⸨X⸩ a x).symm)).restrictScalarsₛₗ hφ
  have hc (i : ι) : ⇑(c i) = b i := by
    simp only [c, coe_restrictScalarsₛₗ, coe_toSemilinearMapOfCompHom]
  have hZ (i : ι) (x : M i) : c i ((unitX : R⸨X⸩ˣ) • x) = (unitX : S⸨X⸩ˣ) • c i x := by
    rw [Units.smul_def, Units.smul_def, ← algebraMap_isUnit_X_unit_eq_unitX,
      ← algebraMap_isUnit_X_unit_eq_unitX, IsUnit.unit_spec, IsUnit.unit_spec,
      algebraMap_smul, algebraMap_smul, map_smulₛₗ, hx]
  simpa only [hc] using forall_mapsTo_jointPreimage_zero_iff D hz hf (g := g) (u := u)
    (b := c) (by simpa only [hc] using h) E hZ (by
      intro i x
      simp only [hc]
      exact hb i x)

/-- On distinct slopes, a horizontal base change respecting the joint
degree-zero bounds is equivalent to a unique family of horizontal base
changes preserving every translated flag. The input comparison on the
punctured end need not be given componentwise. -/
theorem isBaseChange_mapsTo_iff_existsUnique
    (hs : Injective fun i ↦ (a i : ℚ) / m i)
    {B : (∀ i, M i) →ₗ[R⸨X⸩] (∀ i, N i)} (h : ∀ w, g (u w) = B (f w)) :
    (Semiconj B (fun x i ↦ F i (x i)) (fun y i ↦ G i (y i)) ∧ IsBaseChange S⸨X⸩ B ∧
      ∀ j, Set.MapsTo u (jointPreimage D f 0 j) (jointPreimage E g 0 j)) ↔
    ∃! b : ∀ i, M i →ₗ[R⸨X⸩] N i, B = piMap b ∧
      ∀ i, Semiconj (b i) (F i) (G i) ∧ IsBaseChange S⸨X⸩ (b i) ∧
        ∀ k j, Set.MapsTo (b i) ((D i).lattice k j) ((E i).lattice k j) := by
  classical
  constructor
  · rintro ⟨hB, hbc, hu⟩
    let b (i : ι) := proj i ∘ₗ B ∘ₗ single R⸨X⸩ M i
    have hF (i : ι) := map_zero (F i)
    have hG (i : ι) := (G i).injective
    have hD (i : ι) := (D i).hasLatticeSlope
    have hE (i : ι) := (E i).hasLatticeSlope
    have he : B = piMap b := HasLatticeSlope.eq_piMap hD hF hx hE hG
      (fun _ _ hne ↦ hs.ne hne) hB
      (fun i a x ↦ by rw [← algebraMap_smul S⸨X⸩, hφ, algebraMap_smul])
    have hb (i : ι) : Semiconj (b i) (F i) (G i) := hB.block hF i i
    have hc := IsBaseChange.of_piMap (S := S⸨X⸩) (g := b) (he ▸ hbc)
    have hm := (mapsTo_iff_of_components D E hx hφ hz hf (u := u) (g := g)
      (fun w i ↦ congrFun ((h w).trans (DFunLike.congr_fun he (f w))) i) hb).mp hu
    refine ⟨b, ⟨he, fun i ↦ ⟨hb i, hc i, hm i⟩⟩, ?_⟩
    rintro c ⟨he', -⟩
    funext i
    dsimp only [b]
    rw [he', proj_comp_piMap_comp_single_same]
  · rintro ⟨b, ⟨rfl, hb⟩, -⟩
    exact ⟨fun x ↦ funext fun i ↦ (hb i).1 (x i), (IsBaseChange.piMap_iff b).mpr
        (fun i ↦ (hb i).2.1),
      (mapsTo_iff_of_components D E hx hφ hz hf (g := g) (u := u) (b := b)
        (fun w i ↦ congrFun (h w) i) (fun i ↦ (hb i).1)).mpr fun i ↦ (hb i).2.2⟩

end QPainleve.ToricQConnection.CyclicEndFlag
