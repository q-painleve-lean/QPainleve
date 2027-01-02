/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Shift
import QPainleve.RingTheory.LaurentSeries.Polynomial.ExpansionMap
import QPainleve.Algebra.Module.Filtration.Localization
import QPainleve.LinearAlgebra.Span.Basic
import QPainleve.LinearAlgebra.Span.Preimage

/-!
# Laurent extension of a bounded map of rows

One algebraic bound suffices to construct the map. The two reference
cuts, the bound used to construct the map and the pair of steps tested
after extension may all differ.
-/

public section

open scoped PowerSeries LaurentSeries
open Polynomial Submodule

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion

namespace QPainleve

variable {R M N ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] [AddCommGroup N] [Module R N]
    [Module R[X] N] [IsScalarTower R R[X] N]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
    (i : {i // 0 < b i}) (hex : ⨆ l, F i l = ⊤) (n : ℤ)
    {G : κ → ℤ → Submodule R N} {c : κ → ℤ}
    (ha' : ∀ j, 0 < c j → Antitone (G j))
    (hs' : ∀ j, 0 < c j → ∀ n x, (X : R[X]) • x ∈ G j (n + c j) ↔ x ∈ G j n)
    (hz' : Function.Bijective fun x : N ↦ (X : R[X]) • x)
    (j : {j // 0 < c j}) (hex' : ⨆ l, G j l = ⊤) (m : ℤ)

local notation "P" => positiveStep ha hs i
local notation "Q" => positiveStep ha' hs' j
local notation "E(" l ")" => positiveStepLaurentExpansion ha hs hz i hex l
local notation "D(" l ")" => positiveStepLaurentExpansion ha' hs' hz' j hex' l

/-- A map bounded on one pair of steps has a unique Laurent extension.
It detects every further pair of bounds, including those outside the
two steps used in its construction. -/
theorem existsUnique_comp_positiveStepLaurentExpansion
    (g : M →ₗ[R[X]] N) {u v : ℤ} (hg : Set.MapsTo g (F i u) (G j v))
    (hsp : span R⸨X⸩ (Set.range E(n)) = ⊤) :
    ∃! p : puncturedCompletion R ↥(P n) →ₗ[R⸨X⸩] puncturedCompletion R ↥(Q m),
      (∀ x, p (E(n) x) = D(m) (g x)) ∧ ∀ l k,
        Set.MapsTo g (F i l) (G j k) ↔
          Set.MapsTo p (span R⟦X⟧ (E(n) '' (F i l : Set M)))
            (span R⟦X⟧ (D(m) '' (G j k : Set N))) := by
  let := isLocalizedModule_positiveStep ha hs i u hex hz
  let := isLocalizedModule_positiveStep ha' hs' j v hex' hz'
  have h : Set.MapsTo g (P u) (Q v) := fun _ hx ↦
    (mem_positiveStep ha' hs').mpr (hg ((mem_positiveStep ha hs).mp hx))
  have hu : span R⸨X⸩ (Set.range (P u).subtype.puncturedExpansion) = ⊤ := by
    rw [puncturedExpansion_subtype_positiveStep ha hs hz i hex u]
    exact (span_range_positiveStepLaurentExpansion_eq_top_iff ha hs hz i hex n u).mp hsp
  obtain ⟨p, hp, _⟩ := LinearMap.existsUnique_comp_puncturedExpansion
    (P u).subtype (Q v).subtype hu (g.restrict (p := P u) (q := Q v) h) g (fun _ ↦ rfl)
  rw [puncturedExpansion_subtype_positiveStep ha hs hz i hex u,
    puncturedExpansion_subtype_positiveStep ha' hs' hz' j hex' v] at hp
  let q := (positiveStepExpansionEquiv ha' hs' j v m).toLinearMap.comp
    (p.comp (positiveStepExpansionEquiv ha hs i n u).toLinearMap)
  have hq (x : M) : q (E(n) x) = D(m) (g x) := by
    simp only [q, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      positiveStepExpansionEquiv_positiveStepLaurentExpansion, hp]
  refine ⟨q, ⟨hq, fun l k ↦ ?_⟩, fun r hr ↦ ?_⟩
  · have e : D(m) ⁻¹' (span R⟦X⟧ (D(m) '' (G j k : Set N)) : Set _) = G j k :=
      Set.ext (positiveStepLaurentExpansion_mem_span_image_iff ha' hs' hz' j hex' m k)
    conv_lhs => rw [← e]
    exact mapsTo_preimage_iff_of_commutes (a := g) (b := q.restrictScalars R⟦X⟧)
      (g := D(m)) (f := E(n)) rfl (fun x ↦ (hq x).symm)
  · apply LinearMap.ext_on_range hsp
    exact fun x ↦ (hr.1 x).trans (hq x).symm

local notation "σ(" q ")" => AlgHom.toRingHom (aeval (R := R) (C (q : R) * X))

/-- The precise obstruction to detecting an intertwiner on the punctured
row is the intersection of the target filtration. In particular an
algebraic intertwiner always gives an intertwiner of Laurent shifts. -/
theorem semiconj_positiveStepLaurentShift_iff
    {q : Rˣ} {a a' : ℤ} {s : M →ₛₗ[σ(q)] M} {t : N →ₛₗ[σ(q)] N}
    (h : Set.MapsTo s (P n) (P (n + a)))
    (h' : Set.MapsTo t (Q m) (Q (m + a')))
    (hsp : span R⸨X⸩ (Set.range E(n)) = ⊤)
    {g : M → N} {p : puncturedCompletion R ↥(P n) →ₗ[R⸨X⸩] puncturedCompletion R ↥(Q m)}
    (hp : ∀ x, p (E(n) x) = D(m) (g x)) :
    Function.Semiconj p (positiveStepLaurentShift ha hs i s n h)
      (positiveStepLaurentShift ha' hs' j t m h') ↔
      ∀ x l, g (s x) - t (g x) ∈ G j l := by
  refine (LinearMap.comp_eq_iff_on_generators_of_span_range_eq_top hsp
    (positiveStepLaurentShift_positiveStepLaurentExpansion ha hs i s n hz hex h)
    (positiveStepLaurentShift_positiveStepLaurentExpansion ha' hs' j t m hz' hex' h')
      hp hp).trans ?_
  refine forall_congr' fun x ↦ ?_
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_positiveStepLaurentExpansion]
  simp only [mem_iInf, mem_positiveStep]

end QPainleve
