/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Surjectivity
public import QPainleve.ToricQConnection.Cyclic.Flag.PeriodRank
import QPainleve.RingTheory.LocalProperties.Fiber.Localization
import QPainleve.RingTheory.Spectrum.Prime.AcyclicLocus.Geometric
import QPainleve.RingTheory.Spectrum.Prime.Subquotient

/-!
# Detecting isomorphisms on the finite grades of a cyclic end

The inverse preserves every translated lattice as soon as the graded
maps of the first flag are isomorphisms on all geometric fibres. With
matching multiplicities one may instead test surjectivity on any single
lattice. Both tests assume inclusion of the steps over the actual base.
-/

public section

universe u

open scoped LaurentSeries PowerSeries Pointwise
open QPainleve.LaurentSeries TauCeti.LaurentSeries TauCeti Submodule LinearEquiv

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R : Type u} {M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module R N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R R⟦X⟧ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {p q : Rˣ} {F : M ≃ₗ[R] M} {G : N ≃ₗ[R] N} {m r : ℕ} {a : ℤ}
    {t t' : Fin r → R} {d d' : Fin r → ℕ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M} {K : ProjectiveLattice R⟦X⟧ R⸨X⸩ N}
    (D : CyclicEndFlag p F m a t d L) (E : CyclicEndFlag q G m a t' d' K)
    {f : M →ₗ[R⟦X⟧] N} (hF : ∀ x, f (F x) = G (f x))

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

section

variable {m' r' : ℕ} {a' : ℤ} {s : Fin r' → R} {c : Fin r' → ℕ}
    (B : CyclicEndFlag q G m' a' s c K)

/-- Surjectivity on a single lattice between factors of the same total
rank gives a bijection on punctured modules. The slopes, degrees and
subdivisions can be chosen independently. -/
theorem bijective_of_map_lattice_eq {k l : ℤ} {i : Fin (r + 1)} {j : Fin (r' + 1)}
    (he : (D.lattice k i).toSubmodule.map f = (B.lattice l j).toSubmodule)
    (hr : m * ∑ z, d z ≤ m' * ∑ z, c z) : Function.Bijective f := by
  let S := Submonoid.powers (PowerSeries.X : R⟦X⟧)
  have := (D.lattice k i).toSubmodule.isLocalizedModule_subtype_of_span_eq_top S
    (D.lattice k i).span_eq_top
  have := (B.lattice l j).toSubmodule.isLocalizedModule_subtype_of_span_eq_top S
    (B.lattice l j).span_eq_top
  apply LinearMap.bijective_of_map_eq_of_isLocalizedModule S he
  intro y
  rw [← Module.rankAtStalk_eq, ← Module.rankAtStalk_eq, D.rankAtStalk_lattice,
    B.rankAtStalk_lattice]
  exact hr

end

section

variable {S N : Type*} [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower S S⟦X⟧ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N]
    {q : Sˣ} {G : N ≃ₗ[S] N} {m' r' : ℕ} {a' : ℤ} {s : Fin r' → S} {c : Fin r' → ℕ}
    {K : ProjectiveLattice S⟦X⟧ S⸨X⸩ N} (B : CyclicEndFlag q G m' a' s c K)

/-- If the upper step generates its target after scalar extension, the lower
step does too whenever it maps into its target and the target interval is at
least as long as the source interval. The shifts need not intertwine. -/
theorem span_image_lattice_eq_of_cyclicJetRank_le {f : M →ₗ[R] N}
    {k l : ℤ} {n n' : ℕ} {i j : Fin (r + 1)} {i' j' : Fin (r' + 1)}
    (he : n' = 0 → B.lattice l j' ≤ B.lattice l i')
    (hi : span S (f '' (D.lattice k i).toSubmodule.restrictScalars R) =
      (B.lattice l i').toSubmodule.restrictScalars S)
    (hj : span S (f '' (D.lattice (k + n) j).toSubmodule.restrictScalars R) ≤
      (B.lattice (l + n') j').toSubmodule.restrictScalars S)
    (hr : cyclicJetRank d n i j ≤ cyclicJetRank c n' i' j') :
    span S (f '' (D.lattice (k + n) j).toSubmodule.restrictScalars R) =
      (B.lattice (l + n') j').toSubmodule.restrictScalars S := by
  obtain ⟨hfin, hp, hU⟩ := D.finite_projective_rankAtStalk_cyclicJet k n i j
  obtain ⟨hl, _, hq, hV⟩ :=
    B.finite_projective_rankAtStalk_lattice_subquotient l n' i' j' he
  refine le_antisymm hj ?_
  have hle := ((rankAtStalk_subquotient_le_iff_of_span_image_eq hi hj).mp fun _ _ ↦ by
    rw [hU, hV]
    exact hr).1
  rwa [inf_eq_right.mpr ((restrictScalars_le S).mpr hl)] at hle

end

/-- For matching multiplicities the inclusion tests from the flag
equations and equality at any one lattice identify the entire chain.
The chosen lattice can lie in any degree, at any position. -/
theorem bijective_and_forall_map_lattice_eq_iff_map_lattice_eq
    (E' : CyclicEndFlag q G m a t' d K) (hF : ∀ x, f (F x) = G (f x))
    (hm : ∀ j, Set.MapsTo f (D.stage j) (E'.stage j)) (k : ℤ) (i : Fin (r + 1)) :
    Function.Bijective f ∧
      (∀ l j, (D.lattice l j).toSubmodule.map f = (E'.lattice l j).toSubmodule) ↔
      (D.lattice k i).toSubmodule.map f = (E'.lattice k i).toSubmodule := by
  refine ⟨fun h ↦ h.2 k i, fun hi ↦ ⟨D.bijective_of_map_lattice_eq E' hi le_rfl, ?_⟩⟩
  intro l j
  have htop := (D.map_lattice_eq_iff E' hF (-1) i i).mpr
    ((D.map_lattice_eq_iff E' hF k i i).mp hi)
  apply (D.map_lattice_eq_iff E' hF l j j).mpr
  have hl : (D.stage j).toSubmodule.map f ≤ (E'.stage j).toSubmodule :=
    map_le_iff_le_comap.mpr (hm j)
  rw [← (restrictScalars_injective R _ _).eq_iff, restrictScalars_map] at htop ⊢
  rw [← restrictScalars_le R, restrictScalars_map] at hl
  have hspan := D.span_image_lattice_eq_of_cyclicJetRank_le E' (f := f.restrictScalars R)
    (k := -1) (l := -1) (n := 1) (n' := 1) (i := i) (i' := i) (j := j) (j' := j)
    (by simp) (by rwa [← map_span, span_eq])
    (by rwa [← map_span, span_eq, Nat.cast_one, neg_add_cancel, lattice_zero, lattice_zero]) le_rfl
  rwa [← map_span, span_eq, Nat.cast_one, neg_add_cancel, lattice_zero, lattice_zero] at hspan

include hF in
/-- For a horizontal map preserving the flag at degree zero, the
isomorphism criterion amounts to the existence of a horizontal inverse
preserving every translated flag. -/
theorem bijective_and_forall_map_lattice_eq_iff_exists_inverse
    (hm : ∀ j, Set.MapsTo f (D.stage j) (E.stage j)) :
    Function.Bijective f ∧
      (∀ k j, (D.lattice k j).toSubmodule.map f = (E.lattice k j).toSubmodule) ↔
      ∃ g : N →ₗ[R⟦X⟧] M, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
        (∀ y, g (G y) = F (g y)) ∧ ∀ k j, Set.MapsTo g (E.lattice k j) (D.lattice k j) := by
  constructor
  · rintro ⟨hb, he⟩
    let e := LinearEquiv.ofBijective f hb
    refine ⟨e.symm.toLinearMap, e.symm_apply_apply, e.apply_symm_apply, ?_, ?_⟩
    · exact Function.Semiconj.inverse_left (f := f) (ga := F) (gb := G) hF
        e.symm_apply_apply e.apply_symm_apply
    · intro k j
      exact Set.LeftInvOn.mapsTo (f := f) (fun x _ ↦ e.symm_apply_apply x) (he k j).ge
  rintro ⟨g, hl, hr, _, hg⟩
  refine ⟨⟨hl.injective, hr.surjective⟩, fun k j ↦ le_antisymm ?_ ?_⟩
  · apply map_le_iff_le_comap.mpr
    exact (D.mapsTo_lattice_iff E (b := f) f.map_unitX_smul hF k j).mpr (hm j)
  · exact Set.RightInvOn.surjOn (fun y _ ↦ hr y) (hg k j)

variable (h : ∀ j : Fin (r + 1), (D.stage j).toSubmodule.restrictScalars R ≤
  ((E.stage j).toSubmodule.restrictScalars R).comap (f.restrictScalars R))

include hF h

/-- A horizontal map is bijective and identifies every lattice exactly
when its maps on the successive quotients are bijective. No relation
between the multiplicity vectors needs to be assumed. -/
theorem bijective_and_forall_map_lattice_eq_iff_bijective_subquotient :
    Function.Bijective f ∧
      (∀ k j, (D.lattice k j).toSubmodule.map f = (E.lattice k j).toSubmodule) ↔
      ∀ i : Fin r, Function.Bijective
        (Subquotient.map (f.restrictScalars R) (h i.succ) (h i.castSucc)) := by
  constructor
  · rintro ⟨hb, he⟩ i
    let e := LinearEquiv.ofBijective (f.restrictScalars R) hb
    have hs (j : Fin (r + 1)) :
        ((D.stage j).toSubmodule.restrictScalars R).map e.toLinearMap =
          (E.stage j).toSubmodule.restrictScalars R := by
      rw [← (D.map_lattice_eq_iff E hF 0 j j).mp (he 0 j), restrictScalars_map]
      rfl
    have heq : Subquotient.map (f.restrictScalars R) (h i.succ) (h i.castSucc) =
        (Subquotient.congr e (hs i.succ) (hs i.castSucc)).toLinearMap :=
      (Subquotient.coe_congr e (hs i.succ) (hs i.castSucc)).symm
    rw [heq]
    exact (Subquotient.congr e (hs i.succ) (hs i.castSucc)).bijective
  intro hs
  have he := (D.forall_map_lattice_eq_iff_surjective_subquotient E hF h).mpr fun i ↦ (hs i).2
  refine ⟨?_, he⟩
  rcases subsingleton_or_nontrivial R with hs' | _
  · have := Module.subsingleton R M
    have := Module.subsingleton R N
    exact Function.bijective_of_subsingleton' _
  apply D.bijective_of_map_lattice_eq E (he 0 (Fin.last r))
  apply Nat.mul_le_mul_left
  apply le_of_eq
  let x := Classical.arbitrary (PrimeSpectrum R)
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨_, _, hD⟩ := D.flag
  obtain ⟨_, _, hE⟩ := E.flag
  rw [← hD.flag.rank i x, ← hE.flag.rank i x]
  exact congrFun (Module.rankAtStalk_eq_of_equiv (LinearEquiv.ofBijective _ (hs i))) x

/-- Isomorphism of the punctured modules with all their lattices is
detected on geometric fibres of the finitely many ordered grades. -/
theorem bijective_and_forall_map_lattice_eq_iff_forall_geometric :
    Function.Bijective f ∧
      (∀ k j, (D.lattice k j).toSubmodule.map f = (E.lattice k j).toSubmodule) ↔
      ∀ (i : Fin r) (S : Type u) [Field S] [IsAlgClosed S] [Algebra R S], Function.Bijective
        ((Subquotient.map (f.restrictScalars R) (h i.succ) (h i.castSucc)).baseChange S) := by
  rw [D.bijective_and_forall_map_lattice_eq_iff_bijective_subquotient E hF h]
  refine forall_congr' fun i ↦ ?_
  obtain ⟨_, _, hD⟩ := D.flag
  obtain ⟨_, _, hE⟩ := E.flag
  have := hD.flag.finite i
  have := hE.flag.finite i
  have := hE.flag.projective i
  exact LinearMap.bijective_iff_forall_geometric _

end QPainleve.ToricQConnection.CyclicEndFlag
