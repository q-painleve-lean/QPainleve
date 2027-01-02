/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.Algebra.Module.Filtration.Jet.Simultaneous
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Bound
import QPainleve.Algebra.Module.Filtration.Diagonal.Shift
import QPainleve.Algebra.Module.Filtration.Simultaneous.Lattice
import QPainleve.Algebra.Module.Submodule.Directed.Basic
import QPainleve.LinearAlgebra.Quotient.Diagonal.Basic

/-! # Principal parts of an invariant submodule in an open half-space

The chosen character raises every row. If a submodule admits polynomial
denominators for this character, one can impose membership in it after
solving for simultaneous principal parts on the invariant submodule.
-/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} {D H : Submodule R M}
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ j, P i j = ⊤)
    (hinj : Injective v) (hp : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    {x : Dual ℤ N} (hx : ∀ i, 0 < x (v i))

/-- A surjective diagonal at one cut realizes arbitrary principal parts on
any finite selection of rays strictly positive on one character. No primitivity
or nonresonance is needed. -/
theorem surjective_pi_mkQ_of_positive_character {d : ι → ℤ}
    (hD : Surjective (filtrationDiagonal P d)) {κ : Type*} [Finite κ]
    {e : κ → ι} (hi : Injective e) {w : κ → N}
    (heq : ∀ i, IsRayEquivariant a (w i) (P (e i)))
    (hanti : ∀ i, Antitone (P (e i)))
    (m : Dual ℤ N) (hm : ∀ i, 0 < m (w i)) (c : κ → ℤ) :
    Surjective (LinearMap.pi fun i ↦ (P (e i) (c i)).mkQ) := by
  obtain ⟨T, ht, -⟩ := exists_ray_shift (F := fun i n ↦ P (e i) n) heq m
  have hs := surjective_filtrationDiagonal_of_nonneg_shift hD hi hanti
    T.surjective (b := fun i ↦ m (w i)) (fun i ↦ (hm i).le)
    (fun i n ↦ (ht i n).le) c (fun i h ↦ ((hm i).ne' h).elim)
  rw [filtrationDiagonal_def] at hs
  exact hs

include he ha in
/-- Transversality gives simultaneous approximation separately on the two
signs at every cut, starting from a single surjective diagonal. -/
theorem surjective_pi_mkQ_of_transverse [Finite ι] {d : ι → ℤ}
    (hD : Surjective (filtrationDiagonal P d)) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ) :
    Surjective (LinearMap.pi fun i : {i // 0 < x (v i)} ↦ (P i.val (c i.val)).mkQ) ∧
    Surjective (LinearMap.pi fun i : {i // ¬0 < x (v i)} ↦ (P i.val (c i.val)).mkQ) := by
  constructor
  · exact surjective_pi_mkQ_of_positive_character hD
      (e := @Subtype.val ι (fun i ↦ 0 < x (v i))) Subtype.val_injective
      (w := fun i ↦ v i.val) (fun i ↦ he i) (fun i ↦ ha i) x (fun i ↦ i.property) (fun i ↦ c i)
  · exact surjective_pi_mkQ_of_positive_character hD
      (e := @Subtype.val ι (fun i ↦ ¬0 < x (v i))) Subtype.val_injective
      (w := fun i ↦ v i.val) (fun i ↦ he i) (fun i ↦ ha i) (-x)
      (fun i ↦ neg_pos.mpr (lt_of_le_of_ne (not_lt.mp i.property) (hb i))) (fun i ↦ c i)

/-- The diagonal at the common refinement supplies independent lifts for either cut. -/
theorem independentLifts_of_positive_character {d : ι → ℤ}
    (hD : Surjective (filtrationDiagonal P d)) {κ : Type*} [Finite κ]
    {e : κ → ι} (hi : Injective e) {w : κ → N}
    (heq : ∀ i, IsRayEquivariant a (w i) (P (e i)))
    (hanti : ∀ i, Antitone (P (e i)))
    (m : Dual ℤ N) (hm : ∀ i, 0 < m (w i)) (c l : κ → ℤ) :
    Subquotient.IndependentLifts (fun i ↦ P (e i) (c i)) (fun i ↦ P (e i) (l i)) := by
  apply independentLifts_of_surjective_filtrationDiagonal (d := c ⊔ l)
    (fun i ↦ ((hanti i).map_sup _ _).le)
  rw [filtrationDiagonal_def]
  exact surjective_pi_mkQ_of_positive_character hD hi heq hanti m hm (c ⊔ l)

/-- Simultaneous bounds on any open half-space detect inclusions row by row.
One surjective reference cut suffices, even if the two tested cuts cross. -/
theorem subset_halfSpace_iff {d : ι → ℤ} (hD : Surjective (filtrationDiagonal P d))
    (m : Dual ℤ N) [Finite {i // 0 < m (v i)}]
    (he : ∀ i, 0 < m (v i) → IsRayEquivariant a (v i) (P i))
    (ha : ∀ i, 0 < m (v i) → Antitone (P i)) (c b : ι → ℤ) :
    {z | ∀ i, 0 < m (v i) → z ∈ P i (c i)} ⊆ {z | ∀ i, 0 < m (v i) → z ∈ P i (b i)} ↔
      ∀ i, 0 < m (v i) → P i (c i) ≤ P i (b i) := by
  let I := {i // 0 < m (v i)}
  have hs := surjective_pi_mkQ_of_positive_character hD (e := fun i : I ↦ i.val)
    Subtype.val_injective (w := fun i ↦ v i.val) (fun i ↦ he i.val i.property)
    (fun i ↦ ha i.val i.property)
    m (fun i ↦ i.property) (fun i ↦ (c ⊔ b) i.val)
  have heq (r : ι → ℤ) : {z | ∀ i, 0 < m (v i) → z ∈ P i (r i)} =
      ((⨅ i : I, P i.val (r i.val) : Submodule R M) : Set M) := by
    ext z
    simp [I]
  rw [heq, heq, SetLike.coe_subset_coe,
    iInf_le_iInf_iff_of_surjective_pi_mkQ _ hs (fun i ↦ ha i.val i.property le_sup_left)
      (fun i ↦ ha i.val i.property le_sup_right)]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h _ i.property⟩

section

variable (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hh : H.HasPolynomialDenominators (a (of (ofAdd x))))

include he ha hex hf hinj hp hx hh

/-- A submodule admitting polynomial denominators for a positive character
realizes arbitrary principal parts on the rays of its open half-space. -/
theorem exists_sub_mem_of_halfSpace [Finite ι] (c : ι → ℤ) (z : ι → M) :
    ∃ y ∈ H, ∀ i, z i - y ∈ P i (c i) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨y, hy⟩ := exists_simultaneous_approximation_of_halfSpace (F := P) Finset.univ
    (fun m ↦ (exists_ray_shift he m).imp fun _ h i _ ↦ h.1 i)
    (fun i _ ↦ ha i) (fun i _ ↦ hex i)
    (fun i _ ↦ hf i) hinj.injOn (fun i _ ↦ hp i) (x := x) (fun i _ ↦ hx i) c z
  have ht (i j) : (P i j).map (a (of (ofAdd x))) ≤ P i (j + 1) :=
    ((isRayEquivariant_def _ _ _).mp (he i) x j).le.trans
      (ha i (add_le_add_right (hx i) _))
  have hs := hh.iInf_sup_eq_top ha hex ht c
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.mp (hs.ge (show y ∈ ⊤ from mem_top))
  refine ⟨w, hw, fun i ↦ ?_⟩
  simpa only [sub_add_eq_sub_sub_swap, sub_add_cancel] using
    (P i (c i)).add_mem (hy i (Finset.mem_univ _)) ((mem_iInf _).mp hu i)

/-- The diagonal of the rows induced on the denominator submodule is onto. -/
theorem surjective_pi_mkQ_of_halfSpace [Finite ι] (c : ι → ℤ) :
    Surjective (LinearMap.pi fun i ↦ ((P i (c i)).comap H.subtype).mkQ) := by
  apply (surjective_pi_mkQ_iff_exists_sub_mem _).mpr
  intro w
  obtain ⟨y, hy, hm⟩ := exists_sub_mem_of_halfSpace he ha hex hinj hp hx hf hh c
    (fun i ↦ (w i).val)
  exact ⟨⟨y, hy⟩, hm⟩

/-- Bounded representatives in the denominator submodule realize all jets,
including when the ordering of the two cuts varies between rows. -/
theorem surjective_restriction_of_halfSpace [Finite ι] (b c : ι → ℤ) :
    let B i := P i (b i)
    let C i := P i (c i)
    Surjective ((Subquotient.restriction B C).domRestrict
      (H.comap (⨅ i, B i).subtype)) := by
  intro B C
  let Q i := P i ((b ⊔ c) i)
  have hq : Q ≤ B := fun i ↦ ha i le_sup_left
  have hc (i) : (Q i).comap (B i).subtype ≤ (C i).comap (B i).subtype :=
    comap_mono (ha i le_sup_right)
  have hs := (surjective_restriction_comp_subtype_iff B Q H hq).mpr
    (by
      intro z
      obtain ⟨y, hy, hm⟩ := exists_sub_mem_of_halfSpace he ha hex hinj hp hx hf hh
        (b ⊔ c) (fun i ↦ (z i).val)
      refine ⟨y, hy, fun i ↦ ?_⟩
      rw [← neg_sub]
      exact (Q i).neg_mem (hm i))
  have hfactors : Surjective (LinearMap.piMap fun i ↦ Submodule.factor (hc i)) :=
    Surjective.piMap fun i ↦ factor_surjective (hc i)
  intro w
  obtain ⟨y, rfl⟩ := hfactors.comp hs w
  refine ⟨y, funext fun i ↦ ?_⟩
  change Subquotient.restriction B C y.val i = Submodule.factor (hc i)
    (Subquotient.restriction B Q y.val i)
  rw [Subquotient.restriction_apply, Subquotient.restriction_apply]
  rfl

end

variable (hd : ∀ l, D ∈ (a l).invtSubmodule)
    (hf : ∀ i, Module.Finite R (((P i 0).comap D.subtype).Subquotient
      ((P i 1).comap D.subtype)))
    (hh : (H.comap D.subtype).HasPolynomialDenominators
      ((a (of (ofAdd x))).restrict (hd _)))

include he hd ha hex hf hinj hp hx hh

/-- Simultaneous principal parts on the invariant submodule `D` admit a
representative in `H ⊓ D`. Only the initial grades on `D` need be finitely generated. -/
theorem exists_sub_mem_inf_of_halfSpace [Finite ι] (c : ι → ℤ) (z : ι → D) :
    ∃ y ∈ H ⊓ D, ∀ i, (z i).val - y ∈ P i (c i) := by
  obtain ⟨y, hy, hm⟩ := exists_sub_mem_of_halfSpace (fun i ↦ (he i).comap_subtype hd)
    (fun i _ _ h ↦ comap_mono (ha i h))
    (fun i ↦ by rw [← comap_iSup_of_directed _ (ha i).directed_le, hex, comap_top])
    hinj hp hx hf (H := H.comap D.subtype)
    (by erw [a.restrictEnd_apply D hd]; exact hh) c z
  exact ⟨y.val, ⟨hy, y.property⟩, hm⟩

/-- The diagonal of the induced rows on the intersection is surjective. -/
theorem surjective_pi_mkQ_inf_of_halfSpace [Finite ι] (c : ι → ℤ) :
    Surjective (LinearMap.pi fun i ↦ ((P i (c i)).comap (H ⊓ D).subtype).mkQ) := by
  apply (surjective_pi_mkQ_iff_exists_sub_mem _).mpr
  intro w
  obtain ⟨y, hy, hm⟩ := exists_sub_mem_inf_of_halfSpace he ha hex hinj hp hx hd hf hh c
    (fun i ↦ inclusion inf_le_right (w i))
  exact ⟨⟨y, hy⟩, hm⟩

/-- All finite bands on the rows induced on `D` are already obtained
with representatives in `H`. The jets in the target are still those
of `D`. The two cuts may be ordered differently on each row. -/
theorem surjective_restriction_inf_of_halfSpace [Finite ι] (b c : ι → ℤ) :
    let F (i : ι) (n : ℤ) := (P i n).comap D.subtype
    let B i := F i (b i)
    let C i := F i (c i)
    Surjective ((Subquotient.restriction B C).domRestrict
      ((H.comap D.subtype).comap (⨅ i, B i).subtype)) := by
  exact surjective_restriction_of_halfSpace (fun i ↦ (he i).comap_subtype hd)
    (fun i _ _ h ↦ comap_mono (ha i h))
    (fun i ↦ by rw [← comap_iSup_of_directed _ (ha i).directed_le, hex, comap_top])
    hinj hp hx hf (H := H.comap D.subtype)
    (by erw [a.restrictEnd_apply D hd]; exact hh) b c

end QPainleve.IntegralTorus
