/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Filtration.Jet.Simultaneous
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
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
    (hd : ∀ l, D ∈ (a l).invtSubmodule)
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ j, P i j = ⊤)
    (hf : ∀ i, IsNoetherian R (((P i 0).comap D.subtype).Subquotient
      ((P i 1).comap D.subtype)))
    (hinj : Injective v) (hp : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    {x : Dual ℤ N} (hx : ∀ i, 0 < x (v i)) (hh : H.HasPolynomialDenominators (a (of (ofAdd x))))

include he hd ha hex hf hinj hp hx hh

/-- Simultaneous principal parts on the invariant submodule `D` admit a
representative in `H ⊓ D`. Only the initial grades on `D` need be Noetherian. -/
theorem exists_sub_mem_inf_of_halfSpace [Finite ι] (c : ι → ℤ) (z : ι → D) :
    ∃ y ∈ H ⊓ D, ∀ i, (z i).val - y ∈ P i (c i) := by
  let _ := Fintype.ofFinite ι
  obtain ⟨y, hy⟩ := exists_simultaneous_approximation_of_halfSpace_of_noetherian_grades
    (F := fun i j ↦ (P i j).comap D.subtype) Finset.univ
    (fun m ↦ (exists_ray_shift_on_submodule he hd m).imp fun _ h i _ ↦ h i)
    (fun i _ _ _ hij ↦ comap_mono (ha i hij))
    (fun i _ ↦ by rw [← comap_iSup_of_directed _ (ha i).directed_le, hex, comap_top])
    (fun i _ ↦ hf i) hinj.injOn (fun i _ ↦ hp i) (x := x) (fun i _ ↦ hx i) c z
  have ht (i j) : (P i j).map (a (of (ofAdd x))) ≤ P i (j + 1) :=
    ((isRayEquivariant_def _ _ _).mp (he i) x j).le.trans
      (ha i (add_le_add_right (hx i) _))
  let T := a (of (ofAdd x))
  let U := T.restrict ((End.mem_invtSubmodule_iff_forall_mem_of_mem T).mp (hd _))
  have hs := hh.iInf_sup_eq_top_comap ha hex ht c
    (show T ∘ₗ D.subtype = D.subtype ∘ₗ U from rfl)
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_sup.mp (hs.ge (show y ∈ ⊤ from mem_top))
  refine ⟨w.val, ⟨hw, w.property⟩, fun i ↦ ?_⟩
  have h := (P i (c i)).add_mem (show (z i).val - (u + w).val ∈ P i (c i)
    from hy i (Finset.mem_univ _)) (show u.val ∈ P i (c i) from (mem_iInf _).mp hu i)
  simpa only [Submodule.coe_add, sub_add_eq_sub_sub_swap, sub_add_cancel] using h

/-- The diagonal of the induced rows on the intersection is surjective. -/
theorem surjective_pi_mkQ_inf_of_halfSpace [Finite ι] (c : ι → ℤ) :
    Surjective (LinearMap.pi fun i ↦ ((P i (c i)).comap (H ⊓ D).subtype).mkQ) := by
  apply (surjective_pi_mkQ_iff_exists_sub_mem _).mpr
  intro w
  obtain ⟨y, hy, hm⟩ := exists_sub_mem_inf_of_halfSpace he hd ha hex hf hinj hp hx hh c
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
  intro F B C w
  choose z hz using fun i ↦ Submodule.Quotient.mk_surjective _ (w i)
  obtain ⟨y, hy, hm⟩ := exists_sub_mem_inf_of_halfSpace he hd ha hex hf hinj hp hx hh (b ⊔ c)
    (fun i ↦ (z i).val)
  let t : D := ⟨y, hy.2⟩
  have ht : t ∈ ⨅ i, B i := (mem_iInf _).mpr fun i ↦
    ((B i).sub_mem_iff_right (z i).property).mp (ha i le_sup_left (hm i))
  refine ⟨⟨⟨t, ht⟩, hy.1⟩, funext fun i ↦ ?_⟩
  rw [LinearMap.domRestrict_apply, Subquotient.restriction_apply, ← hz i, eq_comm,
    Submodule.Quotient.eq]
  exact ha i le_sup_right (hm i)

end QPainleve.IntegralTorus
