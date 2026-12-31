/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Localized
public import QPainleve.RingTheory.Length.AlgebraicallyClosed
public import QPainleve.ToricQConnection.Filtration.Opposite.Index.Stability
import QPainleve.Algebra.Module.Filtration.Grade.Lattice
import QPainleve.RingTheory.Noetherian.Semilinear
import QPainleve.ToricQConnection.Filtration.Opposite.Generated
import QPainleve.ToricQConnection.Filtration.Opposite.PrincipalParts
import QPainleve.ToricQConnection.Filtration.Opposite.Sum
import TauCeti.Logic.Function.Extend
import TauCeti.RingTheory.Length

/-!
# Index at a fixed rational subspace

Write `D` for the inverse image of a rational subspace and `H` for the
intersection of the two vertical zero steps. Fixing the rational span
fixes all nonvertical principal parts, even for submodules that do not
contain the torsion of the ambient representation.

The nonvertical index on `H ⊓ D` is attained by generating from this
intersection. The two losses from that value are the finite colength
in the intersection and the defect of covering by the vertical steps.
-/

public section

open scoped nonZeroDivisors
open Module Function Submodule Multiplicative TauCeti TwistedMonoidAlgebra LaurentPolynomial

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hex : ∀ i, ⨆ j, P i j = ⊤)
    {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    {L : Type*} [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsLocalization K[T;T⁻¹]⁰ L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    {V : Submodule L W} {S : Submodule K M}
    (hs : ∀ l, S ∈ (a l).invtSubmodule) (hV : span L (f '' S) = V)

local notation "D" => Submodule.restrictScalars K
  (Submodule.comap f (Submodule.restrictScalars K[T;T⁻¹] V))

include ha he hex hx hs hV in
private theorem le_and_map_mkQ_eq_of_span_image_eq :
    S ≤ (D) ∧ ∀ i, x (v i) ≠ 0 → S.map (P i 0).mkQ = (D).map (P i 0).mkQ := by
  have hle := Set.image_subset_iff.mp (span_le.mp hV.le)
  refine ⟨hle, fun i hi ↦ ?_⟩
  let U := span K[T;T⁻¹] (S : Set M)
  have hU : U.restrictScalars K = S := by
    rw [restrictScalars_span_laurent_eq_iff, hx]
    exact (isRayEquivariant_def _ _ _).mp
      ((forall_mem_invtSubmodule_iff_isRayEquivariant_const (v i)).mp hs) x 0
  have hl : U.localized' L K[T;T⁻¹]⁰ f = V := by
    rw [localized'_eq_span, ← hV, ← hU]
    rfl
  rw [← hl, comap_localized', ← hU]
  refine (map_mkQ_saturation_eq_of_shift (ha i) (hex i) ?_ hi U 0).symm
  rw [hx]
  exact (isRayEquivariant_def _ _ _).mp (he i) x

variable (hp : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hf : ∀ i, Module.Finite K ((P i 0).Subquotient (P i 1)))
    {u : N} (hu : x u = 0)
    (hn : ∀ i, v i ≠ u → v i ≠ -u → x (v i) ≠ 0)
    [Finite ι] (hv : Injective v) {b : ι → ℤ}
    (hk : Module.Finite K (intersectionStep P b))
    (hd : ∀ l, ((V.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K ∈
      (a l).invtSubmodule)

local notation "E" => Function.extend v P (fun _ ↦ ⊤)
local notation "H" => (E u 0 ⊓ E (-u) 0)
local notation "A" => (fun i ↦ P i 0)
local notation "Q" => (fun i : {i // x (v i) ≠ 0} ↦ P (Subtype.val i) 0)
local notation "B" => comap (Submodule.subtype S) (E u 0) ⊔
  comap (Submodule.subtype S) (E (-u) 0)

omit [Free ℤ N] [Finite ι] in
include hu hn in
private theorem nonvertical_eq :
    (fun i ↦ x (v i) ≠ 0) = (fun i ↦ ¬(v i = u ∨ v i = -u)) := by
  ext i
  constructor
  · rintro hi (e | e) <;> simp [e, hu] at hi
  · intro hi
    exact hn i (fun e ↦ hi (.inl e)) (fun e ↦ hi (.inr e))

omit [Free ℤ N] [Finite ι] [IsLocalizedModule K[T;T⁻¹]⁰ f] [IsLocalization K[T;T⁻¹]⁰ L] in
private theorem inf_opposite_comap_bot_eq_bot
    (hi : Set.InjOn f (H)) : (H) ⊓ (Submodule.restrictScalars K
      (Submodule.comap f (Submodule.restrictScalars K[T;T⁻¹] (⊥ : Submodule L W)))) = ⊥ :=
  eq_bot_iff.mpr fun y hy ↦ hi hy.1 (H).zero_mem
    ((show f y = 0 from hy.2).trans (map_zero f).symm)

omit [Finite ι] in
include hp in
private theorem nonvertical_transverse {w : N} (hw : x w = 1) (i : ι)
    (hi : v i ≠ o.transverse h x) (hi' : v i ≠ -o.transverse h x) : x (v i) ≠ 0 :=
  fun h0 ↦ (o.eq_transverse_or_neg_of_apply_eq_zero h hw
    (isPrimitive_def.mpr (hp i)) h0).elim hi hi'

include ha he hex hx hp hf hv hk

section

include hu hn

include hs hV in
/-- The nonvertical diagonal has finite defects and both losses are
finite on every representative of the rational subspace. Equality
requires the full central intersection and covering by the two induced
steps. -/
theorem finite_and_diagonalIndex_eq_sub_sub_of_span_image_eq (hne : u ≠ -u) :
    let T := (H) ⊓ (D)
    let d := LinearMap.pi fun i ↦ ((Q i).comap T.subtype).mkQ
    FiniteDimensional K (LinearMap.ker d) ∧
    FiniteDimensional K ((∀ i, T ⧸ (Q i).comap T.subtype) ⧸ LinearMap.range d) ∧
    FiniteDimensional K (T ⧸ S.comap T.subtype) ∧ FiniteDimensional K (S ⧸ (B)) ∧
    diagonalIndex A S = diagonalIndex Q T - finrank K (T ⧸ S.comap T.subtype) -
      finrank K (S ⧸ (B)) ∧
    (diagonalIndex A S = diagonalIndex Q T ↔
      T ≤ S ∧ S ⊓ E u 0 ⊔ S ⊓ E (-u) 0 = S) := by
  obtain ⟨hle, heq⟩ := le_and_map_mkQ_eq_of_span_image_eq ha he hex hx f hs hV
  rw [nonvertical_eq hu hn]
  refine finite_and_diagonalIndex_eq_sub_sub_of_opposite ha he hex hp hf hu hn
    ?_ hv hk hne hs (inf_le_left.trans hle) (fun i hi hi' ↦ heq i (hn i hi hi'))
  intro i _ _
  have hxD : (D).map (a (of (ofAdd x))) = (D) := by
    rw [← hx]
    exact congrArg (Submodule.restrictScalars K)
      (Submodule.smul_eq_self_of_isUnit (N := (V.restrictScalars K[T;T⁻¹]).comap f)
        (isUnit_T 1))
  split
  · exact (End.mem_invtSubmodule_iff_map_le _).mpr hxD.le
  rw [End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro y hy
  obtain ⟨y, hy', rfl⟩ := hxD.ge hy
  rw [← mul_apply_eq_comp, ← map_mul, TwistedMonoidAlgebra.of_mul_of, ← ofAdd_add,
    neg_add_cancel, ofAdd_zero, TwistedMonoidAlgebra.of_one, map_smul,
    map_one, LinearMap.smul_apply, one_apply_eq_self]
  exact (D).smul_mem _ hy'

/-- For a Laurent submodule over an algebraically closed field the
finite-site correction is the composition length over the Laurent ring.
Here `T` is the full inverse image in the Laurent chart and the denominator
of `T.Subquotient U` is exactly the intersection of `U` with that chart.
No finiteness of the ambient Laurent module is required. -/
theorem isFiniteLength_and_diagonalIndex_eq_sub_length_of_span_image_eq
    [IsAlgClosed K] (hne : u ≠ -u) {U : Submodule K[T;T⁻¹] M}
    (hi : ∀ l, U.restrictScalars K ∈ (a l).invtSubmodule)
    (hU : span L (f '' U) = V) :
    let T := span K[T;T⁻¹] (SetLike.coe (H) : Set M) ⊓ (V.restrictScalars K[T;T⁻¹]).comap f
    let S := U.restrictScalars K
    IsFiniteLength K[T;T⁻¹] (T.Subquotient U) ∧
    diagonalIndex A S = diagonalIndex Q (T.restrictScalars K) -
      (Module.length K[T;T⁻¹] (T.Subquotient U)).toNat -
      finrank K (S ⧸ (comap S.subtype (E u 0) ⊔ comap S.subtype (E (-u) 0))) := by
  intro T S
  have heq : T.restrictScalars K = (H) ⊓ (D) := by
    dsimp only [T]
    rw [restrictScalars_inf, restrictScalars_span_inf_opposite he hx hu]
  obtain ⟨_, _, hl, _, hi', _⟩ :=
    finite_and_diagonalIndex_eq_sub_sub_of_span_image_eq ha he hex hx f hi hU hp hf
      hu hn hv hk hne
  rw [← heq] at hl hi'
  have : Module.Finite K (T.Subquotient U) := hl
  refine ⟨TauCeti.isFiniteLength_of_tower K (Module.length_ne_top_iff.mp
    Module.length_ne_top), ?_⟩
  rw [Module.length_eq_finrank_of_isAlgClosed K, ENat.toNat_natCast]
  exact hi'

include hs in
/-- In rank zero, injectivity on the central intersection rules out the
finite-site loss. The induced vertical steps can still fail to cover. -/
theorem diagonalIndex_eq_neg_finrank_of_span_image_eq_bot (hne : u ≠ -u)
    (hinj : Set.InjOn f (H)) (hzero : span L (f '' S) = ⊥) :
    diagonalIndex A S = -(finrank K (S ⧸ (B)) : ℤ) := by
  obtain ⟨_, _, _, _, hi, _⟩ :=
    finite_and_diagonalIndex_eq_sub_sub_of_span_image_eq ha he hex hx f hs hzero hp hf
      hu hn hv hk hne
  rw [inf_opposite_comap_bot_eq_bot f (L := L) hinj, diagonalIndex_bot,
    finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero, zero_sub] at hi
  exact hi

local notation "J" => ⨆ j : ℤ, (E u j ⊓ E (-u) (-j)) ⊓ (D)

variable {m : Dual ℤ N} (hm : m u = 1)

include hm hd in
/-- At fixed rational span the nonvertical index is the maximum of
the full index. The submodule generated by the translates of the
central intersection is the least maximizer. If the inverse image
itself has adjacent covering, every proper representative has a
strictly positive finite-site loss. -/
theorem isGreatest_diagonalIndex_and_isLeast_of_span_image_eq :
    let U := {S : Submodule K M | (∀ l, S ∈ (a l).invtSubmodule) ∧ span L (f '' S) = V}
    IsGreatest (diagonalIndex A '' U) (diagonalIndex Q ((H) ⊓ (D))) ∧
      IsLeast {S ∈ U | diagonalIndex A S = diagonalIndex Q ((H) ⊓ (D))} (J) ∧
      ((E u 1 ⊓ (D)) ⊔ (E (-u) 0 ⊓ (D)) = (D) →
        ∀ S ∈ U, S ≠ (D) → 0 < finrank K (((H) ⊓ (D)).Subquotient S) ∧
          diagonalIndex A S < diagonalIndex A (D)) := by
  intro U
  rw [nonvertical_eq hu hn]
  obtain ⟨hmax, hmin, hstrict⟩ :=
    isGreatest_diagonalIndex_and_isLeast_iSup_inf_opposite ha he hex hp hf hu hn hd hm hv hk
  have hsub {S} (hS : S ∈ U) : S ≤ (D) ∧ (∀ l, S ∈ (a l).invtSubmodule) ∧
      ∀ i, v i ≠ u → v i ≠ -u → S.map (P i 0).mkQ = (D).map (P i 0).mkQ := by
    obtain ⟨hle, heq⟩ := le_and_map_mkQ_eq_of_span_image_eq ha he hex hx f hS.1 hS.2
    exact ⟨hle, hS.1, fun i hi hi' ↦ heq i (hn i hi hi')⟩
  have hj : (J) ∈ U := by
    refine ⟨hmin.1.1.2.1, (isLeast_iSup_inf_opposite_with_span_image_eq ha he hx f hu
      (fun i _ ↦ hex i) ?_ V hd hm).1.2.1⟩
    intro i n _ _
    obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts (F := P i)
      (fun m ↦ (exists_ray_shift he m).imp fun _ h ↦ h.1 i) (hp i) n
    exact (hf i).equiv e
  refine ⟨⟨⟨_, hj, hmin.1.2⟩, ?_⟩, ⟨⟨hj, hmin.1.2⟩, ?_⟩,
    fun hc S hS hne ↦ ⟨?_, hstrict hc S (hsub hS) hne⟩⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact hmax.2 ⟨S, hsub hS, rfl⟩
  · rintro S ⟨hS, heq⟩
    exact hmin.2 ⟨hsub hS, heq⟩
  · have hJ : (J) = (D) := by
      by_contra hne'
      have hlt := hstrict hc _ hmin.1.1 hne'
      rw [hmin.1.2] at hlt
      exact hlt.not_ge (hmax.2 ⟨_, ⟨le_rfl, hd, fun _ _ _ ↦ rfl⟩, rfl⟩)
    have hne' : u ≠ -u := fun e ↦ by simpa [hm] using congrArg m e
    have := (finite_and_diagonalIndex_eq_sub_sub_of_span_image_eq ha he hex hx f hS.1 hS.2
      hp hf hu hn hv hk hne').2.2.1
    rw [finrank_pos_iff, ← not_subsingleton_iff_nontrivial, Subquotient.subsingleton_iff]
    intro hle
    apply hne
    refine le_antisymm (hsub hS).1 (hJ.ge.trans ?_)
    exact (isLeast_iSup_inf_opposite (isRayEquivariant_extend he u)
      (isRayEquivariant_extend he (-u)) hd hm).2 ⟨hS.1, hle⟩

end

variable {w : N} (hw : x w = 1) {σ : L →+* L} {G : W →ₛₗ[σ] W}
    (hg : Semiconj f (a (of (ofAdd (o.intersectionForm w)))) G)

local notation "z" => o.transverse h x
local notation "C" => (E z 0 ⊓ E (-z) 0)
local notation "R" V:arg => Submodule.restrictScalars K
  (Submodule.comap f (Submodule.restrictScalars K[T;T⁻¹] V))

include hw hg

/-- At ambient index at most one, with adjacent covering, test the
nonvertical index on the inverse images of proper invariant
rational subspaces. This includes the zero subspace, even when the
whole representation has torsion. -/
theorem isIndexStable_iff_forall_comap_eq_diagonalIndex_nonpos
    (hc : E z 1 ⊔ E (-z) 0 = ⊤) (hi : diagonalIndex A ⊤ ≤ 1) :
    IsIndexStable (fun l ↦ a l) A ↔
      ∀ V : Submodule L W, V.comap G = V → V ≠ ⊤ →
        diagonalIndex Q ((C) ⊓ (R V)) ≤ 0 := by
  have hn' := nonvertical_transverse (o := o) (h := h) hp hw
  have hm' : o.intersectionForm w z = 1 := by simp [hw]
  let d : Submodule L W → Submodule K M := fun V ↦ R V
  have hd' {V : Submodule L W} (hV : V.comap G = V) :
      ∀ l, d V ∈ (a l).invtSubmodule :=
    (forall_mem_invtSubmodule_comap_iff hw (r := genericUnit K) (by rwa [genericUnit_val])
      K[T;T⁻¹]⁰ f hg V).mpr hV
  have ht (V : Submodule L W) : d V = ⊤ ↔ V = ⊤ := by
    have hj : Injective d := (restrictScalars_injective K K[T;T⁻¹] M).comp
      (localized'gi L K[T;T⁻¹]⁰ f).u_injective
    simpa [d] using hj.eq_iff (a := V) (b := ⊤)
  let U := d '' {V | V.comap G = V}
  refine (isIndexStable_iff_diagonalIndex_inf_opposite_nonpos ha he hex hp hf
    (show x z = 0 by simp) hn' hm' hv hk U ?_ (fun _ ↦ ⟨hc, hi⟩)).trans ?_
  · intro S _ _ hs _
    let V := span L (f '' S)
    have hV : V.comap G = V := by
      rcases subsingleton_or_nontrivial W with hW | hW
      · exact Subsingleton.elim _ _
      obtain ⟨hb, hσ⟩ := bijective_and_surjective_of_semiconj_boundary hw hx f hg
      have : RingHomSurjective σ := ⟨hσ hW⟩
      have him : a (of (ofAdd (o.intersectionForm w))) '' (S : Set M) = S :=
        congrArg SetLike.coe ((isRayEquivariant_def _ _ _).mp
          ((forall_mem_invtSubmodule_iff_isRayEquivariant_const w).mp hs)
          (o.intersectionForm w) 0)
      have hmap : V.map G = V := by
        dsimp only [V]
        rw [map_span, Set.image_image, ← funext hg,
          ← Set.image_image f (a (of (ofAdd (o.intersectionForm w)))), him]
      exact (congrArg (Submodule.comap G) hmap.symm).trans (comap_map_eq_of_injective hb.1 V)
    obtain ⟨hle, heq⟩ := le_and_map_mkQ_eq_of_span_image_eq ha he hex hx f hs
      (show span L (f '' S) = V from rfl)
    exact ⟨d V, ⟨V, hV, rfl⟩, hle, hd' hV, fun i h₁ h₂ ↦ heq i (hn' i h₁ h₂)⟩
  rw [nonvertical_eq (show x z = 0 by simp) hn']
  constructor
  · intro h V hV htop
    by_cases hzero : (C) ⊓ (R V) = ⊥
    · rw [hzero, diagonalIndex_bot]
    exact h _ ⟨V, hV, rfl⟩ (mt (ht V).mp htop) (hd' hV) hzero
  · rintro h _ ⟨V, hV, rfl⟩ htop _ _
    exact h V hV (mt (ht V).mpr htop)

/-- The stable index-one condition is equivalent to adjacent covering,
injectivity of rationalization on the central intersection, nonvertical
index one there, and nonpositive nonvertical index at every intermediate
invariant subspace. One proper nonvertical step suffices to deduce
injectivity in the forward direction. -/
theorem isIndexStable_and_diagonalIndex_eq_one_iff_forall_comap_eq
    (hr : ∃ i, x (v i) ≠ 0 ∧ ∃ n, P i n ≠ ⊤) :
    IsIndexStable (fun l ↦ a l) A ∧ diagonalIndex A ⊤ = 1 ↔
      E z 1 ⊔ E (-z) 0 = ⊤ ∧ Set.InjOn f (C) ∧ diagonalIndex Q (C) = 1 ∧
        ∀ V : Submodule L W, V.comap G = V → V ≠ ⊥ → V ≠ ⊤ →
          diagonalIndex Q ((C) ⊓ (R V)) ≤ 0 := by
  have heq (hc : E z 1 ⊔ E (-z) 0 = ⊤) : diagonalIndex A ⊤ = diagonalIndex Q (C) := by
    have hn' := nonvertical_transverse (o := o) (h := h) hp hw
    have hne : z ≠ -z := by
      intro heq
      have hh := congrArg (o.intersectionForm w) heq
      simp [hw] at hh
    have ht (l) : (⊤ : Submodule K M) ∈ (a l).invtSubmodule :=
      (End.mem_invtSubmodule_iff_map_le _).mpr le_top
    have h₀ : E z 0 ⊔ E (-z) 0 = ⊤ := by
      have hm : Antitone (E z) :=
        Function.extend_mem v (u := P) (v := fun _ ↦ ⊤) (S := fun _ ↦ {p | Antitone p})
          ha (fun _ ↦ show Antitone (⊤ : ℤ → Submodule K M) from fun _ _ _ ↦ le_rfl) z
      exact top_unique (hc.ge.trans (sup_le_sup_right (hm zero_le_one) _))
    rw [nonvertical_eq (show x z = 0 by simp) hn']
    simpa using (finite_and_diagonalIndex_eq_sub_sub_of_opposite ha he hex hp hf
      (show x z = 0 by simp) hn' (fun _ _ _ ↦ ht _) hv hk hne ht le_top
      (fun _ _ _ ↦ rfl)).2.2.2.2.2.mpr ⟨le_top, by simpa using h₀⟩
  have ht := isIndexStable_iff_forall_comap_eq_diagonalIndex_nonpos ha he hex hx f hp hf
    hv hk hw hg
  constructor
  · rintro ⟨hs, hi⟩
    have := finite_cokernel_filtrationDiagonal_of_rayEquivariant he ha hex hf hv hp 0
    have hi' : 0 < (filtrationDiagonal P 0).index := by
      rw [filtrationDiagonal_def]
      exact zero_lt_one.trans_eq (hi.symm.trans (diagonalIndex_top A))
    have hc := sup_opposite_eq_top hv ha he hs hi' z (r := 1) (s := 0) (by decide)
    refine ⟨hc, ?_, (heq hc).symm.trans hi, fun V hV _ ↦ (ht hc hi.le).mp hs V hV⟩
    simpa only [neg_zero, coe_inf] using injOn_inf_opposite hv ha he hs hx f hw
      (fun i _ ↦ isPrimitive_def.mpr (hp i)) (fun i _ ↦ hex i) hr 0
  · rintro ⟨hc, hinj, hi, hproper⟩
    have hi' := (heq hc).trans hi
    refine ⟨(ht hc hi'.le).mpr ?_, hi'⟩
    intro V hV htop
    by_cases hz : V = ⊥
    · subst V
      rw [inf_opposite_comap_bot_eq_bot f (L := L) hinj, diagonalIndex_bot]
    exact hproper V hV hz htop

omit ha he hex hp hf hv hk in
private theorem mapsTo_iff_comap_eq_self [IsNoetherian L W]
    (V : Submodule L W) : Set.MapsTo G V V ↔ V.comap G = V :=
  ⟨comap_eq_self_of_mapsTo (bijective_and_surjective_of_semiconj_boundary hw hx f hg).1.2,
    fun h ↦ show V ≤ V.comap G from h.ge⟩

/-- At ambient index at most one, with adjacent covering, test the
nonvertical index on the inverse images of proper forward invariant
rational subspaces. This includes the zero subspace, even when the
whole representation has torsion. -/
theorem isIndexStable_iff_forall_mapsTo_diagonalIndex_nonpos [IsNoetherian L W]
    (hc : E z 1 ⊔ E (-z) 0 = ⊤) (hi : diagonalIndex A ⊤ ≤ 1) :
    IsIndexStable (fun l ↦ a l) A ↔
      ∀ V : Submodule L W, Set.MapsTo G V V → V ≠ ⊤ →
        diagonalIndex Q ((C) ⊓ (R V)) ≤ 0 := by
  rw [isIndexStable_iff_forall_comap_eq_diagonalIndex_nonpos ha he hex hx f hp hf hv hk hw hg hc hi]
  simp only [mapsTo_iff_comap_eq_self hx f hw hg]

/-- On a Noetherian rational module the index-one criterion may be
tested on forward invariant intermediate subspaces. -/
theorem isIndexStable_and_diagonalIndex_eq_one_iff [IsNoetherian L W]
    (hr : ∃ i, x (v i) ≠ 0 ∧ ∃ n, P i n ≠ ⊤) :
    IsIndexStable (fun l ↦ a l) A ∧ diagonalIndex A ⊤ = 1 ↔
      E z 1 ⊔ E (-z) 0 = ⊤ ∧ Set.InjOn f (C) ∧ diagonalIndex Q (C) = 1 ∧
        ∀ V : Submodule L W, Set.MapsTo G V V → V ≠ ⊥ → V ≠ ⊤ →
          diagonalIndex Q ((C) ⊓ (R V)) ≤ 0 := by
  rw [isIndexStable_and_diagonalIndex_eq_one_iff_forall_comap_eq ha he hex hx f hp hf
    hv hk hw hg hr]
  simp only [mapsTo_iff_comap_eq_self hx f hw hg]

end QPainleve.IntegralTorus
