/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Denominator.Laurent
public import QPainleve.Algebra.Module.LocalizedModule.Denominator
public import QPainleve.ToricQConnection.Filtration.Opposite.Torsion
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic

/-!
# Rational subspaces at the vertical cuts

The two directions require different hypotheses. Exhaustion and finite
vertical grades provide representatives spanning any rational subspace.
Stability and a proper nonvertical step give injectivity on each shoulder
and, at positive index, a nonzero generic fibre.
-/

public section

open scoped nonZeroDivisors
open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule LaurentPolynomial

namespace QPainleve.IntegralTorus

section

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [CommRing K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]

local notation "F" => Function.extend v P (fun _ ↦ ⊤)

include ha he hx

variable {u : N} (hu : x u = 0) (r s : ℤ)
    (hex : ∀ i, v i = u ∨ v i = -u → ⨆ n, P i n = ⊤)
    (hf : ∀ i n, (v i = u ∧ n < r) ∨ (v i = -u ∧ n < s) →
      Module.Finite K ((P i n).Subquotient (P i (n + 1))))

include hu hex hf

/-- A regular Laurent denominator takes a vector into any chosen pair of
vertical steps, including cuts with one or both rows absent. -/
theorem exists_smul_mem_inf_opposite (z : M) :
    ∃ t : K[T;T⁻¹]⁰, t • z ∈ F u r ⊓ F (-u) s := by
  let w : Bool → N := fun b ↦ cond b u (-u)
  let A (b : Bool) := F (w b)
  let l : Bool → ℤ := fun b ↦ cond b r s
  have hw (b) : x (w b) = 0 := by cases b <;> simp [w, hu]
  have hA (b) : Antitone (A b) ∧ (⨆ n, A b n) = ⊤ ∧
      ∀ n, n < l b → Module.Finite K ((A b n).Subquotient (A b (n + 1))) := by
    by_cases h' : ∃ i, v i = w b
    · classical
      have hi := h'.choose_spec
      rw [show A b = F (w b) from rfl, Function.extend_def, dite_eq_left h']
      refine ⟨ha h'.choose, hex h'.choose ?_, fun n hn ↦ hf h'.choose n ?_⟩
      · cases b <;> simp [hi, w]
      · cases b
        · exact Or.inr ⟨hi, hn⟩
        · exact Or.inl ⟨hi, hn⟩
    · have heq : A b = ⊤ := extend_apply' _ _ _ h'
      rw [heq]
      refine ⟨fun _ _ _ ↦ le_rfl, by simp, fun n _ ↦ ?_⟩
      have := (Subquotient.subsingleton_iff (p := (⊤ : Submodule K M)) (q := ⊤)).mpr le_rfl
      change Module.Finite K ((⊤ : Submodule K M).Subquotient ⊤)
      infer_instance
  have hd (b n) : A b n ≤ (A b n).comap (Algebra.lsmul K K M (T 1 : K[T;T⁻¹])) := by
    rw [hx, ← map_le_iff_le_comap]
    have hm := (isRayEquivariant_def _ _ _).mp (isRayEquivariant_extend he (w b)) x n
    rw [hw, add_zero] at hm
    exact hm.le
  have hi : intersectionStep A l = F u r ⊓ F (-u) s := by
    rw [intersectionStep_def, iInf_bool_eq]
    rfl
  rw [← hi]
  exact Submodule.exists_smul_mem_intersectionStep
    (fun b ↦ (hA b).1) l (fun b n _ ↦ hd b n) (fun b ↦ (hA b).2.1) (fun b ↦ (hA b).2.2) z

section

variable {L : Type*} [Semiring L] [Algebra K[T;T⁻¹] L] [Module L W]
    [IsScalarTower K[T;T⁻¹] L W]

omit [IsLocalizedModule K[T;T⁻¹]⁰ f] in
/-- Cutting a Laurent submodule at opposite bounds preserves its span over
any scalar extension inverting the regular Laurent polynomials. -/
theorem span_image_inf_opposite_inter
    (hinv : ∀ t : K[T;T⁻¹]⁰, IsUnit (algebraMap K[T;T⁻¹] L (t : K[T;T⁻¹])))
    (U : Submodule K[T;T⁻¹] M) :
    span L (f '' (↑(F u r ⊓ F (-u) s) ∩ ↑U : Set M)) = span L (f '' U) :=
  Submodule.span_image_inter_eq K[T;T⁻¹]⁰ f L hinv U fun z _ ↦
    exists_smul_mem_inf_opposite ha he hx hu r s hex hf z

end

variable {L : Type*} [CommSemiring L] [Algebra K[T;T⁻¹] L] [Module L W]
    [IsScalarTower K[T;T⁻¹] L W]

/-- At opposite bounds the representatives of a rational subspace span it.
Missing rows impose no condition. -/
theorem span_image_inf_opposite_inter_preimage [IsLocalization K[T;T⁻¹]⁰ L]
    (V : Submodule L W) :
    span L (f '' (↑(F u r ⊓ F (-u) s) ∩ f ⁻¹' V : Set M)) = V :=
  IsLocalizedModule.span_image_inter_preimage_eq K[T;T⁻¹]⁰ f V fun z _ ↦
    exists_smul_mem_inf_opposite ha he hx hu r s hex hf z

end

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (hv : Injective v) (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]

local notation "F" => Function.extend v P (fun _ ↦ ⊤)

include hv ha he hx

variable [Finite ι] {w : N} (hw : x w = 1)
    (hs : IsIndexStable (fun c ↦ a c) (fun i ↦ P i 0))
    (hprim : ∀ i, x (v i) = 0 → IsPrimitive (v i))
    (hex : ∀ i, x (v i) ≠ 0 → ⨆ n, P i n = ⊤)
    (hp : ∃ i, x (v i) ≠ 0 ∧ ∃ n, P i n ≠ ⊤)

local notation "u" => o.transverse h x
local notation "H" j => (F u (j) ⊓ F (-u) (-(j)) : Submodule K M)

include hw hs hprim hex hp

/-- At positive index the generic fibre is nonzero. A vector witnessing
this can already be chosen in the intersection of all zero steps. -/
theorem exists_mem_iInf_map_ne_zero_of_index_pos
    (hi : 0 < (filtrationDiagonal P 0).index) :
    ∃ z ∈ ⨅ i, P i 0, f z ≠ 0 := by
  rw [filtrationDiagonal_def] at hi
  obtain ⟨z, hz, hne⟩ := exists_mem_ne_zero_of_ne_bot (iInf_ne_bot_of_index_pos hi)
  have hzF : z ∈ ⨅ y, F y 0 := by
    erw [← iInf_apply, iInf_extend_top hv P, iInf_apply]
    exact hz
  have hm : z ∈ H 0 := by
    rw [neg_zero]
    exact ⟨(mem_iInf _).mp hzF _, (mem_iInf _).mp hzF _⟩
  refine ⟨z, hz, fun heq ↦ hne ?_⟩
  exact injOn_inf_opposite hv ha he hs hx f hw hprim hex hp 0 hm (H 0).zero_mem
    (heq.trans (map_zero f).symm)

/-- The zero-rank case of the vertical comparison. A Laurent submodule
misses a shoulder exactly when it dies on rationalization. -/
theorem disjoint_inf_opposite_iff_le_ker
    (j : ℤ) (hex' : ∀ i, v i = u ∨ v i = -u → ⨆ n, P i n = ⊤)
    (hf : ∀ i n, (v i = u ∧ n < j) ∨ (v i = -u ∧ n < -j) →
      FiniteDimensional K ((P i n).Subquotient (P i (n + 1))))
    (U : Submodule K[T;T⁻¹] M) :
    Disjoint (H j) (U.restrictScalars K) ↔ U ≤ LinearMap.ker f :=
  IsLocalizedModule.disjoint_iff_le_ker K[T;T⁻¹]⁰ f U
    (injOn_inf_opposite hv ha he hs hx f hw hprim hex hp j) fun z _ ↦
      exists_smul_mem_inf_opposite ha he hx (show x u = 0 by simp) j (-j) hex' hf z

end QPainleve.IntegralTorus
