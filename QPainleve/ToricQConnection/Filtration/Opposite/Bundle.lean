/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Torsion
public import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Laurent
public import QPainleve.RingTheory.Flat.Polynomial.Orbit
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intersection
import QPainleve.RingTheory.Pure.Basic
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Laurent bundles at opposite cuts of a family

Index stability excludes coordinate torsion on the geometric fibres.
When a pair of rows spans, their intersection is pure and can be
recomputed on every fibre. The geometric projectivity test therefore
applies to the induced Laurent submodule without a shift preserving it.
-/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule LaurentPolynomial

universe u

namespace QPainleve.IntegralTorus

section

variable {ι N : Type*} {R : Type u} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    {v : ι → N} {P : ι → ℤ → Submodule R M}

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "X" => Algebra.lsmul R R M (T 1 : R[T;T⁻¹])
local notation "B(" K ")" => Function.extend v
  (fun i j ↦ Submodule.baseChange K (P i j)) (fun _ ↦ ⊤)

/-- A fibrewise injection into any two-row intersection avoiding the
locally finite part of the coordinate suffices for Laurent projectivity.
The two bounds need not be complementary. -/
theorem projective_of_le_inf_extend_of_disjoint
    {L : Submodule R[T;T⁻¹] M} [FinitePresentation R[T;T⁻¹] L] [Flat R L]
    {D : Module.End R M} (hxl : ∀ y ∈ L, X y = D y)
    (hi : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Injective ((L.restrictScalars R).subtype.lTensor K))
    {u u' : N} {r s : ℤ} (hl : L.restrictScalars R ≤ F u r ⊓ F u' s)
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Disjoint (B(K) u r ⊓ B(K) u' s) (Module.End.locallyFiniteSubmodule (D.baseChange K))) :
    Projective R[T;T⁻¹] L := by
  refine (projective_iff_disjoint_locallyFiniteSubmodule (A := R[T;T⁻¹])
    (Submonoid.powers (Polynomial.X : Polynomial R)) (L.subtype.restrictScalars R)
    D ?_ hi).mpr ⟨inferInstance, ?_⟩
  · intro y
    rw [algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    exact (hxl _ y.property).symm
  · intro K _ _ _
    let G (i : ι) (n : ℤ) := (P i n).baseChange K
    have hb (z n) : (F z n).baseChange K = Function.extend v G (fun _ ↦ ⊤) z n := by
      simpa only [Function.comp_def, Pi.top_apply, baseChange_top] using!
        congrFun (Function.apply_extend
          (g := P) (fun row : ℤ → Submodule R M ↦ fun m ↦ (row m).baseChange K) v
          (fun _ ↦ ⊤) z) n
    apply (hd K).mono_left
    change (L.restrictScalars R).baseChange K ≤
      Function.extend v G (fun _ ↦ ⊤) u r ⊓ Function.extend v G (fun _ ↦ ⊤) u' s
    rw [← hb, ← hb]
    exact le_inf (baseChange_mono K (hl.trans inf_le_left))
      (baseChange_mono K (hl.trans inf_le_right))

end

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R : Type u} {M : Type*}
    {x : Dual ℤ N}

section

variable [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M}
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    (hx : Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = a (of (ofAdd x)))

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "X" => Algebra.lsmul R R M (T 1 : R[T;T⁻¹])

include he hx in
/-- The horizontal coordinate acts onto the intersection at any two
vertical bounds. An absent row contributes the whole module. -/
theorem map_lsmul_inf_opposite {z : N} (hz : x z = 0) (r s : ℤ) :
    (F z r ⊓ F (-z) s).map X = F z r ⊓ F (-z) s := by
  rw [hx]
  simpa only [hz, add_zero, sub_zero] using! smul_inf_opposite he z x r s

end

variable [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M}
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    (hx : Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = a (of (ofAdd x)))

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "X" => Algebra.lsmul R R M (T 1 : R[T;T⁻¹])

local notation "t" => o.transverse h x
local notation "H" j:arg => F t j ⊓ F (-t) (-j)

variable [Finite ι] (hv : Injective v) (ha : ∀ i, Antitone (P i)) {w : N}
    (hw : x w = 1) (hprim : ∀ i, x (v i) = 0 → IsPrimitive (v i))
    (hex : ∀ i, x (v i) ≠ 0 → ⨆ n, P i n = ⊤)
    (hs : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      IsIndexStable (fun c ↦ baseChangeAction a K c) (fun i ↦ (P i 0).baseChange K))
    (hp : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      ∃ i, x (v i) ≠ 0 ∧ ∃ n, (P i n).baseChange K ≠ ⊤)

include he hv ha hw hprim hex hs hp

/-- A finitely presented Laurent module embedded on geometric fibres
inside a shoulder is projective if it is flat over the base. -/
theorem projective_of_le_inf_opposite (j : ℤ) {L : Submodule R[T;T⁻¹] M}
    [FinitePresentation R[T;T⁻¹] L] [Flat R L]
    (hxl : ∀ y ∈ L, X y = a (of (ofAdd x)) y)
    (hi : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Injective ((L.restrictScalars R).subtype.lTensor K))
    (hl : L.restrictScalars R ≤ H j) : Projective R[T;T⁻¹] L := by
  refine projective_of_le_inf_extend_of_disjoint hxl hi hl ?_
  intro K _ _ _
  let B (i : ι) (n : ℤ) := (P i n).baseChange K
  have hB (i) : Antitone (B i) := fun _ _ h ↦ baseChange_mono K (ha i h)
  have hE (i) (hi : x (v i) ≠ 0) : ⨆ n, B i n = ⊤ := by
    unfold B
    rw [← baseChange_iSup, hex i hi, baseChange_top]
  have hd := disjoint_inf_opposite_locallyFiniteSubmodule hv hB
    (fun i ↦ (he i).baseChange a K) (hs K) hw hprim hE (hp K) j
  rwa [baseChangeAction_of] at hd

variable [Flat R M]

/-- At opposite cuts, flat principal parts and a spanning pair suffice for
the Laurent intersection to be a vector bundle once it is finitely presented. -/
theorem projective_laurent_inf_opposite (j : ℤ)
    {U V : Submodule R M} [Flat R (M ⧸ U)] [Flat R (M ⧸ V)]
    (huv : U ⊓ V = H j) (hsum : U ⊔ V = ⊤)
    [FinitePresentation R[T;T⁻¹] (laurentOfMapEq
      (map_lsmul_inf_opposite he hx (o.apply_transverse h x) j (-j)))] :
    Projective R[T;T⁻¹] (laurentOfMapEq
      (map_lsmul_inf_opposite he hx (o.apply_transverse h x) j (-j))) := by
  let L := laurentOfMapEq (map_lsmul_inf_opposite he hx (o.apply_transverse h x) j (-j))
  have hl : L.restrictScalars R = H j := restrictScalars_laurentOfMapEq _
  have hi : (L.restrictScalars R).subtype.IsPure := by
    rw [hl, ← huv]
    exact isPure_inf_of_sup_eq_top hsum
  have : Flat R L := hi.flat_of_flat
  exact projective_of_le_inf_opposite he hv ha hw hprim hex hs hp j
    (fun y _ ↦ DFunLike.congr_fun hx y) (fun K _ _ _ ↦ hi.lTensor_injective K) hl.le

/-- Refine either row at a shoulder. If the bottom still spans with the
other row, the induced flag consists of Laurent bundles, pure in the
ambient module. The stages form a modification chain along the
nonzero steps. Only the shoulder needs a finite presentation. -/
theorem exists_laurent_flag_inf_opposite (j : ℤ)
    {U V D : Submodule R M} [Flat R (M ⧸ U)] [Flat R (M ⧸ V)]
    [FinitePresentation R[T;T⁻¹] (laurentOfMapEq
      (map_lsmul_inf_opposite he hx (o.apply_transverse h x) j (-j)))]
    (huv : U ⊓ V = H j)
    {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {G : Fin (n + 1) → Submodule R M}
    (hg : IsScalarFlag X c d D U G)
    (hspan : D ⊔ V = ⊤) :
    ∃ L : Fin (n + 1) → Submodule R[T;T⁻¹] M,
      IsModificationChain (fun i ↦ if d i = 0 then ⊤ else Ideal.span {T 1 - C (c i)}) L ∧
      IsScalarFlag X c d (D ⊓ V) (H j) (fun k ↦ (L k).restrictScalars R) ∧ ∀ k,
      (L k).restrictScalars R = G k ⊓ V ∧
      Module.Finite R[T;T⁻¹] (L k) ∧ Projective R[T;T⁻¹] (L k) ∧
      (G k ⊓ V).subtype.IsPure ∧
      ∀ I : Ideal R[T;T⁻¹], (∀ i : Fin n, k ≤ i.castSucc → d i ≠ 0 →
        I ≤ Ideal.span {T 1 - C (c i)}) → IsModificationAlong I (L (Fin.last n)) (L k) := by
  have hdu : D ≤ U := (hg.mem_Icc 0).1.trans (hg.mem_Icc 0).2
  have hsum : U ⊔ V = ⊤ := top_unique (hspan.ge.trans (sup_le_sup_right hdu V))
  have hu := map_lsmul_inf_opposite he hx (o.apply_transverse h x) j (-j)
  have huv' : U ⊓ V ≤ (U ⊓ V).comap X := by
    rw [huv]
    exact map_le_iff_le_comap.mp hu.le
  have hcov : U ≤ D ⊔ U ⊓ V := by
    rw [inf_comm U, ← sup_inf_assoc_of_le V hdu, hspan, top_inf_eq]
  have H' := hg.inf huv' hcov
  simp only [← inf_assoc, inf_eq_left.mpr hdu, inf_idem] at H'
  have heq : (fun i ↦ G i ⊓ U ⊓ V) = fun i ↦ G i ⊓ V := by
    funext i
    rw [inf_eq_left.mpr (hg.mem_Icc i).2]
  rw [heq, huv] at H'
  have := projective_laurent_inf_opposite he hx hv ha hw hprim hex hs hp j huv hsum
  refine ⟨H'.laurent hu, H'.isModificationChain_laurent hu, ?_, fun k ↦ ?_⟩
  · simpa only [IsScalarFlag.restrictScalars_laurent] using H'
  obtain ⟨hfin, hproj⟩ := H'.finite_projective_laurent hu k
  refine ⟨H'.restrictScalars_laurent hu k, hfin, hproj, ?_, ?_⟩
  · rw [← subtype_comp_inclusion _ _ (H'.mem_Icc k).2]
    have hhi : (H j).subtype.IsPure := by rw [← huv]; exact isPure_inf_of_sup_eq_top hsum
    exact hhi.comp (H'.isPure_inclusion k)
  · intro I hI
    rw [IsScalarFlag.laurent_last]
    exact H'.isModificationAlong_laurent hu k hI

end QPainleve.IntegralTorus
