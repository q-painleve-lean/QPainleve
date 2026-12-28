/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Filtration.Jump
import TauCeti.Algebra.Module.Filtration.Unipotent
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Equivariant coefficients of an exhaustive decreasing filtration

An operator acts by a scalar on each graded piece. If the scalar at a chosen
degree differs by a unit from the earlier scalars, the projection at that degree
extends uniquely to an equivariant map on the whole module. No separatedness,
boundedness, completeness or finiteness of the pieces is needed.
-/

public noncomputable section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ℤ → Submodule R M} {f : Module.End R M} {c : ℤ → R} {m : ℤ}
  (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
  (hc : ∀ i ≤ m, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
  (hu : ∀ i < m, IsUnit (c m - c i))

include hF hex hc hu

omit hc in
/-- The selected filtration step surjects onto the coinvariants for its scalar.
Apply the filtration criterion for membership to the induced scalar operator. -/
theorem surjective_mkQ_sub_smul_comp_subtype
    (hc : ∀ i < m, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1)) :
    Function.Surjective ((LinearMap.range (f - c m • 1)).mkQ ∘ₗ (F m).subtype) := by
  let D := f - c m • 1
  let π := (LinearMap.range D).mkQ
  let P (i : ℤ) := (F i).map π
  have hp : Antitone P := fun _ _ h ↦ Submodule.map_mono (hF h)
  have he : ⨆ i, P i = ⊤ := by
    simp only [P, ← Submodule.map_iSup, hex, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)
  let a : Module.End R (M ⧸ LinearMap.range D) := c m • 1
  have ha (i : ℤ) (hi : i < m) (y) (hy : y ∈ P i) : a y - c i • y ∈ P (i + 1) := by
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨_, hc i hi x hx, ?_⟩
    have hz : π (f x - c m • x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    rw [map_sub, map_smul, sub_eq_zero] at hz
    rw [map_sub, map_smul, hz]
    rfl
  intro y
  have hy : y ∈ P m := mem_of_apply_sub_smul_mem hp he ha hu (x := y) (by simp [a])
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨⟨x, hx⟩, hxy⟩

private theorem gradedProjection_ker_le :
    LinearMap.ker ((LinearMap.range (f - c m • 1)).mkQ ∘ₗ (F m).subtype) ≤
      LinearMap.ker ((F (m + 1)).comap (F m).subtype).mkQ := by
  intro x hx
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hx)
  change f y - c m • y = x.val at hy
  have h := mem_of_apply_sub_smul_mem hF hex (fun i hi ↦ hc i hi.le) hu
    (x := y) (by rw [hy]; exact x.property)
  rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact show x.val ∈ F (m + 1) from hy ▸ hc m le_rfl y h

/-- The extension of the degree-`m` projection to an equivariant coefficient on the
whole module. It factors through the quotient by the image of `f - c m`. -/
def filtrationCoeff (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    (hc : ∀ i ≤ m, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hu : ∀ i < m, IsUnit (c m - c i)) :
    M →ₗ[R] (F m).Subquotient (F (m + 1)) :=
  (LinearMap.liftOfSurjective (surjective_mkQ_sub_smul_comp_subtype hF hex hu
    (fun i hi ↦ hc i hi.le))
    ⟨_, gradedProjection_ker_le hF hex hc hu⟩) ∘ₗ (LinearMap.range (f - c m • 1)).mkQ

@[simp] theorem filtrationCoeff_apply_coe (x : F m) :
    filtrationCoeff hF hex hc hu x.val = Submodule.Quotient.mk x :=
  LinearMap.equivOfSurjective_apply (surjective_mkQ_sub_smul_comp_subtype hF hex hu
    (fun i hi ↦ hc i hi.le))
    (gradedProjection_ker_le hF hex hc hu) (m := x)

@[simp] theorem filtrationCoeff_apply_end (x : M) :
    filtrationCoeff hF hex hc hu (f x) = c m • filtrationCoeff hF hex hc hu x := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub, filtrationCoeff, LinearMap.comp_apply]
  have hz : (LinearMap.range (f - c m • 1)).mkQ (f x - c m • x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  rw [hz, map_zero]

omit hc in
/-- Equivariant maps to any module with the chosen scalar action are determined by
their restriction to the filtration step. -/
theorem eq_of_apply_eq_smul_of_eqOn_filtration {V : Type*} [AddCommGroup V] [Module R V]
    (hc : ∀ i < m, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    {g k : M →ₗ[R] V} (hg : ∀ x, g (f x) = c m • g x) (hk : ∀ x, k (f x) = c m • k x)
    (he : ∀ x ∈ F m, g x = k x) : g = k := by
  ext x
  obtain ⟨y, hy⟩ := surjective_mkQ_sub_smul_comp_subtype hF hex hu hc
    ((LinearMap.range (f - c m • 1)).mkQ x)
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp hy
  change f z - c m • z = y.val - x at hz
  rw [show x = y.val - (f z - c m • z) by rw [hz, sub_sub_cancel]]
  simp [hg, hk, he _ y.property]

/-- On the chosen step the kernel is the next step. -/
theorem filtrationCoeff_eq_zero_iff {x : M} (hx : x ∈ F m) :
    filtrationCoeff hF hex hc hu x = 0 ↔ x ∈ F (m + 1) := by
  rw [filtrationCoeff_apply_coe hF hex hc hu ⟨x, hx⟩]
  exact Submodule.Subquotient.mk_eq_zero_iff _

/-- The graded projection admits exactly one extension with the prescribed eigenvalue. -/
theorem existsUnique_filtrationCoeff :
    ∃! p : M →ₗ[R] (F m).Subquotient (F (m + 1)),
      (∀ x : F m, p x.val = Submodule.Quotient.mk x) ∧ ∀ x, p (f x) = c m • p x := by
  refine ⟨filtrationCoeff hF hex hc hu,
    ⟨filtrationCoeff_apply_coe hF hex hc hu, filtrationCoeff_apply_end hF hex hc hu⟩, ?_⟩
  rintro p ⟨hp, he⟩
  apply eq_of_apply_eq_smul_of_eqOn_filtration hF hex hu (fun i hi ↦ hc i hi.le) he
    (filtrationCoeff_apply_end hF hex hc hu)
  exact fun x hx ↦ (hp ⟨x, hx⟩).trans (filtrationCoeff_apply_coe hF hex hc hu ⟨x, hx⟩).symm

/-- A filtered intertwiner transports the coefficient to the corresponding quotient.
The unit `r` allows for the commutation factor of a homogeneous action. -/
theorem filtrationCoeff_intertwine {V : Type*} [AddCommGroup V] [Module R V]
    {G : ℤ → Submodule R V} {g : Module.End R V} {d : ℤ → R} {n : ℤ}
    (hG : Antitone G) (hexG : ⨆ i, G i = ⊤)
    (hd : ∀ i ≤ n, ∀ x ∈ G i, g x - d i • x ∈ G (i + 1))
    (hv : ∀ i < n, IsUnit (d n - d i))
    (T : M →ₗ[R] V) (h₀ : F m ≤ (G n).comap T) (h₁ : F (m + 1) ≤ (G (n + 1)).comap T)
    (r : Rˣ) (he : d n = (r : R) * c m)
    (ht : ∀ x, g (T x) = (r : R) • T (f x)) :
    filtrationCoeff hG hexG hd hv ∘ₗ T =
      Submodule.Subquotient.map T h₀ h₁ ∘ₗ filtrationCoeff hF hex hc hu := by
  apply eq_of_apply_eq_smul_of_eqOn_filtration hF hex hu (fun i hi ↦ hc i hi.le)
  · intro x
    apply r.isUnit.smul_left_cancel.mp
    rw [LinearMap.comp_apply, ← map_smul, ← ht, filtrationCoeff_apply_end, he,
      mul_smul, LinearMap.comp_apply]
  · intro x
    simp
  · intro x hx
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      filtrationCoeff_apply_coe hF hex hc hu ⟨x, hx⟩,
      Submodule.Subquotient.map_mk]
    exact filtrationCoeff_apply_coe hG hexG hd hv ⟨T x, h₀ hx⟩

/-- Every coefficient is onto, already on its defining step. -/
theorem surjective_filtrationCoeff : Function.Surjective (filtrationCoeff hF hex hc hu) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x, filtrationCoeff_apply_coe _ _ _ _ x⟩

omit hu hc
variable {l r : ℤ} (hact : ∀ i < r, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
variable (hs : ∀ j ∈ Set.Ico l r, ∀ i < j, IsUnit (c j - c i))

/-- Within a filtration step, vanishing on a finite interval detects the upper step. -/
theorem mem_iff_forall_filtrationCoeff_eq_zero
    {x : M} (hx : x ∈ F l) :
    x ∈ F r ↔ ∀ i (hi : i ∈ Set.Ico l r),
      filtrationCoeff hF hex (fun k hk ↦ hact k (hk.trans_lt hi.2)) (hs i hi) x = 0 := by
  constructor
  · rintro iF i ⟨hli, hir⟩
    exact (filtrationCoeff_eq_zero_iff hF hex (fun k hk ↦ hact k (hk.trans_lt hir))
          (hs i ⟨hli, hir⟩) (hF hir.le iF)).mpr
      (hF (Int.add_one_le_of_lt hir) iF)
  · intro hz
    by_contra hxr
    obtain ⟨j, hlj, hjr, hj⟩ :=
      TauCeti.exists_hasFiltrationJump_of_mem_of_notMem hF hx hxr
    exact hj.notMem_add_one
      ((filtrationCoeff_eq_zero_iff hF hex (fun k hk ↦ hact k (hk.trans_lt hjr))
          (hs j ⟨hlj, hjr⟩) hj.mem).mp (hz j ⟨hlj, hjr⟩))

section

/-- On an exhaustive filtration, all lower coefficients detect membership in a step. -/
theorem mem_iff_filtrationCoeff_eq_zero {s : ℤ}
    (ha : ∀ i < s, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hu' : ∀ j < s, ∀ i < j, IsUnit (c j - c i)) (x : M) :
    x ∈ F s ↔ ∀ n (hn : n < s),
      filtrationCoeff hF hex (fun k hk ↦ ha k (hk.trans_lt hn)) (hu' n hn) x = 0 := by
  obtain ⟨l, hl⟩ := (Submodule.mem_iSup_of_directed _ hF.directed_le).mp
    (show x ∈ ⨆ n, F n by rw [hex]; trivial)
  refine ⟨fun hx n hn ↦ ?_, fun hz ↦ ?_⟩
  · exact (filtrationCoeff_eq_zero_iff _ _ _ _ (hF hn.le hx)).mpr
      (hF (Int.add_one_le_of_lt hn) hx)
  · exact (mem_iff_forall_filtrationCoeff_eq_zero hF hex
      ha (fun n hn ↦ hu' n hn.2) hl).mpr fun n hn ↦ hz n hn.2

variable (ha : ∀ n, ∀ x ∈ F n, f x - c n • x ∈ F (n + 1))
    (hu' : ∀ j, ∀ i < j, IsUnit (c j - c i))

/-- All coefficients together separate points on a separated filtration. -/
theorem ext_of_filtrationCoeff (hsep : ⨅ n, F n = ⊥) {x y : M}
    (h : ∀ n, filtrationCoeff hF hex (fun n _ ↦ ha n) (hu' n) x =
      filtrationCoeff hF hex (fun n _ ↦ ha n) (hu' n) y) : x = y := by
  rw [← sub_eq_zero, ← Submodule.mem_bot (R := R), ← hsep, Submodule.mem_iInf]
  intro s
  rw [mem_iff_filtrationCoeff_eq_zero hF hex (fun n _ ↦ ha n) (fun n _ ↦ hu' n)]
  intro n _
  rw [map_sub, h, sub_self]

/-- On a separated target, a map acts coefficientwise with shift `k` exactly when
it respects the shifted steps and intertwines the operators up to the scalar ratio. -/
theorem filtrationCoeff_intertwine_iff {V : Type*} [AddCommGroup V] [Module R V]
    {G : ℤ → Submodule R V} {g : Module.End R V} {d : ℤ → R}
    (hG : Antitone G) (hexG : ⨆ i, G i = ⊤)
    (hd : ∀ i, ∀ x ∈ G i, g x - d i • x ∈ G (i + 1))
    (hv : ∀ j, ∀ i < j, IsUnit (d j - d i))
    (hsep : ⨅ n, G n = ⊥) (T : M →ₗ[R] V) (k : ℤ) (u : Rˣ)
    (hu : ∀ s, d (s + k) = (u : R) * c s) :
    (∀ s : ℤ, ∃! b : (F s).Subquotient (F (s + 1)) →ₗ[R]
        (G (s + k)).Subquotient (G (s + k + 1)),
      filtrationCoeff hG hexG (fun n _ ↦ hd n) (hv (s + k)) ∘ₗ T =
        b ∘ₗ filtrationCoeff hF hex (fun n _ ↦ ha n) (hu' s)) ↔
      (∀ n, F n ≤ (G (n + k)).comap T) ∧ ∀ x, g (T x) = (u : R) • T (f x) := by
  let src := fun s ↦ filtrationCoeff hF hex (fun n _ ↦ ha n) (hu' s)
  let tgt := fun s ↦ filtrationCoeff hG hexG (fun n _ ↦ hd n) (hv s)
  constructor
  · intro h
    constructor
    · intro n x hx
      rw [Submodule.mem_comap, mem_iff_filtrationCoeff_eq_zero hG hexG
        (fun n _ ↦ hd n) (fun n _ ↦ hv n)]
      intro t ht
      obtain ⟨s, rfl⟩ : ∃ s, s + k = t := ⟨t - k, sub_add_cancel ..⟩
      obtain ⟨g, hg, _⟩ := h s
      rw [← LinearMap.comp_apply, hg, LinearMap.comp_apply,
        (mem_iff_filtrationCoeff_eq_zero hF hex (s := n)
          (fun n _ ↦ ha n) (fun n _ ↦ hu' n) x).mp hx s (by omega), map_zero]
    · intro x
      apply ext_of_filtrationCoeff hG hexG hd hv hsep
      intro t
      obtain ⟨s, rfl⟩ : ∃ s, s + k = t := ⟨t - k, sub_add_cancel ..⟩
      obtain ⟨g, hg, _⟩ := h s
      have he (z : M) : tgt (s + k) (T z) =
          g (src s z) := DFunLike.congr_fun hg z
      rw [filtrationCoeff_apply_end, he, map_smul, he, filtrationCoeff_apply_end,
        map_smul, hu s, ← mul_smul]
  · rintro ⟨hf, ht⟩ s
    have hm := filtrationCoeff_intertwine hF hex (fun n _ ↦ ha n) (hu' s)
      hG hexG (fun n _ ↦ hd n) (hv (s + k)) T (hf s)
      (show F (s + 1) ≤ (G (s + k + 1)).comap T by
        rw [add_right_comm s k 1]
        exact hf _) u (hu s) ht
    refine ⟨_, hm, fun g hg ↦ ?_⟩
    exact (LinearMap.cancel_right
      (surjective_filtrationCoeff hF hex (fun n _ ↦ ha n) (hu' s))).mp (hg.symm.trans hm)

end

/-- Collect the coefficients of a finite interval, retaining the lower bound on
the input. The output is a finite product, equivalently a finite direct sum. -/
def filtrationCoeffs (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    {l r : ℤ} (hact : ∀ i < r, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hs : ∀ j ∈ Set.Ico l r, ∀ i < j, IsUnit (c j - c i)) :
    F l →ₗ[R] ∀ j : Set.Ico l r, (F j).Subquotient (F (j + 1)) :=
  LinearMap.pi fun j ↦ filtrationCoeff hF hex (fun a ha ↦ hact a (ha.trans_lt j.property.2))
    (hs j j.property) ∘ₗ (F l).subtype

@[simp] theorem filtrationCoeffs_apply (x : F l) (j : Set.Ico l r) :
    filtrationCoeffs hF hex hact hs x j =
      filtrationCoeff hF hex (fun a ha ↦ hact a (ha.trans_lt j.property.2))
          (hs j j.property) x.val := by
  rfl

theorem ker_filtrationCoeffs :
    LinearMap.ker (filtrationCoeffs hF hex hact hs) = (F r).comap (F l).subtype := by
  ext x
  rw [LinearMap.mem_ker, funext_iff, Submodule.mem_comap, Submodule.subtype_apply,
    mem_iff_forall_filtrationCoeff_eq_zero hF hex hact hs x.property]
  simp [Subtype.forall]

/-- Every finite list of coefficients occurs. Lift the lowest prescribed term,
subtract all its coefficients, and continue one step higher. -/
theorem surjective_filtrationCoeffs :
    Function.Surjective (filtrationCoeffs hF hex hact hs) := by
  have aux (n : ℕ) (i : ℤ) (hli : l ≤ i) (hi : r ≤ i + n)
      (y : ∀ j : Set.Ico l r, (F j).Subquotient (F (j + 1))) :
      ∃ x ∈ F i, ∀ j : Set.Ico l r, i ≤ j.val →
        filtrationCoeff hF hex (fun a ha ↦ hact a (ha.trans_lt j.property.2))
          (hs j j.property) x = y j := by
    induction n generalizing i y with
    | zero =>
      refine ⟨0, zero_mem _, fun j hj ↦ ?_⟩
      have := j.property.2
      omega
    | succ n ih =>
      by_cases hir : i < r
      · let j : Set.Ico l r := ⟨i, hli, hir⟩
        obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (y j)
        obtain ⟨x, hx, he⟩ := ih (i + 1) (by omega) (by omega)
          (fun k ↦ y k -
            filtrationCoeff hF hex (fun a ha ↦ hact a (ha.trans_lt k.property.2))
          (hs k k.property) z.val)
        have hxi := hF (by omega : i ≤ i + 1) hx
        refine ⟨x + z.val, (F i).add_mem hxi z.property, ?_⟩
        intro k hk
        rw [map_add]
        rcases hk.eq_or_lt with h | h
        · have heq : k = j := Subtype.ext h.symm
          subst k
          rw [(filtrationCoeff_eq_zero_iff hF hex
            (fun a ha ↦ hact a (ha.trans_lt j.property.2))
          (hs j j.property) hxi).mpr hx,
            zero_add, filtrationCoeff_apply_coe, hz]
        · rw [he k (by omega), sub_add_cancel]
      · refine ⟨0, zero_mem _, fun j hj ↦ ?_⟩
        have := j.property.2
        omega
  intro y
  obtain ⟨x, hx, he⟩ := aux (r - l).toNat l le_rfl (by omega) y
  exact ⟨⟨x, hx⟩, funext fun j ↦ he j j.property.1⟩

/-- Canonical splitting of a finite filtration interval into graded pieces. -/
def filtrationIntervalEquiv (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    {l r : ℤ} (hact : ∀ i < r, ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hs : ∀ j ∈ Set.Ico l r, ∀ i < j, IsUnit (c j - c i)) :
    (F l).Subquotient (F r) ≃ₗ[R] ∀ j : Set.Ico l r, (F j).Subquotient (F (j + 1)) :=
  (Submodule.quotEquivOfEq _ _ (ker_filtrationCoeffs hF hex hact hs).symm).trans
    ((filtrationCoeffs hF hex hact hs).quotKerEquivOfSurjective
      (surjective_filtrationCoeffs hF hex hact hs))

@[simp] theorem filtrationIntervalEquiv_mk (x : F l) (j : Set.Ico l r) :
    filtrationIntervalEquiv hF hex hact hs (Submodule.Quotient.mk x) j =
      filtrationCoeff hF hex (fun a ha ↦ hact a (ha.trans_lt j.property.2))
          (hs j j.property) x.val := by
  rw [filtrationIntervalEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, filtrationCoeffs_apply]

/-- On lowering both bounds, the induced map preserves the shared coefficients
and inserts zeros at indices below the source. The bounds within each pair
need not be ordered. -/
theorem filtrationIntervalEquiv_map {l' r' : ℤ} (hl₀ : l ≤ l') (hr₀ : r ≤ r')
    (hact' : ∀ i < r', ∀ x ∈ F i, f x - c i • x ∈ F (i + 1))
    (hs' : ∀ j ∈ Set.Ico l' r', ∀ i < j, IsUnit (c j - c i))
    (x : (F l').Subquotient (F r')) (j : Set.Ico l r) :
    filtrationIntervalEquiv hF hex (fun i hi ↦ hact' i (hi.trans_le hr₀)) hs
      (Submodule.Subquotient.map LinearMap.id
        (show F l' ≤ (F l).comap LinearMap.id from hF hl₀)
        (show F r' ≤ (F r).comap LinearMap.id from hF hr₀) x) j =
      if h : l' ≤ j.val then
        filtrationIntervalEquiv hF hex hact' hs' x ⟨j.val, h, j.property.2.trans_le hr₀⟩
      else 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Subquotient.map_mk, filtrationIntervalEquiv_mk]
  split
  · rw [filtrationIntervalEquiv_mk]
    rfl
  · exact (filtrationCoeff_eq_zero_iff hF hex
      (fun i hi ↦ hact' i (hi.trans_lt (j.property.2.trans_le hr₀))) (hs j j.property)
      (hF (by omega : j.val ≤ l') y.property)).mpr (hF (by omega) y.property)

end Module.End
