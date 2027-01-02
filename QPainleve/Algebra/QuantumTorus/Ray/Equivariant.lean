/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Operators
public import QPainleve.Algebra.QuantumTorus.OperatorAction
public import TauCeti.LinearAlgebra.End.Restrict
import QPainleve.Algebra.Module.Filtration.Shift
import QPainleve.Algebra.QuantumTorus.Oriented.Invariant
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Group.Action.Pow

/-! # Equivariant families of submodules along a ray -/

public section

open scoped Pointwise
open Module Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R A M : Type*} [CommSemiring R] {q : Rˣ}
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M]
    [IsScalarTower R A M] (a : OrientedTorus o h q →ₐ[R] A) {v : N}
    {m : Dual ℤ N} (hm : m v = 1)

/-- Translation of an arbitrary integer-indexed family by the degree on a ray. -/
def IsRayEquivariant (v : N) (P : ℤ → Submodule R M) : Prop :=
  ∀ (n : Dual ℤ N) i, a (of (ofAdd n)) • P i = P (i + n v)

theorem isRayEquivariant_def (v : N) (P : ℤ → Submodule R M) :
    IsRayEquivariant a v P ↔ ∀ (n : Dual ℤ N) i, a (of (ofAdd n)) • P i = P (i + n v) := by
  rfl

/-- A character vanishing on the ray preserves every step. -/
theorem IsRayEquivariant.le_comap_of_apply_eq_zero
    {α : OrientedTorus o h q →ₐ[R] Module.End R M}
    {w : N} {P : ℤ → Submodule R M} (hP : IsRayEquivariant α w P)
    {m : Dual ℤ N} (hm : m w = 0) (n : ℤ) :
    P n ≤ (P n).comap (α (of (ofAdd m))) := by
  apply Submodule.map_le_iff_le_comap.mp
  have he := (isRayEquivariant_def _ _ _).mp hP m n
  rw [hm, add_zero] at he
  exact he.le

section

variable {a} {P : ℤ → Submodule R M} (hp : IsRayEquivariant a v P)

include hp

/-- A monomial reflects membership in the step it translates. -/
theorem IsRayEquivariant.smul_mem_iff (m : Dual ℤ N) (n : ℤ) (x : M) :
    a (of (ofAdd m)) • x ∈ P (n + m v) ↔ x ∈ P n := by
  rw [← (isRayEquivariant_def _ _ _).mp hp m n]
  rw [← SetLike.mem_coe, Submodule.coe_pointwise_smul, ← SetLike.mem_coe (p := P n)]
  have hu := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).map a
  exact Function.Injective.mem_set_image (hu.isSMulRegular M)

/-- Every monomial preserves the intersection of a row. -/
theorem IsRayEquivariant.smul_mem_iInf (m : Dual ℤ N) {x : M} (hx : x ∈ ⨅ n, P n) :
    a (of (ofAdd m)) • x ∈ ⨅ n, P n := by
  refine (Submodule.mem_iInf _).mpr fun n ↦ ?_
  simpa only [sub_add_cancel] using (hp.smul_mem_iff m (n - m v) x).mpr
    ((Submodule.mem_iInf _).mp hx _)

variable (hu : IsPrimitive v)

include hu

/-- Translating two equivariant rows by the same degree preserves and
reflects inclusion between their steps. -/
theorem IsRayEquivariant.le_iff_add_of_equivariant {Q : ℤ → Submodule R M}
    (hq : IsRayEquivariant a v Q) (k l n : ℤ) :
    P k ≤ Q l ↔ P (k + n) ≤ Q (l + n) := by
  obtain ⟨m, hm⟩ := isPrimitive_def.mp hu
  have hv : (n • m) v = n := by simp [hm]
  have hi := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd (n • m))).map a
  rw [← hv, ← (isRayEquivariant_def _ _ _).mp hp (n • m) k,
    ← (isRayEquivariant_def _ _ _).mp hq (n • m) l]
  exact (Submodule.pointwise_smul_le_pointwise_smul_iff (g := hi.unit)).symm

/-- Two equivariant rows along a primitive ray coincide if they agree at
one index. The test index need not be zero. -/
theorem IsRayEquivariant.eq_of_apply_eq {Q : ℤ → Submodule R M}
    (hq : IsRayEquivariant a v Q) {k : ℤ} (he : P k = Q k) : P = Q := by
  funext n
  apply le_antisymm
  · simpa only [add_sub_cancel] using (hp.le_iff_add_of_equivariant hu hq k k (n - k)).mp he.le
  · simpa only [add_sub_cancel] using (hq.le_iff_add_of_equivariant hu hp k k (n - k)).mp he.ge

variable (ha : Antitone P)

include ha

/-- The order on steps is the reverse integer order unless the initial
grade vanishes, in which case every step is equal. -/
theorem IsRayEquivariant.le_iff (k l : ℤ) : P k ≤ P l ↔ (P 0 ≠ P 1 → l ≤ k) := by
  have hs (n : ℤ) : P 0 ≤ P 1 ↔ P n ≤ P (n + 1) := by
    rw [add_comm n 1]
    simpa only [zero_add] using hp.le_iff_add_of_equivariant hu hp 0 1 n
  constructor
  · intro h hne
    by_contra! hlt
    exact hne (le_antisymm ((hs k).mpr (h.trans (ha (by omega)))) (ha zero_le_one))
  · intro h
    by_cases hle : l ≤ k
    · exact ha hle
    have heq : P 0 = P 1 := by by_contra hn; exact hle (h hn)
    exact monotone_int_of_le_succ (f := P) (fun n ↦ (hs n).mp heq.le) (le_of_not_ge hle)

/-- Strict decrease is detected on the first pair of steps. -/
theorem IsRayEquivariant.strictAnti_iff : StrictAnti P ↔ P 0 ≠ P 1 := by
  refine ⟨fun h ↦ (h zero_lt_one).ne', fun hn i j hij ↦ ?_⟩
  exact lt_of_le_not_ge (ha hij.le) fun h ↦ hij.not_ge ((hp.le_iff hu ha i j).mp h hn)

end

section

open Submodule

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {F : ι → ℤ → Submodule R M} {S : Submodule R M}
    (heq : ∀ i, IsRayEquivariant a (v i) (F i))
    (hs : ∀ l, S ∈ (a l).invtSubmodule)

/-- Restricting the action to an invariant submodule preserves equivariance
of the induced ray filtration. -/
theorem IsRayEquivariant.comap_subtype {w : N} {P : ℤ → Submodule R M}
    (hp : IsRayEquivariant a w P) (hs : ∀ l, S ∈ (a l).invtSubmodule) :
    IsRayEquivariant (a.restrictEnd S hs) w (fun j ↦ (P j).comap S.subtype) := by
  rw [isRayEquivariant_def]
  intro m j
  let u := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).unit
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv R S
    (Units.map (a.restrictEnd S hs).toMonoidHom u)
  change ((P j).comap S.subtype).map e.toLinearMap = _
  ext y
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [mem_map_equiv, LinearEquiv.symm_apply_apply]
  change z.val ∈ P j ↔ ((a.restrictEnd S hs u z).val ∈ P (j + m w))
  erw [a.coe_restrictEnd_apply S hs]
  exact (hp.smul_mem_iff m j z.val).symm

include heq in
/-- Each character acts by a simultaneous shift preserving every torus
submodule. Invariance under the inverse uses the full torus action. -/
theorem exists_ray_shift (m : Dual ℤ N) :
    ∃ T : M ≃ₗ[R] M, (∀ i n, (F i n).map T.toLinearMap = F i (n + m (v i))) ∧
      ∀ S : Submodule R M, (∀ l, S ∈ (a l).invtSubmodule) → S.map T.toLinearMap = S := by
  let u := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd m)).unit
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv R M (Units.map a.toMonoidHom u)
  refine ⟨e, fun i n ↦ (isRayEquivariant_def _ _ _).mp (heq i) m n, fun S hs ↦ ?_⟩
  exact map_character_eq_of_forall_mem_invtSubmodule hs m

include heq hs in
/-- Monomials restrict to simultaneous shifts on the induced filtrations of
every invariant submodule, including the zero and full submodules. -/
theorem exists_ray_shift_on_submodule
    (m : Dual ℤ N) :
    ∃ T : S ≃ₗ[R] S, ∀ i n, ((F i n).comap S.subtype).map T.toLinearMap =
      (F i (n + m (v i))).comap S.subtype := by
  obtain ⟨e, ht, hS⟩ := exists_ray_shift heq m
  exact ⟨e.ofSubmodules S S (hS S hs), fun i n ↦
    e.map_comap_subtype_ofSubmodules (hS S hs) (ht i n)⟩

end

local notation "p" => rayOperatorEquiv o h q hm a
local notation "β" => o.intersectionForm v

/-- Submodules see the two exponents, but not the scalar factor of the twist. -/
theorem of_smul_eq_ordered (n : Dual ℤ N) (L : Submodule R M) :
    a (of (ofAdd n)) • L = (p).X ^ n v • (p).F ^ n (o.transverse h m) • L := by
  rw [apply_of_eq_ordered o h q hm, Algebra.smul_def, mul_smul]
  conv_rhs => rw [← mul_smul]
  exact Submodule.units_map_algebraMap_smul (A := A)
    (q ^ weight (n v, n (o.transverse h m))) (((p).X ^ n v * (p).F ^ n (o.transverse h m)) • L)

/-- In coordinates adapted to `v`, the first operator shifts any equivariant
row by the degree of the first character at that row's ray. -/
theorem IsRayEquivariant.X_smul {u : N} {P : ℤ → Submodule R M} (hp : IsRayEquivariant a u P)
    (i : ℤ) : (p).X • P i = P (i + m u) := by
  simpa only [of_smul_eq_ordered a hm, hm, o.apply_transverse, zpow_one, zpow_zero,
    one_smul] using hp m i

/-- The second operator shifts any equivariant row by the degree of the
boundary character `intersectionForm v` at that row's ray. -/
theorem IsRayEquivariant.F_smul {u : N} {P : ℤ → Submodule R M} (hp : IsRayEquivariant a u P)
    (i : ℤ) : (p).F • P i = P (i + β u) := by
  simpa only [of_smul_eq_ordered a hm, o.intersectionForm_self,
    o.intersectionForm_transverse, hm, zpow_one, zpow_zero, one_smul] using hp β i

/-- Pulling back an equivariant row along the first operator lowers the index
by the degree of the first character at that row's ray. -/
theorem IsRayEquivariant.comap_X {α : OrientedTorus o h q →ₐ[R] Module.End R M}
    {u : N} {P : ℤ → Submodule R M} (hp : IsRayEquivariant α u P) (i : ℤ) :
    (P i).comap (rayOperatorEquiv o h q hm α).X.val = P (i - m u) :=
  Submodule.comap_of_map_eq_shift
    ((rayOperatorEquiv o h q hm α).X.isUnit.isSMulRegular M)
    (fun n ↦ by rw [← hp.X_smul α hm n, Units.smul_def, Submodule.pointwise_smul_def]; rfl) i

/-- Pulling back an equivariant row along the second operator lowers the index
by the degree of the boundary character `intersectionForm v` at that row's ray. -/
theorem IsRayEquivariant.comap_F {α : OrientedTorus o h q →ₐ[R] Module.End R M}
    {u : N} {P : ℤ → Submodule R M} (hp : IsRayEquivariant α u P) (i : ℤ) :
    (P i).comap (rayOperatorEquiv o h q hm α).F.val = P (i - β u) :=
  Submodule.comap_of_map_eq_shift
    ((rayOperatorEquiv o h q hm α).F.isUnit.isSMulRegular M)
    (fun n ↦ by rw [← hp.F_smul α hm n, Units.smul_def, Submodule.pointwise_smul_def]; rfl) i

/-- In coordinates adapted to `v`, the ray of an arbitrary vector `u`
is tested by two translations, of degrees `m u` and `β u`. -/
theorem isRayEquivariant_iff_forall_smul (u : N) (P : ℤ → Submodule R M) :
    IsRayEquivariant a u P ↔
      (∀ i, (p).X • P i = P (i + m u)) ∧ ∀ i, (p).F • P i = P (i + β u) := by
  refine ⟨fun hp ↦ ⟨hp.X_smul a hm, hp.F_smul a hm⟩, ?_⟩
  rintro ⟨hx, hf⟩ n i
  have hn := LinearMap.congr_fun (o.dual_decomposition h hm n) u
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply] at hn
  rw [of_smul_eq_ordered a hm, zpow_smul_eq_add_zsmul hf, zpow_smul_eq_add_zsmul hx,
    hn, add_assoc, add_comm (_ • β u)]

/-- The conditions on all monomials reduce to the shift and one stabilizer. -/
theorem isRayEquivariant_iff (P : ℤ → Submodule R M) :
    IsRayEquivariant a v P ↔
      (∀ i, (p).X • P i = P (i + 1)) ∧ ∀ i, (p).F • P i = P i := by
  simpa only [hm, o.intersectionForm_self, add_zero] using
    isRayEquivariant_iff_forall_smul a hm v P

theorem IsRayEquivariant.eq_zpow_smul {P : ℤ → Submodule R M} (hp : IsRayEquivariant a v P)
    (i : ℤ) : P i = (p).X ^ i • P 0 := by
  simpa using (zpow_smul_eq_add_zsmul ((isRayEquivariant_iff a hm _).mp hp).1 i 0).symm

/-- Evaluation at zero and translation give mutually inverse order
isomorphisms. No decreasingness or separatedness is imposed. -/
noncomputable def rayOrderIso :
    {L : Submodule R M // a (of (ofAdd β)) • L = L} ≃o
      {P : ℤ → Submodule R M // IsRayEquivariant a v P} where
  toFun L := ⟨fun i ↦ (p).X ^ i • L.val, (isRayEquivariant_iff a hm _).mpr (by
    have hl : (p).F • L.val = L.val := by
      change ((p).F : A) • L.val = _
      rw [rayOperatorEquiv_F, L.property]
    exact ⟨fun i ↦ by rw [add_comm i, zpow_add, zpow_one, mul_smul],
      fun i ↦ by simpa [hl] using (p).zpow_smul_comm 1 i L.val⟩)⟩
  invFun P := ⟨P.val 0, by simpa using P.property β 0⟩
  left_inv L := Subtype.ext (by simp)
  right_inv P := Subtype.ext (funext fun i ↦ (P.property.eq_zpow_smul a hm i).symm)
  map_rel_iff' := by
    intro L K
    change (∀ i : ℤ, (p).X ^ i • L.val ≤ (p).X ^ i • K.val) ↔ L.val ≤ K.val
    exact ⟨fun h ↦ by simpa using h 0, fun h i ↦
      (Submodule.pointwise_smul_le_pointwise_smul_iff (g := (p).X ^ i)).mpr h⟩

@[simp] theorem rayOrderIso_apply
    (L : {L : Submodule R M // a (of (ofAdd β)) • L = L}) (i : ℤ) :
    (rayOrderIso a hm L).val i = (p).X ^ i • L.val := by rfl

@[simp] theorem rayOrderIso_symm_apply
    (P : {P : ℤ → Submodule R M // IsRayEquivariant a v P}) :
    ((rayOrderIso a hm).symm P).val = P.val 0 := by rfl

/-- Decreasingness can be checked on the first inclusion. -/
theorem antitone_rayOrderIso_iff (L : {L : Submodule R M // a (of (ofAdd β)) • L = L}) :
    Antitone (rayOrderIso a hm L).val ↔ (p).X • L.val ≤ L.val := by
  constructor
  · intro h
    simpa using h (zero_le_one : (0 : ℤ) ≤ 1)
  · intro h
    apply antitone_int_of_succ_le
    intro i
    rw [rayOrderIso_apply, rayOrderIso_apply, zpow_add, zpow_one, mul_smul]
    exact (Submodule.pointwise_smul_le_pointwise_smul_iff (g := (p).X ^ i)).mpr h

/-- Any monomial of degree i computes the i-th step. -/
theorem rayOrderIso_apply_degree (L : {L : Submodule R M // a (of (ofAdd β)) • L = L})
    (n : Dual ℤ N) :
    (rayOrderIso a hm L).val (n v) = a (of (ofAdd n)) • L.val := by
  simpa only [zero_add, rayOrderIso_apply, zpow_zero, one_smul] using
    ((rayOrderIso a hm L).property n 0).symm

/-- The order isomorphism itself does not depend on the choice of m. -/
theorem rayOrderIso_eq {m' : Dual ℤ N} (hm' : m' v = 1) :
    rayOrderIso (M := M) a hm = rayOrderIso a hm' := by
  apply OrderIso.symm_bijective.injective
  apply DFunLike.ext
  intro P
  apply Subtype.ext
  rw [rayOrderIso_symm_apply, rayOrderIso_symm_apply]

/-- Every unit multiple of every degree-one monomial transports the same
submodule to the same step, also for negative powers. -/
theorem rayOrderIso_apply_of_unit (L : {L : Submodule R M // a (of (ofAdd β)) • L = L})
    {m' : Dual ℤ N} (hm' : m' v = 1) {u : Aˣ} (r : Rˣ)
    (hu : (u : A) = (r : R) • a (of (ofAdd m'))) (i : ℤ) :
    (rayOrderIso a hm L).val i = u ^ i • L.val := by
  let P := rayOrderIso a hm L
  have he (j : ℤ) : u • P.val j = P.val (j + 1) := by
    change (u : A) • P.val j = _
    rw [hu, Algebra.smul_def, mul_smul, P.property, hm']
    exact Submodule.units_map_algebraMap_smul (A := A) r (P.val (j + 1))
  simpa [P] using (zpow_smul_eq_add_zsmul he i 0).symm

end QPainleve.IntegralTorus
