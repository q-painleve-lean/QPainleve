/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
import TauCeti.Algebra.Group.Semiconj

/-!
# The twisted one-edge quiver ring

Identify the source of the edge with the pullback of its target along `σ`.
The forward arrow `X` then moves coefficients by `σ.symm`, and the return
arrow `Y` moves them by `σ`. The two backtracks act by `f` and `σ f`.

We construct the ring by letting both arrows act on the free module on
reduced paths, indexed by signed length. Evaluation at the empty path gives
the basis coordinates. Intertwining these actions with left multiplication
in any semiring satisfying the relations gives the universal property. This
works even if `f` becomes a zero divisor after specialization.
-/

public noncomputable section

open Finsupp

namespace QPainleve

variable {L : Type*} [CommRing L] (σ : L ≃+* L) (f : L)

namespace TwistedLoop

private def forward : AddMonoid.End (ℤ →₀ L) :=
  liftAddHom fun i ↦ (singleAddHom (i + 1)).comp
    ((AddMonoidHom.mulRight (if i < 0 then f else 1)).comp σ.symm.toRingHom.toAddMonoidHom)

private def backward : AddMonoid.End (ℤ →₀ L) :=
  liftAddHom fun i ↦ (singleAddHom (i - 1)).comp
    ((AddMonoidHom.mulRight (if 0 < i then σ f else 1)).comp σ.toRingHom.toAddMonoidHom)

private theorem forward_single (i : ℤ) (a : L) :
    forward σ f (single i a) = single (i + 1) (σ.symm a * if i < 0 then f else 1) := by
  erw [forward, liftAddHom_apply_single]
  rfl

private theorem backward_single (i : ℤ) (a : L) :
    backward σ f (single i a) = single (i - 1) (σ a * if 0 < i then σ f else 1) := by
  erw [backward, liftAddHom_apply_single]
  rfl

private def operators : Subring (AddMonoid.End (ℤ →₀ L)) :=
  Subring.closure (insert (forward σ f) (insert (backward σ f)
    (Set.range (Module.toAddMonoidEnd L (ℤ →₀ L)))))

end TwistedLoop

/-- The ring of a single loop with two orientations, glued by `σ` and with
backtrack `f` at the target. -/
def TwistedLoop := ↥(TwistedLoop.operators σ f)

namespace TwistedLoop

@[no_expose] instance : Ring (TwistedLoop σ f) := inferInstanceAs (Ring ↥(operators σ f))

/-- The coefficient homomorphism at the target vertex. -/
def C : L →+* TwistedLoop σ f :=
  (Module.toAddMonoidEnd L (ℤ →₀ L)).codRestrict (operators σ f) fun a ↦
    Subring.subset_closure (Or.inr (Or.inr ⟨a, rfl⟩))

instance : Module L (TwistedLoop σ f) := Module.compHom _ (C σ f)

/-- The arrow from the twisted source to the target. -/
def X : TwistedLoop σ f :=
  (⟨forward σ f, Subring.subset_closure (Or.inl rfl)⟩ : ↥(operators σ f))

/-- The arrow from the target to the twisted source. -/
def Y : TwistedLoop σ f :=
  (⟨backward σ f, Subring.subset_closure (Or.inr (Or.inl rfl))⟩ : ↥(operators σ f))

variable {σ f}

private def act : TwistedLoop σ f →+* AddMonoid.End (ℤ →₀ L) :=
  (operators σ f).subtype

private theorem act_injective : Function.Injective (act (σ := σ) (f := f)) :=
  fun _ _ h ↦ Subtype.ext h

variable (σ f)

/-- Left scalar multiplication uses the target coefficient map. -/
theorem smul_eq_C_mul (a : L) (p : TwistedLoop σ f) : a • p = C σ f a * p := rfl

instance : IsScalarTower L (TwistedLoop σ f) (TwistedLoop σ f) where
  smul_assoc a p q := mul_assoc (C σ f a) p q

/-- Moving a coefficient past the forward arrow undoes the twist. -/
@[simp] theorem X_mul_C (a : L) : X σ f * C σ f a = C σ f (σ.symm a) * X σ f := by
  apply act_injective
  apply Finsupp.addHom_ext
  intro i b
  change forward σ f (a • single i b) = σ.symm a • forward σ f (single i b)
  simp only [smul_single, smul_eq_mul, forward_single, map_mul, mul_assoc]

/-- Moving a coefficient past the return arrow applies the twist. -/
@[simp] theorem Y_mul_C (a : L) : Y σ f * C σ f a = C σ f (σ a) * Y σ f := by
  apply act_injective
  apply Finsupp.addHom_ext
  intro i b
  change backward σ f (a • single i b) = σ a • backward σ f (single i b)
  simp only [smul_single, smul_eq_mul, backward_single, map_mul, mul_assoc]

/-- The backtrack at the target acts by the given equation. -/
@[simp] theorem X_mul_Y : X σ f * Y σ f = C σ f f := by
  apply act_injective
  apply Finsupp.addHom_ext
  intro i b
  change forward σ f (backward σ f (single i b)) = f • single i b
  rw [backward_single, forward_single, smul_single, smul_eq_mul, sub_add_cancel]
  by_cases h : 0 < i
  · simp [h, show ¬i - 1 < 0 by omega, mul_comm]
  · simp [h, show i - 1 < 0 by omega, mul_comm]

/-- At the source the backtrack uses the pulled-back equation. -/
@[simp] theorem Y_mul_X : Y σ f * X σ f = C σ f (σ f) := by
  apply act_injective
  apply Finsupp.addHom_ext
  intro i b
  change backward σ f (forward σ f (single i b)) = σ f • single i b
  rw [forward_single, backward_single, smul_single, smul_eq_mul, add_sub_cancel_right]
  by_cases h : i < 0
  · simp [h, show ¬0 < i + 1 by omega, mul_comm]
  · simp [h, show 0 < i + 1 by omega, mul_comm]

variable {σ f}

/-- A twisted loop ring is generated by its vertex coefficients and both arrows. -/
@[elab_as_elim]
theorem induction_on {P : TwistedLoop σ f → Prop} (p : TwistedLoop σ f)
    (coeff : ∀ a, P (C σ f a)) (x : P (X σ f)) (y : P (Y σ f))
    (add : ∀ p q, P p → P q → P (p + q)) (mul : ∀ p q, P p → P q → P (p * q)) :
    P p := by
  have hzero : P 0 := by simpa only [map_zero] using coeff 0
  have hone : P 1 := by simpa only [map_one] using coeff 1
  have hneg (q : TwistedLoop σ f) (hq : P q) : P (-q) := by
    simpa only [map_neg, map_one, neg_one_mul] using mul _ _ (coeff (-1)) hq
  have aux (u : AddMonoid.End (ℤ →₀ L)) (hu : u ∈ operators σ f) :
      P (⟨u, hu⟩ : ↥(operators σ f)) := by
    induction hu using Subring.closure_induction with
    | mem u hu =>
      rcases hu with rfl | rfl | ⟨a, rfl⟩
      · exact x
      · exact y
      · exact coeff a
    | zero => exact hzero
    | one => exact hone
    | add _ _ _ _ hp hq => exact add _ _ hp hq
    | mul _ _ _ _ hp hq => exact mul _ _ hp hq
    | neg _ _ hp => exact hneg _ hp
  exact aux _ (show ↥(operators σ f) from p).property

/-- Homomorphisms are determined by the vertex map and the two arrows. -/
@[ext] theorem ringHom_ext {R : Type*} [NonAssocSemiring R]
    {g h : TwistedLoop σ f →+* R}
    (hc : ∀ a, g (C σ f a) = h (C σ f a))
    (hx : g (X σ f) = h (X σ f)) (hy : g (Y σ f) = h (Y σ f)) : g = h := by
  ext p
  induction p using induction_on with
  | coeff a => exact hc a
  | x => exact hx
  | y => exact hy
  | add _ _ hp hq => rw [map_add, map_add, hp, hq]
  | mul _ _ hp hq => rw [map_mul, map_mul, hp, hq]

section Words

variable {R : Type*} [Monoid R]

private def word (x y : R) (i : ℤ) := x ^ i.toNat * y ^ (-i).toNat

private theorem mul_word_forward (x y : R) (i : ℤ) :
    x * word x y i = (if i < 0 then x * y else 1) * word x y (i + 1) := by
  unfold word
  by_cases h : i < 0
  · rw [ite_eq_left h, show i.toNat = 0 by omega, show (i + 1).toNat = 0 by omega,
      show (-i).toNat = (-(i + 1)).toNat + 1 by omega, pow_succ']
    simp [mul_assoc]
  · rw [ite_eq_right h, show (-i).toNat = 0 by omega, show (-(i + 1)).toNat = 0 by omega,
      show (i + 1).toNat = i.toNat + 1 by omega, pow_succ']
    simp

private theorem word_neg (x y : R) (i : ℤ) : word x y (-i) = word y x i := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i <;> simp [word]

private theorem mul_word_backward (x y : R) (i : ℤ) :
    y * word x y i = (if 0 < i then y * x else 1) * word x y (i - 1) := by
  simpa only [word_neg, neg_lt_zero, show -i + 1 = -(i - 1) by omega] using
    mul_word_forward y x (-i)

end Words

section Lift

variable {R : Type*} [Semiring R] (g : L →+* R) (x y : R)
  (hx : ∀ a, x * g a = g (σ.symm a) * x) (hy : ∀ a, y * g a = g (σ a) * y)
  (hxy : x * y = g f) (hyx : y * x = g (σ f))

private def readPaths : (ℤ →₀ L) →+ R :=
  liftAddHom fun i ↦ (AddMonoidHom.mulRight (word x y i)).comp g.toAddMonoidHom

private theorem readPaths_single (i : ℤ) (a : L) :
    readPaths g x y (single i a) = g a * word x y i := by
  rw [readPaths, liftAddHom_apply_single]
  rfl

private theorem readPaths_empty : readPaths g x y (single 0 1) = 1 := by
  simp [readPaths_single, word]

include hx hxy in
private theorem readPaths_forward (v : ℤ →₀ L) :
    readPaths g x y (forward σ f v) = x * readPaths g x y v := by
  induction v using induction_linear with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, ha, hb, mul_add]
  | single i a =>
    rw [forward_single, readPaths_single, readPaths_single, ← mul_assoc, hx, mul_assoc,
      mul_word_forward, hxy, map_mul, mul_assoc]
    split <;> simp

include hy hyx in
private theorem readPaths_backward (v : ℤ →₀ L) :
    readPaths g x y (backward σ f v) = y * readPaths g x y v := by
  induction v using induction_linear with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, ha, hb, mul_add]
  | single i a =>
    rw [backward_single, readPaths_single, readPaths_single, ← mul_assoc, hy, mul_assoc,
      mul_word_backward, hyx, map_mul, mul_assoc]
    split <;> simp

private theorem readPaths_smul (a : L) (v : ℤ →₀ L) :
    readPaths g x y (a • v) = g a * readPaths g x y v := by
  induction v using induction_linear with
  | zero => simp
  | add _ _ ha hb => simp only [smul_add, map_add, ha, hb, mul_add]
  | single i b => rw [smul_single, smul_eq_mul, readPaths_single, readPaths_single, map_mul,
      mul_assoc]

include hx hy hxy hyx in
private theorem readPaths_act (p : TwistedLoop σ f) (v : ℤ →₀ L) :
    readPaths g x y (act p v) = readPaths g x y (act p (single 0 1)) * readPaths g x y v := by
  induction p using induction_on generalizing v with
  | coeff a =>
    change readPaths g x y (a • v) = readPaths g x y (a • single 0 1) * _
    rw [readPaths_smul, readPaths_smul, readPaths_empty, mul_one]
  | x =>
    change readPaths g x y (forward σ f v) = readPaths g x y (forward σ f (single 0 1)) * _
    rw [readPaths_forward g x y hx hxy, readPaths_forward g x y hx hxy, readPaths_empty,
      mul_one]
  | y =>
    change readPaths g x y (backward σ f v) = readPaths g x y (backward σ f (single 0 1)) * _
    rw [readPaths_backward g x y hy hyx, readPaths_backward g x y hy hyx, readPaths_empty,
      mul_one]
  | add p q hp hq =>
    change readPaths g x y (act p v + act q v) =
      readPaths g x y (act p (single 0 1) + act q (single 0 1)) * _
    rw [map_add, map_add, hp v, hq v, add_mul]
  | mul p q hp hq =>
    change readPaths g x y (act p (act q v)) =
      readPaths g x y (act p (act q (single 0 1))) * _
    rw [hp, hp (act q (single 0 1)), hq v, mul_assoc]

/-- A coefficient map and two elements satisfying the twisted arrow
relations extend uniquely (see `ringHom_ext`) to a ring homomorphism. -/
def lift (hx : ∀ a, x * g a = g (σ.symm a) * x) (hy : ∀ a, y * g a = g (σ a) * y)
    (hxy : x * y = g f) (hyx : y * x = g (σ f)) : TwistedLoop σ f →+* R where
  toFun p := readPaths g x y (act p (single 0 1))
  map_zero' := map_zero (readPaths g x y)
  map_one' := readPaths_empty g x y
  map_add' p q := map_add (readPaths g x y) (act p (single 0 1)) (act q (single 0 1))
  map_mul' p q := readPaths_act g x y hx hy hxy hyx p (act q (single 0 1))

@[simp] theorem lift_C (a : L) : lift g x y hx hy hxy hyx (C σ f a) = g a := by
  change readPaths g x y (a • single 0 1) = _
  rw [readPaths_smul, readPaths_empty, mul_one]

@[simp] theorem lift_X : lift g x y hx hy hxy hyx (X σ f) = x := by
  change readPaths g x y (forward σ f (single 0 1)) = _
  rw [readPaths_forward g x y hx hxy, readPaths_empty, mul_one]

@[simp] theorem lift_Y : lift g x y hx hy hxy hyx (Y σ f) = y := by
  change readPaths g x y (backward σ f (single 0 1)) = _
  rw [readPaths_backward g x y hy hyx, readPaths_empty, mul_one]

/-- The extension is linear over the coefficient map acting by left multiplication. -/
@[simp] theorem lift_smul (a : L) (p : TwistedLoop σ f) :
    lift g x y hx hy hxy hyx (a • p) = g a * lift g x y hx hy hxy hyx p := by
  rw [smul_eq_C_mul, map_mul, lift_C]

end Lift

variable (σ f)

private theorem readPaths_act_empty (p : TwistedLoop σ f) :
    readPaths (C σ f) (X σ f) (Y σ f) (act p (single 0 1)) = p := by
  have h : lift (C σ f) (X σ f) (Y σ f) (X_mul_C σ f) (Y_mul_C σ f)
      (X_mul_Y σ f) (Y_mul_X σ f) = RingHom.id _ := by
    apply ringHom_ext <;> simp
  exact DFunLike.congr_fun h p

private theorem act_X_pow_empty (n : ℕ) :
    act (X σ f ^ n) (single 0 1) = single (n : ℤ) 1 := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change forward σ f (act (X σ f ^ n) (single 0 1)) = _
    rw [ih, forward_single, ite_eq_right (by omega)]
    simp

private theorem act_Y_pow_empty (n : ℕ) :
    act (Y σ f ^ n) (single 0 1) = single (-(n : ℤ)) 1 := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, neg_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change backward σ f (act (Y σ f ^ n) (single 0 1)) = _
    rw [ih, backward_single, ite_eq_right (by omega),
      show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega]
    simp

private theorem act_word_empty (i : ℤ) :
    act (word (X σ f) (Y σ f) i) (single 0 1) = single i 1 := by
  unfold word
  by_cases h : 0 ≤ i
  · rw [show (-i).toNat = 0 by omega, pow_zero, mul_one, act_X_pow_empty, Int.toNat_of_nonneg h]
  · rw [show i.toNat = 0 by omega, pow_zero, one_mul, act_Y_pow_empty,
      Int.toNat_of_nonneg (by omega), neg_neg]

/-- Coordinates of a loop operator obtained by applying it to the empty path. -/
private def repr : TwistedLoop σ f ≃ₗ[L] ℤ →₀ L where
  toFun p := act p (single 0 1)
  invFun := readPaths (C σ f) (X σ f) (Y σ f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := readPaths_act_empty σ f
  right_inv v := by
    induction v using induction_linear with
    | zero => rw [map_zero]; rfl
    | add a b ha hb =>
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb
    | single i a =>
      rw [readPaths_single]
      change a • act (word (X σ f) (Y σ f) i) (single 0 1) = _
      rw [act_word_empty, smul_single, smul_eq_mul, mul_one]

/-- The free left coefficient module on reduced paths. Positive indices
follow `X`, negative indices follow `Y`, and zero is the empty path. -/
def basis : Module.Basis ℤ L (TwistedLoop σ f) := Module.Basis.ofRepr (repr σ f)

instance : Module.Free L (TwistedLoop σ f) := .of_basis (basis σ f)

/-- A reduced path is a power of one arrow, determined by signed length. -/
theorem basis_apply (i : ℤ) :
    basis σ f i = X σ f ^ i.toNat * Y σ f ^ (-i).toNat := by
  apply (basis σ f).repr.injective
  rw [Module.Basis.repr_self]
  exact (act_word_empty σ f i).symm

@[simp] theorem basis_natCast (n : ℕ) : basis σ f n = X σ f ^ n := by
  simp [basis_apply]

@[simp] theorem basis_neg_natCast (n : ℕ) : basis σ f (-(n : ℤ)) = Y σ f ^ n := by
  simp [basis_apply]

@[simp] theorem basis_zero : basis σ f 0 = 1 := by simp [basis_apply]

@[simp] theorem basis_one : basis σ f 1 = X σ f := by
  simpa only [pow_one, Nat.cast_one] using basis_natCast σ f 1

@[simp] theorem basis_neg_one : basis σ f (-1) = Y σ f := by
  simpa only [pow_one, Nat.cast_one] using basis_neg_natCast σ f 1

@[simp] theorem basis_ofNat (n : ℕ) [n.AtLeastTwo] :
    basis σ f (ofNat(n) : ℤ) = X σ f ^ OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := ℤ) (n := n), basis_natCast]

@[simp] theorem basis_neg_ofNat (n : ℕ) [n.AtLeastTwo] :
    basis σ f (-ofNat(n) : ℤ) = Y σ f ^ OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := ℤ) (n := n), basis_neg_natCast]

@[simp] theorem basis_negSucc (n : ℕ) :
    basis σ f (Int.negSucc n) = Y σ f ^ (n + 1) := by
  simpa only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one] using basis_neg_natCast σ f (n + 1)

/-- Prepending the forward arrow cancels a return arrow precisely in
negative degree, with coefficient at the target. -/
theorem X_mul_basis (i : ℤ) :
    X σ f * basis σ f i = (if i < 0 then f else 1) • basis σ f (i + 1) := by
  rw [basis_apply, basis_apply, smul_eq_C_mul]
  change X σ f * word (X σ f) (Y σ f) i = _ * word (X σ f) (Y σ f) (i + 1)
  rw [mul_word_forward, X_mul_Y]
  split <;> simp

/-- Prepending the return arrow cancels a forward arrow precisely in
positive degree, with coefficient at the twisted source. -/
theorem Y_mul_basis (i : ℤ) :
    Y σ f * basis σ f i = (if 0 < i then σ f else 1) • basis σ f (i - 1) := by
  rw [basis_apply, basis_apply, smul_eq_C_mul]
  change Y σ f * word (X σ f) (Y σ f) i = _ * word (X σ f) (Y σ f) (i - 1)
  rw [mul_word_backward, Y_mul_X]
  split <;> simp

/-- The vertex coefficients are supported at the empty path. -/
@[simp] theorem repr_C (a : L) : (basis σ f).repr (C σ f a) = single 0 a := by
  have ha : a • basis σ f 0 = C σ f a := by rw [smul_eq_C_mul, basis_zero, mul_one]
  rw [← ha, map_smul, Module.Basis.repr_self, smul_single, smul_eq_mul, mul_one]

@[simp] theorem repr_one : (basis σ f).repr 1 = single 0 1 := by
  rw [← basis_zero, Module.Basis.repr_self]

@[simp] theorem repr_X_pow (n : ℕ) :
    (basis σ f).repr (X σ f ^ n) = single (n : ℤ) 1 := by
  rw [← basis_natCast, Module.Basis.repr_self]

@[simp] theorem repr_Y_pow (n : ℕ) :
    (basis σ f).repr (Y σ f ^ n) = single (-(n : ℤ)) 1 := by
  rw [← basis_neg_natCast, Module.Basis.repr_self]

@[simp] theorem repr_X : (basis σ f).repr (X σ f) = single 1 1 := by
  rw [← basis_one, Module.Basis.repr_self]

@[simp] theorem repr_Y : (basis σ f).repr (Y σ f) = single (-1) 1 := by
  rw [← basis_neg_one, Module.Basis.repr_self]

/-- The vertex coefficients embed even when the backtrack vanishes. -/
theorem C_injective : Function.Injective (C σ f) := by
  intro a b hab
  have he := congrArg (basis σ f).repr hab
  rw [repr_C, repr_C] at he
  simpa using DFunLike.congr_fun he 0

instance [Nontrivial L] : Nontrivial (TwistedLoop σ f) := (C_injective σ f).nontrivial

/-- A coefficient crossing a forward path undergoes one inverse twist per step. -/
@[simp] theorem X_pow_mul_C (n : ℕ) (a : L) :
    X σ f ^ n * C σ f a = C σ f (σ.symm^[n] a) * X σ f ^ n :=
  (SemiconjBy.pow_left_iterate (f := C σ f) (φ := σ.symm) (X_mul_C σ f) n a).eq

/-- A coefficient crossing a return path undergoes one twist per step. -/
@[simp] theorem Y_pow_mul_C (n : ℕ) (a : L) :
    Y σ f ^ n * C σ f a = C σ f (σ^[n] a) * Y σ f ^ n :=
  (SemiconjBy.pow_left_iterate (f := C σ f) (φ := σ) (Y_mul_C σ f) n a).eq

/-- The right coefficient action in signed degree `i` twists by `σ ^ (-i)`. -/
@[simp] theorem basis_mul_C (i : ℤ) (a : L) :
    basis σ f i * C σ f a = C σ f ((σ ^ (-i)) a) * basis σ f i := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · rw [basis_natCast, X_pow_mul_C, zpow_neg, zpow_natCast, ← inv_pow, RingAut.coe_pow]
    rfl
  · rw [basis_neg_natCast, Y_pow_mul_C, neg_neg, zpow_natCast, RingAut.coe_pow]

private theorem pow_mul_pow (x y : TwistedLoop σ f) (φ : L ≃+* L) (c : L)
    (hx : ∀ a, x * C σ f a = C σ f (φ a) * x) (hxy : x * y = C σ f c)
    (m n : ℕ) :
    x ^ m * y ^ n = (∏ k ∈ Finset.range (min m n), φ^[m - 1 - k] c) •
      (x ^ (m - n) * y ^ (n - m)) := by
  have move := SemiconjBy.pow_left_iterate (f := C σ f) (φ := φ) hx
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ, pow_succ' y, mul_assoc, ← mul_assoc x y, hxy, ← mul_assoc, (move m c).eq,
        mul_assoc, ih, smul_eq_C_mul, ← mul_assoc, ← map_mul,
        Nat.succ_min_succ, Finset.prod_range_succ',
        smul_eq_C_mul, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, mul_comm (φ^[m] c)]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_sub, Nat.add_comm 1]

/-- In a product of opposite powers starting with `X`, each cancelled
pair contributes `f`, transported through the remaining forward arrows. -/
theorem X_pow_mul_Y_pow (m n : ℕ) :
    X σ f ^ m * Y σ f ^ n =
      (∏ k ∈ Finset.range (min m n), σ.symm^[m - 1 - k] f) • basis σ f (m - n : ℤ) := by
  rw [pow_mul_pow σ f _ _ _ _ (X_mul_C σ f) (X_mul_Y σ f), basis_apply,
    Int.toNat_sub, neg_sub, Int.toNat_sub]

/-- In the reverse order each pair contributes `σ f`, transported through
the remaining return arrows. -/
theorem Y_pow_mul_X_pow (m n : ℕ) :
    Y σ f ^ m * X σ f ^ n =
      (∏ k ∈ Finset.range (min m n), σ^[m - 1 - k] (σ f)) • basis σ f (n - m : ℤ) := by
  rw [pow_mul_pow σ f _ _ _ _ (Y_mul_C σ f) (Y_mul_X σ f), basis_apply,
    Int.toNat_sub, neg_sub, Int.toNat_sub]
  rcases le_total m n with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  · simp [Nat.sub_eq_zero_of_le h]

section Specialization

variable {L' : Type*} [CommRing L'] {σ f} {τ : L' ≃+* L'}
  (g : L →+* L') (h : ∀ a, g (σ a) = τ (g a)) {f' : L'} (hf : g f = f')

/-- An equivariant change of coefficients preserves both orientations.
The backtrack specializes by the same coefficient map. -/
def map (h : ∀ a, g (σ a) = τ (g a)) (hf : g f = f') : TwistedLoop σ f →+* TwistedLoop τ f' :=
  lift ((C τ f').comp g) (X τ f') (Y τ f')
    (fun a ↦ by
      have hinv : Function.Semiconj g σ.symm τ.symm :=
        Function.Semiconj.inverses_right (ga := σ) (gb := τ) h
          σ.apply_symm_apply τ.symm_apply_apply
      rw [RingHom.comp_apply, X_mul_C, ← hinv a, RingHom.comp_apply])
    (fun a ↦ by rw [RingHom.comp_apply, Y_mul_C, RingHom.comp_apply, h])
    (by rw [X_mul_Y, RingHom.comp_apply, hf]) (by rw [Y_mul_X, RingHom.comp_apply, h, hf])

@[simp] theorem map_C (a : L) : map g h hf (C σ f a) = C τ f' (g a) :=
  lift_C _ _ _ _ _ _ _ _

@[simp] theorem map_X : map g h hf (X σ f) = X τ f' := lift_X _ _ _ _ _ _ _

@[simp] theorem map_Y : map g h hf (Y σ f) = Y τ f' := lift_Y _ _ _ _ _ _ _

@[simp] theorem map_basis (i : ℤ) : map g h hf (basis σ f i) = basis τ f' i := by
  simp only [basis_apply, map_mul, map_pow, map_X, map_Y]

/-- Specialization carries the left coefficient action along `g`. -/
@[simp] protected theorem map_smul (a : L) (p : TwistedLoop σ f) :
    map g h hf (a • p) = g a • map g h hf p := by
  rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]

/-- Specialization applies the coefficient homomorphism entrywise in the
reduced path basis, without any regularity or flatness condition. -/
@[simp] theorem repr_map (p : TwistedLoop σ f) :
    (basis τ f').repr (map g h hf p) =
      Finsupp.mapRange g (map_zero g) ((basis σ f).repr p) := by
  obtain ⟨v, rfl⟩ := (basis σ f).repr.symm.surjective p
  rw [LinearEquiv.apply_symm_apply]
  induction v using induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw, mapRange_add (map_add g)]
  | single i a =>
    rw [Module.Basis.repr_symm_single, TwistedLoop.map_smul, map_basis,
      map_smul, Module.Basis.repr_self, smul_single, smul_eq_mul, mul_one,
      mapRange_single]

@[simp] theorem map_id :
    map (σ := σ) (τ := σ) (f := f) (RingHom.id L) (fun _ ↦ rfl) rfl = RingHom.id _ := by
  apply ringHom_ext <;> simp

/-- Successive specializations agree with specialization by the composite. -/
@[simp] theorem map_comp_map {L'' : Type*} [CommRing L''] {υ : L'' ≃+* L''} {f'' : L''}
    (g' : L' →+* L'') (h' : ∀ a, g' (τ a) = υ (g' a)) (hf' : g' f' = f'') :
    (map g' h' hf').comp (map g h hf) =
      map (σ := σ) (τ := υ) (g'.comp g)
        (fun a ↦ Function.Semiconj.trans (fab := g) (fbc := g') (gb := τ) h h' a)
        ((congrArg g' hf).trans hf') := by
  apply ringHom_ext <;> simp

/-- Inclusion of the coefficient ring gives an inclusion on reduced paths. -/
theorem map_injective (hg : Function.Injective g) : Function.Injective (map g h hf) := by
  intro p q hpq
  apply (basis σ f).repr.injective
  apply mapRange_injective g (map_zero g) hg
  rw [← repr_map g h hf, ← repr_map g h hf, hpq]

/-- Every loop over a quotient of coefficients lifts, even when the
specialized backtrack vanishes. -/
theorem map_surjective (hg : Function.Surjective g) : Function.Surjective (map g h hf) := by
  intro p
  obtain ⟨v, hv⟩ := mapRange_surjective g (map_zero g) hg ((basis τ f').repr p)
  refine ⟨(basis σ f).repr.symm v, (basis τ f').repr.injective ?_⟩
  rw [repr_map, LinearEquiv.apply_symm_apply, hv]

end Specialization

end TwistedLoop

end QPainleve
