/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Group.OrderedMonomial.Action
public import QPainleve.Algebra.Module.Submodule.Pointwise.Intertwine
public import QPainleve.Algebra.Module.Submodule.Pointwise.Scalar
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.Algebra.Group.MonomialFiber

/-!
# Cyclic steps at one end

The operator conditions are imposed on a lattice in the punctured
space. They concern its images under the turn and the parameter.
The commutation relation is a separate condition on the operators.
In particular the cyclic steps can be transported without choosing
a scalar presentation on the receiving space.
-/

public section

open MonomialFiber
open scoped Pointwise

namespace QPainleve.ToricQConnection

variable {G X : Type*} [Group G] [Preorder X] [MulAction G X]

/-- The two lattice conditions for the cyclic step at slope `a/m`,
with integral exponents for the chosen parameter. -/
structure HasCyclicStep (z F : G) (m : ℕ) (a u v : ℤ) (L : X) : Prop where
  /-- The parameter has degree one. -/
  bezout : (m : ℤ) * u + a * v = 1
  /-- The degree-zero operator preserves the lattice in both directions. -/
  turn : (z ^ (-a) * F ^ (m : ℤ)) • L = L
  /-- The parameter takes the lattice into itself. -/
  step : (z ^ u * F ^ v) • L ≤ L

/-- The two shifts and the single inclusion at a cut give a cyclic step there. -/
theorem hasCyclicStep_of_shift {z F : G} {m : ℕ} {a u v : ℤ} {L : ℤ → X}
    (hz : ∀ n, z • L n = L (n + m)) (hF : ∀ n, F • L n = L (n + a))
    (hb : (m : ℤ) * u + a * v = 1) {n : ℤ}
    (hstep : L (n + 1) ≤ L n) :
    HasCyclicStep z F m a u v (L n) where
  bezout := hb
  turn := by
    rw [ordered_smul_eq_add_of_shift hz hF, mul_neg, mul_comm, neg_add_cancel, add_zero]
  step := by
    rw [parameter_smul_eq_add_one_of_shift hz hF hb]
    exact hstep

/-- Changing the frames of the two operators leaves the cyclic lattice
conditions unchanged when each factor fixes the lattice. -/
theorem hasCyclicStep_rescale_iff {b c z F : G} {m : ℕ} {a u v : ℤ} {L : X}
    (hbz : Commute b z) (hbF : Commute b F) (hcz : Commute c z) (hcF : Commute c F)
    (hb : b • L = L) (hc : c • L = L) :
    HasCyclicStep (b * z) (c * F) m a u v L ↔ HasCyclicStep z F m a u v L := by
  have e (i j : ℤ) : ((b * z) ^ i * (c * F) ^ j) • L = (z ^ i * F ^ j) • L := by
    simpa only [zpow_one] using ordered_rescale_zpow_smul hbz hbF hcz hcF hb hc i j 1
  exact ⟨fun h ↦ ⟨h.bezout, (e _ _).symm.trans h.turn, (e _ _).ge.trans h.step⟩,
    fun h ↦ ⟨h.bezout, (e _ _).trans h.turn, (e _ _).le.trans h.step⟩⟩

namespace HasCyclicStep

variable {p z F : G} {m : ℕ} {a u v : ℤ} {L : X} (c : HasCyclicStep z F m a u v L)

include c

/-- The full chain of parameter translates is decreasing. -/
theorem antitone [CovariantClass G X HSMul.hSMul LE.le] :
    Antitone (fun n : ℤ ↦ (z ^ u * F ^ v) ^ n • L) := by
  apply antitone_int_of_succ_le
  intro n
  rw [zpow_add, zpow_one, mul_smul]
  exact smul_mono_right _ c.step

variable (hz : Commute p z) (hf : Commute p F) (h : F * z = p * z * F) (hp : p • L = L)

section

include hz hf h hp

/-- The parameter lattice is stable under the turn in both directions. -/
theorem turn_parameter :
    (z ^ (-a) * F ^ (m : ℤ)) • ((z ^ u * F ^ v) • L) = (z ^ u * F ^ v) • L := by
  simpa only [zpow_one] using turn_smul_parameter hz hf h hp c.bezout c.turn 1

/-- Starting at any translate of the parameter chain gives another cyclic step. -/
theorem shift [CovariantClass G X HSMul.hSMul LE.le] (n : ℤ) :
    HasCyclicStep z F m a u v ((z ^ u * F ^ v) ^ n • L) where
  bezout := c.bezout
  turn := turn_smul_parameter hz hf h hp c.bezout c.turn n
  step := by
    rw [← mul_smul, ← zpow_one_add]
    exact c.antitone (show n ≤ 1 + n by omega)

/-- The period is the image by the variable, even though the operators
themselves differ by a unit and a power of the turn. -/
theorem period : (z ^ u * F ^ v) ^ m • L = z • L := by
  simpa using (variable_smul_parameter hz hf h hp c.bezout c.turn 0).symm

/-- The subobject defining the first quotient is independent of the
choice of Bézout solution. -/
theorem parameter_eq {u' v' : ℤ} (hb : (m : ℤ) * u' + a * v' = 1) :
    (z ^ u' * F ^ v') • L = (z ^ u * F ^ v) • L := by
  simpa only [zpow_one] using parameter_zpow_smul_eq hz hf h hp c.bezout c.turn hb 1

/-- The cyclic conditions are independent of the chosen Bézout solution. -/
theorem change {u' v' : ℤ} (hb : (m : ℤ) * u' + a * v' = 1) :
    HasCyclicStep z F m a u' v' L where
  bezout := hb
  turn := c.turn
  step := (c.parameter_eq hz hf h hp hb).le.trans c.step

/-- A shear of the complementary coordinate preserves both lattice conditions. -/
theorem shear (k : ℤ) :
    HasCyclicStep z (z ^ k * F) m (a + k * m) (u - k * v) v L where
  bezout := shear_bezout c.bezout k
  turn := by
    have e := ordered_shear_zpow_smul hz hf h hp (-a) (m : ℤ) k 1
    rw [zpow_one, zpow_one, c.turn] at e
    rwa [neg_add, ← sub_eq_add_neg]
  step := by
    have e := ordered_shear_zpow_smul hz hf h hp u v k 1
    rw [zpow_one, zpow_one] at e
    exact e.le.trans c.step

end

/-- A monotone map intertwining the two generators transports cyclic steps. -/
theorem transport {H Y : Type*} [Group H] [Preorder Y] [MulAction H Y]
    {z' F' : H} {f : X → Y} (hmono : Monotone f)
    (ez : ∀ x, f (z • x) = z' • f x) (eF : ∀ x, f (F • x) = F' • f x) :
    HasCyclicStep z' F' m a u v (f L) where
  bezout := c.bezout
  turn := by rw [← MulAction.apply_ordered_smul ez eF, c.turn]
  step := by rw [← MulAction.apply_ordered_smul ez eF]; exact hmono c.step

omit c

variable {H R M N : Type*} [Group H] [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [DistribMulAction G M] [SMulCommClass G R M]
    [DistribMulAction H N] {z' F' : H} {P : Submodule R M} {f : M →ₗ[R] N}
    (d : HasCyclicStep z F m a u v P) (hP : p • P = P)
    (ez : ∀ x, f (z • x) = z' • f x) (eF : ∀ x, f (F • x) = F' • f x)

include d ez eF

/-- The image lattice inherits the cyclic step under any intertwiner. -/
theorem map [SMulCommClass H R N] :
    HasCyclicStep z' F' m a u v (P.map f) :=
  d.transport (f := fun S ↦ S.map f) (fun _ _ hle ↦ Submodule.map_mono hle)
    (fun S ↦ (Submodule.smul_map_restrictScalars_of_forall f z' z
      (fun x ↦ (ez x).symm) S).symm)
    (fun S ↦ (Submodule.smul_map_restrictScalars_of_forall f F' F
      (fun x ↦ (eF x).symm) S).symm)

section

variable [SMulCommClass H R N] {u' v' : ℤ} {Q : Submodule R N}

include hz hf h hP

/-- An intertwiner takes the parameter lattice to the parameter translate
of the image even if the two parameters use different Bézout solutions. -/
theorem map_parameter_eq (hb : (m : ℤ) * u' + a * v' = 1) :
    ((z ^ u * F ^ v) • P).map f = (z' ^ u' * F' ^ v') • P.map f := by
  rw [← d.parameter_eq hz hf h hP hb]
  exact (Submodule.smul_map_restrictScalars_of_forall f (z' ^ u' * F' ^ v') (z ^ u' * F ^ v')
    (fun x ↦ (MulAction.apply_ordered_smul ez eF u' v' x).symm) P).symm

/-- Preservation of the numerator implies preservation of the denominator. -/
theorem le_comap_parameter (hb : (m : ℤ) * u' + a * v' = 1) (hP' : P ≤ Q.comap f) :
    (z ^ u * F ^ v) • P ≤ ((z' ^ u' * F' ^ v') • Q).comap f := by
  rw [← Submodule.map_le_iff_le_comap, d.map_parameter_eq hz hf h hP ez eF hb]
  exact smul_mono_right _ (Submodule.map_le_iff_le_comap.mpr hP')

end

/-- Intersecting with the kernel of an intertwiner preserves the cyclic step. -/
theorem inf_ker : HasCyclicStep z F m a u v (P ⊓ LinearMap.ker f) :=
  d.transport (f := fun S ↦ S ⊓ LinearMap.ker f) (fun _ _ hle ↦ inf_le_inf hle le_rfl)
    (fun S ↦ (LinearMap.smul_inf_ker_of_intertwines ez
      (fun _ hx ↦ MulAction.injective z' (hx.trans (smul_zero _).symm)) S).symm)
    (fun S ↦ (LinearMap.smul_inf_ker_of_intertwines eF
      (fun _ hx ↦ MulAction.injective F' (hx.trans (smul_zero _).symm)) S).symm)

end HasCyclicStep

open LinearEquiv Submodule

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module S N] {m : ℕ} {a u v u' v' : ℤ}
    {p : Rˣ} {z F : M ≃ₗ[R] M} {z' F' : N ≃ₗ[S] N}
    {L : Submodule R M} {L' : Submodule S N}

local notation "T" => z ^ u * F ^ v
local notation "T'" => z' ^ u' * F' ^ v'

/-- An equivariant map carries the parameter translates of any turn-invariant
submodule to the translates of its image, independently of the Bézout choices. -/
theorem image_parameter_zpow_smul {P : Submodule R M} {Y H : Type*} [Group H] [MulAction H Y]
    {z' F' : H} {f : M → Y} (h : F * z = smulOfUnit p * z * F)
    (hb : (m : ℤ) * u + a * v = 1) (ht : (z ^ (-a) * F ^ (m : ℤ)) • P = P)
    (hb' : (m : ℤ) * u' + a * v' = 1)
    (ez : ∀ x, f (z x) = z' • f x) (eF : ∀ x, f (F x) = F' • f x) (k : ℤ) :
    f '' ((T) ^ k • P : Submodule R M) = (z' ^ u' * F' ^ v') ^ k • f '' P := by
  rw [← parameter_zpow_smul_eq (smulOfUnit_commute p z) (smulOfUnit_commute p F)
    h (smulOfUnit_smul p P) hb ht hb' k, coe_pointwise_smul]
  have e : ∀ x, f ((z ^ u' * F ^ v') • x) = (z' ^ u' * F' ^ v') • f x :=
    MulAction.apply_ordered_smul (f := f) (z := z) (z' := z') (F := F) (F' := F') ez eF u' v'
  exact Set.image_comm (TauCeti.apply_zpow_smul e k)

/-- A pole bound of order `b` automatically supplies the lower cutoff
for any target submodule containing the first translate of the lattice. -/
theorem HasCyclicStep.zpow_smul_le_comap_of_pole (c : HasCyclicStep z F m a u v L)
    (h : F * z = smulOfUnit p * z * F)
    (hbez : (m : ℤ) * u' + a * v' = 1) {D : Submodule S N} (hD : (T') • L' ≤ D)
    {σ : R →+* S} {f : M →ₛₗ[σ] N}
    (ez : ∀ x, f (z x) = z' (f x)) (eF : ∀ x, f (F x) = F' (f x))
    {b : ℤ} (hb : L ≤ ((T') ^ (-b) • L' : Submodule S N).comap f) :
    (T) ^ (b + 1) • L ≤ D.comap f := by
  have hl : f '' (L : Set M) ⊆ ((T') ^ (-b) • L' : Submodule S N) :=
    Set.image_subset_iff.mpr hb
  have hd : f '' ((T) ^ (b + 1) • L : Submodule R M) ⊆
      ((T') ^ (b + 1) • ((T') ^ (-b) • L') : Submodule S N) := by
    rw [image_parameter_zpow_smul (z' := z') (F' := F') (f := f) h c.bezout c.turn hbez ez eF,
      coe_pointwise_smul]
    exact Set.smul_set_mono hl
  have he : (T') ^ (b + 1) • ((T') ^ (-b) • L') = (T') • L' := by
    rw [← mul_smul, ← zpow_add, show b + 1 + -b = 1 by omega, zpow_one]
  rw [he] at hd
  exact Set.image_subset_iff.mp (hd.trans hD)

end QPainleve.ToricQConnection
