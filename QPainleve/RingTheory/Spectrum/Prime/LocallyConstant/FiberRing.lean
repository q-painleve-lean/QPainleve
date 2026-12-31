/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.BaseChange

/-! # Universal property and base change of a clopen factor -/

public noncomputable section

open PrimeSpectrum TensorProduct

namespace LocallyConstant

variable {R : Type*} [CommRing R] {α : Type*}
    (f : LocallyConstant (PrimeSpectrum R) α) (a : α)
    (S : Type*) [CommRing S] [Algebra R S]

/-- An algebra lies in a single fibre precisely when its structure map
factors through the corresponding coefficient ring. -/
theorem nonempty_unique_algHom_fiberRing_iff :
    Nonempty (Unique (f.fiberRing a →ₐ[R] S)) ↔
      ∀ p : PrimeSpectrum S, f (PrimeSpectrum.comap (algebraMap R S) p) = a := by
  have : Subsingleton (f.fiberRing a →ₐ[R] S) :=
    IsLocalization.algHom_subsingleton (.powers (fiberIdempotent f.isLocallyConstant a))
  refine Iff.trans (b := Nonempty (f.fiberRing a →ₐ[R] S))
    ⟨fun ⟨u⟩ ↦ ⟨u.default⟩, fun _ ↦ nonempty_unique _⟩ ⟨?_, f.nonempty_algHom_fiberRing⟩
  rintro ⟨g⟩ p
  have hp : PrimeSpectrum.comap (algebraMap R S) p ∈
      Set.range (PrimeSpectrum.comap (algebraMap R (f.fiberRing a))) :=
    ⟨PrimeSpectrum.comap (g : f.fiberRing a →+* S) p,
      by rw [← comap_comp_apply, AlgHom.comp_algebraMap]⟩
  rw [f.range_comap_fiberRing] at hp
  exact hp

variable {g : LocallyConstant (PrimeSpectrum S) α}

/-- The coefficient ring of the pulled-back fibre is the scalar extension
of the original one, as an algebra over the new base. -/
def tensorFiberRingEquiv (hg : g =
    f.comap ⟨PrimeSpectrum.comap (algebraMap R S), continuous_comap (algebraMap R S)⟩) :
    S ⊗[R] f.fiberRing a ≃ₐ[S] g.fiberRing a := by
  have : IsLocalization.Away (fiberIdempotent g.isLocallyConstant a)
      (S ⊗[R] f.fiberRing a) := by
    rw [hg, ← map_fiberIdempotent_comap]
    exact IsLocalization.Away.tensor _ _
  exact IsLocalization.algEquiv (.powers (fiberIdempotent g.isLocallyConstant a)) _ _

variable (hg : g =
    f.comap ⟨PrimeSpectrum.comap (algebraMap R S), continuous_comap (algebraMap R S)⟩)

/-- On pure tensors the equivalence uses the given map of clopen factors. -/
@[simp]
theorem tensorFiberRingEquiv_tmul (s : S) (x : f.fiberRing a) :
    f.tensorFiberRingEquiv a S hg (s ⊗ₜ[R] x) =
      s • f.fiberRingMap (Algebra.ofId R S) hg a x := by
  let e := f.tensorFiberRingEquiv a S hg
  have he : (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight =
      f.fiberRingMap (Algebra.ofId R S) hg a :=
    (IsLocalization.algHom_subsingleton (.powers (fiberIdempotent f.isLocallyConstant a))).elim _ _
  rw [← he, ← show s • ((1 : S) ⊗ₜ[R] x) = s ⊗ₜ[R] x by rw [smul_tmul', smul_eq_mul, mul_one],
    map_smul]
  rfl

end LocallyConstant
