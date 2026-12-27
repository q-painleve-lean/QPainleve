/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LocalProperties.Fiber
import TauCeti.LinearAlgebra.Exact
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting
import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Stabilization of a directed family on residue fields

The ambient module is allowed to be infinite. Surjectivity is tested only between
finite members of the family, so no finite generation of their union is needed.
-/

public section

open Module TensorProduct

namespace LinearMap

variable {R A B P : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup P] [Module R P]

/-- Two nested images agree if the larger is parametrized injectively by a finite
module of the same fiber dimensions as the smaller, and the smaller parametrization
stays injective in every fiber. -/
theorem range_eq_of_le_of_injective_fibers [Module.Finite R A] [Module.Finite R B]
    {f : A →ₗ[R] P} {g : B →ₗ[R] P} (h : range f ≤ range g)
    (hg : Function.Injective g)
    (hf : ∀ (p : Ideal R) [p.IsMaximal], Function.Injective (f.lTensor p.ResidueField))
    (hr : ∀ (p : Ideal R) [p.IsMaximal], finrank p.ResidueField (p.ResidueField ⊗[R] A) =
      finrank p.ResidueField (p.ResidueField ⊗[R] B)) :
    range f = range g := by
  let e := LinearEquiv.ofInjective g hg
  let t := e.symm.toLinearMap ∘ₗ f.codRestrict (range g) (fun x ↦ h ⟨x, rfl⟩)
  have he : g ∘ₗ t = f := by
    ext x
    exact congrArg Subtype.val (e.apply_symm_apply ⟨f x, h ⟨x, rfl⟩⟩)
  have ht : Function.Surjective t := by
    apply surjective_of_lTensor_residueField_maximal t
    intro p _
    rw [← baseChange_eq_lTensor]
    apply (injective_iff_surjective_of_finrank_eq_finrank (hr p)).mp
    apply Function.Injective.of_comp (f := g.baseChange p.ResidueField)
    rw [← coe_comp, ← baseChange_comp, he, baseChange_eq_lTensor]
    exact hf p
  rw [← he, range_comp_of_range_eq_top _ (range_eq_top.mpr ht)]

/-- If a directed union is the whole module and the parametrizations have common
fiber dimensions and are injective before and after reduction, each one is onto.
The conclusion does not assume the ambient module is finite. -/
theorem surjective_of_directed_range_of_injective_fibers
    {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, Module.Finite R (V i)] (f : ∀ i, V i →ₗ[R] P)
    (hd : Directed (· ≤ ·) fun i ↦ range (f i)) (hex : ⨆ i, range (f i) = ⊤)
    (hi : ∀ i, Function.Injective (f i))
    (hf : ∀ i (p : Ideal R) [p.IsMaximal], Function.Injective ((f i).lTensor p.ResidueField))
    (hr : ∀ i j (p : Ideal R) [p.IsMaximal],
      finrank p.ResidueField (p.ResidueField ⊗[R] V i) =
      finrank p.ResidueField (p.ResidueField ⊗[R] V j)) (i : ι) :
    Function.Surjective (f i) := by
  rw [← range_eq_top, eq_top_iff, ← hex]
  refine iSup_le fun j ↦ ?_
  obtain ⟨k, hik, hjk⟩ := hd i j
  exact hjk.trans (range_eq_of_le_of_injective_fibers hik (hi k) (hf i) (hr i k)).ge

/-- The fiber dimension of a cokernel when the presentation stays injective after
base change to an arbitrary field. Unlike
`LinearMap.finrank_fiber_quotient_range_add_finrank_fiber`, this does not need
a finite source. -/
theorem finrank_baseChange_quotient_range_add [Module.Finite R B] (f : A →ₗ[R] B)
    (K : Type*) [Field K] [Algebra R K] (hf : Function.Injective (f.lTensor K)) :
    finrank K (K ⊗[R] (B ⧸ range f)) + finrank K (K ⊗[R] A) = finrank K (K ⊗[R] B) := by
  let q := (range f).mkQ
  have he : Function.Exact (f.baseChange K) (q.baseChange K) := by
    rw [baseChange_eq_lTensor, baseChange_eq_lTensor]
    exact lTensor_exact K f.exact_map_mkQ_range (Submodule.mkQ_surjective _)
  have hs : Function.Surjective (q.baseChange K) := by
    rw [baseChange_eq_lTensor]
    exact lTensor_surjective K (Submodule.mkQ_surjective _)
  exact (add_comm _ _).trans (he.finrank_eq_add hf hs).symm

section

variable {ι : Type*} {U V : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, Module.Finite R (V i)]
  (f : ∀ i, U i →ₗ[R] V i) (g : ∀ i, V i →ₗ[R] P)
  (hd : Directed (· ≤ ·) fun i ↦ range (g i)) (hex : ⨆ i, range (g i) = ⊤)
  (he : ∀ i, Function.Exact (f i) (g i))
  {d : PrimeSpectrum R → ℕ}

include hd hex he

section

variable
  (hi : ∀ i (p : Ideal R) [p.IsMaximal], Function.Injective ((f i).lTensor p.ResidueField))
  (hf : ∀ i (p : Ideal R) [p.IsMaximal], Function.Exact ((f i).lTensor p.ResidueField)
    ((g i).lTensor p.ResidueField))
  (hr : ∀ i (p : Ideal R) [hp : p.IsMaximal],
    finrank p.ResidueField (p.ResidueField ⊗[R] V i) =
    d ⟨p, hp.isPrime⟩ + finrank p.ResidueField (p.ResidueField ⊗[R] U i))

include hi hf hr

/-- An exhaustion by images of finite modules whose fiberwise exact presentations
have the same rank difference already stabilizes at each index. -/
theorem surjective_of_directed_range_of_exact_fibers (i : ι) :
    Function.Surjective (g i) := by
  let t (j : ι) := (range (f j)).liftQ (g j) (he j).linearMap_ker_eq.ge
  have ht (j : ι) : range (t j) = range (g j) := Submodule.range_liftQ _ _ _
  have dim (j : ι) (p : Ideal R) [hp : p.IsMaximal] :
      finrank p.ResidueField (p.ResidueField ⊗[R] (V j ⧸ range (f j))) =
        d ⟨p, hp.isPrime⟩ := Nat.add_right_cancel
          ((finrank_baseChange_quotient_range_add (f j) p.ResidueField (hi j p)).trans
          (hr j p))
  rw [← range_eq_top, ← ht, range_eq_top]
  refine surjective_of_directed_range_of_injective_fibers t
    (by simpa only [ht] using hd) (by simpa only [ht] using hex) ?_ ?_
    (fun j k p _ ↦ (dim j p).trans (dim k p).symm) i
  · exact fun j ↦ injective_range_liftQ_of_exact (he j)
  · exact fun j p _ ↦ (exact_lTensor_iff_injective_lTensor_liftQ _
      (he j).linearMap_ker_eq.ge).mp (hf j p)

end

variable
  (hi : ∀ i (p : PrimeSpectrum R), Function.Injective ((f i).lTensor p.asIdeal.ResidueField))
  (hf : ∀ i (p : PrimeSpectrum R), Function.Exact ((f i).lTensor p.asIdeal.ResidueField)
    ((g i).lTensor p.asIdeal.ResidueField))
  (hr : ∀ i (p : PrimeSpectrum R),
    finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] V i) =
    d p + finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] U i))

include hi hf hr

/-- If the presenting modules are finite and the middle terms projective, the
exhausted module is finite projective of the specified rank on every fiber. -/
theorem finite_projective_of_directed_range_of_exact_fibers
    (i : ι) [Module.Finite R (U i)] [Module.Projective R (V i)] :
    Module.Finite R P ∧ Module.Projective R P ∧
      ∀ p : PrimeSpectrum R,
        finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] P) = d p := by
  have hs := surjective_of_directed_range_of_exact_fibers (d := d) f g hd hex he
    (fun j m hm ↦ hi j ⟨m, hm.isPrime⟩) (fun j m hm ↦ hf j ⟨m, hm.isPrime⟩)
    (fun j m hm ↦ hr j ⟨m, hm.isPrime⟩) i
  have hleft := (f i).exists_leftInverse_iff_forall_injective_lTensor_residueField.mpr
    (fun I hI ↦ hi i ⟨I, hI.isPrime⟩)
  obtain ⟨t, ht⟩ := hleft
  have hinj := injective_of_comp_eq_id _ _ ht
  have hright := ((he i).split_tfae hinj hs).out 2 1
  obtain ⟨s, hsg⟩ := hright.mp ⟨t, ht⟩
  refine ⟨Module.Finite.of_surjective _ hs, Module.Projective.of_split _ _ hsg, fun p ↦ ?_⟩
  let e := (he i).linearEquivOfSurjective hs
  rw [← (LinearEquiv.baseChange R p.asIdeal.ResidueField _ _ e).finrank_eq]
  exact Nat.add_right_cancel ((finrank_baseChange_quotient_range_add (f i)
    p.asIdeal.ResidueField (hi i p)).trans (hr i p))

end

end LinearMap
