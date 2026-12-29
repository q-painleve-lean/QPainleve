/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.Saturation.Weight
public import QPainleve.ToricQConnection.Ray.Saturation.Gluing
public import QPainleve.Algebra.QuantumTorus.WeightAction.Finite
public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Index

/-!
# Saturated diagrams on equivariant filtrations

The initial grade on each ray and one finite simultaneous intersection
control both comparisons at any cut. In the presence of local torsion
all the local kernel corrections occur on the saturated side.
-/

public section

open LinearMap Module Submodule Function QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.LocalizedRay

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] {q : Kˣ}
    {a : OrientedTorus o h q →ₐ[K] Module.End K W}
    {v : ι → N} {F : ι → ℤ → Submodule K W} {S : Submodule K W}
    (heq : ∀ i, IsRayEquivariant a (v i) (F i))
    (ha : ∀ i, Antitone (F i)) (he : ∀ i, (⨆ n, F i n) = ⊤)
    (hf : ∀ i, Module.Finite K ((F i 0).Subquotient (F i 1)))
    (hinj : Injective v) (hprim : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    {b : ι → ℤ} (hb : Module.Finite K (intersectionStep F b))
    (c : ι → ℤ) (B : ι → LocalizedRay K R W)
    (hp : ∀ i, LinearMap.range (B i).toTorus = F i (c i))
    (hk : ∀ i, Module.Finite K (ker (B i).toTorus))

local notation "p" => (fun i ↦ LocalizedRay.toTorus (B i))

include heq ha he hf hinj hprim hb hp hk

variable (hs : ∀ l, S ∈ (a l).invtSubmodule)
    (hS : ∀ i, (B i).IsSaturated S)

include hs in
/-- Both subray and quotient ray comparisons have finite defects.
Their indices add, and the index on the subray is the induced diagonal
index plus the local kernel contribution of the original diagram. -/
theorem finite_and_index_restrict_quotient_of_rayEquivariant [Finite ι] :
    let f := gluingDifference (fun i ↦ (hS i).subray.toTorus)
    let g := gluingDifference (fun i ↦ (hS i).quotientRay.toTorus)
    Module.Finite K (ker f) ∧ Module.Finite K ((ι → S) ⧸ range f) ∧
    Module.Finite K (ker g) ∧ Module.Finite K ((ι → W ⧸ S) ⧸ range g) ∧
    (gluingDifference (p)).index = f.index + g.index ∧
    f.index = diagonalIndex (fun i ↦ F i (c i)) S + finrank K (∀ i, ker (B i).toTorus) := by
  have hd := isNoetherian_ker_filtrationDiagonal_of_rayEquivariant
    heq ha (fun _ ↦ inferInstance) hprim (b := b) inferInstance c
  have hc := finite_cokernel_filtrationDiagonal_of_rayEquivariant heq ha he hf hinj hprim c
  rw [filtrationDiagonal_def] at hd hc
  obtain ⟨h₁, h₂⟩ := (finite_defects_gluingDifference_iff (p) _ hp).mpr
    ⟨inferInstance, hc, inferInstance⟩
  let test (P : ι → Submodule K W) :=
    Module.Finite K ((∀ i, S ⧸ (P i).comap S.subtype) ⧸
      range (LinearMap.pi fun i ↦ ((P i).comap S.subtype).mkQ))
  have ht : test (fun i ↦ LinearMap.range (B i).toTorus) := by
    rw [funext hp]
    have hh := finite_cokernel_filtrationDiagonal_comap_of_rayEquivariant
      heq hs ha he (fun _ ↦ inferInstance) hinj hprim c
    rw [filtrationDiagonal_def] at hh
    exact hh
  unfold test at ht
  obtain ⟨h₃, h₄, h₅, h₆, h₇⟩ := finite_and_index_gluingDifference_restrict_quotient B hS
  refine ⟨h₃, h₄, h₅, h₆, h₇, ?_⟩
  rw [index_gluingDifference_restrict, funext hp]

omit hk in
include hs in
/-- The quotient ray comparison computes exactly the ambient diagonal
index minus the index on the invariant subspace. Neither side of this
formula requires injective ambient restrictions. -/
theorem index_quotientRay_of_rayEquivariant [Finite ι] :
    (gluingDifference (fun i ↦ (hS i).quotientRay.toTorus)).index =
      (filtrationDiagonal F c).index - diagonalIndex (fun i ↦ F i (c i)) S := by
  have ee := (finite_defects_and_index_map_of_rayEquivariant
    heq hs ha he hf hinj hprim hb c).2.2
  simp only [IsSaturated.toTorus_quotientRay]
  refine (index_gluingDifference_mapQ (fun i ↦ (B i).vertexToTorus 0) S).trans (Eq.trans ?_ ee)
  exact congrArg (fun P : ι → Submodule K W ↦
    (LinearMap.pi fun i ↦ ((P i).map S.mkQ).mkQ).index)
    (funext fun i ↦ by rw [vertexToTorus_zero, hp])

variable [Fintype ι] (hedge : ∀ i, (B i).FiniteEdges)
    (w : ι → ℤ) (hw : ∀ i, 0 < w i) (hq : ¬ IsOfFinOrder (q : K))

include hedge hw hq

include hs in
/-- Over the infinite-order locus a strict degree cut detects exactly
the nonzero proper invariant subspaces. -/
theorem sum_mul_multiplicity_subray_mem_Ioo_iff_of_rayEquivariant :
    ∑ i, w i * (hS i).subray.multiplicity ∈ Set.Ioo 0 (∑ i, w i * (B i).multiplicity) ↔
      S ≠ ⊥ ∧ S ≠ ⊤ := by
  obtain ⟨h₁, -, h₂, -⟩ :=
    finite_and_index_restrict_quotient_of_rayEquivariant heq ha he hf hinj hprim hb c B hp hk hs hS
  have ht (m : Ideal K) [m.IsMaximal] : ¬ IsOfFinOrder (algebraMap K m.ResidueField (q : K)) :=
    mt (Function.Injective.isOfFinOrder_iff (f := (algebraMap K m.ResidueField).toMonoidHom)
      (algebraMap K m.ResidueField).injective).mp hq
  have hv := finite_submodule_iff_eq_bot_of_invariant hs ht
  have hx := finite_quotient_iff_eq_top_of_invariant hs ht
  exact sum_mul_multiplicity_subray_mem_Ioo_iff B hS hedge w hw
    (fun h ↦ subsingleton_iff_eq_bot.mpr (hv.mp h))
    (fun h ↦ Submodule.Quotient.subsingleton_iff.mpr (hx.mp h))

/-- Test stability entirely on saturated ray quotients. The lower bound
is the original diagonal index (one in the point-sheaf application),
and the strict degree inequalities replace properness tests on the torus. -/
theorem isIndexStable_iff_quotientRay
    (hsat : ∀ U : Submodule K W, (∀ l, U ∈ (a l).invtSubmodule) →
      ∀ i, (B i).IsSaturated U) :
    IsIndexStable (fun l ↦ a l) (fun i ↦ F i (c i)) ↔
      ∀ (U : Submodule K W) (hu : ∀ l, U ∈ (a l).invtSubmodule),
      ∑ i, w i * (hsat U hu i).subray.multiplicity ∈ Set.Ioo 0 (∑ i, w i * (B i).multiplicity) →
        (filtrationDiagonal F c).index ≤
          (gluingDifference (fun i ↦ (hsat U hu i).quotientRay.toTorus)).index := by
  rw [isIndexStable_iff_of_rayEquivariant heq ha he hf hinj hprim hb]
  have hdeg (U : Submodule K W) (hu : ∀ l, U ∈ (a l).invtSubmodule) :=
    sum_mul_multiplicity_subray_mem_Ioo_iff_of_rayEquivariant heq ha he hf hinj hprim hb c B
      hp hk hu (hsat U hu) hedge w hw hq
  have hind (U : Submodule K W) (hu : ∀ l, U ∈ (a l).invtSubmodule) :=
    index_quotientRay_of_rayEquivariant heq ha he hf hinj hprim hb c B hp hu (hsat U hu)
  constructor
  · intro h U hu hd
    obtain ⟨hb₀, ht⟩ := (hdeg U hu).mp hd
    rw [hind U hu, le_sub_self_iff]
    exact h U hb₀ ht hu
  · intro h U hb₀ ht hu
    have hi := h U hu ((hdeg U hu).mpr ⟨hb₀, ht⟩)
    rwa [hind U hu, le_sub_self_iff] at hi

end QPainleve.ToricQConnection.LocalizedRay
