/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import Mathlib.Order.Filter.Cofinite
public import TauCeti.CategoryTheory.Triangulated.HomologyShortExactSequence

/-!
# Detecting cohomology in a Serre class on the maps of a triangle

For a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X[1]`, the third term is the cofiber of
the first map and the first term is the fiber of the second map. If `P` is a Serre
class, the cohomology of either construction lies in `P` exactly when the corresponding
map on cohomology is an isomorphism modulo `P` in every degree.

The cofiber calculation uses the exact sequence
`0 ⟶ coker Hⁿ(X ⟶ Y) ⟶ Hⁿ(Z) ⟶ ker Hⁿ⁺¹(X ⟶ Y) ⟶ 0` and its naturality in the
triangle. For the fiber we use `Triangle.homologyShortExactSequence` from Tau Ceti.
These two orientations apply respectively to the edges and to the map of differences
defining global sections of a toric diagram.
-/

public section

namespace CategoryTheory.Pretriangulated.Triangle

open Limits

variable {D A : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  [Category* A] [Abelian A] (T : Triangle D) (F : D ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]
  (hT : T ∈ distTriang D) (n : ℤ)

include hT

/-- The cokernel in degree `n` maps to the cohomology of the cofiber, which maps to the
kernel in degree `n + 1` by the connecting morphism. -/
@[expose, implicit_reducible, simps X₁ X₂ X₃]
noncomputable def cofiberHomologySequence : ShortComplex A :=
  ShortComplex.mk
    (cokernel.desc ((F.shift n).map T.mor₁) ((F.shift n).map T.mor₂)
      (F.homologySequence_comp T hT n))
    (kernel.lift ((F.shift (n + 1)).map T.mor₁) (F.homologySequenceδ T n (n + 1) rfl)
      (F.homologySequenceδ_comp T hT n (n + 1) rfl))
    (by ext; simp [F.comp_homologySequenceδ T hT n (n + 1) rfl])

@[reassoc (attr := simp)]
lemma cokernel_π_cofiberHomologySequence_f :
    cokernel.π ((F.shift n).map T.mor₁) ≫ (T.cofiberHomologySequence F hT n).f =
      (F.shift n).map T.mor₂ :=
  cokernel.π_desc _ _ _

@[reassoc (attr := simp)]
lemma cofiberHomologySequence_g_kernel_ι :
    (T.cofiberHomologySequence F hT n).g ≫ kernel.ι ((F.shift (n + 1)).map T.mor₁) =
      F.homologySequenceδ T n (n + 1) rfl :=
  kernel.lift_ι _ _ _

/-- The two adjacent cohomology maps of the first arrow give a short exact sequence
through the cohomology of its cofiber. -/
theorem cofiberHomologySequence_shortExact :
    (T.cofiberHomologySequence F hT n).ShortExact :=
  (F.homologySequence_exact₃ T hT n (n + 1) rfl).shortExact_cokernelDesc_kernelLift _ _
    (F.homologySequence_exact₂ T hT n) (F.homologySequence_exact₁ T hT n (n + 1) rfl)

/-- A morphism of distinguished triangles acts on the two ends by the induced maps
of cokernels and kernels. -/
noncomputable def cofiberHomologySequenceMap {T' : Triangle D} (hT' : T' ∈ distTriang D)
    (φ : T ⟶ T') :
    T.cofiberHomologySequence F hT n ⟶ T'.cofiberHomologySequence F hT' n where
  τ₁ := cokernel.map _ _ ((F.shift n).map φ.hom₁) ((F.shift n).map φ.hom₂)
    (by simp only [← Functor.map_comp, φ.comm₁])
  τ₂ := (F.shift n).map φ.hom₃
  τ₃ := kernel.map _ _ ((F.shift (n + 1)).map φ.hom₁) ((F.shift (n + 1)).map φ.hom₂)
    (by simp only [← Functor.map_comp, φ.comm₁])
  comm₁₂ := by
    rw [← cancel_epi (cokernel.π ((F.shift n).map T.mor₁))]
    simp [← Functor.map_comp, φ.comm₂]
  comm₂₃ := by
    rw [← cancel_mono (kernel.ι ((F.shift (n + 1)).map T'.mor₁))]
    simpa using F.homologySequenceδ_naturality φ n (n + 1) rfl

section

variable {T' : Triangle D} (hT' : T' ∈ distTriang D) (φ : T ⟶ T')

@[simp] lemma cofiberHomologySequenceMap_τ₁ :
    (T.cofiberHomologySequenceMap F hT n hT' φ).τ₁ =
      cokernel.map _ _ ((F.shift n).map φ.hom₁) ((F.shift n).map φ.hom₂)
        (by simp only [← Functor.map_comp, φ.comm₁]) := by rfl

@[simp] lemma cofiberHomologySequenceMap_τ₂ :
    (T.cofiberHomologySequenceMap F hT n hT' φ).τ₂ = (F.shift n).map φ.hom₃ := by rfl

@[simp] lemma cofiberHomologySequenceMap_τ₃ :
    (T.cofiberHomologySequenceMap F hT n hT' φ).τ₃ =
      kernel.map _ _ ((F.shift (n + 1)).map φ.hom₁) ((F.shift (n + 1)).map φ.hom₂)
        (by simp only [← Functor.map_comp, φ.comm₁]) := by rfl

end

@[simp]
lemma cofiberHomologySequenceMap_id :
    T.cofiberHomologySequenceMap F hT n hT (triangleMorphismId T) = 𝟙 _ := by
  ext <;> simp

@[reassoc]
lemma cofiberHomologySequenceMap_comp {T' T'' : Triangle D} (hT' : T' ∈ distTriang D)
    (hT'' : T'' ∈ distTriang D) (φ : T ⟶ T') (ψ : T' ⟶ T'') :
    T.cofiberHomologySequenceMap F hT n hT' φ ≫
      T'.cofiberHomologySequenceMap F hT' n hT'' ψ =
      T.cofiberHomologySequenceMap F hT n hT'' (φ ≫ ψ) := by
  ext
  · rw [← cancel_epi (cokernel.π ((F.shift n).map T.mor₁))]
    simp
  · simp
  · rw [← cancel_mono (kernel.ι ((F.shift (n + 1)).map T''.mor₁))]
    simp

variable (P : ObjectProperty A) [P.IsSerreClass]

/-- At each degree the cofiber belongs to the Serre class precisely when both the
current cokernel and the next kernel belong to it. -/
theorem prop_homology_obj₃_iff :
    P ((F.shift n).obj T.obj₃) ↔
      P (cokernel ((F.shift n).map T.mor₁)) ∧ P (kernel ((F.shift (n + 1)).map T.mor₁)) :=
  P.prop_iff_of_shortExact (T.cofiberHomologySequence_shortExact F hT n)

/-- At each degree the fiber belongs to the Serre class precisely when both the
preceding cokernel and the current kernel belong to it. -/
theorem prop_homology_obj₁_iff :
    P ((F.shift n).obj T.obj₁) ↔
      P (cokernel ((F.shift (n - 1)).map T.mor₂)) ∧ P (kernel ((F.shift n).map T.mor₂)) :=
  P.prop_iff_of_shortExact (T.homologyShortExactSequence_shortExact F hT n)

/-- The cofiber has cohomology in `P` precisely when the first map induces
isomorphisms modulo `P` in every degree. -/
theorem forall_prop_homology_obj₃_iff :
    (∀ i : ℤ, P ((F.shift i).obj T.obj₃)) ↔
      ∀ i : ℤ, P.isoModSerre ((F.shift i).map T.mor₁) := by
  simp_rw [T.prop_homology_obj₃_iff F hT _ P]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ⟨(h i).2, (h (i + 1)).1⟩⟩
  have hk := (h (i - 1)).2
  rw [sub_add_cancel] at hk
  exact ⟨hk, (h i).1⟩

/-- The fiber has cohomology in `P` precisely when the second map induces
isomorphisms modulo `P` in every degree. -/
theorem forall_prop_homology_obj₁_iff :
    (∀ i : ℤ, P ((F.shift i).obj T.obj₁)) ↔
      ∀ i : ℤ, P.isoModSerre ((F.shift i).map T.mor₂) := by
  simp_rw [T.prop_homology_obj₁_iff F hT _ P]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ⟨(h (i - 1)).2, (h i).1⟩⟩
  have hc := (h (i + 1)).1
  rw [add_sub_cancel_right] at hc
  exact ⟨(h i).2, hc⟩

open Filter

omit hT in
private theorem eventually_add_iff (p : ℤ → Prop) (d : ℤ) :
    (∀ᶠ i in cofinite, p (i + d)) ↔ ∀ᶠ i in cofinite, p i := by
  have he : Filter.map (Equiv.addRight d) cofinite = cofinite :=
    le_antisymm (Equiv.addRight d).injective.tendsto_cofinite
      (Equiv.addRight d).surjective.le_map_cofinite
  exact (eventually_map (P := p) (m := Equiv.addRight d)).symm.trans (by rw [he])

/-- The cofiber has cohomology in `P` outside finitely many degrees exactly when
the first map induces isomorphisms modulo `P` outside finitely many degrees.
For the class of zero objects this detects finite cohomological support. -/
theorem eventually_prop_homology_obj₃_iff :
    (∀ᶠ i : ℤ in cofinite, P ((F.shift i).obj T.obj₃)) ↔
      ∀ᶠ i : ℤ in cofinite, P.isoModSerre ((F.shift i).map T.mor₁) := by
  simp_rw [T.prop_homology_obj₃_iff F hT _ P, P.isoModSerre_iff, P.monoModSerre_iff,
    P.epiModSerre_iff]
  rw [eventually_and, eventually_and, and_comm]
  exact and_congr (eventually_add_iff (fun i ↦ P (kernel ((F.shift i).map T.mor₁))) 1) Iff.rfl

/-- The fiber has cohomology in `P` outside finitely many degrees exactly when
the second map induces isomorphisms modulo `P` outside finitely many degrees. -/
theorem eventually_prop_homology_obj₁_iff :
    (∀ᶠ i : ℤ in cofinite, P ((F.shift i).obj T.obj₁)) ↔
      ∀ᶠ i : ℤ in cofinite, P.isoModSerre ((F.shift i).map T.mor₂) := by
  simp_rw [T.prop_homology_obj₁_iff F hT _ P, P.isoModSerre_iff, P.monoModSerre_iff,
    P.epiModSerre_iff]
  rw [eventually_and, eventually_and, and_comm]
  exact and_congr Iff.rfl (eventually_add_iff (fun i ↦ P (cokernel ((F.shift i).map T.mor₂))) (-1))

end CategoryTheory.Pretriangulated.Triangle
