/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Horizontal.Basic
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Isomorphism
import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear

/-!
# Rigidity of glued maps induced by regular horizontal maps

Stability makes a nonzero horizontal map an isomorphism on the chart.
The possible remaining obstruction on the gluing is detected by the
colength of just one leg. Proportionality does not need any hypotheses
on the edge maps, including injectivity.
-/

public section

open CategoryTheory AlgebraicGeometry QPainleve.DirectSum QPainleve.DirectSum.Gluing

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

attribute [local instance] Scheme.Modules.sectionsBaseModule

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    {A B : RationalDifferenceConnection σ} {U : X.Opens}
    {k : Type u} [Field k] [X.Over (Spec (.of k))]
    {K K' : Type*} [AddCommGroup K] [Module k K] [AddCommGroup K'] [Module k K']
    {l r : K →ₗ[k] Γ(A.bundle.obj, U)} {l' r' : K' →ₗ[k] Γ(B.bundle.obj, U)}

local notation "H" => A.bundle.obj.presheaf.obj (Opposite.op U)
local notation "H'" => B.bundle.obj.presheaf.obj (Opposite.op U)
local notation "V" => (fun _ : ℤ ↦ ↥H)
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "V'" => (fun _ : ℤ ↦ ↥H')
local notation "L'" => (fun _ : ℤ ↦ l')
local notation "D'" => (fun _ : ℤ ↦ r')
local notation "ι" => vertex V id (· + 1) L D
local notation "ι'" => vertex V' id (· + 1) L' D'
local notation "W" => Gluing V id (· + 1) L D
local notation "W'" => Gluing V' id (· + 1) L' D'

private theorem ne_zero_of_app_vertex {g : W →ₗ[k] W'} (hg : g ≠ 0) {f : A ⟶ B}
    (h : ∀ i s, g (ι i s) = ι' i (f.hom.hom.hom.app U s)) : f ≠ 0 := by
  intro he
  have he' : f.hom.hom.hom = 0 := by
    let T := forgetBundle σ ⋙ ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)
    exact (congrArg T.map he).trans (T.map_zero _ _)
  apply hg
  apply QPainleve.DirectSum.Gluing.hom_ext V id (· + 1) L D
  intro i s
  rw [h, he', Scheme.Modules.Hom.zero_app]
  exact map_zero (ι' i)

variable [IsProper (X ↘ Spec (.of k))] [IsLocallyNoetherian X] [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) (hA : A.HasNonpositiveInvariantDegrees k hX)
    (hB : B.HasNonpositiveInvariantDegrees k hX)
    (hr : A.bundle.rank (genericPoint X) ≤ B.bundle.rank (genericPoint X))
    (hd : 0 < degree k A.bundle) (hle : degree k B.bundle ≤ degree k A.bundle)

include hA hB hr hd hle

/-- For stable connections, a nonzero glued map arising from a regular
horizontal map is bijective precisely when the two left legs have the
same colength. In particular a mismatch precludes an isomorphism even
though the map on every vertex is an isomorphism. -/
theorem bijective_iff_length_quotient_eq_of_app_vertex
    {g : W →ₗ[k] W'} (hg : g ≠ 0) {f : A ⟶ B}
    (h : ∀ i s, g (ι i s) = ι' i (f.hom.hom.hom.app U s))
    (hi' : ∀ i, Function.Injective (ι' i))
    (hf : Module.length k (↥H ⧸ LinearMap.range l) ≠ ⊤) :
    Function.Bijective g ↔
      Module.length k (↥H ⧸ LinearMap.range l) = Module.length k (↥H' ⧸ LinearMap.range l') := by
  have := isIso_of_hasNonpositiveInvariantDegrees k hX hA hB hr hd hle f
    (ne_zero_of_app_vertex hg h)
  let T := forgetBundle σ ⋙ ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)
  have : IsIso f.hom.hom.hom := T.map_isIso f
  let e : ↥H ≃ₗ[k] ↥H' :=
    LinearEquiv.ofBijective
      (((Scheme.Modules.sectionsBasePresheafFunctor k).map f.hom.hom.hom).app (Opposite.op U)).hom
      (ConcreteCategory.bijective_of_isIso _)
  simpa only [forall_const] using
    bijective_iff_length_quotient_eq g (fun _ ↦ e) h hi' (fun _ ↦ hf)

variable [IsAlgClosed k] [σ.hom.IsOver (Spec (.of k))]

/-- Every regular horizontal action on the gluing is a unique scalar
multiple of any fixed nonzero one. With the identity this gives scalarity
of endomorphisms on the entire gluing, including its torsion. -/
theorem existsUnique_smul_eq_of_app_vertex
    {g : W →ₗ[k] W'} (hg : g ≠ 0) {f : A ⟶ B}
    (h : ∀ i s, g (ι i s) = ι' i (f.hom.hom.hom.app U s))
    {g' : W →ₗ[k] W'} {f' : A ⟶ B}
    (h' : ∀ i s, g' (ι i s) = ι' i (f'.hom.hom.hom.app U s)) :
    ∃! c : k, c • g = g' := by
  obtain ⟨c, hc, -⟩ := existsUnique_smul_eq_of_horizontal k hX hA hB hr hd hle f
    (ne_zero_of_app_vertex hg h) f'
  have he : c • g = g' := by
    apply QPainleve.DirectSum.Gluing.hom_ext V id (· + 1) L D
    intro i s
    have hr := congrArg (fun u ↦ ((Scheme.Modules.sectionsBasePresheafFunctor k).map u).app
      (Opposite.op U)) hc
    rw [Functor.map_smul, NatTrans.app_smul] at hr
    rw [LinearMap.smul_apply, h, h', ← map_smul]
    exact congrArg (ι' i) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hr) s)
  exact ⟨c, he, fun d hd ↦ smul_left_injective k hg (hd.trans he.symm)⟩

/-- Further linear equations, such as flag conditions, can be imposed on
the glued maps without changing the rank bound. -/
theorem rank_le_one_of_app_vertex (S : Submodule k (W →ₗ[k] W'))
    (hs : ∀ g ∈ S, ∃ f : A ⟶ B, ∀ i s, g (ι i s) = ι' i (f.hom.hom.hom.app U s)) :
    Module.rank k S ≤ 1 := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · simp
  obtain ⟨g, hg⟩ := exists_ne (0 : S)
  obtain ⟨f, h⟩ := hs g g.property
  refine rank_le_one g fun g' ↦ ?_
  obtain ⟨f', h'⟩ := hs g' g'.property
  obtain ⟨c, hc, -⟩ := existsUnique_smul_eq_of_app_vertex hX hA hB hr hd hle
    (show g.val ≠ 0 from fun e ↦ hg (Subtype.ext e)) h h'
  exact ⟨c, Subtype.ext hc⟩

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
