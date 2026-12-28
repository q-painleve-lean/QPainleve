/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Functor
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Support

/-! # Reconstructing a graph presentation -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- When a module is supported on a closed section, its representing
module there can be taken to be its direct image on the base. -/
theorem exists_iso_pushforward_section_iff (s : SplitEpi f) [IsClosedImmersion s.section_]
    (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) :
    Nonempty (M ≅ (pushforward s.section_).obj ((pushforward f).obj M)) ↔
      s.section_.ker ≤ M.annihilator hM := by
  refine ⟨fun ⟨e⟩ ↦ ker_le_annihilator_of_iso_pushforward hM _ e, fun h ↦ ?_⟩
  obtain ⟨N, ⟨e⟩⟩ := (exists_iso_pushforward_iff_ker_le_annihilator hM s.section_).mpr h
  let d := (pushforward f).mapIso e ≪≫ (pushforwardSectionIso f s).app N
  exact ⟨e ≪≫ (pushforward s.section_).mapIso d.symm⟩

/-- Canonical section associated to an invertible direct image with
affine scheme-theoretic support, together with the recovery of the sheaf. -/
theorem exists_section_of_invertible_pushforward (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    [IsAffineHom ((M.annihilator hM).subschemeι ≫ f)]
    (hL : SheafOfModules.isInvertible S ((pushforward f).obj M)) :
    ∃ s : SplitEpi f, s.section_.ker = M.annihilator hM ∧
      Nonempty (M ≅ (pushforward s.section_).obj ((pushforward f).obj M)) := by
  let I := M.annihilator hM
  have := f.isIso_support_of_invertible_pushforward M hM hL
  let s : SplitEpi f := ⟨I.sectionOfIsIso f, I.sectionOfIsIso_comp f⟩
  have : IsClosedImmersion s.section_ := by dsimp [s]; infer_instance
  exact ⟨s, I.ker_sectionOfIsIso f, (f.exists_iso_pushforward_section_iff s M hM).mpr
    (I.ker_sectionOfIsIso f).le⟩

end AlgebraicGeometry.Scheme.Hom
