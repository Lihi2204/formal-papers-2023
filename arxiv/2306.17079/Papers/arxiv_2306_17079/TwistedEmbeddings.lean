module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Embeddings and hyperplanes
   of the Lie incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$", arXiv:2306.17079 (v2),
   https://arxiv.org/abs/2306.17079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17079.FlagHyperplanes
public import Papers.arxiv_2306_17079.MatrixCore

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Ring

/-!
# Natural, Twisted, and Unified Projective Embeddings of $A_{n,\{1,n\}}(\mathbb{F})$

This file constructs the natural embedding $\varepsilon_{\mathrm{nat}}$, the automorphism-twisted
embeddings $\varepsilon_\sigma$ ($\sigma \neq \mathrm{id}_{\mathbb{F}}$), and the unified family
$\{\varepsilon_\sigma\}_{\sigma \in \mathrm{Aut}(\mathbb{F})}$ of projective embeddings of the Lie
flag geometry $A_{n,\{1,n\}}(\mathbb{F})$ ($n \ge 2$), establishes their dimensions,
`EmbeddingIso` equivalences, and rank-one pure-tensor characterizations under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_17079.unifiedSubmodule`,
  `Papers.arxiv_2306_17079.unifiedEmbedding`,
  `Papers.arxiv_2306_17079.naturalEmbedding`,
  `Papers.arxiv_2306_17079.twistedEmbedding`: the unified, natural, and twisted projective
  embeddings of `lieFlagGeometry n hn F`, their dimensions, and `EmbeddingIso` equivalences.
* `Papers.arxiv_2306_17079.rank_coe_rep_unifiedEmbedding`,
  `Papers.arxiv_2306_17079.rank_coe_rep_naturalEmbedding`,
  `Papers.arxiv_2306_17079.rank_rep_twistedEmbedding`,
  `Papers.arxiv_2306_17079.mem_range_naturalEmbedding_iff`: rank-one image characterization of the
  natural and twisted embeddings.

## Source correspondence

* Section 1.1.2 (`\label{veS}`, lines 95–109): `naturalEmbedding`, `twistedEmbedding`,
  `projDim_twistedEmbedding_eq_add_one`.
* Section 1.4 (`\label{Main sec}`, lines 183–184): `unifiedSubmodule`, `unifiedEmbedding`,
  `embeddingIso_unifiedEmbedding_refl`, `embeddingIso_unifiedEmbedding_of_ne_refl`.
-/

public section

namespace Papers.arxiv_2306_17079

open scoped LinearAlgebra.Projectivization Matrix

universe u

/-! ### Ambient twisted pure-tensor point map and linear-equivalence transport -/

section AmbientTwistedMap

variable {n : ℕ} {F : Type u} [Field F]

/-- Nonvanishing of a twisted pure-tensor matrix `x^σ ⊗ α` for nonzero vectors `x` and `α`. -/
theorem rankOneMatrix_vecMap_ne_zero {x α : StdVec n F} (hx : x ≠ 0) (hα : α ≠ 0) (σ : F ≃+* F) :
    rankOneMatrix (vecMap σ.toRingHom x) α ≠ 0 :=
  rankOneMatrix_eq_zero_iff.not.mpr (not_or.mpr ⟨(vecMap_eq_zero_iff _).not.mpr hx, hα⟩)

private noncomputable def ambientTwistedMap (σ : F ≃+* F) (P : PointHyperplaneFlag n F) :
    ℙ F (Matrix (Fin (n + 1)) (Fin (n + 1)) F) :=
  let h := exists_vec_kerHyperplane P.isHyperplane
  Projectivization.mk F (rankOneMatrix (vecMap σ.toRingHom P.point.rep) h.choose)
    (rankOneMatrix_vecMap_ne_zero P.point.rep_ne_zero h.choose_spec.1 σ)

private lemma ambientTwistedMap_mkOfVec (σ : F ≃+* F) {x α : StdVec n F}
    (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0) :
    ambientTwistedMap σ (PointHyperplaneFlag.mkOfVec hx hα hinc) =
      Projectivization.mk F (rankOneMatrix (vecMap σ.toRingHom x) α)
        (rankOneMatrix_vecMap_ne_zero hx hα σ) := by
  let P := PointHyperplaneFlag.mkOfVec hx hα hinc
  let h := exists_vec_kerHyperplane P.isHyperplane
  change Projectivization.mk F (rankOneMatrix (vecMap σ.toRingHom P.point.rep) h.choose) _ = _
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F x hx
  obtain ⟨d, hd⟩ := (kerHyperplane_eq_iff hα h.choose_spec.1).mp h.choose_spec.2
  refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨σ (c : F) * (d : F), ?_⟩
  have hrep : P.point.rep = c • x := by rw [PointHyperplaneFlag.mkOfVec_point, ← hc]
  rw [hrep, hd, Units.smul_def, Units.smul_def, vecMap_smul, rankOneMatrix_smul_left,
    rankOneMatrix_smul_right, smul_smul]; rfl

private lemma ambientTwistedMap_injective (σ : F ≃+* F) :
    Function.Injective (ambientTwistedMap σ : PointHyperplaneFlag n F → _) := by
  intro P Q hPQ
  obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  obtain ⟨y, β, hy, hβ, hinc', rfl⟩ := Q.exists_vec_rep
  rw [ambientTwistedMap_mkOfVec, ambientTwistedMap_mkOfVec] at hPQ
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hPQ
  rw [Units.smul_def] at hu
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
  have hσi₀ : σ (x i₀) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hi₀
  have hentry : ∀ i j, (u : F) * (σ (y i) * β j) = σ (x i) * α j := fun i j ↦ by
    simpa [rankOneMatrix_apply] using congr_fun (congr_fun hu i) j
  have hβj₀ : β j₀ ≠ 0 := fun h0 ↦ mul_ne_zero hσi₀ hj₀ <| by
    have h := hentry i₀ j₀; rw [h0, mul_zero, mul_zero] at h; exact h.symm
  have hyi₀ : σ (y i₀) ≠ 0 := fun h0 ↦ mul_ne_zero hσi₀ hj₀ <| by
    have h := hentry i₀ j₀; rw [h0, zero_mul, mul_zero] at h; exact h.symm
  let cS : F := σ.symm ((u : F) * β j₀ * (α j₀)⁻¹)
  have hc0 : cS ≠ 0 := (map_ne_zero_iff σ.symm σ.symm.injective).mpr
    (mul_ne_zero (mul_ne_zero u.ne_zero hβj₀) (inv_ne_zero hj₀))
  let dS : F := (u : F) * σ (y i₀) * (σ (x i₀))⁻¹
  have hd0 : dS ≠ 0 := mul_ne_zero (mul_ne_zero u.ne_zero hyi₀) (inv_ne_zero hσi₀)
  refine (PointHyperplaneFlag.mkOfVec_eq_iff hx hy hα hβ hinc hinc').mpr
    ⟨(Units.mk0 cS hc0)⁻¹, (Units.mk0 dS hd0)⁻¹, ?_, ?_⟩
  · ext i
    have hxeq : x i = cS * y i := σ.injective <| by
      rw [map_mul, show σ cS = (u : F) * β j₀ * (α j₀)⁻¹ from σ.apply_symm_apply _]
      calc σ (x i) = (σ (x i) * α j₀) * (α j₀)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hj₀, mul_one]
        _ = ((u : F) * (σ (y i) * β j₀)) * (α j₀)⁻¹ := by rw [← hentry i j₀]
        _ = (u : F) * β j₀ * (α j₀)⁻¹ * σ (y i) := by ring
    simp [Units.smul_def, hxeq, inv_mul_cancel_left₀ hc0]
  · ext j
    have hαeq : α j = dS * β j := by
      calc α j = (σ (x i₀))⁻¹ * (σ (x i₀) * α j) := by
            rw [← mul_assoc, inv_mul_cancel₀ hσi₀, one_mul]
        _ = (σ (x i₀))⁻¹ * ((u : F) * (σ (y i₀) * β j)) := by rw [← hentry i₀ j]
        _ = dS * β j := by dsimp [dS]; ring
    simp [Units.smul_def, hαeq, inv_mul_cancel_left₀ hd0]

private lemma ambientTwistedMap_map_line (hn : 2 ≤ n) (σ : F ≃+* F)
    {S : Set (PointHyperplaneFlag n F)} (hS : S ∈ (lieFlagGeometry n hn F).lines) :
    IsProjLine F (ambientTwistedMap σ '' S) := by
  rcases (mem_lieFlagGeometry_lines_iff hn).mp hS with
      ⟨ℓ, H, hℓ, hH, hℓH, rfl⟩ | ⟨p, L, hL, hpL, rfl⟩
  · obtain ⟨α, hα, rfl⟩ := exists_vec_kerHyperplane hH
    obtain ⟨p₁, p₂, hp₁, hp₂, h12⟩ := exists_two_points_of_finrank_ge_two (S := ℓ) (by omega)
    have hℓ_eq := joinLine_eq_of_finrank_eq_two hℓ hp₁ hp₂ h12
    let x₁ := p₁.rep; let x₂ := p₂.rep
    have hx₁ : x₁ ≠ 0 := p₁.rep_ne_zero; have hx₂ : x₂ ≠ 0 := p₂.rep_ne_zero
    have hinc₁ : α ⬝ᵥ x₁ = 0 := (mem_kerHyperplane_iff hα).mp (hℓH hp₁)
    have hinc₂ : α ⬝ᵥ x₂ = 0 := (mem_kerHyperplane_iff hα).mp (hℓH hp₂)
    let P₁ := PointHyperplaneFlag.mkOfVec hx₁ hα hinc₁
    let P₂ := PointHyperplaneFlag.mkOfVec hx₂ hα hinc₂
    have hP12 : P₁ ≠ P₂ := fun h ↦ h12
      (p₁.mk_rep.symm.trans ((congrArg PointHyperplaneFlag.point h).trans p₂.mk_rep))
    refine ⟨ambientTwistedMap σ P₁, ambientTwistedMap σ P₂,
      (ambientTwistedMap_injective σ).ne hP12, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨P, ⟨hpP, hHP⟩, rfl⟩
      have hx_in : P.point.rep ∈ (F ∙ x₁) ⊔ (F ∙ x₂) := by
        rw [← Projectivization.submodule_eq p₁, ← Projectivization.submodule_eq p₂,
          ← Projectivization.submodule_joinLine, ← hℓ_eq]
        exact (Projectivization.Subspace.mem_submodule_iff ℓ P.point.rep_ne_zero).mpr
          (P.point.mk_rep.symm ▸ hpP)
      obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hx_in
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      have hincP : α ⬝ᵥ P.point.rep = 0 := (mem_kerHyperplane_iff hα).mp (hHP ▸ P.incident)
      have hP_eq : P = PointHyperplaneFlag.mkOfVec P.point.rep_ne_zero hα hincP := by
        ext1 <;> [exact P.point.mk_rep.symm; exact hHP]
      dsimp only [P₁, P₂]
      rw [hP_eq, ambientTwistedMap_mkOfVec, ambientTwistedMap_mkOfVec, ambientTwistedMap_mkOfVec,
        SetLike.mem_coe,
        ← Projectivization.Subspace.mem_submodule_iff _
          (rankOneMatrix_vecMap_ne_zero P.point.rep_ne_zero hα σ),
        Projectivization.submodule_joinLine, Projectivization.submodule_mk,
        Projectivization.submodule_mk]
      have hmat : rankOneMatrix (vecMap σ.toRingHom P.point.rep) α =
          σ a • rankOneMatrix (vecMap σ.toRingHom x₁) α +
            σ b • rankOneMatrix (vecMap σ.toRingHom x₂) α := by
        rw [← hsum, vecMap_add, vecMap_smul, vecMap_smul, rankOneMatrix_add_left,
          rankOneMatrix_smul_left, rankOneMatrix_smul_left]; rfl
      rw [hmat]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    · intro z hz
      induction z using Projectivization.ind with | h W hW =>
      dsimp only [P₁, P₂] at hz
      rw [ambientTwistedMap_mkOfVec, ambientTwistedMap_mkOfVec, SetLike.mem_coe,
        ← Projectivization.Subspace.mem_submodule_iff _ hW,
        Projectivization.submodule_joinLine, Projectivization.submodule_mk,
        Projectivization.submodule_mk] at hz
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨v, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      let x : StdVec n F := σ.symm u • x₁ + σ.symm v • x₂
      have hmat : u • rankOneMatrix (vecMap σ.toRingHom x₁) α +
          v • rankOneMatrix (vecMap σ.toRingHom x₂) α =
          rankOneMatrix (vecMap σ.toRingHom x) α := by
        simp [x, vecMap_add, vecMap_smul, rankOneMatrix_add_left, rankOneMatrix_smul_left]
      have hx : x ≠ 0 := fun h0 ↦ hW (by rw [hmat, h0, vecMap_zero, rankOneMatrix_zero_left])
      have hinc : α ⬝ᵥ x = 0 := by simp [x, dotProduct_add, dotProduct_smul, hinc₁, hinc₂]
      have hxℓ : Projectivization.mk F x hx ∈ ℓ := by
        rw [hℓ_eq, ← Projectivization.Subspace.mem_submodule_iff _ hx,
          Projectivization.submodule_joinLine, Projectivization.submodule_eq p₁,
          Projectivization.submodule_eq p₂]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      refine ⟨PointHyperplaneFlag.mkOfVec hx hα hinc, ⟨hxℓ, rfl⟩, ?_⟩
      rw [ambientTwistedMap_mkOfVec]
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ hW).mpr ⟨1, by rw [one_smul, hmat]⟩
  · let eDual : Module.Dual F (StdVec n F) ≃ₗ[F] StdVec n F :=
      (dotProductEquiv F (Fin (n + 1))).symm
    let U : Submodule F (StdVec n F) := L.dualAnnihilator.submodule.map eDual.toLinearMap
    have hU_mem : ∀ {α : StdVec n F} (hα : α ≠ 0), L ≤ kerHyperplane α hα ↔ α ∈ U := by
      intro α hα
      rw [kerHyperplane_eq_hyperplaneOfDualPoint,
        ← Projectivization.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
        dualAnnihilator_hyperplaneOfDualPoint, Projectivization.Subspace.span_le_subspace_iff,
        Set.singleton_subset_iff, SetLike.mem_coe, ← Projectivization.Subspace.mem_submodule_iff
          L.dualAnnihilator (dotProductEquiv_ne_zero hα)]
      exact ⟨fun h ↦ ⟨_, h, eDual.apply_symm_apply α⟩, fun ⟨φ, hφ, hEq⟩ ↦ by
        have hEq' : φ = dotProductEquiv F (Fin (n + 1)) α := by
          rw [← hEq]; exact (eDual.symm_apply_apply φ).symm
        exact hEq' ▸ hφ⟩
    have hU2 : Module.finrank F U = 2 := by
      have hfin := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator L
      have heq : Module.finrank F U = Module.finrank F L.dualAnnihilator.submodule :=
        LinearEquiv.finrank_map_eq eDual L.dualAnnihilator.submodule
      rw [finrank_stdVec, hL, ← heq] at hfin; omega
    let b := Module.finBasisOfFinrankEq F U hU2
    let α₁ : StdVec n F := (b 0 : StdVec n F); let α₂ : StdVec n F := (b 1 : StdVec n F)
    have hα₁ : α₁ ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
    have hα₂ : α₂ ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 1)
    let x := p.rep; have hx : x ≠ 0 := p.rep_ne_zero
    have hinc₁ : α₁ ⬝ᵥ x = 0 := (mem_kerHyperplane_iff hα₁).mp ((hU_mem hα₁).mpr (b 0).2 hpL)
    have hinc₂ : α₂ ⬝ᵥ x = 0 := (mem_kerHyperplane_iff hα₂).mp ((hU_mem hα₂).mpr (b 1).2 hpL)
    let P₁ := PointHyperplaneFlag.mkOfVec hx hα₁ hinc₁
    let P₂ := PointHyperplaneFlag.mkOfVec hx hα₂ hinc₂
    have hP12 : P₁ ≠ P₂ := fun h ↦ by
      obtain ⟨c, hc⟩ :=
        (kerHyperplane_eq_iff hα₁ hα₂).mp (congrArg PointHyperplaneFlag.hyperplane h)
      have hrepr := congrArg (fun u ↦ b.repr u 1) (Subtype.ext hc.symm : (c : F) • b 0 = b 1)
      simp at hrepr
    refine ⟨ambientTwistedMap σ P₁, ambientTwistedMap σ P₂,
      (ambientTwistedMap_injective σ).ne hP12, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨P, ⟨hpP, hLP⟩, rfl⟩
      obtain ⟨α, hα, hHP⟩ := exists_vec_kerHyperplane P.isHyperplane
      have hαU : α ∈ U := (hU_mem hα).mp (hHP ▸ hLP)
      have hval : (b.repr ⟨α, hαU⟩ 0) • α₁ + (b.repr ⟨α, hαU⟩ 1) • α₂ = α := by
        have hbu := b.sum_repr ⟨α, hαU⟩; rw [Fin.sum_univ_two] at hbu
        exact congrArg Subtype.val hbu
      have hinc : α ⬝ᵥ x = 0 := (mem_kerHyperplane_iff hα).mp (hHP ▸ hpP ▸ P.incident)
      have hP_eq : P = PointHyperplaneFlag.mkOfVec hx hα hinc := by
        ext1 <;> [exact hpP.trans p.mk_rep.symm; exact hHP]
      dsimp only [P₁, P₂]
      rw [hP_eq, ambientTwistedMap_mkOfVec, ambientTwistedMap_mkOfVec, ambientTwistedMap_mkOfVec,
        SetLike.mem_coe,
        ← Projectivization.Subspace.mem_submodule_iff _ (rankOneMatrix_vecMap_ne_zero hx hα σ),
        Projectivization.submodule_joinLine, Projectivization.submodule_mk,
        Projectivization.submodule_mk, ← hval, rankOneMatrix_add_right, rankOneMatrix_smul_right,
        rankOneMatrix_smul_right]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    · intro z hz
      induction z using Projectivization.ind with | h W hW =>
      dsimp only [P₁, P₂] at hz
      rw [ambientTwistedMap_mkOfVec, ambientTwistedMap_mkOfVec, SetLike.mem_coe,
        ← Projectivization.Subspace.mem_submodule_iff _ hW,
        Projectivization.submodule_joinLine, Projectivization.submodule_mk,
        Projectivization.submodule_mk] at hz
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      let α : StdVec n F := c₁ • α₁ + c₂ • α₂
      have hmat : c₁ • rankOneMatrix (vecMap σ.toRingHom x) α₁ +
          c₂ • rankOneMatrix (vecMap σ.toRingHom x) α₂ =
          rankOneMatrix (vecMap σ.toRingHom x) α := by
        simp [α, rankOneMatrix_add_right, rankOneMatrix_smul_right]
      have hα : α ≠ 0 := fun h0 ↦ hW (by rw [hmat, h0, rankOneMatrix_zero_right])
      have hLα : L ≤ kerHyperplane α hα :=
        (hU_mem hα).mpr (U.add_mem (U.smul_mem c₁ (b 0).2) (U.smul_mem c₂ (b 1).2))
      have hinc : α ⬝ᵥ x = 0 := (mem_kerHyperplane_iff hα).mp (hLα hpL)
      refine ⟨PointHyperplaneFlag.mkOfVec hx hα hinc, ⟨p.mk_rep, hLα⟩, ?_⟩
      rw [ambientTwistedMap_mkOfVec]
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ hW).mpr ⟨1, by rw [one_smul, hmat]⟩

private lemma map_joinLine_eq {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁]
    [AddCommGroup W₂] [Module F W₂] {f : W₁ →ₗ[F] W₂} (hf : Function.Injective f)
    (p q : ℙ F W₁) :
    Projectivization.Subspace.map f hf (Projectivization.joinLine p q) =
      Projectivization.joinLine (Projectivization.map f hf p) (Projectivization.map f hf q) := by
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_map, Projectivization.submodule_joinLine,
    Projectivization.submodule_joinLine, Submodule.map_sup]
  have hpt : ∀ r : ℙ F W₁, r.submodule.map f = (Projectivization.map f hf r).submodule := fun r ↦ by
    conv_rhs => rw [← r.mk_rep]
    rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_eq,
      LinearMap.map_span, Set.image_singleton]
  rw [hpt p, hpt q]

private lemma submoduleLift_isProjLine {W : Type*} [AddCommGroup W] [Module F W]
    {U : Submodule F W} {f : PointHyperplaneFlag n F → ℙ F U}
    {g : PointHyperplaneFlag n F → ℙ F W}
    (hfg : ∀ P, Projectivization.map U.subtype U.injective_subtype (f P) = g P)
    {hn : 2 ≤ n} {S : Set (PointHyperplaneFlag n F)} (hS : S ∈ (lieFlagGeometry n hn F).lines)
    (hg_inj : Function.Injective g) (hg_line : IsProjLine F (g '' S)) :
    IsProjLine F (f '' S) := by
  obtain ⟨P₁, hP₁, P₂, hP₂, h12⟩ := (lieFlagGeometry n hn F).two_le_line S hS
  have hf_inj : Function.Injective f := fun A B hAB ↦ hg_inj (by rw [← hfg A, ← hfg B, hAB])
  obtain ⟨r, s, hrs, hEq⟩ := hg_line
  have hg_join : g '' S = (Projectivization.joinLine (g P₁) (g P₂) : Set (ℙ F W)) := by
    have hp₁L : g P₁ ∈ Projectivization.joinLine r s := SetLike.mem_coe.mp (hEq ▸ ⟨P₁, hP₁, rfl⟩)
    have hp₂L : g P₂ ∈ Projectivization.joinLine r s := SetLike.mem_coe.mp (hEq ▸ ⟨P₂, hP₂, rfl⟩)
    have hsub := Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone
        (Projectivization.joinLine_le_iff.mpr ⟨hp₁L, hp₂L⟩))
      ((Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr (hg_inj.ne h12)).trans
        (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hrs).symm)
    rw [hEq, Projectivization.Subspace.submodule.injective hsub]
  refine ⟨f P₁, f P₂, hf_inj.ne h12, ?_⟩
  apply Set.image_injective.mpr (Projectivization.map_injective U.subtype U.injective_subtype)
  have himg : Projectivization.map U.subtype U.injective_subtype '' (f '' S) = g '' S := by
    rw [← Set.image_comp]; exact Set.image_congr fun P _ ↦ hfg P
  rw [himg, hg_join, ← hfg P₁, ← hfg P₂, ← map_joinLine_eq U.injective_subtype]
  ext z; simp only [Set.mem_image, SetLike.mem_coe, Projectivization.Subspace.mem_map_iff]

private noncomputable def mapLinearEquiv {P : Type*} {Γ : PointLineGeometry P}
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂] [Module F W₂]
    (ε : ProjEmbedding Γ F W₁) (e : W₁ ≃ₗ[F] W₂) : ProjEmbedding Γ F W₂ where
  toFun p := Projectivization.map e.toLinearMap e.injective (ε p)
  injective := (Projectivization.map_injective e.toLinearMap e.injective).comp ε.injective
  span_range := by
    let S := Projectivization.Subspace.span
      (Set.range fun p ↦ Projectivization.map e.toLinearMap e.injective (ε p))
    have htop : (⊤ : Projectivization.Subspace F W₁) ≤
        Projectivization.Subspace.comap e.toLinearMap e.injective S := by
      rw [← ε.span_range, Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨p, rfl⟩
      exact (Projectivization.Subspace.mem_comap_iff e.toLinearMap e.injective S).mpr
        (Projectivization.Subspace.subset_span _ ⟨p, rfl⟩)
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule.map_top, eq_top_iff]
    intro w _
    by_cases hw : w = 0
    · subst hw; exact zero_mem _
    · have hv : e.symm w ≠ 0 := map_zero e.symm ▸ e.symm.injective.ne hw
      have htop_mem : Projectivization.mk F (e.symm w) hv ∈ (⊤ : Projectivization.Subspace F W₁) :=
        (Projectivization.Subspace.mem_submodule_iff ⊤ hv).mp (by simp)
      have hmem := htop htop_mem
      rw [Projectivization.Subspace.mem_comap_iff, Projectivization.map_mk,
        ← Projectivization.Subspace.mem_submodule_iff S] at hmem
      simpa using hmem
  map_line ℓ hℓ := by
    obtain ⟨p, q, hpq, hEq⟩ := ε.map_line ℓ hℓ
    let ι := Projectivization.map e.toLinearMap e.injective
    refine ⟨ι p, ι q, (Projectivization.map_injective e.toLinearMap e.injective).ne hpq, ?_⟩
    rw [← Set.image_image ι ε ℓ, hEq, ← map_joinLine_eq e.injective p q]
    ext z; simp only [ι, Set.mem_image, SetLike.mem_coe, Projectivization.Subspace.mem_map_iff]

private lemma embeddingIso_of_linearEquiv {P : Type*} {Γ : PointLineGeometry P}
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂] [Module F W₂]
    (ε₁ : ProjEmbedding Γ F W₁) (ε₂ : ProjEmbedding Γ F W₂) (e : W₁ ≃ₗ[F] W₂)
    (hpt : ∀ p, Projectivization.map e.toLinearMap e.injective (ε₁ p) = ε₂ p) :
    EmbeddingIso ε₁ ε₂ := by
  let f : W₁ →ₛₗ[(RingEquiv.refl F).toRingHom] W₂ := e.toLinearMap
  have hfinj : Function.Injective f := e.injective
  have hker : (ProjSpaceHom.ofSemilinear (RingEquiv.refl F) f).ker = ⊥ := by
    rw [ProjSpaceHom.ker_ofSemilinear, LinearMap.ker_eq_bot.mpr hfinj,
      Submodule.projectivization.map_bot]
  refine ⟨{ __ := ProjSpaceHom.ofSemilinear (RingEquiv.refl F) f, map_point := fun p ↦ ?_ }, hker⟩
  have hp : ε₁ p ∉ (ProjSpaceHom.ofSemilinear (RingEquiv.refl F) f).ker := by
    rw [hker, ← SetLike.mem_coe, Projectivization.Subspace.bot_coe]; exact Set.notMem_empty _
  have hfv : f (ε₁ p).rep ≠ 0 := map_zero f ▸ hfinj.ne (ε₁ p).rep_ne_zero
  have hx : Projectivization.mk F (ε₁ p).rep (ε₁ p).rep_ne_zero ∉
      (ProjSpaceHom.ofSemilinear (RingEquiv.refl F) f).ker := (ε₁ p).mk_rep.symm ▸ hp
  refine ⟨hp, ?_⟩
  rw [show (⟨ε₁ p, hp⟩ : {x // x ∉ (ProjSpaceHom.ofSemilinear (RingEquiv.refl F) f).ker}) =
      ⟨Projectivization.mk F (ε₁ p).rep (ε₁ p).rep_ne_zero, hx⟩ from Subtype.ext (ε₁ p).mk_rep.symm,
    ProjSpaceHom.ofSemilinear_mk (RingEquiv.refl F) f (ε₁ p).rep_ne_zero hfv hx, ← hpt p]
  conv_rhs => rw [← (ε₁ p).mk_rep]
  rfl

end AmbientTwistedMap

/-! ### Natural, twisted, and unified projective embeddings of $A_{n,\{1,n\}}(\mathbb{F})$ -/

section Embeddings

/-- The unified ambient matrix subspace for $\varepsilon_\sigma$: the traceless hyperplane
$M_{n+1}^0(\mathbb{F})$ when $\sigma = \mathrm{id}_{\mathbb{F}}$, and the full matrix space
$M_{n+1}(\mathbb{F})$ when $\sigma \neq \mathrm{id}_{\mathbb{F}}$. -/
def unifiedSubmodule (n : ℕ) (F : Type u) [Field F] (σ : F ≃+* F) :
    Submodule F (Matrix (Fin (n + 1)) (Fin (n + 1)) F) where
  carrier := {X | σ = RingEquiv.refl F → X.trace = 0}
  add_mem' ha hb hσ := by rw [Matrix.trace_add, ha hσ, hb hσ, add_zero]
  zero_mem' _ := Matrix.trace_zero _ _
  smul_mem' c X hX hσ := by rw [Matrix.trace_smul, smul_eq_mul, hX hσ, mul_zero]

theorem unifiedSubmodule_def (n : ℕ) (F : Type u) [Field F] (σ : F ≃+* F) :
    (unifiedSubmodule n F σ : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) F)) =
      {X | σ = RingEquiv.refl F → X.trace = 0} := by
  unfold unifiedSubmodule; rfl

@[simp, grind =]
theorem mem_unifiedSubmodule_iff {n : ℕ} {F : Type u} [Field F] {σ : F ≃+* F}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F} :
    X ∈ unifiedSubmodule n F σ ↔ (σ = RingEquiv.refl F → X.trace = 0) := by
  unfold unifiedSubmodule; rfl

@[simp]
theorem unifiedSubmodule_refl (n : ℕ) (F : Type u) [Field F] :
    unifiedSubmodule n F (RingEquiv.refl F) = tracelessSubmodule n F := by
  ext X; simp

@[simp]
theorem unifiedSubmodule_of_ne_refl (n : ℕ) (F : Type u) [Field F] {σ : F ≃+* F}
    (hσ : σ ≠ RingEquiv.refl F) :
    unifiedSubmodule n F σ = ⊤ := by
  ext X; simp [hσ]

theorem finrank_unifiedSubmodule_refl (n : ℕ) (F : Type u) [Field F] :
    Module.finrank F (unifiedSubmodule n F (RingEquiv.refl F)) = (n + 1) ^ 2 - 1 := by
  rw [unifiedSubmodule_refl, finrank_tracelessSubmodule]

theorem finrank_unifiedSubmodule_of_ne_refl (n : ℕ) (F : Type u) [Field F] {σ : F ≃+* F}
    (hσ : σ ≠ RingEquiv.refl F) :
    Module.finrank F (unifiedSubmodule n F σ) = (n + 1) ^ 2 := by
  rw [unifiedSubmodule_of_ne_refl n F hσ, finrank_top, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, mul_one, ← pow_two]

theorem rankOneMatrix_mem_tracelessSubmodule {n : ℕ} {F : Type u} [Field F]
    {x α : StdVec n F} (hinc : α ⬝ᵥ x = 0) :
    rankOneMatrix x α ∈ tracelessSubmodule n F := by
  rwa [mem_tracelessSubmodule_iff, trace_rankOneMatrix]

theorem rankOneMatrix_vecMap_mem_unifiedSubmodule {n : ℕ} {F : Type u} [Field F]
    {x α : StdVec n F} (hinc : α ⬝ᵥ x = 0) (σ : F ≃+* F) :
    rankOneMatrix (vecMap σ.toRingHom x) α ∈ unifiedSubmodule n F σ := by
  rw [mem_unifiedSubmodule_iff]; rintro rfl; simpa [trace_rankOneMatrix] using hinc

private noncomputable def unifiedPointMap (n : ℕ) (F : Type u) [Field F] (σ : F ≃+* F)
    (P : PointHyperplaneFlag n F) : ℙ F (unifiedSubmodule n F σ) :=
  let h := exists_vec_kerHyperplane P.isHyperplane
  have hinc : h.choose ⬝ᵥ P.point.rep = 0 :=
    (mem_kerHyperplane_iff h.choose_spec.1).mp (h.choose_spec.2 ▸ P.incident)
  Projectivization.mk F
    ⟨rankOneMatrix (vecMap σ.toRingHom P.point.rep) h.choose,
      rankOneMatrix_vecMap_mem_unifiedSubmodule hinc σ⟩
    (Subtype.coe_ne_coe.mp (rankOneMatrix_vecMap_ne_zero P.point.rep_ne_zero h.choose_spec.1 σ))

private lemma map_subtype_unifiedPointMap (n : ℕ) (F : Type u) [Field F] (σ : F ≃+* F)
    (P : PointHyperplaneFlag n F) :
    Projectivization.map (unifiedSubmodule n F σ).subtype
      (unifiedSubmodule n F σ).injective_subtype (unifiedPointMap n F σ P) =
      ambientTwistedMap σ P := by
  unfold unifiedPointMap ambientTwistedMap; dsimp only; rw [Projectivization.map_mk]; rfl

private lemma unifiedPointMap_mkOfVec {n : ℕ} {F : Type u} [Field F] (σ : F ≃+* F)
    {x α : StdVec n F} (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0) :
    unifiedPointMap n F σ (PointHyperplaneFlag.mkOfVec hx hα hinc) =
      Projectivization.mk F
        ⟨rankOneMatrix (vecMap σ.toRingHom x) α, rankOneMatrix_vecMap_mem_unifiedSubmodule hinc σ⟩
        (Subtype.coe_ne_coe.mp (rankOneMatrix_vecMap_ne_zero hx hα σ)) := by
  apply Projectivization.map_injective (unifiedSubmodule n F σ).subtype
    (unifiedSubmodule n F σ).injective_subtype
  rw [map_subtype_unifiedPointMap, ambientTwistedMap_mkOfVec, Projectivization.map_mk]; rfl

/-- The unified projective embedding $\varepsilon_\sigma : A_{n,\{1,n\}}(\mathbb{F}) \to
\mathrm{PG}(W_\sigma)$ mapping $([\mathbf{x}], [\alpha])$ to $[\mathbf{x}^\sigma \otimes \alpha]$
in `ℙ F (unifiedSubmodule n F σ)`. -/
noncomputable def unifiedEmbedding (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F] (σ : F ≃+* F) :
    ProjEmbedding (lieFlagGeometry n hn F) F (unifiedSubmodule n F σ) where
  toFun := unifiedPointMap n F σ
  injective A B hAB := ambientTwistedMap_injective σ (by
    rw [← map_subtype_unifiedPointMap n F σ A, ← map_subtype_unifiedPointMap n F σ B, hAB])
  span_range := by
    let U := unifiedSubmodule n F σ
    let S := (Projectivization.Subspace.span (Set.range (unifiedPointMap n F σ))).submodule
    have hspan_amb : Submodule.span F {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
        ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ dotProduct ξ x = 0 ∧
          X = rankOneMatrix (vecMap σ.toRingHom x) ξ} = U := by
      by_cases hσ : σ = RingEquiv.refl F
      · subst hσ; simpa [U] using span_pure_traceless_eq (n := n) (F := F)
      · rw [show U = ⊤ from unifiedSubmodule_of_ne_refl n F hσ]
        exact span_twisted_pure_traceless_eq_top (by omega) hσ
    have hU_le : Submodule.span F {X : Matrix (Fin (n + 1)) (Fin (n + 1)) F |
        ∃ x ξ : Fin (n + 1) → F, x ≠ 0 ∧ ξ ≠ 0 ∧ dotProduct ξ x = 0 ∧
          X = rankOneMatrix (vecMap σ.toRingHom x) ξ} ≤ S.map U.subtype := by
      rw [Submodule.span_le]
      rintro _ ⟨x, α, hx, hα, hinc, rfl⟩
      have hmem : unifiedPointMap n F σ (PointHyperplaneFlag.mkOfVec hx hα hinc) ∈
          Projectivization.Subspace.span (Set.range (unifiedPointMap n F σ)) :=
        Projectivization.Subspace.subset_span _ ⟨_, rfl⟩
      rw [unifiedPointMap_mkOfVec] at hmem
      exact ⟨⟨rankOneMatrix (vecMap σ.toRingHom x) α,
          rankOneMatrix_vecMap_mem_unifiedSubmodule hinc σ⟩,
        (Projectivization.Subspace.mem_submodule_iff _ _).mpr hmem, rfl⟩
    rw [hspan_amb] at hU_le
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule.map_top, eq_top_iff]
    rintro ⟨w, hwU⟩ _
    obtain ⟨u, huS, huw⟩ := Submodule.mem_map.mp (hU_le hwU)
    exact (Subtype.ext huw : u = ⟨w, hwU⟩) ▸ huS
  map_line _ hS := submoduleLift_isProjLine (map_subtype_unifiedPointMap n F σ) hS
    (ambientTwistedMap_injective σ) (ambientTwistedMap_map_line hn σ hS)

@[simp]
theorem unifiedEmbedding_mkOfVec {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F] (σ : F ≃+* F)
    {x α : StdVec n F} (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0) :
    unifiedEmbedding n hn F σ (PointHyperplaneFlag.mkOfVec hx hα hinc) =
      Projectivization.mk F
        ⟨rankOneMatrix (vecMap σ.toRingHom x) α, rankOneMatrix_vecMap_mem_unifiedSubmodule hinc σ⟩
        (Subtype.coe_ne_coe.mp (rankOneMatrix_vecMap_ne_zero hx hα σ)) :=
  unifiedPointMap_mkOfVec σ hx hα hinc

theorem vectorRank_unifiedEmbedding_refl (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F] :
    (unifiedEmbedding n hn F (RingEquiv.refl F)).vectorRank = (((n + 1) ^ 2 - 1 : ℕ) : ℕ∞) := by
  rw [(unifiedEmbedding n hn F (RingEquiv.refl F)).vectorRank_eq_finrank,
    finrank_unifiedSubmodule_refl]

theorem vectorRank_unifiedEmbedding_of_ne_refl (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F]
    {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F) :
    (unifiedEmbedding n hn F σ).vectorRank = (((n + 1) ^ 2 : ℕ) : ℕ∞) := by
  rw [(unifiedEmbedding n hn F σ).vectorRank_eq_finrank,
    finrank_unifiedSubmodule_of_ne_refl n F hσ]

theorem projDim_unifiedEmbedding_refl (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F] :
    (unifiedEmbedding n hn F (RingEquiv.refl F)).projDim = (n + 1) ^ 2 - 2 := by
  rw [ProjEmbedding.projDim_def, finrank_unifiedSubmodule_refl]; omega

theorem projDim_unifiedEmbedding_of_ne_refl (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F]
    {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F) :
    (unifiedEmbedding n hn F σ).projDim = (n + 1) ^ 2 - 1 := by
  rw [ProjEmbedding.projDim_def, finrank_unifiedSubmodule_of_ne_refl n F hσ]

/-- The natural projective embedding $\varepsilon_{\mathrm{nat}} : A_{n,\{1,n\}}(\mathbb{F}) \to
\mathrm{PG}(M_{n+1}^0(\mathbb{F}))$ mapping $([\mathbf{x}], [\alpha])$ to
$[\mathbf{x} \otimes \alpha]$ in `ℙ F (tracelessSubmodule n F)`. -/
noncomputable def naturalEmbedding (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F] :
    ProjEmbedding (lieFlagGeometry n hn F) F (tracelessSubmodule n F) :=
  mapLinearEquiv (unifiedEmbedding n hn F (RingEquiv.refl F))
    (LinearEquiv.ofEq _ _ (unifiedSubmodule_refl n F))

@[simp]
theorem naturalEmbedding_mkOfVec {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {x α : StdVec n F} (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0) :
    naturalEmbedding n hn F (PointHyperplaneFlag.mkOfVec hx hα hinc) =
      Projectivization.mk F ⟨rankOneMatrix x α, rankOneMatrix_mem_tracelessSubmodule hinc⟩
        (Subtype.coe_ne_coe.mp (rankOneMatrix_vecMap_ne_zero hx hα (RingEquiv.refl F))) := by
  unfold naturalEmbedding mapLinearEquiv; dsimp only
  rw [unifiedEmbedding_mkOfVec, Projectivization.map_mk]; rfl

theorem vectorRank_naturalEmbedding (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F] :
    (naturalEmbedding n hn F).vectorRank = (((n + 1) ^ 2 - 1 : ℕ) : ℕ∞) := by
  rw [(naturalEmbedding n hn F).vectorRank_eq_finrank, finrank_tracelessSubmodule]

theorem projDim_naturalEmbedding (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F] :
    (naturalEmbedding n hn F).projDim = (n + 1) ^ 2 - 2 := by
  rw [ProjEmbedding.projDim_def, finrank_tracelessSubmodule]; omega

/-- The twisted projective embedding $\varepsilon_\sigma : A_{n,\{1,n\}}(\mathbb{F}) \to
\mathrm{PG}(M_{n+1}(\mathbb{F}))$ associated with a nontrivial field automorphism
$\sigma \neq \mathrm{id}_{\mathbb{F}}$. -/
noncomputable def twistedEmbedding (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F]
    (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F) :
    ProjEmbedding (lieFlagGeometry n hn F) F (Matrix (Fin (n + 1)) (Fin (n + 1)) F) :=
  mapLinearEquiv (unifiedEmbedding n hn F σ)
    (LinearEquiv.ofTop (unifiedSubmodule n F σ) (unifiedSubmodule_of_ne_refl n F hσ))

@[simp]
theorem twistedEmbedding_mkOfVec {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F)
    {x α : StdVec n F} (hx : x ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ x = 0) :
    twistedEmbedding n hn F σ hσ (PointHyperplaneFlag.mkOfVec hx hα hinc) =
      Projectivization.mk F (rankOneMatrix (vecMap σ.toRingHom x) α)
        (rankOneMatrix_vecMap_ne_zero hx hα σ) := by
  unfold twistedEmbedding mapLinearEquiv; dsimp only
  rw [unifiedEmbedding_mkOfVec, Projectivization.map_mk]; rfl

theorem vectorRank_twistedEmbedding (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F]
    (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F) :
    (twistedEmbedding n hn F σ hσ).vectorRank = (((n + 1) ^ 2 : ℕ) : ℕ∞) := by
  rw [(twistedEmbedding n hn F σ hσ).vectorRank_eq_finrank, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, mul_one, ← pow_two]

theorem projDim_twistedEmbedding (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F]
    (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F) :
    (twistedEmbedding n hn F σ hσ).projDim = (n + 1) ^ 2 - 1 := by
  rw [ProjEmbedding.projDim_def, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin,
    mul_one, ← pow_two]

theorem projDim_twistedEmbedding_eq_add_one (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F]
    (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F) :
    (twistedEmbedding n hn F σ hσ).projDim = (naturalEmbedding n hn F).projDim + 1 := by
  rw [projDim_twistedEmbedding, projDim_naturalEmbedding]
  have : 9 ≤ (n + 1) ^ 2 := by nlinarith
  omega

/-- Isomorphism $\varepsilon_{\mathrm{id}_{\mathbb{F}}} \cong \varepsilon_{\mathrm{nat}}$ between
the unified embedding at the identity automorphism and the natural embedding. -/
theorem embeddingIso_unifiedEmbedding_refl (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F] :
    EmbeddingIso (unifiedEmbedding n hn F (RingEquiv.refl F)) (naturalEmbedding n hn F) :=
  embeddingIso_of_linearEquiv _ _ (LinearEquiv.ofEq _ _ (unifiedSubmodule_refl n F)) fun _ ↦ rfl

/-- Isomorphism between `unifiedEmbedding n hn F σ` and `twistedEmbedding n hn F σ hσ` for
$\sigma \neq \mathrm{id}_{\mathbb{F}}$. -/
theorem embeddingIso_unifiedEmbedding_of_ne_refl (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F]
    {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F) :
    EmbeddingIso (unifiedEmbedding n hn F σ) (twistedEmbedding n hn F σ hσ) :=
  embeddingIso_of_linearEquiv _ _
    (LinearEquiv.ofTop (unifiedSubmodule n F σ) (unifiedSubmodule_of_ne_refl n F hσ)) fun _ ↦ rfl

theorem rank_coe_rep_unifiedEmbedding {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (σ : F ≃+* F) (P : PointHyperplaneFlag n F) :
    (((unifiedEmbedding n hn F σ P).rep : unifiedSubmodule n F σ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank = 1 := by
  obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  rw [unifiedEmbedding_mkOfVec]
  let u₀ : unifiedSubmodule n F σ :=
    ⟨rankOneMatrix (vecMap σ.toRingHom x) α, rankOneMatrix_vecMap_mem_unifiedSubmodule hinc σ⟩
  have hu₀ : u₀ ≠ 0 := Subtype.coe_ne_coe.mp (rankOneMatrix_vecMap_ne_zero hx hα σ)
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F u₀ hu₀
  have hval : (((Projectivization.mk F u₀ hu₀).rep : unifiedSubmodule n F σ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) = rankOneMatrix ((c : F) • vecMap σ.toRingHom x) α := by
    simpa [u₀, Units.smul_def, rankOneMatrix_smul_left] using congrArg Subtype.val hc.symm
  rw [hval, ← isPureMatrix_iff_rank_eq_one]
  exact rankOneMatrix_isPureMatrix
    (smul_ne_zero c.ne_zero ((vecMap_eq_zero_iff σ.toRingHom).not.mpr hx)) hα

theorem rank_coe_rep_naturalEmbedding {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (P : PointHyperplaneFlag n F) :
    (((naturalEmbedding n hn F P).rep : tracelessSubmodule n F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank = 1 := by
  obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  rw [naturalEmbedding_mkOfVec]
  let u₀ : tracelessSubmodule n F := ⟨rankOneMatrix x α, rankOneMatrix_mem_tracelessSubmodule hinc⟩
  have hu₀ : u₀ ≠ 0 :=
    Subtype.coe_ne_coe.mp (rankOneMatrix_vecMap_ne_zero hx hα (RingEquiv.refl F))
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F u₀ hu₀
  have hval : (((Projectivization.mk F u₀ hu₀).rep : tracelessSubmodule n F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F) = rankOneMatrix ((c : F) • x) α := by
    simpa [u₀, Units.smul_def, rankOneMatrix_smul_left] using congrArg Subtype.val hc.symm
  rw [hval, ← isPureMatrix_iff_rank_eq_one]
  exact rankOneMatrix_isPureMatrix (smul_ne_zero c.ne_zero hx) hα

theorem rank_rep_twistedEmbedding {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F) (P : PointHyperplaneFlag n F) :
    (twistedEmbedding n hn F σ hσ P).rep.rank = 1 := by
  obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  rw [twistedEmbedding_mkOfVec]
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F
    (rankOneMatrix (vecMap σ.toRingHom x) α) (rankOneMatrix_vecMap_ne_zero hx hα σ)
  rw [← hc, Units.smul_def, ← rankOneMatrix_smul_left, ← isPureMatrix_iff_rank_eq_one]
  exact rankOneMatrix_isPureMatrix
    (smul_ne_zero c.ne_zero ((vecMap_eq_zero_iff σ.toRingHom).not.mpr hx)) hα

/-- A projective point of `ℙ F (tracelessSubmodule n F)` belongs to the range of
`naturalEmbedding n hn F` if and only if its representative matrix has rank `1`. -/
theorem mem_range_naturalEmbedding_iff {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {q : ℙ F (tracelessSubmodule n F)} :
    q ∈ Set.range (naturalEmbedding n hn F) ↔
      ((q.rep : tracelessSubmodule n F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank = 1 := by
  refine ⟨fun ⟨P, hP⟩ ↦ hP ▸ rank_coe_rep_naturalEmbedding hn P, fun hrk ↦ ?_⟩
  obtain ⟨x, α, hx, hα, hmat⟩ := isPureMatrix_iff_rank_eq_one.mpr hrk
  have hinc : α ⬝ᵥ x = 0 := by
    have htr := (q.rep : tracelessSubmodule n F).2
    rwa [mem_tracelessSubmodule_iff, hmat, trace_rankOneMatrix] at htr
  refine ⟨PointHyperplaneFlag.mkOfVec hx hα hinc, ?_⟩
  rw [naturalEmbedding_mkOfVec]
  conv_rhs => rw [← q.mk_rep]
  exact (Projectivization.mk_eq_mk_iff' F _ _ _ q.rep_ne_zero).mpr
    ⟨1, by rw [one_smul]; exact Subtype.ext hmat⟩

end Embeddings

end Papers.arxiv_2306_17079
