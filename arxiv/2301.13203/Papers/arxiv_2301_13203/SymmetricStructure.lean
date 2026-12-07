module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13203.SubspaceMomentSplit
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Structure of Critical Points on Symmetric Leibniz Algebras

Formalization of Theorem 4.8, Remark 4.8.1, and the Erratum 1 counterexample and sharp repair for
abelian nilradicals from Section 4.3 (`main.tex`, lines 544--655; counterexample from Section 5.1,
line 773) of Zhiqi Chen, Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz
algebras* (`arXiv:2301.13203v3`), proved in Lean with standard axioms.

## Main declarations

- `adjoint_leftMulOp_mem_derivation_of_mem_zeroEigenspace`,
  `adjoint_rightMulOp_mem_derivation_of_mem_zeroEigenspace`, `zeroEigenspace_isReductive_lie`,
  `leftMulOp_isNormal_of_mem_center_zeroEigenspace`,
  `rightMulOp_isNormal_of_mem_center_zeroEigenspace`, `posEigenspace_eq_leibnizNilradical`,
  `momentOp_restrict_posEigenspace_eq`, `restrict_posEigenspace_dichotomy`:
  Theorem 4.8 (i)--(iv) with the sharp non-abelian vs. abelian nilradical dichotomy.
- `negEigenspace_eq_bot_of_rightMulOp_mem_derivation`,
  `zeroEigenspace_isReductive_lie_of_rightMulOp_mem_derivation`,
  `remark_structure_of_rightMulOp_mem_derivation`: Remark 4.8.1.
- `twoDimNonAbelianLie`, `erratum_structure_iv_abelian_nilradical_counterexample`:
  Erratum 1 counterexample for Theorem 4.8(iv) when $\mathfrak{l}_+$ is abelian.

## Formalization Notes

Theorem 4.8(iv) (`main.tex:556`) asserts unconditionally that $\mathfrak{l}_+$ corresponds to a
critical point of $F_m : S_m \to \mathbb{R}$ of type $(k_2 < \dots < k_r; d_2, \dots, d_r)$. When
$\mathfrak{l}_+$ is abelian, $\mu_{\mathfrak{n}} = 0$ does not lie in $S_m \subseteq \mathbb{P}V_m$
(`erratum_structure_iv_abelian_nilradical_counterexample`). The sharp repaired dichotomy is proved
in `restrict_posEigenspace_dichotomy`.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2301_13203

noncomputable section

/-! ### 1. Unified Core Engine (Theorem 4.8 and Remark 4.8.1) -/

section StructureEngine

variable {n : ℕ}

private theorem eq_zero_of_isNormal_of_pow_eq_zero {A : Module.End ℂ (Cn n)}
    (hnorm : A * LinearMap.adjoint A = LinearMap.adjoint A * A) {k : ℕ} (hk : A ^ k = 0) :
    A = 0 := by
  have hsq (v : Cn n) (h : A (A v) = 0) : A v = 0 := by
    have h1 : LinearMap.adjoint A (A v) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), LinearMap.adjoint_inner_left, ← mul_apply_eq_comp,
        hnorm, mul_apply_eq_comp, h, map_zero, inner_zero_right, map_zero]
    exact inner_self_eq_zero (𝕜 := ℂ).mp
      (by rw [← LinearMap.adjoint_inner_right, h1, inner_zero_right])
  induction k with
  | zero =>
    exact LinearMap.ext fun v ↦ by
      have hv : v = 0 := by simpa using LinearMap.congr_fun hk v
      rw [hv, map_zero, LinearMap.zero_apply]
  | succ k ih =>
    rcases k with _ | k
    · simpa using hk
    · refine ih (LinearMap.ext fun v ↦ ?_)
      rw [pow_succ', mul_apply_eq_comp]
      exact hsq ((A ^ k) v) (by
        have hs := LinearMap.congr_fun hk v
        rwa [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          LinearMap.zero_apply] at hs)

private theorem derivation_maps_eigenspace_add {μ : AlgSpace n} {D : Module.End ℂ (Cn n)}
    (hD : D ∈ derivationSubalgebra μ) {a b : ℂ} {x y : Cn n}
    (hx : x ∈ Module.End.eigenspace D a) (hy : y ∈ Module.End.eigenspace D b) :
    μ x y ∈ Module.End.eigenspace D (a + b) := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def] at hD
  rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
  rw [hD x y, hx, hy, AlgSpace.map_smul_left, AlgSpace.map_smul_right, add_smul]

private theorem eigenspaces_closure_of_derivation {μ : AlgSpace n} {D : Module.End ℂ (Cn n)}
    (hD : D ∈ derivationSubalgebra μ) :
    (∀ x ∈ zeroEigenspace D, ∀ y ∈ zeroEigenspace D, μ x y ∈ zeroEigenspace D) ∧
    (∀ x ∈ zeroEigenspace D, ∀ y ∈ posEigenspace D, μ x y ∈ posEigenspace D) ∧
    (∀ x ∈ posEigenspace D, ∀ y ∈ zeroEigenspace D, μ x y ∈ posEigenspace D) ∧
    (∀ x ∈ posEigenspace D, ∀ y ∈ posEigenspace D, μ x y ∈ posEigenspace D) := by
  have hcomap (T : Module.End ℂ (Cn n))
      (h : ∀ lam : ℝ, 0 < lam → ∀ v ∈ Module.End.eigenspace D (lam : ℂ), T v ∈ posEigenspace D) :
      ∀ x ∈ posEigenspace D, T x ∈ posEigenspace D := by
    have hle : posEigenspace D ≤ (posEigenspace D).comap T := by
      conv_lhs => rw [posEigenspace_def]
      exact iSup₂_le fun lam hlam v hv ↦ h lam hlam v hv
    exact fun x hx ↦ hle hx
  refine ⟨fun x hx y hy ↦ ?_, fun x hx ↦ hcomap (leftMulOp μ x) fun lam hlam v hv ↦ ?_,
    fun x hx y hy ↦ hcomap (rightMulOp μ y) (fun lam hlam v hv ↦ ?_) x hx,
    fun x hx ↦ hcomap (leftMulOp μ x) (fun lam₂ hlam₂ v hv ↦
      hcomap (rightMulOp μ v) (fun lam₁ hlam₁ u hu ↦ ?_) x hx)⟩
  · rw [zeroEigenspace_def] at hx hy ⊢; simpa using derivation_maps_eigenspace_add hD hx hy
  · rw [zeroEigenspace_def] at hx; rw [posEigenspace_def]
    exact Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem hlam
      (by simpa [leftMulOp_apply] using derivation_maps_eigenspace_add hD hx hv))
  · rw [zeroEigenspace_def] at hy; rw [posEigenspace_def]
    exact Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem hlam
      (by simpa [rightMulOp_apply] using derivation_maps_eigenspace_add hD hv hy))
  · rw [posEigenspace_def]
    exact Submodule.mem_iSup_of_mem (lam₁ + lam₂) (Submodule.mem_iSup_of_mem (add_pos hlam₁ hlam₂)
      (by simpa [rightMulOp_apply, Complex.ofReal_add] using
        derivation_maps_eigenspace_add hD hu hv))

private theorem maps_posEigenspace_of_derivation (D : Module.End ℂ (Cn n)) :
    ∀ x ∈ posEigenspace D, D x ∈ posEigenspace D := fun x hx ↦
  (by
    rw [posEigenspace_def]; refine iSup₂_le fun lam hlam v hv ↦ ?_
    rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff.mp hv]
    exact Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem hlam hv)) :
    posEigenspace D ≤ (posEigenspace D).comap D) hx

private theorem apply_eq_zero_of_mem_zeroEigenspace {D : Module.End ℂ (Cn n)} {v : Cn n}
    (hv : v ∈ zeroEigenspace D) : D v = 0 := by
  rw [zeroEigenspace_def, Module.End.mem_eigenspace_iff, zero_smul] at hv; exact hv

private theorem sup_orthogonal_inf_eq {A B : Submodule ℂ (Cn n)} (hAB : A ≤ B) :
    A ⊔ (Aᗮ ⊓ B) = B := by
  refine le_antisymm (sup_le hAB inf_le_right) fun v hv ↦ ?_
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := A) v
  exact Submodule.add_mem_sup hv₁ ⟨hv₂, by
    rw [show v₂ = v₁ + v₂ - v₁ by abel]; exact Submodule.sub_mem B hv (hAB hv₁)⟩

/-- Under the hypothesis of Remark 4.8.1, the negative eigenspace of $D$ vanishes:
$\mathfrak{l}_- = 0$, so $\mathbb{C}^n = \mathfrak{l}_0 \oplus \mathfrak{l}_+$ orthogonally. -/
theorem negEigenspace_eq_bot_of_rightMulOp_mem_derivation {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hleib : IsLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    (hR : ∀ A ∈ (posEigenspace D)ᗮ, rightMulOp μ A ∈ derivationSubalgebra μ) :
    negEigenspace D = ⊥ := by
  have hdecomp := negEigenspace_sup_zeroEigenspace_sup_posEigenspace_eq_top
    (criticalPoint_decomposition_eq hμ hD hmom).1
  refine eq_bot_iff.mpr fun X hX ↦ (Submodule.mem_bot ℂ).mpr ?_
  by_contra hX0
  exact (rightMulOp_not_mem_derivation_and_not_normal_of_mem_negEigenspace hμ hleib hD hmom
    hX hX0).1 (hR X <| (Submodule.mem_orthogonal (posEigenspace D) X).mpr fun y hy ↦ by
      rw [← inner_conj_symm, hdecomp.2.2.1 X hX y hy, map_zero])

private theorem zeroEigenspace_sup_posEigenspace_eq_top_of_neg_bot {D : Module.End ℂ (Cn n)}
    (hD_herm : LinearMap.adjoint D = D) (hneg : negEigenspace D = ⊥) :
    zeroEigenspace D ⊔ posEigenspace D = ⊤ ∧
      ∀ x ∈ zeroEigenspace D, ∀ y ∈ posEigenspace D, ⟪x, y⟫_ℂ = 0 := by
  have hdecomp := negEigenspace_sup_zeroEigenspace_sup_posEigenspace_eq_top hD_herm
  exact ⟨by simpa [hneg] using hdecomp.1, hdecomp.2.2.2⟩

private theorem adjoint_mulOp_mem_derivation_of_leibniz {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hleib : IsLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    (hR : ∀ A ∈ (posEigenspace D)ᗮ, rightMulOp μ A ∈ derivationSubalgebra μ)
    {A : Cn n} (hA : A ∈ zeroEigenspace D) :
    LinearMap.adjoint (leftMulOp μ A) ∈ derivationSubalgebra μ ∧
      LinearMap.adjoint (rightMulOp μ A) ∈ derivationSubalgebra μ := by
  have hdecomp := negEigenspace_sup_zeroEigenspace_sup_posEigenspace_eq_top
    (criticalPoint_decomposition_eq hμ hD hmom).1
  have hDA : D A = (0 : ℂ) • A := by rw [zero_smul]; exact apply_eq_zero_of_mem_zeroEigenspace hA
  have hAorth : A ∈ (posEigenspace D)ᗮ :=
    (Submodule.mem_orthogonal (posEigenspace D) A).mpr fun y hy ↦ by
      rw [← inner_conj_symm, hdecomp.2.2.2 A hA y hy, map_zero]
  exact ⟨by
      rw [← trace_momentOp_commutator_adjoint_eq_zero_iff
        (leftMulOp_mem_derivationSubalgebra hleib A), ← trace_leftMulOp_eigenvector hD hmom hDA]
      simp,
    by
      rw [← trace_momentOp_commutator_adjoint_eq_zero_iff (hR A hAorth),
        ← trace_rightMulOp_eigenvector hD hmom hDA]
      simp⟩

private theorem isSemisimple_of_leibnizRadical_eq_bot {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (hrad : leibnizRadical ℂ L = ⊥) : LieAlgebra.IsSemisimple ℂ L := by
  have _ : LieAlgebra.HasTrivialRadical ℂ L :=
    LieAlgebra.hasTrivialRadical_of_no_solvable_ideals fun I hI ↦ by
      have hI_id : IsLeibnizIdeal ℂ I.toSubmodule := fun x y hy ↦
        ⟨I.lie_mem hy, by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hy)⟩
      obtain ⟨r, hr⟩ := hI.solvable (R := ℂ)
      rw [LieIdeal.derivedSeries_eq_bot_iff] at hr
      have hds : ∀ k : ℕ, idealDerivedSeries ℂ I.toSubmodule k ≤
          (LieAlgebra.derivedSeriesOfIdeal ℂ L k I).toSubmodule := fun k ↦ by
        induction k with
        | zero => exact le_rfl
        | succ k ih =>
          rw [idealDerivedSeries_succ, leibnizProduct_le_iff]
          intro x hx y hy
          change ⁅x, y⁆ ∈ LieAlgebra.derivedSeriesOfIdeal ℂ L (k + 1) I
          rw [LieAlgebra.derivedSeriesOfIdeal_succ]
          exact LieSubmodule.lie_mem_lie (ih hx) (ih hy)
      exact (LieSubmodule.toSubmodule_eq_bot I).mp <| le_bot_iff.mp <|
        hrad ▸ le_leibnizRadical hI_id ⟨r, le_bot_iff.mp ((hds r).trans (by rw [hr]; rfl))⟩
  have _ : LieAlgebra.IsKilling ℂ L := inferInstance
  infer_instance

private theorem mem_map_bracketAlg_symm_iff {μ : AlgSpace n} (U : Submodule ℂ (Cn n)) (v : Cn n) :
    (⟨v⟩ : BracketAlg μ) ∈ U.map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap ↔ v ∈ U := by
  refine ⟨fun ⟨w, hw, hweq⟩ ↦ ?_, fun hv ↦ ⟨v, hv, BracketAlg.linearEquiv_symm_apply v⟩⟩
  have hwv : w = v :=
    congrArg BracketAlg.val ((BracketAlg.linearEquiv_symm_apply (μ := μ) w).symm.trans hweq)
  exact hwv ▸ hw

/-- Remark 4.8.1, part (ii): for any critical point $[\mu] \in L_n$ with
$\mathrm{M}_\mu = c_\mu I + D$ and $R_A^\mu \in \mathrm{Der}(\mu)$ for all
$A \in \mathfrak{n}^\perp$, $\mathfrak{l}_0$ is a reductive Lie subalgebra decomposing orthogonally
as $\mathfrak{l}_0 = \mathfrak{h} \oplus \mathfrak{z}$ (semisimple Lie ideal plus center). -/
theorem zeroEigenspace_isReductive_lie_of_rightMulOp_mem_derivation {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hleib : IsLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    (hR : ∀ A ∈ (posEigenspace D)ᗮ, rightMulOp μ A ∈ derivationSubalgebra μ) :
    let l₀ := zeroEigenspace D
    let h := Submodule.span ℂ {v : Cn n | ∃ A ∈ l₀, ∃ B ∈ l₀, μ A B = v}
    let z := hᗮ ⊓ l₀
    let _ := BracketAlg.toLeftLeibnizRing hleib
    let _ := BracketAlg.toLeftLeibnizAlgebra hleib
    let Hsub : Submodule ℂ (BracketAlg μ) :=
      h.map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap
    ∃ (hHsub : IsLeibnizSubalgebra ℂ Hsub) (hHlie : ∀ x ∈ Hsub, ⁅x, x⁆ = 0),
      (∀ A ∈ l₀, ∀ B ∈ l₀, μ A B ∈ l₀) ∧ (∀ A ∈ l₀, μ A A = 0) ∧
      h ⊔ z = l₀ ∧ (∀ x ∈ h, ∀ y ∈ z, ⟪x, y⟫_ℂ = 0) ∧
      (∀ X ∈ l₀, X ∈ z ↔ ∀ A ∈ l₀, μ A X = 0 ∧ μ X A = 0) ∧
      (∀ A ∈ l₀, ∀ H ∈ h, μ A H ∈ h ∧ μ H A ∈ h) ∧
      (let _ := hHsub.toLeftLeibnizRing; let _ := hHsub.toLeftLeibnizAlgebra
       leibnizRadical ℂ Hsub = ⊥) ∧
      (let _ := hHsub.toLieRing hHlie; let _ := hHsub.toLieAlgebra hHlie
       LieAlgebra.IsSemisimple ℂ Hsub) := by
  intro l₀ h z _ _ Hsub
  obtain ⟨hsup0p, horth0p⟩ := zeroEigenspace_sup_posEigenspace_eq_top_of_neg_bot
    (criticalPoint_decomposition_eq hμ hD hmom).1
    (negEigenspace_eq_bot_of_rightMulOp_mem_derivation hμ hleib hD hmom hR)
  obtain ⟨h00, h0p, hp0, _⟩ := eigenspaces_closure_of_derivation hD
  have hh_le : h ≤ l₀ := Submodule.span_le.mpr <| by
    rintro _ ⟨A, hA, B, hB, rfl⟩; exact h00 A hA B hB
  have hhz_sup : h ⊔ z = l₀ := sup_orthogonal_inf_eq hh_le
  have hhz_orth : ∀ x ∈ h, ∀ y ∈ z, ⟪x, y⟫_ℂ = 0 := fun x hx y hy ↦
    (Submodule.mem_orthogonal h y).mp hy.1 x hx
  have hder_maps_h {T : Module.End ℂ (Cn n)} (hT_der : T ∈ derivationSubalgebra μ)
      (hT_l₀ : ∀ x ∈ l₀, T x ∈ l₀) : ∀ x ∈ h, T x ∈ h := fun x hx ↦ by
    rw [mem_derivationSubalgebra_iff, isAlgDerivation_def] at hT_der
    induction hx using Submodule.span_induction with
    | mem _ hgen =>
      rcases hgen with ⟨A, hA, B, hB, rfl⟩; rw [hT_der A B]
      exact add_mem (Submodule.subset_span ⟨T A, hT_l₀ A hA, B, hB, rfl⟩)
        (Submodule.subset_span ⟨A, hA, T B, hT_l₀ B hB, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hadj_l₀ (A : Cn n) (hA : A ∈ l₀) :=
    And.intro (adjoint_maps_of_maps_orthogonal_compl hsup0p horth0p (leftMulOp μ A)
        (fun x hx ↦ by rw [leftMulOp_apply]; exact h00 A hA x hx)
        (fun x hx ↦ by rw [leftMulOp_apply]; exact h0p A hA x hx)).1
      (adjoint_maps_of_maps_orthogonal_compl hsup0p horth0p (rightMulOp μ A)
        (fun x hx ↦ by rw [rightMulOp_apply]; exact h00 x hx A hA)
        (fun x hx ↦ by rw [rightMulOp_apply]; exact hp0 x hx A hA)).1
  have hz_cent : ∀ A ∈ l₀, ∀ Z ∈ z, μ A Z = 0 ∧ μ Z A = 0 := fun A hA Z hZ ↦ by
    obtain ⟨hLd, hRd⟩ := adjoint_mulOp_mem_derivation_of_leibniz hμ hleib hD hmom hR hA
    obtain ⟨hLl, hRl⟩ := hadj_l₀ A hA
    refine ⟨inner_self_eq_zero (𝕜 := ℂ).mp ?_, inner_self_eq_zero (𝕜 := ℂ).mp ?_⟩
    · rw [← leftMulOp_apply, ← LinearMap.adjoint_inner_right, ← inner_conj_symm, leftMulOp_apply,
        hhz_orth _ (hder_maps_h hLd hLl _ (Submodule.subset_span ⟨A, hA, Z, hZ.2, rfl⟩)) Z hZ,
        map_zero]
    · rw [← rightMulOp_apply, ← LinearMap.adjoint_inner_right, ← inner_conj_symm, rightMulOp_apply,
        hhz_orth _ (hder_maps_h hRd hRl _ (Submodule.subset_span ⟨Z, hZ.2, A, hA, rfl⟩)) Z hZ,
        map_zero]
  have hh_ideal : ∀ A ∈ l₀, ∀ H ∈ h, μ A H ∈ h ∧ μ H A ∈ h := fun A hA H hH ↦
    ⟨Submodule.subset_span ⟨A, hA, H, hh_le hH, rfl⟩,
      Submodule.subset_span ⟨H, hh_le hH, A, hA, rfl⟩⟩
  have hh_perfect : h = Submodule.span ℂ {v : Cn n | ∃ A ∈ h, ∃ B ∈ h, μ A B = v} := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono fun _ ⟨A, hA, B, hB, h'⟩ ↦ ⟨A, hh_le hA, B, hh_le hB, h'⟩)
    rintro _ ⟨A, hA, B, hB, rfl⟩; rw [← hhz_sup] at hA hB
    rcases Submodule.mem_sup.mp hA with ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    rcases Submodule.mem_sup.mp hB with ⟨B₁, hB₁, B₂, hB₂, rfl⟩
    rw [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_add_right,
      (hz_cent A₁ (hh_le hA₁) B₂ hB₂).1, (hz_cent B₁ (hh_le hB₁) A₂ hA₂).2,
      (hz_cent A₂ hA₂.2 B₂ hB₂).1, add_zero, zero_add, add_zero]
    exact Submodule.subset_span ⟨A₁, hA₁, B₁, hB₁, rfl⟩
  have hmemH := mem_map_bracketAlg_symm_iff (μ := μ) h
  have hHsub : IsLeibnizSubalgebra ℂ Hsub := fun x hx y hy ↦
    (hmemH _).mpr (hh_ideal _ (hh_le ((hmemH _).mp hx)) _ ((hmemH _).mp hy)).1
  let _ := hHsub.toLeftLeibnizRing; let _ := hHsub.toLeftLeibnizAlgebra
  have hHrad_bot : leibnizRadical ℂ Hsub = ⊥ := by
    let radH := leibnizRadical ℂ Hsub
    let toCn : Hsub →ₗ[ℂ] Cn n := (BracketAlg.linearEquiv (μ := μ)).toLinearMap.comp Hsub.subtype
    have htoCn (x : Hsub) : toCn x = x.1.val := BracketAlg.linearEquiv_apply x.1
    let sbar : Submodule ℂ (Cn n) := radH.map toCn; let rbar : Submodule ℂ (Cn n) := sbarᗮ ⊓ h
    have hmemsbar (x : Hsub) : x.1.val ∈ sbar ↔ x ∈ radH := by
      constructor
      · intro hmem
        rcases Submodule.mem_map.mp hmem with ⟨y, hy, hyx⟩
        have hEq : y = x := Subtype.ext (BracketAlg.ext ((htoCn y).symm.trans hyx))
        exact hEq ▸ hy
      · exact fun hx ↦ Submodule.mem_map.mpr ⟨x, hx, htoCn x⟩
    have hsbar_le_h : sbar ≤ h := by rintro _ ⟨x, _, rfl⟩; rw [htoCn]; exact (hmemH _).mp x.2
    have hrs_sup : rbar ⊔ sbar = h := by rw [sup_comm]; exact sup_orthogonal_inf_eq hsbar_le_h
    have hrs_inf : rbar ⊓ sbar = ⊥ := eq_bot_iff.mpr fun v ⟨hvr, hvs⟩ ↦ (Submodule.mem_bot ℂ).mpr
      (inner_self_eq_zero (𝕜 := ℂ).mp ((Submodule.mem_orthogonal sbar v).mp hvr.1 v hvs))
    have hder_sbar {T : Module.End ℂ (Cn n)} (hTd : T ∈ derivationSubalgebra μ)
        (hTh : ∀ x ∈ h, T x ∈ h) : ∀ x ∈ sbar, T x ∈ sbar := fun v hv ↦ by
      rw [mem_derivationSubalgebra_iff, isAlgDerivation_def] at hTd
      let TH : Hsub →ₗ[ℂ] Hsub :=
        { toFun := fun x ↦ ⟨⟨T x.1.val⟩, (hmemH _).mpr (hTh _ ((hmemH _).mp x.2))⟩
          map_add' := fun x y ↦ Subtype.ext (BracketAlg.ext (map_add T x.1.val y.1.val))
          map_smul' := fun c x ↦ Subtype.ext (BracketAlg.ext (map_smul T c x.1.val)) }
      exact (hmemsbar (TH ⟨⟨v⟩, (hmemH _).mpr (hsbar_le_h hv)⟩)).mpr
        (derivation_mem_leibnizRadical TH (fun x y ↦ Subtype.ext (BracketAlg.ext (hTd _ _)))
          ((hmemsbar _).mp hv))
    have hrbar_id : ∀ H ∈ h, ∀ x ∈ rbar, μ H x ∈ rbar ∧ μ x H ∈ rbar := fun H hH x hx ↦ by
      obtain ⟨hLd, hRd⟩ := adjoint_mulOp_mem_derivation_of_leibniz hμ hleib hD hmom hR (hh_le hH)
      obtain ⟨hLl, hRl⟩ := hadj_l₀ H (hh_le hH)
      refine ⟨⟨(Submodule.mem_orthogonal sbar _).mpr fun y hy ↦ ?_,
          (hh_ideal H (hh_le hH) x hx.2).1⟩,
        ⟨(Submodule.mem_orthogonal sbar _).mpr fun y hy ↦ ?_,
          (hh_ideal H (hh_le hH) x hx.2).2⟩⟩
      · rw [← leftMulOp_apply, ← LinearMap.adjoint_inner_left]
        exact (Submodule.mem_orthogonal sbar x).mp hx.1 _
          (hder_sbar hLd (hder_maps_h hLd hLl) y hy)
      · rw [← rightMulOp_apply, ← LinearMap.adjoint_inner_left]
        exact (Submodule.mem_orthogonal sbar x).mp hx.1 _
          (hder_sbar hRd (hder_maps_h hRd hRl) y hy)
    have hsbar_id : ∀ H ∈ h, ∀ y ∈ sbar, μ H y ∈ sbar ∧ μ y H ∈ sbar := fun H hH y hy ↦ by
      let HH : Hsub := ⟨⟨H⟩, (hmemH _).mpr hH⟩
      let yH : Hsub := ⟨⟨y⟩, (hmemH _).mpr (hsbar_le_h hy)⟩
      exact ⟨(hmemsbar ⁅HH, yH⁆).mpr (isLeibnizIdeal_leibnizRadical.lie_mem_right HH
          ((hmemsbar yH).mp hy)),
        (hmemsbar ⁅yH, HH⁆).mpr (isLeibnizIdeal_leibnizRadical.lie_mem_left
          ((hmemsbar yH).mp hy) HH)⟩
    have hrs_zero : ∀ x ∈ rbar, ∀ y ∈ sbar, μ x y = 0 ∧ μ y x = 0 := fun x hx y hy ↦
      ⟨(Submodule.mem_bot ℂ).mp (hrs_inf ▸ ⟨(hrbar_id y (hsbar_le_h hy) x hx).2,
          (hsbar_id x hx.2 y hy).1⟩),
        (Submodule.mem_bot ℂ).mp (hrs_inf ▸ ⟨(hrbar_id y (hsbar_le_h hy) x hx).1,
          (hsbar_id x hx.2 y hy).2⟩)⟩
    have hrad_eq_prod : radH = leibnizProduct ℂ radH radH := by
      refine le_antisymm ?_ (leibnizProduct_le_iff.mpr fun x hx y _ ↦
        isLeibnizIdeal_leibnizRadical.lie_mem_left hx y)
      let ss : Submodule ℂ (Cn n) := (leibnizProduct ℂ radH radH).map toCn
      have hss_le : ss ≤ sbar := by
        rintro _ ⟨x, hx, rfl⟩; rw [htoCn]
        exact (hmemsbar x).mpr ((leibnizProduct_le_iff.mpr fun a ha b _ ↦
          isLeibnizIdeal_leibnizRadical.lie_mem_left ha b) hx)
      have hh_le_sup : h ≤ rbar ⊔ ss := by
        rw [hh_perfect, Submodule.span_le]; rintro _ ⟨A, hA, B, hB, rfl⟩; rw [← hrs_sup] at hA hB
        rcases Submodule.mem_sup.mp hA with ⟨A₁, hA₁, A₂, hA₂, rfl⟩
        rcases Submodule.mem_sup.mp hB with ⟨B₁, hB₁, B₂, hB₂, rfl⟩
        rw [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_add_right,
          (hrs_zero A₁ hA₁ B₂ hB₂).1, (hrs_zero B₁ hB₁ A₂ hA₂).2, add_zero, zero_add]
        let A₂H : Hsub := ⟨⟨A₂⟩, (hmemH _).mpr (hsbar_le_h hA₂)⟩
        let B₂H : Hsub := ⟨⟨B₂⟩, (hmemH _).mpr (hsbar_le_h hB₂)⟩
        exact Submodule.add_mem_sup (hrbar_id A₁ hA₁.2 B₁ hB₁).1
          ⟨⁅A₂H, B₂H⁆, lie_mem_leibnizProduct ((hmemsbar A₂H).mp hA₂) ((hmemsbar B₂H).mp hB₂),
            htoCn _⟩
      intro x hx
      rcases Submodule.mem_sup.mp (hh_le_sup ((hmemH _).mp x.2)) with ⟨u, hu, v, hv, huv⟩
      have hu0 : u = 0 := (Submodule.mem_bot ℂ).mp (hrs_inf ▸ ⟨hu, by
        rw [show u = x.1.val - v by rw [← huv]; abel]
        exact Submodule.sub_mem sbar ((hmemsbar x).mpr hx) (hss_le hv)⟩)
      rw [hu0, zero_add] at huv; rcases hv with ⟨y, hy, hy2⟩
      exact (Subtype.ext (BracketAlg.ext (((htoCn y).symm.trans hy2).trans huv)) : y = x) ▸ hy
    have hds_const : ∀ k : ℕ, idealDerivedSeries ℂ radH k = radH := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [idealDerivedSeries_succ, ih, ← hrad_eq_prod]
    obtain ⟨r, hr⟩ := isSolvableIdeal_leibnizRadical ℂ Hsub
    exact (hds_const r).symm.trans hr
  have hHlie : ∀ x ∈ Hsub, ⁅x, x⁆ = 0 := fun x hx ↦ by
    have hmem : ⁅(⟨x, hx⟩ : Hsub), (⟨x, hx⟩ : Hsub)⁆ ∈ leibnizRadical ℂ Hsub :=
      leibnizKernel_le_leibnizRadical (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel _)
    rw [hHrad_bot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
  have hl₀_alt : ∀ A ∈ l₀, μ A A = 0 := fun A hA ↦ by
    rcases Submodule.mem_sup.mp (hhz_sup.symm ▸ hA) with ⟨A₁, hA₁, A₂, hA₂, rfl⟩
    rw [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_add_right,
      (hz_cent A₁ (hh_le hA₁) A₂ hA₂).1, (hz_cent A₁ (hh_le hA₁) A₂ hA₂).2,
      (hz_cent A₂ hA₂.2 A₂ hA₂).1, add_zero, zero_add, add_zero]
    exact congrArg BracketAlg.val (hHlie ⟨A₁⟩ ((hmemH _).mpr hA₁))
  have hz_iff : ∀ X ∈ l₀, X ∈ z ↔ ∀ A ∈ l₀, μ A X = 0 ∧ μ X A = 0 := fun X hX ↦
    ⟨fun hXz A hA ↦ hz_cent A hA X hXz, fun hXcent ↦ by
      rcases Submodule.mem_sup.mp (hhz_sup.symm ▸ hX) with ⟨X₁, hX₁, X₂, hX₂, rfl⟩
      have hX₁c : ∀ H ∈ h, μ H X₁ = 0 ∧ μ X₁ H = 0 := fun H hH ↦ by
        have h1 := hXcent H (hh_le hH)
        rwa [AlgSpace.map_add_right, AlgSpace.map_add_left, (hz_cent H (hh_le hH) X₂ hX₂).1,
          (hz_cent H (hh_le hH) X₂ hX₂).2, add_zero, add_zero] at h1
      let I : Submodule ℂ Hsub := Submodule.span ℂ {(⟨⟨X₁⟩, (hmemH _).mpr hX₁⟩ : Hsub)}
      have hIz : ∀ a : Hsub, ∀ y ∈ I, ⁅a, y⁆ = 0 ∧ ⁅y, a⁆ = 0 := fun a y hy ↦ by
        induction hy using Submodule.span_induction with
        | mem _ h =>
          rcases Set.mem_singleton_iff.mp h with rfl; have hc := hX₁c a.1.val ((hmemH _).mp a.2)
          exact ⟨Subtype.ext (BracketAlg.ext hc.1), Subtype.ext (BracketAlg.ext hc.2)⟩
        | zero => simp
        | add _ _ _ _ ha hb =>
          simp only [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie, ha, hb, add_zero, and_self]
        | smul c _ _ ha =>
          simp only [LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.smul_lie, ha, smul_zero,
            and_self]
      have hI_bot : I ≤ ⊥ := hHrad_bot ▸ le_leibnizRadical
        (fun a y hy ↦ by rw [(hIz a y hy).1, (hIz a y hy).2]; exact ⟨zero_mem _, zero_mem _⟩)
        ⟨1, eq_bot_iff.mpr <| leibnizProduct_le_iff.mpr fun a _ y hy ↦ by
          rw [(hIz a y hy).1]; exact zero_mem _⟩
      have hX₁0 : X₁ = 0 := congrArg (fun u : Hsub ↦ u.1.val)
        ((Submodule.mem_bot ℂ).mp (hI_bot (Submodule.subset_span (Set.mem_singleton _))))
      simpa [hX₁0] using hX₂⟩
  let _ := hHsub.toLieRing hHlie; let _ := hHsub.toLieAlgebra hHlie
  exact ⟨hHsub, hHlie, h00, hl₀_alt, hhz_sup, hhz_orth, hz_iff, hh_ideal, hHrad_bot,
    isSemisimple_of_leibnizRadical_eq_bot hHrad_bot⟩

private theorem mulOp_isNormal_of_leibniz {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hleib : IsLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    (hR : ∀ A ∈ (posEigenspace D)ᗮ, rightMulOp μ A ∈ derivationSubalgebra μ)
    {Z : Cn n} (hZ : Z ∈ zeroEigenspace D)
    (hZcent : ∀ A ∈ zeroEigenspace D, μ A Z = 0 ∧ μ Z A = 0) :
    leftMulOp μ Z * LinearMap.adjoint (leftMulOp μ Z) =
        LinearMap.adjoint (leftMulOp μ Z) * leftMulOp μ Z ∧
      rightMulOp μ Z * LinearMap.adjoint (rightMulOp μ Z) =
        LinearMap.adjoint (rightMulOp μ Z) * rightMulOp μ Z := by
  obtain ⟨hsup0p, horth0p⟩ := zeroEigenspace_sup_posEigenspace_eq_top_of_neg_bot
    (criticalPoint_decomposition_eq hμ hD hmom).1
    (negEigenspace_eq_bot_of_rightMulOp_mem_derivation hμ hleib hD hmom hR)
  obtain ⟨_, h0p, hp0, _⟩ := eigenspaces_closure_of_derivation hD
  obtain ⟨hLadj_der, hRadj_der⟩ := adjoint_mulOp_mem_derivation_of_leibniz hμ hleib hD hmom hR hZ
  have hLadj_Z : LinearMap.adjoint (leftMulOp μ Z) Z = 0 := ext_inner_left ℂ fun v ↦ by
    rcases Submodule.mem_sup.mp (hsup0p ▸ Submodule.mem_top :
      v ∈ zeroEigenspace D ⊔ posEigenspace D) with ⟨v0, hv0, vp, hvp, rfl⟩
    rw [inner_zero_right, LinearMap.adjoint_inner_right, leftMulOp_apply, AlgSpace.map_add_right,
      (hZcent v0 hv0).2, zero_add, ← inner_conj_symm, horth0p Z hZ _ (h0p Z hZ vp hvp), map_zero]
  have hRadj_Z : LinearMap.adjoint (rightMulOp μ Z) Z = 0 := ext_inner_left ℂ fun v ↦ by
    rcases Submodule.mem_sup.mp (hsup0p ▸ Submodule.mem_top :
      v ∈ zeroEigenspace D ⊔ posEigenspace D) with ⟨v0, hv0, vp, hvp, rfl⟩
    rw [inner_zero_right, LinearMap.adjoint_inner_right, rightMulOp_apply, AlgSpace.map_add_left,
      (hZcent v0 hv0).1, zero_add, ← inner_conj_symm, horth0p Z hZ _ (hp0 vp hvp Z hZ), map_zero]
  exact ⟨(sub_eq_zero.mp (by
      rw [← LieRing.of_associative_ring_bracket, lieBracket_derivation_leftMulOp hLadj_der Z,
        hLadj_Z]
      exact LinearMap.ext fun _ ↦ by simp)).symm,
    (sub_eq_zero.mp (by
      rw [← LieRing.of_associative_ring_bracket, lieBracket_derivation_rightMulOp hRadj_der Z,
        hRadj_Z]
      exact LinearMap.ext fun _ ↦ by simp)).symm⟩

private theorem posEigenspace_isNilpotentIdeal {μ : AlgSpace n} (hleib : IsLeibnizAlg μ)
    {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ) (hD_herm : LinearMap.adjoint D = D)
    (hneg : negEigenspace D = ⊥) :
    let _ := BracketAlg.toLeftLeibnizRing hleib; let _ := BracketAlg.toLeftLeibnizAlgebra hleib
    let Lp := (posEigenspace D).map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap
    IsLeibnizIdeal ℂ Lp ∧ IsNilpotentIdeal ℂ Lp := by
  classical
  intro _ _ Lp
  obtain ⟨hsup0p, _⟩ := zeroEigenspace_sup_posEigenspace_eq_top_of_neg_bot hD_herm hneg
  obtain ⟨_, h0p, hp0, hpp⟩ := eigenspaces_closure_of_derivation hD
  have hmemLp := mem_map_bracketAlg_symm_iff (μ := μ) (posEigenspace D)
  have hLp_id : IsLeibnizIdeal ℂ Lp := fun x y hy ↦ by
    rcases Submodule.mem_sup.mp (hsup0p ▸ Submodule.mem_top :
      x.val ∈ zeroEigenspace D ⊔ posEigenspace D) with ⟨x0, hx0, xp, hxp, hx_eq⟩
    have hy' : y.val ∈ posEigenspace D := (hmemLp y.val).mp hy
    refine ⟨(hmemLp _).mpr ?_, (hmemLp _).mpr ?_⟩
    · rw [← hx_eq, AlgSpace.map_add_left]
      exact add_mem (h0p x0 hx0 y.val hy') (hpp xp hxp y.val hy')
    · rw [← hx_eq, AlgSpace.map_add_right]
      exact add_mem (hp0 y.val hy' x0 hx0) (hpp y.val hy' xp hxp)
  have hD_symm : D.IsSymmetric := fun x y ↦ by rw [← LinearMap.adjoint_inner_right, hD_herm]
  let b := hD_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let ev := hD_symm.eigenvalues finrank_euclideanSpace_fin
  have heig_ev {lam : ℝ} {v : Cn n} (hv : v ∈ Module.End.eigenspace D (lam : ℂ)) (hv0 : v ≠ 0) :
      ∃ i : Fin n, ev i = lam := by
    by_contra hne; push Not at hne
    apply hv0; rw [← b.sum_repr' v]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h1 := congrArg (⟪b i, ·⟫_ℂ) (Module.End.mem_eigenspace_iff.mp hv)
    rw [← hD_symm (b i) v, hD_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i,
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at h1
    have hmul : ((ev i : ℂ) - lam) * ⟪b i, v⟫_ℂ = 0 := by linear_combination h1
    rw [(mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne (hne i))), zero_smul]
  let P : Finset ℝ := (Finset.univ.image ev).filter (0 < ·)
  by_cases hP : P.Nonempty
  · let δ := P.min' hP; let M := P.max' hP
    have hδ_pos : 0 < δ := (Finset.mem_filter.mp (P.min'_mem hP)).2
    have hP_mem (i : Fin n) (hi : 0 < ev i) : ev i ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ev (Finset.mem_univ i), hi⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (M / δ)
    have hKM : M < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK
    have hK_pos : 1 ≤ K :=
      Nat.succ_le_of_lt <| Nat.cast_pos.mp (by
        have := lt_of_lt_of_le hδ_pos (P.min'_le M (P.max'_mem hP)); nlinarith : 0 < (K : ℝ))
    let F : ℕ → Submodule ℂ (Cn n) := fun k ↦
      ⨆ (lam : ℝ) (_ : (k : ℝ) * δ ≤ lam), Module.End.eigenspace D (lam : ℂ)
    have hF1 : posEigenspace D ≤ F 1 := by
      rw [posEigenspace_def]; refine iSup₂_le fun lam hlam v hv ↦ ?_
      by_cases hv0 : v = 0
      · rw [hv0]; exact zero_mem _
      · obtain ⟨i, hi⟩ := heig_ev hv hv0
        refine Submodule.mem_iSup_of_mem lam (Submodule.mem_iSup_of_mem ?_ hv)
        rw [Nat.cast_one, one_mul, ← hi]; exact P.min'_le _ (hP_mem i (hi.symm ▸ hlam))
    have hFK : F K = ⊥ := eq_bot_iff.mpr <| iSup₂_le fun lam hlam v hv ↦
      (Submodule.mem_bot ℂ).mpr <| by
        by_contra hv0; obtain ⟨i, hi⟩ := heig_ev hv hv0
        have hpos : 0 < ev i := by rw [hi]; nlinarith [show (1 : ℝ) ≤ K by exact_mod_cast hK_pos]
        linarith [P.le_max' _ (hP_mem i hpos)]
    have hpow_le : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ idealLeftPowerSeries ℂ Lp k, x.val ∈ F k := fun k hk ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        rcases k with _ | k
        · exact fun x hx ↦ hF1 ((hmemLp x.val).mp hx)
        · intro x hx; rw [idealLeftPowerSeries_succ_succ] at hx
          induction hx using Submodule.span_induction with
          | mem _ hgen =>
            rcases hgen with ⟨a, ha, y, hy, rfl⟩
            exact (iSup₂_le fun lam₂ hlam₂ v hv ↦ by
              rw [Submodule.mem_comap, leftMulOp_apply]
              exact (iSup₂_le fun lam₁ hlam₁ u hu ↦ by
                rw [Submodule.mem_comap, rightMulOp_apply]
                exact Submodule.mem_iSup_of_mem (lam₁ + lam₂) (Submodule.mem_iSup_of_mem
                  (by push_cast at hlam₁ hlam₂ ⊢; linarith)
                  (by simpa [Complex.ofReal_add] using derivation_maps_eigenspace_add hD hu hv)) :
                F 1 ≤ (F (k + 2)).comap (rightMulOp μ v)) (hF1 ((hmemLp a.val).mp ha)) :
              F (k + 1) ≤ (F (k + 2)).comap (leftMulOp μ a.val)) (ih (by omega) y hy)
          | zero => exact zero_mem _
          | add _ _ _ _ ha hb => exact add_mem ha hb
          | smul c _ _ ha => exact Submodule.smul_mem _ c ha
    exact ⟨hLp_id, ⟨K, hK_pos, eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℂ).mpr
      (BracketAlg.ext ((Submodule.mem_bot ℂ).mp (hFK ▸ hpow_le K hK_pos x hx)))⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    have hpos_bot : posEigenspace D = ⊥ := eq_bot_iff.mpr <| by
      rw [posEigenspace_def]; refine iSup₂_le fun lam hlam v hv ↦ (Submodule.mem_bot ℂ).mpr ?_
      by_contra hv0; obtain ⟨i, hi⟩ := heig_ev hv hv0
      exact Finset.notMem_empty (ev i) (hP ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem ev (Finset.mem_univ i), hi.symm ▸ hlam⟩)
    exact ⟨hLp_id, ⟨1, le_rfl, eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℂ).mpr
      (BracketAlg.ext ((Submodule.mem_bot ℂ).mp (hpos_bot ▸ (hmemLp x.val).mp hx)))⟩⟩

private theorem posEigenspace_eq_leibnizNilradical_engine {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hleib : IsLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    (hR : ∀ A ∈ (posEigenspace D)ᗮ, rightMulOp μ A ∈ derivationSubalgebra μ) :
    let _ := BracketAlg.toLeftLeibnizRing hleib; let _ := BracketAlg.toLeftLeibnizAlgebra hleib
    (posEigenspace D).map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap =
      leibnizNilradical ℂ (BracketAlg μ) := by
  intro _ _
  have hD_herm := (criticalPoint_decomposition_eq hμ hD hmom).1
  have hneg := negEigenspace_eq_bot_of_rightMulOp_mem_derivation hμ hleib hD hmom hR
  obtain ⟨hsup0p, _⟩ := zeroEigenspace_sup_posEigenspace_eq_top_of_neg_bot hD_herm hneg
  obtain ⟨_, h0p, hp0, _⟩ := eigenspaces_closure_of_derivation hD
  let Lp := (posEigenspace D).map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap
  obtain ⟨hLp_id, hLp_nil⟩ := posEigenspace_isNilpotentIdeal hleib hD hD_herm hneg
  have hLp_le_N : Lp ≤ leibnizNilradical ℂ (BracketAlg μ) := le_leibnizNilradical hLp_id hLp_nil
  obtain ⟨hHsub, _, _, _, hhz_sup, _, hz_iff, _, hHrad_bot, _⟩ :=
    zeroEigenspace_isReductive_lie_of_rightMulOp_mem_derivation hμ hleib hD hmom hR
  let l₀ := zeroEigenspace D
  let h := Submodule.span ℂ {v : Cn n | ∃ A ∈ l₀, ∃ B ∈ l₀, μ A B = v}
  let z := hᗮ ⊓ l₀
  let Hsub := h.map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap
  let Zsub := z.map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap
  have hmemLp := mem_map_bracketAlg_symm_iff (μ := μ) (posEigenspace D)
  have hmemH := mem_map_bracketAlg_symm_iff (μ := μ) h
  have hmemZ := mem_map_bracketAlg_symm_iff (μ := μ) z
  have hZL_id : IsLeibnizIdeal ℂ (Zsub ⊔ Lp) := fun x y hy ↦ by
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rcases Submodule.mem_sup.mp (hsup0p ▸ Submodule.mem_top : x.val ∈ l₀ ⊔ posEigenspace D)
      with ⟨x0, hx0, xp, hxp, hx_eq⟩
    have hy₁' := (hmemZ y₁.val).mp hy₁
    rw [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie]
    refine ⟨add_mem (Submodule.mem_sup_right <| (hmemLp _).mpr ?_)
        (Submodule.mem_sup_right (hLp_id.lie_mem_right x hy₂)),
      add_mem (Submodule.mem_sup_right <| (hmemLp _).mpr ?_)
        (Submodule.mem_sup_right (hLp_id.lie_mem_left hy₂ x))⟩
    · rw [← hx_eq, AlgSpace.map_add_left, ((hz_iff y₁.val hy₁'.2).mp hy₁' x0 hx0).1, zero_add]
      exact hp0 xp hxp y₁.val hy₁'.2
    · rw [← hx_eq, AlgSpace.map_add_right, ((hz_iff y₁.val hy₁'.2).mp hy₁' x0 hx0).2, zero_add]
      exact h0p y₁.val hy₁'.2 xp hxp
  have hZL_le_rad : Zsub ⊔ Lp ≤ leibnizRadical ℂ (BracketAlg μ) := by
    obtain ⟨k, hk⟩ := isSolvableIdeal_of_isNilpotentIdeal hLp_id hLp_nil
    refine le_leibnizRadical hZL_id ⟨k + 1, le_bot_iff.mp ?_⟩
    rw [idealDerivedSeries_add]
    have h1 : idealDerivedSeries ℂ (Zsub ⊔ Lp) 1 ≤ Lp := by
      rw [idealDerivedSeries_succ, idealDerivedSeries_zero, leibnizProduct_le_iff]
      intro a ha b hb
      rcases Submodule.mem_sup.mp ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      rcases Submodule.mem_sup.mp hb with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      have ha₁' := (hmemZ a₁.val).mp ha₁; have hb₁' := (hmemZ b₁.val).mp hb₁
      rw [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_add]
      refine add_mem (add_mem ((hmemLp _).mpr ?_) (hLp_id.lie_mem_right a₁ hb₂))
        (add_mem (hLp_id.lie_mem_left ha₂ b₁) (hLp_id.lie_mem_right a₂ hb₂))
      rw [((hz_iff b₁.val hb₁'.2).mp hb₁' a₁.val ha₁'.2).1]; exact zero_mem _
    exact (idealDerivedSeries_mono h1 k).trans hk.le
  have hrad_le_ZL : leibnizRadical ℂ (BracketAlg μ) ≤ Zsub ⊔ Lp := by
    let R := leibnizRadical ℂ (BracketAlg μ)
    let _ := hHsub.toLeftLeibnizRing; let _ := hHsub.toLeftLeibnizAlgebra
    let I : Submodule ℂ Hsub := (R ⊓ Hsub).comap Hsub.subtype
    obtain ⟨k, hk⟩ := isSolvableIdeal_leibnizRadical ℂ (BracketAlg μ)
    have hI_ds : ∀ m, (idealDerivedSeries ℂ I m).map Hsub.subtype ≤ idealDerivedSeries ℂ R m := by
      intro m; induction m with
      | zero => rintro _ ⟨y, hy, rfl⟩; exact hy.1
      | succ m ih =>
        rw [idealDerivedSeries_succ, idealDerivedSeries_succ, Submodule.map_le_iff_le_comap,
          leibnizProduct_le_iff]
        exact fun a ha b hb ↦ lie_mem_leibnizProduct (ih ⟨a, ha, rfl⟩) (ih ⟨b, hb, rfl⟩)
    have hI_bot : I ≤ ⊥ := hHrad_bot ▸ le_leibnizRadical
      (fun a y hy ↦ ⟨⟨isLeibnizIdeal_leibnizRadical.lie_mem_right a.1 hy.1, hHsub _ a.2 _ hy.2⟩,
        ⟨isLeibnizIdeal_leibnizRadical.lie_mem_left hy.1 a.1, hHsub _ hy.2 _ a.2⟩⟩)
      ⟨k, eq_bot_iff.mpr fun y hy ↦ (Submodule.mem_bot ℂ).mpr
        (Subtype.ext ((Submodule.mem_bot ℂ).mp (hk ▸ hI_ds k ⟨y, hy, rfl⟩)))⟩
    intro x hx
    rcases Submodule.mem_sup.mp (hsup0p ▸ Submodule.mem_top : x.val ∈ l₀ ⊔ posEigenspace D)
      with ⟨x0, hx0, xp, hxp, hx_eq⟩
    rcases Submodule.mem_sup.mp (hhz_sup.symm ▸ hx0) with ⟨xh, hxh, xz, hxz, rfl⟩
    have hx_split : x = (⟨xh⟩ : BracketAlg μ) + (⟨xz⟩ + ⟨xp⟩) :=
      BracketAlg.ext (by change x.val = xh + (xz + xp); rw [← hx_eq]; abel)
    have hxzp : ((⟨xz⟩ : BracketAlg μ) + ⟨xp⟩) ∈ Zsub ⊔ Lp :=
      Submodule.add_mem_sup ((hmemZ _).mpr hxz) ((hmemLp _).mpr hxp)
    have hxh0 : xh = 0 := congrArg (fun u : Hsub ↦ u.1.val) <| (Submodule.mem_bot ℂ).mp <|
      hI_bot (x := (⟨⟨xh⟩, (hmemH _).mpr hxh⟩ : Hsub)) ⟨by
        change (⟨xh⟩ : BracketAlg μ) ∈ R
        rw [show (⟨xh⟩ : BracketAlg μ) = x - (⟨xz⟩ + ⟨xp⟩) by rw [hx_split]; abel]
        exact Submodule.sub_mem R hx (hZL_le_rad hxzp), (hmemH _).mpr hxh⟩
    exact (by rw [hx_split, show (⟨xh⟩ : BracketAlg μ) = 0 from BracketAlg.ext hxh0, zero_add] :
      x = (⟨xz⟩ : BracketAlg μ) + ⟨xp⟩) ▸ hxzp
  refine le_antisymm hLp_le_N fun x hx ↦ ?_
  rcases Submodule.mem_sup.mp (hrad_le_ZL (leibnizNilradical_le_leibnizRadical hx))
    with ⟨Z, hZ, y, hy, rfl⟩
  have hZ_nil : Z ∈ leibnizNilradical ℂ (BracketAlg μ) := by
    rw [show Z = Z + y - y by abel]; exact Submodule.sub_mem _ hx (hLp_le_N hy)
  have hZ' := (hmemZ Z.val).mp hZ
  obtain ⟨hLnorm, hRnorm⟩ :=
    mulOp_isNormal_of_leibniz hμ hleib hD hmom hR hZ'.2 ((hz_iff Z.val hZ'.2).mp hZ')
  obtain ⟨k, hk1, hk_bot⟩ := isNilpotentIdeal_leibnizNilradical ℂ (BracketAlg μ)
  have hLpow (m : ℕ) (hm : 1 ≤ m) (v : Cn n) :
      (⟨(leftMulOp μ Z.val ^ m) v⟩ : BracketAlg μ) ∈
        idealLeftPowerSeries ℂ (leibnizNilradical ℂ (BracketAlg μ)) m := by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · rw [pow_one, idealLeftPowerSeries_one]
        exact isLeibnizIdeal_leibnizNilradical.lie_mem_left hZ_nil ⟨v⟩
      · rw [pow_succ', mul_apply_eq_comp, idealLeftPowerSeries_succ_succ]
        exact lie_mem_leibnizProduct hZ_nil (ih (by omega))
  have hRpow (m : ℕ) (hm : 1 ≤ m) (v : Cn n) :
      (⟨(rightMulOp μ Z.val ^ m) v⟩ : BracketAlg μ) ∈
        idealLeftPowerSeries ℂ (leibnizNilradical ℂ (BracketAlg μ)) m := by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · rw [pow_one, idealLeftPowerSeries_one]
        exact isLeibnizIdeal_leibnizNilradical.lie_mem_right ⟨v⟩ hZ_nil
      · rw [pow_succ', mul_apply_eq_comp]
        exact leibnizProduct_idealLeftPowerSeries_le (leibnizNilradical ℂ (BracketAlg μ))
          (m + 1) 1 (by omega) le_rfl (lie_mem_leibnizProduct (ih (by omega)) hZ_nil)
  have hL0 : leftMulOp μ Z.val = 0 := eq_zero_of_isNormal_of_pow_eq_zero hLnorm <|
    LinearMap.ext fun v ↦
      congrArg BracketAlg.val ((Submodule.mem_bot ℂ).mp (hk_bot ▸ hLpow k hk1 v))
  have hR0 : rightMulOp μ Z.val = 0 := eq_zero_of_isNormal_of_pow_eq_zero hRnorm <|
    LinearMap.ext fun v ↦
      congrArg BracketAlg.val ((Submodule.mem_bot ℂ).mp (hk_bot ▸ hRpow k hk1 v))
  have hZ0 : Z = 0 := by
    by_contra hZne; have hZval_ne : Z.val ≠ 0 := fun h0 ↦ hZne (BracketAlg.ext h0)
    have hnonneg : 0 ≤ (⟪momentOp μ Z.val, Z.val⟫_ℂ).re := by
      rw [inner_momentOp_apply (stdBasis n) μ Z.val Z.val]
      have h1 (i : Fin n) : μ (stdBasis n i) Z.val = 0 := by
        simpa [rightMulOp_apply] using LinearMap.congr_fun hR0 (stdBasis n i)
      have h2 (i : Fin n) : μ Z.val (stdBasis n i) = 0 := by
        simpa [leftMulOp_apply] using LinearMap.congr_fun hL0 (stdBasis n i)
      simp only [h1, h2, inner_zero_left, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
      rw [Complex.re_sum]; refine Finset.sum_nonneg fun j _ ↦ ?_
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]; exact sq_nonneg _
    have hMZ : momentOp μ Z.val = (critScalar μ : ℂ) • Z.val := by
      rw [hmom, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        apply_eq_zero_of_mem_zeroEigenspace hZ'.2, add_zero]
    have hZnorm : (⟪Z.val, Z.val⟫_ℂ).re = ‖Z.val‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) Z.val
    rw [hMZ, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hZnorm] at hnonneg
    nlinarith [critScalar_neg hμ, sq_pos_of_pos (norm_pos_iff.mpr hZval_ne)]
  rw [hZ0, zero_add]; exact hy

private theorem restrictEnd_sum_commutators {m m0 : ℕ} {U : Submodule ℂ (Cn n)}
    (e : OrthonormalBasis (Fin m) ℂ U) (L La R Ra : Fin m0 → Module.End ℂ (Cn n))
    (hL : ∀ i, ∀ x ∈ U, L i x ∈ U) (hLa : ∀ i, ∀ x ∈ U, La i x ∈ U)
    (hR : ∀ i, ∀ x ∈ U, R i x ∈ U) (hRa : ∀ i, ∀ x ∈ U, Ra i x ∈ U)
    (hT : ∀ x ∈ U, (∑ i : Fin m0, (⁅L i, La i⁆ + ⁅R i, Ra i⁆)) x ∈ U) :
    restrictEnd (∑ i : Fin m0, (⁅L i, La i⁆ + ⁅R i, Ra i⁆)) U hT e =
      ∑ i : Fin m0,
        ((restrictEnd (L i) U (hL i) e * restrictEnd (La i) U (hLa i) e -
            restrictEnd (La i) U (hLa i) e * restrictEnd (L i) U (hL i) e) +
          (restrictEnd (R i) U (hR i) e * restrictEnd (Ra i) U (hRa i) e -
            restrictEnd (Ra i) U (hRa i) e * restrictEnd (R i) U (hR i) e)) :=
  LinearMap.ext fun x ↦ e.repr.symm.injective <| Subtype.ext <| by
    simp only [restrictEnd_apply, LinearIsometryEquiv.symm_apply_apply, LinearMap.sum_apply,
      map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [LieRing.of_associative_ring_bracket, LinearMap.add_apply, LinearMap.sub_apply,
        mul_apply_eq_comp, restrictEnd_apply, map_add, map_sub,
        LinearIsometryEquiv.symm_apply_apply, Submodule.coe_add, Submodule.coe_sub]

private theorem momentOp_restrict_posEigenspace_engine {m : ℕ} {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hleib : IsLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    (hR : ∀ A ∈ (posEigenspace D)ᗮ, rightMulOp μ A ∈ derivationSubalgebra μ)
    (e : OrthonormalBasis (Fin m) ℂ (posEigenspace D)) :
    let hpp := (eigenspaces_closure_of_derivation hD).2.2.2
    let hDpos := maps_posEigenspace_of_derivation D
    momentOp (restrictAlgSpace μ (posEigenspace D) hpp e) =
      (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn m)) +
        restrictEnd D (posEigenspace D) hDpos e := by
  intro hpp hDpos
  obtain ⟨hsup0p, horth0p⟩ := zeroEigenspace_sup_posEigenspace_eq_top_of_neg_bot
    (criticalPoint_decomposition_eq hμ hD hmom).1
    (negEigenspace_eq_bot_of_rightMulOp_mem_derivation hμ hleib hD hmom hR)
  obtain ⟨h00, h0p, hp0, _⟩ := eigenspaces_closure_of_derivation hD
  let m0 := Module.finrank ℂ (zeroEigenspace D)
  let e0 : OrthonormalBasis (Fin m0) ℂ (zeroEigenspace D) := stdOrthonormalBasis ℂ _
  let μn := restrictAlgSpace μ (posEigenspace D) hpp e
  have hMpos : ∀ x ∈ posEigenspace D, momentOp μ x ∈ posEigenspace D := fun x hx ↦ by
    rw [hmom, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact add_mem (Submodule.smul_mem _ _ hx) (hDpos x hx)
  have hM0 : ∀ x ∈ zeroEigenspace D, momentOp μ x ∈ zeroEigenspace D := fun x hx ↦ by
    rw [hmom, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      apply_eq_zero_of_mem_zeroEigenspace hx, add_zero]; exact Submodule.smul_mem _ _ hx
  have hM_restrict : restrictEnd (momentOp μ) (posEigenspace D) hMpos e =
      (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn m)) + restrictEnd D (posEigenspace D) hDpos e :=
    LinearMap.ext fun x ↦ e.repr.symm.injective <| Subtype.ext <| by
      simp only [restrictEnd_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        map_add, map_smul, LinearIsometryEquiv.symm_apply_apply, Submodule.coe_add,
        SetLike.val_smul, hmom]
  let Lf (i : Fin m0) := leftMulOp μ (e0 i : Cn n)
  let Rf (i : Fin m0) := rightMulOp μ (e0 i : Cn n)
  have hLf_zero (i : Fin m0) : ∀ u ∈ zeroEigenspace D, Lf i u ∈ zeroEigenspace D := fun u hu ↦ by
    rw [leftMulOp_apply]; exact h00 _ (e0 i).2 u hu
  have hLf_pos (i : Fin m0) : ∀ u ∈ posEigenspace D, Lf i u ∈ posEigenspace D := fun u hu ↦ by
    rw [leftMulOp_apply]; exact h0p _ (e0 i).2 u hu
  have hRf_zero (i : Fin m0) : ∀ u ∈ zeroEigenspace D, Rf i u ∈ zeroEigenspace D := fun u hu ↦ by
    rw [rightMulOp_apply]; exact h00 u hu _ (e0 i).2
  have hRf_pos (i : Fin m0) : ∀ u ∈ posEigenspace D, Rf i u ∈ posEigenspace D := fun u hu ↦ by
    rw [rightMulOp_apply]; exact hp0 u hu _ (e0 i).2
  let T_raw : Module.End ℂ (Cn n) :=
    ∑ i : Fin m0, (⁅Lf i, LinearMap.adjoint (Lf i)⁆ + ⁅Rf i, LinearMap.adjoint (Rf i)⁆)
  have hLadj (i : Fin m0) := adjoint_maps_of_maps_orthogonal_compl hsup0p horth0p
    (Lf i) (hLf_zero i) (hLf_pos i)
  have hRadj (i : Fin m0) := adjoint_maps_of_maps_orthogonal_compl hsup0p horth0p
    (Rf i) (hRf_zero i) (hRf_pos i)
  have hT_inv {U : Submodule ℂ (Cn n)} (hL : ∀ i, ∀ x ∈ U, Lf i x ∈ U)
      (hLa : ∀ i, ∀ x ∈ U, LinearMap.adjoint (Lf i) x ∈ U) (hR' : ∀ i, ∀ x ∈ U, Rf i x ∈ U)
      (hRa : ∀ i, ∀ x ∈ U, LinearMap.adjoint (Rf i) x ∈ U) : ∀ x ∈ U, T_raw x ∈ U := fun x hx ↦ by
    rw [LinearMap.sum_apply]; exact Submodule.sum_mem _ fun i _ ↦ add_mem
      (sub_mem (hL i _ (hLa i x hx)) (hLa i _ (hL i x hx)))
      (sub_mem (hR' i _ (hRa i x hx)) (hRa i _ (hR' i x hx)))
  have hT_pos := hT_inv hLf_pos (fun i ↦ (hLadj i).2) hRf_pos (fun i ↦ (hRadj i).2)
  have hT_zero := hT_inv hLf_zero (fun i ↦ (hLadj i).1) hRf_zero (fun i ↦ (hRadj i).1)
  let T := restrictEnd T_raw (posEigenspace D) hT_pos e
  have hsplit : restrictEnd (momentOp μ) (posEigenspace D) hMpos e = momentOp μn + (2 : ℂ) • T :=
    momentOp_restrictAlgSpace_eq μ hsup0p horth0p h00 h0p hp0 hpp hMpos e0 e
  have hT_raw_herm : LinearMap.adjoint T_raw = T_raw := by
    simp only [T_raw, map_sum, map_add, LieRing.of_associative_ring_bracket, map_sub,
      Module.End.mul_eq_comp, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  have hT_herm : LinearMap.adjoint T = T := by
    dsimp only [T]; rw [adjoint_restrictEnd T_raw (posEigenspace D) hT_pos (by rwa [hT_raw_herm])]
    simp only [hT_raw_herm]
  have hAorth (i : Fin m0) : (e0 i : Cn n) ∈ (posEigenspace D)ᗮ :=
    (Submodule.mem_orthogonal (posEigenspace D) _).mpr fun y hy ↦ by
      rw [← inner_conj_symm, horth0p _ (e0 i).2 y hy, map_zero]
  have htr_μn_T : LinearMap.trace ℂ (Cn m) (momentOp μn * T) = 0 := by
    have htr_op {S : Module.End ℂ (Cn n)} (hSd : S ∈ derivationSubalgebra μ)
        (hSad : LinearMap.adjoint S ∈ derivationSubalgebra μ)
        (hSp : ∀ x ∈ posEigenspace D, S x ∈ posEigenspace D)
        (hSap : ∀ x ∈ posEigenspace D, LinearMap.adjoint S x ∈ posEigenspace D) :
        LinearMap.trace ℂ (Cn m) (momentOp μn *
          (restrictEnd S (posEigenspace D) hSp e *
              restrictEnd (LinearMap.adjoint S) (posEigenspace D) hSap e -
            restrictEnd (LinearMap.adjoint S) (posEigenspace D) hSap e *
              restrictEnd S (posEigenspace D) hSp e)) = 0 := by
      rw [← adjoint_restrictEnd S (posEigenspace D) hSp hSap e]
      exact (trace_momentOp_commutator_adjoint_eq_zero_iff
        (restrictEnd_mem_derivationSubalgebra hpp hSd hSp e)).mpr
        (by rw [adjoint_restrictEnd S (posEigenspace D) hSp hSap e]
            exact restrictEnd_mem_derivationSubalgebra hpp hSad hSap e)
    rw [show T = _ from restrictEnd_sum_commutators e Lf (fun i ↦ LinearMap.adjoint (Lf i))
        Rf (fun i ↦ LinearMap.adjoint (Rf i)) hLf_pos (fun i ↦ (hLadj i).2) hRf_pos
        (fun i ↦ (hRadj i).2) hT_pos,
      Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨hLd, hRd⟩ := adjoint_mulOp_mem_derivation_of_leibniz hμ hleib hD hmom hR (e0 i).2
    rw [mul_add, map_add, htr_op (leftMulOp_mem_derivationSubalgebra hleib _) hLd (hLf_pos i)
        (hLadj i).2,
      htr_op (hR _ (hAorth i)) hRd (hRf_pos i) (hRadj i).2, add_zero]
  have htr_M_T :
      LinearMap.trace ℂ (Cn m) (restrictEnd (momentOp μ) (posEigenspace D) hMpos e * T) = 0 := by
    have htr_total : LinearMap.trace ℂ (Cn n) (momentOp μ * T_raw) = 0 := by
      dsimp only [T_raw]; rw [Finset.mul_sum, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      obtain ⟨hLd, hRd⟩ := adjoint_mulOp_mem_derivation_of_leibniz hμ hleib hD hmom hR (e0 i).2
      rw [mul_add, map_add, LieRing.of_associative_ring_bracket,
        LieRing.of_associative_ring_bracket,
        (trace_momentOp_commutator_adjoint_eq_zero_iff
          (leftMulOp_mem_derivationSubalgebra hleib _)).mpr hLd,
        (trace_momentOp_commutator_adjoint_eq_zero_iff (hR _ (hAorth i))).mpr hRd, add_zero]
    have htr_split := trace_eq_trace_restrictEnd_add hsup0p horth0p e0 e (T := momentOp μ * T_raw)
      (fun x hx ↦ hM0 _ (hT_zero x hx)) (fun x hx ↦ hMpos _ (hT_pos x hx))
    have hM0_scalar : restrictEnd (momentOp μ) (zeroEigenspace D) hM0 e0 =
        (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn m0)) :=
      LinearMap.ext fun x ↦ e0.repr.symm.injective <| Subtype.ext <| by
        simp only [restrictEnd_apply, LinearMap.smul_apply, one_apply_eq_self, map_smul,
          LinearIsometryEquiv.symm_apply_apply, SetLike.val_smul, hmom, LinearMap.add_apply,
          apply_eq_zero_of_mem_zeroEigenspace (e0.repr.symm x).2, add_zero]
    have htr_l0 : LinearMap.trace ℂ (Cn m0) (restrictEnd (momentOp μ * T_raw) (zeroEigenspace D)
        (fun x hx ↦ hM0 _ (hT_zero x hx)) e0) = 0 := by
      rw [restrictEnd_mul (momentOp μ) T_raw (zeroEigenspace D) hM0 hT_zero _ e0, hM0_scalar,
        smul_mul_assoc, one_mul, map_smul,
        restrictEnd_sum_commutators e0 Lf (fun i ↦ LinearMap.adjoint (Lf i))
          Rf (fun i ↦ LinearMap.adjoint (Rf i)) hLf_zero (fun i ↦ (hLadj i).1) hRf_zero
          (fun i ↦ (hRadj i).1) hT_zero,
        map_sum, Finset.sum_eq_zero fun i _ ↦ by
          rw [map_add, map_sub, map_sub, LinearMap.trace_mul_comm (R := ℂ), sub_self,
            LinearMap.trace_mul_comm (R := ℂ), sub_self, add_zero], smul_zero]
    rw [htr_total, htr_l0, zero_add,
      restrictEnd_mul (momentOp μ) T_raw (posEigenspace D) hMpos hT_pos _ e] at htr_split
    exact htr_split.symm
  have hT_zero_op : T = 0 := by
    have htr_T2 : LinearMap.trace ℂ (Cn m) (T * T) = 0 := by
      rw [hsplit, add_mul, map_add, htr_μn_T, zero_add, smul_mul_assoc, map_smul, smul_eq_mul,
        mul_eq_zero] at htr_M_T
      exact htr_M_T.resolve_left (by norm_num)
    exact congrArg HermitianEnd.val (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [← real_inner_self_eq_norm_sq, hermitianEnd_inner_def, htr_T2, Complex.zero_re] :
        ‖(⟨T, hT_herm⟩ : HermitianEnd m)‖ ^ 2 = 0)))
  rw [hT_zero_op, smul_zero, add_zero] at hsplit; exact hsplit.symm.trans hM_restrict

private theorem momentOp_zero_eq : momentOp (0 : AlgSpace n) = 0 := by
  rw [momentOp_def]
  have hL (i : Fin n) : leftMulOp (0 : AlgSpace n) (stdBasis n i) = 0 := LinearMap.ext fun _ ↦ rfl
  have hR (i : Fin n) : rightMulOp (0 : AlgSpace n) (stdBasis n i) = 0 := LinearMap.ext fun _ ↦ rfl
  simp [hL, hR]

private theorem restrict_posEigenspace_dichotomy_engine {m r : ℕ} {μ : AlgSpace n}
    {k : Fin r → ℤ} {d : Fin r → ℕ} (htype : HasCriticalType μ r k d)
    (hr : 1 < r) (hk0 : k ⟨0, htype.pos_r⟩ = 0)
    (hleib : IsLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    (hR : ∀ A ∈ (posEigenspace D)ᗮ, rightMulOp μ A ∈ derivationSubalgebra μ)
    (e : OrthonormalBasis (Fin m) ℂ (posEigenspace D)) :
    let hpp := (eigenspaces_closure_of_derivation hD).2.2.2
    let hDpos := maps_posEigenspace_of_derivation D
    let μn := restrictAlgSpace μ (posEigenspace D) hpp e
    (∀ hμn : μn ≠ 0, HasCriticalType μn (r - 1)
      (fun i ↦ k ⟨i.1 + 1, by omega⟩) (fun i ↦ d ⟨i.1 + 1, by omega⟩)) ∧
    (μn = 0 → restrictEnd D (posEigenspace D) hDpos e = (-critScalar μ : ℂ) • 1 ∧ r = 2 ∧
      k ⟨1, hr⟩ = 1 ∧ d ⟨1, hr⟩ = m ∧ d ⟨0, htype.pos_r⟩ + m = n ∧
      momentNormSq n (Projectivization.mk ℂ μ htype.ne_zero) = 4 / (d ⟨0, htype.pos_r⟩ : ℝ)) := by
  intro hpp hDpos μn
  obtain ⟨c, D', hc, hD', hmom', hdim'⟩ := htype.exists_decomp
  have hD_eq : D' = D :=
    (criticalPoint_decomposition_eq htype.ne_zero hD' hmom').2.2.2.2.1.trans
      (criticalPoint_decomposition_eq htype.ne_zero hD hmom).2.2.2.2.1.symm
  subst hD_eq
  obtain ⟨hsup0p, horth0p⟩ := zeroEigenspace_sup_posEigenspace_eq_top_of_neg_bot
    (criticalPoint_decomposition_eq htype.ne_zero hD hmom).1
    (negEigenspace_eq_bot_of_rightMulOp_mem_derivation htype.ne_zero hleib hD hmom hR)
  have hmom_n : momentOp μn = (critScalar μ : ℂ) • 1 + restrictEnd D' (posEigenspace D') hDpos e :=
    momentOp_restrict_posEigenspace_engine htype.ne_zero hleib hD hmom hR e
  have hDn_der := restrictEnd_mem_derivationSubalgebra hpp hD hDpos e
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hd0_add_m : d ⟨0, htype.pos_r⟩ + m = n := by
    have hz : Module.End.eigenspace ((c : ℂ) • D') (k ⟨0, htype.pos_r⟩ : ℂ) =
        zeroEigenspace D' := by
      rw [hk0, Int.cast_zero, zeroEigenspace_def]; ext v
      simp only [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, zero_smul, smul_eq_zero,
        hc0, false_or]
    rw [← hdim' ⟨0, htype.pos_r⟩, hz, ← finrank_euclideanSpace_fin (𝕜 := ℂ) (n := m),
      ← e.repr.toLinearEquiv.finrank_eq]
    exact finrank_add_eq_of_orthogonal_sup_top hsup0p horth0p
  let k' : Fin (r - 1) → ℤ := fun i ↦ k ⟨i.1 + 1, by omega⟩
  let d' : Fin (r - 1) → ℕ := fun i ↦ d ⟨i.1 + 1, by omega⟩
  have hk'_pos (i : Fin (r - 1)) : 0 < k' i := hk0 ▸
    htype.strictMono
      (Fin.mk_lt_mk.mpr (by omega) : (⟨0, htype.pos_r⟩ : Fin r) < ⟨i.1 + 1, by omega⟩)
  have hsum_d' : ∑ i : Fin (r - 1), d' i = m := by
    have hsplit : ∑ i : Fin r, d i = d ⟨0, htype.pos_r⟩ + ∑ i : Fin (r - 1), d' i := by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simpa [d', Fin.succ] using Fin.sum_univ_succ d
    have := htype.sum_d; omega
  have heig_le_pos (i : Fin (r - 1)) :
      Module.End.eigenspace ((c : ℂ) • D') (k' i : ℂ) ≤ posEigenspace D' := fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply] at hv
    have hDv : D' v = (((k' i : ℝ) / c : ℝ) : ℂ) • v := by
      have h1 := congrArg ((c : ℂ)⁻¹ • ·) hv
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_smul] at h1
      rw [h1]; congr 1; push_cast; field_simp [hc0]
    rw [posEigenspace_def]
    exact Submodule.mem_iSup_of_mem ((k' i : ℝ) / c)
      (Submodule.mem_iSup_of_mem (div_pos (Int.cast_pos.mpr (hk'_pos i)) hc)
        (Module.End.mem_eigenspace_iff.mpr hDv))
  have hdim_n (i : Fin (r - 1)) : Module.finrank ℂ (Module.End.eigenspace
      ((c : ℂ) • restrictEnd D' (posEigenspace D') hDpos e) (k' i : ℂ)) = d' i := by
    let φ : Module.End.eigenspace ((c : ℂ) • D') (k' i : ℂ) ≃ₗ[ℂ]
        Module.End.eigenspace ((c : ℂ) • restrictEnd D' (posEigenspace D') hDpos e) (k' i : ℂ) :=
      { toFun := fun v ↦ ⟨e.repr ⟨v.1, heig_le_pos i v.2⟩, by
          rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, restrictEnd_apply,
            LinearIsometryEquiv.symm_apply_apply, ← map_smul, ← map_smul]
          exact congrArg e.repr (Subtype.ext (Module.End.mem_eigenspace_iff.mp v.2))⟩
        invFun := fun w ↦ ⟨(e.repr.symm w.1).1, by
          rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply]
          have hw := Module.End.mem_eigenspace_iff.mp w.2
          rw [LinearMap.smul_apply, restrictEnd_apply] at hw
          exact congrArg Subtype.val (e.repr.injective (by
            rw [map_smul, map_smul, LinearIsometryEquiv.apply_symm_apply]; exact hw) :
            (c : ℂ) • (⟨D' (e.repr.symm w.1).1, hDpos _ (e.repr.symm w.1).2⟩ : posEigenspace D') =
              (k' i : ℂ) • e.repr.symm w.1)⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp)
        map_add' := fun _ _ ↦ Subtype.ext (by simp [← map_add])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [← map_smul]) }
    rw [← φ.finrank_eq]; exact hdim' ⟨i.1 + 1, by omega⟩
  have hgcd' : Finset.univ.gcd (fun i : Fin (r - 1) ↦ (k' i).natAbs) = 1 := by
    have hgcd := htype.coprime.resolve_left (fun h0 ↦ (hk'_pos ⟨0, by omega⟩).ne' (h0 ⟨1, hr⟩))
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hu : (Finset.univ : Finset (Fin (r' + 1))) =
        insert (0 : Fin (r' + 1)) (Finset.univ.image Fin.succ) := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    rw [hu, Finset.gcd_insert, Finset.gcd_image] at hgcd
    have h0abs : (k 0).natAbs = 0 := by
      rw [show (0 : Fin (r' + 1)) = ⟨0, htype.pos_r⟩ from rfl, hk0]; rfl
    simpa [k', h0abs, Function.comp_def, Fin.succ] using hgcd
  refine ⟨fun hμn ↦ ?_, fun hμn0 ↦ ?_⟩
  · rw [hasCriticalType_def]
    have hcrit_eq := (criticalPoint_decomposition_eq hμn hDn_der hmom_n).2.1
    exact ⟨hμn, by omega, fun a b hab ↦ htype.strictMono (Fin.mk_lt_mk.mpr (by omega)),
      fun i ↦ htype.pos_d _, hsum_d', Or.inr hgcd',
      c, restrictEnd D' (posEigenspace D') hDpos e, hc, hDn_der, hcrit_eq ▸ hmom_n, hdim_n⟩
  · have hDn_eq : restrictEnd D' (posEigenspace D') hDpos e = (-critScalar μ : ℂ) • 1 := by
      rw [hμn0, momentOp_zero_eq] at hmom_n
      simpa [neg_smul] using eq_neg_of_add_eq_zero_right hmom_n.symm
    have hki_eq (i : Fin (r - 1)) : (k' i : ℂ) = (c * (-critScalar μ) : ℂ) := by
      have hpos : 0 < Module.finrank ℂ (Module.End.eigenspace
          ((c : ℂ) • restrictEnd D' (posEigenspace D') hDpos e) (k' i : ℂ)) :=
        hdim_n i ▸ htype.pos_d _
      have hne : Module.End.eigenspace
          ((c : ℂ) • restrictEnd D' (posEigenspace D') hDpos e) (k' i : ℂ) ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
      obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      rw [Module.End.mem_eigenspace_iff, hDn_eq, smul_smul, LinearMap.smul_apply,
        one_apply_eq_self] at hv_mem
      have hcoef := (smul_eq_zero.mp (by rw [sub_smul, hv_mem, sub_self] :
        ((c : ℂ) * (-critScalar μ : ℂ) - (k' i : ℂ)) • v = 0)).resolve_right hv0
      simpa using (sub_eq_zero.mp hcoef).symm
    have hr2 : r = 2 := by
      by_contra hne
      have hlt : k' ⟨0, by omega⟩ < k' ⟨1, by omega⟩ :=
        show k ⟨0 + 1, by omega⟩ < k ⟨1 + 1, by omega⟩ from
          htype.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact hlt.ne (Int.cast_injective ((hki_eq ⟨0, by omega⟩).trans (hki_eq ⟨1, by omega⟩).symm))
    have huniv : (Finset.univ : Finset (Fin (r - 1))) = {⟨0, by omega⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
    have hk1 : k ⟨1, hr⟩ = 1 := by
      have h1 : (k' ⟨0, by omega⟩).natAbs = 1 := by simpa [huniv] using hgcd'
      have hpos1 := hk'_pos ⟨0, by omega⟩
      exact show k' ⟨0, by omega⟩ = 1 by omega
    have hd1 : d ⟨1, hr⟩ = m := by simpa [huniv, d'] using hsum_d'
    have hpair : (Finset.univ : Finset (Fin r)) = {⟨0, htype.pos_r⟩, ⟨1, hr⟩} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    have hval : momentNormSq n (Projectivization.mk ℂ μ htype.ne_zero) =
        4 / (d ⟨0, htype.pos_r⟩ : ℝ) := by
      rw [momentNormSq_eq_of_hasCriticalType_ne_zero htype (fun h0 ↦ by linarith [h0 ⟨1, hr⟩, hk1]),
        hpair, Finset.sum_pair (by intro h; exact absurd (congrArg Fin.val h) (by norm_num)),
        Finset.sum_pair (by intro h; exact absurd (congrArg Fin.val h) (by norm_num)),
        hk0, hk1, hd1]
      have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [← hd1]; exact (htype.pos_d _).ne')
      have hn_real : (n : ℝ) = (d ⟨0, htype.pos_r⟩ : ℝ) + (m : ℝ) := by
        exact_mod_cast hd0_add_m.symm
      simp only [Int.cast_zero, zero_mul, zero_pow two_ne_zero, zero_add, Int.cast_one, one_mul,
        one_pow]
      rw [hn_real, sq, mul_div_cancel_right₀ _ hm_pos, add_sub_cancel_right, div_eq_mul_inv]
    exact ⟨hDn_eq, hr2, hk1, hd1, hd0_add_m, hval⟩

end StructureEngine

/-! ### 3. Theorem 4.8 and Remark 4.8.1 -/

section Theorem48

variable {n m : ℕ}

/-- Theorem 4.8(i), left multiplication: $(L_A^\mu)^* \in \mathrm{Der}(\mu)$ for $A \in
\mathfrak{l}_0$. -/
theorem adjoint_leftMulOp_mem_derivation_of_mem_zeroEigenspace {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {A : Cn n} (hA : A ∈ zeroEigenspace D) :
    LinearMap.adjoint (leftMulOp μ A) ∈ derivationSubalgebra μ :=
  (adjoint_mulOp_mem_derivation_of_leibniz hμ hsym.isLeibnizAlg hD hmom
    (fun X _ ↦ rightMulOp_mem_derivationSubalgebra hsym X) hA).1

/-- Theorem 4.8(i), right multiplication: $(R_A^\mu)^* \in \mathrm{Der}(\mu)$ for $A \in
\mathfrak{l}_0$. -/
theorem adjoint_rightMulOp_mem_derivation_of_mem_zeroEigenspace {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {A : Cn n} (hA : A ∈ zeroEigenspace D) :
    LinearMap.adjoint (rightMulOp μ A) ∈ derivationSubalgebra μ :=
  (adjoint_mulOp_mem_derivation_of_leibniz hμ hsym.isLeibnizAlg hD hmom
    (fun X _ ↦ rightMulOp_mem_derivationSubalgebra hsym X) hA).2

/-- Theorem 4.8(ii): $\mathfrak{l}_0$ is a reductive Lie subalgebra decomposing orthogonally as
$\mathfrak{l}_0 = \mathfrak{h} \oplus \mathfrak{z}$ (semisimple Lie ideal plus center). -/
theorem zeroEigenspace_isReductive_lie {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D) :
    let l₀ := zeroEigenspace D
    let h := Submodule.span ℂ {v : Cn n | ∃ A ∈ l₀, ∃ B ∈ l₀, μ A B = v}
    let z := hᗮ ⊓ l₀
    let _ := BracketAlg.toLeftLeibnizRing hsym.isLeibnizAlg
    let _ := BracketAlg.toLeftLeibnizAlgebra hsym.isLeibnizAlg
    let Hsub : Submodule ℂ (BracketAlg μ) :=
      h.map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap
    ∃ (hHsub : IsLeibnizSubalgebra ℂ Hsub) (hHlie : ∀ x ∈ Hsub, ⁅x, x⁆ = 0),
      (∀ A ∈ l₀, ∀ B ∈ l₀, μ A B ∈ l₀) ∧ (∀ A ∈ l₀, μ A A = 0) ∧
      h ⊔ z = l₀ ∧ (∀ x ∈ h, ∀ y ∈ z, ⟪x, y⟫_ℂ = 0) ∧
      (∀ X ∈ l₀, X ∈ z ↔ ∀ A ∈ l₀, μ A X = 0 ∧ μ X A = 0) ∧
      (∀ A ∈ l₀, ∀ H ∈ h, μ A H ∈ h ∧ μ H A ∈ h) ∧
      (let _ := hHsub.toLeftLeibnizRing
       let _ := hHsub.toLeftLeibnizAlgebra
       leibnizRadical ℂ Hsub = ⊥) ∧
      (let _ := hHsub.toLieRing hHlie
       let _ := hHsub.toLieAlgebra hHlie
       LieAlgebra.IsSemisimple ℂ Hsub) :=
  zeroEigenspace_isReductive_lie_of_rightMulOp_mem_derivation hμ hsym.isLeibnizAlg hD hmom
    (fun X _ ↦ rightMulOp_mem_derivationSubalgebra hsym X)

/-- Theorem 4.8(iii), left multiplication: $L_Z^\mu$ is normal for $Z \in
\mathfrak{z}(\mathfrak{l}_0)$. -/
theorem leftMulOp_isNormal_of_mem_center_zeroEigenspace {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {Z : Cn n} (hZ : Z ∈ zeroEigenspace D)
    (hZcent : ∀ A ∈ zeroEigenspace D, μ A Z = 0 ∧ μ Z A = 0) :
    leftMulOp μ Z * LinearMap.adjoint (leftMulOp μ Z) =
      LinearMap.adjoint (leftMulOp μ Z) * leftMulOp μ Z :=
  (mulOp_isNormal_of_leibniz hμ hsym.isLeibnizAlg hD hmom
    (fun X _ ↦ rightMulOp_mem_derivationSubalgebra hsym X) hZ hZcent).1

/-- Theorem 4.8(iii), right multiplication: $R_Z^\mu$ is normal for $Z \in
\mathfrak{z}(\mathfrak{l}_0)$. -/
theorem rightMulOp_isNormal_of_mem_center_zeroEigenspace {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    {Z : Cn n} (hZ : Z ∈ zeroEigenspace D)
    (hZcent : ∀ A ∈ zeroEigenspace D, μ A Z = 0 ∧ μ Z A = 0) :
    rightMulOp μ Z * LinearMap.adjoint (rightMulOp μ Z) =
      LinearMap.adjoint (rightMulOp μ Z) * rightMulOp μ Z :=
  (mulOp_isNormal_of_leibniz hμ hsym.isLeibnizAlg hD hmom
    (fun X _ ↦ rightMulOp_mem_derivationSubalgebra hsym X) hZ hZcent).2

/-- Theorem 4.8(iv), nilradical equality: $\mathfrak{l}_+$ equals the nilradical of $\mu$. -/
theorem posEigenspace_eq_leibnizNilradical {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D) :
    let _ := BracketAlg.toLeftLeibnizRing hsym.isLeibnizAlg
    let _ := BracketAlg.toLeftLeibnizAlgebra hsym.isLeibnizAlg
    (posEigenspace D).map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap =
      leibnizNilradical ℂ (BracketAlg μ) :=
  posEigenspace_eq_leibnizNilradical_engine hμ hsym.isLeibnizAlg hD hmom
    (fun X _ ↦ rightMulOp_mem_derivationSubalgebra hsym X)

/-- Theorem 4.8(iv), restricted moment operator identity: $\mathrm{M}_{\mu_{\mathfrak{n}}} =
c_\mu I + D_\mu|_{\mathfrak{n}}$ on $\mathfrak{n} = \mathfrak{l}_+$. -/
theorem momentOp_restrict_posEigenspace_eq {μ : AlgSpace n} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    (e : OrthonormalBasis (Fin m) ℂ (posEigenspace D))
    (hpp : ∀ x ∈ posEigenspace D, ∀ y ∈ posEigenspace D, μ x y ∈ posEigenspace D)
    (hDpos : ∀ x ∈ posEigenspace D, D x ∈ posEigenspace D) :
    momentOp (restrictAlgSpace μ (posEigenspace D) hpp e) =
      (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn m)) +
        restrictEnd D (posEigenspace D) hDpos e :=
  momentOp_restrict_posEigenspace_engine hμ hsym.isLeibnizAlg hD hmom
    (fun X _ ↦ rightMulOp_mem_derivationSubalgebra hsym X) e

/-- Theorem 4.8(iv), sharp repaired dichotomy: on $\mathfrak{n} = \mathfrak{l}_+$, either
$\mu_{\mathfrak{n}} \neq 0$ and $[\mu_{\mathfrak{n}}] \in S_m$ is critical of type
$(k_2 < \dots < k_r; d_2, \dots, d_r)$, or $\mu_{\mathfrak{n}} = 0$ and $D|_{\mathfrak{n}} =
(-c_\mu) I$, $r = 2$, $k_2 = 1$, $d_2 = m$, $d_1 + m = n$, and $F_n([\mu]) = 4/d_1$. -/
theorem restrict_posEigenspace_dichotomy {r : ℕ} {μ : AlgSpace n}
    {k : Fin r → ℤ} {d : Fin r → ℕ} (htype : HasCriticalType μ r k d)
    (hr : 1 < r) (hk0 : k ⟨0, htype.pos_r⟩ = 0)
    (hsym : IsSymLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    (e : OrthonormalBasis (Fin m) ℂ (posEigenspace D))
    (hpp : ∀ x ∈ posEigenspace D, ∀ y ∈ posEigenspace D, μ x y ∈ posEigenspace D)
    (hDpos : ∀ x ∈ posEigenspace D, D x ∈ posEigenspace D) :
    let μn := restrictAlgSpace μ (posEigenspace D) hpp e
    IsSymLeibnizAlg μn ∧
    (∀ hμn : μn ≠ 0,
      HasCriticalType μn (r - 1) (fun i ↦ k ⟨i.1 + 1, by omega⟩)
        (fun i ↦ d ⟨i.1 + 1, by omega⟩)) ∧
    (μn = 0 →
      restrictEnd D (posEigenspace D) hDpos e = (-critScalar μ : ℂ) • (1 : Module.End ℂ (Cn m)) ∧
      r = 2 ∧ k ⟨1, hr⟩ = 1 ∧ d ⟨1, hr⟩ = m ∧ d ⟨0, htype.pos_r⟩ + m = n ∧
      momentNormSq n (Projectivization.mk ℂ μ htype.ne_zero) = 4 / (d ⟨0, htype.pos_r⟩ : ℝ)) :=
  ⟨isSymLeibnizAlg_restrictAlgSpace hsym hpp e,
    restrict_posEigenspace_dichotomy_engine htype hr hk0 hsym.isLeibnizAlg hD hmom
      (fun X _ ↦ rightMulOp_mem_derivationSubalgebra hsym X) e⟩

/-- Remark 4.8.1: for any critical point $[\mu] \in L_n$ with
$\mathrm{M}_\mu = c_\mu I + D$ and $R_A^\mu \in \mathrm{Der}(\mu)$ for all
$A \in \mathfrak{n}^\perp$, we have $\mathfrak{l}_- = 0$ and all four conclusions (i)--(iv) of
Theorem 4.8 hold (with $\mu_{\mathfrak{n}} \in \mathscr{L}_m$). -/
theorem remark_structure_of_rightMulOp_mem_derivation {r : ℕ} {μ : AlgSpace n}
    {k : Fin r → ℤ} {d : Fin r → ℕ} (htype : HasCriticalType μ r k d)
    (hr : 1 < r) (hk0 : k ⟨0, htype.pos_r⟩ = 0)
    (hleib : IsLeibnizAlg μ) {D : Module.End ℂ (Cn n)} (hD : D ∈ derivationSubalgebra μ)
    (hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn n)) + D)
    (hR : ∀ A ∈ (posEigenspace D)ᗮ, rightMulOp μ A ∈ derivationSubalgebra μ)
    (e : OrthonormalBasis (Fin m) ℂ (posEigenspace D))
    (hpp : ∀ x ∈ posEigenspace D, ∀ y ∈ posEigenspace D, μ x y ∈ posEigenspace D)
    (hDpos : ∀ x ∈ posEigenspace D, D x ∈ posEigenspace D) :
    let l₀ := zeroEigenspace D
    let h := Submodule.span ℂ {v : Cn n | ∃ A ∈ l₀, ∃ B ∈ l₀, μ A B = v}
    let z := hᗮ ⊓ l₀
    let _ := BracketAlg.toLeftLeibnizRing hleib
    let _ := BracketAlg.toLeftLeibnizAlgebra hleib
    let Hsub : Submodule ℂ (BracketAlg μ) :=
      h.map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap
    let μn := restrictAlgSpace μ (posEigenspace D) hpp e
    negEigenspace D = ⊥ ∧
    (∀ A ∈ l₀,
      LinearMap.adjoint (leftMulOp μ A) ∈ derivationSubalgebra μ ∧
        LinearMap.adjoint (rightMulOp μ A) ∈ derivationSubalgebra μ) ∧
    (∃ (hHsub : IsLeibnizSubalgebra ℂ Hsub) (hHlie : ∀ x ∈ Hsub, ⁅x, x⁆ = 0),
      (∀ A ∈ l₀, ∀ B ∈ l₀, μ A B ∈ l₀) ∧ (∀ A ∈ l₀, μ A A = 0) ∧
      h ⊔ z = l₀ ∧ (∀ x ∈ h, ∀ y ∈ z, ⟪x, y⟫_ℂ = 0) ∧
      (∀ X ∈ l₀, X ∈ z ↔ ∀ A ∈ l₀, μ A X = 0 ∧ μ X A = 0) ∧
      (∀ A ∈ l₀, ∀ H ∈ h, μ A H ∈ h ∧ μ H A ∈ h) ∧
      (let _ := hHsub.toLeftLeibnizRing
       let _ := hHsub.toLeftLeibnizAlgebra
       leibnizRadical ℂ Hsub = ⊥) ∧
      (let _ := hHsub.toLieRing hHlie
       let _ := hHsub.toLieAlgebra hHlie
       LieAlgebra.IsSemisimple ℂ Hsub)) ∧
    (∀ Z ∈ l₀, (∀ A ∈ l₀, μ A Z = 0 ∧ μ Z A = 0) →
      leftMulOp μ Z * LinearMap.adjoint (leftMulOp μ Z) =
          LinearMap.adjoint (leftMulOp μ Z) * leftMulOp μ Z ∧
        rightMulOp μ Z * LinearMap.adjoint (rightMulOp μ Z) =
          LinearMap.adjoint (rightMulOp μ Z) * rightMulOp μ Z) ∧
    (posEigenspace D).map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap =
      leibnizNilradical ℂ (BracketAlg μ) ∧
    IsLeibnizAlg μn ∧
    momentOp μn = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn m)) +
      restrictEnd D (posEigenspace D) hDpos e ∧
    (∀ hμn : μn ≠ 0,
      HasCriticalType μn (r - 1) (fun i ↦ k ⟨i.1 + 1, by omega⟩)
        (fun i ↦ d ⟨i.1 + 1, by omega⟩)) ∧
    (μn = 0 →
      restrictEnd D (posEigenspace D) hDpos e = (-critScalar μ : ℂ) • (1 : Module.End ℂ (Cn m)) ∧
      r = 2 ∧ k ⟨1, hr⟩ = 1 ∧ d ⟨1, hr⟩ = m ∧ d ⟨0, htype.pos_r⟩ + m = n ∧
      momentNormSq n (Projectivization.mk ℂ μ htype.ne_zero) = 4 / (d ⟨0, htype.pos_r⟩ : ℝ)) := by
  have hdich := restrict_posEigenspace_dichotomy_engine htype hr hk0 hleib hD hmom hR e
  exact ⟨negEigenspace_eq_bot_of_rightMulOp_mem_derivation htype.ne_zero hleib hD hmom hR,
    fun A hA ↦ adjoint_mulOp_mem_derivation_of_leibniz htype.ne_zero hleib hD hmom hR hA,
    zeroEigenspace_isReductive_lie_of_rightMulOp_mem_derivation htype.ne_zero hleib hD hmom hR,
    fun Z hZ hZc ↦ mulOp_isNormal_of_leibniz htype.ne_zero hleib hD hmom hR hZ hZc,
    posEigenspace_eq_leibnizNilradical_engine htype.ne_zero hleib hD hmom hR,
    isLeibnizAlg_restrictAlgSpace hleib hpp e,
    momentOp_restrict_posEigenspace_engine htype.ne_zero hleib hD hmom hR e,
    hdich.1, hdich.2⟩

end Theorem48

/-! ### 4. Erratum 1 Counterexample (Abelian Nilradical in Theorem 4.8(iv)) -/

section Erratum1

/-- The unique 2-dimensional non-abelian complex Lie algebra (`[e_0, e_1] = e_1`,
`[e_1, e_0] = -e_1`), from Section 5.1 (`main.tex:773`). -/
def twoDimNonAbelianLie : AlgSpace 2 where
  toBilin :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0) • stdBasis 2 1
          map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, ← add_smul]; congr 1; ring
          map_smul' := fun _ _ ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]; congr 1; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PiLp.add_apply, ← add_smul]
        congr 1; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, PiLp.smul_apply,
          smul_eq_mul, RingHom.id_apply, smul_smul]; congr 1; ring }

@[simp, grind =]
theorem twoDimNonAbelianLie_apply (x y : Cn 2) :
    twoDimNonAbelianLie x y = (x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0) • stdBasis 2 1 := by rfl

private theorem stdBasis_eq_basisFun (k : ℕ) :
    stdBasis k = EuclideanSpace.basisFun (Fin k) ℂ := rfl

private theorem stdBasis2_ofLp (i j : Fin 2) :
    (stdBasis 2 i).ofLp j = if j = i then 1 else 0 := by
  rw [stdBasis_eq_basisFun]; simp [EuclideanSpace.basisFun_apply]

private theorem twoDimNonAbelianLie_ne_zero : twoDimNonAbelianLie ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun ν : AlgSpace 2 ↦ (ν (stdBasis 2 0) (stdBasis 2 1)).ofLp 1) h0
  simp [twoDimNonAbelianLie_apply, stdBasis2_ofLp] at h

private theorem twoDimNonAbelianLie_isLieAlg : IsLieAlg twoDimNonAbelianLie := by
  rw [isLieAlg_def, isLeibnizAlg_def]
  refine ⟨fun x ↦ by rw [twoDimNonAbelianLie_apply]; simp [mul_comm], fun x y z ↦ ?_⟩
  simp only [twoDimNonAbelianLie_apply, PiLp.smul_apply, smul_eq_mul, stdBasis2_ofLp]
  rw [← add_smul]; congr 1; norm_num; ring

private theorem momentOp_twoDimNonAbelianLie (x : Cn 2) :
    momentOp twoDimNonAbelianLie x = (-4 * x.ofLp 0) • stdBasis 2 0 := by
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [inner_momentOp_apply (stdBasis 2) twoDimNonAbelianLie x y]
  have hbi (i : Fin 2) (v : Cn 2) : ⟪stdBasis 2 i, v⟫_ℂ = v.ofLp i := by
    rw [stdBasis_eq_basisFun]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hbir (i : Fin 2) (v : Cn 2) : ⟪v, stdBasis 2 i⟫_ℂ = starRingEnd ℂ (v.ofLp i) := by
    rw [← inner_conj_symm, hbi]
  simp only [Fin.sum_univ_two, twoDimNonAbelianLie_apply, inner_smul_left, hbi, hbir, map_mul,
    starRingEnd_self_apply, PiLp.smul_apply, smul_eq_mul, stdBasis2_ofLp, map_neg, map_ofNat]
  norm_num; ring

/-- Erratum 1 counterexample: `twoDimNonAbelianLie` is a critical point of
$F_2 : S_2 \to \mathbb{R}$ of type $(0 < 1; 1, 1)$ with critical value $4$ and 1-dimensional
nilradical $\mathfrak{l}_+ = \mathbb{C} e_1$, yet $\mu|_{\mathfrak{l}_+ \times \mathfrak{l}_+} = 0$,
so $\mu_{\mathfrak{n}} = 0$ does not define a point in $S_1 \subseteq \mathbb{P}V_1$. -/
theorem erratum_structure_iv_abelian_nilradical_counterexample :
    let μ := twoDimNonAbelianLie
    let D := momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn 2))
    ∃ (hμ : μ ≠ 0) (hsym : IsSymLeibnizAlg μ)
      (hpp : ∀ x ∈ posEigenspace D, ∀ y ∈ posEigenspace D, μ x y ∈ posEigenspace D),
      IsLieAlg μ ∧ IsCriticalPoint (Projectivization.mk ℂ μ hμ) ∧
      HasCriticalType μ 2 ![0, 1] ![1, 1] ∧
      momentNormSq 2 (Projectivization.mk ℂ μ hμ) = 4 ∧
      Module.finrank ℂ (posEigenspace D) = 1 ∧
      (let _ := BracketAlg.toLeftLeibnizRing hsym.isLeibnizAlg
       let _ := BracketAlg.toLeftLeibnizAlgebra hsym.isLeibnizAlg
       (posEigenspace D).map (BracketAlg.linearEquiv (μ := μ)).symm.toLinearMap =
         leibnizNilradical ℂ (BracketAlg μ)) ∧
      (∀ x ∈ posEigenspace D, ∀ y ∈ posEigenspace D, μ x y = 0) ∧
      (∀ e : OrthonormalBasis (Fin 1) ℂ (posEigenspace D),
        restrictAlgSpace μ (posEigenspace D) hpp e = 0) := by
  intro μ D
  have hμ : μ ≠ 0 := twoDimNonAbelianLie_ne_zero
  have hlie : IsLieAlg μ := twoDimNonAbelianLie_isLieAlg
  have hsym : IsSymLeibnizAlg μ := hlie.isSymLeibnizAlg
  let D₀ : Module.End ℂ (Cn 2) :=
    { toFun := fun x ↦ (4 * x.ofLp 1) • stdBasis 2 1
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, ← add_smul]; congr 1; ring
      map_smul' := fun _ _ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]; congr 1; ring }
  have hD₀_der : D₀ ∈ derivationSubalgebra μ := by
    rw [mem_derivationSubalgebra_iff, isAlgDerivation_def]; intro x y
    simp only [D₀, LinearMap.coe_mk, AddHom.coe_mk, μ, twoDimNonAbelianLie_apply, PiLp.smul_apply,
      smul_eq_mul, stdBasis2_ofLp]; rw [← add_smul]; congr 1; norm_num; ring
  have hmom₀ : momentOp μ = ((-4 : ℝ) : ℂ) • (1 : Module.End ℂ (Cn 2)) + D₀ :=
    LinearMap.ext fun x ↦ by
      rw [momentOp_twoDimNonAbelianLie, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self]; ext i; fin_cases i <;> simp [D₀, stdBasis2_ofLp]
  have hcritScalar : critScalar μ = -4 := (criticalPoint_decomposition_eq hμ hD₀_der hmom₀).2.1.symm
  have hD_eq : D = D₀ := by dsimp only [D]; rw [hmom₀, hcritScalar]; abel
  have hD_der : D ∈ derivationSubalgebra μ := hD_eq ▸ hD₀_der
  have hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn 2)) + D := by
    dsimp only [D]; abel
  have hmem_span {j : Fin 2} {x : Cn 2} (h0 : ∀ i ≠ j, x.ofLp i = 0) :
      x ∈ Submodule.span ℂ {stdBasis 2 j} := by
    rw [show x = x.ofLp j • stdBasis 2 j by
      ext i; by_cases hij : i = j
      · subst hij; simp [stdBasis2_ofLp]
      · simp [stdBasis2_ofLp, hij, h0 i hij]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hD₀_eig0 : Module.End.eigenspace D₀ 0 = Submodule.span ℂ {stdBasis 2 0} := by
    refine le_antisymm (fun x hx ↦ hmem_span fun i hi ↦ ?_) ?_
    · rw [Module.End.mem_eigenspace_iff, zero_smul] at hx
      have hx1 : (4 : ℂ) * x.ofLp 1 = 0 := by
        simpa [D₀, stdBasis2_ofLp] using congrArg (fun v : Cn 2 ↦ v.ofLp 1) hx
      have hx1' : x.ofLp 1 = 0 := (mul_eq_zero.mp hx1).resolve_left (by norm_num)
      fin_cases i
      · exact absurd rfl hi
      · exact hx1'
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Module.End.mem_eigenspace_iff, zero_smul]
      ext i; fin_cases i <;> simp [D₀, stdBasis2_ofLp]
  have hD₀_eig4 : Module.End.eigenspace D₀ 4 = Submodule.span ℂ {stdBasis 2 1} := by
    refine le_antisymm (fun x hx ↦ hmem_span fun i hi ↦ ?_) ?_
    · rw [Module.End.mem_eigenspace_iff] at hx
      have hx0 : (0 : ℂ) = 4 * x.ofLp 0 := by
        simpa [D₀, stdBasis2_ofLp] using congrArg (fun v : Cn 2 ↦ v.ofLp 0) hx
      have hx0' : x.ofLp 0 = 0 := (mul_eq_zero.mp hx0.symm).resolve_left (by norm_num)
      fin_cases i
      · exact hx0'
      · exact absurd rfl hi
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [D₀, stdBasis2_ofLp]
  have hspan_dim (j : Fin 2) : Module.finrank ℂ (Submodule.span ℂ {stdBasis 2 j}) = 1 :=
    finrank_span_singleton ((stdBasis 2).orthonormal.ne_zero j)
  have htype : HasCriticalType μ 2 ![0, 1] ![1, 1] := by
    rw [hasCriticalType_def]
    have hmono : StrictMono (![0, 1] : Fin 2 → ℤ) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    have hgcd : Finset.univ.gcd (fun i : Fin 2 ↦ ((![0, 1] : Fin 2 → ℤ) i).natAbs) = 1 := by
      rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.gcd_insert,
        Finset.gcd_singleton]
      simp
    have hscale (a : ℂ) : Module.End.eigenspace (((1 / 4 : ℝ) : ℂ) • D) a =
        Module.End.eigenspace D₀ (4 * a) := by
      rw [hD_eq]; ext x
      simp only [Module.End.mem_eigenspace_iff, LinearMap.smul_apply]
      have h4 : (4 : ℂ) * ((1 / 4 : ℝ) : ℂ) = 1 := by norm_num
      constructor <;> intro h
      · have h1 := congrArg ((4 : ℂ) • ·) h
        rwa [smul_smul, smul_smul, h4, one_smul] at h1
      · have h1 := congrArg (((1 / 4 : ℝ) : ℂ) • ·) h
        rwa [smul_smul, ← mul_assoc, mul_comm ((1 / 4 : ℝ) : ℂ) 4, h4, one_mul] at h1
    refine ⟨hμ, by norm_num, hmono, fun i ↦ by fin_cases i <;> simp,
      by simp [Fin.sum_univ_two], Or.inr hgcd, 1 / 4, D, by norm_num, hD_der, hmom, fun i ↦ ?_⟩
    fin_cases i
    · change Module.finrank ℂ (Module.End.eigenspace (((1 / 4 : ℝ) : ℂ) • D) ((0 : ℤ) : ℂ)) = 1
      rw [Int.cast_zero, hscale, mul_zero, hD₀_eig0]; exact hspan_dim 0
    · change Module.finrank ℂ (Module.End.eigenspace (((1 / 4 : ℝ) : ℂ) • D) ((1 : ℤ) : ℂ)) = 1
      rw [Int.cast_one, hscale, mul_one, hD₀_eig4]; exact hspan_dim 1
  have hpos_eq : posEigenspace D = Submodule.span ℂ {stdBasis 2 1} := by
    refine le_antisymm ?_ ?_
    · rw [posEigenspace_def]; refine iSup₂_le fun lam hlam x hx ↦ hmem_span fun i hi ↦ ?_
      have hi0 : i = 0 := by fin_cases i <;> simp_all
      subst hi0; rw [hD_eq, Module.End.mem_eigenspace_iff] at hx
      have h0 : 0 = (lam : ℂ) * x.ofLp 0 := by
        simpa [D₀, stdBasis2_ofLp] using congrArg (fun v : Cn 2 ↦ v.ofLp 0) hx
      exact (mul_eq_zero.mp h0.symm).resolve_left (Complex.ofReal_ne_zero.mpr hlam.ne')
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, posEigenspace_def]
      refine Submodule.mem_iSup_of_mem 4 (Submodule.mem_iSup_of_mem (by norm_num) ?_)
      rw [hD_eq, Module.End.mem_eigenspace_iff]; ext i; fin_cases i <;> simp [D₀, stdBasis2_ofLp]
  have hab : ∀ x ∈ posEigenspace D, ∀ y ∈ posEigenspace D, μ x y = 0 := by
    intro x hx y hy; rw [hpos_eq, Submodule.mem_span_singleton] at hx hy
    rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
    simp [μ, twoDimNonAbelianLie_apply, stdBasis2_ofLp]
  have hpp : ∀ x ∈ posEigenspace D, ∀ y ∈ posEigenspace D, μ x y ∈ posEigenspace D :=
    fun x hx y hy ↦ by rw [hab x hx y hy]; exact zero_mem _
  have hval : momentNormSq 2 (Projectivization.mk ℂ μ hμ) = 4 := by
    have h := momentNormSq_eq_of_hasCriticalType_ne_zero htype (fun h0 ↦ by simpa using h0 1)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    norm_num at h; exact h
  exact ⟨hμ, hsym, hpp, hlie, htype.isCriticalPoint, htype, hval,
    by rw [hpos_eq]; exact hspan_dim 1,
    posEigenspace_eq_leibnizNilradical hμ hsym hD_der hmom, hab, fun e ↦
    (restrictAlgSpace_eq_zero_iff μ (posEigenspace D) hpp e).mpr hab⟩

end Erratum1

end

end Papers.arxiv_2301_13203
