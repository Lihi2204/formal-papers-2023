module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v1),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.SectorFubini
public import Papers.arxiv_2311_12870.CandidateAction
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The Dirac Interaction Operator, Domain Density, and Symmetry

This module defines the closed-domain candidate operator $\hat H_\mathrm{I}$ on
$\mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U$ as an unbounded `LinearPMap` on `FockHilbert`,
and formalizes Sections 6 and 7 of Mads J. Damgaard, *Self-adjointness of a simplified Dirac
interaction operator without any cutoffs* (`arXiv:2311.12870v1`), proved under standard Lean axioms.

## Main declarations and source correspondence

* Section 3 & Section 7 domain linearity: `aOpFockFn_add_ae_of_inDomainV`,
  `inDomainU_add_of_inDomainV`, `inDomainH_zero`, `inDomainH_add`, `inDomainH_smul`,
  `domainSubmodule`, `aOpFockKet`, `diracInteractionOp`.
* Section 6 (`\label{sect_density}`): `dense_domain_diracInteractionOp`.
* Section 7 (`\label{sect_sym}`, Eq. `\label{limit_of_symmetry_diviation}` & lines 1851–1868):
  `tendsto_inner_cutoffAPlusLp_projTComplSector_zero`, `tendsto_inner_cutoffAPlusLp_zero`,
  `isFormalAdjoint_diracInteractionOp`.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2311_12870

private theorem lintegral_mul_sq_le_di {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∫⁻ q, u q * v q ∂μ) ^ 2 ≤ (∫⁻ q, u q ^ 2 ∂μ) * ∫⁻ q, v q ^ 2 ∂μ := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h2 := ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hu hv)
    (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at h2
  simp only [Pi.mul_apply, one_div] at h2
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, ENNReal.rpow_one] at h2
  simp only [ENNReal.rpow_two] at h2
  exact h2

private theorem enorm_sq_eq_ofReal_di (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm]

private theorem norm_toLp_eq_toReal_eLpNorm {n : ℕ} {f : ConfigSpace n → ℂ}
    (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ = (eLpNorm f 2 volume).toReal :=
  Lp.norm_toLp f hf

private theorem tendsto_fock_sector_norm_zero (φ : FockHilbert) :
    Tendsto (fun n : ℕ ↦ ‖φ n‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ ‖φ n‖ ^ 2) atTop (𝓝 0) :=
    (summable_fock_norm_sq φ).tendsto_atTop_zero
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at ht
  exact ht.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

private theorem tendsto_vSectorFn_eLpNorm_zero {φ : FockHilbert} (hφ : inDomainV φ) :
    Tendsto (fun n : ℕ ↦ (eLpNorm (vSectorFn φ n) 2 volume).toReal) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ (eLpNorm (vSectorFn φ n) 2 volume).toReal ^ 2) atTop (𝓝 0) :=
    ((inDomainV_iff φ).mp hφ).2.tendsto_atTop_zero
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at ht
  exact ht.congr fun n ↦ Real.sqrt_sq ENNReal.toReal_nonneg

/-! ### 1. Domain Linearity, Submodule $\mathrm{Dom}(\hat H_\mathrm{I})$, `diracInteractionOp` -/

/-- Unconditional almost-everywhere additivity of `aOpFockFn` on $V$. -/
theorem aOpFockFn_add_ae_of_inDomainV {φ ψ : FockHilbert} (hφ : inDomainV φ)
    (hψ : inDomainV ψ) (n : ℕ) :
    aOpFockFn (φ + ψ) n =ᵐ[volume] aOpFockFn φ n + aOpFockFn ψ n :=
  aOpFockFn_add_ae
    (fun m i ↦ ae_integrable_inv_sqrt_norm_mul_insertCoord_of_inDomainV hφ m i)
    (fun m i ↦ ae_integrable_inv_sqrt_norm_mul_insertCoord_of_inDomainV hψ m i) n

/-- Almost-everywhere $\mathbb{C}$-homogeneity of `aOpFockFn`. -/
theorem aOpFockFn_smul_ae (c : ℂ) (ψ : FockHilbert) (n : ℕ) :
    aOpFockFn (c • ψ) n =ᵐ[volume] c • aOpFockFn ψ n := by
  have hsec : ∀ k : ℕ, (((c • ψ) k : SectorHilbert k) : ConfigSpace k → ℂ) =ᵐ[volume]
      c • (ψ k : ConfigSpace k → ℂ) := fun k ↦ Lp.coeFn_smul c (ψ k)
  rw [aOpFockFn_def, aOpFockFn_def]
  refine (aOpSector_congr_ae hsec n).trans ?_
  cases n with
  | zero => rw [aOpSector_zero, aOpSector_zero, aMinusSector_smul]
  | succ m =>
    refine Eventually.of_forall fun x ↦ ?_
    simp only [aOpSector_succ, aPlusSector_smul, aMinusSector_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Unconditional additivity of $U$ when both summands lie in $V$. -/
theorem inDomainU_add_of_inDomainV {φ ψ : FockHilbert} (hφV : inDomainV φ)
    (hψV : inDomainV ψ) (hφU : inDomainU φ) (hψU : inDomainU ψ) : inDomainU (φ + ψ) :=
  inDomainU_add
    (fun m i ↦ ae_integrable_inv_sqrt_norm_mul_insertCoord_of_inDomainV hφV m i)
    (fun m i ↦ ae_integrable_inv_sqrt_norm_mul_insertCoord_of_inDomainV hψV m i) hφU hψU

/-- The zero state belongs to $\mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U$. -/
@[simp]
theorem inDomainH_zero : inDomainH 0 := by
  rw [inDomainH_iff]
  exact ⟨inDomainV_zero, inDomainU_zero⟩

/-- The domain $\mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U$ is closed under addition. -/
theorem inDomainH_add {φ ψ : FockHilbert} (hφ : inDomainH φ) (hψ : inDomainH ψ) :
    inDomainH (φ + ψ) := by
  rw [inDomainH_iff] at hφ hψ ⊢
  exact ⟨inDomainV_add hφ.1 hψ.1, inDomainU_add_of_inDomainV hφ.1 hψ.1 hφ.2 hψ.2⟩

/-- The domain $\mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U$ is closed under scalar
multiplication. -/
theorem inDomainH_smul (c : ℂ) {ψ : FockHilbert} (hψ : inDomainH ψ) :
    inDomainH (c • ψ) := by
  rw [inDomainH_iff] at hψ ⊢
  exact ⟨inDomainV_smul c hψ.1, inDomainU_smul c hψ.2⟩

/-- Finite sums of vectors in $\mathrm{Dom}(\hat H_\mathrm{I})$ stay in
$\mathrm{Dom}(\hat H_\mathrm{I})$. -/
theorem inDomainH_finset_sum {ι : Type*} (s : Finset ι) (f : ι → FockHilbert)
    (hf : ∀ i ∈ s, inDomainH (f i)) : inDomainH (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact inDomainH_add (hf a (Finset.mem_cons_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- The domain submodule $\mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U \subseteq \mathbf{H}$. -/
def domainSubmodule : Submodule ℂ FockHilbert where
  carrier := {ψ : FockHilbert | inDomainH ψ}
  zero_mem' := inDomainH_zero
  add_mem' hφ hψ := inDomainH_add hφ hψ
  smul_mem' c _ hψ := inDomainH_smul c hψ

@[simp]
theorem mem_domainSubmodule_iff (ψ : FockHilbert) :
    ψ ∈ domainSubmodule ↔ inDomainH ψ := by rfl

/-- Canonical `FockHilbert` vector $\ket{\hat A \psi}$ associated to any $\psi \in U$. -/
def aOpFockKet (ψ : FockHilbert) (hψ : inDomainU ψ) : FockHilbert :=
  ⟨fun n ↦ (((inDomainU_iff ψ).mp hψ).1 n).toLp (aOpFockFn ψ n),
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
      simpa [Lp.norm_toLp] using ((inDomainU_iff ψ).mp hψ).2)⟩

theorem aOpFockKet_apply (ψ : FockHilbert) (hψ : inDomainU ψ) (n : ℕ) :
    aOpFockKet ψ hψ n = (((inDomainU_iff ψ).mp hψ).1 n).toLp (aOpFockFn ψ n) := by rfl

theorem coeFn_aOpFockKet (ψ : FockHilbert) (hψ : inDomainU ψ) (n : ℕ) :
    (aOpFockKet ψ hψ n : ConfigSpace n → ℂ) =ᵐ[volume] aOpFockFn ψ n :=
  MemLp.coeFn_toLp (((inDomainU_iff ψ).mp hψ).1 n)

private theorem aOpFockKet_add_of_inDomainV {φ ψ : FockHilbert} (hφV : inDomainV φ)
    (hψV : inDomainV ψ) (hφU : inDomainU φ) (hψU : inDomainU ψ)
    (hsum : inDomainU (φ + ψ)) :
    aOpFockKet (φ + ψ) hsum = aOpFockKet φ hφU + aOpFockKet ψ hψU := by
  apply lp.ext; funext n; apply Lp.ext
  filter_upwards [coeFn_aOpFockKet (φ + ψ) hsum n,
    Lp.coeFn_add (aOpFockKet φ hφU n) (aOpFockKet ψ hψU n),
    coeFn_aOpFockKet φ hφU n, coeFn_aOpFockKet ψ hψU n,
    aOpFockFn_add_ae_of_inDomainV hφV hψV n] with x h0 h1 h2 h3 h4
  change (aOpFockKet (φ + ψ) hsum n : ConfigSpace n → ℂ) x =
    ((aOpFockKet φ hφU n + aOpFockKet ψ hψU n : SectorHilbert n) : ConfigSpace n → ℂ) x
  rw [h0, h1, Pi.add_apply, h2, h3, h4, Pi.add_apply]

private theorem aOpFockKet_smul (c : ℂ) {ψ : FockHilbert} (hψ : inDomainU ψ)
    (hsm : inDomainU (c • ψ)) :
    aOpFockKet (c • ψ) hsm = c • aOpFockKet ψ hψ := by
  apply lp.ext; funext n; apply Lp.ext
  filter_upwards [coeFn_aOpFockKet (c • ψ) hsm n,
    Lp.coeFn_smul c (aOpFockKet ψ hψ n),
    coeFn_aOpFockKet ψ hψ n, aOpFockFn_smul_ae c ψ n] with x h0 h1 h2 h3
  change (aOpFockKet (c • ψ) hsm n : ConfigSpace n → ℂ) x =
    ((c • aOpFockKet ψ hψ n : SectorHilbert n) : ConfigSpace n → ℂ) x
  rw [h0, h1, Pi.smul_apply, h2, h3, Pi.smul_apply]

/-- The unbounded Dirac interaction operator $\hat H_\mathrm{I} : \mathbf{H} \to_{\mathrm{dom}}
\mathbf{H}$ defined on $\mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U$ by
$\hat H_\mathrm{I} \ket{\psi} = \ket{\hat A \psi}$. -/
def diracInteractionOp : FockHilbert →ₗ.[ℂ] FockHilbert where
  domain := domainSubmodule
  toFun :=
    { toFun := fun ψ ↦ aOpFockKet ψ.1 ((inDomainH_iff ψ.1).mp ψ.2).2
      map_add' := fun φ ψ ↦
        aOpFockKet_add_of_inDomainV ((inDomainH_iff φ.1).mp φ.2).1
          ((inDomainH_iff ψ.1).mp ψ.2).1 ((inDomainH_iff φ.1).mp φ.2).2
          ((inDomainH_iff ψ.1).mp ψ.2).2 ((inDomainH_iff (φ + ψ).1).mp (φ + ψ).2).2
      map_smul' := fun c ψ ↦
        aOpFockKet_smul c ((inDomainH_iff ψ.1).mp ψ.2).2
          ((inDomainH_iff (c • ψ).1).mp (c • ψ).2).2 }

theorem diracInteractionOp_domain : diracInteractionOp.domain = domainSubmodule := by rfl

@[simp]
theorem mem_diracInteractionOp_domain_iff (ψ : FockHilbert) :
    ψ ∈ diracInteractionOp.domain ↔ inDomainH ψ := by rfl

theorem diracInteractionOp_apply (ψ : diracInteractionOp.domain) :
    diracInteractionOp ψ =
      aOpFockKet ψ.1
        ((inDomainH_iff ψ.1).mp ((mem_diracInteractionOp_domain_iff ψ.1).mp ψ.2)).2 := by
  rfl

theorem norm_diracInteractionOp_sq_eq (ψ : diracInteractionOp.domain) :
    ‖diracInteractionOp ψ‖ ^ 2 =
      ∑' n : ℕ, (eLpNorm (aOpFockFn ψ.1 n) 2 volume).toReal ^ 2 := by
  rw [diracInteractionOp_apply, fock_norm_sq_eq_tsum]
  congr 1; ext n
  rw [aOpFockKet_apply, Lp.norm_toLp]

/-! ### 2. Section 6: Density of $\mathrm{Dom}(\hat H_\mathrm{I})$ in $\mathbf{H}$ -/

private theorem lp_apply_finset_range_ketSector (φ : FockHilbert) (M k : ℕ) :
    (∑ n ∈ Finset.range M, ketSector n (φ n)) k = if k < M then φ k else 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, lp.coeFn_add, Pi.add_apply, ih]
    by_cases hk : k = M
    · subst hk; simp [ketSector_apply_self]
    · have hkM : (k < M + 1) ↔ (k < M) := by omega
      rw [ketSector_apply_of_ne _ hk, add_zero]
      by_cases hklt : k < M
      · have hklt' : k < M + 1 := hkM.mpr hklt
        simp [hklt, hklt']
      · have hklt' : ¬ (k < M + 1) := fun h ↦ hklt (hkM.mp h)
        simp [hklt, hklt']

private theorem tendsto_sum_range_ketSector (φ : FockHilbert) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, ketSector n (φ n)) atTop (𝓝 φ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_eq : ∀ M : ℕ, ‖(∑ n ∈ Finset.range M, ketSector n (φ n)) - φ‖ ^ 2 =
      (∑' n : ℕ, ‖φ n‖ ^ 2) - ∑ n ∈ Finset.range M, ‖φ n‖ ^ 2 := fun M ↦ by
    let g := (∑ n ∈ Finset.range M, ketSector n (φ n)) - φ
    have hg_lt : ∀ k : ℕ, k < M → g k = 0 := fun k hk ↦ by
      change (∑ n ∈ Finset.range M, ketSector n (φ n)) k - φ k = 0
      rw [lp_apply_finset_range_ketSector]; simp [hk]
    have hg_ge : ∀ k : ℕ, M ≤ k → g k = -φ k := fun k hk ↦ by
      change (∑ n ∈ Finset.range M, ketSector n (φ n)) k - φ k = -φ k
      rw [lp_apply_finset_range_ketSector]; simp [not_lt.mpr hk]
    have hsupp : Function.support (fun k : ℕ ↦ ‖g k‖ ^ 2) ⊆ Set.range (fun k : ℕ ↦ k + M) := by
      intro k hk
      by_contra hnot
      apply hk; dsimp only
      have hkM : k < M := by
        by_contra hge
        exact hnot ⟨k - M, Nat.sub_add_cancel (not_lt.mp hge)⟩
      rw [hg_lt k hkM, norm_zero, zero_pow two_ne_zero]
    rw [fock_norm_sq_eq_tsum]
    have hinj : Function.Injective (fun k : ℕ ↦ k + M) := fun a b h ↦ by dsimp at h; omega
    have hts : (∑' k : ℕ, ‖g k‖ ^ 2) = ∑' k : ℕ, ‖φ (k + M)‖ ^ 2 := by
      rw [← hinj.tsum_eq hsupp]
      refine tsum_congr fun k ↦ ?_
      rw [hg_ge (k + M) (Nat.le_add_left M k), norm_neg]
    rw [hts]
    have hadd := (summable_fock_norm_sq φ).sum_add_tsum_nat_add M
    linarith
  have hlim_sq : Tendsto (fun M : ℕ ↦ ‖(∑ n ∈ Finset.range M, ketSector n (φ n)) - φ‖ ^ 2)
      atTop (𝓝 0) := by
    have hsum := (summable_fock_norm_sq φ).hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun M : ℕ ↦ (∑' n : ℕ, ‖φ n‖ ^ 2) - ∑ n ∈ Finset.range M, ‖φ n‖ ^ 2)
        atTop (𝓝 ((∑' n : ℕ, ‖φ n‖ ^ 2) - ∑' n : ℕ, ‖φ n‖ ^ 2)) :=
      tendsto_const_nhds.sub hsum
    rw [sub_self] at hsub
    exact hsub.congr fun M ↦ (hsq_eq M).symm
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq
  rw [Real.sqrt_zero] at ht
  exact ht.congr fun M ↦ Real.sqrt_sq (norm_nonneg _)

private theorem exists_candidate_inDomainH_close (n : ℕ) (g : SectorHilbert n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : FockHilbert, inDomainH χ ∧ ‖χ - ketSector n g‖ < δ := by
  obtain ⟨f, R, hR, hf_smooth, hf_cs, hf_van, hf_lp, hfg⟩ :=
    exists_contDiff_hasCompactSupport_sectorHilbert_approx n g (half_pos hδ)
  let χn : SectorHilbert n := hf_lp.toLp f
  have hMinus : aMinusBaseMemLp n χn := by
    cases n with
    | zero => rw [aMinusBaseMemLp_zero]; trivial
    | succ m =>
      rw [aMinusBaseMemLp_succ]
      exact (memLp_aMinusSector_of_continuous_hasCompactSupport hf_smooth.continuous hf_cs).ae_eq
        (aMinusSector_congr_ae (MemLp.coeFn_toLp hf_lp).symm)
  have hlim := tendsto_mkCandidateChi_repairedSetD n χn
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨R₁, hR₁⟩ := hlim (δ / 2) (half_pos hδ)
  let R' : ℝ := max R₁ (Real.exp (Real.exp (n + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * n)))
  have hR'_ge₁ : R₁ ≤ R' := le_max_left _ _
  have hR'_ge₂ : Real.exp (Real.exp (n + 1 : ℝ) * (R ^ 2 + 1) ^ (2 * n)) ≤ R' :=
    le_max_right _ _
  have hPlus : MemLp ((repairedSetD n R' ×ˢ (Set.univ : Set Vec3)).indicator
      (aPlusSector n χn)) 2 volume := by
    have hae1 : (repairedSetD n R' ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector n χn) =ᵐ[volume]
        (repairedSetD n R' ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector n f) :=
      (aPlusSector_congr_ae (MemLp.coeFn_toLp hf_lp)).indicator
    have hae2 : (ballBox (n + 1) R' ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector n f) =ᵐ[volume]
        (ballBox (n + 1) R' ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector n χn) :=
      (aPlusSector_congr_ae (MemLp.coeFn_toLp hf_lp).symm).indicator
    have hpt := indicator_repairedSetD_aPlusSector_eq_ballBox hR hR'_ge₂ hf_van
    rw [← repairedSetD_def] at hpt
    have hae : (repairedSetD n R' ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector n χn) =ᵐ[volume]
        (ballBox (n + 1) R' ×ˢ (Set.univ : Set Vec3)).indicator (aPlusSector n χn) :=
      hae1.trans ((EventuallyEq.of_eq hpt).trans hae2)
    exact (memLp_indicator_ballBox_aPlusSector n R' χn).ae_eq hae.symm
  let χ := mkCandidateChi n (repairedSetD n R') (measurableSet_repairedSetD n R') χn
  refine ⟨χ, inDomainH_mkCandidateChi (measurableSet_repairedSetD n R')
    (setF_subset_repairedSetD n R') hMinus hPlus, ?_⟩
  have h1 : ‖χ - ketSector n χn‖ < δ / 2 := by simpa [dist_eq_norm] using hR₁ R' hR'_ge₁
  have h2 : ‖ketSector n χn - ketSector n g‖ < δ / 2 := by
    have hneg : -ketSector n g = ketSector n (-g) := by
      calc -ketSector n g = (-1 : ℂ) • ketSector n g := (neg_one_smul ℂ _).symm
        _ = ketSector n ((-1 : ℂ) • g) := (ketSector_smul n (-1) g).symm
        _ = ketSector n (-g) := by rw [neg_one_smul]
    rw [sub_eq_add_neg, hneg, ← ketSector_add, norm_ketSector, ← sub_eq_add_neg]
    exact hfg
  calc ‖χ - ketSector n g‖
      ≤ ‖χ - ketSector n χn‖ + ‖ketSector n χn - ketSector n g‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

/-- **Section 6 Density Theorem** (`main.tex` Section `\ref{sect_density}`):
$\mathrm{Dom}(\hat H_\mathrm{I})$ is dense in the Fock Hilbert space $\mathbf{H}$. -/
theorem dense_domain_diracInteractionOp :
    Dense (diracInteractionOp.domain : Set FockHilbert) := by
  rw [Metric.dense_iff]
  intro φ ε hε
  have hlim := Metric.tendsto_atTop.mp (tendsto_sum_range_ketSector φ) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := hlim
  have hM_dist : ‖(∑ n ∈ Finset.range M, ketSector n (φ n)) - φ‖ < ε / 2 := by
    simpa [dist_eq_norm] using hM M le_rfl
  let δ : ℝ := (ε / 2) / ((M + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := by positivity
  choose χ hχ_dom hχ_dist using fun n : ℕ ↦ exists_candidate_inDomainH_close n (φ n) hδ
  refine ⟨∑ n ∈ Finset.range M, χ n, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : ‖(∑ n ∈ Finset.range M, χ n) - ∑ n ∈ Finset.range M, ketSector n (φ n)‖ <
        ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ n ∈ Finset.range M, (χ n - ketSector n (φ n))‖
          ≤ ∑ n ∈ Finset.range M, ‖χ n - ketSector n (φ n)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range M, δ :=
            Finset.sum_le_sum fun n _ ↦ (hχ_dist n).le
        _ = (M : ℝ) * ((ε / 2) / ((M : ℝ) + 1)) := by
            simp [δ, Finset.sum_const, nsmul_eq_mul]
        _ < ε / 2 := by
            have hlt : (M : ℝ) < (M : ℝ) + 1 := lt_add_one _
            have h1 : (M : ℝ) / ((M : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr hlt
            calc (M : ℝ) * ((ε / 2) / ((M : ℝ) + 1))
                = (ε / 2) * ((M : ℝ) / ((M : ℝ) + 1)) := by ring
              _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left h1 (half_pos hε)
              _ = ε / 2 := mul_one _
    calc ‖(∑ n ∈ Finset.range M, χ n) - φ‖
        ≤ ‖(∑ n ∈ Finset.range M, χ n) - ∑ n ∈ Finset.range M, ketSector n (φ n)‖ +
            ‖(∑ n ∈ Finset.range M, ketSector n (φ n)) - φ‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff hM_dist
      _ = ε := add_halves ε
  · rw [SetLike.mem_coe, mem_diracInteractionOp_domain_iff]
    exact inDomainH_finset_sum _ _ fun n _ ↦ hχ_dom n

/-! ### 3. Section 7: Cutoff Boundary Vanishing and Uncutoff Symmetry of $\hat H_\mathrm{I}$ -/

private theorem lintegral_mul_projTComplSector_le {N N₀ : ℕ} (hN_ge : N₀ ≤ N + 1)
    {C₃ : ℝ} (hC₃ : 0 < C₃)
    (hlb : ∀ (M : ℕ), N₀ ≤ M → ∀ (g : SectorHilbert M),
      MemLp (indicatorT (M + 1) (aPlusSector M (projTComplSector M g))) 2 volume →
      ∀ i : Fin M → ℕ,
        2 * Real.pi * C₃ * Real.exp (pWeightNat M i) *
            ‖shellPiece M i (projTComplSector M g)‖ ^ 2 ≤
          (eLpNorm (indicatorT (M + 1)
            (aPlusSector M (projTComplSector M g))) 2 volume).toReal ^ 2)
    {φ : FockHilbert} (hφ : inDomainV φ) {u : ConfigSpace (N + 1) → ℂ}
    (hu_asm : AEStronglyMeasurable u volume) {c : ℝ} (hc : 0 ≤ c)
    (hu_shell : ∀ i : Fin (N + 1) → ℕ,
      (∫⁻ y : ConfigSpace (N + 1),
          ‖(shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)).indicator u y‖ₑ ^ 2) ≤
        ENNReal.ofReal (2 * Real.pi * ((N + 1 : ℕ) : ℝ) *
          (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1) * c ^ 2)) :
    (∫⁻ y : ConfigSpace (N + 1),
        ‖u y‖ₑ * ‖projTComplSector (N + 1) (φ (N + 1)) y‖ₑ) ≤
      ENNReal.ofReal (Real.sqrt (1 / C₃) * constC4 *
        (eLpNorm (vSectorFn φ (N + 1)) 2 volume).toReal * c) := by
  let T'φ := projTComplSector (N + 1) (φ (N + 1))
  have hm_sh : ∀ i : Fin (N + 1) → ℕ,
      MeasurableSet (shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)) := fun i ↦
    (measurableSet_shellBox (N + 1) i).prod MeasurableSet.univ
  have hdisj : Pairwise (fun i₁ i₂ : Fin (N + 1) → ℕ ↦
      Disjoint (shellBox (N + 1) i₁ ×ˢ (Set.univ : Set Vec3))
        (shellBox (N + 1) i₂ ×ˢ (Set.univ : Set Vec3))) :=
    fun _ _ h ↦ (disjoint_shellBox_of_ne h).set_prod_left _ _
  have huniv : (⋃ i : Fin (N + 1) → ℕ,
      shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)) = Set.univ := by
    ext y; simp only [mem_iUnion, mem_prod, mem_univ, and_true, iff_true]
    exact ⟨_, mem_shellBox_floor (N + 1) y.1⟩
  have hsplit : (∫⁻ y : ConfigSpace (N + 1), ‖u y‖ₑ * ‖T'φ y‖ₑ) =
      ∑' i : Fin (N + 1) → ℕ, ∫⁻ y in shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3),
        ‖u y‖ₑ * ‖T'φ y‖ₑ := by
    have hi := lintegral_iUnion (μ := (volume : Measure (ConfigSpace (N + 1)))) hm_sh hdisj
      (fun y : ConfigSpace (N + 1) ↦ ‖u y‖ₑ * ‖T'φ y‖ₑ)
    rwa [huniv, Measure.restrict_univ] at hi
  have hlp_T' : MemLp (indicatorT (N + 2) (aPlusSector (N + 1) T'φ)) 2 volume := by
    have hv := ((inDomainV_iff φ).mp hφ).1 (N + 1)
    rw [vSectorFn_eq_indicatorT_aPlusSector] at hv
    have hae1 : indicatorT (N + 2) (aPlusSector (N + 1) (φ (N + 1))) =ᵐ[volume]
        indicatorT (N + 2) (aPlusSector (N + 1) T'φ) := by
      have hc0 := (indicator_setF_aPlusSector_indicator_compl_eq (N + 1) (φ (N + 1))).symm
      simp only [← indicatorT_def, ← indicatorTCompl_def] at hc0
      have hae0 :
          indicatorT (N + 2) (aPlusSector (N + 1) (indicatorTCompl (N + 1) (φ (N + 1)))) =ᵐ[volume]
            indicatorT (N + 2) (aPlusSector (N + 1) T'φ) := by
        rw [indicatorT_def, indicatorT_def]
        exact (aPlusSector_congr_ae (coeFn_projTComplSector (N + 1) (φ (N + 1))).symm).indicator
      exact (EventuallyEq.of_eq hc0).trans hae0
    exact hv.ae_eq hae1
  have heLp_eq : (eLpNorm (indicatorT (N + 2) (aPlusSector (N + 1) T'φ)) 2 volume).toReal =
      (eLpNorm (vSectorFn φ (N + 1)) 2 volume).toReal := by
    have hae1 : indicatorT (N + 2) (aPlusSector (N + 1) T'φ) =ᵐ[volume]
        vSectorFn φ (N + 1) := by
      rw [vSectorFn_eq_indicatorT_aPlusSector]
      have hc0 := (indicator_setF_aPlusSector_indicator_compl_eq (N + 1) (φ (N + 1))).symm
      simp only [← indicatorT_def, ← indicatorTCompl_def] at hc0
      have hae0 : indicatorT (N + 2) (aPlusSector (N + 1) T'φ) =ᵐ[volume]
          indicatorT (N + 2) (aPlusSector (N + 1) (indicatorTCompl (N + 1) (φ (N + 1)))) := by
        rw [indicatorT_def, indicatorT_def]
        exact (aPlusSector_congr_ae (coeFn_projTComplSector (N + 1) (φ (N + 1)))).indicator
      exact hae0.trans (EventuallyEq.of_eq hc0.symm)
    rw [eLpNorm_congr_ae hae1]
  let Vφ : ℝ := (eLpNorm (vSectorFn φ (N + 1)) 2 volume).toReal
  have hVφ_nn : 0 ≤ Vφ := ENNReal.toReal_nonneg
  have hterm : ∀ i : Fin (N + 1) → ℕ,
      (∫⁻ y in shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3), ‖u y‖ₑ * ‖T'φ y‖ₑ) ≤
      ENNReal.ofReal (Real.sqrt (1 / C₃) * Vφ * c *
        (Real.sqrt (((N + 1 : ℕ) : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)) *
          Real.exp (-pWeightNat (N + 1) i / 2))) := fun i ↦ by
    let B_i := shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)
    have hBi : MeasurableSet B_i := hm_sh i
    let u_i : ConfigSpace (N + 1) → ℝ≥0∞ := fun y ↦ ‖B_i.indicator u y‖ₑ
    let v_i : ConfigSpace (N + 1) → ℝ≥0∞ := fun y ↦ ‖B_i.indicator T'φ y‖ₑ
    have hmu : AEMeasurable u_i volume := (hu_asm.indicator hBi).eNorm
    have hmv : AEMeasurable v_i volume := ((Lp.aestronglyMeasurable T'φ).indicator hBi).eNorm
    have hind_eq : (∫⁻ y in B_i, ‖u y‖ₑ * ‖T'φ y‖ₑ) =
        ∫⁻ y : ConfigSpace (N + 1), u_i y * v_i y := by
      rw [← lintegral_indicator hBi]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ B_i <;> simp [u_i, v_i, hy]
    have hv_eq : (∫⁻ y : ConfigSpace (N + 1), v_i y ^ 2) =
        ENNReal.ofReal (‖shellPiece (N + 1) i T'φ‖ ^ 2) := by
      rw [← lp_lintegral_ofReal_norm_sq (shellPiece (N + 1) i T'φ)]
      refine lintegral_congr_ae ?_
      filter_upwards [coeFn_shellPiece (N + 1) i T'φ] with y hy
      rw [hy]; dsimp only [v_i]; rw [enorm_sq_eq_ofReal_di]
    have hpiece_le : ‖shellPiece (N + 1) i T'φ‖ ^ 2 ≤
        (Vφ ^ 2 / (2 * Real.pi * C₃)) * Real.exp (-pWeightNat (N + 1) i) := by
      have hl := hlb (N + 1) hN_ge (φ (N + 1)) hlp_T' i
      rw [heLp_eq] at hl
      have hpos : 0 < 2 * Real.pi * C₃ := by positivity
      have hdiv : ‖shellPiece (N + 1) i T'φ‖ ^ 2 * Real.exp (pWeightNat (N + 1) i) ≤
          Vφ ^ 2 / (2 * Real.pi * C₃) := by
        rw [le_div_iff₀ hpos]
        exact hl.trans_eq' (by ring)
      have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-pWeightNat (N + 1) i)).le
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    have hsq : (∫⁻ y in B_i, ‖u y‖ₑ * ‖T'φ y‖ₑ) ^ 2 ≤
        ENNReal.ofReal (2 * Real.pi * ((N + 1 : ℕ) : ℝ) *
          (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1) * c ^ 2) *
        ENNReal.ofReal ((Vφ ^ 2 / (2 * Real.pi * C₃)) * Real.exp (-pWeightNat (N + 1) i)) := by
      rw [hind_eq]
      refine (lintegral_mul_sq_le_di hmu hmv).trans (mul_le_mul (hu_shell i) ?_ zero_le zero_le)
      rw [hv_eq]; exact ENNReal.ofReal_le_ofReal hpiece_le
    have hrp := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (by positivity),
      ← Real.sqrt_mul (by positivity)] at hrp
    refine hrp.trans (ENNReal.ofReal_le_ofReal ?_)
    have hprod_eq : (2 * Real.pi * ((N + 1 : ℕ) : ℝ) * (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1) *
        c ^ 2) * (Vφ ^ 2 / (2 * Real.pi * C₃) * Real.exp (-pWeightNat (N + 1) i)) =
        (Real.sqrt (1 / C₃) * Vφ * c * (Real.sqrt (((N + 1 : ℕ) : ℝ) *
          (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)) *
          Real.exp (-pWeightNat (N + 1) i / 2))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, Nat.cast_ofNat]
      have hexp : (2 : ℝ) * (-pWeightNat (N + 1) i / 2) = -pWeightNat (N + 1) i := by ring
      rw [hexp]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, hC₃.ne']
    rw [hprod_eq, Real.sqrt_sq (by positivity)]
  have hsumm := (summable_shell_sqrt_exp_neg_pWeightNat (N + 1)).mul_left
    (Real.sqrt (1 / C₃) * Vφ * c)
  rw [hsplit]
  refine (tsum_le_tsum hterm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_mul_left]
  calc Real.sqrt (1 / C₃) * Vφ * c *
        (∑' i : Fin (N + 1) → ℕ, Real.sqrt (((N + 1 : ℕ) : ℝ) *
          (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1)) * Real.exp (-pWeightNat (N + 1) i / 2))
      ≤ Real.sqrt (1 / C₃) * Vφ * c * constC4 :=
        mul_le_mul_of_nonneg_left (tsum_shell_sqrt_exp_neg_pWeightNat_le (Nat.succ_pos N))
          (by positivity)
    _ = Real.sqrt (1 / C₃) * constC4 * Vφ * c := by ring

/-- **Section 7 Cutoff Boundary Vanishing on $T^\complement$** (`main.tex` Eq. 1851):
for all $r, R \in \mathbb{R}$, $\phi \in \mathbf{H}$, and $\psi \in V$,
$\langle \hat A^{(r, R)+}_N \phi_N \mid \hat 1_{T^\complement} \psi_{N+1} \rangle \to 0$ as
$N \to \infty$. -/
theorem tendsto_inner_cutoffAPlusLp_projTComplSector_zero (r R : ℝ) (φ : FockHilbert)
    {ψ : FockHilbert} (hψ : inDomainV ψ) :
    Tendsto (fun N : ℕ ↦ inner ℂ (cutoffAPlusLp N r R (φ N))
      (projTComplSector (N + 1) (ψ (N + 1)))) atTop (𝓝 0) := by
  obtain ⟨N₀, _, C₃, hC₃, hlb⟩ := exists_shell_lower_bound
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖inner ℂ (cutoffAPlusLp N r R (φ N)) (projTComplSector (N + 1) (ψ (N + 1)))‖ ≤
        Real.sqrt (1 / C₃) * constC4 *
          (eLpNorm (vSectorFn ψ (N + 1)) 2 volume).toReal * ‖φ N‖ := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hN_ge : N₀ ≤ N + 1 := hN.trans (Nat.le_succ N)
    let cut := cutoffAPlusLp N r R (φ N)
    let T'ψ := projTComplSector (N + 1) (ψ (N + 1))
    have hu_shell : ∀ i : Fin (N + 1) → ℕ,
        (∫⁻ y : ConfigSpace (N + 1),
            ‖(shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)).indicator
              (cut : ConfigSpace (N + 1) → ℂ) y‖ₑ ^ 2) ≤
          ENNReal.ofReal (2 * Real.pi * ((N + 1 : ℕ) : ℝ) *
            (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1) * ‖φ N‖ ^ 2) := fun i ↦ by
      have hl : (∫⁻ y : ConfigSpace (N + 1),
          ‖(shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)).indicator
            (cut : ConfigSpace (N + 1) → ℂ) y‖ₑ ^ 2) =
          ∫⁻ y : ConfigSpace (N + 1), ENNReal.ofReal (‖shellPiece (N + 1) i cut y‖ ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [coeFn_shellPiece (N + 1) i cut] with y hy
        rw [hy, enorm_sq_eq_ofReal_di]
      rw [hl, lp_lintegral_ofReal_norm_sq]
      exact ENNReal.ofReal_le_ofReal (norm_shellPiece_cutoffAPlusLp_sq_le N r R i (φ N))
    have hlin := lintegral_mul_projTComplSector_le hN_ge hC₃ hlb hψ
      (Lp.aestronglyMeasurable cut) (norm_nonneg (φ N)) hu_shell
    have hint_norm : ‖inner ℂ cut T'ψ‖ ≤
        (∫⁻ y : ConfigSpace (N + 1), ‖cut y‖ₑ * ‖T'ψ y‖ₑ).toReal := by
      have hi : Integrable (fun y : ConfigSpace (N + 1) ↦
          starRingEnd ℂ (cut y) * T'ψ y) volume :=
        (L2.integrable_inner (𝕜 := ℂ) cut T'ψ).congr (Eventually.of_forall fun y ↦ by
          dsimp only; rw [RCLike.inner_apply, mul_comm])
      have hint_eq := integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hi.norm.aestronglyMeasurable
      rw [sector_inner_eq_integral]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      rw [hint_eq]
      refine congrArg ENNReal.toReal (lintegral_congr fun y ↦ ?_)
      rw [ofReal_norm, eNorm_mul]; congr 1; simp [eNorm_eq_nnNorm]
    have hreal : (∫⁻ y : ConfigSpace (N + 1), ‖cut y‖ₑ * ‖T'ψ y‖ₑ).toReal ≤
        Real.sqrt (1 / C₃) * constC4 *
          (eLpNorm (vSectorFn ψ (N + 1)) 2 volume).toReal * ‖φ N‖ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
      have hnn : 0 ≤ Real.sqrt (1 / C₃) * constC4 *
          (eLpNorm (vSectorFn ψ (N + 1)) 2 volume).toReal * ‖φ N‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) constC4_pos.le)
          ENNReal.toReal_nonneg) (norm_nonneg _)
      rwa [ENNReal.toReal_ofReal hnn] at h1
    exact hint_norm.trans hreal
  have hzero : Tendsto (fun N : ℕ ↦ Real.sqrt (1 / C₃) * constC4 *
      (eLpNorm (vSectorFn ψ (N + 1)) 2 volume).toReal * ‖φ N‖) atTop (𝓝 0) := by
    have h1 := (tendsto_vSectorFn_eLpNorm_zero hψ).comp (tendsto_add_atTop_nat 1)
    have h2 := tendsto_fock_sector_norm_zero φ
    simpa using ((tendsto_const_nhds.mul h1).mul h2)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

/-- **Section 7 Full Cutoff Boundary Vanishing** (`main.tex` line 1859):
for all $r, R \in \mathbb{R}$ and $\phi, \psi \in V$,
$\langle \hat A^{(r, R)+}_N \phi_N \mid \psi_{N+1} \rangle \to 0$ as $N \to \infty$. -/
theorem tendsto_inner_cutoffAPlusLp_zero (r R : ℝ) {φ ψ : FockHilbert}
    (hφ : inDomainV φ) (hψ : inDomainV ψ) :
    Tendsto (fun N : ℕ ↦ inner ℂ (cutoffAPlusLp N r R (φ N)) (ψ (N + 1))) atTop (𝓝 0) := by
  have hsplit : ∀ N : ℕ, inner ℂ (cutoffAPlusLp N r R (φ N)) (ψ (N + 1)) =
      inner ℂ (cutoffAPlusLp N r R (φ N)) (projTComplSector (N + 1) (ψ (N + 1))) +
        inner ℂ (cutoffAPlusLp N r R (φ N)) (projTSector (N + 1) (ψ (N + 1))) := fun N ↦ by
    conv_lhs => rw [← projTComplSector_add_projTSector (N + 1) (ψ (N + 1))]
    rw [inner_add_right]
  have hT' := tendsto_inner_cutoffAPlusLp_projTComplSector_zero r R φ hψ
  have hT : Tendsto (fun N : ℕ ↦
      inner ℂ (cutoffAPlusLp N r R (φ N)) (projTSector (N + 1) (ψ (N + 1)))) atTop (𝓝 0) := by
    have hzero : Tendsto (fun N : ℕ ↦
        (eLpNorm (vSectorFn φ N) 2 volume).toReal * ‖ψ (N + 1)‖) atTop (𝓝 0) := by
      simpa using (tendsto_vSectorFn_eLpNorm_zero hφ).mul
        ((tendsto_fock_sector_norm_zero ψ).comp (tendsto_add_atTop_nat 1))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun N ↦ ?_)
    let vN := (((inDomainV_iff φ).mp hφ).1 N).toLp (vSectorFn φ N)
    have hnorm_vN : ‖vN‖ = (eLpNorm (vSectorFn φ N) 2 volume).toReal :=
      norm_toLp_eq_toReal_eLpNorm _
    have hnorm_Tψ : ‖projTSector (N + 1) (ψ (N + 1))‖ ≤ ‖ψ (N + 1)‖ :=
      norm_projTSector_le (N + 1) (ψ (N + 1))
    have hin : ‖inner ℂ (cutoffAPlusLp N r R (φ N)) (projTSector (N + 1) (ψ (N + 1)))‖ ≤
        ‖vN‖ * ‖projTSector (N + 1) (ψ (N + 1))‖ := by
      rw [sector_inner_eq_integral]
      have hint : Integrable (fun y : ConfigSpace (N + 1) ↦
          starRingEnd ℂ (cutoffAPlusLp N r R (φ N) y) *
            projTSector (N + 1) (ψ (N + 1)) y) volume :=
        (L2.integrable_inner (𝕜 := ℂ) (cutoffAPlusLp N r R (φ N))
          (projTSector (N + 1) (ψ (N + 1)))).congr (Eventually.of_forall fun y ↦ by
            dsimp only; rw [RCLike.inner_apply, mul_comm])
      have hint_v : Integrable (fun y : ConfigSpace (N + 1) ↦
          starRingEnd ℂ (vN y) * projTSector (N + 1) (ψ (N + 1)) y) volume :=
        (L2.integrable_inner (𝕜 := ℂ) vN (projTSector (N + 1) (ψ (N + 1)))).congr
          (Eventually.of_forall fun y ↦ by dsimp only; rw [RCLike.inner_apply, mul_comm])
      have hae : (fun y : ConfigSpace (N + 1) ↦
          ‖starRingEnd ℂ (cutoffAPlusLp N r R (φ N) y) *
            projTSector (N + 1) (ψ (N + 1)) y‖) ≤ᵐ[volume]
          fun y ↦ ‖starRingEnd ℂ (vN y) * projTSector (N + 1) (ψ (N + 1)) y‖ := by
        filter_upwards [coeFn_cutoffAPlusLp N r R (φ N),
          coeFn_projTSector (N + 1) (ψ (N + 1)),
          MemLp.coeFn_toLp (((inDomainV_iff φ).mp hφ).1 N)] with y hcut hTψ hv
        rw [hcut, hTψ, hv, vSectorFn_eq_indicatorT_aPlusSector, indicatorT_apply,
          indicatorT_apply, cutoffAPlusFn_apply]
        by_cases hyF : y ∈ setF (N + 1) ×ˢ (Set.univ : Set Vec3)
        · rw [Set.indicator_of_mem hyF, Set.indicator_of_mem hyF, norm_mul, norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [Complex.norm_conj, Complex.norm_conj]
          exact norm_indicator_le_norm_self _ _
        · rw [Set.indicator_of_notMem hyF, mul_zero, norm_zero]; exact norm_nonneg _
      have h1 : ‖∫ y : ConfigSpace (N + 1), starRingEnd ℂ (cutoffAPlusLp N r R (φ N) y) *
          projTSector (N + 1) (ψ (N + 1)) y‖ ≤
          ∫ y : ConfigSpace (N + 1), ‖vN y‖ * ‖projTSector (N + 1) (ψ (N + 1)) y‖ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono_ae hint.norm hint_v.norm hae).trans_eq ?_
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [norm_mul, Complex.norm_conj]
      have h3 : ∫ y : ConfigSpace (N + 1), ‖vN y‖ * ‖projTSector (N + 1) (ψ (N + 1)) y‖ ≤
          ‖vN‖ * ‖projTSector (N + 1) (ψ (N + 1))‖ := by
        let Tψ := projTSector (N + 1) (ψ (N + 1))
        have hint_r : Integrable (fun y : ConfigSpace (N + 1) ↦ ‖vN y‖ * ‖Tψ y‖) volume :=
          hint_v.norm.congr (Eventually.of_forall fun y ↦ by
            dsimp only; rw [norm_mul, Complex.norm_conj])
        have hint_eq := integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun y ↦ mul_nonneg (norm_nonneg (vN y)) (norm_nonneg (Tψ y)))
          hint_r.aestronglyMeasurable
        have hle_lin : ∫ y : ConfigSpace (N + 1), ‖vN y‖ * ‖Tψ y‖ ≤
            (∫⁻ y : ConfigSpace (N + 1), ‖vN y‖ₑ * ‖Tψ y‖ₑ).toReal := by
          rw [hint_eq]
          refine le_of_eq (congrArg ENNReal.toReal (lintegral_congr fun y ↦ ?_))
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
        have hcs : (∫⁻ y : ConfigSpace (N + 1), ‖vN y‖ₑ * ‖Tψ y‖ₑ) ^ 2 ≤
            ENNReal.ofReal (‖vN‖ ^ 2) * ENNReal.ofReal (‖Tψ‖ ^ 2) := by
          refine (lintegral_mul_sq_le_di (Lp.aestronglyMeasurable vN).eNorm
            (Lp.aestronglyMeasurable Tψ).eNorm).trans_eq ?_
          have hv_sq : (∫⁻ y : ConfigSpace (N + 1), ‖vN y‖ₑ ^ 2) = ENNReal.ofReal (‖vN‖ ^ 2) := by
            rw [← lp_lintegral_ofReal_norm_sq vN]
            exact lintegral_congr fun y ↦ enorm_sq_eq_ofReal_di _
          have ht_sq : (∫⁻ y : ConfigSpace (N + 1), ‖Tψ y‖ₑ ^ 2) = ENNReal.ofReal (‖Tψ‖ ^ 2) := by
            rw [← lp_lintegral_ofReal_norm_sq Tψ]
            exact lintegral_congr fun y ↦ enorm_sq_eq_ofReal_di _
          rw [hv_sq, ht_sq]
        have hrp := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
          mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _)] at hrp
        have hreal : (∫⁻ y : ConfigSpace (N + 1), ‖vN y‖ₑ * ‖Tψ y‖ₑ).toReal ≤ ‖vN‖ * ‖Tψ‖ := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrp
          rwa [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
        exact hle_lin.trans hreal
      exact h1.trans h3
    refine hin.trans ?_
    rw [hnorm_vN]
    exact mul_le_mul_of_nonneg_left hnorm_Tψ ENNReal.toReal_nonneg
  have hadd := hT'.add hT
  rw [add_zero] at hadd
  exact hadd.congr fun N ↦ (hsplit N).symm

private theorem tendsto_integral_conj_mul_aPlusSector_zero {φ ψ : FockHilbert}
    (hφ : inDomainV φ) (hψ : inDomainV ψ) :
    Tendsto (fun N : ℕ ↦
      ∫ y : ConfigSpace (N + 1), starRingEnd ℂ (φ (N + 1) y) * aPlusSector N (ψ N) y)
      atTop (𝓝 0) := by
  obtain ⟨N₀, _, C₃, hC₃, hlb⟩ := exists_shell_lower_bound
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖∫ y : ConfigSpace (N + 1), starRingEnd ℂ (φ (N + 1) y) * aPlusSector N (ψ N) y‖ ≤
        ‖φ (N + 1)‖ * (eLpNorm (vSectorFn ψ N) 2 volume).toReal +
          Real.sqrt (1 / C₃) * constC4 *
            (eLpNorm (vSectorFn φ (N + 1)) 2 volume).toReal * ‖ψ N‖ := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hN_ge : N₀ ≤ N + 1 := hN.trans (Nat.le_succ N)
    let T : Set (ConfigSpace (N + 1)) := setF (N + 1) ×ˢ (Set.univ : Set Vec3)
    have hT : MeasurableSet T := (MeasurableSet.setF (N + 1)).prod MeasurableSet.univ
    have hint := integrable_conj_mul_aPlusSector_of_inDomainV hφ hψ N
    rw [← integral_add_compl hT hint]
    have hT_bd : ‖∫ y in T, starRingEnd ℂ (φ (N + 1) y) * aPlusSector N (ψ N) y‖ ≤
        ‖φ (N + 1)‖ * (eLpNorm (vSectorFn ψ N) 2 volume).toReal := by
      have h_le_lin : ‖∫ y in T, starRingEnd ℂ (φ (N + 1) y) * aPlusSector N (ψ N) y‖ ≤
          (∫⁻ y in T, ‖φ (N + 1) y‖ₑ * ‖aPlusSector N (ψ N) y‖ₑ).toReal := by
        have hint_eq := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict T)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint.norm.integrableOn (s := T)).aestronglyMeasurable
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        rw [hint_eq]
        refine congrArg ENNReal.toReal (lintegral_congr fun y ↦ ?_)
        rw [ofReal_norm, eNorm_mul]; congr 1; simp [eNorm_eq_nnNorm]
      have hcs : (∫⁻ y in T, ‖φ (N + 1) y‖ₑ * ‖aPlusSector N (ψ N) y‖ₑ) ^ 2 ≤
          ENNReal.ofReal (‖φ (N + 1)‖ ^ 2) *
            ENNReal.ofReal ((eLpNorm (vSectorFn ψ N) 2 volume).toReal ^ 2) := by
        let u := fun y : ConfigSpace (N + 1) ↦ ‖φ (N + 1) y‖ₑ
        let v := fun y : ConfigSpace (N + 1) ↦ ‖vSectorFn ψ N y‖ₑ
        have hmu : AEMeasurable u volume := (Lp.aestronglyMeasurable (φ (N + 1))).eNorm
        have hmv : AEMeasurable v volume :=
          (((inDomainV_iff ψ).mp hψ).1 N).aestronglyMeasurable.eNorm
        have hind_eq : (∫⁻ y in T, ‖φ (N + 1) y‖ₑ * ‖aPlusSector N (ψ N) y‖ₑ) ≤
            ∫⁻ y : ConfigSpace (N + 1), u y * v y := by
          rw [← lintegral_indicator hT]
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ T
          · dsimp only [u, v, T] at hy ⊢
            rw [Set.indicator_of_mem hy, vSectorFn_eq_indicatorT_aPlusSector, indicatorT_apply,
              Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy]; exact zero_le
        have hu_sq : (∫⁻ y : ConfigSpace (N + 1), u y ^ 2) = ENNReal.ofReal (‖φ (N + 1)‖ ^ 2) := by
          rw [← lp_lintegral_ofReal_norm_sq (φ (N + 1))]
          exact lintegral_congr fun y ↦ enorm_sq_eq_ofReal_di _
        have hv_sq : (∫⁻ y : ConfigSpace (N + 1), v y ^ 2) =
            ENNReal.ofReal ((eLpNorm (vSectorFn ψ N) 2 volume).toReal ^ 2) := by
          have hv_lp := ((inDomainV_iff ψ).mp hψ).1 N
          calc (∫⁻ y : ConfigSpace (N + 1), v y ^ 2)
              = ∫⁻ y, ENNReal.ofReal (‖vSectorFn ψ N y‖ ^ 2) :=
                lintegral_congr fun y ↦ enorm_sq_eq_ofReal_di _
            _ = eLpNorm (vSectorFn ψ N) 2 volume ^ 2 :=
                lintegral_ofReal_norm_sq_eq_eLpNorm_sq hv_lp.aestronglyMeasurable
            _ = ENNReal.ofReal ((eLpNorm (vSectorFn ψ N) 2 volume).toReal ^ 2) := by
                rw [← ENNReal.toReal_pow,
                  ENNReal.ofReal_toReal (ENNReal.pow_ne_top hv_lp.eLpNorm_lt_top.ne)]
        refine (pow_le_pow_left' hind_eq 2).trans ((lintegral_mul_sq_le_di hmu hmv).trans ?_)
        rw [hu_sq, hv_sq]
      have hrp := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
        mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (norm_nonneg _)] at hrp
      have hreal : (∫⁻ y in T, ‖φ (N + 1) y‖ₑ * ‖aPlusSector N (ψ N) y‖ₑ).toReal ≤
          ‖φ (N + 1)‖ * (eLpNorm (vSectorFn ψ N) 2 volume).toReal := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrp
        rwa [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)] at h1
      exact h_le_lin.trans hreal
    have hTc_bd : ‖∫ y in Tᶜ, starRingEnd ℂ (φ (N + 1) y) * aPlusSector N (ψ N) y‖ ≤
        Real.sqrt (1 / C₃) * constC4 *
          (eLpNorm (vSectorFn φ (N + 1)) 2 volume).toReal * ‖ψ N‖ := by
      let T'φ := projTComplSector (N + 1) (φ (N + 1))
      have hae_T' : (T'φ : ConfigSpace (N + 1) → ℂ) =ᵐ[volume] Tᶜ.indicator (φ (N + 1)) := by
        filter_upwards [coeFn_projTComplSector (N + 1) (φ (N + 1))] with y hy
        rw [hy, indicatorTCompl_apply]
        have hset : (setF (N + 1))ᶜ ×ˢ (Set.univ : Set Vec3) = Tᶜ := by
          ext ⟨k, p⟩; simp [T]
        rw [hset]
      have hu_shell : ∀ i : Fin (N + 1) → ℕ,
          (∫⁻ y : ConfigSpace (N + 1),
              ‖(shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)).indicator
                (aPlusSector N (ψ N)) y‖ₑ ^ 2) ≤
            ENNReal.ofReal (2 * Real.pi * ((N + 1 : ℕ) : ℝ) *
              (2 * ((Finset.univ.sup i : ℕ) : ℝ) + 1) * ‖ψ N‖ ^ 2) := fun i ↦ by
        have hm := memLp_shellBox_aPlusSector N i (ψ N)
        have hl : (∫⁻ y : ConfigSpace (N + 1),
            ‖(shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)).indicator
              (aPlusSector N (ψ N)) y‖ₑ ^ 2) =
            ENNReal.ofReal ((eLpNorm ((shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)).indicator
              (aPlusSector N (ψ N))) 2 volume).toReal ^ 2) := by
          calc (∫⁻ y : ConfigSpace (N + 1),
                ‖(shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)).indicator
                  (aPlusSector N (ψ N)) y‖ₑ ^ 2)
              = ∫⁻ y, ENNReal.ofReal (‖(shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)).indicator
                  (aPlusSector N (ψ N)) y‖ ^ 2) := lintegral_congr fun y ↦ enorm_sq_eq_ofReal_di _
            _ = eLpNorm ((shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)).indicator
                  (aPlusSector N (ψ N))) 2 volume ^ 2 :=
                lintegral_ofReal_norm_sq_eq_eLpNorm_sq hm.1.aestronglyMeasurable
            _ = ENNReal.ofReal ((eLpNorm ((shellBox (N + 1) i ×ˢ (Set.univ : Set Vec3)).indicator
                  (aPlusSector N (ψ N))) 2 volume).toReal ^ 2) := by
                rw [← ENNReal.toReal_pow,
                  ENNReal.ofReal_toReal (ENNReal.pow_ne_top hm.1.eLpNorm_lt_top.ne)]
        rw [hl]
        exact ENNReal.ofReal_le_ofReal hm.2
      have hlin := lintegral_mul_projTComplSector_le hN_ge hC₃ hlb hφ
        (AEStronglyMeasurable.aPlusSector (Lp.aestronglyMeasurable (ψ N)))
        (norm_nonneg (ψ N)) hu_shell
      have htop : (∫⁻ y : ConfigSpace (N + 1), ‖aPlusSector N (ψ N) y‖ₑ * ‖T'φ y‖ₑ) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin
      have h_le_lin : ‖∫ y in Tᶜ, starRingEnd ℂ (φ (N + 1) y) * aPlusSector N (ψ N) y‖ ≤
          (∫⁻ y : ConfigSpace (N + 1), ‖aPlusSector N (ψ N) y‖ₑ * ‖T'φ y‖ₑ).toReal := by
        have hint_eq := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict Tᶜ)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint.norm.integrableOn (s := Tᶜ)).aestronglyMeasurable
        have hind_le : (∫⁻ y in Tᶜ, ‖starRingEnd ℂ (φ (N + 1) y) * aPlusSector N (ψ N) y‖ₑ) ≤
            ∫⁻ y : ConfigSpace (N + 1), ‖aPlusSector N (ψ N) y‖ₑ * ‖T'φ y‖ₑ := by
          rw [← lintegral_indicator hT.compl]
          refine lintegral_mono_ae ?_
          filter_upwards [hae_T'] with y hy
          by_cases hyT : y ∈ Tᶜ
          · rw [Set.indicator_of_mem hyT, eNorm_mul, mul_comm, hy, Set.indicator_of_mem hyT]
            simp [eNorm_eq_nnNorm]
          · rw [Set.indicator_of_notMem hyT]; exact zero_le
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [hint_eq]
        have heq_in : (∫⁻ y in Tᶜ, ENNReal.ofReal ‖starRingEnd ℂ (φ (N + 1) y) *
            aPlusSector N (ψ N) y‖) =
            ∫⁻ y in Tᶜ, ‖starRingEnd ℂ (φ (N + 1) y) * aPlusSector N (ψ N) y‖ₑ :=
          lintegral_congr fun y ↦ ofReal_norm _
        rw [heq_in]
        exact ENNReal.toReal_mono htop hind_le
      have hreal : (∫⁻ y : ConfigSpace (N + 1),
          ‖aPlusSector N (ψ N) y‖ₑ * ‖T'φ y‖ₑ).toReal ≤
          Real.sqrt (1 / C₃) * constC4 *
            (eLpNorm (vSectorFn φ (N + 1)) 2 volume).toReal * ‖ψ N‖ := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
        have hnn : 0 ≤ Real.sqrt (1 / C₃) * constC4 *
            (eLpNorm (vSectorFn φ (N + 1)) 2 volume).toReal * ‖ψ N‖ :=
          mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) constC4_pos.le)
            ENNReal.toReal_nonneg) (norm_nonneg _)
        rwa [ENNReal.toReal_ofReal hnn] at h1
      exact h_le_lin.trans hreal
    exact (norm_add_le _ _).trans (add_le_add hT_bd hTc_bd)
  have hzero : Tendsto (fun N : ℕ ↦ ‖φ (N + 1)‖ * (eLpNorm (vSectorFn ψ N) 2 volume).toReal +
      Real.sqrt (1 / C₃) * constC4 * (eLpNorm (vSectorFn φ (N + 1)) 2 volume).toReal * ‖ψ N‖)
      atTop (𝓝 0) := by
    have h1 := ((tendsto_fock_sector_norm_zero φ).comp (tendsto_add_atTop_nat 1)).mul
      (tendsto_vSectorFn_eLpNorm_zero hψ)
    have h2 := ((tendsto_const_nhds (x := Real.sqrt (1 / C₃) * constC4)).mul
      ((tendsto_vSectorFn_eLpNorm_zero hφ).comp (tendsto_add_atTop_nat 1))).mul
      (tendsto_fock_sector_norm_zero ψ)
    simpa using h1.add h2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound

/-- **Section 7 Symmetry Theorem** (`main.tex` Section `\ref{sect_sym}`):
$\hat H_\mathrm{I}$ is symmetric on its domain, i.e.,
$\langle \hat H_\mathrm{I} \phi \mid \psi \rangle =
\langle \phi \mid \hat H_\mathrm{I} \psi \rangle$
for all $\phi, \psi \in \mathrm{Dom}(\hat H_\mathrm{I})$. -/
theorem isFormalAdjoint_diracInteractionOp :
    diracInteractionOp.IsFormalAdjoint diracInteractionOp := by
  intro φ ψ
  rcases φ with ⟨φ, hφ⟩; rcases ψ with ⟨ψ, hψ⟩
  rw [mem_diracInteractionOp_domain_iff] at hφ hψ
  rcases (inDomainH_iff φ).mp hφ with ⟨hφV, hφU⟩
  rcases (inDomainH_iff ψ).mp hψ with ⟨hψV, hψU⟩
  change inner ℂ (aOpFockKet φ hφU) ψ = inner ℂ φ (aOpFockKet ψ hψU)
  let L : ℕ → ℂ := fun N ↦ ∑ n ∈ Finset.range (N + 1), inner ℂ (aOpFockKet φ hφU n) (ψ n)
  let R : ℕ → ℂ := fun N ↦ ∑ n ∈ Finset.range (N + 1), inner ℂ (φ n) (aOpFockKet ψ hψU n)
  have hL0 : inner ℂ (aOpFockKet φ hφU 0) (ψ 0) =
      ∫ x : ConfigSpace 0, starRingEnd ℂ (aMinusSector 0 (φ 1) x) * ψ 0 x := by
    rw [sector_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_aOpFockKet φ hφU 0] with x hx
    rw [hx, aOpFockFn_apply, aOpSector_zero]
  have hR0 : inner ℂ (φ 0) (aOpFockKet ψ hψU 0) =
      ∫ x : ConfigSpace 0, starRingEnd ℂ (φ 0 x) * aMinusSector 0 (ψ 1) x := by
    rw [sector_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_aOpFockKet ψ hψU 0] with x hx
    rw [hx, aOpFockFn_apply, aOpSector_zero]
  have hLs : ∀ m : ℕ, inner ℂ (aOpFockKet φ hφU (m + 1)) (ψ (m + 1)) =
      (∫ y : ConfigSpace (m + 1), starRingEnd ℂ (aPlusSector m (φ m) y) * ψ (m + 1) y) +
      (∫ y : ConfigSpace (m + 1),
        starRingEnd ℂ (aMinusSector (m + 1) (φ (m + 2)) y) * ψ (m + 1) y) := fun m ↦ by
    rw [sector_inner_eq_integral]
    have hae : (fun y : ConfigSpace (m + 1) ↦
          starRingEnd ℂ (aOpFockKet φ hφU (m + 1) y) * ψ (m + 1) y) =ᵐ[volume]
        fun y ↦ starRingEnd ℂ (aPlusSector m (φ m) y) * ψ (m + 1) y +
          starRingEnd ℂ (aMinusSector (m + 1) (φ (m + 2)) y) * ψ (m + 1) y := by
      filter_upwards [coeFn_aOpFockKet φ hφU (m + 1)] with y hy
      rw [hy, aOpFockFn_apply, aOpSector_succ, map_add, add_mul]
    rw [integral_congr_ae hae, integral_add
      (integrable_conj_aPlusSector_mul_of_inDomainV hφV hψV m)
      (integrable_conj_aMinusSector_mul_of_inDomainV hφV hψV (m + 1))]
  have hRs : ∀ m : ℕ, inner ℂ (φ (m + 1)) (aOpFockKet ψ hψU (m + 1)) =
      (∫ y : ConfigSpace (m + 1), starRingEnd ℂ (φ (m + 1) y) * aPlusSector m (ψ m) y) +
      (∫ y : ConfigSpace (m + 1),
        starRingEnd ℂ (φ (m + 1) y) * aMinusSector (m + 1) (ψ (m + 2)) y) := fun m ↦ by
    rw [sector_inner_eq_integral]
    have hae : (fun y : ConfigSpace (m + 1) ↦
          starRingEnd ℂ (φ (m + 1) y) * aOpFockKet ψ hψU (m + 1) y) =ᵐ[volume]
        fun y ↦ starRingEnd ℂ (φ (m + 1) y) * aPlusSector m (ψ m) y +
          starRingEnd ℂ (φ (m + 1) y) * aMinusSector (m + 1) (ψ (m + 2)) y := by
      filter_upwards [coeFn_aOpFockKet ψ hψU (m + 1)] with y hy
      rw [hy, aOpFockFn_apply, aOpSector_succ, mul_add]
    rw [integral_congr_ae hae, integral_add
      (integrable_conj_mul_aPlusSector_of_inDomainV hφV hψV m)
      (integrable_conj_mul_aMinusSector_of_inDomainV hφV hψV (m + 1))]
  have htele : ∀ N : ℕ, L N - R N =
      (∫ y : ConfigSpace (N + 1), starRingEnd ℂ (φ (N + 1) y) * aPlusSector N (ψ N) y) -
        (∫ y : ConfigSpace (N + 1), starRingEnd ℂ (aPlusSector N (φ N) y) * ψ (N + 1) y) := by
    intro N
    induction N with
    | zero =>
      dsimp only [L, R]
      rw [Finset.sum_range_one, Finset.sum_range_one, hL0, hR0,
        ← integral_conj_mul_aPlusSector_eq_aMinusSector_mul hφV hψV 0,
        ← integral_conj_aPlusSector_mul_eq_mul_aMinusSector hφV hψV 0]
    | succ N ih =>
      have hLs_N := hLs N; have hRs_N := hRs N
      have hnext1 := integral_conj_mul_aPlusSector_eq_aMinusSector_mul hφV hψV (N + 1)
      have hnext2 := integral_conj_aPlusSector_mul_eq_mul_aMinusSector hφV hψV (N + 1)
      dsimp only [L, R] at ih ⊢
      rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1), hLs_N, hRs_N]
      linear_combination ih - hnext1 + hnext2
  have hlim_L : Tendsto L atTop (𝓝 (inner ℂ (aOpFockKet φ hφU) ψ)) := by
    rw [fock_inner_eq_tsum]
    exact ((lp.summable_inner (aOpFockKet φ hφU) ψ).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hlim_R : Tendsto R atTop (𝓝 (inner ℂ φ (aOpFockKet ψ hψU))) := by
    rw [fock_inner_eq_tsum]
    exact ((lp.summable_inner φ (aOpFockKet ψ hψU)).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hlim_b1 := tendsto_integral_conj_mul_aPlusSector_zero hφV hψV
  have hlim_b2 : Tendsto (fun N : ℕ ↦
      ∫ y : ConfigSpace (N + 1), starRingEnd ℂ (aPlusSector N (φ N) y) * ψ (N + 1) y)
      atTop (𝓝 0) := by
    have hc := (continuous_star.continuousAt.tendsto.comp
      (tendsto_integral_conj_mul_aPlusSector_zero hψV hφV))
    simp only [star_zero] at hc
    refine hc.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    change starRingEnd ℂ _ = _
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change starRingEnd ℂ (starRingEnd ℂ (ψ (N + 1) y) * aPlusSector N (φ N) y) = _
    simp [mul_comm]
  have hdiff_sub : Tendsto (fun N ↦
      (∫ y : ConfigSpace (N + 1), starRingEnd ℂ (φ (N + 1) y) * aPlusSector N (ψ N) y) -
        (∫ y : ConfigSpace (N + 1), starRingEnd ℂ (aPlusSector N (φ N) y) * ψ (N + 1) y))
      atTop (𝓝 0) := by
    simpa only [sub_zero] using hlim_b1.sub hlim_b2
  have hdiff_lim : Tendsto (fun N ↦ L N - R N) atTop (𝓝 0) :=
    hdiff_sub.congr fun N ↦ (htele N).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique (hlim_L.sub hlim_R) hdiff_lim)

end Papers.arxiv_2311_12870
end
end
