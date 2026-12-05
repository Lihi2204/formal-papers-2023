module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: María del Pilar Romero de la Rosa,
"On lacunary statistical convergence and lacunary strong Cesàro convergence by moduli",
arXiv:2302.10218 (v1), https://arxiv.org/abs/2302.10218v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_10218.Defs

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Lacunary $f$-Strong Cesàro vs. Lacunary $f$-Statistical Convergence and Uniform Integrability

This module formalizes Section 4 of María del Pilar Romero de la Rosa, *"On lacunary statistical
convergence and lacunary strong Cesàro convergence by moduli"* (`arXiv:2302.10218v1`), establishing
Connor–Khan–Orhan-type relationships between the lacunary $f$-strong Cesàro sequence space
$N_\theta^f(X)$ and the lacunary $f$-statistical sequence space $S_\theta^f(X)$.

Specifically, for a lacunary index sequence $\theta = (k_r)_{r \ge 0}$ with step lengths
$h_r = k_{r+1} - k_r$ and blocks $I_r = (k_r, k_{r+1}] \cap \mathbb{N}$ together with a
Nakano–Maddox modulus function $f : \mathbb{R} \to \mathbb{R}$, we prove:
- the unconditional inclusion $N_\theta^f(X) \subseteq S_\theta^f(X)$ via the reciprocal-threshold
  criterion and discrete Markov-modulus inequality;
- lacunary uniform integrability $I_\theta(X)$
  (`Papers.arxiv_2302_10218.lacunaryUniformIntegrableSpace`), valued in
  $\mathbb{R}_{\ge 0}^\infty$ to guard against totalized real suprema, together with containment of
  norm-bounded sequences $\ell_\infty(X) \subseteq I_\theta(X)$, translation invariance
  $x \mapsto x - L$, and the step-normalized Khan–Orhan counterpart
  (`Papers.arxiv_2302_10218.lacunaryMeanUniformIntegrableSpace`);
- the Connor–Khan–Orhan characterization of $\theta$-compatibility: in any nontrivial real normed
  space $X$, $S_\theta^f(X) \cap I_\theta(X) \subseteq N_\theta^f(X)$ (and likewise for the
  step-normalized uniform integrability space) holds if and only if $f$ is $\theta$-compatible.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2302_10218`:

* **Inclusion $N_\theta^f(X) \subseteq S_\theta^f(X)$**:
  `tendstoLacunaryModulusStat_iff_nat_inv`, `lacunaryCardFilter_le_mul_map_sum`,
  `TendstoLacunaryModulusCesaro.tendstoLacunaryModulusStat`,
  `lacunaryModulusCesaroSpace_subset_lacunaryModulusStatSpace`.
* **Lacunary uniform integrability $I_\theta(X)$ and step-normalized counterpart**:
  `lacunaryTailSup`, `IsLacunaryUniformlyIntegrable`, `isLacunaryUniformlyIntegrable_iff`,
  `lacunaryUniformIntegrableSpace`, `IsLacunaryUniformlyIntegrable.of_bddAbove_norm`,
  `bddAbove_subset_lacunaryUniformIntegrableSpace`, `IsLacunaryUniformlyIntegrable.sub_const`,
  `lacunaryMeanTailSup`, `IsLacunaryMeanUniformlyIntegrable`,
  `isLacunaryMeanUniformlyIntegrable_iff`, `lacunaryMeanUniformIntegrableSpace`,
  `IsLacunaryUniformlyIntegrable.isLacunaryMeanUniformlyIntegrable`,
  `lacunaryUniformIntegrableSpace_subset_meanUniformIntegrableSpace`,
  `IsLacunaryMeanUniformlyIntegrable.sub_const`,
  `IsLacunaryMeanUniformlyIntegrable.of_bddAbove_norm`,
  `bddAbove_subset_lacunaryMeanUniformIntegrableSpace`.
* **Connor–Khan–Orhan characterization of $\theta$-compatibility**:
  `TendstoLacunaryModulusStat.tendstoLacunaryModulusCesaro_of_meanUniformlyIntegrable`,
  `TendstoLacunaryModulusStat.tendstoLacunaryModulusCesaro_of_uniformlyIntegrable`,
  `lacunaryModulusStatSpace_inter_meanUniformIntegrable_subset`,
  `lacunaryModulusStatSpace_inter_uniformIntegrable_subset`,
  `isThetaCompatibleModulus_of_lacunaryModulusStatSpace_inter_subset`,
  `isThetaCompatibleModulus_of_lacunaryModulusStatSpace_inter_mean_subset`,
  `lacunaryModulusStatSpace_inter_uniformIntegrable_subset_iff`,
  `lacunaryModulusStatSpace_inter_meanUniformIntegrable_subset_iff`.
* **Benchmark non-integrability and non-inclusion witnesses**:
  `not_isLacunaryMeanUniformlyIntegrable_natCast`, `not_isLacunaryUniformlyIntegrable_natCast`,
  `not_lacunaryModulusStatSpace_log_add_one_inter_subset`,
  `exists_nonconvergent_mem_lacunaryModulusStatSpace_inter_ui_real`.

## Source correspondence

* `main.tex` (`arXiv:2302.10218v1`, Section 4 `\label{cuatro}`):
  - Theorem 4.1 (`main.tex` lines 332–369), Eq. `\label{ecuacion1}` (line 338), and
    Eq. `\label{des}` (line 353):
    `tendstoLacunaryModulusStat_iff_nat_inv`,
    `lacunaryCardFilter_le_mul_map_sum`,
    `TendstoLacunaryModulusCesaro.tendstoLacunaryModulusStat`,
    `lacunaryModulusCesaroSpace_subset_lacunaryModulusStatSpace`.
  - Definition 4.2 and boundedness / translation-invariance remarks (`main.tex` lines 378–385),
    together with the step-normalized tail condition Eq. `\label{desigualdad2}` (line 404):
    `lacunaryTailSup`, `antitone_lacunaryTailSup`, `IsLacunaryUniformlyIntegrable`,
    `isLacunaryUniformlyIntegrable_iff`, `lacunaryUniformIntegrableSpace`,
    `IsLacunaryUniformlyIntegrable.of_bddAbove_norm`,
    `bddAbove_subset_lacunaryUniformIntegrableSpace`,
    `IsLacunaryUniformlyIntegrable.sub_const`,
    `lacunaryMeanTailSup`, `antitone_lacunaryMeanTailSup`,
    `IsLacunaryMeanUniformlyIntegrable`, `isLacunaryMeanUniformlyIntegrable_iff`,
    `lacunaryMeanUniformIntegrableSpace`,
    `IsLacunaryUniformlyIntegrable.isLacunaryMeanUniformlyIntegrable`,
    `lacunaryUniformIntegrableSpace_subset_meanUniformIntegrableSpace`,
    `IsLacunaryMeanUniformlyIntegrable.sub_const`,
    `IsLacunaryMeanUniformlyIntegrable.of_bddAbove_norm`,
    `bddAbove_subset_lacunaryMeanUniformIntegrableSpace`,
    `not_isLacunaryMeanUniformlyIntegrable_natCast`,
    `not_isLacunaryUniformlyIntegrable_natCast`.
  - Theorem 4.3 (`\label{th3}`, `main.tex` lines 387–461):
    `TendstoLacunaryModulusStat.tendstoLacunaryModulusCesaro_of_meanUniformlyIntegrable`,
    `TendstoLacunaryModulusStat.tendstoLacunaryModulusCesaro_of_uniformlyIntegrable`,
    `lacunaryModulusStatSpace_inter_meanUniformIntegrable_subset`,
    `lacunaryModulusStatSpace_inter_uniformIntegrable_subset`,
    `isThetaCompatibleModulus_of_lacunaryModulusStatSpace_inter_subset`,
    `isThetaCompatibleModulus_of_lacunaryModulusStatSpace_inter_mean_subset`,
    `lacunaryModulusStatSpace_inter_uniformIntegrable_subset_iff`,
    `lacunaryModulusStatSpace_inter_meanUniformIntegrable_subset_iff`,
    `not_lacunaryModulusStatSpace_log_add_one_inter_subset`,
    `exists_nonconvergent_mem_lacunaryModulusStatSpace_inter_ui_real`.
-/

public section

open Filter Finset Set PaperLib.SequenceSpace
open scoped Topology ENNReal

namespace Papers.arxiv_2302_10218

/-! ### Inclusion $N_\theta^f(X) \subseteq S_\theta^f(X)$ -/

section CesaroToStat

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Reciprocal-threshold characterization of lacunary $f$-statistical convergence: for a modulus
function $f$ and lacunary sequence $\theta$, $x$ converges lacunary $f$-statistically to $L$ if and
only if $\lim_{t \to \infty} f(\#\{k \in I_t : \|x_k - L\| > 1 / m\}) / f(h_t) = 0$ for every
integer $m \ge 1$. -/
theorem tendstoLacunaryModulusStat_iff_nat_inv {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ) {x : ℕ → X} {L : X} :
    TendstoLacunaryModulusStat f θ x L ↔
      ∀ m : ℕ, 1 ≤ m → Tendsto (fun t : ℕ ↦
        f (((lacunaryInterval θ t).filter (fun k ↦ (1 : ℝ) / m < ‖x k - L‖)).card : ℝ) /
          f (lacunaryStep θ t : ℝ)) atTop (𝓝 0) := by
  rw [tendstoLacunaryModulusStat_def]
  constructor
  · intro h m hm
    have hm_pos : (0 : ℝ) < (1 : ℝ) / m := by
      have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      positivity
    exact h ((1 : ℝ) / m) hm_pos
  · intro h ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_pos_real : (0 : ℝ) < m := (one_div_pos.mpr hε).trans hm
    have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos_real)
    have hinv_lt : (1 : ℝ) / m < ε := (one_div_lt hm_pos_real hε).mpr hm
    refine squeeze_zero
      (fun t ↦ div_nonneg (hf.nonneg (Nat.cast_nonneg _))
        (hf.pos (hθ.lacunaryStep_cast_pos t)).le)
      (fun t ↦ ?_) (h m hm1)
    have hsub : (lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L‖) ⊆
        (lacunaryInterval θ t).filter (fun k ↦ (1 : ℝ) / m < ‖x k - L‖) :=
      fun _ hk ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hk).1, hinv_lt.trans (Finset.mem_filter.mp hk).2⟩
    exact div_le_div_of_nonneg_right
      (hf.mono (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card hsub)))
      (hf.pos (hθ.lacunaryStep_cast_pos t)).le

/-- Discrete Markov inequality modulated by $f$: for every integer $m \ge 1$ and block index $t$,
$\frac{1}{m} f(\#\{k \in I_t : \|x_k - L\| > 1 / m\})$ is bounded above by
$f\bigl(\sum_{k \in I_t} \|x_k - L\|\bigr)$. -/
theorem lacunaryCardFilter_le_mul_map_sum {f : ℝ → ℝ}
    (hf : IsModulusFunction f) (θ : ℕ → ℕ) (x : ℕ → X) (L : X)
    {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    (1 / (m : ℝ)) *
        f (((lacunaryInterval θ t).filter (fun k ↦ (1 : ℝ) / m < ‖x k - L‖)).card : ℝ) ≤
      f (∑ k ∈ lacunaryInterval θ t, ‖x k - L‖) := by
  have hm_pos : 0 < m := by omega
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  let C : ℝ := (((lacunaryInterval θ t).filter (fun k ↦ (1 : ℝ) / m < ‖x k - L‖)).card : ℝ)
  let S : ℝ := ∑ k ∈ lacunaryInterval θ t, ‖x k - L‖
  have hC_div_le : C / (m : ℝ) ≤ S := by
    calc C / (m : ℝ)
        = ∑ _k ∈ (lacunaryInterval θ t).filter (fun k ↦ (1 : ℝ) / m < ‖x k - L‖),
            (1 : ℝ) / m := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ k ∈ (lacunaryInterval θ t).filter (fun k ↦ (1 : ℝ) / m < ‖x k - L‖), ‖x k - L‖ :=
          Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2.le
      _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ norm_nonneg _
  calc (1 / (m : ℝ)) * f C
      = f C / (m : ℝ) := one_div_mul_eq_div (m : ℝ) (f C)
    _ ≤ f (C / (m : ℝ)) := hf.div_nat_ge hm_pos (Nat.cast_nonneg _)
    _ ≤ f S := hf.mono (div_nonneg (Nat.cast_nonneg _) hm_real.le) hC_div_le

/-- Every lacunary $f$-strong Cesàro limit for a modulus function $f$ along a lacunary sequence
$\theta$ is a lacunary $f$-statistical limit. -/
theorem TendstoLacunaryModulusCesaro.tendstoLacunaryModulusStat
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (h : TendstoLacunaryModulusCesaro f θ x L) :
    TendstoLacunaryModulusStat f θ x L := by
  rw [tendstoLacunaryModulusStat_iff_nat_inv hf hθ]
  rw [tendstoLacunaryModulusCesaro_def] at h
  intro m hm
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmul : Tendsto (fun t : ℕ ↦
      (m : ℝ) * (f (∑ k ∈ lacunaryInterval θ t, ‖x k - L‖) /
        f (lacunaryStep θ t : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (m : ℝ)
  refine squeeze_zero
    (fun t ↦ div_nonneg (hf.nonneg (Nat.cast_nonneg _))
      (hf.pos (hθ.lacunaryStep_cast_pos t)).le)
    (fun t ↦ ?_) hmul
  have hmarkov := lacunaryCardFilter_le_mul_map_sum hf θ x L hm t
  have hfC_le :
      f (((lacunaryInterval θ t).filter (fun k ↦ (1 : ℝ) / m < ‖x k - L‖)).card : ℝ) ≤
        (m : ℝ) * f (∑ k ∈ lacunaryInterval θ t, ‖x k - L‖) := by
    rw [one_div_mul_eq_div, div_le_iff₀' hm_real] at hmarkov
    exact hmarkov
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hfC_le (hf.pos (hθ.lacunaryStep_cast_pos t)).le

/-- For every modulus function $f$ and lacunary sequence $\theta$,
$N_\theta^f(X) \subseteq S_\theta^f(X)$. -/
theorem lacunaryModulusCesaroSpace_subset_lacunaryModulusStatSpace
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ) :
    lacunaryModulusCesaroSpace f θ X ⊆ lacunaryModulusStatSpace f θ X := by
  intro x hx
  rw [mem_lacunaryModulusCesaroSpace_iff] at hx
  rw [mem_lacunaryModulusStatSpace_iff]
  obtain ⟨L, hL⟩ := hx
  exact ⟨L, hL.tendstoLacunaryModulusStat hf hθ⟩

end CesaroToStat

/-! ### Lacunary uniform integrability $I_\theta(X)$ and step-normalized counterpart -/

private lemma tendsto_iSup_ofReal_nhds_zero_iff {S : ℕ → ℝ → ℝ} :
    Tendsto (fun M : ℝ ↦ ⨆ t : ℕ, ENNReal.ofReal (S t M)) atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ t : ℕ, S t M < ε := by
  constructor
  · intro h ε hε
    have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds hδ))
    refine ⟨M₀, fun M hM t ↦ ?_⟩
    have hle : ENNReal.ofReal (S t M) ≤ ENNReal.ofReal (ε / 2) :=
      (le_iSup (fun i : ℕ ↦ ENNReal.ofReal (S i M)) t).trans (hM₀ M hM).le
    exact ((ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hle).trans_lt (half_lt_self hε)
  · intro h
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    let δ' : ℝ≥0∞ := min δ 1
    have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
    have hδ'_ne_top : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
    have hε : 0 < δ'.toReal := ENNReal.toReal_pos hδ'_pos.ne' hδ'_ne_top
    obtain ⟨M₀, hM₀⟩ := h (δ'.toReal / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop M₀] with M hM
    have hiSup : (⨆ t : ℕ, ENNReal.ofReal (S t M)) ≤ ENNReal.ofReal (δ'.toReal / 2) :=
      iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (hM₀ M hM t).le
    have hhalf : ENNReal.ofReal (δ'.toReal / 2) ≤ δ := by
      calc ENNReal.ofReal (δ'.toReal / 2)
          ≤ ENNReal.ofReal δ'.toReal := ENNReal.ofReal_le_ofReal (half_le_self hε.le)
        _ = δ' := ENNReal.ofReal_toReal hδ'_ne_top
        _ ≤ δ := min_le_left δ 1
    exact hiSup.trans hhalf

private lemma sum_filter_norm_sub_le {X : Type*} [SeminormedAddCommGroup X]
    (s : Finset ℕ) (x : ℕ → X) (L : X) {M : ℝ} (hL : 2 * ‖L‖ ≤ M) :
    ∑ k ∈ s.filter (fun k ↦ M ≤ ‖x k - L‖), ‖x k - L‖ ≤
      2 * ∑ k ∈ s.filter (fun k ↦ M / 2 ≤ ‖x k‖), ‖x k‖ := by
  have hsub : s.filter (fun k ↦ M ≤ ‖x k - L‖) ⊆ s.filter (fun k ↦ M / 2 ≤ ‖x k‖) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have htri : ‖x k - L‖ ≤ ‖x k‖ + ‖L‖ := norm_sub_le (x k) L
    linarith
  have hpt : ∀ k ∈ s.filter (fun k ↦ M ≤ ‖x k - L‖), ‖x k - L‖ ≤ 2 * ‖x k‖ := by
    intro k hk
    have hM : M ≤ ‖x k - L‖ := (Finset.mem_filter.mp hk).2
    have htri : ‖x k - L‖ ≤ ‖x k‖ + ‖L‖ := norm_sub_le (x k) L
    linarith
  calc ∑ k ∈ s.filter (fun k ↦ M ≤ ‖x k - L‖), ‖x k - L‖
      ≤ ∑ k ∈ s.filter (fun k ↦ M ≤ ‖x k - L‖), (2 * ‖x k‖) := Finset.sum_le_sum hpt
    _ ≤ ∑ k ∈ s.filter (fun k ↦ M / 2 ≤ ‖x k‖), (2 * ‖x k‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 2 * ∑ k ∈ s.filter (fun k ↦ M / 2 ≤ ‖x k‖), ‖x k‖ := (Finset.mul_sum _ _ _).symm

/-- Extended-nonnegative-real block tail supremum
$\sup_{t \in \mathbb{N}} \sum_{k \in I_t, \|x_k\| \ge M} \|x_k\|$ at threshold $M \in \mathbb{R}$,
valued in $\mathbb{R}_{\ge 0}^\infty$ so unbounded suprema evaluate to $\infty$ rather than a
totalized junk value. -/
noncomputable def lacunaryTailSup {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) (M : ℝ) : ℝ≥0∞ :=
  ⨆ t : ℕ, ENNReal.ofReal (∑ k ∈ (lacunaryInterval θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖)

/-- Definitional unfolding of `Papers.arxiv_2302_10218.lacunaryTailSup`. -/
theorem lacunaryTailSup_def {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) (M : ℝ) :
    lacunaryTailSup θ x M =
      ⨆ t : ℕ, ENNReal.ofReal
        (∑ k ∈ (lacunaryInterval θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖) := by
  rw [lacunaryTailSup]

/-- `Papers.arxiv_2302_10218.lacunaryTailSup` is antitone in the truncation threshold $M$. -/
theorem antitone_lacunaryTailSup {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) : Antitone (lacunaryTailSup θ x) := by
  intro M₁ M₂ hM
  rw [lacunaryTailSup_def, lacunaryTailSup_def]
  refine iSup_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hk ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hk).1, hM.trans (Finset.mem_filter.mp hk).2⟩)
    fun _ _ _ ↦ norm_nonneg _

/-- Lacunary uniform integrability of a sequence $x : \mathbb{N} \to X$ along $\theta$:
$\lim_{M \to \infty} \sup_{t \in \mathbb{N}} \sum_{k \in I_t, \|x_k\| \ge M} \|x_k\| = 0$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
def IsLacunaryUniformlyIntegrable {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) : Prop :=
  Tendsto (lacunaryTailSup θ x) atTop (𝓝 0)

/-- Definitional unfolding of `Papers.arxiv_2302_10218.IsLacunaryUniformlyIntegrable`. -/
theorem isLacunaryUniformlyIntegrable_def {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) :
    IsLacunaryUniformlyIntegrable θ x ↔ Tendsto (lacunaryTailSup θ x) atTop (𝓝 0) :=
  Iff.rfl

@[simp, grind =]
theorem isLacunaryUniformlyIntegrable_iff_tendsto {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} :
    IsLacunaryUniformlyIntegrable θ x ↔ Tendsto (lacunaryTailSup θ x) atTop (𝓝 0) :=
  Iff.rfl

/-- Real $\varepsilon$–$M$ characterization of
`Papers.arxiv_2302_10218.IsLacunaryUniformlyIntegrable`: $x$ is lacunary uniformly integrable
along $\theta$ if and only if for every $\varepsilon > 0$ there exists $M_0 \in \mathbb{R}$ such
that for all $M \ge M_0$ and all $t \in \mathbb{N}$,
$\sum_{k \in I_t, \|x_k\| \ge M} \|x_k\| < \varepsilon$. -/
theorem isLacunaryUniformlyIntegrable_iff {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} :
    IsLacunaryUniformlyIntegrable θ x ↔
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ t : ℕ,
        ∑ k ∈ (lacunaryInterval θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖ < ε := by
  rw [isLacunaryUniformlyIntegrable_def]
  exact tendsto_iSup_ofReal_nhds_zero_iff

/-- The sequence space $I_\theta(X)$ of lacunary uniformly integrable sequences in $X$. -/
def lacunaryUniformIntegrableSpace (θ : ℕ → ℕ) (X : Type*) [SeminormedAddCommGroup X] :
    Set (ℕ → X) :=
  {x | IsLacunaryUniformlyIntegrable θ x}

/-- Definitional unfolding of `Papers.arxiv_2302_10218.lacunaryUniformIntegrableSpace`. -/
theorem lacunaryUniformIntegrableSpace_def (θ : ℕ → ℕ) (X : Type*) [SeminormedAddCommGroup X] :
    lacunaryUniformIntegrableSpace θ X = {x | IsLacunaryUniformlyIntegrable θ x} := by
  rw [lacunaryUniformIntegrableSpace]

@[simp, grind =]
theorem mem_lacunaryUniformIntegrableSpace_iff {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} :
    x ∈ lacunaryUniformIntegrableSpace θ X ↔ IsLacunaryUniformlyIntegrable θ x :=
  Iff.rfl

/-- Every norm-bounded sequence $x : \mathbb{N} \to X$ is lacunary uniformly integrable along any
sequence $\theta$. -/
theorem IsLacunaryUniformlyIntegrable.of_bddAbove_norm {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} (hbdd : BddAbove (Set.range (fun n ↦ ‖x n‖))) :
    IsLacunaryUniformlyIntegrable θ x := by
  obtain ⟨B, hB⟩ := hbdd
  rw [isLacunaryUniformlyIntegrable_iff]
  intro ε hε
  refine ⟨B + 1, fun M hM t ↦ ?_⟩
  have hempty : (lacunaryInterval θ t).filter (fun k ↦ M ≤ ‖x k‖) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k _
    have hkB : ‖x k‖ ≤ B := hB (Set.mem_range_self k)
    linarith
  rw [hempty, Finset.sum_empty]
  exact hε

/-- Inclusion $\ell_\infty(X) \subseteq I_\theta(X)$: norm-bounded sequences belong to
`Papers.arxiv_2302_10218.lacunaryUniformIntegrableSpace`. -/
theorem bddAbove_subset_lacunaryUniformIntegrableSpace {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} :
    {x : ℕ → X | BddAbove (Set.range (fun n ↦ ‖x n‖))} ⊆ lacunaryUniformIntegrableSpace θ X :=
  fun _ hx ↦ IsLacunaryUniformlyIntegrable.of_bddAbove_norm hx

/-- Translation invariance of lacunary uniform integrability: if $x$ is lacunary uniformly
integrable along $\theta$, then $n \mapsto x_n - L$ is lacunary uniformly integrable for every
$L \in X$. -/
theorem IsLacunaryUniformlyIntegrable.sub_const {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} (h : IsLacunaryUniformlyIntegrable θ x) (L : X) :
    IsLacunaryUniformlyIntegrable θ (fun n ↦ x n - L) := by
  rw [isLacunaryUniformlyIntegrable_iff] at h ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := h (ε / 2) (half_pos hε)
  refine ⟨max (2 * M₁) (2 * ‖L‖), fun M hM t ↦ ?_⟩
  have hM_half : M₁ ≤ M / 2 := by linarith [le_max_left (2 * M₁) (2 * ‖L‖)]
  have hL_le : 2 * ‖L‖ ≤ M := (le_max_right (2 * M₁) (2 * ‖L‖)).trans hM
  have hbound := sum_filter_norm_sub_le (lacunaryInterval θ t) x L hL_le
  linarith [hM₁ (M / 2) hM_half t]

/-- Step-normalized Khan–Orhan block tail supremum
$\sup_{t \in \mathbb{N}} \frac{1}{h_t} \sum_{k \in I_t, \|x_k\| \ge M} \|x_k\|$ at threshold
$M \in \mathbb{R}$, valued in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def lacunaryMeanTailSup {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) (M : ℝ) : ℝ≥0∞ :=
  ⨆ t : ℕ, ENNReal.ofReal
    ((∑ k ∈ (lacunaryInterval θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖) / (lacunaryStep θ t : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2302_10218.lacunaryMeanTailSup`. -/
theorem lacunaryMeanTailSup_def {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) (M : ℝ) :
    lacunaryMeanTailSup θ x M =
      ⨆ t : ℕ, ENNReal.ofReal
        ((∑ k ∈ (lacunaryInterval θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖) /
          (lacunaryStep θ t : ℝ)) := by
  rw [lacunaryMeanTailSup]

/-- `Papers.arxiv_2302_10218.lacunaryMeanTailSup` is antitone in the truncation threshold
$M$. -/
theorem antitone_lacunaryMeanTailSup {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) : Antitone (lacunaryMeanTailSup θ x) := by
  intro M₁ M₂ hM
  rw [lacunaryMeanTailSup_def, lacunaryMeanTailSup_def]
  refine iSup_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hk ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hk).1, hM.trans (Finset.mem_filter.mp hk).2⟩)
      fun _ _ _ ↦ norm_nonneg _)
    (Nat.cast_nonneg _)

/-- Step-normalized lacunary mean uniform integrability of $x : \mathbb{N} \to X$ along $\theta$:
$\lim_{M \to \infty} \sup_{t \in \mathbb{N}} \frac{1}{h_t} \sum_{k \in I_t, \|x_k\| \ge M} \|x_k\|
= 0$ in $\mathbb{R}_{\ge 0}^\infty$. -/
def IsLacunaryMeanUniformlyIntegrable {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) : Prop :=
  Tendsto (lacunaryMeanTailSup θ x) atTop (𝓝 0)

/-- Definitional unfolding of `Papers.arxiv_2302_10218.IsLacunaryMeanUniformlyIntegrable`. -/
theorem isLacunaryMeanUniformlyIntegrable_def {X : Type*} [SeminormedAddCommGroup X]
    (θ : ℕ → ℕ) (x : ℕ → X) :
    IsLacunaryMeanUniformlyIntegrable θ x ↔ Tendsto (lacunaryMeanTailSup θ x) atTop (𝓝 0) :=
  Iff.rfl

@[simp, grind =]
theorem isLacunaryMeanUniformlyIntegrable_iff_tendsto {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} :
    IsLacunaryMeanUniformlyIntegrable θ x ↔ Tendsto (lacunaryMeanTailSup θ x) atTop (𝓝 0) :=
  Iff.rfl

/-- Real $\varepsilon$–$M$ characterization of
`Papers.arxiv_2302_10218.IsLacunaryMeanUniformlyIntegrable`: $x$ is step-normalized lacunary
uniformly integrable along $\theta$ if and only if for every $\varepsilon > 0$ there exists
$M_0 \in \mathbb{R}$ such that for all $M \ge M_0$ and all $t \in \mathbb{N}$,
$\frac{1}{h_t} \sum_{k \in I_t, \|x_k\| \ge M} \|x_k\| < \varepsilon$. -/
theorem isLacunaryMeanUniformlyIntegrable_iff {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} :
    IsLacunaryMeanUniformlyIntegrable θ x ↔
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ t : ℕ,
        (∑ k ∈ (lacunaryInterval θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖) /
          (lacunaryStep θ t : ℝ) < ε := by
  rw [isLacunaryMeanUniformlyIntegrable_def]
  exact tendsto_iSup_ofReal_nhds_zero_iff

/-- The sequence space of step-normalized lacunary mean uniformly integrable sequences in $X$. -/
def lacunaryMeanUniformIntegrableSpace (θ : ℕ → ℕ) (X : Type*) [SeminormedAddCommGroup X] :
    Set (ℕ → X) :=
  {x | IsLacunaryMeanUniformlyIntegrable θ x}

/-- Definitional unfolding of `Papers.arxiv_2302_10218.lacunaryMeanUniformIntegrableSpace`. -/
theorem lacunaryMeanUniformIntegrableSpace_def (θ : ℕ → ℕ) (X : Type*)
    [SeminormedAddCommGroup X] :
    lacunaryMeanUniformIntegrableSpace θ X = {x | IsLacunaryMeanUniformlyIntegrable θ x} := by
  rw [lacunaryMeanUniformIntegrableSpace]

@[simp, grind =]
theorem mem_lacunaryMeanUniformIntegrableSpace_iff {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} :
    x ∈ lacunaryMeanUniformIntegrableSpace θ X ↔ IsLacunaryMeanUniformlyIntegrable θ x :=
  Iff.rfl

/-- Because $h_t \ge 1$ for every lacunary sequence $\theta$, lacunary uniform integrability
implies step-normalized lacunary mean uniform integrability. -/
theorem IsLacunaryUniformlyIntegrable.isLacunaryMeanUniformlyIntegrable
    {X : Type*} [SeminormedAddCommGroup X] {θ : ℕ → ℕ} {x : ℕ → X}
    (hθ : IsLacunaryNatSeq θ) (h : IsLacunaryUniformlyIntegrable θ x) :
    IsLacunaryMeanUniformlyIntegrable θ x := by
  rw [isLacunaryUniformlyIntegrable_iff] at h
  rw [isLacunaryMeanUniformlyIntegrable_iff]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := h ε hε
  refine ⟨M₀, fun M hM t ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (lacunaryStep θ t : ℝ) := Nat.one_le_cast.mpr (hθ.lacunaryStep_pos t)
  exact (div_le_self (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h1).trans_lt (hM₀ M hM t)

/-- For any lacunary sequence $\theta$, `lacunaryUniformIntegrableSpace θ X` is contained in
`lacunaryMeanUniformIntegrableSpace θ X`. -/
theorem lacunaryUniformIntegrableSpace_subset_meanUniformIntegrableSpace
    {X : Type*} [SeminormedAddCommGroup X] {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) :
    lacunaryUniformIntegrableSpace θ X ⊆ lacunaryMeanUniformIntegrableSpace θ X :=
  fun _ hx ↦ hx.isLacunaryMeanUniformlyIntegrable hθ

/-- Translation invariance of step-normalized lacunary mean uniform integrability under subtracting
a constant vector $L \in X$. -/
theorem IsLacunaryMeanUniformlyIntegrable.sub_const {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} (h : IsLacunaryMeanUniformlyIntegrable θ x) (L : X) :
    IsLacunaryMeanUniformlyIntegrable θ (fun n ↦ x n - L) := by
  rw [isLacunaryMeanUniformlyIntegrable_iff] at h ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := h (ε / 2) (half_pos hε)
  refine ⟨max (2 * M₁) (2 * ‖L‖), fun M hM t ↦ ?_⟩
  have hM_half : M₁ ≤ M / 2 := by linarith [le_max_left (2 * M₁) (2 * ‖L‖)]
  have hL_le : 2 * ‖L‖ ≤ M := (le_max_right (2 * M₁) (2 * ‖L‖)).trans hM
  have hdiv :
      (∑ k ∈ (lacunaryInterval θ t).filter (fun k ↦ M ≤ ‖x k - L‖), ‖x k - L‖) /
          (lacunaryStep θ t : ℝ) ≤
        2 * ((∑ k ∈ (lacunaryInterval θ t).filter (fun k ↦ M / 2 ≤ ‖x k‖), ‖x k‖) /
          (lacunaryStep θ t : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (sum_filter_norm_sub_le (lacunaryInterval θ t) x L hL_le) (Nat.cast_nonneg _)
  linarith [hM₁ (M / 2) hM_half t]

/-- Every norm-bounded sequence $x : \mathbb{N} \to X$ is step-normalized lacunary mean uniformly
integrable along any sequence $\theta$. -/
theorem IsLacunaryMeanUniformlyIntegrable.of_bddAbove_norm
    {X : Type*} [SeminormedAddCommGroup X]
    {θ : ℕ → ℕ} {x : ℕ → X} (hbdd : BddAbove (Set.range (fun n ↦ ‖x n‖))) :
    IsLacunaryMeanUniformlyIntegrable θ x := by
  obtain ⟨B, hB⟩ := hbdd
  rw [isLacunaryMeanUniformlyIntegrable_iff]
  intro ε hε
  refine ⟨B + 1, fun M hM t ↦ ?_⟩
  have hempty : (lacunaryInterval θ t).filter (fun k ↦ M ≤ ‖x k‖) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k _
    have hkB : ‖x k‖ ≤ B := hB (Set.mem_range_self k)
    linarith
  rw [hempty, Finset.sum_empty, zero_div]
  exact hε

/-- Inclusion $\ell_\infty(X) \subseteq \widetilde{I}_\theta(X)$: norm-bounded sequences belong to
`Papers.arxiv_2302_10218.lacunaryMeanUniformIntegrableSpace`. -/
theorem bddAbove_subset_lacunaryMeanUniformIntegrableSpace
    {X : Type*} [SeminormedAddCommGroup X] {θ : ℕ → ℕ} :
    {x : ℕ → X | BddAbove (Set.range (fun n ↦ ‖x n‖))} ⊆
      lacunaryMeanUniformIntegrableSpace θ X :=
  fun _ hx ↦ IsLacunaryMeanUniformlyIntegrable.of_bddAbove_norm hx

/-! ### Connor–Khan–Orhan characterization of $\theta$-compatibility -/

section ForwardCharacterization

variable {X : Type*} [SeminormedAddCommGroup X]

private lemma sum_norm_le_three_band_split (s : Finset ℕ) (y : ℕ → X) (η B : ℝ) :
    ∑ k ∈ s, ‖y k‖ ≤
      (∑ k ∈ s.filter (fun k ↦ η < ‖y k‖ ∧ ‖y k‖ < B), ‖y k‖) +
        (∑ k ∈ s.filter (fun k ↦ B ≤ ‖y k‖), ‖y k‖) +
        (∑ k ∈ s.filter (fun k ↦ ‖y k‖ ≤ η), ‖y k‖) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hle : ‖y k‖ ≤ η
  · have hnot : ¬ (η < ‖y k‖) := not_lt.mpr hle
    by_cases hB : B ≤ ‖y k‖ <;> simp [hle, hnot, hB, norm_nonneg]
  · have hgt : η < ‖y k‖ := lt_of_not_ge hle
    by_cases hB : B ≤ ‖y k‖
    · have hnotB : ¬ (‖y k‖ < B) := not_lt.mpr hB
      simp [hle, hgt, hB, hnotB]
    · have hltB : ‖y k‖ < B := lt_of_not_ge hB
      simp [hle, hgt, hB, hltB]

/-- Forward Connor–Khan–Orhan implication for step-normalized uniform integrability: if $f$ is a
$\theta$-compatible modulus function along a lacunary sequence $\theta$, then every sequence $x$
that is lacunary $f$-statistically convergent to $L$ and step-normalized lacunary mean uniformly
integrable is lacunary $f$-strong Cesàro convergent to $L$. -/
theorem TendstoLacunaryModulusStat.tendstoLacunaryModulusCesaro_of_meanUniformlyIntegrable
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ)
    (hstat : TendstoLacunaryModulusStat f θ x L)
    (hui : IsLacunaryMeanUniformlyIntegrable θ x) :
    TendstoLacunaryModulusCesaro f θ x L := by
  rw [tendstoLacunaryModulusCesaro_def, tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun t ↦
      ha.trans_le (div_nonneg (hf.nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        (hf.pos (hθ.lacunaryStep_cast_pos t)).le),
    fun ε hε ↦ ?_⟩
  obtain ⟨ε', hε', hev₁⟩ :=
    (isThetaCompatibleModulus_iff_eventually hf hθ).mp hcomp (ε / 3) (by positivity)
  obtain ⟨M₀, hM₀⟩ := isLacunaryMeanUniformlyIntegrable_iff.mp (hui.sub_const L) ε' hε'
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max M₀ (1 / ε'))
  have hM_real_gt : 1 / ε' < (M : ℝ) := (le_max_right M₀ (1 / ε')).trans_lt hM_gt
  have hM_pos : (0 : ℝ) < (M : ℝ) := (one_div_pos.mpr hε').trans hM_real_gt
  have hM_ge : M₀ ≤ (M : ℝ) := (le_max_left M₀ (1 / ε')).trans hM_gt.le
  let η : ℝ := 1 / (M : ℝ)
  have hη_pos : 0 < η := one_div_pos.mpr hM_pos
  have hη_lt : η < ε' := (one_div_lt hM_pos hε').mpr hM_real_gt
  have hev₃ : ∀ᶠ t : ℕ in atTop,
      f (((lacunaryInterval θ t).filter (fun k ↦ η < ‖x k - L‖)).card : ℝ) /
        f (lacunaryStep θ t : ℝ) < ε / (3 * (M : ℝ)) :=
    (tendstoLacunaryModulusStat_iff.mp hstat η hη_pos).eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hev₁, hev₃] with t ht₁ ht₃
  let I : Finset ℕ := lacunaryInterval θ t
  let h_t : ℝ := (lacunaryStep θ t : ℝ)
  have hh_pos : 0 < h_t := hθ.lacunaryStep_cast_pos t
  have hfh_pos : 0 < f h_t := hf.pos hh_pos
  let S₁ : ℝ := ∑ k ∈ I.filter (fun k ↦ η < ‖x k - L‖ ∧ ‖x k - L‖ < (M : ℝ)), ‖x k - L‖
  let S₂ : ℝ := ∑ k ∈ I.filter (fun k ↦ (M : ℝ) ≤ ‖x k - L‖), ‖x k - L‖
  let S₃ : ℝ := ∑ k ∈ I.filter (fun k ↦ ‖x k - L‖ ≤ η), ‖x k - L‖
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS₃_nn : 0 ≤ S₃ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsplit : f (∑ k ∈ I, ‖x k - L‖) / f h_t ≤
      f S₁ / f h_t + f S₂ / f h_t + f S₃ / f h_t := by
    have hsum_le := sum_norm_le_three_band_split I (fun k ↦ x k - L) η (M : ℝ)
    have hf_le : f (∑ k ∈ I, ‖x k - L‖) ≤ f S₁ + f S₂ + f S₃ :=
      (hf.mono (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_le).trans
        ((hf.add_le (add_nonneg hS₁_nn hS₂_nn) hS₃_nn).trans
          (add_le_add_left (hf.add_le hS₁_nn hS₂_nn) (f S₃)))
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hf_le hfh_pos.le
  have hterm₁ : f S₁ / f h_t < ε / 3 := by
    let C : ℝ := ((I.filter (fun k ↦ η < ‖x k - L‖)).card : ℝ)
    have hS₁_le : S₁ ≤ (M : ℝ) * C := by
      calc S₁ ≤ ∑ _k ∈ I.filter (fun k ↦ η < ‖x k - L‖ ∧ ‖x k - L‖ < (M : ℝ)), (M : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2.2.le
        _ = ((I.filter (fun k ↦ η < ‖x k - L‖ ∧ ‖x k - L‖ < (M : ℝ))).card : ℝ) * (M : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ C * (M : ℝ) := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_card
              (fun _ hk ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.1⟩))) hM_pos.le
        _ = (M : ℝ) * C := mul_comm C (M : ℝ)
    have hfS₁ : f S₁ / f h_t ≤ (M : ℝ) * (f C / f h_t) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((hf.mono hS₁_nn hS₁_le).trans (hf.natMul_le M (Nat.cast_nonneg _))) hfh_pos.le
    have hlt : (M : ℝ) * (f C / f h_t) < ε / 3 := by
      calc (M : ℝ) * (f C / f h_t) < (M : ℝ) * (ε / (3 * (M : ℝ))) :=
            mul_lt_mul_of_pos_left ht₃ hM_pos
        _ = ε / 3 := by field_simp [hM_pos.ne']
    exact hfS₁.trans_lt hlt
  have hterm₂ : f S₂ / f h_t < ε / 3 := by
    have hS₂_le : S₂ ≤ h_t * ε' := by
      have hdiv_lt : S₂ / h_t < ε' := hM₀ (M : ℝ) hM_ge t
      linarith [(div_lt_iff₀ hh_pos).mp hdiv_lt]
    exact (div_le_div_of_nonneg_right (hf.mono hS₂_nn hS₂_le) hfh_pos.le).trans_lt ht₁
  have hterm₃ : f S₃ / f h_t < ε / 3 := by
    have hS₃_le : S₃ ≤ h_t * ε' := by
      calc S₃ ≤ ∑ _k ∈ I.filter (fun k ↦ ‖x k - L‖ ≤ η), η :=
            Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2
        _ = ((I.filter (fun k ↦ ‖x k - L‖ ≤ η)).card : ℝ) * η := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ h_t * η := mul_le_mul_of_nonneg_right
            (by dsimp only [h_t, I]
                rw [← hθ.card_lacunaryInterval t]
                exact Nat.cast_le.mpr (Finset.card_filter_le _ _)) hη_pos.le
        _ ≤ h_t * ε' := mul_le_mul_of_nonneg_left hη_lt.le hh_pos.le
    exact (div_le_div_of_nonneg_right (hf.mono hS₃_nn hS₃_le) hfh_pos.le).trans_lt ht₁
  linarith

/-- Forward Connor–Khan–Orhan implication for lacunary uniform integrability: if $f$ is a
$\theta$-compatible modulus function along a lacunary sequence $\theta$, then every sequence $x$
that is lacunary $f$-statistically convergent to $L$ and lacunary uniformly integrable is lacunary
$f$-strong Cesàro convergent to $L$. -/
theorem TendstoLacunaryModulusStat.tendstoLacunaryModulusCesaro_of_uniformlyIntegrable
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ)
    (hstat : TendstoLacunaryModulusStat f θ x L)
    (hui : IsLacunaryUniformlyIntegrable θ x) :
    TendstoLacunaryModulusCesaro f θ x L :=
  hstat.tendstoLacunaryModulusCesaro_of_meanUniformlyIntegrable hf hθ hcomp
    (hui.isLacunaryMeanUniformlyIntegrable hθ)

/-- For any $\theta$-compatible modulus function $f$ along a lacunary sequence $\theta$, the
intersection of $S_\theta^f(X)$ with the step-normalized uniform integrability space is contained
in $N_\theta^f(X)$. -/
theorem lacunaryModulusStatSpace_inter_meanUniformIntegrable_subset
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ) :
    lacunaryModulusStatSpace f θ X ∩ lacunaryMeanUniformIntegrableSpace θ X ⊆
      lacunaryModulusCesaroSpace f θ X := by
  intro x ⟨hx_stat, hx_ui⟩
  rw [mem_lacunaryModulusStatSpace_iff] at hx_stat
  rw [mem_lacunaryModulusCesaroSpace_iff]
  obtain ⟨L, hstat⟩ := hx_stat
  exact ⟨L, hstat.tendstoLacunaryModulusCesaro_of_meanUniformlyIntegrable hf hθ hcomp hx_ui⟩

/-- For any $\theta$-compatible modulus function $f$ along a lacunary sequence $\theta$,
$S_\theta^f(X) \cap I_\theta(X) \subseteq N_\theta^f(X)$. -/
theorem lacunaryModulusStatSpace_inter_uniformIntegrable_subset
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ) :
    lacunaryModulusStatSpace f θ X ∩ lacunaryUniformIntegrableSpace θ X ⊆
      lacunaryModulusCesaroSpace f θ X := by
  intro x ⟨hx_stat, hx_ui⟩
  rw [mem_lacunaryModulusStatSpace_iff] at hx_stat
  rw [mem_lacunaryModulusCesaroSpace_iff]
  obtain ⟨L, hstat⟩ := hx_stat
  exact ⟨L, hstat.tendstoLacunaryModulusCesaro_of_uniformlyIntegrable hf hθ hcomp hx_ui⟩

end ForwardCharacterization

section ConverseCharacterization

private lemma tendstoLacunaryModulusStat_unique {X : Type*} [NormedAddCommGroup X]
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L₁ L₂ : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (h₁ : TendstoLacunaryModulusStat f θ x L₁)
    (h₂ : TendstoLacunaryModulusStat f θ x L₂) :
    L₁ = L₂ := by
  by_contra hne
  let ε : ℝ := ‖L₁ - L₂‖ / 3
  have hdist_pos : 0 < ‖L₁ - L₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hε : 0 < ε := div_pos hdist_pos (by norm_num)
  have hsum : Tendsto (fun t : ℕ ↦
      f (((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L₁‖)).card : ℝ) /
          f (lacunaryStep θ t : ℝ) +
        f (((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L₂‖)).card : ℝ) /
          f (lacunaryStep θ t : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendstoLacunaryModulusStat_iff.mp h₁ ε hε).add
        (tendstoLacunaryModulusStat_iff.mp h₂ ε hε)
  have hge : ∀ t : ℕ, (1 : ℝ) ≤
      f (((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L₁‖)).card : ℝ) /
          f (lacunaryStep θ t : ℝ) +
        f (((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L₂‖)).card : ℝ) /
          f (lacunaryStep θ t : ℝ) := by
    intro t
    have hsub : lacunaryInterval θ t ⊆
        (lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L₁‖) ∪
          (lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L₂‖) := by
      intro k hk
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_contra hnot
      push Not at hnot
      have htri : ‖L₁ - L₂‖ ≤ ‖x k - L₁‖ + ‖x k - L₂‖ := by
        calc ‖L₁ - L₂‖ = ‖(L₁ - x k) + (x k - L₂)‖ := by abel_nf
          _ ≤ ‖L₁ - x k‖ + ‖x k - L₂‖ := norm_add_le _ _
          _ = ‖x k - L₁‖ + ‖x k - L₂‖ := by rw [norm_sub_rev]
      dsimp only [ε] at hnot
      linarith [hnot.1 hk, hnot.2 hk]
    have hcard : lacunaryStep θ t ≤
        ((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L₁‖)).card +
          ((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L₂‖)).card := by
      rw [← hθ.card_lacunaryInterval t]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hfh_pos : 0 < f (lacunaryStep θ t : ℝ) := hf.pos (hθ.lacunaryStep_cast_pos t)
    have hf_le : f (lacunaryStep θ t : ℝ) ≤
        f (((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L₁‖)).card : ℝ) +
          f (((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L₂‖)).card : ℝ) :=
      (hf.mono (Nat.cast_nonneg _) (by exact_mod_cast hcard)).trans
        (hf.add_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [← add_div, one_le_div hfh_pos]
    exact hf_le
  linarith [ge_of_tendsto hsum (Eventually.of_forall hge)]

private lemma exists_subseq_of_not_isThetaCompatibleModulus {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hnot : ¬ IsThetaCompatibleModulus f θ) :
    ∃ (c : ℝ) (r : ℕ → ℕ), 0 < c ∧ StrictMono r ∧
      ∀ k : ℕ, c ≤
        f ((lacunaryStep θ (r k) : ℝ) * (1 / ((k : ℝ) + 1))) /
          f (lacunaryStep θ (r k) : ℝ) := by
  obtain ⟨c, hc_pos, hc_lt⟩ :=
    exists_pos_lt_lacunaryModulusRatioLimsup_of_not_thetaCompatible hf hθ hnot
  let εSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hfreq : ∀ (k M : ℕ), ∃ t ≥ M,
      c ≤ f ((lacunaryStep θ t : ℝ) * εSeq k) / f (lacunaryStep θ t : ℝ) := by
    intro k M
    have hεk : 0 < εSeq k := by positivity
    have hlt : c < Filter.limsup (fun t : ℕ ↦
        f ((lacunaryStep θ t : ℝ) * εSeq k) / f (lacunaryStep θ t : ℝ)) atTop := by
      rw [← lacunaryModulusRatioLimsup_def]
      exact hc_lt (εSeq k) hεk
    have hfr := Filter.frequently_lt_of_lt_limsup
      (isCoboundedUnder_le_lacunaryRatio hf hθ hεk.le) hlt
    obtain ⟨t, htc, htM⟩ := (hfr.and_eventually (eventually_ge_atTop M)).exists
    exact ⟨t, htM, htc.le⟩
  let r : ℕ → ℕ := Nat.rec (hfreq 0 0).choose (fun k prev ↦ (hfreq (k + 1) (prev + 1)).choose)
  have hrmono : StrictMono r := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hfreq (k + 1) (r k + 1)).choose_spec.1
  refine ⟨c, r, hc_pos, hrmono, fun k ↦ ?_⟩
  cases k with
  | zero => exact (hfreq 0 0).choose_spec.2
  | succ k => exact (hfreq (k + 1) (r k + 1)).choose_spec.2

private lemma exists_counterexample_of_not_isThetaCompatibleModulus
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hnot : ¬ IsThetaCompatibleModulus f θ) :
    ∃ x : ℕ → X,
      TendstoLacunaryModulusStat f θ x 0 ∧
      IsLacunaryUniformlyIntegrable θ x ∧
      x ∉ lacunaryModulusCesaroSpace f θ X := by
  classical
  obtain ⟨c, r, hc_pos, hrmono, hrc⟩ :=
    exists_subseq_of_not_isThetaCompatibleModulus hf hθ hnot
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : X := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  let εSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hεSeq_pos : ∀ k : ℕ, 0 < εSeq k := fun k ↦ by positivity
  have hεSeq_le_one : ∀ k : ℕ, εSeq k ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  let x : ℕ → X := fun n ↦
    if h : ∃ k : ℕ, n ∈ lacunaryInterval θ (r k) then εSeq h.choose • u else 0
  have hx_mem : ∀ k n, n ∈ lacunaryInterval θ (r k) → x n = εSeq k • u := by
    intro k n hnk
    have hex : ∃ j : ℕ, n ∈ lacunaryInterval θ (r j) := ⟨k, hnk⟩
    have hj_eq : hex.choose = k := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (hθ.disjoint_lacunaryInterval fun hr_eq ↦ hne (hrmono.injective hr_eq))
        hex.choose_spec hnk
    simp only [x, hex, ↓reduceDIte, hj_eq]
  have hx_bdd : BddAbove (Set.range (fun n ↦ ‖x n‖)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [x]
    split_ifs with hex
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hεSeq_pos hex.choose), hu_norm, mul_one]
      exact hεSeq_le_one hex.choose
    · simp
  have hx_stat : TendstoLacunaryModulusStat f θ x 0 := by
    rw [tendstoLacunaryModulusStat_def]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hεK_lt : εSeq K < ε := by
      have hK1 : 1 / ε < (K : ℝ) + 1 := hK.trans (lt_add_one (K : ℝ))
      exact (one_div_lt (by positivity) hε).mpr hK1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (r K)] with t ht
    have hempty : (lacunaryInterval θ t).filter (fun n ↦ ε < ‖x n - 0‖) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hnt
      rw [sub_zero]
      by_cases hex : ∃ k : ℕ, n ∈ lacunaryInterval θ (r k)
      · obtain ⟨k, hnk⟩ := hex
        have htr : t = r k := by
          by_contra hne
          exact Finset.disjoint_left.mp (hθ.disjoint_lacunaryInterval hne) hnt hnk
        have hKk : K < k := hrmono.lt_iff_lt.mp (htr ▸ ht)
        have hεk_le : εSeq k ≤ εSeq K :=
          one_div_le_one_div_of_le (by positivity)
            (by linarith [show (K : ℝ) ≤ k from Nat.cast_le.mpr hKk.le])
        rw [hx_mem k n hnk, norm_smul, Real.norm_eq_abs, abs_of_pos (hεSeq_pos k), hu_norm,
          mul_one]
        exact not_lt.mpr (hεk_le.trans hεK_lt.le)
      · have hxn : x n = 0 := by simp only [x, hex, ↓reduceDIte]
        rw [hxn, norm_zero]
        exact not_lt.mpr hε.le
    rw [hempty, Finset.card_empty, Nat.cast_zero, hf.map_zero, zero_div]
  refine ⟨x, hx_stat, IsLacunaryUniformlyIntegrable.of_bddAbove_norm hx_bdd, ?_⟩
  rw [mem_lacunaryModulusCesaroSpace_iff]
  rintro ⟨L, hL⟩
  have hL0 : L = 0 :=
    tendstoLacunaryModulusStat_unique hf hθ (hL.tendstoLacunaryModulusStat hf hθ) hx_stat
  subst hL0
  rw [tendstoLacunaryModulusCesaro_def] at hL
  have hsubseq := hL.comp hrmono.tendsto_atTop
  have hge_c : ∀ k : ℕ, c ≤
      f (∑ n ∈ lacunaryInterval θ (r k), ‖x n - 0‖) / f (lacunaryStep θ (r k) : ℝ) := by
    intro k
    have hsum_eq : ∑ n ∈ lacunaryInterval θ (r k), ‖x n - 0‖ =
        (lacunaryStep θ (r k) : ℝ) * εSeq k := by
      have hterm : ∀ n ∈ lacunaryInterval θ (r k), ‖x n - 0‖ = εSeq k := fun n hn ↦ by
        rw [sub_zero, hx_mem k n hn, norm_smul, Real.norm_eq_abs, abs_of_pos (hεSeq_pos k),
          hu_norm, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hθ.card_lacunaryInterval (r k),
        nsmul_eq_mul]
    rw [hsum_eq]
    exact hrc k
  linarith [ge_of_tendsto hsubseq (Eventually.of_forall hge_c)]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

/-- Converse Connor–Khan–Orhan implication for $I_\theta(X)$: in any nontrivial real normed space
$X$, if $S_\theta^f(X) \cap I_\theta(X) \subseteq N_\theta^f(X)$ for a modulus function $f$ and
lacunary sequence $\theta$, then $f$ is $\theta$-compatible. -/
theorem isThetaCompatibleModulus_of_lacunaryModulusStatSpace_inter_subset
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hsub : lacunaryModulusStatSpace f θ X ∩ lacunaryUniformIntegrableSpace θ X ⊆
      lacunaryModulusCesaroSpace f θ X) :
    IsThetaCompatibleModulus f θ := by
  by_contra hnot
  obtain ⟨x, hx_stat, hx_ui, hx_not⟩ :=
    exists_counterexample_of_not_isThetaCompatibleModulus (X := X) hf hθ hnot
  exact hx_not (hsub ⟨mem_lacunaryModulusStatSpace_iff.mpr ⟨0, hx_stat⟩, hx_ui⟩)

/-- Converse Connor–Khan–Orhan implication for step-normalized uniform integrability: in any
nontrivial real normed space $X$, if the intersection of $S_\theta^f(X)$ with
`lacunaryMeanUniformIntegrableSpace θ X` is contained in $N_\theta^f(X)$, then $f$ is
$\theta$-compatible. -/
theorem isThetaCompatibleModulus_of_lacunaryModulusStatSpace_inter_mean_subset
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hsub : lacunaryModulusStatSpace f θ X ∩ lacunaryMeanUniformIntegrableSpace θ X ⊆
      lacunaryModulusCesaroSpace f θ X) :
    IsThetaCompatibleModulus f θ :=
  isThetaCompatibleModulus_of_lacunaryModulusStatSpace_inter_subset (X := X) hf hθ
    ((Set.inter_subset_inter_right _
      (lacunaryUniformIntegrableSpace_subset_meanUniformIntegrableSpace hθ)).trans hsub)

/-- Connor–Khan–Orhan characterization of $\theta$-compatibility via $I_\theta(X)$: in any
nontrivial real normed space $X$, for a modulus function $f$ and lacunary sequence $\theta$,
$S_\theta^f(X) \cap I_\theta(X) \subseteq N_\theta^f(X)$ holds if and only if $f$ is
$\theta$-compatible. -/
theorem lacunaryModulusStatSpace_inter_uniformIntegrable_subset_iff
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ) :
    lacunaryModulusStatSpace f θ X ∩ lacunaryUniformIntegrableSpace θ X ⊆
        lacunaryModulusCesaroSpace f θ X ↔
      IsThetaCompatibleModulus f θ :=
  ⟨isThetaCompatibleModulus_of_lacunaryModulusStatSpace_inter_subset hf hθ,
    lacunaryModulusStatSpace_inter_uniformIntegrable_subset hf hθ⟩

/-- Connor–Khan–Orhan characterization of $\theta$-compatibility via step-normalized uniform
integrability: in any nontrivial real normed space $X$, for a modulus function $f$ and lacunary
sequence $\theta$, `lacunaryModulusStatSpace f θ X ∩ lacunaryMeanUniformIntegrableSpace θ X ⊆
lacunaryModulusCesaroSpace f θ X` holds if and only if $f$ is $\theta$-compatible. -/
theorem lacunaryModulusStatSpace_inter_meanUniformIntegrable_subset_iff
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ) :
    lacunaryModulusStatSpace f θ X ∩ lacunaryMeanUniformIntegrableSpace θ X ⊆
        lacunaryModulusCesaroSpace f θ X ↔
      IsThetaCompatibleModulus f θ :=
  ⟨isThetaCompatibleModulus_of_lacunaryModulusStatSpace_inter_mean_subset hf hθ,
    lacunaryModulusStatSpace_inter_meanUniformIntegrable_subset hf hθ⟩

end ConverseCharacterization

/-! ### Benchmark non-integrability and non-inclusion witnesses -/

/-- The unbounded sequence $n \mapsto (n : \mathbb{R})$ is not step-normalized lacunary mean
uniformly integrable along any lacunary sequence $\theta$. -/
theorem not_isLacunaryMeanUniformlyIntegrable_natCast {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) :
    ¬ IsLacunaryMeanUniformlyIntegrable θ (fun n : ℕ ↦ (n : ℝ)) := by
  intro h
  obtain ⟨M₀, hM₀⟩ := isLacunaryMeanUniformlyIntegrable_iff.mp h (1 / 2) (by norm_num)
  let M : ℝ := max M₀ 1
  have hM_ge : M₀ ≤ M := le_max_left M₀ 1
  have hM_one : 1 ≤ M := le_max_right M₀ 1
  obtain ⟨K, hK⟩ := exists_nat_gt M
  obtain ⟨t, ht⟩ := (hθ.tendsto_atTop.eventually (eventually_ge_atTop K)).exists
  have hlt := hM₀ M hM_ge t
  have hh_pos : (0 : ℝ) < (lacunaryStep θ t : ℝ) := hθ.lacunaryStep_cast_pos t
  have hfilter_eq :
      (lacunaryInterval θ t).filter (fun k : ℕ ↦ M ≤ ‖(k : ℝ)‖) = lacunaryInterval θ t := by
    rw [Finset.filter_eq_self]
    intro k hk
    have hk_gt : K < k := ht.trans_lt (mem_lacunaryInterval_iff θ t k |>.mp hk).1
    have hk_real : (K : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk_gt
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    exact hK.le.trans hk_real.le
  have hsum_ge : (lacunaryStep θ t : ℝ) ≤
      ∑ k ∈ (lacunaryInterval θ t).filter (fun k : ℕ ↦ M ≤ ‖(k : ℝ)‖), ‖(k : ℝ)‖ := by
    rw [hfilter_eq]
    calc (lacunaryStep θ t : ℝ)
        = ∑ _k ∈ lacunaryInterval θ t, (1 : ℝ) := by
          rw [Finset.sum_const, hθ.card_lacunaryInterval t, nsmul_eq_mul, mul_one]
      _ ≤ ∑ k ∈ lacunaryInterval θ t, ‖(k : ℝ)‖ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_gt : K < k := ht.trans_lt (mem_lacunaryInterval_iff θ t k |>.mp hk).1
          rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
          exact hM_one.trans (hK.le.trans (Nat.cast_le.mpr hk_gt.le))
  have hdiv_ge : (1 : ℝ) ≤
      (∑ k ∈ (lacunaryInterval θ t).filter (fun k : ℕ ↦ M ≤ ‖(k : ℝ)‖), ‖(k : ℝ)‖) /
        (lacunaryStep θ t : ℝ) := (one_le_div hh_pos).mpr hsum_ge
  linarith

/-- The unbounded sequence $n \mapsto (n : \mathbb{R})$ is not lacunary uniformly integrable along
any lacunary sequence $\theta$. -/
theorem not_isLacunaryUniformlyIntegrable_natCast {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) :
    ¬ IsLacunaryUniformlyIntegrable θ (fun n : ℕ ↦ (n : ℝ)) :=
  fun h ↦ not_isLacunaryMeanUniformlyIntegrable_natCast hθ
    (h.isLacunaryMeanUniformlyIntegrable hθ)

/-- Because $x \mapsto \ln(x + 1)$ is not $\theta$-compatible for any lacunary sequence $\theta$,
$S_\theta^{\ln(\cdot + 1)}(\mathbb{R}) \cap I_\theta(\mathbb{R})$ is not contained in
$N_\theta^{\ln(\cdot + 1)}(\mathbb{R})$. -/
theorem not_lacunaryModulusStatSpace_log_add_one_inter_subset
    {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) :
    ¬ (lacunaryModulusStatSpace (fun x : ℝ ↦ Real.log (x + 1)) θ ℝ ∩
        lacunaryUniformIntegrableSpace θ ℝ ⊆
      lacunaryModulusCesaroSpace (fun x : ℝ ↦ Real.log (x + 1)) θ ℝ) :=
  fun hsub ↦ not_isThetaCompatibleModulus_log_add_one hθ
    (isThetaCompatibleModulus_of_lacunaryModulusStatSpace_inter_subset
      isModulusFunction_log_add_one hθ hsub)

/-- Explicit intended-domain non-vacuity witness for Theorem 4.3: for the
$\theta$-compatible modulus $f(x) = x^{1/2} + \ln(x + 1)$ and dyadic lacunary sequence
$\theta(r) = 2^r - 1$, the inclusion
$S_\theta^f(\mathbb{R}) \cap I_\theta(\mathbb{R}) \subseteq N_\theta^f(\mathbb{R})$ holds and
contains a non-convergent sequence supported on powers of $2$. -/
theorem exists_nonconvergent_mem_lacunaryModulusStatSpace_inter_ui_real :
    let f : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ) + Real.log (x + 1)
    let θ : ℕ → ℕ := fun r ↦ 2 ^ r - 1
    IsModulusFunction f ∧
      IsThetaCompatibleModulus f θ ∧
      IsLacunaryNatSeq θ ∧
      (lacunaryModulusStatSpace f θ ℝ ∩ lacunaryUniformIntegrableSpace θ ℝ ⊆
        lacunaryModulusCesaroSpace f θ ℝ) ∧
      ∃ x : ℕ → ℝ,
        (¬ ∃ L, Tendsto x atTop (𝓝 L)) ∧
        x ∈ lacunaryModulusStatSpace f θ ℝ ∩ lacunaryUniformIntegrableSpace θ ℝ ∧
        x ∈ lacunaryModulusCesaroSpace f θ ℝ := by
  classical
  intro f θ
  have hf : IsModulusFunction f :=
    isModulus_rpow_add_log_add_one (by norm_num) (by norm_num)
  have hθ : IsLacunaryNatSeq θ := isLacunaryNatSeq_two_pow_sub_one
  have hθcomp : IsThetaCompatibleModulus f θ :=
    isThetaCompatibleModulus_rpow_add_log_add_one (by norm_num) (by norm_num) hθ
  have hsub : lacunaryModulusStatSpace f θ ℝ ∩ lacunaryUniformIntegrableSpace θ ℝ ⊆
      lacunaryModulusCesaroSpace f θ ℝ :=
    lacunaryModulusStatSpace_inter_uniformIntegrable_subset hf hθ hθcomp
  let x : ℕ → ℝ := fun k ↦ if ∃ m : ℕ, 1 ≤ m ∧ k = 2 ^ m then 1 else 0
  have hx_pow : ∀ m : ℕ, 1 ≤ m → x (2 ^ m) = 1 := fun m hm ↦ by
    have hex : ∃ j : ℕ, 1 ≤ j ∧ 2 ^ m = 2 ^ j := ⟨m, hm, rfl⟩
    simp only [x, hex, ↓reduceIte]
  have hx_succ_pow : ∀ m : ℕ, 1 ≤ m → x (2 ^ m + 1) = 0 := fun m hm ↦ by
    have hnot : ¬ ∃ j : ℕ, 1 ≤ j ∧ 2 ^ m + 1 = 2 ^ j := by
      rintro ⟨j, _, hj⟩
      have h2le : 2 ≤ 2 ^ m :=
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have hlt_succ : 2 ^ m + 1 < 2 ^ (m + 1) := by
        rw [Nat.pow_succ, mul_two]
        omega
      have hmj : m < j :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (hj ▸ Nat.lt_succ_self (2 ^ m))
      have hjm : j < m + 1 :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (hj ▸ hlt_succ)
      omega
    simp only [x, hnot, ↓reduceIte]
  have hx_not_conv : ¬ ∃ L, Tendsto x atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hpow_le : ∀ m : ℕ, m ≤ 2 ^ (m + 1) := fun m ↦
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
    have hpow_top : Tendsto (fun m : ℕ ↦ 2 ^ (m + 1)) atTop atTop :=
      tendsto_atTop_mono hpow_le tendsto_id
    have hpow1_top : Tendsto (fun m : ℕ ↦ 2 ^ (m + 1) + 1) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ Nat.le_succ_of_le (hpow_le m)) tendsto_id
    have h1 : Tendsto (fun m : ℕ ↦ x (2 ^ (m + 1))) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun m ↦ (hx_pow (m + 1) (by omega)).symm
    have h0 : Tendsto (fun m : ℕ ↦ x (2 ^ (m + 1) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun m ↦ (hx_succ_pow (m + 1) (by omega)).symm
    have hL1 : L = 1 := tendsto_nhds_unique (hL.comp hpow_top) h1
    have hL0 : L = 0 := tendsto_nhds_unique (hL.comp hpow1_top) h0
    exact one_ne_zero (hL1.symm.trans hL0)
  have hx_bdd : BddAbove (Set.range (fun n ↦ ‖x n‖)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [x]
    split_ifs <;> simp
  have hx_ui : IsLacunaryUniformlyIntegrable θ x :=
    IsLacunaryUniformlyIntegrable.of_bddAbove_norm hx_bdd
  have hsum_one : ∀ r : ℕ, 1 ≤ r → ∑ k ∈ lacunaryInterval θ r, ‖x k - 0‖ = 1 := by
    intro r hr
    have h2le : 2 ≤ 2 ^ r :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    have hmem : 2 ^ r ∈ lacunaryInterval θ r := by
      rw [mem_lacunaryInterval_iff]
      dsimp only [θ]
      rw [Nat.pow_succ, mul_two]
      omega
    refine (Finset.sum_eq_single (2 ^ r) (fun k hk hne ↦ ?_)
      (fun hnot ↦ absurd hmem hnot)).trans ?_
    · have hnot : ¬ ∃ m : ℕ, 1 ≤ m ∧ k = 2 ^ m := by
        rintro ⟨m, _, rfl⟩
        rw [mem_lacunaryInterval_iff] at hk
        dsimp only [θ] at hk
        have h1_pow_r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have h1_pow_succ : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
        have hrm : r ≤ m :=
          (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
        have hmr : m < r + 1 :=
          (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
        exact hne (congrArg (2 ^ ·) (by omega))
      have hxk : x k = 0 := by simp only [x, hnot, ↓reduceIte]
      rw [sub_zero, hxk, norm_zero]
    · rw [sub_zero, hx_pow r hr, norm_one]
  have hunb : IsUnboundedModulus f :=
    isUnboundedModulus_of_isThetaCompatibleModulus hf hθ hθcomp
  have hlim : Tendsto (fun r : ℕ ↦ f 1 / f (lacunaryStep θ r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (hunb.tendsto_atTop.comp hθ.tendsto_lacunaryStep_cast_atTop)
  have hx_cesaro : TendstoLacunaryModulusCesaro f θ x 0 := by
    rw [tendstoLacunaryModulusCesaro_def]
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [hsum_one r hr]
  have hx_stat : TendstoLacunaryModulusStat f θ x 0 :=
    hx_cesaro.tendstoLacunaryModulusStat hf hθ
  exact ⟨hf, hθcomp, hθ, hsub, x, hx_not_conv,
    ⟨mem_lacunaryModulusStatSpace_iff.mpr ⟨0, hx_stat⟩,
     mem_lacunaryUniformIntegrableSpace_iff.mpr hx_ui⟩,
    mem_lacunaryModulusCesaroSpace_iff.mpr ⟨0, hx_cesaro⟩⟩

end Papers.arxiv_2302_10218
