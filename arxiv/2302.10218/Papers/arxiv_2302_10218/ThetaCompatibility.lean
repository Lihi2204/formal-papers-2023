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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Lacunary Convergence vs. Modulus-Modulated Lacunary Convergence

This module formalizes Section 3 of María del Pilar Romero de la Rosa,
*"On lacunary statistical convergence and lacunary strong Cesàro convergence by moduli"*
(`arXiv:2302.10218v1`), characterizing when lacunary $f$-statistical convergence and lacunary
$f$-strong Cesàro convergence coincide with their unmodulated lacunary counterparts along a fixed
lacunary sequence $\theta = (k_r)_{r \ge 0}$.

Specifically, for a Nakano–Maddox modulus function $f$ and a lacunary sequence $\theta$:
- For every seminormed abelian group $X$, $N_\theta^f(X) \subseteq N_\theta(X)$ and
  $S_\theta^f(X) \subseteq S_\theta(X)$, and in any normed abelian group $X$ both lacunary
  $f$-statistical and lacunary $f$-strong Cesàro limits are unique;
- If $f$ is $\theta$-compatible (and in particular if $f$ is compatible), then
  $S_\theta(X) = S_\theta^f(X)$ and $N_\theta^f(X) = N_\theta(X)$ in every seminormed abelian
  group $X$;
- Conversely, in any non-trivial normed abelian group $X$, if $S_\theta(X) = S_\theta^f(X)$ or
  $N_\theta(X) = N_\theta^f(X)$, a sparse lacunary block-indicator construction forces $f$ to be
  $\theta$-compatible, resolving the question of Bhardwaj and Dhawan (`S_\theta^f = S_\theta` if
  and only if $f$ is $\theta$-compatible, and likewise `N_\theta^f = N_\theta` if and only if $f$
  is $\theta$-compatible).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2302_10218`:

* **General inclusions and limit uniqueness**:
  `TendstoLacunaryModulusCesaro.tendstoLacunaryCesaro`,
  `lacunaryModulusCesaroSpace_subset_lacunaryCesaroSpace`,
  `TendstoLacunaryModulusStat.tendstoLacunaryStat`,
  `lacunaryModulusStatSpace_subset_lacunaryStatSpace`,
  `TendstoLacunaryModulusStat.unique`, `TendstoLacunaryModulusCesaro.unique`.
* **Sufficiency of $\theta$-compatibility and compatibility**:
  `tendstoLacunaryModulusStat_of_tendstoLacunaryStat`,
  `tendstoLacunaryModulusStat_iff_tendstoLacunaryStat`,
  `lacunaryStatSpace_eq_lacunaryModulusStatSpace_of_isThetaCompatibleModulus`,
  `tendstoLacunaryModulusCesaro_of_tendstoLacunaryCesaro`,
  `tendstoLacunaryModulusCesaro_iff_tendstoLacunaryCesaro`,
  `lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_of_isThetaCompatibleModulus`,
  `lacunaryStatSpace_eq_lacunaryModulusStatSpace_of_isCompatibleModulus`,
  `lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_of_isCompatibleModulus`.
* **Necessity of $\theta$-compatibility and Bhardwaj–Dhawan equivalence**:
  `isThetaCompatibleModulus_of_lacunaryStatSpace_eq`,
  `isThetaCompatibleModulus_of_lacunaryCesaroSpace_eq`,
  `lacunaryModulusStatSpace_eq_lacunaryStatSpace_iff`,
  `lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_iff`,
  `lacunaryModulusStatSpace_log_add_one_ssubset_lacunaryStatSpace`,
  `lacunaryModulusCesaroSpace_lambertW_ssubset_lacunaryCesaroSpace`,
  `exists_nonconvergent_mem_lacunaryModulusSpaces_real`.

## Source correspondence

* `main.tex` (`arXiv:2302.10218v1`, Section 3 `\label{secciontres}`,
  lines 200–327):
  - Introductory compatibility remarks and Bhardwaj–Dhawan equivalence (`main.tex` lines 203–207):
    `lacunaryStatSpace_eq_lacunaryModulusStatSpace_of_isCompatibleModulus`,
    `lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_of_isCompatibleModulus`,
    `lacunaryModulusStatSpace_eq_lacunaryStatSpace_iff`,
    `lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_iff`.
  - Theorem 3.1 (`\label{proposicion}`, `main.tex` lines 213–231) and statistical inclusion
    (`main.tex` line 242):
    `TendstoLacunaryModulusCesaro.tendstoLacunaryCesaro`,
    `lacunaryModulusCesaroSpace_subset_lacunaryCesaroSpace`,
    `TendstoLacunaryModulusStat.tendstoLacunaryStat`,
    `lacunaryModulusStatSpace_subset_lacunaryStatSpace`,
    `TendstoLacunaryModulusStat.unique`, `TendstoLacunaryModulusCesaro.unique`.
  - Theorem 3.2 (`\label{propo1}`, `main.tex` lines 237–260):
    `tendstoLacunaryModulusStat_of_tendstoLacunaryStat`,
    `tendstoLacunaryModulusStat_iff_tendstoLacunaryStat`,
    `lacunaryStatSpace_eq_lacunaryModulusStatSpace_of_isThetaCompatibleModulus`.
  - Theorem 3.3 (`\label{propo2}`, `main.tex` lines 265–282):
    `tendstoLacunaryModulusCesaro_of_tendstoLacunaryCesaro`,
    `tendstoLacunaryModulusCesaro_iff_tendstoLacunaryCesaro`,
    `lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_of_isThetaCompatibleModulus`.
  - Theorem 3.4 (`\label{reciproco}`, `main.tex` lines 288–326):
    `isThetaCompatibleModulus_of_lacunaryStatSpace_eq`,
    `isThetaCompatibleModulus_of_lacunaryCesaroSpace_eq`.
  - Intended-domain non-vacuity witness for Theorems 3.1–3.4:
    `exists_nonconvergent_mem_lacunaryModulusSpaces_real`.
-/

public section

open Filter Finset Set PaperLib.SequenceSpace
open scoped Topology

namespace Papers.arxiv_2302_10218

/-! ### General inclusions $N_\theta^f \subseteq N_\theta$, $S_\theta^f \subseteq S_\theta$, and
uniqueness of limits -/

section InclusionsAndUniqueness

private lemma tendsto_div_lacunaryStep_zero_of_tendsto_modulus_div_zero
    {f : ℝ → ℝ} {θ : ℕ → ℕ} (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    {A : ℕ → ℝ} (hA : ∀ t, 0 ≤ A t)
    (hlim : Tendsto (fun t : ℕ ↦ f (A t) / f (lacunaryStep θ t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ A t / (lacunaryStep θ t : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun t ↦
      ha.trans_le (div_nonneg (hA t) (hθ.lacunaryStep_cast_pos t).le),
    fun δ hδ ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_nat_gt (1 / δ)
  have hp_pos : (0 : ℝ) < p := (one_div_pos.mpr hδ).trans hp
  have hinv_lt : 1 / (p : ℝ) < δ := (one_div_lt hp_pos hδ).mpr hp
  filter_upwards [hlim.eventually (Iio_mem_nhds (one_div_pos.mpr hp_pos))] with t hft
  have ht_pos : (0 : ℝ) < (lacunaryStep θ t : ℝ) := hθ.lacunaryStep_cast_pos t
  have hlt_inv : A t / (lacunaryStep θ t : ℝ) < 1 / (p : ℝ) := by
    by_contra hge
    have hle_mul : (lacunaryStep θ t : ℝ) ≤ (p : ℝ) * A t := by
      have h1 : 1 / (p : ℝ) ≤ A t / (lacunaryStep θ t : ℝ) := not_lt.mp hge
      rw [div_le_div_iff₀ hp_pos ht_pos, one_mul, mul_comm] at h1
      exact h1
    have hft_le : f (lacunaryStep θ t : ℝ) ≤ (p : ℝ) * f (A t) :=
      (hf.mono ht_pos.le hle_mul).trans (hf.natMul_le p (hA t))
    have hge_f : 1 / (p : ℝ) ≤ f (A t) / f (lacunaryStep θ t : ℝ) := by
      rw [div_le_div_iff₀ hp_pos (hf.pos ht_pos), one_mul, mul_comm]
      exact hft_le
    exact (not_le_of_gt hft hge_f).elim
  exact hlt_inv.trans hinv_lt

section SeminormedInclusions

variable {X : Type*} [SeminormedAddCommGroup X]

/-- In a seminormed abelian group $X$, every lacunary $f$-strong Cesàro limit along a lacunary
sequence $\theta$ for a modulus function $f$ is a strong lacunary Cesàro limit along $\theta$. -/
theorem TendstoLacunaryModulusCesaro.tendstoLacunaryCesaro
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (h : TendstoLacunaryModulusCesaro f θ x L) :
    TendstoLacunaryCesaro θ x L := by
  rw [tendstoLacunaryCesaro_def]
  rw [tendstoLacunaryModulusCesaro_def] at h
  exact tendsto_div_lacunaryStep_zero_of_tendsto_modulus_div_zero hf hθ
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h

/-- For every modulus function $f$, lacunary sequence $\theta$, and seminormed abelian group $X$,
$N_\theta^f(X) \subseteq N_\theta(X)$. -/
theorem lacunaryModulusCesaroSpace_subset_lacunaryCesaroSpace
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ) :
    lacunaryModulusCesaroSpace f θ X ⊆ lacunaryCesaroSpace θ X := by
  intro x hx
  obtain ⟨L, hL⟩ := mem_lacunaryModulusCesaroSpace_iff.mp hx
  exact (mem_lacunaryCesaroSpace_iff θ x).mpr ⟨L, hL.tendstoLacunaryCesaro hf hθ⟩

/-- In a seminormed abelian group $X$, every lacunary $f$-statistical limit along a lacunary
sequence $\theta$ for a modulus function $f$ is a lacunary statistical limit along $\theta$. -/
theorem TendstoLacunaryModulusStat.tendstoLacunaryStat
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (h : TendstoLacunaryModulusStat f θ x L) :
    TendstoLacunaryStat θ x L := by
  rw [tendstoLacunaryStat_def]
  rw [tendstoLacunaryModulusStat_def] at h
  exact fun ε hε ↦ tendsto_div_lacunaryStep_zero_of_tendsto_modulus_div_zero hf hθ
    (fun _ ↦ Nat.cast_nonneg _) (h ε hε)

/-- For every modulus function $f$, lacunary sequence $\theta$, and seminormed abelian group $X$,
$S_\theta^f(X) \subseteq S_\theta(X)$. -/
theorem lacunaryModulusStatSpace_subset_lacunaryStatSpace
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ) :
    lacunaryModulusStatSpace f θ X ⊆ lacunaryStatSpace θ X := by
  intro x hx
  obtain ⟨L, hL⟩ := mem_lacunaryModulusStatSpace_iff.mp hx
  exact (mem_lacunaryStatSpace_iff θ x).mpr ⟨L, hL.tendstoLacunaryStat hf hθ⟩

end SeminormedInclusions

section NormedUniqueness

variable {X : Type*} [NormedAddCommGroup X]

/-- In a normed abelian group $X$, lacunary $f$-statistical limits along a lacunary sequence
$\theta$ are unique for any modulus function $f$. -/
theorem TendstoLacunaryModulusStat.unique
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L₁ L₂ : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (h₁ : TendstoLacunaryModulusStat f θ x L₁)
    (h₂ : TendstoLacunaryModulusStat f θ x L₂) :
    L₁ = L₂ :=
  (h₁.tendstoLacunaryStat hf hθ).unique hθ (h₂.tendstoLacunaryStat hf hθ)

/-- In a normed abelian group $X$, lacunary $f$-strong Cesàro limits along a lacunary sequence
$\theta$ are unique for any modulus function $f$. -/
theorem TendstoLacunaryModulusCesaro.unique
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L₁ L₂ : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (h₁ : TendstoLacunaryModulusCesaro f θ x L₁)
    (h₂ : TendstoLacunaryModulusCesaro f θ x L₂) :
    L₁ = L₂ :=
  (h₁.tendstoLacunaryCesaro hf hθ).unique hθ (h₂.tendstoLacunaryCesaro hf hθ)

end NormedUniqueness

end InclusionsAndUniqueness

/-! ### Sufficiency of $\theta$-compatibility and compatibility -/

section ForwardThetaCompatibility

private lemma tendsto_modulus_div_zero_of_tendsto_div_lacunaryStep_zero
    {f : ℝ → ℝ} {θ : ℕ → ℕ} (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ) {A : ℕ → ℝ} (hA : ∀ t, 0 ≤ A t)
    (hlim : Tendsto (fun t : ℕ ↦ A t / (lacunaryStep θ t : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ f (A t) / f (lacunaryStep θ t : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun t ↦
      ha.trans_le (div_nonneg (hf.nonneg (hA t)) (hf.nonneg (hθ.lacunaryStep_cast_pos t).le)),
    fun δ hδ ↦ ?_⟩
  obtain ⟨ε', hε', hev₁⟩ := (isThetaCompatibleModulus_iff_eventually hf hθ).mp hcomp δ hδ
  filter_upwards [hev₁, hlim.eventually (Iio_mem_nhds hε')] with t h1 h2
  have ht_pos : (0 : ℝ) < (lacunaryStep θ t : ℝ) := hθ.lacunaryStep_cast_pos t
  have hAt_le : A t ≤ (lacunaryStep θ t : ℝ) * ε' := by linarith [(div_lt_iff₀ ht_pos).mp h2]
  exact (div_le_div_of_nonneg_right (hf.mono (hA t) hAt_le) (hf.nonneg ht_pos.le)).trans_lt h1

variable {X : Type*} [SeminormedAddCommGroup X]

/-- For a $\theta$-compatible modulus function $f$ along a lacunary sequence $\theta$, every
lacunary statistical limit in a seminormed abelian group $X$ is a lacunary $f$-statistical
limit. -/
theorem tendstoLacunaryModulusStat_of_tendstoLacunaryStat
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ) (h : TendstoLacunaryStat θ x L) :
    TendstoLacunaryModulusStat f θ x L := by
  rw [tendstoLacunaryModulusStat_def]
  rw [tendstoLacunaryStat_def] at h
  exact fun ε hε ↦ tendsto_modulus_div_zero_of_tendsto_div_lacunaryStep_zero hf hθ hcomp
    (fun _ ↦ Nat.cast_nonneg _) (h ε hε)

/-- For a $\theta$-compatible modulus function $f$ along a lacunary sequence $\theta$, lacunary
$f$-statistical convergence to $L$ in a seminormed abelian group $X$ is equivalent to lacunary
statistical convergence to $L$. -/
theorem tendstoLacunaryModulusStat_iff_tendstoLacunaryStat
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ) :
    TendstoLacunaryModulusStat f θ x L ↔ TendstoLacunaryStat θ x L :=
  ⟨fun h ↦ h.tendstoLacunaryStat hf hθ,
    tendstoLacunaryModulusStat_of_tendstoLacunaryStat hf hθ hcomp⟩

/-- For a $\theta$-compatible modulus function $f$ and lacunary sequence $\theta$,
$S_\theta(X) = S_\theta^f(X)$ in every seminormed abelian group $X$. -/
theorem lacunaryStatSpace_eq_lacunaryModulusStatSpace_of_isThetaCompatibleModulus
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ) :
    lacunaryStatSpace θ X = lacunaryModulusStatSpace f θ X :=
  Set.Subset.antisymm
    (fun x hx ↦ by
      obtain ⟨L, hL⟩ := (mem_lacunaryStatSpace_iff θ x).mp hx
      exact mem_lacunaryModulusStatSpace_iff.mpr
        ⟨L, tendstoLacunaryModulusStat_of_tendstoLacunaryStat hf hθ hcomp hL⟩)
    (lacunaryModulusStatSpace_subset_lacunaryStatSpace hf hθ)

/-- For a $\theta$-compatible modulus function $f$ along a lacunary sequence $\theta$, every
strong lacunary Cesàro limit in a seminormed abelian group $X$ is a lacunary $f$-strong Cesàro
limit. -/
theorem tendstoLacunaryModulusCesaro_of_tendstoLacunaryCesaro
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ) (h : TendstoLacunaryCesaro θ x L) :
    TendstoLacunaryModulusCesaro f θ x L := by
  rw [tendstoLacunaryModulusCesaro_def]
  rw [tendstoLacunaryCesaro_def] at h
  exact tendsto_modulus_div_zero_of_tendsto_div_lacunaryStep_zero hf hθ hcomp
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h

/-- For a $\theta$-compatible modulus function $f$ along a lacunary sequence $\theta$, lacunary
$f$-strong Cesàro convergence to $L$ in a seminormed abelian group $X$ is equivalent to strong
lacunary Cesàro convergence to $L$. -/
theorem tendstoLacunaryModulusCesaro_iff_tendstoLacunaryCesaro
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ) :
    TendstoLacunaryModulusCesaro f θ x L ↔ TendstoLacunaryCesaro θ x L :=
  ⟨fun h ↦ h.tendstoLacunaryCesaro hf hθ,
    tendstoLacunaryModulusCesaro_of_tendstoLacunaryCesaro hf hθ hcomp⟩

/-- For a $\theta$-compatible modulus function $f$ and lacunary sequence $\theta$,
$N_\theta^f(X) = N_\theta(X)$ in every seminormed abelian group $X$. -/
theorem lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_of_isThetaCompatibleModulus
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ) :
    lacunaryModulusCesaroSpace f θ X = lacunaryCesaroSpace θ X :=
  Set.Subset.antisymm
    (lacunaryModulusCesaroSpace_subset_lacunaryCesaroSpace hf hθ)
    (fun x hx ↦ by
      obtain ⟨L, hL⟩ := (mem_lacunaryCesaroSpace_iff θ x).mp hx
      exact mem_lacunaryModulusCesaroSpace_iff.mpr
        ⟨L, tendstoLacunaryModulusCesaro_of_tendstoLacunaryCesaro hf hθ hcomp hL⟩)

/-- For a compatible modulus function $f$ and any lacunary sequence $\theta$,
$S_\theta(X) = S_\theta^f(X)$ in every seminormed abelian group $X$. -/
theorem lacunaryStatSpace_eq_lacunaryModulusStatSpace_of_isCompatibleModulus
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsCompatibleModulus f) :
    lacunaryStatSpace θ X = lacunaryModulusStatSpace f θ X :=
  lacunaryStatSpace_eq_lacunaryModulusStatSpace_of_isThetaCompatibleModulus hf hθ
    (isThetaCompatibleModulus_of_isCompatibleModulus hf hθ hcomp)

/-- For a compatible modulus function $f$ and any lacunary sequence $\theta$,
$N_\theta^f(X) = N_\theta(X)$ in every seminormed abelian group $X$. -/
theorem lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_of_isCompatibleModulus
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsCompatibleModulus f) :
    lacunaryModulusCesaroSpace f θ X = lacunaryCesaroSpace θ X :=
  lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_of_isThetaCompatibleModulus hf hθ
    (isThetaCompatibleModulus_of_isCompatibleModulus hf hθ hcomp)

end ForwardThetaCompatibility

/-! ### Necessity of $\theta$-compatibility and Bhardwaj–Dhawan equivalence -/

section ConverseThetaCompatibility

private lemma exists_block_params_of_not_isThetaCompatibleModulus
    {f : ℝ → ℝ} {θ : ℕ → ℕ} (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hnot : ¬ IsThetaCompatibleModulus f θ) :
    ∃ (c : ℝ) (r n : ℕ → ℕ), 0 < c ∧
      StrictMono r ∧
      (∀ k : ℕ, 1 ≤ n k) ∧
      (∀ k : ℕ, n k < lacunaryStep θ (r k)) ∧
      (∀ k : ℕ, (lacunaryStep θ (r k) : ℝ) * (1 / ((k : ℝ) + 2)) < (n k : ℝ)) ∧
      (∀ k : ℕ, (n k : ℝ) ≤ (lacunaryStep θ (r k) : ℝ) * (1 / ((k : ℝ) + 2)) + 1) ∧
      (∀ k : ℕ, c ≤ f ((lacunaryStep θ (r k) : ℝ) * (1 / ((k : ℝ) + 2))) /
        f (lacunaryStep θ (r k) : ℝ)) := by
  obtain ⟨c, hc_pos, hc_lt⟩ :=
    exists_pos_lt_lacunaryModulusRatioLimsup_of_not_thetaCompatible hf hθ hnot
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  have h1_sub_pos : ∀ k : ℕ, 0 < 1 - ε k := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hε_le : ε k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  have hstep : ∀ (k M : ℕ), ∃ t ≥ M,
      0 < (lacunaryStep θ t : ℝ) * (1 - ε k) - 1 ∧
      c ≤ f ((lacunaryStep θ t : ℝ) * ε k) / f (lacunaryStep θ t : ℝ) := by
    intro k M
    have hlt_lim : c < Filter.limsup
        (fun t : ℕ ↦ f ((lacunaryStep θ t : ℝ) * ε k) / f (lacunaryStep θ t : ℝ)) atTop := by
      rw [← lacunaryModulusRatioLimsup_def]
      exact hc_lt (ε k) (hε_pos k)
    have hfreq : ∃ᶠ t : ℕ in atTop,
        c < f ((lacunaryStep θ t : ℝ) * ε k) / f (lacunaryStep θ t : ℝ) :=
      frequently_lt_of_lt_limsup (isCoboundedUnder_le_lacunaryRatio hf hθ (hε_pos k).le) hlt_lim
    have hev_step : ∀ᶠ t : ℕ in atTop, 0 < (lacunaryStep θ t : ℝ) * (1 - ε k) - 1 := by
      have hmul_top : Tendsto (fun t : ℕ ↦ (lacunaryStep θ t : ℝ) * (1 - ε k)) atTop atTop :=
        hθ.tendsto_lacunaryStep_cast_atTop.atTop_mul_const (h1_sub_pos k)
      exact (hmul_top.eventually_gt_atTop 1).mono fun _ ht ↦ sub_pos.mpr ht
    obtain ⟨t, htc, htM, hts⟩ :=
      (hfreq.and_eventually ((eventually_ge_atTop M).and hev_step)).exists
    exact ⟨t, htM, hts, htc.le⟩
  let r : ℕ → ℕ := Nat.rec (hstep 0 0).choose (fun k prev ↦ (hstep (k + 1) (prev + 1)).choose)
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hstep (k + 1) (r k + 1)).choose_spec.1
  have hr_ineq : ∀ k : ℕ, 0 < (lacunaryStep θ (r k) : ℝ) * (1 - ε k) - 1 := by
    intro k
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2.1
    | succ k => exact (hstep (k + 1) (r k + 1)).choose_spec.2.1
  have hr_ratio : ∀ k : ℕ,
      c ≤ f ((lacunaryStep θ (r k) : ℝ) * ε k) / f (lacunaryStep θ (r k) : ℝ) := by
    intro k
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2.2
    | succ k => exact (hstep (k + 1) (r k + 1)).choose_spec.2.2
  let n : ℕ → ℕ := fun k ↦ ⌊(lacunaryStep θ (r k) : ℝ) * ε k⌋₊ + 1
  have hn_one : ∀ k : ℕ, 1 ≤ n k := fun _ ↦ Nat.le_add_left 1 _
  have hn_gt : ∀ k : ℕ, (lacunaryStep θ (r k) : ℝ) * ε k < (n k : ℝ) := fun k ↦ by
    dsimp only [n]
    rw [Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  have hn_le : ∀ k : ℕ, (n k : ℝ) ≤ (lacunaryStep θ (r k) : ℝ) * ε k + 1 := fun k ↦ by
    dsimp only [n]
    rw [Nat.cast_add_one]
    exact add_le_add_left
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hε_pos k).le)) 1
  have hn_lt : ∀ k : ℕ, n k < lacunaryStep θ (r k) := fun k ↦ by
    have hcast : (n k : ℝ) < (lacunaryStep θ (r k) : ℝ) := by
      linarith [hn_le k, hr_ineq k]
    exact Nat.cast_lt.mp hcast
  exact ⟨c, r, n, hc_pos, hr_mono, hn_one, hn_lt, hn_gt, hn_le, hr_ratio⟩

private lemma tendstoLacunaryCesaro_of_block_sums
    {X : Type*} [SeminormedAddCommGroup X] {θ r n : ℕ → ℕ} {x : ℕ → X} {x₀ : X}
    (hθ : IsLacunaryNatSeq θ) (hr_mono : StrictMono r)
    (hn_le : ∀ k : ℕ, (n k : ℝ) ≤ (lacunaryStep θ (r k) : ℝ) * (1 / ((k : ℝ) + 2)) + 1)
    (hsum_rk : ∀ k : ℕ, ∑ l ∈ lacunaryInterval θ (r k), ‖x l - 0‖ = (n k : ℝ) * ‖x₀‖)
    (hsum_off : ∀ t : ℕ, (¬ ∃ k : ℕ, t = r k) → ∑ l ∈ lacunaryInterval θ t, ‖x l - 0‖ = 0) :
    TendstoLacunaryCesaro θ x 0 := by
  have hsubseq_zero : Tendsto
      (fun k : ℕ ↦ (n k : ℝ) * ‖x₀‖ / (lacunaryStep θ (r k) : ℝ)) atTop (𝓝 0) := by
    have hbound_zero : Tendsto
        (fun k : ℕ ↦ (((k : ℝ) + 2)⁻¹ + (lacunaryStep θ (r k) : ℝ)⁻¹) * ‖x₀‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun k : ℕ ↦ (lacunaryStep θ (r k) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (hθ.tendsto_lacunaryStep_cast_atTop.comp hr_mono.tendsto_atTop)
      simpa only [zero_add, zero_mul] using (h1.add h2).mul_const ‖x₀‖
    refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) hbound_zero
    have hpos : (0 : ℝ) < (lacunaryStep θ (r k) : ℝ) := hθ.lacunaryStep_cast_pos (r k)
    calc (n k : ℝ) * ‖x₀‖ / (lacunaryStep θ (r k) : ℝ)
        = ((n k : ℝ) / (lacunaryStep θ (r k) : ℝ)) * ‖x₀‖ := by ring
      _ ≤ (((lacunaryStep θ (r k) : ℝ) * (1 / ((k : ℝ) + 2)) + 1) /
            (lacunaryStep θ (r k) : ℝ)) * ‖x₀‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hn_le k) hpos.le) (norm_nonneg _)
      _ = (((k : ℝ) + 2)⁻¹ + (lacunaryStep θ (r k) : ℝ)⁻¹) * ‖x₀‖ := by
          rw [add_div, mul_div_cancel_left₀ _ hpos.ne']
          simp only [one_div]
  rw [tendstoLacunaryCesaro_def, tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun t ↦
      ha.trans_le (div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (hθ.lacunaryStep_cast_pos t).le),
    fun δ hδ ↦ ?_⟩
  obtain ⟨K, hK⟩ := (hsubseq_zero.eventually (Iio_mem_nhds hδ)).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (r K)] with t ht
  by_cases hmem : ∃ k : ℕ, t = r k
  · obtain ⟨k, rfl⟩ := hmem
    rw [hsum_rk k]
    exact hK k (hr_mono.le_iff_le.mp ht)
  · rw [hsum_off t hmem, zero_div]
    exact hδ

private lemma exists_mem_lacunaryCesaroSpace_not_mem_modulusSpaces
    {X : Type*} [NormedAddCommGroup X] [Nontrivial X] {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hnot : ¬ IsThetaCompatibleModulus f θ) :
    ∃ x : ℕ → X, x ∈ lacunaryCesaroSpace θ X ∧
      x ∉ lacunaryModulusStatSpace f θ X ∧
      x ∉ lacunaryModulusCesaroSpace f θ X := by
  classical
  obtain ⟨c, r, n, hc_pos, hr_mono, _, hn_lt, hn_gt, hn_le, hr_ratio⟩ :=
    exists_block_params_of_not_isThetaCompatibleModulus hf hθ hnot
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let A : ℕ → Finset ℕ := fun k ↦ Finset.Ioc (θ (r k + 1) - n k) (θ (r k + 1))
  have hA_sub : ∀ k : ℕ, A k ⊆ lacunaryInterval θ (r k) := fun k l hl ↦ by
    rw [Finset.mem_Ioc] at hl
    rw [mem_lacunaryInterval_iff]
    have hstep := hn_lt k
    rw [lacunaryStep_apply] at hstep
    have hmono := hθ.monotone (Nat.le_succ (r k))
    omega
  have hA_card : ∀ k : ℕ, (A k).card = n k := fun k ↦ by
    dsimp only [A]
    rw [Nat.card_Ioc]
    have hstep := hn_lt k
    rw [lacunaryStep_apply] at hstep
    omega
  let x : ℕ → X := fun l ↦ if ∃ k : ℕ, l ∈ A k then x₀ else 0
  have hx_on_A : ∀ k l, l ∈ A k → x l = x₀ := fun k l hl ↦
    ite_eq_left_iff.mpr fun hno ↦ absurd ⟨k, hl⟩ hno
  have hx_off_A : ∀ k l, l ∈ lacunaryInterval θ (r k) → l ∉ A k → x l = 0 := by
    intro k l hl hnotA
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨j, hlj⟩
    have hjk : j = k := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (hθ.disjoint_lacunaryInterval (hr_mono.injective.ne hne)) (hA_sub j hlj) hl
    subst hjk
    exact absurd hlj hnotA
  have hsum_rk : ∀ k : ℕ,
      ∑ l ∈ lacunaryInterval θ (r k), ‖x l - 0‖ = (n k : ℝ) * ‖x₀‖ := by
    intro k
    rw [← Finset.sum_subset (hA_sub k) fun l hl hnotA ↦ by
      rw [hx_off_A k l hl hnotA, sub_zero, norm_zero]]
    calc ∑ l ∈ A k, ‖x l - 0‖
        = ∑ _l ∈ A k, ‖x₀‖ :=
          Finset.sum_congr rfl fun l hl ↦ by rw [hx_on_A k l hl, sub_zero]
      _ = (n k : ℝ) * ‖x₀‖ := by
          rw [Finset.sum_const, hA_card k, nsmul_eq_mul]
  have hsum_off : ∀ t : ℕ, (¬ ∃ k : ℕ, t = r k) →
      ∑ l ∈ lacunaryInterval θ t, ‖x l - 0‖ = 0 := by
    intro t ht
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hxl : x l = 0 := by
      refine ite_eq_right_iff.mpr ?_
      rintro ⟨k, hlk⟩
      exact False.elim (Finset.disjoint_left.mp
        (hθ.disjoint_lacunaryInterval fun h ↦ ht ⟨k, h⟩) hl (hA_sub k hlk))
    rw [hxl, sub_zero, norm_zero]
  have hx_cesaro : TendstoLacunaryCesaro θ x 0 :=
    tendstoLacunaryCesaro_of_block_sums hθ hr_mono hn_le hsum_rk hsum_off
  have hnot_stat : x ∉ lacunaryModulusStatSpace f θ X := by
    rw [mem_lacunaryModulusStatSpace_iff]
    rintro ⟨L, hL⟩
    have hL0 : L = 0 :=
      (hL.tendstoLacunaryStat hf hθ).unique hθ (hx_cesaro.tendstoLacunaryStat hθ)
    subst hL0
    let η : ℝ := ‖x₀‖ / 2
    have hη : 0 < η := half_pos hx₀_pos
    have hsubseq : Tendsto (fun k : ℕ ↦
        f (((lacunaryInterval θ (r k)).filter (fun l ↦ η < ‖x l - 0‖)).card : ℝ) /
          f (lacunaryStep θ (r k) : ℝ)) atTop (𝓝 0) :=
      ((tendstoLacunaryModulusStat_def f θ x 0).mp hL η hη).comp hr_mono.tendsto_atTop
    have hge_c : ∀ k : ℕ, c ≤
        f (((lacunaryInterval θ (r k)).filter (fun l ↦ η < ‖x l - 0‖)).card : ℝ) /
          f (lacunaryStep θ (r k) : ℝ) := by
      intro k
      have hsub_filt : A k ⊆ (lacunaryInterval θ (r k)).filter (fun l ↦ η < ‖x l - 0‖) := by
        intro l hl
        rw [Finset.mem_filter]
        refine ⟨hA_sub k hl, ?_⟩
        rw [hx_on_A k l hl, sub_zero]
        exact half_lt_self hx₀_pos
      have hn_le_card : (n k : ℝ) ≤
          (((lacunaryInterval θ (r k)).filter (fun l ↦ η < ‖x l - 0‖)).card : ℝ) := by
        exact_mod_cast (hA_card k ▸ Finset.card_le_card hsub_filt)
      have harg_le : (lacunaryStep θ (r k) : ℝ) * (1 / ((k : ℝ) + 2)) ≤
          (((lacunaryInterval θ (r k)).filter (fun l ↦ η < ‖x l - 0‖)).card : ℝ) :=
        (hn_gt k).le.trans hn_le_card
      exact (hr_ratio k).trans
        (div_le_div_of_nonneg_right (hf.mono (by positivity) harg_le)
          (hf.nonneg (hθ.lacunaryStep_cast_pos (r k)).le))
    linarith [ge_of_tendsto hsubseq (Eventually.of_forall hge_c)]
  have hnot_cesaro : x ∉ lacunaryModulusCesaroSpace f θ X := by
    rw [mem_lacunaryModulusCesaroSpace_iff]
    rintro ⟨L, hL⟩
    have hL0 : L = 0 := (hL.tendstoLacunaryCesaro hf hθ).unique hθ hx_cesaro
    subst hL0
    have hsubseq : Tendsto (fun k : ℕ ↦
        f ((n k : ℝ) * ‖x₀‖) / f (lacunaryStep θ (r k) : ℝ)) atTop (𝓝 0) := by
      refine (((tendstoLacunaryModulusCesaro_def f θ x 0).mp hL).comp
        hr_mono.tendsto_atTop).congr fun k ↦ ?_
      simp only [Function.comp_apply, hsum_rk k]
    let M : ℕ := ⌊1 / ‖x₀‖⌋₊ + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
    have h1_lt_Mx : 1 < (M : ℝ) * ‖x₀‖ := by
      have hgt : 1 / ‖x₀‖ < (M : ℝ) := by
        dsimp only [M]
        rw [Nat.cast_add_one]
        exact Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hx₀_pos).mp hgt
    have hge_cM : ∀ k : ℕ, c / (M : ℝ) ≤
        f ((n k : ℝ) * ‖x₀‖) / f (lacunaryStep θ (r k) : ℝ) := by
      intro k
      have hfn_le : f (n k : ℝ) ≤ (M : ℝ) * f ((n k : ℝ) * ‖x₀‖) := by
        have hnk_le : (n k : ℝ) ≤ (M : ℝ) * ((n k : ℝ) * ‖x₀‖) := by
          calc (n k : ℝ) = (n k : ℝ) * 1 := (mul_one _).symm
            _ ≤ (n k : ℝ) * ((M : ℝ) * ‖x₀‖) :=
                mul_le_mul_of_nonneg_left h1_lt_Mx.le (Nat.cast_nonneg _)
            _ = (M : ℝ) * ((n k : ℝ) * ‖x₀‖) := by ring
        exact (hf.mono (Nat.cast_nonneg _) hnk_le).trans
          (hf.natMul_le M (mul_nonneg (Nat.cast_nonneg _) hx₀_pos.le))
      have hfε_le : f ((lacunaryStep θ (r k) : ℝ) * (1 / ((k : ℝ) + 2))) ≤ f (n k : ℝ) :=
        hf.mono (by positivity) (hn_gt k).le
      have hfstep_pos : 0 < f (lacunaryStep θ (r k) : ℝ) :=
        hf.pos (hθ.lacunaryStep_cast_pos (r k))
      have hc_le_n : c ≤ f (n k : ℝ) / f (lacunaryStep θ (r k) : ℝ) :=
        (hr_ratio k).trans (div_le_div_of_nonneg_right hfε_le hfstep_pos.le)
      have hc_mul : c * f (lacunaryStep θ (r k) : ℝ) ≤ (M : ℝ) * f ((n k : ℝ) * ‖x₀‖) :=
        ((le_div_iff₀ hfstep_pos).mp hc_le_n).trans hfn_le
      rw [div_le_div_iff₀ hM_pos hfstep_pos]
      linarith
    have hcM_pos : 0 < c / (M : ℝ) := div_pos hc_pos hM_pos
    linarith [ge_of_tendsto hsubseq (Eventually.of_forall hge_cM)]
  exact ⟨x, (mem_lacunaryCesaroSpace_iff θ x).mpr ⟨0, hx_cesaro⟩, hnot_stat, hnot_cesaro⟩

variable {X : Type*} [NormedAddCommGroup X] [Nontrivial X]

/-- In a non-trivial normed abelian group $X$, if $S_\theta(X) = S_\theta^f(X)$ for a modulus
function $f$ and lacunary sequence $\theta$, then $f$ is $\theta$-compatible. -/
theorem isThetaCompatibleModulus_of_lacunaryStatSpace_eq
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (heq : lacunaryStatSpace θ X = lacunaryModulusStatSpace f θ X) :
    IsThetaCompatibleModulus f θ := by
  by_contra hnot
  obtain ⟨x, hxN, hxSf, _⟩ :=
    exists_mem_lacunaryCesaroSpace_not_mem_modulusSpaces (X := X) hf hθ hnot
  exact hxSf (heq ▸ lacunaryCesaroSpace_subset_lacunaryStatSpace hθ hxN)

/-- In a non-trivial normed abelian group $X$, if $N_\theta(X) = N_\theta^f(X)$ for a modulus
function $f$ and lacunary sequence $\theta$, then $f$ is $\theta$-compatible. -/
theorem isThetaCompatibleModulus_of_lacunaryCesaroSpace_eq
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (heq : lacunaryCesaroSpace θ X = lacunaryModulusCesaroSpace f θ X) :
    IsThetaCompatibleModulus f θ := by
  by_contra hnot
  obtain ⟨x, hxN, _, hxNf⟩ :=
    exists_mem_lacunaryCesaroSpace_not_mem_modulusSpaces (X := X) hf hθ hnot
  exact hxNf (heq ▸ hxN)

/-- Bhardwaj–Dhawan equivalence for lacunary statistical convergence: in a non-trivial normed
abelian group $X$, for a modulus function $f$ and lacunary sequence $\theta$,
$S_\theta^f(X) = S_\theta(X)$ holds if and only if $f$ is $\theta$-compatible. -/
theorem lacunaryModulusStatSpace_eq_lacunaryStatSpace_iff
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ) :
    lacunaryModulusStatSpace f θ X = lacunaryStatSpace θ X ↔ IsThetaCompatibleModulus f θ :=
  ⟨fun heq ↦ isThetaCompatibleModulus_of_lacunaryStatSpace_eq hf hθ heq.symm,
    fun hcomp ↦ (lacunaryStatSpace_eq_lacunaryModulusStatSpace_of_isThetaCompatibleModulus
      hf hθ hcomp).symm⟩

/-- Equivalence for lacunary strong Cesàro convergence: in a non-trivial normed abelian group $X$,
for a modulus function $f$ and lacunary sequence $\theta$, $N_\theta^f(X) = N_\theta(X)$ holds if
and only if $f$ is $\theta$-compatible. -/
theorem lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_iff
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ) :
    lacunaryModulusCesaroSpace f θ X = lacunaryCesaroSpace θ X ↔ IsThetaCompatibleModulus f θ :=
  ⟨fun heq ↦ isThetaCompatibleModulus_of_lacunaryCesaroSpace_eq hf hθ heq.symm,
    lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_of_isThetaCompatibleModulus hf hθ⟩

end ConverseThetaCompatibility

/-! ### Benchmark strict-inclusion witnesses -/

section StrictInclusionWitnesses

/-- Because $x \mapsto \ln(x + 1)$ is an unbounded modulus function that is not
$\theta$-compatible for any lacunary sequence $\theta$,
$S_\theta^{\ln(\cdot + 1)}(\mathbb{R}) \subsetneq S_\theta(\mathbb{R})$. -/
theorem lacunaryModulusStatSpace_log_add_one_ssubset_lacunaryStatSpace
    {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) :
    lacunaryModulusStatSpace (fun x : ℝ ↦ Real.log (x + 1)) θ ℝ ⊂ lacunaryStatSpace θ ℝ :=
  ssubset_of_subset_of_ne
    (lacunaryModulusStatSpace_subset_lacunaryStatSpace isModulusFunction_log_add_one hθ)
    fun heq ↦ not_isThetaCompatibleModulus_log_add_one hθ
      ((lacunaryModulusStatSpace_eq_lacunaryStatSpace_iff isModulusFunction_log_add_one hθ).mp heq)

/-- Because the principal branch `Real.lambertW` is an unbounded modulus function that is not
$\theta$-compatible for any lacunary sequence $\theta$,
$N_\theta^{W_0}(\mathbb{R}) \subsetneq N_\theta(\mathbb{R})$. -/
theorem lacunaryModulusCesaroSpace_lambertW_ssubset_lacunaryCesaroSpace
    {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) :
    lacunaryModulusCesaroSpace Real.lambertW θ ℝ ⊂ lacunaryCesaroSpace θ ℝ :=
  ssubset_of_subset_of_ne
    (lacunaryModulusCesaroSpace_subset_lacunaryCesaroSpace isModulusFunction_lambertW hθ)
    fun heq ↦ not_isThetaCompatibleModulus_lambertW hθ
      ((lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_iff isModulusFunction_lambertW hθ).mp heq)

/-- Intended-domain non-vacuity witness for Section 3: for the $\theta$-compatible modulus
$f(x) = x^{1/2} + \ln(x + 1)$ and the lacunary sequence $\theta(r) = 2^r - 1$ over $\mathbb{R}$,
the modulated and unmodulated lacunary convergence spaces coincide and contain a divergent
sequence supported on powers of two. -/
theorem exists_nonconvergent_mem_lacunaryModulusSpaces_real :
    let f : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ) + Real.log (x + 1)
    let θ : ℕ → ℕ := fun r ↦ 2 ^ r - 1
    IsModulusFunction f ∧
      IsThetaCompatibleModulus f θ ∧
      IsLacunaryNatSeq θ ∧
      lacunaryStatSpace θ ℝ = lacunaryModulusStatSpace f θ ℝ ∧
      lacunaryModulusCesaroSpace f θ ℝ = lacunaryCesaroSpace θ ℝ ∧
      ∃ x : ℕ → ℝ,
        (¬ ∃ L, Tendsto x atTop (𝓝 L)) ∧
        x ∈ lacunaryModulusCesaroSpace f θ ℝ ∧
        x ∈ lacunaryModulusStatSpace f θ ℝ := by
  classical
  dsimp only
  set f : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ) + Real.log (x + 1)
  set θ : ℕ → ℕ := fun r ↦ 2 ^ r - 1
  have hf : IsModulusFunction f :=
    isModulus_rpow_add_log_add_one (by norm_num) (by norm_num)
  have hθ : IsLacunaryNatSeq θ := isLacunaryNatSeq_two_pow_sub_one
  have hcomp : IsThetaCompatibleModulus f θ :=
    isThetaCompatibleModulus_rpow_add_log_add_one (by norm_num) (by norm_num) hθ
  refine ⟨hf, hcomp, hθ,
    lacunaryStatSpace_eq_lacunaryModulusStatSpace_of_isThetaCompatibleModulus hf hθ hcomp,
    lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_of_isThetaCompatibleModulus hf hθ hcomp, ?_⟩
  let x : ℕ → ℝ := fun k ↦ if ∃ m : ℕ, 1 ≤ m ∧ k = 2 ^ m then 1 else 0
  have hx_pow : ∀ m : ℕ, x (2 ^ (m + 1)) = 1 := fun m ↦
    ite_eq_left_iff.mpr fun hno ↦ absurd ⟨m + 1, by omega, rfl⟩ hno
  have hx_pow_succ : ∀ m : ℕ, x (2 ^ (m + 1) + 1) = 0 := by
    intro m
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨n, hn1, heq⟩
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have h2 : 2 ^ (n' + 1) = 2 * 2 ^ n' := by ring
    omega
  have hx_div : ¬ ∃ L, Tendsto x atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hmono1 : StrictMono (fun m : ℕ ↦ 2 ^ (m + 1)) := fun a b hab ↦
      Nat.pow_lt_pow_right (by omega) (by omega)
    have hmono2 : StrictMono (fun m : ℕ ↦ 2 ^ (m + 1) + 1) := fun a b hab ↦
      Nat.add_lt_add_right (hmono1 hab) 1
    have hL1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 L) :=
      (hL.comp hmono1.tendsto_atTop).congr fun m ↦ hx_pow m
    have hL0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 L) :=
      (hL.comp hmono2.tendsto_atTop).congr fun m ↦ hx_pow_succ m
    exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds hL1).trans
      (tendsto_nhds_unique hL0 tendsto_const_nhds))
  have hstep : ∀ r : ℕ, lacunaryStep θ r = 2 ^ r := by
    intro r
    rw [lacunaryStep_def]
    dsimp only [θ]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega
  have hx_cesaro : TendstoLacunaryCesaro θ x 0 := by
    rw [tendstoLacunaryCesaro_def]
    have hlim : Tendsto (fun r : ℕ ↦ (1 / 2 : ℝ) ^ r) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hmem : 2 ^ r ∈ lacunaryInterval θ r := by
      rw [mem_lacunaryInterval_iff]
      dsimp only [θ]
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    have hsum : ∑ k ∈ lacunaryInterval θ r, ‖x k - 0‖ = 1 := by
      rw [Finset.sum_eq_single (2 ^ r)]
      · have hx2r : x (2 ^ r) = 1 :=
          ite_eq_left_iff.mpr fun hno ↦ absurd ⟨r, hr, rfl⟩ hno
        simp [hx2r]
      · intro k hk hne
        have hnot : ¬ ∃ m : ℕ, 1 ≤ m ∧ k = 2 ^ m := by
          rintro ⟨m, _, rfl⟩
          rw [mem_lacunaryInterval_iff] at hk
          dsimp only [θ] at hk
          have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
          have hle : r ≤ m := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by omega)
          have hlt : m < r + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega)
          exact hne (by congr 1; omega)
        have hxk : x k = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
        simp [hxk]
      · intro hnotmem
        exact (hnotmem hmem).elim
    rw [hsum, hstep r]
    push_cast
    rw [one_div_pow]
  have hx_mod_cesaro : TendstoLacunaryModulusCesaro f θ x 0 :=
    tendstoLacunaryModulusCesaro_of_tendstoLacunaryCesaro hf hθ hcomp hx_cesaro
  have hx_mod_stat : TendstoLacunaryModulusStat f θ x 0 :=
    tendstoLacunaryModulusStat_of_tendstoLacunaryStat hf hθ hcomp
      (hx_cesaro.tendstoLacunaryStat hθ)
  exact ⟨x, hx_div, mem_lacunaryModulusCesaroSpace_iff.mpr ⟨0, hx_mod_cesaro⟩,
    mem_lacunaryModulusStatSpace_iff.mpr ⟨0, hx_mod_stat⟩⟩

end StrictInclusionWitnesses

end Papers.arxiv_2302_10218
