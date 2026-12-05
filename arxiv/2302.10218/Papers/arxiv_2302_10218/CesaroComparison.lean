module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: María del Pilar Romero de la Rosa,
"On lacunary statistical convergence and lacunary strong Cesàro convergence by moduli",
arXiv:2302.10218 (v1), https://arxiv.org/abs/2302.10218v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SequenceSpace.Summability.ModulusCesaro
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2302_10218.ThetaCompatibility

/-!
# Lacunary $f$-Strong Cesàro Convergence vs. $f$-Strong Cesàro Convergence

This module formalizes Section 5 of María del Pilar Romero de la Rosa,
*"On lacunary statistical convergence and lacunary strong Cesàro convergence by moduli"*
(`arXiv:2302.10218v1`), characterizing the inclusion and equality relations between the
$f$-strong Cesàro sequence space $N^f(X)$ (`SequenceSpace.modulusCesaroSpace`) and the lacunary
$f$-strong Cesàro sequence space $N_\theta^f(X)$
(`Papers.arxiv_2302_10218.lacunaryModulusCesaroSpace`) in terms of the asymptotic adjacent-term
ratios $q_r = \theta(r + 1) / \theta(r)$ (`SequenceSpace.lacunaryRatio`) of a lacunary index
sequence $\theta$.

Specifically, for a Nakano–Maddox modulus function $f$ and a lacunary sequence $\theta$:
- If $1 < \liminf_{r \to \infty} q_r$, then $N^f(X) \subseteq N_\theta^f(X)$ in every seminormed
  abelian group $X$ (without any compatibility assumption on $f$), and conversely in any
  non-trivial normed abelian group $X$, if $f$ is compatible and $N^f(X) \subseteq N_\theta^f(X)$,
  then $1 < \liminf_{r \to \infty} q_r$;
- If $f$ is compatible and $\limsup_{r \to \infty} q_r < \infty$, then
  $N_\theta^f(X) \subseteq N^f(X)$ in every seminormed abelian group $X$, and conversely in any
  non-trivial normed abelian group $X$, if $f$ is $\theta$-compatible and
  $N_\theta^f(X) \subseteq N^f(X)$, then $\limsup_{r \to \infty} q_r < \infty$;
- Consequently, for a compatible modulus function $f$ in any non-trivial normed abelian group $X$,
  $N_\theta^f(X) = N^f(X)$ holds if and only if
  $1 < \liminf_{r \to \infty} q_r \le \limsup_{r \to \infty} q_r < \infty$.

Finally, on the infinite-dimensional real Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{R})$
(`lp (fun _ : ℕ ↦ ℝ) 2`), we construct an explicit norm-divergent sequence belonging to
$N_\theta^f(\ell^2) = N^f(\ell^2)$ for $f(x) = x^{1/2} + \ln(x + 1)$ and $\theta(r) = 2^r - 1$,
and establish strict failure of the two inclusions when $\theta(r) = r^2$ and when
$\theta(r) = 2^{2^r}$ ($r \ge 1$).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2302_10218`:

* **Inclusion $N^f(X) \subseteq N_\theta^f(X)$ and lower-ratio characterization**:
  `tendstoLacunaryModulusCesaro_of_tendstoModulusCesaro`,
  `modulusCesaroSpace_subset_lacunaryModulusCesaroSpace_of_one_lt_liminf`,
  `one_lt_liminf_lacunaryRatio_of_modulusCesaroSpace_subset`,
  `modulusCesaroSpace_subset_lacunaryModulusCesaroSpace_iff`.
* **Inclusion $N_\theta^f(X) \subseteq N^f(X)$ and upper-ratio characterization**:
  `TendstoLacunaryModulusCesaro.tendstoModulusCesaro_of_limsup_lt_top`,
  `lacunaryModulusCesaroSpace_subset_modulusCesaroSpace_of_limsup_lt_top`,
  `limsup_lacunaryRatio_lt_top_of_lacunaryModulusCesaroSpace_subset`,
  `lacunaryModulusCesaroSpace_subset_modulusCesaroSpace_iff`.
* **Equality $N_\theta^f(X) = N^f(X)$ characterization**:
  `lacunaryModulusCesaroSpace_eq_modulusCesaroSpace_iff`,
  `lacunaryModulusCesaroSpace_eq_modulusCesaroSpace_iff_chain`.
* **Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ non-vacuity and separation witnesses**:
  `exists_nonconvergent_mem_lacunaryModulusCesaroSpace_l2`,
  `not_modulusCesaroSpace_subset_lacunaryModulusCesaroSpace_sq_l2`,
  `not_lacunaryModulusCesaroSpace_two_pow_two_pow_subset_modulusCesaroSpace_l2`.

## Source correspondence

* `main.tex` (`arXiv:2302.10218v1`, Section 5 `\label{cinco}`,
  lines 463–574):
  - Proposition 5.1 (`main.tex` lines 474–505):
    `tendstoLacunaryModulusCesaro_of_tendstoModulusCesaro`,
    `modulusCesaroSpace_subset_lacunaryModulusCesaroSpace_of_one_lt_liminf`,
    `one_lt_liminf_lacunaryRatio_of_modulusCesaroSpace_subset`,
    `modulusCesaroSpace_subset_lacunaryModulusCesaroSpace_iff`.
  - Proposition 5.2 (`main.tex` lines 509–566):
    `TendstoLacunaryModulusCesaro.tendstoModulusCesaro_of_limsup_lt_top`,
    `lacunaryModulusCesaroSpace_subset_modulusCesaroSpace_of_limsup_lt_top`,
    `limsup_lacunaryRatio_lt_top_of_lacunaryModulusCesaroSpace_subset`,
    `lacunaryModulusCesaroSpace_subset_modulusCesaroSpace_iff`.
  - Corollary 5.3 (`main.tex` lines 570–573):
    `lacunaryModulusCesaroSpace_eq_modulusCesaroSpace_iff`,
    `lacunaryModulusCesaroSpace_eq_modulusCesaroSpace_iff_chain`.
-/

public section

open Filter Finset Set PaperLib.SequenceSpace
open scoped Topology ENNReal

namespace Papers.arxiv_2302_10218

/-! ### Sufficiency of $1 < \liminf q_r$ and $\limsup q_r < \infty$ in seminormed groups -/

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X]

/-- In a seminormed abelian group $X$, if $f$ is a modulus function and $\theta$ is a lacunary
sequence satisfying $1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r)$, then every $f$-strong
Cesàro limit is a lacunary $f$-strong Cesàro limit along $\theta$. -/
theorem tendstoLacunaryModulusCesaro_of_tendstoModulusCesaro
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hlim : 1 < Filter.liminf (lacunaryRatio θ) atTop)
    (hx : TendstoModulusCesaro f x L) :
    TendstoLacunaryModulusCesaro f θ x L := by
  obtain ⟨δ, hδ, hev⟩ := hθ.one_lt_liminf_lacunaryRatio_iff.mp hlim
  let M : ℕ := ⌊(1 + δ) / δ⌋₊ + 1
  have hM_ge : (1 + δ) / δ ≤ (M : ℝ) := by
    dsimp only [M]
    rw [Nat.cast_add_one]
    exact (Nat.lt_floor_add_one _).le
  rw [tendstoLacunaryModulusCesaro_def]
  rw [tendstoModulusCesaro_def] at hx
  have hcomp : Tendsto (fun r : ℕ ↦
      (M : ℝ) * (f (∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖) / f (θ (r + 1) : ℝ)))
      atTop (𝓝 0) := by
    have h0 := (hx.comp (hθ.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (M : ℝ)
    simpa only [Function.comp_apply, mul_zero] using h0
  refine squeeze_zero' (Eventually.of_forall fun r ↦
      div_nonneg (hf.nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        (hf.nonneg (hθ.lacunaryStep_cast_pos r).le)) ?_ hcomp
  filter_upwards [hev, eventually_ge_atTop 1] with r hr hr1
  have hθr_pos : (0 : ℝ) < (θ r : ℝ) := Nat.cast_pos.mpr (hθ.pos_of_pos hr1)
  have hθs_pos : (0 : ℝ) < (θ (r + 1) : ℝ) := Nat.cast_pos.mpr (hθ.succ_pos r)
  have hstep_pos : (0 : ℝ) < (lacunaryStep θ r : ℝ) := hθ.lacunaryStep_cast_pos r
  have hstep_eq : (lacunaryStep θ r : ℝ) = (θ (r + 1) : ℝ) - (θ r : ℝ) := by
    rw [lacunaryStep_apply, Nat.cast_sub (hθ.monotone (Nat.le_succ r))]
  have hratio : (1 + δ) * (θ r : ℝ) ≤ (θ (r + 1) : ℝ) := (le_div_iff₀ hθr_pos).mp hr
  have hδ_mul : δ * (θ (r + 1) : ℝ) ≤ (1 + δ) * (lacunaryStep θ r : ℝ) := by
    have hid : (1 + δ) * ((θ (r + 1) : ℝ) - (θ r : ℝ)) =
        δ * (θ (r + 1) : ℝ) + ((θ (r + 1) : ℝ) - (1 + δ) * (θ r : ℝ)) := by ring
    rw [hstep_eq, hid]
    linarith
  have hθs_le : (θ (r + 1) : ℝ) ≤ (M : ℝ) * (lacunaryStep θ r : ℝ) := by
    calc (θ (r + 1) : ℝ)
        ≤ ((1 + δ) / δ) * (lacunaryStep θ r : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          linarith
      _ ≤ (M : ℝ) * (lacunaryStep θ r : ℝ) :=
          mul_le_mul_of_nonneg_right hM_ge hstep_pos.le
  have hf_θs_le : f (θ (r + 1) : ℝ) ≤ (M : ℝ) * f (lacunaryStep θ r : ℝ) :=
    (hf.mono hθs_pos.le hθs_le).trans (hf.natMul_le M hstep_pos.le)
  have hf_ratio_le : f (θ (r + 1) : ℝ) / f (lacunaryStep θ r : ℝ) ≤ (M : ℝ) :=
    (div_le_iff₀ (hf.pos hstep_pos)).mpr hf_θs_le
  have hsub : lacunaryInterval θ r ⊆ Finset.Icc 1 (θ (r + 1)) := fun k hk ↦ by
    rw [mem_lacunaryInterval_iff] at hk
    rw [Finset.mem_Icc]
    omega
  have hsum_le : ∑ k ∈ lacunaryInterval θ r, ‖x k - L‖ ≤
      ∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
  have hf_sum_le : f (∑ k ∈ lacunaryInterval θ r, ‖x k - L‖) ≤
      f (∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖) :=
    hf.mono (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_le
  have hf_θs_pos : 0 < f (θ (r + 1) : ℝ) := hf.pos hθs_pos
  have hf_step_pos : 0 < f (lacunaryStep θ r : ℝ) := hf.pos hstep_pos
  calc f (∑ k ∈ lacunaryInterval θ r, ‖x k - L‖) / f (lacunaryStep θ r : ℝ)
      ≤ f (∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖) / f (lacunaryStep θ r : ℝ) :=
        div_le_div_of_nonneg_right hf_sum_le hf_step_pos.le
    _ = (f (θ (r + 1) : ℝ) / f (lacunaryStep θ r : ℝ)) *
          (f (∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖) / f (θ (r + 1) : ℝ)) := by
        rw [mul_comm, div_mul_div_cancel₀ hf_θs_pos.ne']
    _ ≤ (M : ℝ) *
          (f (∑ k ∈ Finset.Icc 1 (θ (r + 1)), ‖x k - L‖) / f (θ (r + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_right hf_ratio_le
          (div_nonneg (hf.nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hf_θs_pos.le)

/-- In a seminormed abelian group $X$, for any modulus function $f$ and lacunary sequence $\theta$
satisfying $1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r)$, one has
$N^f(X) \subseteq N_\theta^f(X)$. -/
theorem modulusCesaroSpace_subset_lacunaryModulusCesaroSpace_of_one_lt_liminf
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hlim : 1 < Filter.liminf (lacunaryRatio θ) atTop) :
    modulusCesaroSpace f X ⊆ lacunaryModulusCesaroSpace f θ X := by
  intro x hx
  rw [mem_modulusCesaroSpace_iff] at hx
  rw [mem_lacunaryModulusCesaroSpace_iff]
  obtain ⟨L, hL⟩ := hx
  exact ⟨L, tendstoLacunaryModulusCesaro_of_tendstoModulusCesaro hf hθ hlim hL⟩

/-- In a seminormed abelian group $X$, if $f$ is a compatible modulus function and $\theta$ is a
lacunary sequence satisfying $\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$, then
every lacunary $f$-strong Cesàro limit along $\theta$ is an $f$-strong Cesàro limit. -/
theorem TendstoLacunaryModulusCesaro.tendstoModulusCesaro_of_limsup_lt_top
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsCompatibleModulus f)
    (hlim : Filter.limsup (lacunaryRatio θ) atTop < ⊤)
    (hx : TendstoLacunaryModulusCesaro f θ x L) :
    TendstoModulusCesaro f x L :=
  ((hx.tendstoLacunaryCesaro hf hθ).tendstoStrongCesaro hθ hlim).tendstoModulusCesaro hf hcomp

/-- In a seminormed abelian group $X$, for a compatible modulus function $f$ and a lacunary
sequence $\theta$ satisfying $\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$, one has
$N_\theta^f(X) \subseteq N^f(X)$. -/
theorem lacunaryModulusCesaroSpace_subset_modulusCesaroSpace_of_limsup_lt_top
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsCompatibleModulus f)
    (hlim : Filter.limsup (lacunaryRatio θ) atTop < ⊤) :
    lacunaryModulusCesaroSpace f θ X ⊆ modulusCesaroSpace f X := by
  intro x hx
  rw [mem_lacunaryModulusCesaroSpace_iff] at hx
  rw [mem_modulusCesaroSpace_iff]
  obtain ⟨L, hL⟩ := hx
  exact ⟨L, hL.tendstoModulusCesaro_of_limsup_lt_top hf hθ hcomp hlim⟩

end Seminormed

/-! ### Necessity of ratio bounds and full characterizations in non-trivial normed groups -/

section NormedNontrivial

variable {X : Type*} [NormedAddCommGroup X] [Nontrivial X]

/-- In a non-trivial normed abelian group $X$, if $f$ is a compatible modulus function, $\theta$ is
a lacunary sequence, and $N^f(X) \subseteq N_\theta^f(X)$, then
$1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r)$. -/
theorem one_lt_liminf_lacunaryRatio_of_modulusCesaroSpace_subset
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsCompatibleModulus f)
    (hsub : modulusCesaroSpace f X ⊆ lacunaryModulusCesaroSpace f θ X) :
    1 < Filter.liminf (lacunaryRatio θ) atTop := by
  rw [modulusCesaroSpace_eq_strongCesaroSpace_of_isCompatibleModulus hf hcomp,
    lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_of_isCompatibleModulus hf hθ hcomp] at hsub
  exact one_lt_liminf_lacunaryRatio_of_strongCesaroSpace_subset hθ hsub

/-- In a non-trivial normed abelian group $X$, for a compatible modulus function $f$ and lacunary
sequence $\theta$, $N^f(X) \subseteq N_\theta^f(X)$ holds if and only if
$1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r)$. -/
theorem modulusCesaroSpace_subset_lacunaryModulusCesaroSpace_iff
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsCompatibleModulus f) :
    modulusCesaroSpace f X ⊆ lacunaryModulusCesaroSpace f θ X ↔
      1 < Filter.liminf (lacunaryRatio θ) atTop :=
  ⟨one_lt_liminf_lacunaryRatio_of_modulusCesaroSpace_subset hf hθ hcomp,
    modulusCesaroSpace_subset_lacunaryModulusCesaroSpace_of_one_lt_liminf hf hθ⟩

/-- In a non-trivial normed abelian group $X$, if $f$ is a $\theta$-compatible modulus function for
a lacunary sequence $\theta$ and $N_\theta^f(X) \subseteq N^f(X)$, then
$\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$. -/
theorem limsup_lacunaryRatio_lt_top_of_lacunaryModulusCesaroSpace_subset
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ)
    (hsub : lacunaryModulusCesaroSpace f θ X ⊆ modulusCesaroSpace f X) :
    Filter.limsup (lacunaryRatio θ) atTop < ⊤ := by
  have hsub' : lacunaryCesaroSpace θ X ⊆ strongCesaroSpace X := by
    calc lacunaryCesaroSpace θ X
        = lacunaryModulusCesaroSpace f θ X :=
          (lacunaryModulusCesaroSpace_eq_lacunaryCesaroSpace_of_isThetaCompatibleModulus
            hf hθ hcomp).symm
      _ ⊆ modulusCesaroSpace f X := hsub
      _ ⊆ strongCesaroSpace X := modulusCesaroSpace_subset_strongCesaroSpace hf
  exact limsup_lacunaryRatio_lt_top_of_lacunaryCesaroSpace_subset hθ hsub'

/-- In a non-trivial normed abelian group $X$, for a compatible modulus function $f$ and lacunary
sequence $\theta$, $N_\theta^f(X) \subseteq N^f(X)$ holds if and only if
$\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$. -/
theorem lacunaryModulusCesaroSpace_subset_modulusCesaroSpace_iff
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsCompatibleModulus f) :
    lacunaryModulusCesaroSpace f θ X ⊆ modulusCesaroSpace f X ↔
      Filter.limsup (lacunaryRatio θ) atTop < ⊤ :=
  ⟨limsup_lacunaryRatio_lt_top_of_lacunaryModulusCesaroSpace_subset hf hθ
      (isThetaCompatibleModulus_of_isCompatibleModulus hf hθ hcomp),
    lacunaryModulusCesaroSpace_subset_modulusCesaroSpace_of_limsup_lt_top hf hθ hcomp⟩

/-- In a non-trivial normed abelian group $X$, for a compatible modulus function $f$ and lacunary
sequence $\theta$, $N_\theta^f(X) = N^f(X)$ holds if and only if
$1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r)$ and
$\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$. -/
theorem lacunaryModulusCesaroSpace_eq_modulusCesaroSpace_iff
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsCompatibleModulus f) :
    lacunaryModulusCesaroSpace f θ X = modulusCesaroSpace f X ↔
      1 < Filter.liminf (lacunaryRatio θ) atTop ∧
        Filter.limsup (lacunaryRatio θ) atTop < ⊤ := by
  rw [Set.Subset.antisymm_iff,
    lacunaryModulusCesaroSpace_subset_modulusCesaroSpace_iff (X := X) hf hθ hcomp,
    modulusCesaroSpace_subset_lacunaryModulusCesaroSpace_iff (X := X) hf hθ hcomp,
    and_comm]

/-- Chain-inequality form of the equality criterion: in a non-trivial normed abelian group $X$, for
a compatible modulus function $f$ and lacunary sequence $\theta$, $N_\theta^f(X) = N^f(X)$ holds if
and only if
$1 < \liminf_{r \to \infty} \theta(r + 1) / \theta(r) \le
\limsup_{r \to \infty} \theta(r + 1) / \theta(r) < \infty$. -/
theorem lacunaryModulusCesaroSpace_eq_modulusCesaroSpace_iff_chain
    {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsCompatibleModulus f) :
    lacunaryModulusCesaroSpace f θ X = modulusCesaroSpace f X ↔
      1 < Filter.liminf (lacunaryRatio θ) atTop ∧
        Filter.liminf (lacunaryRatio θ) atTop ≤ Filter.limsup (lacunaryRatio θ) atTop ∧
        Filter.limsup (lacunaryRatio θ) atTop < ⊤ := by
  rw [lacunaryModulusCesaroSpace_eq_modulusCesaroSpace_iff (X := X) hf hθ hcomp]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hθ.liminf_lacunaryRatio_le_limsup, h2⟩,
    fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩

end NormedNontrivial

/-! ### Infinite-dimensional $\ell^2$ non-vacuity and separation witnesses -/

section HilbertSequenceWitnesses

private lemma nontrivial_l2 : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine ⟨⟨lp.single 2 0 (1 : ℝ), 0, fun h ↦ ?_⟩⟩
  have hnorm : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖ :=
    congrArg (‖·‖) h
  rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℝ),
    norm_one, norm_zero] at hnorm
  exact one_ne_zero hnorm

/-- On the infinite-dimensional real Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{R})$, the
modulus $f(x) = x^{1/2} + \ln(x + 1)$ and dyadic lacunary sequence $\theta(r) = 2^r - 1$ satisfy
all modulus, compatibility, $\theta$-compatibility, and lacunary ratio hypotheses, yield
$N_\theta^f(\ell^2) = N^f(\ell^2)$, and admit a norm-divergent sequence in $\ell^2$ converging to
$0$ in both $N_\theta^f(\ell^2)$ and $N^f(\ell^2)$. -/
theorem exists_nonconvergent_mem_lacunaryModulusCesaroSpace_l2 :
    let f : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ) + Real.log (x + 1)
    let θ : ℕ → ℕ := fun r ↦ 2 ^ r - 1
    IsModulusFunction f ∧
      IsCompatibleModulus f ∧
      IsThetaCompatibleModulus f θ ∧
      IsLacunaryNatSeq θ ∧
      lacunaryModulusCesaroSpace f θ (lp (fun _ : ℕ ↦ ℝ) 2) =
        modulusCesaroSpace f (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
        (¬ ∃ L, Tendsto x atTop (𝓝 L)) ∧
        TendstoLacunaryModulusCesaro f θ x 0 ∧
        TendstoModulusCesaro f x 0 := by
  classical
  dsimp only
  let f : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ) + Real.log (x + 1)
  let θ : ℕ → ℕ := fun r ↦ 2 ^ r - 1
  have hf : IsModulusFunction f :=
    isModulusFunction_rpow_add_log_add_one (by norm_num) (by norm_num)
  have hcomp : IsCompatibleModulus f :=
    isCompatibleModulus_rpow_add_log_add_one (by norm_num) (by norm_num)
  have hθ : IsLacunaryNatSeq θ := isLacunaryNatSeq_two_pow_sub_one
  have hθcomp : IsThetaCompatibleModulus f θ :=
    isThetaCompatibleModulus_of_isCompatibleModulus hf hθ hcomp
  have heq : lacunaryModulusCesaroSpace f θ (lp (fun _ : ℕ ↦ ℝ) 2) =
      modulusCesaroSpace f (lp (fun _ : ℕ ↦ ℝ) 2) :=
    (@lacunaryModulusCesaroSpace_eq_modulusCesaroSpace_iff
      (lp (fun _ : ℕ ↦ ℝ) 2) _ nontrivial_l2 f θ hf hθ hcomp).mpr
      ⟨one_lt_liminf_lacunaryRatio_two_pow_sub_one, limsup_lacunaryRatio_two_pow_sub_one_lt_top⟩
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℝ), norm_one]
  let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun k ↦ if ∃ m : ℕ, 1 ≤ m ∧ k = 2 ^ m then e₀ else 0
  have hx_pow : ∀ m : ℕ, 1 ≤ m → x (2 ^ m) = e₀ := fun m hm ↦
    ite_eq_left_iff.mpr fun hno ↦ absurd ⟨m, hm, rfl⟩ hno
  have hx_pow_succ : ∀ m : ℕ, x (2 ^ (m + 1) + 1) = 0 := by
    intro m
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨j, _, hj⟩
    rcases le_or_gt j (m + 1) with hle | hgt
    · have hpow : 2 ^ j ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) hle
      omega
    · have hpow : 2 ^ (m + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hgt
      have hge2 : 2 ≤ 2 ^ (m + 1) :=
        (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      rw [pow_succ'] at hpow
      omega
  have hnot_conv : ¬ ∃ L, Tendsto x atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hu_mono : StrictMono (fun m : ℕ ↦ 2 ^ (m + 1)) :=
      strictMono_nat_of_lt_succ fun m ↦ Nat.pow_lt_pow_right (by omega) (by omega)
    have hv_mono : StrictMono (fun m : ℕ ↦ 2 ^ (m + 1) + 1) :=
      strictMono_nat_of_lt_succ fun m ↦
        Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega) (by omega)) 1
    have hLe₀ : Tendsto (fun _ : ℕ ↦ e₀) atTop (𝓝 L) :=
      (hL.comp hu_mono.tendsto_atTop).congr fun m ↦ hx_pow (m + 1) (by omega)
    have hL0 : Tendsto (fun _ : ℕ ↦ (0 : lp (fun _ : ℕ ↦ ℝ) 2)) atTop (𝓝 L) :=
      (hL.comp hv_mono.tendsto_atTop).congr fun m ↦ hx_pow_succ m
    have he₀_eq_zero : e₀ = 0 :=
      (tendsto_nhds_unique tendsto_const_nhds hLe₀).trans
        (tendsto_nhds_unique hL0 tendsto_const_nhds)
    have hnorm0 : ‖e₀‖ = 0 := by rw [he₀_eq_zero, norm_zero]
    linarith
  have hx_lac_cesaro : TendstoLacunaryCesaro θ x 0 := by
    rw [tendstoLacunaryCesaro_def]
    have hdiv : Tendsto (fun r : ℕ ↦ (1 : ℝ) / (lacunaryStep θ r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hθ.tendsto_lacunaryStep_cast_atTop
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hmem_pow : 2 ^ r ∈ lacunaryInterval θ r := by
      rw [mem_lacunaryInterval_iff]
      dsimp only [θ]
      have hge2 : 2 ≤ 2 ^ r :=
        (by norm_num : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by omega) hr)
      rw [pow_succ]
      omega
    have hsum_one : ∑ k ∈ lacunaryInterval θ r, ‖x k - 0‖ = 1 := by
      rw [← Finset.sum_subset (Finset.singleton_subset_iff.mpr hmem_pow)]
      · rw [Finset.sum_singleton, hx_pow r hr, sub_zero, he₀_norm]
      · intro k hk hk_ne
        rw [Finset.mem_singleton] at hk_ne
        rw [mem_lacunaryInterval_iff] at hk
        dsimp only [θ] at hk
        have hxk : x k = 0 := by
          refine ite_eq_right_iff.mpr ?_
          rintro ⟨m, _, rfl⟩
          rcases lt_trichotomy m r with hlt | rfl | hgt
          · have hpow : 2 ^ (m + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hlt
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            rw [pow_succ'] at hpow
            omega
          · exact absurd rfl hk_ne
          · have hpow : 2 ^ (r + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hgt
            have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
            omega
        rw [hxk, sub_zero, norm_zero]
    rw [hsum_one]
  have hx_lac_mod : TendstoLacunaryModulusCesaro f θ x 0 :=
    tendstoLacunaryModulusCesaro_of_tendstoLacunaryCesaro hf hθ hθcomp hx_lac_cesaro
  have hx_mod : TendstoModulusCesaro f x 0 :=
    hx_lac_mod.tendstoModulusCesaro_of_limsup_lt_top hf hθ hcomp
      limsup_lacunaryRatio_two_pow_sub_one_lt_top
  exact ⟨hf, hcomp, hθcomp, hθ, heq, ⟨x, hnot_conv, hx_lac_mod, hx_mod⟩⟩

/-- On $\ell^2(\mathbb{N}, \mathbb{R})$, for $f(x) = x^{1/2} + \ln(x + 1)$ and the quadratic
lacunary sequence $\theta(r) = r^2$ (for which $\liminf_{r \to \infty} q_r = 1$), the inclusion
$N^f(\ell^2) \subseteq N_\theta^f(\ell^2)$ fails. -/
theorem not_modulusCesaroSpace_subset_lacunaryModulusCesaroSpace_sq_l2 :
    let f : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ) + Real.log (x + 1)
    ¬ (modulusCesaroSpace f (lp (fun _ : ℕ ↦ ℝ) 2) ⊆
      lacunaryModulusCesaroSpace f (fun r : ℕ ↦ r ^ 2) (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  dsimp only
  intro hsub
  have hf : IsModulusFunction (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) + Real.log (x + 1)) :=
    isModulusFunction_rpow_add_log_add_one (by norm_num) (by norm_num)
  have hcomp : IsCompatibleModulus (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) + Real.log (x + 1)) :=
    isCompatibleModulus_rpow_add_log_add_one (by norm_num) (by norm_num)
  have hlt := @one_lt_liminf_lacunaryRatio_of_modulusCesaroSpace_subset
    (lp (fun _ : ℕ ↦ ℝ) 2) _ nontrivial_l2 _ (fun r : ℕ ↦ r ^ 2)
    hf isLacunaryNatSeq_sq hcomp hsub
  rw [liminf_lacunaryRatio_sq_eq_one] at hlt
  exact lt_irrefl (1 : ℝ≥0∞) hlt

/-- On $\ell^2(\mathbb{N}, \mathbb{R})$, for $f(x) = x^{1/2} + \ln(x + 1)$ and the doubly
exponential lacunary sequence $\theta(0) = 0$, $\theta(r) = 2^{2^r}$ ($r \ge 1$, for which
$\limsup_{r \to \infty} q_r = \infty$), the inclusion $N_\theta^f(\ell^2) \subseteq N^f(\ell^2)$
fails. -/
theorem not_lacunaryModulusCesaroSpace_two_pow_two_pow_subset_modulusCesaroSpace_l2 :
    let f : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ) + Real.log (x + 1)
    ¬ (lacunaryModulusCesaroSpace f (fun r : ℕ ↦ if r = 0 then 0 else 2 ^ (2 ^ r))
        (lp (fun _ : ℕ ↦ ℝ) 2) ⊆
      modulusCesaroSpace f (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  dsimp only
  intro hsub
  have hf : IsModulusFunction (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) + Real.log (x + 1)) :=
    isModulusFunction_rpow_add_log_add_one (by norm_num) (by norm_num)
  have hcomp : IsCompatibleModulus (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) + Real.log (x + 1)) :=
    isCompatibleModulus_rpow_add_log_add_one (by norm_num) (by norm_num)
  have hθ : IsLacunaryNatSeq (fun r : ℕ ↦ if r = 0 then 0 else 2 ^ (2 ^ r)) :=
    isLacunaryNatSeq_two_pow_two_pow
  have hlt := @limsup_lacunaryRatio_lt_top_of_lacunaryModulusCesaroSpace_subset
    (lp (fun _ : ℕ ↦ ℝ) 2) _ nontrivial_l2 _ _
    hf hθ (isThetaCompatibleModulus_of_isCompatibleModulus hf hθ hcomp) hsub
  rw [limsup_lacunaryRatio_two_pow_two_pow_eq_top] at hlt
  exact lt_irrefl (⊤ : ℝ≥0∞) hlt

end HilbertSequenceWitnesses

end Papers.arxiv_2302_10218
