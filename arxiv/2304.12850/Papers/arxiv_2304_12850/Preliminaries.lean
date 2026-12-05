module

/- Copyright 2026 Google LLC (Apache-2.0).
   Licensed under the Apache License, Version 2.0 (see LICENSE).

   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Liu, Jun Wang, Kun Wang, Wen Yang,
   "Existence and nonexistence of minimizer for Thomas-Fermi-Dirac-von Weizsäcker model on
   lattice graph", arXiv:2304.12850, https://arxiv.org/abs/2304.12850, DOI:
   https://doi.org/10.1016/j.jde.2025.113360. The source paper is dedicated to the public
   domain under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). This Lean 4
   formalization is licensed under Apache-2.0; no endorsement by the original authors is
   implied. See Papers/arxiv-2304.12850/README.md.
-/

public import Papers.arxiv_2304_12850.TfdwEnergy
public import PaperLib.Analysis.Sobolev.DiscreteLattice
public import PaperLib.MeasureTheory.Integral.DiscreteRiesz

import PaperLib.MeasureTheory.Function.BrezisLieb
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Discrete Variational Preliminaries and TFDW Energy Continuity

Discrete functional-analytic tools and Thomas-Fermi-Dirac-von Weizsäcker (TFDW) variational
lemmas on $\mathbb{Z}^3$ (`SimpleGraph.intLatticeGraph 3`), including discrete Brézis–Lieb
splitting, $\ell^p$ monotonicity, discrete Hardy–Littlewood–Sobolev bounds, mass scaling,
$\ell^2(\mathbb{Z}^3)$-continuity, finite-support approximation, subadditivity of $I_m$, and
two-profile minimizer splitting.

## Main declarations

- `Papers.«arxiv-2304.12850».discrete_brezis_lieb_subset`,
  `Papers.«arxiv-2304.12850».discrete_nonlocal_brezis_lieb`,
  `Papers.«arxiv-2304.12850».discrete_lp_mono`,
  `Papers.«arxiv-2304.12850».discrete_hardy_littlewood_sobolev`:
  subset discrete Brézis–Lieb missing-term lemma, nonlocal Brézis–Lieb splitting for the $\ell_1$
  Riesz sum, $\ell^p \hookrightarrow \ell^q$ norm monotonicity ($1 \le p \le q$), and discrete
  Hardy–Littlewood–Sobolev inequality on $\mathbb{Z}^N$.
- `Papers.«arxiv-2304.12850».tfdwCoulomb_eq_discreteL1RieszSum`,
  `Papers.«arxiv-2304.12850».tfdwEnergy_sqrt_smul`,
  `Papers.«arxiv-2304.12850».tendsto_tfdwEnergy_of_tendsto_latticeL2Sq`,
  `Papers.«arxiv-2304.12850».tendsto_tfdwEnergy_sub`,
  `Papers.«arxiv-2304.12850».exists_tfdwEnergy_lt_add_finiteSupport`,
  `Papers.«arxiv-2304.12850».tfdwInf_le_add_of_memLatticeL2`,
  `Papers.«arxiv-2304.12850».tfdwInf_add_le`,
  `Papers.«arxiv-2304.12850».tfdwEnergy_split_le_of_isTfdwMinimizer`:
  Coulomb Riesz-sum identification, exact scaling of $E(\sqrt{\theta}\varphi)$,
  $\ell^2(\mathbb{Z}^3)$-continuity and Brézis–Lieb splitting of $E$, finite-support
  near-minimizers, subadditivity of $I_m$, and two-profile splitting for TFDW minimizers.

## Source correspondence

- `Thomas-Fermi-discrete.tex` (`arXiv:2304.12850`):
  - `\label{lemmaB-L}`: `Papers.«arxiv-2304.12850».discrete_brezis_lieb_subset`
  - `\label{lemma-nonlocal}`: `Papers.«arxiv-2304.12850».discrete_nonlocal_brezis_lieb`
  - `\eqref{p-q}`: `Papers.«arxiv-2304.12850».discrete_lp_mono`
  - `\label{lemma2-1}`: `Papers.«arxiv-2304.12850».discrete_hardy_littlewood_sobolev`
  - `\label{d-1}`: `Papers.«arxiv-2304.12850».tfdwEnergy_split_le_of_isTfdwMinimizer`
-/

@[expose] public section

namespace Papers.arxiv_2304_12850

open Combinatorics.Grid Filter MeasureTheory SimpleGraph Topology

section DiscreteAnalyticLemmas

/-- **Discrete Brézis–Lieb lemma on subsets of $\mathbb{Z}^N$.** For $q \ge 1$ and any domain
$\Omega \subseteq \mathbb{Z}^N$, if $u_n$ is bounded in $\ell^q(\Omega)$ and converges pointwise
to $v$ on $\Omega$, then $v \in \ell^q(\Omega)$, $u_n - v \in \ell^q(\Omega)$, and
$\|u_n\|_{\ell^q(\Omega)}^q - \|u_n - v\|_{\ell^q(\Omega)}^q \to \|v\|_{\ell^q(\Omega)}^q$. -/
theorem discrete_brezis_lieb_subset {N : ℕ} {Ω : Set (Fin N → ℤ)} {q M : ℝ}
    (hq : 1 ≤ q) {u : ℕ → (Fin N → ℤ) → ℝ} {v : (Fin N → ℤ) → ℝ}
    (hu_sum : ∀ n, Summable (fun x : Ω ↦ |u n x.1| ^ q))
    (hu_bdd : ∀ n, (∑' x : Ω, |u n x.1| ^ q) ≤ M)
    (hlim : ∀ x ∈ Ω, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    Summable (fun x : Ω ↦ |v x.1| ^ q) ∧
      (∀ n, Summable (fun x : Ω ↦ |u n x.1 - v x.1| ^ q)) ∧
      Tendsto (fun n ↦ (∑' x : Ω, |u n x.1| ^ q) - ∑' x : Ω, |u n x.1 - v x.1| ^ q)
        atTop (𝓝 (∑' x : Ω, |v x.1| ^ q)) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hlim' : ∀ x : Ω, Tendsto (fun n ↦ u n x.1) atTop (𝓝 (v x.1)) := fun x ↦ hlim x.1 x.2
  have hv := summable_abs_rpow_of_tendsto_tsum_le hq_pos hu_sum hu_bdd hlim'
  exact ⟨hv, fun n ↦ summable_abs_sub_rpow_of_summable hq_pos (hu_sum n) hv,
    tendsto_tsum_abs_rpow_sub hq_pos hu_sum hu_bdd hlim'⟩

/-- **Discrete nonlocal Brézis–Lieb lemma on $\mathbb{Z}^N$.** For $0 < \alpha < N$ and
$1 \le p$, if $u_n$ is bounded in $\ell^{2Np/(N+\alpha)}(\mathbb{Z}^N)$ and converges pointwise to
$v$, then the $\ell_1$-kernel Riesz sum splits asymptotically along $u_n - v$ and $v$. -/
theorem discrete_nonlocal_brezis_lieb {N : ℕ} {α p M : ℝ}
    (hα₀ : 0 < α) (hαN : α < N) (hp : 1 ≤ p)
    {u : ℕ → (Fin N → ℤ) → ℝ} {v : (Fin N → ℤ) → ℝ}
    (hu_sum : ∀ n, Summable (fun x ↦ |u n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α))))
    (hu_bdd : ∀ n, ∑' x, |u n x| ^ (2 * (N : ℝ) * p / ((N : ℝ) + α)) ≤ M)
    (hlim : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n ↦
        discreteL1RieszSum α (fun x ↦ |u n x| ^ p) (fun x ↦ |u n x| ^ p) -
        discreteL1RieszSum α (fun x ↦ |u n x - v x| ^ p) (fun x ↦ |u n x - v x| ^ p))
      atTop (𝓝 (discreteL1RieszSum α (fun x ↦ |v x| ^ p) (fun x ↦ |v x| ^ p))) :=
  tendsto_discreteL1RieszSum_abs_rpow_sub hα₀ hαN hp hu_sum hu_bdd hlim

/-- **Discrete $\ell^p$ norm monotonicity on $\mathbb{Z}^N$.** For $1 \le p \le q$, every
$u \in \ell^p(\mathbb{Z}^N)$ belongs to $\ell^q(\mathbb{Z}^N)$ with
$\|u\|_{\ell^q(\mathbb{Z}^N)} \le \|u\|_{\ell^p(\mathbb{Z}^N)}$. -/
theorem discrete_lp_mono {N : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {u : (Fin N → ℤ) → ℝ} (hu : Summable (fun x : Fin N → ℤ ↦ |u x| ^ p)) :
    Summable (fun x ↦ |u x| ^ q) ∧
      (∑' x, |u x| ^ q) ^ (1 / q) ≤ (∑' x, |u x| ^ p) ^ (1 / p) :=
  ⟨summable_abs_rpow_of_le (zero_lt_one.trans_le hp) hpq hu,
    rpow_tsum_abs_rpow_le_of_le (zero_lt_one.trans_le hp) hpq hu⟩

/-- **Discrete Hardy–Littlewood–Sobolev inequality on $\mathbb{Z}^N$.** For $0 < \alpha < N$,
$1 < r, s$, and $1/r + 1/s + (N - \alpha)/N \ge 2$, there exists $C > 0$ such that for all
$f \in \ell^r(\mathbb{Z}^N)$ and $g \in \ell^s(\mathbb{Z}^N)$, the $\ell_1$ Riesz sum is
summable and bounded by $C \|f\|_{\ell^r} \|g\|_{\ell^s}$. -/
theorem discrete_hardy_littlewood_sobolev {N : ℕ} {α r s : ℝ}
    (hα₀ : 0 < α) (hαN : α < N) (hr : 1 < r) (hs : 1 < s)
    (hge : 2 ≤ 1 / r + 1 / s + ((N : ℝ) - α) / (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : (Fin N → ℤ) → ℝ),
      Summable (fun x ↦ |f x| ^ r) → Summable (fun x ↦ |g x| ^ s) →
      Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
        if z.1 = z.2 then 0 else |f z.1| * |g z.2| / (intL1Dist z.1 z.2 : ℝ) ^ ((N : ℝ) - α)) ∧
      Summable (fun z : (Fin N → ℤ) × (Fin N → ℤ) ↦
        if z.1 = z.2 then 0 else f z.1 * g z.2 / (intL1Dist z.1 z.2 : ℝ) ^ ((N : ℝ) - α)) ∧
      discreteL1RieszSum α (fun x ↦ |f x|) (fun x ↦ |g x|) ≤
        C * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s) ∧
      |discreteL1RieszSum α f g| ≤
        C * (∑' x, |f x| ^ r) ^ (1 / r) * (∑' x, |g x| ^ s) ^ (1 / s) :=
  exists_discreteL1RieszSum_le hα₀ hαN hr hs hge

end DiscreteAnalyticLemmas

section TfdwEnergyScalingAndContinuity

/-- Identification of the discrete TFDW Coulomb interaction `tfdwCoulomb` with the
$\ell_1$-kernel Riesz sum `MeasureTheory.discreteL1RieszSum` at $N = 3$ and $\alpha = 2$. -/
theorem tfdwCoulomb_eq_discreteL1RieszSum (f g : (Fin 3 → ℤ) → ℝ) :
    tfdwCoulomb f g =
      discreteL1RieszSum (N := 3) 2 (fun x ↦ (f x) ^ 2) (fun x ↦ (g x) ^ 2) := by
  rw [tfdwCoulomb_def, discreteL1RieszSum_def]
  refine tsum_congr fun z ↦ ?_
  split_ifs
  · rfl
  · norm_num

private lemma tsum_abs_sqrt_smul_rpow {θ : ℝ} (hθ : 0 ≤ θ) (φ : (Fin 3 → ℤ) → ℝ) (p : ℝ) :
    (∑' y : Fin 3 → ℤ, |Real.sqrt θ * φ y| ^ p) =
      θ ^ (p / 2) * ∑' y : Fin 3 → ℤ, |φ y| ^ p := by
  have hterm : ∀ y : Fin 3 → ℤ, |Real.sqrt θ * φ y| ^ p = θ ^ (p / 2) * |φ y| ^ p := fun y ↦ by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg θ),
      Real.mul_rpow (Real.sqrt_nonneg θ) (abs_nonneg (φ y)), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hθ, one_div_mul_eq_div]
  simp_rw [hterm, tsum_mul_left]

/-- Exact mass-scaling identity for `tfdwEnergy` under $\varphi \mapsto \sqrt{\theta} \varphi$
($\theta > 0$). -/
theorem tfdwEnergy_sqrt_smul {θ : ℝ} (hθ : 0 < θ) {φ : (Fin 3 → ℤ) → ℝ} (hφ : MemLatticeL2 φ) :
    tfdwEnergy (fun x ↦ Real.sqrt θ * φ x) =
      θ * latticeDirichletEnergy φ + θ ^ (5 / 3 : ℝ) * (∑' y, |φ y| ^ (10 / 3 : ℝ)) -
        θ ^ (4 / 3 : ℝ) * (∑' y, |φ y| ^ (8 / 3 : ℝ)) + θ ^ 2 * tfdwCoulomb φ φ := by
  have hsmul : MemLatticeL2 (fun x ↦ Real.sqrt θ * φ x) := memLatticeL2_smul (Real.sqrt θ) hφ
  rw [tfdwEnergy_def, latticeDirichletEnergy_smul, Real.sq_sqrt hθ.le,
    tsum_tfdwPot_sq_eq_sub hsmul, tfdwCoulomb_smul, Real.sq_sqrt hθ.le,
    tsum_abs_sqrt_smul_rpow hθ.le φ (10 / 3 : ℝ), tsum_abs_sqrt_smul_rpow hθ.le φ (8 / 3 : ℝ)]
  norm_num
  ring

private lemma tendsto_tsum_abs_diff_rpow_zero {ι : Type*} {p : ℝ} (hp : 0 < p)
    {u : ℕ → ι → ℝ} {v : ι → ℝ} (hu : ∀ n, Summable (fun x ↦ |u n x| ^ p))
    (hv : Summable (fun x ↦ |v x| ^ p))
    (hsub : Tendsto (fun n ↦ ∑' x, |u n x - v x| ^ p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' x, |(|u n x| ^ p - |v x| ^ p)|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set S : ℝ := ∑' x, |v x| ^ p
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  set ε : ℝ := δ / (2 * (S + 1))
  have hε : 0 < ε := div_pos hδ (by positivity)
  set C : ℝ := powerRemainderConst p ε
  have hC_nn : 0 ≤ C := powerRemainderConst_nonneg p ε
  have hmul : Tendsto (fun n ↦ C * ∑' x, |u n x - v x| ^ p) atTop (𝓝 0) := by
    simpa using hsub.const_mul C
  filter_upwards [hmul.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  have hdiff_sum : Summable (fun x ↦ |u n x - v x| ^ p) :=
    summable_abs_sub_rpow_of_summable hp (hu n) hv
  have hrem_sum : Summable (fun x ↦ |(|u n x| ^ p - |v x| ^ p)|) := ((hu n).sub hv).abs
  have hmaj_sum : Summable (fun x ↦ ε * |v x| ^ p + C * |u n x - v x| ^ p) :=
    (hv.mul_left ε).add (hdiff_sum.mul_left C)
  have hpt : ∀ x, |(|u n x| ^ p - |v x| ^ p)| ≤ ε * |v x| ^ p + C * |u n x - v x| ^ p :=
    fun x ↦ by
      have h := abs_norm_add_rpow_sub_le hp hε (v x) (u n x - v x)
      simpa [Real.norm_eq_abs, add_sub_cancel] using h
  have hle : ∑' x, |(|u n x| ^ p - |v x| ^ p)| ≤ ε * S + C * ∑' x, |u n x - v x| ^ p := by
    calc
      ∑' x, |(|u n x| ^ p - |v x| ^ p)|
        ≤ ∑' x, (ε * |v x| ^ p + C * |u n x - v x| ^ p) :=
          hrem_sum.tsum_le_tsum hpt hmaj_sum
      _ = ε * S + C * ∑' x, |u n x - v x| ^ p := by
          rw [(hv.mul_left ε).tsum_add (hdiff_sum.mul_left C), tsum_mul_left, tsum_mul_left]
  have hεS : ε * S < δ / 2 := by
    dsimp [ε]
    have hlt : S / (S + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one S)
    calc
      δ / (2 * (S + 1)) * S = (δ / 2) * (S / (S + 1)) := by field_simp
      _ < (δ / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hδ)
      _ = δ / 2 := mul_one _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)]
  linarith

private lemma tsum_prod_mul {ι₁ ι₂ : Type*} {a : ι₁ → ℝ} {b : ι₂ → ℝ}
    (ha : Summable a) (hb : Summable b) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ y, 0 ≤ b y) :
    Summable (fun z : ι₁ × ι₂ ↦ a z.1 * b z.2) ∧
      ∑' z : ι₁ × ι₂, a z.1 * b z.2 = (∑' x, a x) * ∑' y, b y := by
  have hp : Summable (fun z : ι₁ × ι₂ ↦ a z.1 * b z.2) :=
    (summable_prod_of_nonneg fun z ↦ mul_nonneg (ha0 z.1) (hb0 z.2)).mpr
      ⟨fun x ↦ hb.mul_left (a x), by dsimp only; simp_rw [tsum_mul_left]; exact ha.mul_right _⟩
  exact ⟨hp, (ha.tsum_mul_tsum hb hp).symm⟩

private lemma tendsto_tsum_abs_rpow_of_sub {ι : Type*} {p : ℝ} (hp : 0 < p)
    {u : ℕ → ι → ℝ} {v : ι → ℝ} (hu : ∀ n, Summable (fun x ↦ |u n x| ^ p))
    (hv : Summable (fun x ↦ |v x| ^ p))
    (hsub : Tendsto (fun n ↦ ∑' x, |u n x - v x| ^ p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' x, |u n x| ^ p) atTop (𝓝 (∑' x, |v x| ^ p)) := by
  have hdiff : Tendsto (fun n ↦ (∑' x, |u n x| ^ p) - ∑' x, |v x| ^ p) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_tsum_abs_diff_rpow_zero hp hu hv hsub)
    rw [← (hu n).tsum_sub hv, Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm ((hu n).sub hv).norm
  simpa using hdiff.add_const (∑' x, |v x| ^ p)

private lemma tendsto_tsum_abs_rpow_of_tendsto_latticeL2Sq {p : ℝ} (hp : 2 ≤ p)
    {u : ℕ → (Fin 3 → ℤ) → ℝ} {v : (Fin 3 → ℤ) → ℝ}
    (hu : ∀ n, MemLatticeL2 (u n)) (hv : MemLatticeL2 v)
    (hlim : Tendsto (fun n ↦ latticeL2Sq (fun x ↦ u n x - v x)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' x, |u n x| ^ p) atTop (𝓝 (∑' x, |v x| ^ p)) := by
  have hp_pos : 0 < p := by linarith
  refine tendsto_tsum_abs_rpow_of_sub hp_pos
    (fun n ↦ summable_abs_rpow_of_memLatticeL2 (hu n) hp)
    (summable_abs_rpow_of_memLatticeL2 hv hp) ?_
  have hrpow : Tendsto (fun n ↦ (latticeL2Sq (fun x ↦ u n x - v x)) ^ (p / 2)) atTop (𝓝 0) := by
    have hcont := (Real.continuous_rpow_const (q := p / 2) (by linarith)).tendsto 0
    have hcomp : Tendsto (fun n ↦ (latticeL2Sq (fun x ↦ u n x - v x)) ^ (p / 2)) atTop
        (𝓝 ((0 : ℝ) ^ (p / 2))) := hcont.comp hlim
    rwa [Real.zero_rpow (by linarith : p / 2 ≠ 0)] at hcomp
  refine squeeze_zero (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (fun n ↦ ?_) hrpow
  have hle := rpow_tsum_abs_rpow_le_sq hp (memLatticeL2_iff.mp (memLatticeL2_sub (hu n) hv))
  have hp_rpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _) hle hp_pos.le
  rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one, ← latticeL2Sq_def,
    ← Real.rpow_mul (latticeL2Sq_nonneg _)] at hp_rpow
  simpa only [one_div_mul_eq_div] using hp_rpow

/-- Continuity of `tfdwEnergy` with respect to the $\ell^2(\mathbb{Z}^3)$ norm. -/
theorem tendsto_tfdwEnergy_of_tendsto_latticeL2Sq
    {u : ℕ → (Fin 3 → ℤ) → ℝ} {v : (Fin 3 → ℤ) → ℝ}
    (hu : ∀ n, MemLatticeL2 (u n)) (hv : MemLatticeL2 v)
    (hlim : Tendsto (fun n ↦ latticeL2Sq (fun x ↦ u n x - v x)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tfdwEnergy (u n)) atTop (𝓝 (tfdwEnergy v)) := by
  have hL2 : Tendsto (fun n ↦ latticeL2Sq (u n)) atTop (𝓝 (latticeL2Sq v)) := by
    have h := tendsto_tsum_abs_rpow_of_tendsto_latticeL2Sq (p := 2) le_rfl hu hv hlim
    simpa only [Real.rpow_two, sq_abs, ← latticeL2Sq_def] using h
  have hDir : Tendsto (fun n ↦ latticeDirichletEnergy (u n)) atTop
      (𝓝 (latticeDirichletEnergy v)) := by
    simp_rw [latticeDirichletEnergy_eq_sum_axis (hu _), latticeDirichletEnergy_eq_sum_axis hv]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have haxis_sum : ∀ w : (Fin 3 → ℤ) → ℝ, MemLatticeL2 w →
        Summable (fun x : Fin 3 → ℤ ↦ |w (x + intAxisPoint 3 i 1) - w x| ^ (2 : ℝ)) :=
      fun w hw ↦ by
        simpa only [Real.rpow_two, sq_abs] using
          summable_axis_diff_sq_of_summable_sq (memLatticeL2_iff.mp hw) i
    have haxis_sub : Tendsto (fun n ↦ ∑' x : Fin 3 → ℤ,
        |(u n (x + intAxisPoint 3 i 1) - u n x) - (v (x + intAxisPoint 3 i 1) - v x)| ^ (2 : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2)
        (fun n ↦ ?_) (by simpa using hlim.const_mul 12)
      have hwn := memLatticeL2_sub (hu n) hv
      have heq : (∑' x : Fin 3 → ℤ, |(u n (x + intAxisPoint 3 i 1) - u n x) -
          (v (x + intAxisPoint 3 i 1) - v x)| ^ (2 : ℝ)) =
          ∑' x : Fin 3 → ℤ, ((u n (x + intAxisPoint 3 i 1) - v (x + intAxisPoint 3 i 1)) -
            (u n x - v x)) ^ 2 := tsum_congr fun x ↦ by rw [Real.rpow_two, sq_abs]; ring_nf
      rw [heq]
      have hle1 : (∑' x : Fin 3 → ℤ, ((u n (x + intAxisPoint 3 i 1) -
          v (x + intAxisPoint 3 i 1)) - (u n x - v x)) ^ 2) ≤
          latticeDirichletEnergy (fun x ↦ u n x - v x) := by
        rw [latticeDirichletEnergy_eq_sum_axis hwn]
        exact Finset.single_le_sum (f := fun j : Fin 3 ↦
            ∑' x : Fin 3 → ℤ, ((u n (x + intAxisPoint 3 j 1) - v (x + intAxisPoint 3 j 1)) -
              (u n x - v x)) ^ 2)
          (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact hle1.trans (latticeDirichletEnergy_le_twelve_mul_latticeL2Sq hwn)
    have haxis := tendsto_tsum_abs_rpow_of_sub (p := 2) (by norm_num)
      (fun n ↦ haxis_sum (u n) (hu n)) (haxis_sum v hv) haxis_sub
    simpa only [Real.rpow_two, sq_abs] using haxis
  have h10 := tendsto_tsum_abs_rpow_of_tendsto_latticeL2Sq (p := 10 / 3) (by norm_num) hu hv hlim
  have h8 := tendsto_tsum_abs_rpow_of_tendsto_latticeL2Sq (p := 8 / 3) (by norm_num) hu hv hlim
  have hCoul : Tendsto (fun n ↦ tfdwCoulomb (u n) (u n)) atTop (𝓝 (tfdwCoulomb v v)) := by
    have hdiff_l1 : Tendsto (fun n ↦ ∑' x : Fin 3 → ℤ, |(u n x) ^ 2 - (v x) ^ 2|) atTop (𝓝 0) := by
      have h := tendsto_tsum_abs_diff_rpow_zero (p := 2) (by norm_num)
        (fun n ↦ by simpa only [Real.rpow_two, sq_abs] using memLatticeL2_iff.mp (hu n))
        (by simpa only [Real.rpow_two, sq_abs] using memLatticeL2_iff.mp hv)
        (by simpa only [Real.rpow_two, sq_abs, ← latticeL2Sq_def] using hlim)
      simpa only [Real.rpow_two, sq_abs] using h
    have hprod0 : Tendsto (fun n ↦ (∑' x : Fin 3 → ℤ, |(u n x) ^ 2 - (v x) ^ 2|) *
        (latticeL2Sq (u n) + latticeL2Sq v)) atTop (𝓝 0) := by
      simpa using hdiff_l1.mul (hL2.add_const (latticeL2Sq v))
    have hdiff_coul : Tendsto (fun n ↦ tfdwCoulomb (u n) (u n) - tfdwCoulomb v v) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) hprod0
      have hs_u := summable_tfdwCoulomb_of_memLatticeL2 (hu n) (hu n)
      have hs_v := summable_tfdwCoulomb_of_memLatticeL2 hv hv
      rw [tfdwCoulomb_def, tfdwCoulomb_def, ← hs_u.tsum_sub hs_v]
      have hdn_sum : Summable (fun x : Fin 3 → ℤ ↦ |(u n x) ^ 2 - (v x) ^ 2|) :=
        ((memLatticeL2_iff.mp (hu n)).sub (memLatticeL2_iff.mp hv)).abs
      obtain ⟨hprod1, htsum1⟩ := tsum_prod_mul hdn_sum (memLatticeL2_iff.mp (hu n))
        (fun _ ↦ abs_nonneg _) (fun _ ↦ sq_nonneg _)
      obtain ⟨hprod2, htsum2⟩ := tsum_prod_mul (memLatticeL2_iff.mp hv) hdn_sum
        (fun _ ↦ sq_nonneg _) (fun _ ↦ abs_nonneg _)
      have hpt : ∀ z : (Fin 3 → ℤ) × (Fin 3 → ℤ),
          ‖(if z.1 = z.2 then 0 else (u n z.1) ^ 2 * (u n z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ)) -
            (if z.1 = z.2 then 0 else (v z.1) ^ 2 * (v z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ))‖ ≤
            |(u n z.1) ^ 2 - (v z.1) ^ 2| * (u n z.2) ^ 2 +
              (v z.1) ^ 2 * |(u n z.2) ^ 2 - (v z.2) ^ 2| := fun z ↦ by
        rw [Real.norm_eq_abs]
        by_cases h12 : z.1 = z.2
        · simp only [h12, ↓reduceIte, sub_self, abs_zero]
          positivity
        · have h1 : (1 : ℝ) ≤ (intL1Dist z.1 z.2 : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt intL1Dist_eq_zero_iff.mp h12)
          rw [ite_eq_right h12, ite_eq_right h12, ← sub_div, abs_div,
            abs_of_nonneg (a := (intL1Dist z.1 z.2 : ℝ)) (Nat.cast_nonneg _)]
          refine (div_le_self (abs_nonneg _) h1).trans ?_
          rw [show (u n z.1) ^ 2 * (u n z.2) ^ 2 - (v z.1) ^ 2 * (v z.2) ^ 2 =
            ((u n z.1) ^ 2 - (v z.1) ^ 2) * (u n z.2) ^ 2 +
              (v z.1) ^ 2 * ((u n z.2) ^ 2 - (v z.2) ^ 2) by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (u n z.2)),
            abs_of_nonneg (sq_nonneg (v z.1))]
      have htsum_le := norm_tsum_le_tsum_norm (hs_u.sub hs_v).norm
      refine htsum_le.trans
        (((hs_u.sub hs_v).norm.tsum_le_tsum hpt (hprod1.add hprod2)).trans_eq ?_)
      rw [hprod1.tsum_add hprod2, htsum1, htsum2, ← latticeL2Sq_def, ← latticeL2Sq_def]
      ring
    simpa using hdiff_coul.add_const (tfdwCoulomb v v)
  simp_rw [tfdwEnergy_def, tsum_tfdwPot_sq_eq_sub (hu _), tsum_tfdwPot_sq_eq_sub hv]
  exact (hDir.add (h10.sub h8)).add hCoul

private lemma exists_finiteSupport_tfdwEnergy_lt {u : (Fin 3 → ℤ) → ℝ} (hu : MemLatticeL2 u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℕ) (u₀ : (Fin 3 → ℤ) → ℝ),
      (∀ x, x ∉ intL1Ball 0 R → u₀ x = 0) ∧ latticeL2Sq u₀ = latticeL2Sq u ∧
        tfdwEnergy u₀ < tfdwEnergy u + ε := by
  rcases (latticeL2Sq_nonneg u).eq_or_lt with h0 | hpos
  · have hu0 : u = 0 := (latticeL2Sq_eq_zero_iff hu).mp h0.symm
    subst hu0
    exact ⟨0, 0, fun _ _ ↦ rfl, rfl, by simpa using hε⟩
  · let w : ℕ → (Fin 3 → ℤ) → ℝ := fun R x ↦ if x ∈ intL1Ball 0 R then u x else 0
    have hw_supp : ∀ R x, x ∉ intL1Ball 0 R → w R x = 0 := fun R x hx ↦ ite_eq_right hx
    have hw_L2 : ∀ R, MemLatticeL2 (w R) := fun R ↦
      memLatticeL2_of_finite_support ((intL1Ball 0 R).finite_toSet.subset fun x hx ↦ by
        by_contra hnot
        exact hx (hw_supp R x hnot))
    have hw_split : ∀ R : ℕ, latticeL2Sq (fun x ↦ w R x - u x) + latticeL2Sq (w R) =
        latticeL2Sq u := fun R ↦ by
      have hadd_sq : ∀ x : Fin 3 → ℤ, (w R x - u x) ^ 2 + (w R x) ^ 2 = (u x) ^ 2 := fun x ↦ by
        dsimp [w]; split_ifs <;> ring
      rw [latticeL2Sq_def, latticeL2Sq_def, latticeL2Sq_def,
        ← (memLatticeL2_iff.mp (memLatticeL2_sub (hw_L2 R) hu)).tsum_add
          (memLatticeL2_iff.mp (hw_L2 R))]
      exact tsum_congr hadd_sq
    have hw_sub_lim : Tendsto (fun R : ℕ ↦ latticeL2Sq (fun x ↦ w R x - u x)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hhas := (memLatticeL2_iff.mp hu).hasSum
      rw [HasSum, Metric.tendsto_nhds] at hhas
      obtain ⟨S, hS⟩ := (hhas δ hδ).exists
      refine eventually_atTop.mpr ⟨S.sup intL1Norm, fun R hR ↦ ?_⟩
      have hS_sub : S ⊆ intL1Ball 0 R := fun x hx ↦ mem_intL1Ball.mpr <| by
        rw [intL1Dist_zero_left]
        exact (Finset.le_sup (f := intL1Norm) hx).trans hR
      have hS_le : ∑ x ∈ S, (u x) ^ 2 ≤ latticeL2Sq (w R) := by
        calc
          ∑ x ∈ S, (u x) ^ 2 = ∑ x ∈ S, (w R x) ^ 2 :=
            Finset.sum_congr rfl fun x hx ↦ by dsimp [w]; rw [ite_eq_left (hS_sub hx)]
          _ ≤ latticeL2Sq (w R) :=
            (memLatticeL2_iff.mp (hw_L2 R)).sum_le_tsum S fun _ _ ↦ sq_nonneg _
      have hS_tsum : ∑ x ∈ S, (u x) ^ 2 ≤ latticeL2Sq u :=
        (memLatticeL2_iff.mp hu).sum_le_tsum S fun _ _ ↦ sq_nonneg _
      rw [Real.dist_eq, abs_sub_comm, ← latticeL2Sq_def,
        abs_of_nonneg (sub_nonneg.mpr hS_tsum)] at hS
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (latticeL2Sq_nonneg _)]
      linarith [hw_split R]
    have hw_lim : Tendsto (fun R : ℕ ↦ latticeL2Sq (w R)) atTop (𝓝 (latticeL2Sq u)) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hw_sub_lim).congr fun R ↦ by
        linarith [hw_split R]
    let c : ℕ → ℝ := fun R ↦ Real.sqrt (latticeL2Sq u / latticeL2Sq (w R))
    let u₀ : ℕ → (Fin 3 → ℤ) → ℝ := fun R x ↦ c R * w R x
    have hc_lim : Tendsto c atTop (𝓝 1) := by
      have hdiv : Tendsto (fun R ↦ latticeL2Sq u / latticeL2Sq (w R)) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := latticeL2Sq u)).div hw_lim hpos.ne'
        rw [div_self hpos.ne'] at h
        exact h
      have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hdiv
      rw [Real.sqrt_one] at hsqrt
      exact hsqrt
    have hu₀_L2 : ∀ R, MemLatticeL2 (u₀ R) := fun R ↦ memLatticeL2_smul (c R) (hw_L2 R)
    have hu₀_sub_lim : Tendsto (fun R : ℕ ↦ latticeL2Sq (fun x ↦ u₀ R x - u x)) atTop (𝓝 0) := by
      have hmaj_lim : Tendsto (fun R ↦ 2 * (c R - 1) ^ 2 * latticeL2Sq (w R) +
          2 * latticeL2Sq (fun x ↦ w R x - u x)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R ↦ 2 * (c R - 1) ^ 2 * latticeL2Sq (w R)) atTop (𝓝 0) := by
          simpa using (((hc_lim.sub_const 1).pow 2).const_mul 2).mul hw_lim
        simpa using h1.add (hw_sub_lim.const_mul 2)
      refine squeeze_zero (fun _ ↦ latticeL2Sq_nonneg _) (fun R ↦ ?_) hmaj_lim
      have hw_sum := memLatticeL2_iff.mp (hw_L2 R)
      have hw_sub_sum := memLatticeL2_iff.mp (memLatticeL2_sub (hw_L2 R) hu)
      have hu₀_sub_sum := memLatticeL2_iff.mp (memLatticeL2_sub (hu₀_L2 R) hu)
      have hmaj := (hw_sum.mul_left (2 * (c R - 1) ^ 2)).add (hw_sub_sum.mul_left 2)
      have hpt : ∀ x, (u₀ R x - u x) ^ 2 ≤
          2 * (c R - 1) ^ 2 * (w R x) ^ 2 + 2 * (w R x - u x) ^ 2 := fun x ↦ by
        dsimp [u₀]; nlinarith [sq_nonneg ((c R - 1) * w R x - (w R x - u x))]
      calc
        latticeL2Sq (fun x ↦ u₀ R x - u x)
          ≤ ∑' x, (2 * (c R - 1) ^ 2 * (w R x) ^ 2 + 2 * (w R x - u x) ^ 2) :=
            hu₀_sub_sum.tsum_le_tsum hpt hmaj
        _ = 2 * (c R - 1) ^ 2 * latticeL2Sq (w R) + 2 * latticeL2Sq (fun x ↦ w R x - u x) := by
            rw [(hw_sum.mul_left _).tsum_add (hw_sub_sum.mul_left _), tsum_mul_left,
              tsum_mul_left, ← latticeL2Sq_def, ← latticeL2Sq_def]
    have hE_lim := tendsto_tfdwEnergy_of_tendsto_latticeL2Sq hu₀_L2 hu hu₀_sub_lim
    have hev_pos : ∀ᶠ R in atTop, 0 < latticeL2Sq (w R) := hw_lim.eventually (lt_mem_nhds hpos)
    have hev_lt : ∀ᶠ R in atTop, tfdwEnergy (u₀ R) < tfdwEnergy u + ε :=
      hE_lim.eventually (gt_mem_nhds (lt_add_of_pos_right (tfdwEnergy u) hε))
    obtain ⟨R, hRw_pos, hRE⟩ := (hev_pos.and hev_lt).exists
    refine ⟨R, u₀ R, fun x hx ↦ by simp [u₀, hw_supp R x hx], ?_, hRE⟩
    rw [latticeL2Sq_smul, Real.sq_sqrt (div_nonneg hpos.le hRw_pos.le),
      div_mul_cancel₀ _ hRw_pos.ne']

/-- Finite-support near-minimizer approximation for `tfdwInf`. -/
theorem exists_tfdwEnergy_lt_add_finiteSupport {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    ∃ (R : ℕ) (ψ : (Fin 3 → ℤ) → ℝ),
      (∀ x, x ∉ intL1Ball 0 R → ψ x = 0) ∧ latticeL2Sq ψ = m ∧
        tfdwEnergy ψ < tfdwInf m + ε := by
  obtain ⟨φ, hφ, hφm, hφE⟩ := exists_tfdwEnergy_lt_add hm (half_pos hε)
  obtain ⟨R, ψ, hψ_supp, hψm, hψE⟩ := exists_finiteSupport_tfdwEnergy_lt hφ (half_pos hε)
  exact ⟨R, ψ, hψ_supp, hψm.trans hφm, by linarith⟩

private lemma tfdwEnergy_add_of_sep {u v : (Fin 3 → ℤ) → ℝ} {D : ℕ} (hD : 3 ≤ D)
    (hu : MemLatticeL2 u) (hv : MemLatticeL2 v)
    (hsep : ∀ x y : Fin 3 → ℤ, u x ≠ 0 → v y ≠ 0 → D ≤ intL1Dist x y) :
    latticeL2Sq (fun x ↦ u x + v x) = latticeL2Sq u + latticeL2Sq v ∧
      tfdwEnergy (fun x ↦ u x + v x) = tfdwEnergy u + tfdwEnergy v + 2 * tfdwCoulomb u v := by
  have hdisj : ∀ z : Fin 3 → ℤ, u z = 0 ∨ v z = 0 := fun z ↦ by
    by_contra hnot
    push Not at hnot
    have h := hsep z z hnot.1 hnot.2
    simp only [intL1Dist_self] at h
    omega
  have hL2 : latticeL2Sq (fun x ↦ u x + v x) = latticeL2Sq u + latticeL2Sq v := by
    have hpt : ∀ x, (u x + v x) ^ 2 = (u x) ^ 2 + (v x) ^ 2 := fun x ↦ by
      rcases hdisj x with h | h <;> simp [h]
    rw [latticeL2Sq_def, tsum_congr hpt,
      (memLatticeL2_iff.mp hu).tsum_add (memLatticeL2_iff.mp hv),
      ← latticeL2Sq_def, ← latticeL2Sq_def]
  have hDir : latticeDirichletEnergy (fun x ↦ u x + v x) =
      latticeDirichletEnergy u + latticeDirichletEnergy v := by
    have hgrad : ∀ z : Fin 3 → ℤ, latticeGradSq (fun x ↦ u x + v x) z =
        latticeGradSq u z + latticeGradSq v z := fun z ↦ by
      have hnbhd : (∀ y ∈ insert z (intLatticeNeighbors z), u y = 0) ∨
          (∀ y ∈ insert z (intLatticeNeighbors z), v y = 0) := by
        by_contra hnot
        push Not at hnot
        obtain ⟨⟨x, hx, hux⟩, ⟨y, hy, hvy⟩⟩ := hnot
        have hdist : ∀ a, a ∈ insert z (intLatticeNeighbors z) → intL1Dist z a ≤ 1 := fun a ha ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · simp
          · exact (intLatticeGraph_adj_iff_intL1Dist_eq_one.mp
              (mem_intLatticeNeighbors.mp ha')).le
        have hxy : intL1Dist x y ≤ 2 :=
          (intL1Dist_triangle x z y).trans (by
            rw [intL1Dist_comm x z]
            exact Nat.add_le_add (hdist x hx) (hdist y hy))
        have h3 := hsep x y hux hvy
        omega
      rw [latticeGradSq_eq_sum, latticeGradSq_eq_sum, latticeGradSq_eq_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rcases hnbhd with h | h <;>
        simp [h z (Finset.mem_insert_self z _), h y (Finset.mem_insert_of_mem hy)]
    rw [latticeDirichletEnergy_def, tsum_congr hgrad,
      (summable_latticeGradSq_of_memLatticeL2 hu).tsum_add
        (summable_latticeGradSq_of_memLatticeL2 hv),
      ← latticeDirichletEnergy_def, ← latticeDirichletEnergy_def]
  have hpot : (∑' x : Fin 3 → ℤ, tfdwPot ((u x + v x) ^ 2)) =
      (∑' x : Fin 3 → ℤ, tfdwPot ((u x) ^ 2)) + ∑' x : Fin 3 → ℤ, tfdwPot ((v x) ^ 2) := by
    have hpt : ∀ x, tfdwPot ((u x + v x) ^ 2) = tfdwPot ((u x) ^ 2) + tfdwPot ((v x) ^ 2) :=
      fun x ↦ by rcases hdisj x with h | h <;> simp [h]
    rw [tsum_congr hpt,
      (summable_tfdwPot_sq_of_memLatticeL2 hu).tsum_add (summable_tfdwPot_sq_of_memLatticeL2 hv)]
  have hcoul : tfdwCoulomb (fun x ↦ u x + v x) (fun x ↦ u x + v x) =
      tfdwCoulomb u u + tfdwCoulomb v v + 2 * tfdwCoulomb u v := by
    have hs1 := summable_tfdwCoulomb_of_memLatticeL2 hu hu
    have hs2 := summable_tfdwCoulomb_of_memLatticeL2 hv hv
    have hs3 := summable_tfdwCoulomb_of_memLatticeL2 hu hv
    have hs4 := summable_tfdwCoulomb_of_memLatticeL2 hv hu
    have hpt : ∀ z : (Fin 3 → ℤ) × (Fin 3 → ℤ),
        (if z.1 = z.2 then 0 else
          (u z.1 + v z.1) ^ 2 * (u z.2 + v z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ)) =
          (if z.1 = z.2 then 0 else (u z.1) ^ 2 * (u z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ)) +
          (if z.1 = z.2 then 0 else (v z.1) ^ 2 * (v z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ)) +
          ((if z.1 = z.2 then 0 else (u z.1) ^ 2 * (v z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ)) +
           (if z.1 = z.2 then 0 else (v z.1) ^ 2 * (u z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ))) := by
      intro z
      by_cases h12 : z.1 = z.2
      · simp [h12]
      · simp only [h12, ↓reduceIte]
        have hsq1 : (u z.1 + v z.1) ^ 2 = (u z.1) ^ 2 + (v z.1) ^ 2 := by
          rcases hdisj z.1 with h | h <;> simp [h]
        have hsq2 : (u z.2 + v z.2) ^ 2 = (u z.2) ^ 2 + (v z.2) ^ 2 := by
          rcases hdisj z.2 with h | h <;> simp [h]
        rw [hsq1, hsq2]; ring
    rw [tfdwCoulomb_def, tsum_congr hpt, (hs1.add hs2).tsum_add (hs3.add hs4), hs1.tsum_add hs2,
      hs3.tsum_add hs4, ← tfdwCoulomb_def, ← tfdwCoulomb_def, ← tfdwCoulomb_def,
      ← tfdwCoulomb_def, tfdwCoulomb_comm v u]
    ring
  refine ⟨hL2, ?_⟩
  rw [tfdwEnergy_def, tfdwEnergy_def, tfdwEnergy_def, hDir, hpot, hcoul]
  ring

/-- Subadditivity of `tfdwInf` against an arbitrary `MemLatticeL2` profile:
$I_{\|u\|_{\ell^2}^2 + m_2} \le E(u) + I_{m_2}$ for $m_2 \ge 0$. -/
theorem tfdwInf_le_add_of_memLatticeL2 {u : (Fin 3 → ℤ) → ℝ} (hu : MemLatticeL2 u)
    {m₂ : ℝ} (hm₂ : 0 ≤ m₂) :
    tfdwInf (latticeL2Sq u + m₂) ≤ tfdwEnergy u + tfdwInf m₂ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨R₁, u₀, hu₀_supp, hu₀m, hu₀E⟩ := exists_finiteSupport_tfdwEnergy_lt hu hε3
  obtain ⟨R₂, ψ, hψ_supp, hψm, hψE⟩ := exists_tfdwEnergy_lt_add_finiteSupport hm₂ hε3
  obtain ⟨L, hL⟩ := exists_nat_gt (6 * (latticeL2Sq u * m₂) / ε)
  let t : Fin 3 → ℤ := intAxisPoint 3 0 ((R₁ + R₂ + L + 3 : ℕ) : ℤ)
  let ψ' : (Fin 3 → ℤ) → ℝ := fun x ↦ ψ (x + t)
  have hu₀_L2 : MemLatticeL2 u₀ := memLatticeL2_of_finite_support
    ((intL1Ball 0 R₁).finite_toSet.subset fun x hx ↦ by
      by_contra hnot; exact hx (hu₀_supp x hnot))
  have hψ_L2 : MemLatticeL2 ψ := memLatticeL2_of_finite_support
    ((intL1Ball 0 R₂).finite_toSet.subset fun x hx ↦ by
      by_contra hnot; exact hx (hψ_supp x hnot))
  have hψ'_L2 : MemLatticeL2 ψ' := (memLatticeL2_translate t).mpr hψ_L2
  have hsep : ∀ x y : Fin 3 → ℤ, u₀ x ≠ 0 → ψ' y ≠ 0 → L + 3 ≤ intL1Dist x y := by
    intro x y hux hψy
    have hxB : intL1Dist 0 x ≤ R₁ := by
      by_contra hnot; exact hux (hu₀_supp x (by simpa [mem_intL1Ball] using hnot))
    have hyB : intL1Dist y (-t) ≤ R₂ := by
      have hmem : y + t ∈ intL1Ball 0 R₂ := by
        by_contra hnot; exact hψy (hψ_supp (y + t) hnot)
      rw [mem_intL1Ball, intL1Dist_zero_left] at hmem
      rwa [intL1Dist_def, sub_neg_eq_add]
    have ht_dist : intL1Dist 0 (-t) = R₁ + R₂ + L + 3 := by
      rw [intL1Dist_zero_left, intL1Norm_neg, intL1Norm_intAxisPoint]; omega
    have htri := (intL1Dist_triangle 0 x (-t)).trans
      (Nat.add_le_add_left (intL1Dist_triangle x y (-t)) (intL1Dist 0 x))
    omega
  obtain ⟨hw_L2Sq, hEw⟩ := tfdwEnergy_add_of_sep (by omega : 3 ≤ L + 3) hu₀_L2 hψ'_L2 hsep
  rw [hu₀m, latticeL2Sq_translate, hψm] at hw_L2Sq
  rw [tfdwEnergy_translate] at hEw
  have hcoul_cross : 2 * tfdwCoulomb u₀ ψ' < ε / 3 := by
    obtain ⟨hprod, htsum_prod⟩ := tsum_prod_mul (memLatticeL2_iff.mp hu₀_L2)
      (memLatticeL2_iff.mp hψ'_L2) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    have hL_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have hpt : ∀ z : (Fin 3 → ℤ) × (Fin 3 → ℤ),
        (if z.1 = z.2 then 0 else (u₀ z.1) ^ 2 * (ψ' z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ)) ≤
          ((L + 1 : ℕ) : ℝ)⁻¹ * ((u₀ z.1) ^ 2 * (ψ' z.2) ^ 2) := fun z ↦ by
      by_cases h12 : z.1 = z.2
      · simp only [h12, ↓reduceIte]; positivity
      · by_cases hzero : u₀ z.1 = 0 ∨ ψ' z.2 = 0
        · rcases hzero with h | h <;> simp [h12, h]
        · push Not at hzero
          have h3 := hsep z.1 z.2 hzero.1 hzero.2
          have hdist : ((L + 1 : ℕ) : ℝ) ≤ (intL1Dist z.1 z.2 : ℝ) := by
            exact_mod_cast (by omega : L + 1 ≤ intL1Dist z.1 z.2)
          rw [ite_eq_right h12, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hL_pos hdist
    have hle : tfdwCoulomb u₀ ψ' ≤ latticeL2Sq u * m₂ / ((L + 1 : ℕ) : ℝ) := by
      rw [tfdwCoulomb_def]
      calc
        ∑' z : (Fin 3 → ℤ) × (Fin 3 → ℤ),
            (if z.1 = z.2 then 0 else (u₀ z.1) ^ 2 * (ψ' z.2) ^ 2 / (intL1Dist z.1 z.2 : ℝ))
          ≤ ∑' z : (Fin 3 → ℤ) × (Fin 3 → ℤ),
              ((L + 1 : ℕ) : ℝ)⁻¹ * ((u₀ z.1) ^ 2 * (ψ' z.2) ^ 2) :=
            (summable_tfdwCoulomb_of_memLatticeL2 hu₀_L2 hψ'_L2).tsum_le_tsum hpt
              (hprod.mul_left _)
        _ = ((L + 1 : ℕ) : ℝ)⁻¹ * (latticeL2Sq u * m₂) := by
            rw [tsum_mul_left, htsum_prod, ← latticeL2Sq_def, ← latticeL2Sq_def,
              hu₀m, latticeL2Sq_translate, hψm]
        _ = latticeL2Sq u * m₂ / ((L + 1 : ℕ) : ℝ) := inv_mul_eq_div _ _
    have hL1 : 6 * (latticeL2Sq u * m₂) / ε < ((L + 1 : ℕ) : ℝ) :=
      hL.trans (by push_cast; linarith)
    rw [div_lt_iff₀ hε] at hL1
    have hbound : 2 * (latticeL2Sq u * m₂ / ((L + 1 : ℕ) : ℝ)) < ε / 3 := by
      rw [mul_div_assoc', div_lt_iff₀ hL_pos]; linarith
    linarith
  have hinf := tfdwInf_le_of_mem (memLatticeL2_add hu₀_L2 hψ'_L2) hw_L2Sq
  linarith

/-- Subadditivity of `tfdwInf`: $I_{m_1 + m_2} \le I_{m_1} + I_{m_2}$ for
$m_1, m_2 \ge 0$. -/
theorem tfdwInf_add_le {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    tfdwInf (m₁ + m₂) ≤ tfdwInf m₁ + tfdwInf m₂ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨u, hu, hum, huE⟩ := exists_tfdwEnergy_lt_add hm₁ hε
  have hsub := tfdwInf_le_add_of_memLatticeL2 hu hm₂
  rw [hum] at hsub
  linarith

/-- Two-profile splitting inequality for any TFDW minimizer $\varphi$ of mass $m$:
for any $u \in \ell^2(\mathbb{Z}^3)$ with $\|u\|_{\ell^2}^2 \le m$,
$E(\varphi) \le E(u) + I_{m - \|u\|_{\ell^2}^2}$. -/
theorem tfdwEnergy_split_le_of_isTfdwMinimizer {m : ℝ} {φ u : (Fin 3 → ℤ) → ℝ}
    (hφ : IsTfdwMinimizer m φ) (hu : MemLatticeL2 u) (hmu : latticeL2Sq u ≤ m) :
    tfdwEnergy φ ≤ tfdwEnergy u + tfdwInf (m - latticeL2Sq u) := by
  obtain ⟨_, _, hφE⟩ := isTfdwMinimizer_iff.mp hφ
  have hsub := tfdwInf_le_add_of_memLatticeL2 hu (sub_nonneg.mpr hmu)
  rwa [add_sub_cancel, ← hφE] at hsub

/-- **TFDW Brézis–Lieb energy splitting.** If $\{u_n\}$ is bounded in $\ell^2(\mathbb{Z}^3)$ and
converges pointwise to $v$, then $v \in \ell^2(\mathbb{Z}^3)$ and
$E(u_n) - E(u_n - v) \to E(v)$ as $n \to \infty$. -/
theorem tendsto_tfdwEnergy_sub {M : ℝ} {u : ℕ → (Fin 3 → ℤ) → ℝ} {v : (Fin 3 → ℤ) → ℝ}
    (hu : ∀ n, MemLatticeL2 (u n)) (hu_bdd : ∀ n, latticeL2Sq (u n) ≤ M)
    (hlim : ∀ x : Fin 3 → ℤ, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    MemLatticeL2 v ∧
      Tendsto (fun n ↦ tfdwEnergy (u n) - tfdwEnergy (fun x ↦ u n x - v x))
        atTop (𝓝 (tfdwEnergy v)) := by
  have hbl2 := discrete_brezis_lieb_subset (Ω := Set.univ) (q := 2) (M := M) (by norm_num)
    (fun n ↦ by
      simpa only [Function.comp_def, Real.rpow_two, sq_abs] using
        (memLatticeL2_iff.mp (hu n)).comp_injective Subtype.val_injective)
    (fun n ↦ by
      have h : (∑' x : (Set.univ : Set (Fin 3 → ℤ)), |u n x.1| ^ (2 : ℝ)) = latticeL2Sq (u n) := by
        rw [latticeL2Sq_def, ← (Equiv.Set.univ (Fin 3 → ℤ)).tsum_eq]
        exact tsum_congr fun x ↦ by simp
      rw [h]
      exact hu_bdd n)
    (fun x _ ↦ hlim x)
  have hv : MemLatticeL2 v := by
    rw [memLatticeL2_iff, ← (Equiv.Set.univ (Fin 3 → ℤ)).summable_iff]
    simpa only [Function.comp_def, Equiv.Set.univ_apply, Real.rpow_two, sq_abs] using hbl2.1
  have hsub_L2 : ∀ n, MemLatticeL2 (fun x ↦ u n x - v x) := fun n ↦ memLatticeL2_sub (hu n) hv
  have hM_nn : 0 ≤ M := (latticeL2Sq_nonneg (u 0)).trans (hu_bdd 0)
  have hDir : Tendsto (fun n ↦ latticeDirichletEnergy (u n) -
      latticeDirichletEnergy (fun x ↦ u n x - v x)) atTop (𝓝 (latticeDirichletEnergy v)) := by
    simp_rw [latticeDirichletEnergy_eq_sum_axis (hu _),
      latticeDirichletEnergy_eq_sum_axis (hsub_L2 _), latticeDirichletEnergy_eq_sum_axis hv,
      ← Finset.sum_sub_distrib]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hbl := tendsto_tsum_abs_rpow_sub (q := 2) (M := 12 * M) (by norm_num)
      (u := fun n x ↦ u n (x + intAxisPoint 3 i 1) - u n x)
      (v := fun x ↦ v (x + intAxisPoint 3 i 1) - v x)
      (fun n ↦ by
        simpa only [Real.rpow_two, sq_abs] using
          summable_axis_diff_sq_of_summable_sq (memLatticeL2_iff.mp (hu n)) i)
      (fun n ↦ by
        have hle1 : (∑' x : Fin 3 → ℤ, |u n (x + intAxisPoint 3 i 1) - u n x| ^ (2 : ℝ)) ≤
            latticeDirichletEnergy (u n) := by
          simp_rw [Real.rpow_two, sq_abs]
          rw [latticeDirichletEnergy_eq_sum_axis (hu n)]
          exact Finset.single_le_sum (f := fun j : Fin 3 ↦
              ∑' x : Fin 3 → ℤ, (u n (x + intAxisPoint 3 j 1) - u n x) ^ 2)
            (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
        exact hle1.trans ((latticeDirichletEnergy_le_twelve_mul_latticeL2Sq (hu n)).trans
          (mul_le_mul_of_nonneg_left (hu_bdd n) (by norm_num))))
      (fun x ↦ (hlim (x + intAxisPoint 3 i 1)).sub (hlim x))
    simp_rw [Real.rpow_two, sq_abs] at hbl
    refine hbl.congr fun n ↦ ?_
    congr 2
    exact funext fun x ↦ by ring
  have hbound_rpow : ∀ {p : ℝ}, 2 ≤ p → ∀ n,
      (∑' x : Fin 3 → ℤ, |u n x| ^ p) ≤ M ^ (p / 2) := by
    intro p hp n
    have hp_pos : 0 < p := by linarith
    have hle := rpow_tsum_abs_rpow_le_sq hp (memLatticeL2_iff.mp (hu n))
    have hp_rpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _) hle hp_pos.le
    rw [← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, ← latticeL2Sq_def,
      ← Real.rpow_mul (latticeL2Sq_nonneg _), one_div_mul_eq_div] at hp_rpow
    exact hp_rpow.trans (Real.rpow_le_rpow (latticeL2Sq_nonneg _) (hu_bdd n) (by linarith))
  have hp_bl : ∀ {p : ℝ}, 2 ≤ p →
      Tendsto (fun n ↦ (∑' x : Fin 3 → ℤ, |u n x| ^ p) - ∑' x, |u n x - v x| ^ p)
        atTop (𝓝 (∑' x : Fin 3 → ℤ, |v x| ^ p)) := fun {p} hp ↦
    tendsto_tsum_abs_rpow_sub (q := p) (M := M ^ (p / 2)) (by linarith)
      (fun n ↦ summable_abs_rpow_of_memLatticeL2 (hu n) hp) (hbound_rpow hp) hlim
  have h10 := hp_bl (p := 10 / 3) (by norm_num)
  have h8 := hp_bl (p := 8 / 3) (by norm_num)
  have hCoul : Tendsto (fun n ↦
      tfdwCoulomb (u n) (u n) - tfdwCoulomb (fun x ↦ u n x - v x) (fun x ↦ u n x - v x))
      atTop (𝓝 (tfdwCoulomb v v)) := by
    have hnonloc := discrete_nonlocal_brezis_lieb (N := 3) (α := 2) (p := 2) (M := M ^ (6 / 5 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (fun n ↦ by
        have hs := summable_abs_rpow_of_memLatticeL2 (hu n) (p := 12 / 5) (by norm_num)
        simpa only [show 2 * ((3 : ℕ) : ℝ) * 2 / (((3 : ℕ) : ℝ) + 2) = 12 / 5 by norm_num] using hs)
      (fun n ↦ by
        have hle := hbound_rpow (p := 12 / 5) (by norm_num) n
        simpa only [show 2 * ((3 : ℕ) : ℝ) * 2 / (((3 : ℕ) : ℝ) + 2) = 12 / 5 by norm_num,
          show (12 / 5 : ℝ) / 2 = 6 / 5 by norm_num] using hle)
      hlim
    simpa only [← tfdwCoulomb_eq_discreteL1RieszSum, Real.rpow_two, sq_abs] using hnonloc
  refine ⟨hv, ?_⟩
  have hlim_eq : ∀ n, tfdwEnergy (u n) - tfdwEnergy (fun x ↦ u n x - v x) =
      (latticeDirichletEnergy (u n) - latticeDirichletEnergy (fun x ↦ u n x - v x)) +
      ((∑' x : Fin 3 → ℤ, |u n x| ^ (10 / 3 : ℝ)) - ∑' x, |u n x - v x| ^ (10 / 3 : ℝ)) -
      ((∑' x : Fin 3 → ℤ, |u n x| ^ (8 / 3 : ℝ)) - ∑' x, |u n x - v x| ^ (8 / 3 : ℝ)) +
      (tfdwCoulomb (u n) (u n) -
        tfdwCoulomb (fun x ↦ u n x - v x) (fun x ↦ u n x - v x)) := fun n ↦ by
    rw [tfdwEnergy_def, tfdwEnergy_def, tsum_tfdwPot_sq_eq_sub (hu n),
      tsum_tfdwPot_sq_eq_sub (hsub_L2 n)]
    ring
  simp_rw [hlim_eq]
  rw [tfdwEnergy_def, tsum_tfdwPot_sq_eq_sub hv]
  have hcomb := ((hDir.add h10).sub h8).add hCoul
  simpa only [add_sub_assoc] using hcomb

end TfdwEnergyScalingAndContinuity

end Papers.arxiv_2304_12850
