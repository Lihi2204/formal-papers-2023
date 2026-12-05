module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhu, Yifeng Xiong, Junsheng Mu, Ronghui
   Zhang, Xiaojun Jing, "Efficient Spectrum Sharing Between Coexisting OFDM Radar and Downlink
   Multiuser Communication Systems", arXiv:2308.02298 (v1), https://arxiv.org/abs/2308.02298.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model and Optimization Formulations for OFDM Radar-Communication Coexistence

This module formalizes the system model and optimization problem formulations for spectrum sharing
between an orthogonal frequency division multiplexing (OFDM) radar system and a downlink multiuser
communication system across $N$ subcarriers and $K$ communication users.

## Main declarations

- `Papers.arxiv_2308_02298.cuReceivedSignal`: downlink received signal at communication user $k$.
- `Papers.arxiv_2308_02298.subcarrierRate`: achievable data rate of communication user $k$ on
  subcarrier $n$ under binary sharing factor $f_{n,k}$.
- `Papers.arxiv_2308_02298.userRate`: total achievable data rate of communication user $k$ across
  all $N$ subcarriers.
- `Papers.arxiv_2308_02298.radarReceivedSignal`: received signal at the radar receiver.
- `Papers.arxiv_2308_02298.radarSINR`: radar receiver signal-to-interference-plus-noise ratio
  (SINR) under subcarrier sharing factors $f_{n,k}$ and communication power vector $P_n^c$.
- `Papers.arxiv_2308_02298.origSumRate`: total multiuser sum-rate objective of the original
  mixed-integer optimization problem.
- `Papers.arxiv_2308_02298.IsBinarySharing`: binary constraint $f_{n,k} \in \{0, 1\}$.
- `Papers.arxiv_2308_02298.IsExclusiveSharing`: exclusivity constraint
  $\sum_{k=1}^K f_{n,k} \le 1$.
- `Papers.arxiv_2308_02298.IsOrigFeasible`: full feasibility predicate of the original
  mixed-integer problem.
- `Papers.arxiv_2308_02298.relaxedSubcarrierRate`: continuous relaxed communication rate on
  subcarrier $n$ for user $k$ with auxiliary variable $w_{n,k}$ and penalty factor $\eta$.
- `Papers.arxiv_2308_02298.relaxedRadarSINR`: radar SINR expressed in terms of continuous
  communication power variables $w_{n,k} = f_{n,k} P_n^c$.
- `Papers.arxiv_2308_02298.relaxedSumRate`: total multiuser sum-rate objective of the continuous
  relaxed optimization problem.
- `Papers.arxiv_2308_02298.IsRelaxedFeasible`: feasibility predicate of the continuous relaxed
  problem with componentwise peak power bounds $0 \le w_{n,k} \le P_c$.
- `Papers.arxiv_2308_02298.IsRelaxedSubcarrierSumFeasible`: repaired feasibility predicate of the
  continuous relaxed problem with per-subcarrier sum bounds $\sum_{k=1}^K w_{n,k} \le P_c$.
- `Papers.arxiv_2308_02298.relaxedSubcarrierRate_mul_eq_subcarrierRate`: vanishing of the
  multiplexing penalty term under binary exclusive subcarrier assignments.
- `Papers.arxiv_2308_02298.isRelaxedSubcarrierSumFeasible_mul_of_isOrigFeasible`: embedding of any
  feasible solution of the original mixed-integer problem into the continuous relaxation.

## Source correspondence

- `cuReceivedSignal`: `\label{CU-Signal}` in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
- `subcarrierRate`: `\label{subcarrier-rate-n}` in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
- `userRate`: `\label{subcarrier-rate-k}` in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
- `radarReceivedSignal`: `\label{Radar-Signal}` in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
- `radarSINR`: `\label{SINR}` in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
- `origSumRate`: `\label{O-main}` in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
- `IsBinarySharing`: `\label{O-1}` in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
- `IsExclusiveSharing`: `\label{O-2}` in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
- `IsOrigFeasible`: `\label{Optimization Problem}` (`\label{O-1}`, `\label{O-2}`,
  `\label{SINR-Constraint}`, `\label{O-4}`, `\label{O-5}`, `\label{O-6}`, `\label{O-7}`) in
  `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
- `relaxedSubcarrierRate`: `\label{subcarrier-rate-n-1}` in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v1`).
- `relaxedSumRate`: `\label{O-main-re}` in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
- `IsRelaxedFeasible` and `IsRelaxedSubcarrierSumFeasible`: `\label{Optimization Problem re}`
  (`\label{O-re-1}` through `\label{O-re-5}`) in `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
-/

@[expose] public section

namespace Papers.arxiv_2308_02298

open Finset

section SystemModel

variable {N K : ℕ}

/-- Downlink received signal at communication user $k$ across $N$ subcarriers:
$\sum_{n=1}^N f_{n,k} (x_k P_n^c h_{n,k}^2 + x_r P_n^r s_{n,k}^2 + m_k)$, with complex baseband
symbols $x_k, x_r \in \mathbb{C}$ and additive complex noise $m_k \in \mathbb{C}$. -/
def cuReceivedSignal (h s f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ)
    (xC : Fin K → ℂ) (xR : ℂ) (mC : Fin K → ℂ) (k : Fin K) : ℂ :=
  ∑ n : Fin N, (f n k : ℂ) *
    (xC k * (pC n : ℂ) * ((h n k) ^ 2 : ℂ) + xR * (pR n : ℂ) * ((s n k) ^ 2 : ℂ) + mC k)

theorem cuReceivedSignal_def (h s f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ)
    (xC : Fin K → ℂ) (xR : ℂ) (mC : Fin K → ℂ) (k : Fin K) :
    cuReceivedSignal h s f pC pR xC xR mC k =
      ∑ n : Fin N, (f n k : ℂ) *
        (xC k * (pC n : ℂ) * ((h n k) ^ 2 : ℂ) + xR * (pR n : ℂ) * ((s n k) ^ 2 : ℂ) + mC k) :=
  rfl

@[simp]
theorem cuReceivedSignal_zero_sharing (h s : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ)
    (xC : Fin K → ℂ) (xR : ℂ) (mC : Fin K → ℂ) (k : Fin K) :
    cuReceivedSignal h s (fun _ _ ↦ 0) pC pR xC xR mC k = 0 := by
  simp [cuReceivedSignal]

/-- Achievable data rate of communication user $k$ on subcarrier $n$:
$R_{n,k} = f_{n,k} \log_2(1 + \frac{h_{n,k}^2 P_n^c}{s_{n,k}^2 P_n^r + \sigma_{c,k}^2})$. -/
noncomputable def subcarrierRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  f n k * Real.logb 2 (1 + (h n k) ^ 2 * pC n / ((s n k) ^ 2 * pR n + (σc k) ^ 2))

theorem subcarrierRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    subcarrierRate h s σc f pC pR n k =
      f n k * Real.logb 2 (1 + (h n k) ^ 2 * pC n / ((s n k) ^ 2 * pR n + (σc k) ^ 2)) :=
  rfl

@[simp]
theorem subcarrierRate_zero_sharing (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) (n : Fin N) (k : Fin K)
    (hf : f n k = 0) :
    subcarrierRate h s σc f pC pR n k = 0 := by
  simp [subcarrierRate, hf]

@[simp]
theorem subcarrierRate_one_sharing (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) (n : Fin N) (k : Fin K)
    (hf : f n k = 1) :
    subcarrierRate h s σc f pC pR n k =
      Real.logb 2 (1 + (h n k) ^ 2 * pC n / ((s n k) ^ 2 * pR n + (σc k) ^ 2)) := by
  simp [subcarrierRate, hf]

@[simp]
theorem subcarrierRate_zero_power (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) (n : Fin N) (k : Fin K)
    (hp : pC n = 0) :
    subcarrierRate h s σc f pC pR n k = 0 := by
  simp [subcarrierRate, hp]

/-- The achievable subcarrier rate $R_{n,k}$ is non-negative whenever $f_{n,k} \ge 0$,
$P_n^c \ge 0$, and $P_n^r \ge 0$. -/
theorem subcarrierRate_nonneg (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) (n : Fin N) (k : Fin K)
    (hf : 0 ≤ f n k) (hpC : 0 ≤ pC n) (hpR : 0 ≤ pR n) :
    0 ≤ subcarrierRate h s σc f pC pR n k := by
  rw [subcarrierRate_def]
  apply mul_nonneg hf
  apply Real.logb_nonneg (by norm_num)
  have hdiv : 0 ≤ (h n k) ^ 2 * pC n / ((s n k) ^ 2 * pR n + (σc k) ^ 2) := by
    positivity
  linarith

/-- Total achievable data rate of communication user $k$ across all $N$ subcarriers:
$R_k = \sum_{n=1}^N R_{n,k}$. -/
noncomputable def userRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) (k : Fin K) : ℝ :=
  ∑ n : Fin N, subcarrierRate h s σc f pC pR n k

theorem userRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) (k : Fin K) :
    userRate h s σc f pC pR k = ∑ n : Fin N, subcarrierRate h s σc f pC pR n k :=
  rfl

theorem userRate_nonneg (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) (k : Fin K)
    (hf : ∀ n, 0 ≤ f n k) (hpC : ∀ n, 0 ≤ pC n) (hpR : ∀ n, 0 ≤ pR n) :
    0 ≤ userRate h s σc f pC pR k :=
  sum_nonneg fun n _ ↦ subcarrierRate_nonneg h s σc f pC pR n k (hf n) (hpC n) (hpR n)

/-- Received signal at the radar receiver across all $N$ subcarriers:
$y_r = \sum_{n=1}^N (x_r P_n^r g_n^2 + \sum_{k=1}^K f_{n,k} x_k P_n^c u_n^2 + m_r)$, with complex
baseband symbols $x_k, x_r \in \mathbb{C}$ and additive complex noise $m_r \in \mathbb{C}$. -/
def radarReceivedSignal (g u : Fin N → ℝ) (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ)
    (xC : Fin K → ℂ) (xR mR : ℂ) : ℂ :=
  ∑ n : Fin N, (xR * (pR n : ℂ) * ((g n) ^ 2 : ℂ) +
    (∑ k : Fin K, (f n k : ℂ) * xC k * (pC n : ℂ) * ((u n) ^ 2 : ℂ)) + mR)

theorem radarReceivedSignal_def (g u : Fin N → ℝ) (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ)
    (xC : Fin K → ℂ) (xR mR : ℂ) :
    radarReceivedSignal g u f pC pR xC xR mR =
      ∑ n : Fin N, (xR * (pR n : ℂ) * ((g n) ^ 2 : ℂ) +
        (∑ k : Fin K, (f n k : ℂ) * xC k * (pC n : ℂ) * ((u n) ^ 2 : ℂ)) + mR) :=
  rfl

/-- Signal-to-interference-plus-noise ratio (SINR) at the radar receiver under sharing factors
$f_{n,k}$ and communication power vector $P_n^c$:
$\mathrm{SINR} =
  \frac{\sum_{n=1}^N g_n^2 P_n^r}{\sum_{n=1}^N (\sum_{k=1}^K u_n^2 f_{n,k} P_n^c + \sigma_r^2)}$. -/
noncomputable def radarSINR (g u : Fin N → ℝ) (σr : ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, (g n) ^ 2 * pR n) /
    (∑ n : Fin N, ((∑ k : Fin K, (u n) ^ 2 * f n k * pC n) + σr ^ 2))

theorem radarSINR_def (g u : Fin N → ℝ) (σr : ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) :
    radarSINR g u σr f pC pR =
      (∑ n : Fin N, (g n) ^ 2 * pR n) /
        (∑ n : Fin N, ((∑ k : Fin K, (u n) ^ 2 * f n k * pC n) + σr ^ 2)) :=
  rfl

/-- Total multiuser sum-rate objective of the original mixed-integer optimization problem:
$\sum_{k=1}^K \sum_{n=1}^N
  f_{n,k} \log_2(1 + \frac{h_{n,k}^2 P_n^c}{s_{n,k}^2 P_n^r + \sigma_{c,k}^2})$. -/
noncomputable def origSumRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N, subcarrierRate h s σc f pC pR n k

theorem origSumRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) :
    origSumRate h s σc f pC pR =
      ∑ k : Fin K, ∑ n : Fin N, subcarrierRate h s σc f pC pR n k :=
  rfl

theorem origSumRate_eq_sum_userRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) :
    origSumRate h s σc f pC pR = ∑ k : Fin K, userRate h s σc f pC pR k :=
  rfl

/-- Binary subcarrier selection constraint $f_{n,k} \in \{0, 1\}$ for all $n, k$. -/
def IsBinarySharing (f : Fin N → Fin K → ℝ) : Prop :=
  ∀ n k, f n k = 0 ∨ f n k = 1

@[simp]
theorem isBinarySharing_iff (f : Fin N → Fin K → ℝ) :
    IsBinarySharing f ↔ ∀ n k, f n k = 0 ∨ f n k = 1 :=
  Iff.rfl

theorem IsBinarySharing.nonneg {f : Fin N → Fin K → ℝ} (hf : IsBinarySharing f)
    (n : Fin N) (k : Fin K) : 0 ≤ f n k := by
  rcases hf n k with h0 | h1
  · linarith
  · linarith

/-- Subcarrier exclusivity constraint $\sum_{k=1}^K f_{n,k} \le 1$ for every subcarrier $n$. -/
def IsExclusiveSharing (f : Fin N → Fin K → ℝ) : Prop :=
  ∀ n, ∑ k : Fin K, f n k ≤ 1

@[simp]
theorem isExclusiveSharing_iff (f : Fin N → Fin K → ℝ) :
    IsExclusiveSharing f ↔ ∀ n, ∑ k : Fin K, f n k ≤ 1 :=
  Iff.rfl

/-- Under binary and exclusive sharing, if subcarrier $n$ is assigned to user $k$ ($f_{n,k} = 1$),
then $f_{n,i} = 0$ for every other user $i \ne k$. -/
theorem IsBinarySharing.eq_zero_of_ne_of_eq_one {f : Fin N → Fin K → ℝ}
    (hbin : IsBinarySharing f) (hexcl : IsExclusiveSharing f)
    {n : Fin N} {k i : Fin K} (hk : f n k = 1) (hne : i ≠ k) :
    f n i = 0 := by
  have hsum : ∑ j : Fin K, f n j ≤ 1 := hexcl n
  rw [← add_sum_erase univ (fun j ↦ f n j) (mem_univ k), hk] at hsum
  have herase_nonneg : 0 ≤ ∑ j ∈ univ.erase k, f n j :=
    sum_nonneg fun j _ ↦ hbin.nonneg n j
  have hi_mem : i ∈ univ.erase k := mem_erase.mpr ⟨hne, mem_univ i⟩
  have hi_le : f n i ≤ ∑ j ∈ univ.erase k, f n j :=
    single_le_sum (fun j _ ↦ hbin.nonneg n j) hi_mem
  have hi_nonneg : 0 ≤ f n i := hbin.nonneg n i
  linarith

/-- Full feasibility predicate for the original mixed-integer optimization problem. -/
def IsOrigFeasible (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) : Prop :=
  IsBinarySharing f ∧
  IsExclusiveSharing f ∧
  μ ≤ radarSINR g u σr f pC pR ∧
  (∑ k : Fin K, ∑ n : Fin N, f n k * pC n) ≤ PcMax ∧
  (∑ n : Fin N, pR n) ≤ PrMax ∧
  (∀ n, 0 ≤ pC n ∧ pC n ≤ Pc) ∧
  (∀ n, 0 ≤ pR n ∧ pR n ≤ Pr)

theorem isOrigFeasible_def (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) :
    IsOrigFeasible g u σr μ PcMax PrMax Pc Pr f pC pR ↔
      IsBinarySharing f ∧
      IsExclusiveSharing f ∧
      μ ≤ radarSINR g u σr f pC pR ∧
      (∑ k : Fin K, ∑ n : Fin N, f n k * pC n) ≤ PcMax ∧
      (∑ n : Fin N, pR n) ≤ PrMax ∧
      (∀ n, 0 ≤ pC n ∧ pC n ≤ Pc) ∧
      (∀ n, 0 ≤ pR n ∧ pR n ≤ Pr) :=
  Iff.rfl

/-- Relaxed communication data rate of user $k$ on subcarrier $n$ with continuous power allocation
$w_{n,k}$ and multiplexing penalty parameter $\eta$:
$R_{n,k}^{\mathrm{rel}} = \log_2(1 +
  \frac{h_{n,k}^2 w_{n,k}}{s_{n,k}^2 P_n^r + \eta \sum_{i \ne k} h_{n,k}^2 w_{n,i} +
  \sigma_{c,k}^2})$. -/
noncomputable def relaxedSubcarrierRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + (h n k) ^ 2 * w n k /
    ((s n k) ^ 2 * pR n + η * (∑ i ∈ univ.erase k, (h n k) ^ 2 * w n i) + (σc k) ^ 2))

theorem relaxedSubcarrierRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    relaxedSubcarrierRate h s σc η w pR n k =
      Real.logb 2 (1 + (h n k) ^ 2 * w n k /
        ((s n k) ^ 2 * pR n + η * (∑ i ∈ univ.erase k, (h n k) ^ 2 * w n i) + (σc k) ^ 2)) :=
  rfl

@[simp]
theorem relaxedSubcarrierRate_zero_alloc (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) (k : Fin K)
    (hw : w n k = 0) :
    relaxedSubcarrierRate h s σc η w pR n k = 0 := by
  simp [relaxedSubcarrierRate, hw]

/-- Total relaxed data rate of communication user $k$ across all $N$ subcarriers. -/
noncomputable def relaxedUserRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (k : Fin K) : ℝ :=
  ∑ n : Fin N, relaxedSubcarrierRate h s σc η w pR n k

theorem relaxedUserRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (k : Fin K) :
    relaxedUserRate h s σc η w pR k =
      ∑ n : Fin N, relaxedSubcarrierRate h s σc η w pR n k :=
  rfl

/-- Total multiuser sum-rate objective of the continuous relaxed optimization problem:
$\sum_{k=1}^K \sum_{n=1}^N R_{n,k}^{\mathrm{rel}}(w, P^r)$. -/
noncomputable def relaxedSumRate (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N, relaxedSubcarrierRate h s σc η w pR n k

theorem relaxedSumRate_def (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) :
    relaxedSumRate h s σc η w pR =
      ∑ k : Fin K, ∑ n : Fin N, relaxedSubcarrierRate h s σc η w pR n k :=
  rfl

/-- Radar receiver SINR expressed in terms of the continuous power allocation variables
$w_{n,k} = f_{n,k} P_n^c$:
$\mathrm{SINR}(w, P^r) =
  \frac{\sum_{n=1}^N g_n^2 P_n^r}{\sum_{n=1}^N (\sum_{k=1}^K u_n^2 w_{n,k} + \sigma_r^2)}$. -/
noncomputable def relaxedRadarSINR (g u : Fin N → ℝ) (σr : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, (g n) ^ 2 * pR n) /
    (∑ n : Fin N, ((∑ k : Fin K, (u n) ^ 2 * w n k) + σr ^ 2))

theorem relaxedRadarSINR_def (g u : Fin N → ℝ) (σr : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) :
    relaxedRadarSINR g u σr w pR =
      (∑ n : Fin N, (g n) ^ 2 * pR n) /
        (∑ n : Fin N, ((∑ k : Fin K, (u n) ^ 2 * w n k) + σr ^ 2)) :=
  rfl

@[simp]
theorem relaxedRadarSINR_mul_eq_radarSINR (g u : Fin N → ℝ) (σr : ℝ)
    (f : Fin N → Fin K → ℝ) (pC pR : Fin N → ℝ) :
    relaxedRadarSINR g u σr (fun n k ↦ f n k * pC n) pR = radarSINR g u σr f pC pR := by
  simp only [relaxedRadarSINR, radarSINR, mul_assoc]

/-- Verbatim feasibility predicate of the continuous relaxed optimization problem with
componentwise peak power bounds $0 \le w_{n,k} \le P_c$. -/
def IsRelaxedFeasible (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) : Prop :=
  μ ≤ relaxedRadarSINR g u σr w pR ∧
  (∑ k : Fin K, ∑ n : Fin N, w n k) ≤ PcMax ∧
  (∑ n : Fin N, pR n) ≤ PrMax ∧
  (∀ n k, 0 ≤ w n k ∧ w n k ≤ Pc) ∧
  (∀ n, 0 ≤ pR n ∧ pR n ≤ Pr)

theorem isRelaxedFeasible_def (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) :
    IsRelaxedFeasible g u σr μ PcMax PrMax Pc Pr w pR ↔
      μ ≤ relaxedRadarSINR g u σr w pR ∧
      (∑ k : Fin K, ∑ n : Fin N, w n k) ≤ PcMax ∧
      (∑ n : Fin N, pR n) ≤ PrMax ∧
      (∀ n k, 0 ≤ w n k ∧ w n k ≤ Pc) ∧
      (∀ n, 0 ≤ pR n ∧ pR n ≤ Pr) :=
  Iff.rfl

/-- Repaired feasibility predicate of the continuous relaxed optimization problem enforcing the
per-subcarrier total communication power bound $\sum_{k=1}^K w_{n,k} \le P_c$ alongside
$0 \le w_{n,k}$. -/
def IsRelaxedSubcarrierSumFeasible (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) : Prop :=
  μ ≤ relaxedRadarSINR g u σr w pR ∧
  (∑ k : Fin K, ∑ n : Fin N, w n k) ≤ PcMax ∧
  (∑ n : Fin N, pR n) ≤ PrMax ∧
  (∀ n k, 0 ≤ w n k) ∧
  (∀ n, ∑ k : Fin K, w n k ≤ Pc) ∧
  (∀ n, 0 ≤ pR n ∧ pR n ≤ Pr)

theorem isRelaxedSubcarrierSumFeasible_def (g u : Fin N → ℝ) (σr μ PcMax PrMax Pc Pr : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) :
    IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr w pR ↔
      μ ≤ relaxedRadarSINR g u σr w pR ∧
      (∑ k : Fin K, ∑ n : Fin N, w n k) ≤ PcMax ∧
      (∑ n : Fin N, pR n) ≤ PrMax ∧
      (∀ n k, 0 ≤ w n k) ∧
      (∀ n, ∑ k : Fin K, w n k ≤ Pc) ∧
      (∀ n, 0 ≤ pR n ∧ pR n ≤ Pr) :=
  Iff.rfl

/-- Every allocation satisfying the per-subcarrier sum bound $\sum_{k=1}^K w_{n,k} \le P_c$ and
$w_{n,k} \ge 0$ automatically satisfies the componentwise bound $0 \le w_{n,k} \le P_c$. -/
theorem IsRelaxedSubcarrierSumFeasible.toIsRelaxedFeasible
    {g u : Fin N → ℝ} {σr μ PcMax PrMax Pc Pr : ℝ}
    {w : Fin N → Fin K → ℝ} {pR : Fin N → ℝ}
    (hfeas : IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr w pR) :
    IsRelaxedFeasible g u σr μ PcMax PrMax Pc Pr w pR := by
  rcases hfeas with ⟨hsinr, hPcMax, hPrMax, hwnonneg, hwsum, hpR⟩
  refine ⟨hsinr, hPcMax, hPrMax, fun n k ↦ ⟨hwnonneg n k, ?_⟩, hpR⟩
  exact (single_le_sum (fun i _ ↦ hwnonneg n i) (mem_univ k)).trans (hwsum n)

/-- Conversely, when $P_c^{\max} \le P_c$, the total power constraint
$\sum_{k=1}^K \sum_{n=1}^N w_{n,k} \le P_c^{\max}$ implies the per-subcarrier sum bound
$\sum_{k=1}^K w_{n,k} \le P_c$, so `IsRelaxedFeasible` and `IsRelaxedSubcarrierSumFeasible`
coincide. -/
theorem IsRelaxedFeasible.toIsRelaxedSubcarrierSumFeasible_of_pcMax_le_pc
    {g u : Fin N → ℝ} {σr μ PcMax PrMax Pc Pr : ℝ}
    {w : Fin N → Fin K → ℝ} {pR : Fin N → ℝ}
    (hfeas : IsRelaxedFeasible g u σr μ PcMax PrMax Pc Pr w pR)
    (hPc : PcMax ≤ Pc) :
    IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr w pR := by
  rcases hfeas with ⟨hsinr, hPcMax, hPrMax, hw, hpR⟩
  refine ⟨hsinr, hPcMax, hPrMax, fun n k ↦ (hw n k).1, fun n ↦ ?_, hpR⟩
  have hswap : (∑ k : Fin K, ∑ m : Fin N, w m k) = ∑ m : Fin N, ∑ k : Fin K, w m k :=
    sum_comm
  have hn_le : ∑ k : Fin K, w n k ≤ ∑ m : Fin N, ∑ k : Fin K, w m k :=
    single_le_sum (fun m _ ↦ sum_nonneg fun k _ ↦ (hw m k).1) (mem_univ n)
  linarith

/-- Under binary and exclusive subcarrier sharing, setting $w_{n,k} = f_{n,k} P_n^c$ makes the
multiplexing penalty term vanish for the assigned user and yields identical subcarrier rates in
the relaxed and original formulations for any penalty parameter $\eta$. -/
theorem relaxedSubcarrierRate_mul_eq_subcarrierRate
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    {f : Fin N → Fin K → ℝ} (hbin : IsBinarySharing f) (hexcl : IsExclusiveSharing f)
    (pC pR : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    relaxedSubcarrierRate h s σc η (fun n k ↦ f n k * pC n) pR n k =
      subcarrierRate h s σc f pC pR n k := by
  rcases hbin n k with h0 | h1
  · simp [relaxedSubcarrierRate, subcarrierRate, h0]
  · have hpen : ∑ i ∈ univ.erase k, (h n k) ^ 2 * (f n i * pC n) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hne : i ≠ k := (mem_erase.mp hi).1
      rw [hbin.eq_zero_of_ne_of_eq_one hexcl h1 hne, zero_mul, mul_zero]
    simp [relaxedSubcarrierRate, subcarrierRate, h1, hpen]

/-- Under binary and exclusive subcarrier sharing, setting $w_{n,k} = f_{n,k} P_n^c$ yields
identical multiuser sum rates in the relaxed and original problems for any $\eta$. -/
theorem relaxedSumRate_mul_eq_origSumRate
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    {f : Fin N → Fin K → ℝ} (hbin : IsBinarySharing f) (hexcl : IsExclusiveSharing f)
    (pC pR : Fin N → ℝ) :
    relaxedSumRate h s σc η (fun n k ↦ f n k * pC n) pR =
      origSumRate h s σc f pC pR := by
  unfold relaxedSumRate origSumRate
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun n _ ↦ ?_
  exact relaxedSubcarrierRate_mul_eq_subcarrierRate h s σc η hbin hexcl pC pR n k

/-- Every feasible solution $(f, P^c, P^r)$ of the original mixed-integer optimization problem
induces a feasible solution $(w, P^r)$ with $w_{n,k} = f_{n,k} P_n^c$ of the repaired continuous
relaxation (and hence also of the verbatim continuous relaxation). -/
theorem isRelaxedSubcarrierSumFeasible_mul_of_isOrigFeasible
    {g u : Fin N → ℝ} {σr μ PcMax PrMax Pc Pr : ℝ}
    {f : Fin N → Fin K → ℝ} {pC pR : Fin N → ℝ}
    (horig : IsOrigFeasible g u σr μ PcMax PrMax Pc Pr f pC pR) :
    IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr
      (fun n k ↦ f n k * pC n) pR := by
  rcases horig with ⟨hbin, hexcl, hsinr, hPcMax, hPrMax, hpC, hpR⟩
  refine ⟨?_, hPcMax, hPrMax, ?_, ?_, hpR⟩
  · simpa using hsinr
  · intro n k
    exact mul_nonneg (hbin.nonneg n k) (hpC n).1
  · intro n
    rw [← sum_mul]
    calc (∑ k : Fin K, f n k) * pC n
        ≤ 1 * pC n := mul_le_mul_of_nonneg_right (hexcl n) (hpC n).1
      _ = pC n := one_mul (pC n)
      _ ≤ Pc := (hpC n).2

/-- Every feasible solution $(f, P^c, P^r)$ of the original mixed-integer optimization problem
induces a feasible solution $(w, P^r)$ with $w_{n,k} = f_{n,k} P_n^c$ of the verbatim continuous
relaxation. -/
theorem isRelaxedFeasible_mul_of_isOrigFeasible
    {g u : Fin N → ℝ} {σr μ PcMax PrMax Pc Pr : ℝ}
    {f : Fin N → Fin K → ℝ} {pC pR : Fin N → ℝ}
    (horig : IsOrigFeasible g u σr μ PcMax PrMax Pc Pr f pC pR) :
    IsRelaxedFeasible g u σr μ PcMax PrMax Pc Pr
      (fun n k ↦ f n k * pC n) pR :=
  (isRelaxedSubcarrierSumFeasible_mul_of_isOrigFeasible horig).toIsRelaxedFeasible

/-- Non-vacuity witness: the original mixed-integer feasibility conditions and both continuous
relaxation feasibility predicates are jointly satisfiable with strictly positive achievable sum
rate on a two-subcarrier, two-user ($N = 2, K = 2$) OFDM radar-communication system. -/
theorem exists_nondegenerate_origFeasible :
    ∃ (h s : Fin 2 → Fin 2 → ℝ) (g u : Fin 2 → ℝ) (σc : Fin 2 → ℝ)
      (σr μ PcMax PrMax Pc Pr : ℝ) (f : Fin 2 → Fin 2 → ℝ) (pC pR : Fin 2 → ℝ),
      0 < σr ∧ 0 < μ ∧ (∀ k, 0 < σc k) ∧ (∀ n k, 0 < h n k) ∧
      IsOrigFeasible g u σr μ PcMax PrMax Pc Pr f pC pR ∧
      0 < origSumRate h s σc f pC pR := by
  refine ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 1,
    1, 1, 4, 4, 2, 2,
    fun n k ↦ if n = k then 1 else 0,
    fun _ ↦ 1, fun _ ↦ 1,
    by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n k
      by_cases hnk : n = k <;> simp [hnk]
    · intro n
      fin_cases n <;> norm_num [Fin.sum_univ_two]
    · norm_num [radarSINR, Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_two]
    · intro n
      norm_num
    · intro n
      norm_num
  · simp only [origSumRate, subcarrierRate, Fin.sum_univ_two]
    norm_num
    have hlog : 0 < Real.logb 2 (1 + 1 / (1 + 1)) :=
      Real.logb_pos (by norm_num) (by norm_num)
    linarith

end SystemModel

end Papers.arxiv_2308_02298
