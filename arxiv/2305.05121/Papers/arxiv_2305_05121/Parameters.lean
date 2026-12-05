module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Bhalla, "Memory-Efficient Solutions
   to Large-Graph MST Problems", arXiv:2305.05121, https://arxiv.org/abs/2305.05121. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2305_05121.Algorithm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bloom Filter Parameter Optimality, Asymptotic Complexity, and Segmentation (`arXiv:2305.05121`)

This module formalizes three analytical parts of Arjun Bhalla, *"Memory-Efficient Solutions to
Large-Graph MST Problems"* (`arXiv:2305.05121`):

- **Section 3.4, Equations (1)–(2) (`main.tex:918–935`)**: global optimality of the hash count
  `k = (m ln 2) / n` (`optimalHashCount`) for minimizing the Bloom false-positive rate
  `(1 - exp (-k n / m)) ^ k`, and exact target-rate characterization of the optimal bit-array
  size `m = (-n ln ε) / (ln 2)^2` (`optimalBitSize`).
- **Section 3.5 (`main.tex:937–940`)**: concrete operation-cost bounds and `Asymptotics.IsBigO`
  asymptotic complexity `O(k |E| log |V|)` derived directly from the `Algorithm 1` (`bloomMST`)
  counters (`pqPops`, `pqPushes`, `bloomQueries`, `bloomAdds`).
- **Section 5.1 (`main.tex:1080–1082`)**: acyclicity and exact connected-component (cluster)
  count `1 + |{e ∈ T | τ < w(e)}|` after trimming MST edges above threshold `τ`, plus exact
  vertex and 8-neighbor edge counts for `321 × 481` BSDS300 pixel grids.

## Main definitions

- `bloomApproxFP`, `optimalHashCount`, `optimalBitSize`: asymptotic Bloom false-positive rate
  and Equations (1)–(2).
- `bloomMSTWork`: concrete heap + Bloom operation-cost model for Algorithm 1.
- `trimAboveThreshold`, `grid8Vertices`, `grid8UndirectedEdges`, `grid8DirectedEdges`:
  MST-clustering threshold subgraph and 8-neighbor image-grid count formulas.

## Main results

- `bloomApproxFP_optimalHashCount_le`, `bloomApproxFP_optimalHashCount_lt`:
  `k* = m ln 2 / n` uniquely minimizes `bloomApproxFP m n k` over `k > 0`.
- `bloomApproxFP_optimalBitSize_eq`, `bloomApproxFP_optimalHashCount_le_iff`:
  `m = optimalBitSize n ε` with `k = optimalHashCount m n` achieves exact false-positive rate `ε`.
- `bloomMST_work_le`, `bloomMST_asymptotic_isBigO`:
  the heap + Bloom hash work of `bloomMST` is `O(k |E| log |V|)`.
- `trimAboveThreshold_isAcyclic`, `trimAboveThreshold_card_connectedComponent`,
  `bsds300_grid_counts`:
  threshold-trimmed MST forms a forest with `1 + #{e ∈ T | τ < w(e)}` clusters and exact
  BSDS300 `321 × 481` 8-neighbor pixel-grid counts.
-/

public section

namespace Papers.arxiv_2305_05121

/-! ### Section 3.4: Optimal Bloom Filter Parameters (Equations (1)–(2), `main.tex:918–935`) -/

section BloomParameters

/-- Asymptotic Bloom filter false-positive probability (`main.tex:927, 931`):
`p(m, n, k) = (1 - exp (-k n / m)) ^ k`. -/
@[expose] noncomputable def bloomApproxFP (m n k : ℝ) : ℝ :=
  (1 - Real.exp (-(k * n / m))) ^ k

/-- **Equation (2)** (`main.tex:931`): optimal number of hash functions `k = (m ln 2) / n`. -/
@[expose] noncomputable def optimalHashCount (m n : ℝ) : ℝ :=
  m * Real.log 2 / n

/-- **Equation (1)** (`main.tex:927`): optimal bit-array size `m = (-n ln ε) / (ln 2)^2` for
target false-positive rate `ε ∈ (0, 1)`. -/
@[expose] noncomputable def optimalBitSize (n ε : ℝ) : ℝ :=
  -(n * Real.log ε) / (Real.log 2) ^ 2

/-- Auxiliary function `h(x) = (1 - x) ln(1 - x) - x ln x` whose positivity on `(0, 1/2)`
certifies that `x ↦ ln x * ln(1 - x)` is strictly increasing on `(0, 1/2]`. -/
private noncomputable def bloomAuxH (x : ℝ) : ℝ :=
  (1 - x) * Real.log (1 - x) - x * Real.log x

private theorem hasDerivAt_bloomAuxH {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt bloomAuxH (-Real.log (1 - x) - Real.log x - 2) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hlog1 : HasDerivAt (fun t => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log (by linarith : 1 - x ≠ 0)).comp x h1
  have hleft : HasDerivAt (fun t => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
    h1.fun_mul hlog1
  have hright : HasDerivAt (fun t => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hx0.ne')
  have hdiff : HasDerivAt bloomAuxH
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)) -
        (1 * Real.log x + x * x⁻¹)) x :=
    hleft.fun_sub hright
  have hsimp : (-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)) -
      (1 * Real.log x + x * x⁻¹) = -Real.log (1 - x) - Real.log x - 2 := by
    have hx_ne : x ≠ 0 := hx0.ne'
    have h1x_ne : 1 - x ≠ 0 := by linarith
    field_simp
    ring
  rw [hsimp] at hdiff
  exact hdiff

private theorem bloomAuxH_pos_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx_half : x < 1 / 2) :
    0 < bloomAuxH x := by
  have hcont : ContinuousOn bloomAuxH (Set.Icc 0 (1 / 2)) := by
    have hc1 : Continuous (fun t : ℝ => (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (hc1.sub Real.continuous_mul_log).continuousOn
  have hderiv2_neg : ∀ t ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), deriv^[2] bloomAuxH t < 0 := by
    intro t ht
    rw [interior_Icc] at ht
    rcases ht with ⟨ht0, ht_half⟩
    have hEqOn : Set.EqOn (deriv bloomAuxH) (fun u => -Real.log (1 - u) - Real.log u - 2)
        (Set.Ioo 0 (1 / 2)) := by
      intro u hu
      exact (hasDerivAt_bloomAuxH hu.1 (by linarith [hu.2])).deriv
    have hopen : IsOpen (Set.Ioo (0 : ℝ) (1 / 2)) := isOpen_Ioo
    have hmem : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ht0, ht_half⟩
    have hderiv_eq : deriv (deriv bloomAuxH) t =
        deriv (fun u => -Real.log (1 - u) - Real.log u - 2) t :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) hEqOn)
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hd1 : HasDerivAt (fun u => -Real.log (1 - u)) (-((1 - t)⁻¹ * (-1))) t :=
      ((Real.hasDerivAt_log (by linarith : 1 - t ≠ 0)).comp t h1).fun_neg
    have hd2 : HasDerivAt (fun u => Real.log u) t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hd : HasDerivAt (fun u => -Real.log (1 - u) - Real.log u - 2)
        (-((1 - t)⁻¹ * (-1)) - t⁻¹ - 0) t :=
      (hd1.fun_sub hd2).fun_sub (hasDerivAt_const t (2 : ℝ))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hderiv_eq, hd.deriv]
    have ht1 : 0 < 1 - t := by linarith
    have hlt_inv : (1 - t)⁻¹ < t⁻¹ := (inv_lt_inv₀ ht1 ht0).mpr (by linarith)
    linarith
  have hconc : StrictConcaveOn ℝ (Set.Icc 0 (1 / 2)) bloomAuxH :=
    strictConcaveOn_of_deriv2_neg (convex_Icc 0 (1 / 2)) hcont hderiv2_neg
  have h0 : bloomAuxH 0 = 0 := by simp [bloomAuxH]
  have hhalf : bloomAuxH (1 / 2) = 0 := by
    unfold bloomAuxH
    norm_num
  have hcomb : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (1 / 2 : ℝ) = x := by
    simp only [smul_eq_mul]
    ring
  have hineq := hconc.2 (Set.left_mem_Icc.mpr (by norm_num))
    (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num : (0 : ℝ) ≠ 1 / 2)
    (by linarith : 0 < 1 - 2 * x) (by linarith : 0 < 2 * x) (by ring : (1 - 2 * x) + 2 * x = 1)
  rw [hcomb, h0, hhalf] at hineq
  simpa using hineq

/-- Core entropy-product inequality: for every `p ∈ (0, 1)`, `ln p * ln (1 - p) ≤ (ln 2)^2`,
with strict inequality whenever `p ≠ 1 / 2`. -/
private theorem log_mul_log_one_sub_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hne : p ≠ 1 / 2) :
    Real.log p * Real.log (1 - p) < (Real.log 2) ^ 2 := by
  let g : ℝ → ℝ := fun t => Real.log t * Real.log (1 - t)
  have hg_half : g (1 / 2) = (Real.log 2) ^ 2 := by
    simp only [g]
    have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [this, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    ring
  have hg_lt_left : ∀ {q : ℝ}, 0 < q → q < 1 / 2 → g q < g (1 / 2) := by
    intro q hq0 hq_half
    have hcont : ContinuousOn g (Set.Icc q (1 / 2)) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
      exact ((Real.continuousAt_log ht0).mul
        ((Real.continuousAt_log ht1).comp
          (continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
    have hpos : ∀ t ∈ interior (Set.Icc q (1 / 2)), 0 < deriv g t := by
      intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have ht_half : t < 1 / 2 := ht.2
      have ht1 : 0 < 1 - t := by linarith
      have hd1 : HasDerivAt (fun u : ℝ => Real.log u) t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hd2 : HasDerivAt (fun u => Real.log (1 - u)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log ht1.ne').comp t h1
      have hdg : HasDerivAt g (t⁻¹ * Real.log (1 - t) + Real.log t * ((1 - t)⁻¹ * (-1))) t :=
        hd1.fun_mul hd2
      rw [hdg.deriv]
      have hrew : t⁻¹ * Real.log (1 - t) + Real.log t * ((1 - t)⁻¹ * (-1)) =
          bloomAuxH t / (t * (1 - t)) := by
        unfold bloomAuxH
        have ht_ne : t ≠ 0 := ht0.ne'
        have h1t_ne : 1 - t ≠ 0 := ht1.ne'
        field_simp
        ring
      rw [hrew]
      exact div_pos (bloomAuxH_pos_of_Ioo ht0 ht_half) (mul_pos ht0 ht1)
    have hmono : StrictMonoOn g (Set.Icc q (1 / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc q (1 / 2)) hcont hpos
    exact hmono (Set.left_mem_Icc.mpr hq_half.le) (Set.right_mem_Icc.mpr hq_half.le) hq_half
  rw [← hg_half]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hg_lt_left hp0 hlt
  · have hsymm : g p = g (1 - p) := by
      simp only [g, sub_sub_cancel]
      ring
    change g p < g (1 / 2)
    rw [hsymm]
    exact hg_lt_left (by linarith) (by linarith)

/-- `optimalHashCount m n > 0` whenever `m > 0` and `n > 0`. -/
theorem optimalHashCount_pos {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    0 < optimalHashCount m n := by
  unfold optimalHashCount
  exact div_pos (mul_pos hm (Real.log_pos (by norm_num))) hn

/-- `optimalBitSize n ε > 0` whenever `n > 0` and `0 < ε < 1`. -/
theorem optimalBitSize_pos {n ε : ℝ} (hn : 0 < n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < optimalBitSize n ε := by
  unfold optimalBitSize
  have hlogε : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : 0 < -(n * Real.log ε) := by nlinarith
  exact div_pos hnum (sq_pos_of_pos hlog2)

/-- Closed-form value of `bloomApproxFP` at `k = optimalHashCount m n` (`main.tex:931`):
`(1 - exp(-k* n / m))^{k*} = exp(-m (ln 2)^2 / n)`. -/
theorem bloomApproxFP_optimalHashCount_eq {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    bloomApproxFP m n (optimalHashCount m n) = Real.exp (-(m * (Real.log 2) ^ 2 / n)) := by
  unfold bloomApproxFP optimalHashCount
  have hcancel : m * Real.log 2 / n * n / m = Real.log 2 := by
    field_simp
  rw [hcancel, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hbase : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  rw [hbase, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), Real.log_inv]
  congr 1
  ring

/-- **Strict global optimality of Equation (2)** (`main.tex:931`, Starobinski et al. 2003):
for `m, n, k > 0` with `k ≠ optimalHashCount m n`, `bloomApproxFP m n (optimalHashCount m n)`
is strictly smaller than `bloomApproxFP m n k`. -/
theorem bloomApproxFP_optimalHashCount_lt {m n k : ℝ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k)
    (hne : k ≠ optimalHashCount m n) :
    bloomApproxFP m n (optimalHashCount m n) < bloomApproxFP m n k := by
  set p := Real.exp (-(k * n / m))
  have hp0 : 0 < p := Real.exp_pos _
  have harg_neg : -(k * n / m) < 0 := neg_lt_zero.mpr (div_pos (mul_pos hk hn) hm)
  have hp1 : p < 1 := Real.exp_lt_one_iff.mpr harg_neg
  have hp_ne : p ≠ 1 / 2 := by
    intro heq
    apply hne
    have hlog := congrArg Real.log heq
    rw [Real.log_exp, Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hlog
    unfold optimalHashCount
    have hm_ne : m ≠ 0 := hm.ne'
    have hn_ne : n ≠ 0 := hn.ne'
    have hkn : k * n = m * Real.log 2 := by
      have := congrArg (fun x => -x * m) hlog
      field_simp at this
      linarith
    field_simp
    exact hkn
  have hlog_ineq : Real.log p * Real.log (1 - p) < (Real.log 2) ^ 2 :=
    log_mul_log_one_sub_lt hp0 hp1 hp_ne
  have h1p_pos : 0 < 1 - p := by linarith
  have hk_eq : k = -(m / n) * Real.log p := by
    have hlp : Real.log p = -(k * n / m) := Real.log_exp _
    rw [hlp]
    field_simp
  rw [bloomApproxFP_optimalHashCount_eq hm hn]
  unfold bloomApproxFP
  change Real.exp (-(m * (Real.log 2) ^ 2 / n)) < (1 - p) ^ k
  rw [Real.rpow_def_of_pos h1p_pos]
  apply Real.exp_lt_exp.mpr
  rw [hk_eq]
  have hmn : 0 < m / n := div_pos hm hn
  have hmul : (m / n) * (Real.log p * Real.log (1 - p)) < (m / n) * (Real.log 2) ^ 2 :=
    mul_lt_mul_of_pos_left hlog_ineq hmn
  linarith [show -(m * (Real.log 2) ^ 2 / n) = -((m / n) * (Real.log 2) ^ 2) by ring,
    show Real.log (1 - p) * (-(m / n) * Real.log p) =
      -((m / n) * (Real.log p * Real.log (1 - p))) by ring]

/-- **Global optimality of Equation (2)** (`main.tex:931`): for all `m, n, k > 0`,
`k* = (m ln 2) / n` minimizes `bloomApproxFP m n k`. -/
theorem bloomApproxFP_optimalHashCount_le {m n k : ℝ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    bloomApproxFP m n (optimalHashCount m n) ≤ bloomApproxFP m n k := by
  by_cases h : k = optimalHashCount m n
  · rw [h]
  · exact le_of_lt (bloomApproxFP_optimalHashCount_lt hm hn hk h)

/-- Substituting Equation (1) into Equation (2) (`main.tex:927–931`): at `m = optimalBitSize n ε`,
the optimal hash count equals `-ln ε / ln 2` (i.e. `-log₂ ε`). -/
theorem optimalHashCount_optimalBitSize_eq {n ε : ℝ} (hn : 0 < n) :
    optimalHashCount (optimalBitSize n ε) n = -Real.log ε / Real.log 2 := by
  unfold optimalHashCount optimalBitSize
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hn_ne : n ≠ 0 := hn.ne'
  field_simp

/-- **Exact target error rate of Equations (1)–(2)** (`main.tex:927–935`): choosing
`m = optimalBitSize n ε` and `k = optimalHashCount m n` yields asymptotic false-positive rate
precisely `ε`. -/
theorem bloomApproxFP_optimalBitSize_eq {n ε : ℝ} (hn : 0 < n) (hε0 : 0 < ε) (hε1 : ε < 1) :
    bloomApproxFP (optimalBitSize n ε) n (optimalHashCount (optimalBitSize n ε) n) = ε := by
  have hm_pos : 0 < optimalBitSize n ε := optimalBitSize_pos hn hε0 hε1
  rw [bloomApproxFP_optimalHashCount_eq hm_pos hn]
  unfold optimalBitSize
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hn_ne : n ≠ 0 := hn.ne'
  have harg : -(-(n * Real.log ε) / Real.log 2 ^ 2 * Real.log 2 ^ 2 / n) = Real.log ε := by
    field_simp
  rw [harg, Real.exp_log hε0]

/-- **Sharp bit-budget characterization of Equation (1)** (`main.tex:927`): with optimal hash count
`k = optimalHashCount m n`, the asymptotic false-positive probability is `≤ ε` if and only if
`m ≥ optimalBitSize n ε`. -/
theorem bloomApproxFP_optimalHashCount_le_iff {m n ε : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hε0 : 0 < ε) :
    bloomApproxFP m n (optimalHashCount m n) ≤ ε ↔ optimalBitSize n ε ≤ m := by
  have hexp_iff : Real.exp (-(m * Real.log 2 ^ 2 / n)) ≤ ε ↔
      -(m * Real.log 2 ^ 2 / n) ≤ Real.log ε := by
    calc
      Real.exp (-(m * Real.log 2 ^ 2 / n)) ≤ ε
        ↔ Real.exp (-(m * Real.log 2 ^ 2 / n)) ≤ Real.exp (Real.log ε) := by
          rw [Real.exp_log hε0]
      _ ↔ -(m * Real.log 2 ^ 2 / n) ≤ Real.log ε := Real.exp_le_exp
  rw [bloomApproxFP_optimalHashCount_eq hm hn, hexp_iff]
  unfold optimalBitSize
  have hlog2_sq : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos (Real.log_pos (by norm_num))
  rw [div_le_iff₀ hlog2_sq]
  have hn_ne : n ≠ 0 := hn.ne'
  constructor
  · intro h
    have hmul : n * (-(m * Real.log 2 ^ 2 / n)) ≤ n * Real.log ε :=
      mul_le_mul_of_nonneg_left h hn.le
    have heq : n * (-(m * Real.log 2 ^ 2 / n)) = -(m * Real.log 2 ^ 2) := by
      field_simp
    linarith
  · intro h
    have hdiv : -(m * Real.log 2 ^ 2) / n ≤ (n * Real.log ε) / n :=
      div_le_div_of_nonneg_right (by linarith) hn.le
    have heq1 : -(m * Real.log 2 ^ 2) / n = -(m * Real.log 2 ^ 2 / n) := by ring
    have heq2 : (n * Real.log ε) / n = Real.log ε := by field_simp
    linarith

end BloomParameters

/-! ### Section 3.5: Asymptotic Complexity `O(k |E| log |V|)` (`main.tex:937–940`) -/

section AsymptoticComplexity

/-- Operation-cost model for Algorithm 1 (`main.tex:938`): each priority-queue push/pop incurs
heap cost `log |V|`, and each Bloom filter `contains`/`add` computes `k` hash evaluations. -/
@[expose] noncomputable def bloomMSTWork {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) : ℝ :=
  let st := bloomMST G w hashes s
  ((st.pqPops + st.pqPushes : ℕ) : ℝ) * Real.log (Fintype.card V : ℝ) +
    ((st.bloomQueries + st.bloomAdds : ℕ) : ℝ) * (k : ℝ)

/-- **Concrete operation-cost upper bound (`main.tex:938`)**: on every finite connected graph with
`|V| ≥ 2` and `k ≥ 1` hash functions, the total heap + Bloom work of `bloomMST` is bounded by
`(4 + 6 / ln 2) · k · |E| · ln |V|`. -/
theorem bloomMST_work_le {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hV : 2 ≤ Fintype.card V) (hk : 1 ≤ k) (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    bloomMSTWork G w hashes s ≤
      (4 + 6 / Real.log 2) *
        ((k : ℝ) * (G.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ)) := by
  have hpops : (bloomMST G w hashes s).pqPops ≤ 2 * G.edgeFinset.card :=
    bloomMST_pqPops_le G w hashes s
  have hpushes : (bloomMST G w hashes s).pqPushes ≤ 2 * G.edgeFinset.card :=
    bloomMST_pqPushes_le G w hashes s
  have hqueries : (bloomMST G w hashes s).bloomQueries ≤ 4 * G.edgeFinset.card :=
    bloomMST_bloomQueries_le G w hashes s
  have hadds : (bloomMST G w hashes s).bloomAdds ≤ Fintype.card V :=
    bloomMST_bloomAdds_le G w hashes s
  -- Connectedness gives `|V| ≤ |E| + 1`, and since `|V| ≥ 2`, `|V| ≤ 2 |E|`.
  have hV_le_E : Fintype.card V ≤ G.edgeFinset.card + 1 := by
    have h1 := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h1
    exact h1
  have hV_le_2E : Fintype.card V ≤ 2 * G.edgeFinset.card := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogV_ge : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hV)
  have hlogV_pos : 0 < Real.log (Fintype.card V : ℝ) := lt_of_lt_of_le hlog2_pos hlogV_ge
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hE_nonneg : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  have hheap_nat : (bloomMST G w hashes s).pqPops + (bloomMST G w hashes s).pqPushes ≤
      4 * G.edgeFinset.card := by omega
  have hbloom_nat : (bloomMST G w hashes s).bloomQueries + (bloomMST G w hashes s).bloomAdds ≤
      6 * G.edgeFinset.card := by omega
  have hheap_real : (((bloomMST G w hashes s).pqPops + (bloomMST G w hashes s).pqPushes : ℕ) : ℝ) ≤
      4 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hheap_nat
  have hbloom_real : (((bloomMST G w hashes s).bloomQueries +
      (bloomMST G w hashes s).bloomAdds : ℕ) : ℝ) ≤
      6 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hbloom_nat
  have hterm1 : (((bloomMST G w hashes s).pqPops + (bloomMST G w hashes s).pqPushes : ℕ) : ℝ) *
      Real.log (Fintype.card V : ℝ) ≤
      4 * ((k : ℝ) * (G.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ)) := by
    calc
      (((bloomMST G w hashes s).pqPops + (bloomMST G w hashes s).pqPushes : ℕ) : ℝ) *
          Real.log (Fintype.card V : ℝ)
        ≤ (4 * (G.edgeFinset.card : ℝ)) * Real.log (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right hheap_real hlogV_pos.le
      _ ≤ (4 * (G.edgeFinset.card : ℝ)) * Real.log (Fintype.card V : ℝ) * (k : ℝ) :=
          le_mul_of_one_le_right (by positivity) hk_ge
      _ = 4 * ((k : ℝ) * (G.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ)) := by ring
  have hterm2 : (((bloomMST G w hashes s).bloomQueries +
      (bloomMST G w hashes s).bloomAdds : ℕ) : ℝ) * (k : ℝ) ≤
      (6 / Real.log 2) * ((k : ℝ) * (G.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ)) := by
    have hratio : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlogV_ge
    calc
      (((bloomMST G w hashes s).bloomQueries + (bloomMST G w hashes s).bloomAdds : ℕ) : ℝ) *
          (k : ℝ)
        ≤ (6 * (G.edgeFinset.card : ℝ)) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hbloom_real (by positivity)
      _ ≤ ((6 * (G.edgeFinset.card : ℝ)) * (k : ℝ)) *
          (Real.log (Fintype.card V : ℝ) / Real.log 2) :=
          le_mul_of_one_le_right (by positivity) hratio
      _ = (6 / Real.log 2) *
          ((k : ℝ) * (G.edgeFinset.card : ℝ) * Real.log (Fintype.card V : ℝ)) := by ring
  unfold bloomMSTWork
  dsimp only
  linarith

/-- **Section 3.5 Asymptotic Complexity (`main.tex:938`)**: for any indexed family of connected
finite weighted graphs with `|V_t| ≥ 2` and `k_t ≥ 1`, the operation cost of Algorithm 1 is
`O(k_t |E_t| log |V_t|)`. -/
theorem bloomMST_asymptotic_isBigO {ι : Type*}
    (n : ι → ℕ) (m k : ι → ℕ)
    (G : ∀ t, SimpleGraph (Fin (n t))) [∀ t, DecidableRel (G t).Adj]
    (hconn : ∀ t, (G t).Connected) (hn : ∀ t, 2 ≤ n t) (hk : ∀ t, 1 ≤ k t)
    (w : ∀ t, Sym2 (Fin (n t)) → ℝ)
    (hashes : ∀ t, Fin (k t) → Fin (n t) → Fin (m t))
    (s : ∀ t, Fin (n t)) :
    (fun t => bloomMSTWork (G t) (w t) (hashes t) (s t)) =O[⊤]
      (fun t => (k t : ℝ) * ((G t).edgeFinset.card : ℝ) * Real.log (n t : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 + 6 / Real.log 2, Filter.Eventually.of_forall fun t => ?_⟩
  have hwork_nonneg : 0 ≤ bloomMSTWork (G t) (w t) (hashes t) (s t) := by
    unfold bloomMSTWork
    dsimp only
    have hlog_nonneg : 0 ≤ Real.log (Fintype.card (Fin (n t)) : ℝ) := by
      apply Real.log_nonneg
      have : (2 : ℝ) ≤ (n t : ℝ) := by exact_mod_cast hn t
      simpa using (by linarith : (1 : ℝ) ≤ (n t : ℝ))
    positivity
  have hbound := bloomMST_work_le (G t) (hconn t) (by simpa using hn t) (hk t)
    (w t) (hashes t) (s t)
  have hlog_nonneg : 0 ≤ Real.log (n t : ℝ) := by
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ (n t : ℝ) := by exact_mod_cast hn t
    linarith
  have hrhs_nonneg : 0 ≤ (k t : ℝ) * ((G t).edgeFinset.card : ℝ) * Real.log (n t : ℝ) := by
    positivity
  rw [Real.norm_of_nonneg hwork_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  simpa [Fintype.card_fin] using hbound

end AsymptoticComplexity

/-! ### Section 5.1: MST-Clustering Threshold Image Segmentation (`main.tex:1080–1082`) -/

section ImageSegmentation

/-- **Section 5.1 (`main.tex:1080`)**: MST-clustering threshold segmentation deletes all edges of
`T` whose weight strictly exceeds threshold `τ`. -/
@[expose] def trimAboveThreshold {V W : Type*} [LT W]
    (T : SimpleGraph V) (w : Sym2 V → W) (τ : W) : SimpleGraph V :=
  T.deleteEdges {e | τ < w e}

theorem trimAboveThreshold_le {V W : Type*} [LT W]
    (T : SimpleGraph V) (w : Sym2 V → W) (τ : W) :
    trimAboveThreshold T w τ ≤ T :=
  SimpleGraph.deleteEdges_le _

theorem trimAboveThreshold_edgeSet {V W : Type*} [LT W]
    (T : SimpleGraph V) (w : Sym2 V → W) (τ : W) :
    (trimAboveThreshold T w τ).edgeSet = T.edgeSet \ {e | τ < w e} :=
  SimpleGraph.edgeSet_deleteEdges _

/-- Trimming all edges above threshold `τ` from an acyclic graph (in particular an MST) yields a
forest (`main.tex:1080`). -/
theorem trimAboveThreshold_isAcyclic {V W : Type*} [LT W]
    {T : SimpleGraph V} (hT : T.IsAcyclic) (w : Sym2 V → W) (τ : W) :
    (trimAboveThreshold T w τ).IsAcyclic :=
  hT.anti (trimAboveThreshold_le T w τ)

/-- **MST-Clustering Component Count (`main.tex:1080`)**: deleting all edges of a finite spanning
tree `T` whose weight exceeds threshold `τ` partitions `V` into exactly
`1 + #{e ∈ T.edgeFinset | τ < w e}` connected components (clusters). -/
theorem trimAboveThreshold_card_connectedComponent {V W : Type*} [Finite V] [LT W]
    [DecidableLT W] {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (w : Sym2 V → W) (τ : W) :
    Nat.card (trimAboveThreshold T w τ).ConnectedComponent =
      1 + (T.edgeFinset.filter (fun e => τ < w e)).card := by
  have := Fintype.ofFinite V
  classical
  have hacyc : (trimAboveThreshold T w τ).IsAcyclic :=
    trimAboveThreshold_isAcyclic hT.isAcyclic w τ
  have hforest := hacyc.ncard_edgeSet_add_card_connectedComponent
  have htree_card : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have htrim_fin : (trimAboveThreshold T w τ).edgeFinset =
      T.edgeFinset.filter (fun e => ¬ (τ < w e)) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, trimAboveThreshold_edgeSet, Set.mem_sdiff,
      Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    rfl
  have hncard_trim : (trimAboveThreshold T w τ).edgeSet.ncard =
      (trimAboveThreshold T w τ).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hsplit : (T.edgeFinset.filter (fun e => τ < w e)).card +
      (T.edgeFinset.filter (fun e => ¬ (τ < w e))).card = T.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not (s := T.edgeFinset) (p := fun e => τ < w e)
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  rw [hncard_trim, htrim_fin, hcardV] at hforest
  omega

/-- Number of vertices in an `h × w` pixel grid (`main.tex:1082`). -/
@[expose] def grid8Vertices (h w : ℕ) : ℕ :=
  h * w

/-- Number of undirected edges in an `h × w` 8-neighbor pixel grid (`main.tex:1082`):
horizontal, vertical, and two diagonal adjacencies per interior cell. -/
@[expose] def grid8UndirectedEdges (h w : ℕ) : ℕ :=
  h * (w - 1) + (h - 1) * w + 2 * (h - 1) * (w - 1)

/-- Number of directed (ordered) edges in an `h × w` 8-neighbor pixel grid (`main.tex:1082`). -/
@[expose] def grid8DirectedEdges (h w : ℕ) : ℕ :=
  2 * grid8UndirectedEdges h w

/-- **BSDS300 8-neighbor image-grid counts (`main.tex:1082`)**: a `321 × 481` pixel grid has
`154,401` vertices, `615,200` undirected 8-neighbor edges, and `1,230,400` directed 8-neighbor
edges. -/
theorem bsds300_grid_counts :
    grid8Vertices 321 481 = 154401 ∧
      grid8UndirectedEdges 321 481 = 615200 ∧
      grid8DirectedEdges 321 481 = 1230400 := by
  decide

end ImageSegmentation

end Papers.arxiv_2305_05121
