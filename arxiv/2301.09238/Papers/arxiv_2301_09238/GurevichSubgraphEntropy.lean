module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gonçalves, Danilo Royer, Felipe
   Augusto Tasca, "Entropy of Local Homeomorphisms With Applications to Infinite Alphabet Shift
   Spaces", arXiv:2301.09238, https://arxiv.org/abs/2301.09238, DOI:
   https://doi.org/10.1093/imrn/rnad205. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.DeaconuRenault.DirectedGraph
public import PaperLib.Dynamics.Topological.DeaconuRenault.Shift
public import Papers.arxiv_2301_09238.GraphMetricsEntropy
public import Papers.arxiv_2301_09238.GraphSubgraphEntropy
public import Papers.arxiv_2301_09238.GurevichTransferMatrix
public import Papers.arxiv_2301_09238.UltragraphMetrics

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Gurevich Entropy Bound and Locally Finite Coincidence

This module proves the Gurevich entropy finite-subgraph bound and Corollary `\label{andorinha}` in
Section 7.3 (`main.tex:1250–1303, 1361–1366`) of `arXiv:2301.09238`:

1. For every row-finite directed graph `G` without sinks and every edge numbering `h : E ↪ ℕ+`,
   the Bowen–Gurevich metric entropy `gurevichMetricEntropy G hns hrf h` is bounded above by the
   supremum of `Subgraph.subgraphTopologicalEntropy H hH` over all finite subgraphs `H` of `G`
   (`gurevichMetricEntropy_le_iSup_subgraph`). Combining with `\label{zebra}` and
   `\label{sup dos subgrafos}` yields equality for all row-finite graphs without sinks
   (`gurevichMetricEntropy_eq_iSup_subgraph`).
2. When `G` is locally finite (`G.IsLocallyFinite`) and has no sinks, the open-cover topological
   entropy, the ultragraph metric entropy, the Bowen–Gurevich metric entropy, and the
   finite-subgraph supremum all coincide
   (`andorinha_topologicalEntropy_eq_metricEntropy_of_isLocallyFinite`,
   `andorinha_metricEntropyWith_eq_of_isLocallyFinite`).

## Main declarations

* `Papers.arxiv_2301_09238.GraphShift.gurevichMetricEntropy_le_iSup_subgraph`
* `Papers.arxiv_2301_09238.GraphShift.gurevichMetricEntropy_eq_iSup_subgraph`
* `Papers.arxiv_2301_09238.GraphShift.`
  `andorinha_topologicalEntropy_eq_metricEntropy_of_isLocallyFinite`
* `Papers.arxiv_2301_09238.GraphShift.andorinha_metricEntropyWith_eq_of_isLocallyFinite`

## Source correspondence

Section 7.3 (`\subsection{The entropy of a row-finite graph.}`, lines 1250–1303 and 1361–1366) of
`main.tex` (`\label{andorinha}` and the Bowen–Gurevich supremum
identity cited before `\label{jacare}`).

## Formalization Notes

None.
-/

@[expose] public section

open ENNReal Filter Function Set TopologicalSpace Topology
open scoped NNReal

namespace Papers.arxiv_2301_09238

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.DirectedGraph

namespace GraphShift

section Andorinha

/-! ### 1. Matrix Spectral Radius and Gelfand Convergence Helpers -/

section MatrixNorms

open scoped Matrix.Norms.Operator

private lemma matrix_pow_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext a b; by_cases hab : a = b <;> simp [hab]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext a b; simp [Matrix.mul_apply]

private lemma matrix_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) : ∀ a b : ι, 0 ≤ (A ^ k) a b := by
  induction k with
  | zero => intro a b; by_cases hab : a = b <;> simp [hab]
  | succ k ih =>
    intro a b; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (ih a c) (hA c b)

private lemma matrix_entry_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : ι) :
    (A ^ k) i j ≤ ‖(A.map Complex.ofReal) ^ k‖ := by
  rw [matrix_pow_map_ofReal A k, Matrix.linfty_opNorm_def]
  have hi_le := Finset.le_sup (f := fun a : ι ↦ ∑ b : ι, ‖((A ^ k).map Complex.ofReal) a b‖₊)
    (Finset.mem_univ i)
  refine le_trans ?_ (NNReal.coe_le_coe.mpr hi_le)
  rw [NNReal.coe_sum]
  refine (Finset.single_le_sum (f := fun b : ι ↦ (‖((A ^ k).map Complex.ofReal) i b‖₊ : ℝ))
    (fun b _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ j)).trans_eq' ?_
  rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real,
    Real.norm_of_nonneg (matrix_pow_nonneg hA k i j)]

private lemma gelfandRadius_lt_one_of_summable_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hsum : ∀ i j, Summable fun k : ℕ ↦ (A ^ k) i j) :
    gelfandRadius (A.map Complex.ofReal) < 1 := by
  let AC : Matrix ι ι ℂ := A.map Complex.ofReal
  have htend_zero : ∀ i : ι, Tendsto (fun k : ℕ ↦ ∑ j : ι, (A ^ k) i j) atTop (𝓝 0) := by
    intro i
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦ (hsum i j).tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in atTop, ∀ i : ι, ∑ j : ι, (A ^ k) i j < 1 :=
    eventually_all.mpr fun i ↦ (tendsto_order.mp (htend_zero i)).2 1 zero_lt_one
  obtain ⟨k, hk, _⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hnorm_lt : ‖AC ^ k‖ < 1 := by
    rw [show AC ^ k = (A ^ k).map Complex.ofReal from matrix_pow_map_ofReal A k,
      Matrix.linfty_opNorm_def]
    let oneNN : ℝ≥0 := 1
    have hlt_nn : (Finset.univ.sup fun i : ι ↦ ∑ j : ι, ‖((A ^ k).map Complex.ofReal) i j‖₊) <
        oneNN := by
      refine (Finset.sup_lt_iff (by positivity : (0 : ℝ≥0) < oneNN)).mpr fun i _ ↦ ?_
      rw [← NNReal.coe_lt_coe, NNReal.coe_sum]
      have heq : ∑ j : ι, (‖((A ^ k).map Complex.ofReal) i j‖₊ : ℝ) = ∑ j : ι, (A ^ k) i j :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real,
            Real.norm_of_nonneg (matrix_pow_nonneg hA k i j)]
      rw [heq]; exact hk i
    exact NNReal.coe_lt_coe.mpr hlt_nn
  have hpow_gr : gelfandRadius AC ^ k < 1 := by
    rw [← gelfandRadius_pow AC k]
    exact (gelfandRadius_le_norm (AC ^ k)).trans_lt hnorm_lt
  by_contra hge
  exact absurd hpow_gr (not_lt_of_ge (one_le_pow₀ (le_of_not_gt hge)))

private lemma multiset_pow_le_prod {m : Multiset ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ z ∈ m, r ≤ ‖z‖) : r ^ m.card ≤ (m.map norm).prod := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
    exact mul_le_mul (hm a (by simp)) (ih fun z hz ↦ hm z (by simp [hz]))
      (pow_nonneg hr _) (norm_nonneg _)

private lemma gelfandRadius_le_one_of_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A_seq : ℕ → Matrix ι ι ℝ} {A_inf : Matrix ι ι ℝ}
    (htend : ∀ i j, Tendsto (fun T ↦ A_seq T i j) atTop (𝓝 (A_inf i j)))
    (hlt : ∀ T : ℕ, gelfandRadius ((A_seq T).map Complex.ofReal) < 1) :
    gelfandRadius (A_inf.map Complex.ofReal) ≤ 1 := by
  have hnorm_prod : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map norm).prod := fun m ↦ by
    induction m using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [ih]
  have hroot_le : ∀ μ ∈ spectrum ℂ (A_inf.map Complex.ofReal), ‖μ‖ ≤ 1 := by
    intro μ hμ
    by_contra hgt; push Not at hgt
    have hdet0 : Polynomial.eval μ (A_inf.map Complex.ofReal).charpoly = 0 := by
      rw [Matrix.eval_charpoly]
      have hnu : ¬ IsUnit (Matrix.scalar ι μ - A_inf.map Complex.ofReal) := by
        simpa only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal,
          ← Matrix.scalar_apply] using hμ
      rw [Matrix.isUnit_iff_isUnit_det] at hnu
      simpa [isUnit_iff_ne_zero] using hnu
    have hdet_lb : ∀ T : ℕ,
        (‖μ‖ - 1) ^ Fintype.card ι ≤
          ‖Polynomial.eval μ ((A_seq T).map Complex.ofReal).charpoly‖ := fun T ↦ by
      let MC := (A_seq T).map Complex.ofReal
      have hsp := IsAlgClosed.splits MC.charpoly
      have hprod := hsp.eq_prod_roots
      rw [MC.charpoly_monic.leadingCoeff, Polynomial.C_1, one_mul] at hprod
      have hcard : MC.charpoly.roots.card = Fintype.card ι := by
        rw [← hsp.natDegree_eq_card_roots, MC.charpoly_natDegree_eq_dim]
      have heval : Polynomial.eval μ MC.charpoly =
          (MC.charpoly.roots.map fun z : ℂ ↦ μ - z).prod := by
        conv_lhs => rw [hprod]
        rw [Polynomial.eval_multiset_prod, Multiset.map_map]
        congr 1; ext z; simp [Polynomial.eval_sub]
      rw [heval, hnorm_prod, Multiset.map_map]
      have hterm : ∀ z ∈ MC.charpoly.roots, ‖μ‖ - 1 ≤ ‖μ - z‖ := fun z hz ↦ by
        have hz_eval : Polynomial.eval z MC.charpoly = 0 := Polynomial.isRoot_of_mem_roots hz
        rw [Matrix.eval_charpoly] at hz_eval
        have hz_spec : z ∈ spectrum ℂ MC := by
          rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
          simpa only [Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal,
            ← Matrix.scalar_apply, isUnit_iff_ne_zero, not_not] using hz_eval
        have hz_rad : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ MC := by
          rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le z hz_spec le_rfl
        have hz_lt : ‖z‖ < 1 := by
          rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal,
            coe_nnNorm] at hz_rad
          exact ((ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg MC)).mp hz_rad).trans_lt
            (hlt T)
        linarith [norm_sub_norm_le μ z]
      have hmul := multiset_pow_le_prod (r := ‖μ‖ - 1) (m := MC.charpoly.roots.map fun z ↦ μ - z)
        (by linarith) (by simpa only [Multiset.mem_map, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂] using hterm)
      simpa only [Multiset.card_map, hcard, Multiset.map_map, Function.comp_def] using hmul
    have htend_eval : Tendsto
        (fun T : ℕ ↦ Polynomial.eval μ ((A_seq T).map Complex.ofReal).charpoly)
        atTop (𝓝 (Polynomial.eval μ (A_inf.map Complex.ofReal).charpoly)) := by
      simp only [Matrix.eval_charpoly, Matrix.det_apply']
      refine tendsto_finsetSum Finset.univ fun σ _ ↦ Tendsto.const_mul _ ?_
      refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
      simp only [Matrix.sub_apply, Matrix.map_apply]
      exact tendsto_const_nhds.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (htend (σ i) i))
    have hlim_lb := ge_of_tendsto (htend_eval.norm) (Eventually.of_forall hdet_lb)
    rw [hdet0, norm_zero] at hlim_lb
    exact absurd hlim_lb (not_le_of_gt (pow_pos (by linarith) _))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r : ℝ≥0 := ⟨1 + ε, by positivity⟩
  have hspec_lt : spectralRadius ℂ (A_inf.map Complex.ofReal) < r :=
    spectrum.spectralRadius_lt_of_forall_lt _ fun μ hμ ↦ by
      rw [← NNReal.coe_lt_coe]
      exact (hroot_le μ hμ).trans_lt (lt_add_of_pos_right 1 hε)
  rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_coe_nnreal] at hspec_lt
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 1 + ε)).mp (hspec_lt.trans_eq rfl)).le

end MatrixNorms

private lemma matrix_pow_le_of_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (k : ℕ) :
    ∀ i j, 0 ≤ (A ^ k) i j ∧ (A ^ k) i j ≤ (B ^ k) i j := by
  induction k with
  | zero => intro i j; by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg fun c _ ↦ mul_nonneg (ih i c).1 (hA c j),
      Finset.sum_le_sum fun c _ ↦
        mul_le_mul (ih i c).2 (hAB c j) (hA c j) ((ih i c).1.trans (ih i c).2)⟩

private lemma matrix_smul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (A : Matrix ι ι ℝ)
    (k : ℕ) : (c • A) ^ k = (c ^ k) • (A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ,
      ← pow_succ]

/-! ### 2. Subgraph Exponential Path Bound and Asymptotic Log Helper -/

private lemma finitePaths_sub_exp_bound {V E : Type*} {G : DirectedGraph V E}
    (H : G.Subgraph) (hH : H.IsFinite) {rStar δ : ℝ}
    (hrStar : 0 ≤ rStar) (hδ : 0 < δ)
    (hsub_le : Subgraph.subgraphTopologicalEntropy H hH ≤ ENNReal.ofReal rStar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℕ, ((finitePaths H.toDirectedGraph ℓ).ncard : ℝ) ≤
      C * Real.exp ((rStar + δ) * (ℓ : ℝ)) := by
  classical
  have hlim : Filter.limsup (fun ℓ : ℕ ↦
      cardLog ((finitePaths H.toDirectedGraph ℓ).ncard : ℕ∞) / (ℓ : ℝ≥0∞)) atTop ≤
      ENNReal.ofReal rStar :=
    (limsup_finitePaths_le_subgraphTopologicalEntropy H hH).trans hsub_le
  have hlt_exp : ENNReal.ofReal rStar < ENNReal.ofReal (rStar + δ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hlt_exp))
  let C : ℝ := max 1 ((Finset.range (max 1 N₀)).sup'
    (Finset.nonempty_range_iff.mpr (by omega))
    fun m ↦ ((finitePaths H.toDirectedGraph m).ncard : ℝ))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos.le, fun ℓ ↦ ?_⟩
  by_cases hℓ : ℓ < max 1 N₀
  · have hle1 : ((finitePaths H.toDirectedGraph ℓ).ncard : ℝ) ≤ C :=
      (Finset.le_sup' (fun m ↦ ((finitePaths H.toDirectedGraph m).ncard : ℝ))
        (Finset.mem_range.mpr hℓ)).trans (le_max_right _ _)
    have hexp1 : 1 ≤ Real.exp ((rStar + δ) * (ℓ : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    calc ((finitePaths H.toDirectedGraph ℓ).ncard : ℝ) ≤ C * 1 := by linarith
      _ ≤ C * Real.exp ((rStar + δ) * (ℓ : ℝ)) := mul_le_mul_of_nonneg_left hexp1 hC_pos.le
  · have hℓ1 : 1 ≤ ℓ := by omega
    have hNℓ : N₀ ≤ ℓ := by omega
    rcases Nat.eq_zero_or_pos (finitePaths H.toDirectedGraph ℓ).ncard with h0 | hpos
    · rw [h0]; simp only [CharP.cast_eq_zero]; positivity
    · have hlt' := hN₀ ℓ hNℓ
      rw [cardLog_coe, ← ENNReal.ofReal_natCast ℓ, ← ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt'
      have hlog_lt : Real.log ((finitePaths H.toDirectedGraph ℓ).ncard : ℝ) <
          (rStar + δ) * (ℓ : ℝ) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < ℓ)).mp hlt'
      have hexp_lt := (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr hpos)).mp hlog_lt
      exact hexp_lt.le.trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))

private lemma tendsto_log_linear_div_nat {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.log (A + B * (n : ℝ))) / (n : ℝ≥0∞))
      atTop (𝓝 0) := by
  have hlog_id : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hnat_log : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hlog_id.comp tendsto_natCast_atTop_atTop
  have hconst_zero : Tendsto (fun n : ℕ ↦ Real.log (A + B) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum_zero : Tendsto (fun n : ℕ ↦ (Real.log (A + B) + Real.log (n : ℝ)) / (n : ℝ))
      atTop (𝓝 0) := by
    have h := hconst_zero.add hnat_log
    rw [add_zero] at h
    exact h.congr fun n ↦ by ring
  have henn_zero : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((Real.log (A + B) + Real.log (n : ℝ)) /
      (n : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hsum_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henn_zero
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have harg_pos : 0 < A + B * (n : ℝ) := by positivity
  have hmul_le : A + B * (n : ℝ) ≤ (A + B) * (n : ℝ) := by nlinarith
  have hlog_le : Real.log (A + B * (n : ℝ)) ≤ Real.log (A + B) + Real.log (n : ℝ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log harg_pos hmul_le
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hlog_le (by positivity))

/-! ### 3. Transfer-Matrix Spectral Bounds and Marked-Word Counting -/

section MatrixSpectral

open scoped Matrix.Norms.Operator

private lemma gelfandRadius_transMatTrunc_lt_one {V E : Type*} [DecidableEq V]
    {G : DirectedGraph V E} (F_L : Finset E) {V_L : Finset V} [Nonempty V_L]
    (hV_rng : ∀ e ∈ F_L, G.range e ∈ V_L) {rStar δ : ℝ} (hrStar : 0 ≤ rStar) (hδ : 0 < δ)
    (hStar_ge : ∀ (H : G.Subgraph) (hH : H.IsFinite),
      Subgraph.subgraphTopologicalEntropy H hH ≤ ENNReal.ofReal rStar)
    (T : ℕ) :
    gelfandRadius ((transMatTrunc G F_L V_L (Real.exp (-(rStar + δ))) T).map Complex.ofReal) <
      1 := by
  classical
  let z : ℝ := Real.exp (-(rStar + δ))
  have hz_pos : 0 < z := Real.exp_pos _
  let π : V → V → ℕ → List E := fun w v g ↦
    if hnp : HasNonePath G F_L g w v then Classical.choose hnp else []
  let H'_T : G.Subgraph := Subgraph.ofFinset G (F_L ∪
    ((V_L ×ˢ V_L ×ˢ Finset.range (T + 1)).biUnion fun p ↦ (π p.1 p.2.1 p.2.2).toFinset))
  have hH'_fin : H'_T.IsFinite := Subgraph.ofFinset_isFinite G _
  have hHF : (F_L : Set E) ⊆ H'_T.edges := fun e he ↦ Finset.mem_union_left _ he
  have hπ : ∀ w ∈ V_L, ∀ v ∈ V_L, ∀ g ≤ T, HasNonePath G F_L g w v →
      (π w v g).length = g ∧ G.toUltragraph.IsPath (π w v g) ∧ (∀ e ∈ π w v g, e ∉ F_L) ∧
      (∀ e ∈ π w v g, e ∈ H'_T.edges) ∧
      if hne : π w v g ≠ [] then G.source ((π w v g).head hne) = w ∧
        G.range ((π w v g).getLast hne) = v else w = v := fun w hw v hv g hg hnp ↦ by
    have hspec := (hasNonePath_def G F_L g w v).mp hnp |>.choose_spec
    have hπeq : π w v g = Classical.choose hnp := dite_eq_left hnp
    rw [hπeq]
    refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, fun e he ↦ ?_, hspec.2.2.2⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(w, v, g), Finset.mem_product.mpr ⟨hw, Finset.mem_product.mpr
        ⟨hv, Finset.mem_range.mpr (Nat.lt_succ_of_le hg)⟩⟩,
        by rw [hπeq]; exact List.mem_toFinset.mpr he⟩))
  obtain ⟨C_T, hC_T_nn, hC_T⟩ := finitePaths_sub_exp_bound H'_T hH'_fin hrStar (half_pos hδ)
    (hStar_ge H'_T hH'_fin)
  let r_half : ℝ := Real.exp (-(δ / 2))
  have hr_half_pos : 0 < r_half := Real.exp_pos _
  have hr_half_lt : r_half < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let A := transMatTrunc G F_L V_L z T
  have hA_nn : ∀ u v : V_L, 0 ≤ A u v := fun u v ↦ transMatTrunc_nonneg G F_L V_L hz_pos.le T u v
  refine gelfandRadius_lt_one_of_summable_pow hA_nn fun u v ↦ ?_
  have : Finite H'_T.edges := hH'_fin.2.to_subtype
  have hfin_H'_paths : ∀ ℓ : ℕ, (finitePaths H'_T.toDirectedGraph ℓ).Finite := fun ℓ ↦
    (Set.finite_range fun w : Fin ℓ → H'_T.edges ↦ List.ofFn w).subset fun α ⟨hlen, _⟩ ↦
      ⟨fun i ↦ α[i.1]'(hlen ▸ i.2), by subst hlen; simp⟩
  refine summable_of_sum_range_le (c := 1 + C_T * ∑' ℓ : ℕ, r_half ^ ℓ)
    (fun k ↦ matrix_pow_nonneg hA_nn k u v) fun K ↦ ?_
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  · have hsplit_range : Finset.range K = insert 0 (Finset.Ico 1 K) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_notin : (0 : ℕ) ∉ Finset.Ico 1 K := by simp
    rw [hsplit_range, Finset.sum_insert h0_notin]
    have hk0 : (A ^ 0) u v ≤ 1 := by
      by_cases huv : u = v <;> simp [huv]
    have htail : ∑ k ∈ Finset.Ico 1 K, (A ^ k) u v ≤
        C_T * ∑' ℓ : ℕ, r_half ^ ℓ := by
      let M_K := K * (T + 1)
      calc ∑ k ∈ Finset.Ico 1 K, (A ^ k) u v
          ≤ ∑ k ∈ Finset.Ico 1 K, ∑ ℓ ∈ Finset.Icc 1 (k * (T + 1)),
              ((QWords G F_L V_L H'_T.edges k u v ℓ).card : ℝ) * z ^ ℓ :=
            Finset.sum_le_sum fun k hk ↦
              QWords_trunc_lower F_L hV_rng T H'_T hHF π hπ z hz_pos.le k
                (Finset.mem_Ico.mp hk).1 u v
        _ ≤ ∑ k ∈ Finset.Ico 1 K, ∑ ℓ ∈ Finset.Icc 1 M_K,
              ((QWords G F_L V_L H'_T.edges k u v ℓ).card : ℝ) * z ^ ℓ := by
            refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun _ _ _ ↦ by positivity)
            intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ ⊢
            have hk_lt : k ≤ K := (Finset.mem_Ico.mp hk).2.le
            exact ⟨hℓ.1, hℓ.2.trans (Nat.mul_le_mul_right _ hk_lt)⟩
        _ = ∑ ℓ ∈ Finset.Icc 1 M_K,
              (∑ k ∈ Finset.Ico 1 K, ((QWords G F_L V_L H'_T.edges k u v ℓ).card : ℝ)) * z ^ ℓ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ ↦ (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 M_K,
              ((finitePaths H'_T.toDirectedGraph ℓ).ncard : ℝ) * z ^ ℓ := by
            refine Finset.sum_le_sum fun ℓ _ ↦
              mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz_pos.le _)
            norm_cast
            let U := (Finset.Ico 1 K).biUnion fun k ↦ QWords G F_L V_L H'_T.edges k u v ℓ
            have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 K : Set ℕ)
                fun k ↦ QWords G F_L V_L H'_T.edges k u v ℓ := fun k₁ _ k₂ _ hne ↦ by
              refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
              have h1 := (mem_QWords_iff.mp hw₁).1
              have h2 := (mem_QWords_iff.mp hw₂).1
              exact h1.symm.trans h2
            rw [← Finset.card_biUnion hdisj]
            choose α hne hlen hpath hsub hhd hw_eq _ _ using fun w (hw : w ∈ U) ↦
              Exists.elim (Finset.mem_biUnion.mp hw) fun _ h ↦ (mem_QWords_iff.mp h.2).2
            let toPath : U → List H'_T.edges := fun w ↦ List.ofFn fun i : Fin ℓ ↦
              ⟨(α w.1 w.2)[i.1]'(Nat.lt_of_lt_of_eq i.2 (hlen w.1 w.2).symm),
                hsub w.1 w.2 ((α w.1 w.2)[i.1]'(Nat.lt_of_lt_of_eq i.2 (hlen w.1 w.2).symm))
                  (List.getElem_mem (Nat.lt_of_lt_of_eq i.2 (hlen w.1 w.2).symm))⟩
            have hmaps : ∀ w : U, toPath w ∈ (hfin_H'_paths ℓ).toFinset := fun w ↦ by
              refine (hfin_H'_paths ℓ).mem_toFinset.mpr ⟨by simp [toPath], ?_⟩
              rw [H'_T.toDirectedGraph.toUltragraph_isPath_iff]; intro i hi
              simp only [toPath, List.length_ofFn] at hi; simp only [toPath, List.getElem_ofFn]
              have hs := (G.toUltragraph_isPath_iff.mp (hpath w.1 w.2)) i
                (by rw [hlen w.1 w.2]; exact hi)
              exact Subtype.ext hs
            have hinj : Function.Injective toPath := fun w₁ w₂ heq ↦ by
              have hmap_val : ∀ w : U, List.map Subtype.val (toPath w) = α w.1 w.2 := fun w ↦ by
                refine List.ext_getElem (by simp [toPath, hlen w.1 w.2]) fun i hi _ ↦ ?_
                simp [toPath]
              have hα_eq : α w₁.1 w₁.2 = α w₂.1 w₂.2 := by
                rw [← hmap_val w₁, ← hmap_val w₂, heq]
              exact Subtype.ext ((hw_eq w₁.1 w₁.2).symm.trans (hα_eq ▸ hw_eq w₂.1 w₂.2))
            have hle_fin : Fintype.card U ≤ (hfin_H'_paths ℓ).toFinset.card :=
              Finset.card_le_card_of_injOn (fun w : U ↦ toPath w)
                (fun w _ ↦ Finset.mem_coe.mpr (hmaps w)) (fun w₁ _ w₂ _ h ↦ hinj h)
            simpa only [Fintype.card_coe, Set.ncard_eq_toFinset_card _ (hfin_H'_paths ℓ)]
              using hle_fin
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 M_K, C_T * r_half ^ ℓ := by
            refine Finset.sum_le_sum fun ℓ _ ↦ ?_
            have hC_mul := mul_le_mul_of_nonneg_right (hC_T ℓ) (pow_nonneg hz_pos.le ℓ)
            refine hC_mul.trans_eq ?_
            have hexp_mul : Real.exp ((rStar + δ / 2) * (ℓ : ℝ)) * z ^ ℓ = r_half ^ ℓ := by
              rw [show z ^ ℓ = Real.exp (-(rStar + δ) * (ℓ : ℝ)) by
                simp [z, ← Real.exp_nat_mul]; ring_nf]
              rw [← Real.exp_add, show r_half ^ ℓ = Real.exp (-(δ / 2) * (ℓ : ℝ)) by
                simp [r_half, ← Real.exp_nat_mul]; ring_nf]
              congr 1; ring
            rw [mul_assoc, hexp_mul]
        _ ≤ C_T * ∑' ℓ : ℕ, r_half ^ ℓ := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ hC_T_nn
            exact ((summable_geometric_of_lt_one hr_half_pos.le hr_half_lt).sum_le_tsum
              (Finset.Icc 1 M_K) fun _ _ ↦ by positivity)
    linarith

private lemma summable_transMatInf_pow_of_shift {V E : Type*} [DecidableEq V]
    {G : DirectedGraph V E} (F_L : Finset E) {V_L : Finset V} [Nonempty V_L]
    (hV_rng : ∀ e ∈ F_L, G.range e ∈ V_L) {rStar δ : ℝ} (hrStar : 0 ≤ rStar) (hδ : 0 < δ)
    (hStar_ge : ∀ (H : G.Subgraph) (hH : H.IsFinite),
      Subgraph.subgraphTopologicalEntropy H hH ≤ ENNReal.ofReal rStar) :
    let z' : ℝ := Real.exp (-(rStar + 2 * δ))
    (∀ u v : V_L, Summable fun g ↦ transTerm G F_L V_L z' u v g) ∧
      (∀ u v : V_L, Summable fun k : ℕ ↦ (transMatInf G F_L V_L z' ^ k) u v) := by
  let z : ℝ := Real.exp (-(rStar + δ))
  let z' : ℝ := Real.exp (-(rStar + 2 * δ))
  have hz_pos : 0 < z := Real.exp_pos _
  have hz'_pos : 0 < z' := Real.exp_pos _
  have hz_lt : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz'_lt : z' < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_term : ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ u v : V_L,
      Summable fun g ↦ transTerm G F_L V_L r u v g := fun {r} hr hr1 u v ↦ by
    refine Summable.of_nonneg_of_le (fun g ↦ transTerm_nonneg G F_L V_L hr u v g)
      (fun g ↦ ?_) ((summable_geometric_of_lt_one hr hr1).mul_left ((F_L.card : ℝ) * r))
    rw [transTerm_def]
    calc r ^ (g + 1) * (edgeCountNone G F_L u.1 v.1 g : ℝ)
        ≤ r ^ (g + 1) * (F_L.card : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (edgeCountNone_le_card G F_L u.1 v.1 g))
            (pow_nonneg hr _)
      _ = (F_L.card : ℝ) * r * r ^ g := by rw [pow_succ']; ring
  have hsum_z := hsum_term hz_pos.le hz_lt
  have hsum_z' := hsum_term hz'_pos.le hz'_lt
  refine ⟨hsum_z', fun u v ↦ ?_⟩
  let B := transMatInf G F_L V_L z
  let B' := transMatInf G F_L V_L z'
  have htend_trunc : ∀ a b : V_L,
      Tendsto (fun T ↦ transMatTrunc G F_L V_L z T a b) atTop (𝓝 (B a b)) := fun a b ↦ by
    have hnat := ((hsum_z a b).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, transMatTrunc_apply, transMatInf_apply, B] using hnat
  have hgr_inf : gelfandRadius (B.map Complex.ofReal) ≤ 1 :=
    gelfandRadius_le_one_of_tendsto htend_trunc
      (gelfandRadius_transMatTrunc_lt_one F_L hV_rng hrStar hδ hStar_ge)
  have hz'_eq : z' = Real.exp (-δ) * z := by
    simp only [z', z, ← Real.exp_add]; congr 1; ring
  have hexp_neg_le : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hB'_le : ∀ a b : V_L, B' a b ≤ (Real.exp (-δ) • B) a b := fun a b ↦ by
    dsimp only [B, B']
    rw [Matrix.smul_apply, smul_eq_mul, transMatInf_apply, transMatInf_apply,
      ← (hsum_z a b).tsum_mul_left]
    refine (hsum_z' a b).tsum_le_tsum (fun g ↦ ?_) ((hsum_z a b).mul_left _)
    rw [transTerm_def, transTerm_def, hz'_eq, mul_pow]
    have hpow_le : (Real.exp (-δ)) ^ (g + 1) ≤ Real.exp (-δ) := by
      have := pow_le_pow_of_le_one (Real.exp_pos _).le hexp_neg_le (Nat.le_add_left 1 g)
      simpa only [pow_one] using this
    calc (Real.exp (-δ)) ^ (g + 1) * z ^ (g + 1) * (edgeCountNone G F_L a.1 b.1 g : ℝ)
        ≤ Real.exp (-δ) * z ^ (g + 1) * (edgeCountNone G F_L a.1 b.1 g : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hz_pos.le _))
            (Nat.cast_nonneg _)
      _ = Real.exp (-δ) * (z ^ (g + 1) * (edgeCountNone G F_L a.1 b.1 g : ℝ)) := by ring
  have hB_nn : ∀ a b : V_L, 0 ≤ B a b := fun a b ↦ transMatInf_nonneg G F_L V_L hz_pos.le a b
  have hB'_nn : ∀ a b : V_L, 0 ≤ B' a b := fun a b ↦ transMatInf_nonneg G F_L V_L hz'_pos.le a b
  have hlt_rad : gelfandRadius (B.map Complex.ofReal) < Real.exp (δ / 2) :=
    hgr_inf.trans_lt (Real.one_lt_exp_iff.mpr (half_pos hδ))
  have hev_norm : ∀ᶠ k : ℕ in atTop, ‖(B.map Complex.ofReal) ^ k‖ ≤ (Real.exp (δ / 2)) ^ k := by
    filter_upwards [(tendsto_order.mp (tendsto_gelfandRadius (B.map Complex.ofReal))).2
      (Real.exp (δ / 2)) hlt_rad, eventually_ge_atTop 1] with k hk hk1
    have hpow := pow_lt_pow_left₀ hk (by positivity) (by omega : k ≠ 0)
    rw [Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)] at hpow
    exact hpow.le
  have hev_bound : ∀ᶠ k : ℕ in atTop, ‖(B' ^ k) u v‖ ≤ (Real.exp (-(δ / 2))) ^ k := by
    filter_upwards [hev_norm] with k hk
    have hle := (matrix_pow_le_of_entry_le hB'_nn hB'_le k u v).2
    rw [matrix_smul_pow, Matrix.smul_apply, smul_eq_mul] at hle
    have hnn := (matrix_pow_le_of_entry_le hB'_nn hB'_le k u v).1
    rw [Real.norm_of_nonneg hnn]
    calc (B' ^ k) u v
        ≤ (Real.exp (-δ)) ^ k * (B ^ k) u v := hle
      _ ≤ (Real.exp (-δ)) ^ k * ‖(B.map Complex.ofReal) ^ k‖ :=
          mul_le_mul_of_nonneg_left (matrix_entry_le_norm hB_nn k u v)
            (pow_nonneg (by positivity) _)
      _ ≤ (Real.exp (-δ)) ^ k * (Real.exp (δ / 2)) ^ k :=
          mul_le_mul_of_nonneg_left hk (pow_nonneg (by positivity) _)
      _ = (Real.exp (-(δ / 2))) ^ k := by
          rw [← mul_pow, ← Real.exp_add]; congr 2; ring
  exact Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))
    hev_bound

end MatrixSpectral

private lemma markedGraphWords_card_le {V E : Type*} [DecidableEq V]
    {G : DirectedGraph V E} (F_L : Finset E) {V_L : Finset V}
    (hV_src : ∀ e ∈ F_L, G.source e ∈ V_L) (hV_rng : ∀ e ∈ F_L, G.range e ∈ V_L)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1)
    (hsum : ∀ u v : V_L, Summable fun g ↦ transTerm G F_L V_L r u v g) (N : ℕ) :
    ((markedGraphWords G F_L N).card : ℝ) * r ^ N ≤
      1 + (N : ℝ) * ∑ u : V_L, ∑ v : V_L,
        ∑ k ∈ Finset.Icc 1 N, ((transMatInf G F_L V_L r ^ k) u v) := by
  classical
  let Idx := Finset.range N ×ˢ (Finset.univ : Finset V_L) ×ˢ (Finset.univ : Finset V_L) ×ˢ
    Finset.Icc 1 N ×ˢ Finset.range (N + 1)
  let Sig := Idx.sigma fun x ↦ QWords G F_L V_L Set.univ x.2.2.2.1 x.2.1 x.2.2.1 x.2.2.2.2
  let embedW : Sigma (fun x : ℕ × V_L × V_L × ℕ × ℕ ↦ List (Option F_L)) → List (Option F_L) :=
    fun ⟨x, w_mid⟩ ↦ List.replicate x.1 none ++ w_mid ++ List.replicate (N - x.1 - x.2.2.2.2) none
  have hsub : markedGraphWords G F_L N ⊆
      insert (List.replicate N (none : Option F_L)) (Sig.image embedW) := fun w hw ↦ by
    rcases mem_markedGraphWords_iff.mp hw with ⟨α, ⟨hlen, hpath⟩, hw_eq⟩
    let Sidx : Finset (Fin α.length) := Finset.univ.filter fun i ↦ α[i.1] ∈ F_L
    by_cases hSne : Sidx.Nonempty
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      let i₁ := Sidx.min' hSne; let i₂ := Sidx.max' hSne
      have hi_le : i₁.1 ≤ i₂.1 := Fin.le_def.mp (Sidx.min'_le _ (Sidx.max'_mem hSne))
      have hi₂_lt : i₂.1 < N := hlen ▸ i₂.2
      let p₁ := i₁.1; let ℓ := i₂.1 - i₁.1 + 1
      let mid := (α.drop p₁).take ℓ
      have hmid_len : mid.length = ℓ := by
        simp only [mid, List.length_take, List.length_drop, min_eq_left_iff]; omega
      have hmid_ne : mid ≠ [] := fun h ↦ by
        have := congrArg List.length h; rw [hmid_len] at this; simp [ℓ] at this
      have hmid_get : ∀ j (hj : j < ℓ),
          mid[j]'(hmid_len ▸ hj) = α[p₁ + j]'(by omega) := fun j hj ↦ by
        simp [mid]
      have hmid_path : G.toUltragraph.IsPath mid := by
        rw [G.toUltragraph_isPath_iff] at hpath ⊢
        intro j hj; rw [hmid_len] at hj
        simpa only [hmid_get j (by omega), hmid_get (j + 1) hj, Nat.add_assoc] using
          hpath (p₁ + j) (by omega)
      have hmid_hd : mid.head hmid_ne ∈ F_L := by
        rw [List.head_eq_getElem_zero, hmid_get 0 (by omega)]
        have hidx : α[p₁ + 0]'(by omega) = α[i₁.1] := by congr 1
        rw [hidx]
        exact (Finset.mem_filter.mp (Sidx.min'_mem hSne)).2
      have hmid_last : mid.getLast hmid_ne = α[i₂.1] := by
        rw [List.getLast_eq_getElem]
        have heq := hmid_get (mid.length - 1) (by rw [hmid_len]; omega)
        have hidx : α[p₁ + (mid.length - 1)]'(by rw [hmid_len]; omega) = α[i₂.1] := by
          congr 1; rw [hmid_len]; omega
        exact heq.trans hidx
      have he₂_F : α[i₂.1] ∈ F_L := (Finset.mem_filter.mp (Sidx.max'_mem hSne)).2
      let u : V_L := ⟨G.source (mid.head hmid_ne), hV_src _ hmid_hd⟩
      let v : V_L := ⟨G.range (mid.getLast hmid_ne), hV_rng _ (hmid_last ▸ he₂_F)⟩
      let w_mid := wOfList F_L mid
      let k := w_mid.countP Option.isSome
      have hk_ge : 1 ≤ k := by
        dsimp only [k, w_mid]
        cases hm : mid with
        | nil => exact absurd hm hmid_ne
        | cons hd tl =>
          have hhd_F : hd ∈ F_L := by simpa [hm] using hmid_hd
          simp [wOfList_cons_mem hhd_F]
      have hk_le : k ≤ N := by
        have := List.countP_le_length (p := Option.isSome) (l := w_mid)
        rw [wOfList_length, hmid_len] at this; omega
      have hw_mid_mem : w_mid ∈ QWords G F_L V_L Set.univ k u v ℓ := mem_QWords_iff.mpr
        ⟨rfl, mid, hmid_ne, hmid_len, hmid_path, fun _ _ ↦ trivial, hmid_hd, rfl, rfl, rfl⟩
      let pref := α.take p₁
      let suff := α.drop (i₂.1 + 1)
      have hα_len : α.length = N := hlen
      have hpref_len : pref.length = p₁ := by
        simp [pref, Nat.min_eq_left (by omega : p₁ ≤ α.length)]
      have hpre_mid : α.take (i₂.1 + 1) = pref ++ mid := by
        refine List.ext_getElem (by simp [pref, hmid_len, hα_len]; omega) fun j hj₁ hj₂ ↦ ?_
        by_cases hjp : j < p₁
        · rw [List.getElem_append_left (by omega)]; simp [pref]
        · rw [List.getElem_append_right (by omega)]
          have hjℓ : j - p₁ < ℓ := by simp [hα_len] at hj₁; omega
          have hmt := hmid_get (j - p₁) hjℓ
          have hmid_idx : mid[j - pref.length]'(by simp [hpref_len, hmid_len]; omega) =
              mid[j - p₁]'(hmid_len ▸ hjℓ) := by congr 1; rw [hpref_len]
          have hα_idx : α[p₁ + (j - p₁)]'(by omega) = α[j]'(by omega) := by congr 1; omega
          have htake : (α.take (i₂.1 + 1))[j]'hj₁ = α[j]'(by omega) := List.getElem_take
          exact htake.trans (hα_idx.symm.trans (hmt.symm.trans hmid_idx.symm))
      have hα_split : α = pref ++ mid ++ suff := by
        rw [← hpre_mid]; exact (List.take_append_drop (i₂.1 + 1) α).symm
      have hpref_none : ∀ e ∈ pref, e ∉ F_L := fun e he heF ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        have hj_p : j < p₁ := hpref_len ▸ hj
        have hj_α : j < α.length := by omega
        have hmem : (⟨j, hj_α⟩ : Fin α.length) ∈ Sidx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [pref] using heF⟩
        have hle := Fin.le_def.mp (Sidx.min'_le _ hmem)
        exact absurd hj_p (not_lt_of_ge hle)
      have hsuff_none : ∀ e ∈ suff, e ∉ F_L := fun e he heF ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        have hj_α : i₂.1 + 1 + j < α.length := by
          simp only [suff, List.length_drop] at hj; omega
        have hmem : (⟨i₂.1 + 1 + j, hj_α⟩ : Fin α.length) ∈ Sidx :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [suff] using heF⟩
        have hle := Fin.le_def.mp (Sidx.le_max' _ hmem)
        change i₂.1 + 1 + j ≤ i₂.1 at hle; omega
      have hw_split : w = embedW ⟨(p₁, u, v, k, ℓ), w_mid⟩ := by
        rw [← hw_eq]; conv_lhs => rw [hα_split]
        rw [wOfList_append, wOfList_append, wOfList_eq_replicate_none F_L hpref_none,
          wOfList_eq_replicate_none F_L hsuff_none, hpref_len]
        have hsuff_len : suff.length = N - p₁ - ℓ := by
          simp only [suff, List.length_drop, hα_len, ℓ, p₁]; omega
        rw [hsuff_len]
      refine ⟨⟨(p₁, u, v, k, ℓ), w_mid⟩, Finset.mem_sigma.mpr ⟨?_, hw_mid_mem⟩, hw_split.symm⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hlen ▸ i₁.2), Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩,
            Finset.mem_range.mpr (by dsimp only [ℓ, p₁]; omega)⟩⟩⟩⟩
    · have hα_none : ∀ e ∈ α, e ∉ F_L := fun e he heF ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
        exact hSne ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heF⟩⟩
      rw [← hw_eq, wOfList_eq_replicate_none F_L hα_none, hlen]
      exact Finset.mem_insert_self _ _
  have hcard_le : (markedGraphWords G F_L N).card ≤
      1 + ∑ _p₁ ∈ Finset.range N, ∑ u : V_L, ∑ v : V_L, ∑ k ∈ Finset.Icc 1 N,
        ∑ ℓ ∈ Finset.range (N + 1), (QWords G F_L V_L Set.univ k u v ℓ).card := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    rw [add_comm _ 1]; refine Nat.add_le_add_left (Finset.card_image_le.trans ?_) 1
    rw [Finset.card_sigma]; dsimp only [Idx]
    simp only [Finset.sum_product]; exact le_rfl
  calc ((markedGraphWords G F_L N).card : ℝ) * r ^ N
      ≤ (1 + ∑ _p₁ ∈ Finset.range N, ∑ u : V_L, ∑ v : V_L, ∑ k ∈ Finset.Icc 1 N,
            ∑ ℓ ∈ Finset.range (N + 1), ((QWords G F_L V_L Set.univ k u v ℓ).card : ℝ)) *
          r ^ N := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_pos.le _)
        exact_mod_cast hcard_le
    _ = 1 * r ^ N + ∑ _p₁ ∈ Finset.range N, ∑ u : V_L, ∑ v : V_L, ∑ k ∈ Finset.Icc 1 N,
          ∑ ℓ ∈ Finset.range (N + 1), ((QWords G F_L V_L Set.univ k u v ℓ).card : ℝ) * r ^ N := by
        simp_rw [add_mul, Finset.sum_mul]
    _ ≤ 1 + ∑ _p₁ ∈ Finset.range N, ∑ u : V_L, ∑ v : V_L, ∑ k ∈ Finset.Icc 1 N,
          ∑ ℓ ∈ Finset.range (N + 1), ((QWords G F_L V_L Set.univ k u v ℓ).card : ℝ) * r ^ ℓ := by
        refine add_le_add (by simpa using pow_le_one₀ hr_pos.le hr_lt.le (n := N)) ?_
        refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun ℓ hℓ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_pos.le hr_lt.le
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))) (Nat.cast_nonneg _)
    _ ≤ 1 + ∑ _p₁ ∈ Finset.range N, ∑ u : V_L, ∑ v : V_L, ∑ k ∈ Finset.Icc 1 N,
          ((transMatInf G F_L V_L r ^ k) u v) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun u _ ↦
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun k hk ↦ ?_)
        exact QWords_inf_upper F_L hV_src r hr_pos.le hsum k (Finset.mem_Icc.mp hk).1
          (N + 1) u v
    _ = 1 + (N : ℝ) * ∑ u : V_L, ∑ v : V_L, ∑ k ∈ Finset.Icc 1 N,
          ((transMatInf G F_L V_L r ^ k) u v) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-! ### 4. Main Theorems -/

/-- For any row-finite directed graph `G` without sinks and any edge numbering `h : E ↪ ℕ+`,
the Bowen–Gurevich metric entropy `gurevichMetricEntropy G hns hrf h` is bounded above by the
supremum of `Subgraph.subgraphTopologicalEntropy H hH` over all finite subgraphs `H` of `G`. -/
theorem gurevichMetricEntropy_le_iSup_subgraph {V E : Type*} {G : DirectedGraph V E}
    (hns : G.HasNoSinks) (hrf : G.IsRowFinite) (h : E ↪ ℕ+) :
    gurevichMetricEntropy G hns hrf h ≤
      ⨆ (H : G.Subgraph) (hH : H.IsFinite), Subgraph.subgraphTopologicalEntropy H hH := by
  classical
  let hStar : ℝ≥0∞ := ⨆ (H : G.Subgraph) (hH : H.IsFinite), Subgraph.subgraphTopologicalEntropy H hH
  change gurevichMetricEntropy G hns hrf h ≤ hStar
  rcases eq_top_or_lt_top hStar with htop | hfin
  · exact htop ▸ le_top
  let rStar : ℝ := hStar.toReal
  have hrStar_nonneg : 0 ≤ rStar := ENNReal.toReal_nonneg
  have hStar_eq : ENNReal.ofReal rStar = hStar := ENNReal.ofReal_toReal hfin.ne
  have hStar_ge : ∀ (H : G.Subgraph) (hH : H.IsFinite),
      Subgraph.subgraphTopologicalEntropy H hH ≤ ENNReal.ofReal rStar := fun H hH ↦
    hStar_eq ▸ le_iSup₂_of_le H hH le_rfl
  let _ : MetricSpace G.toUltragraph.ShiftPoint := G.gurevichMetricSpace hrf h
  let S := shiftDeaconuRenaultMap G hns hrf
  rw [gurevichMetricEntropy_def, DR.metricEntropy_def]
  refine iSup₂_le fun K _ ↦ ?_
  rw [DR.metricCompactEntropy_def]
  refine iSup₂_le fun ε hε ↦ ?_
  rw [← hStar_eq]
  refine ENNReal.le_of_forall_pos_le_add fun δ' hδ'_pos _ ↦ ?_
  let δ : ℝ := (δ' : ℝ) / 2
  have hδ : 0 < δ := half_pos (NNReal.coe_pos.mpr hδ'_pos)
  have h2δ : ENNReal.ofReal (2 * δ) = (δ' : ℝ≥0∞) := by
    rw [show 2 * δ = (δ' : ℝ) by ring, ENNReal.ofReal_coe_nnreal]
  refine le_trans ?_ ((ENNReal.ofReal_add_le (p := rStar) (q := 2 * δ)).trans_eq (by rw [h2δ]))
  obtain ⟨M, hM⟩ :=
    exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨L₀, hL₀⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
  let L : ℕ := L₀ + 1
  have hL_pos : 1 ≤ L := Nat.succ_pos L₀
  have hL : (1 : ℝ) / (L : ℝ) < ε / 4 := by
    simpa only [L, Nat.cast_add, Nat.cast_one] using hL₀
  have hFL_fin : {e : E | (h e : ℕ) ≤ L}.Finite :=
    ((Finset.range (L + 1)).finite_toSet.preimage
      (PNat.coe_injective.comp h.injective).injOn).subset fun _ he ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  let F_L : Finset E := hFL_fin.toFinset
  have hFL : ∀ e : E, e ∈ F_L ↔ (h e : ℕ) ≤ L := fun e ↦ by simp [F_L, Set.Finite.mem_toFinset]
  by_cases hFE : F_L = ∅
  · have hW1 : ∀ n : ℕ, (markedGraphWords G F_L (n + M)).card ≤ 1 := fun n ↦ by
      have hsub : markedGraphWords G F_L (n + M) ⊆ {List.replicate (n + M) (none : Option F_L)} :=
        fun w hw ↦ by
          rw [Finset.mem_singleton]
          rcases mem_markedGraphWords_iff.mp hw with ⟨α, hα, rfl⟩
          rw [wOfList_eq_replicate_none F_L (fun e _ he ↦ by simp [hFE] at he), hα.1]
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    have hzero : DR.metricScaleEntropy S K ε = 0 := by
      rw [DR.metricScaleEntropy_def S]
      have hev : (fun n : ℕ ↦ cardLog (DR.ssepCard S n ε K) / (n : ℝ≥0∞)) =ᶠ[atTop] fun _ ↦ 0 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hle1 := (gurevich_ssepCard_le_wCard hns hrf h (K := K) hε hM hL_pos hL F_L hFL
          n hn).trans (WithTop.coe_le_coe.mpr (hW1 n))
        have hc1 : cardLog ((1 : ℕ) : ℕ∞) = 0 := by rw [cardLog_coe]; simp
        have hc0 : cardLog (DR.ssepCard S n ε K) = 0 :=
          le_antisymm ((cardLog_mono hle1).trans_eq hc1) bot_le
        rw [hc0, ENNReal.zero_div]
      rw [Filter.limsup_congr hev, limsup_const]
    rw [hzero]; exact zero_le
  have hF_ne : F_L.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFE
  let V_L : Finset V := F_L.image G.source ∪ F_L.image G.range
  have hV_src : ∀ e ∈ F_L, G.source e ∈ V_L := fun e he ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  have hV_rng : ∀ e ∈ F_L, G.range e ∈ V_L := fun e he ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  have hV_ne : Nonempty V_L := by
    obtain ⟨e₀, he₀⟩ := hF_ne
    exact ⟨⟨G.source e₀, hV_src e₀ he₀⟩⟩
  let z' : ℝ := Real.exp (-(rStar + 2 * δ))
  have hz'_pos : 0 < z' := Real.exp_pos _
  have hz'_lt : z' < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨hsum_z', hsum_pow⟩ :=
    summable_transMatInf_pow_of_shift F_L hV_rng hrStar_nonneg hδ hStar_ge
  let S_inf : ℝ := ∑ u : V_L, ∑ v : V_L, ∑' k : ℕ, ((transMatInf G F_L V_L z' ^ k) u v)
  have hpow_nn : ∀ (k : ℕ) (u v : V_L), 0 ≤ (transMatInf G F_L V_L z' ^ k) u v := fun k u v ↦
    matrix_pow_nonneg (fun a b ↦ transMatInf_nonneg G F_L V_L hz'_pos.le a b) k u v
  have hS_inf_nn : 0 ≤ S_inf :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ tsum_nonneg fun k ↦ hpow_nn k u v
  let A_lin : ℝ := 1 + (M : ℝ) * S_inf
  have hA_pos : 0 < A_lin := by positivity
  have hbound_n : ∀ n ≥ 1, cardLog (DR.ssepCard S n ε K) / (n : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.log (A_lin + S_inf * (n : ℝ))) / (n : ℝ≥0∞) +
        ENNReal.ofReal (rStar + 2 * δ) * (((n + M : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)) := fun n hn ↦ by
    have hcard_prod := markedGraphWords_card_le F_L hV_src hV_rng hz'_pos hz'_lt hsum_z' (n + M)
    have hsum_le_S : ∑ u : V_L, ∑ v : V_L, ∑ k ∈ Finset.Icc 1 (n + M),
        ((transMatInf G F_L V_L z' ^ k) u v) ≤ S_inf := by
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      calc ∑ k ∈ Finset.Icc 1 (n + M), ((transMatInf G F_L V_L z' ^ k) u v)
          ≤ ∑ k ∈ Finset.range (n + M + 1), ((transMatInf G F_L V_L z' ^ k) u v) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun k _ _ ↦ hpow_nn k u v
        _ ≤ ∑' k : ℕ, ((transMatInf G F_L V_L z' ^ k) u v) :=
            (hsum_pow u v).sum_le_tsum _ fun k _ ↦ hpow_nn k u v
    have hcard_mul : ((markedGraphWords G F_L (n + M)).card : ℝ) * z' ^ (n + M) ≤
        A_lin + S_inf * (n : ℝ) := by
      refine hcard_prod.trans ?_
      have hmul_le : ((n + M : ℕ) : ℝ) * ∑ u : V_L, ∑ v : V_L, ∑ k ∈ Finset.Icc 1 (n + M),
          ((transMatInf G F_L V_L z' ^ k) u v) ≤ ((n + M : ℕ) : ℝ) * S_inf :=
        mul_le_mul_of_nonneg_left hsum_le_S (Nat.cast_nonneg _)
      calc 1 + ((n + M : ℕ) : ℝ) * ∑ u : V_L, ∑ v : V_L, ∑ k ∈ Finset.Icc 1 (n + M),
              ((transMatInf G F_L V_L z' ^ k) u v)
          ≤ 1 + ((n + M : ℕ) : ℝ) * S_inf := by linarith
        _ = A_lin + S_inf * (n : ℝ) := by simp only [A_lin, Nat.cast_add]; ring
    have hcard_exp : ((markedGraphWords G F_L (n + M)).card : ℝ) ≤
        (A_lin + S_inf * (n : ℝ)) * Real.exp ((rStar + 2 * δ) * ((n + M : ℕ) : ℝ)) := by
      have hz_inv : (z' ^ (n + M))⁻¹ = Real.exp ((rStar + 2 * δ) * ((n + M : ℕ) : ℝ)) := by
        rw [show z' ^ (n + M) = Real.exp (-(rStar + 2 * δ) * ((n + M : ℕ) : ℝ)) by
          simp [z', ← Real.exp_nat_mul]; ring_nf, ← Real.exp_neg]; congr 1; ring
      rw [← hz_inv, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hz'_pos (n + M))).mpr hcard_mul
    have hlog_card : cardLog (DR.ssepCard S n ε K) ≤
        ENNReal.ofReal (Real.log (A_lin + S_inf * (n : ℝ))) +
          ENNReal.ofReal (rStar + 2 * δ) * ((n + M : ℕ) : ℝ≥0∞) := by
      refine (cardLog_mono (gurevich_ssepCard_le_wCard hns hrf h (K := K) hε hM hL_pos hL F_L
        hFL n hn)).trans ?_
      rw [cardLog_coe]
      rcases Nat.eq_zero_or_pos (markedGraphWords G F_L (n + M)).card with h0 | hpos
      · simp [h0]
      · have hlog_le : Real.log ((markedGraphWords G F_L (n + M)).card : ℝ) ≤
            Real.log (A_lin + S_inf * (n : ℝ)) + (rStar + 2 * δ) * ((n + M : ℕ) : ℝ) := by
          rw [← Real.log_exp ((rStar + 2 * δ) * ((n + M : ℕ) : ℝ)),
            ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
          exact Real.log_le_log (Nat.cast_pos.mpr hpos) hcard_exp
        calc ENNReal.ofReal (Real.log ((markedGraphWords G F_L (n + M)).card : ℝ))
            ≤ ENNReal.ofReal (Real.log (A_lin + S_inf * (n : ℝ)) +
                (rStar + 2 * δ) * ((n + M : ℕ) : ℝ)) := ENNReal.ofReal_le_ofReal hlog_le
          _ ≤ ENNReal.ofReal (Real.log (A_lin + S_inf * (n : ℝ))) +
                ENNReal.ofReal ((rStar + 2 * δ) * ((n + M : ℕ) : ℝ)) := ENNReal.ofReal_add_le
          _ = ENNReal.ofReal (Real.log (A_lin + S_inf * (n : ℝ))) +
                ENNReal.ofReal (rStar + 2 * δ) * ((n + M : ℕ) : ℝ≥0∞) := by
              rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_natCast]
    refine (ENNReal.div_le_div_right hlog_card _).trans_eq ?_
    rw [ENNReal.add_div, mul_div_assoc]
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.log (A_lin + S_inf * (n : ℝ))) / (n : ℝ≥0∞) +
        ENNReal.ofReal (rStar + 2 * δ) * (((n + M : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞)))
      atTop (𝓝 (0 + ENNReal.ofReal (rStar + 2 * δ))) := by
    refine (tendsto_log_linear_div_nat hA_pos hS_inf_nn).add ?_
    have hreal : Tendsto (fun n : ℕ ↦ ((n + M : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (M : ℝ) * (1 / (n : ℝ))) atTop
          (𝓝 (1 + (M : ℝ) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
      rw [mul_zero, add_zero] at h0; refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hn_ne]
    have hprod : Tendsto (fun n : ℕ ↦ (rStar + 2 * δ) * (((n + M : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 (rStar + 2 * δ)) := by
      simpa only [mul_one] using (tendsto_const_nhds (x := rStar + 2 * δ)).mul hreal
    refine (ENNReal.tendsto_ofReal hprod).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [zero_add] at hlim_rhs
  rw [DR.metricScaleEntropy_def S]
  exact (Filter.limsup_le_limsup (eventually_atTop.mpr ⟨1, hbound_n⟩)).trans_eq hlim_rhs.limsup_eq

/-- For every row-finite directed graph `G` without sinks and every edge numbering `h : E ↪ ℕ+`,
the open-cover topological entropy, Bowen–Gurevich metric entropy, and supremum of finite-subgraph
topological entropies all coincide. -/
theorem gurevichMetricEntropy_eq_iSup_subgraph {V E : Type*} {G : DirectedGraph V E}
    (hns : G.HasNoSinks) (hrf : G.IsRowFinite) (h : E ↪ ℕ+) :
    DR.topologicalEntropy (shiftDeaconuRenaultMap G hns hrf) =
        gurevichMetricEntropy G hns hrf h ∧
      gurevichMetricEntropy G hns hrf h =
        ⨆ (H : G.Subgraph) (hH : H.IsFinite), Subgraph.subgraphTopologicalEntropy H hH := by
  let S := shiftDeaconuRenaultMap G hns hrf
  have h1 : DR.topologicalEntropy S ≤ gurevichMetricEntropy G hns hrf h :=
    @DR.topologicalEntropy_le_metricEntropy G.toUltragraph.ShiftPoint
      (G.gurevichMetricSpace hrf h) S
  have h2 : gurevichMetricEntropy G hns hrf h ≤
      ⨆ (H : G.Subgraph) (hH : H.IsFinite), Subgraph.subgraphTopologicalEntropy H hH :=
    gurevichMetricEntropy_le_iSup_subgraph hns hrf h
  have h3 : (⨆ (H : G.Subgraph) (hH : H.IsFinite), Subgraph.subgraphTopologicalEntropy H hH) =
      DR.topologicalEntropy S :=
    (topologicalEntropy_eq_iSup_subgraph hns hrf).symm
  exact ⟨le_antisymm h1 (h2.trans_eq h3), le_antisymm h2 (h3 ▸ h1)⟩

/-- For every countable locally finite directed graph `G` without sinks and nonempty vertex type,
the open-cover topological entropy and the canonical ultragraph metric entropy of `G` coincide. -/
theorem andorinha_topologicalEntropy_eq_metricEntropy_of_isLocallyFinite {V E : Type*}
    [Countable V] [Countable E] [Nonempty V] {G : DirectedGraph V E}
    (hns : G.HasNoSinks) (hlf : G.IsLocallyFinite) :
    UltragraphShift.topologicalEntropy G.toUltragraph (G.hasNoSinks_iff_toUltragraph.mp hns)
        (satisfiesRFUM_of_isRowFinite hlf.isRowFinite) =
      UltragraphShift.metricEntropy G.toUltragraph (G.hasNoSinks_iff_toUltragraph.mp hns)
        (satisfiesRFUM_of_isRowFinite hlf.isRowFinite) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat E
  let h : E ↪ ℕ+ := ⟨fun e ↦ ⟨f e + 1, Nat.succ_pos _⟩,
    fun _ _ heq ↦ hf (Nat.succ.inj (Subtype.ext_iff.mp heq))⟩
  have hext := G.toUltragraph.exists_bijective_ultrapath (G.hasNoSinks_iff_toUltragraph.mp hns)
  let p := Classical.choose hext
  have hp : ∀ q : G.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p :=
    fun q _ ↦ (Classical.choose_spec hext).2 q
  rw [UltragraphShift.metricEntropy_eq_metricEntropyWith G.toUltragraph p hp]
  have heq_gur := ultragraphMetricEntropy_eq_gurevich_of_isLocallyFinite hns hlf h p hp
  have heq_top := (gurevichMetricEntropy_eq_iSup_subgraph hns hlf.isRowFinite h).1
  rw [ultragraphMetricEntropy_def] at heq_gur
  rw [UltragraphShift.topologicalEntropy_def, UltragraphShift.metricEntropyWith_def,
    ← shiftDeaconuRenaultMap_def G hns hlf.isRowFinite]
  exact heq_top.trans heq_gur.symm

/-- Locally finite entropy coincidence expressed with an explicit edge numbering `h : E ↪ ℕ+` and
simple-covering enumeration `p`: topological entropy, ultragraph metric entropy, Bowen–Gurevich
metric entropy, and the finite-subgraph supremum all agree. -/
theorem andorinha_metricEntropyWith_eq_of_isLocallyFinite {V E : Type*} {G : DirectedGraph V E}
    (hns : G.HasNoSinks) (hlf : G.IsLocallyFinite) (h : E ↪ ℕ+)
    (p : ℕ → G.toUltragraph.Ultrapath)
    (hp : ∀ q : G.toUltragraph.Ultrapath, q.IsSimple → q ∈ Set.range p) :
    UltragraphShift.topologicalEntropy G.toUltragraph (G.hasNoSinks_iff_toUltragraph.mp hns)
          (satisfiesRFUM_of_isRowFinite hlf.isRowFinite) =
        ultragraphMetricEntropy G hns hlf.isRowFinite p hp ∧
      ultragraphMetricEntropy G hns hlf.isRowFinite p hp =
        gurevichMetricEntropy G hns hlf.isRowFinite h ∧
      gurevichMetricEntropy G hns hlf.isRowFinite h =
        ⨆ (H : G.Subgraph) (hH : H.IsFinite), Subgraph.subgraphTopologicalEntropy H hH := by
  have hgur := gurevichMetricEntropy_eq_iSup_subgraph hns hlf.isRowFinite h
  have hu := ultragraphMetricEntropy_eq_gurevich_of_isLocallyFinite hns hlf h p hp
  rw [UltragraphShift.topologicalEntropy_def, ← shiftDeaconuRenaultMap_def G hns hlf.isRowFinite]
  exact ⟨hgur.1.trans hu.symm, hu, hgur.2⟩

end Andorinha

end GraphShift

end Papers.arxiv_2301_09238
