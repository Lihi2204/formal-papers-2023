module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slava Naprienko, "Free fermionic Schur
   functions", arXiv:2301.12110, https://arxiv.org/abs/2301.12110, DOI:
   https://doi.org/10.1016/j.aim.2023.109413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12110.OperatorCauchy
public import Papers.arxiv_2301_12110.SchurProperties
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cauchy Identities, Hook Generating Series, and Complete/Elementary Series

This module formalizes Section 4.1 (the analytic convergence remark, lines 1427–1438) and
Section 5.3 (`lem:skewcauchy`, Corollary L1928–1936, `thm:cauchy`, `lem:genseriesforhooks`,
`ex:p0q0`, and `lem:genseriesforhande`) from Slava Naprienko, *Free fermionic Schur functions*
(`arXiv:2301.12110`).

## Main declarations

- `tendsto_shiftedPow_ratio_of_le_one_sub`, `tendsto_shiftedPow_ratio_of_infinite`: analytic
  convergence remark (Section 4.1, lines 1427–1438).
- `skew_cauchy_box`, `skew_cauchy_tsum`: **Proposition `lem:skewcauchy`** (Skew Cauchy Identity).
- `skew_cauchy_bot_left`, `skew_cauchy_bot_right`: **Corollary** (lines 1928–1936).
- `berele_regev_cauchy_box`, `berele_regev_cauchy_tsum`: **Theorem `thm:cauchy`**
  (Berele–Regev Cauchy Identity).
- `hook`, `infOpAHat_hook_bot`, `infOpA_bot_hook`: hook Young diagrams $(p \mid q)$ and exact
  single-variable evaluations.
- `hook_genseries_ffSchur`, `hook_genseries_dualFFSchur`: **Corollary `lem:genseriesforhooks`**.
- `example_single_box_eq`, `example_single_box_formula`: **Example `ex:p0q0`**.
- `ffComplete`, `ffElem`, `dualFFComplete`, `dualFFElem`, `genseries_ffComplete`,
  `genseries_ffElem`, `genseries_dualFFComplete`, `genseries_dualFFElem`:
  **Corollary `lem:genseriesforhande`**.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-! ### Section 4.1 Remark (lines 1427–1438): Analytic convergence criterion -/

section AnalyticRemark

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma norm_shiftedPow_ratio_eq_prod (a b : ℤ → 𝕜) (x z : 𝕜) (m : ℕ) :
    ‖(shiftedPowNat x a (m + 1) / dualShiftedPowNat x b (m + 1)) *
        (shiftedPowNat z b (m + 1) / dualShiftedPowNat z a (m + 1))‖ =
      ∏ j ∈ Finset.range (m + 1),
        ‖((x - a ((j : ℤ) + 1)) / (1 - b ((j : ℤ) + 1) * x)) *
          ((z - b ((j : ℤ) + 1)) / (1 - a ((j : ℤ) + 1) * z))‖ := by
  rw [shiftedPowNat_def, dualShiftedPowNat_def, shiftedPowNat_def, dualShiftedPowNat_def,
    ← Finset.prod_div_distrib, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib, norm_prod]

/-- **Section 4.1 Remark** (uniform version, lines 1427–1438): if every factor satisfies
`‖((x - a_{j+1}) / (1 - b_{j+1} x)) * ((z - b_{j+1}) / (1 - a_{j+1} z))‖ ≤ 1 - ε` with `0 < ε`,
then the product of shifted-power ratios converges to `0` as `m → ∞`. -/
theorem tendsto_shiftedPow_ratio_of_le_one_sub (a b : ℤ → 𝕜) (x z : 𝕜) {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ j : ℕ,
      ‖((x - a ((j : ℤ) + 1)) / (1 - b ((j : ℤ) + 1) * x)) *
        ((z - b ((j : ℤ) + 1)) / (1 - a ((j : ℤ) + 1) * z))‖ ≤ 1 - ε) :
    Filter.Tendsto
      (fun m : ℕ ↦ ‖(shiftedPowNat x a (m + 1) / dualShiftedPowNat x b (m + 1)) *
        (shiftedPowNat z b (m + 1) / dualShiftedPowNat z a (m + 1))‖)
      Filter.atTop (nhds 0) := by
  have h01 : 0 ≤ 1 - ε := le_trans (norm_nonneg _) (hbound 0)
  have hlt1 : 1 - ε < 1 := by linarith
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 - ε) ^ (m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h01 hlt1).comp (Filter.tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hpow
  rw [norm_shiftedPow_ratio_eq_prod]
  calc
    ∏ j ∈ Finset.range (m + 1),
        ‖((x - a ((j : ℤ) + 1)) / (1 - b ((j : ℤ) + 1) * x)) *
          ((z - b ((j : ℤ) + 1)) / (1 - a ((j : ℤ) + 1) * z))‖
      ≤ ∏ _j ∈ Finset.range (m + 1), (1 - ε) :=
        prod_le_prod_of_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hbound j
    _ = (1 - ε) ^ (m + 1) := by rw [Finset.prod_const, Finset.card_range]

/-- **Section 4.1 Remark** (infinitely-many-factors version, lines 1427–1438): if every factor has
norm `≤ 1` and infinitely many factors have norm `≤ 1 - ε` with `0 < ε`, then the product of
shifted-power ratios converges to `0` as `m → ∞`. -/
theorem tendsto_shiftedPow_ratio_of_infinite (a b : ℤ → 𝕜) (x z : 𝕜) {ε : ℝ} (hε : 0 < ε)
    (hle1 : ∀ j : ℕ,
      ‖((x - a ((j : ℤ) + 1)) / (1 - b ((j : ℤ) + 1) * x)) *
        ((z - b ((j : ℤ) + 1)) / (1 - a ((j : ℤ) + 1) * z))‖ ≤ 1)
    (hinf : {j : ℕ |
      ‖((x - a ((j : ℤ) + 1)) / (1 - b ((j : ℤ) + 1) * x)) *
        ((z - b ((j : ℤ) + 1)) / (1 - a ((j : ℤ) + 1) * z))‖ ≤ 1 - ε}.Infinite) :
    Filter.Tendsto
      (fun m : ℕ ↦ ‖(shiftedPowNat x a (m + 1) / dualShiftedPowNat x b (m + 1)) *
        (shiftedPowNat z b (m + 1) / dualShiftedPowNat z a (m + 1))‖)
      Filter.atTop (nhds 0) := by
  classical
  let f : ℕ → ℝ := fun j ↦
    ‖((x - a ((j : ℤ) + 1)) / (1 - b ((j : ℤ) + 1) * x)) *
      ((z - b ((j : ℤ) + 1)) / (1 - a ((j : ℤ) + 1) * z))‖
  obtain ⟨j₀, hj₀⟩ := hinf.nonempty
  have h01 : 0 ≤ 1 - ε := le_trans (norm_nonneg _) hj₀
  have hlt1 : 1 - ε < 1 := by linarith
  let c : ℕ → ℕ := fun m ↦ ((Finset.range (m + 1)).filter (fun j ↦ f j ≤ 1 - ε)).card
  have hc : Filter.Tendsto c Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro K
    obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq K
    refine ⟨F.sup id, fun m hm ↦ ?_⟩
    rw [← hFcard]
    refine Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ?_, hFsub hj⟩
    have := Finset.le_sup (f := id) hj
    dsimp only [id] at this; omega
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 - ε) ^ c m) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h01 hlt1).comp hc
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hpow
  rw [norm_shiftedPow_ratio_eq_prod]
  change ∏ j ∈ Finset.range (m + 1), f j ≤ (1 - ε) ^ c m
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (m + 1)) (fun j ↦ f j ≤ 1 - ε)]
  have h1 : (∏ j ∈ (Finset.range (m + 1)).filter (fun j ↦ f j ≤ 1 - ε), f j) ≤ (1 - ε) ^ c m := by
    calc
      (∏ j ∈ (Finset.range (m + 1)).filter (fun j ↦ f j ≤ 1 - ε), f j)
        ≤ ∏ _j ∈ (Finset.range (m + 1)).filter (fun j ↦ f j ≤ 1 - ε), (1 - ε) :=
          prod_le_prod_of_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _) fun j hj ↦
            (Finset.mem_filter.mp hj).2
      _ = (1 - ε) ^ c m := by rw [Finset.prod_const]
  have h2 : (∏ j ∈ (Finset.range (m + 1)).filter (fun j ↦ ¬ f j ≤ 1 - ε), f j) ≤ 1 := by
    calc
      (∏ j ∈ (Finset.range (m + 1)).filter (fun j ↦ ¬ f j ≤ 1 - ε), f j)
        ≤ ∏ _j ∈ (Finset.range (m + 1)).filter (fun j ↦ ¬ f j ≤ 1 - ε), (1 : ℝ) :=
          prod_le_prod_of_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hle1 j
      _ = 1 := Finset.prod_const_one
  have h2_nn : 0 ≤ ∏ j ∈ (Finset.range (m + 1)).filter (fun j ↦ ¬ f j ≤ 1 - ε), f j :=
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  calc
    (∏ j ∈ (Finset.range (m + 1)).filter (fun j ↦ f j ≤ 1 - ε), f j) *
        (∏ j ∈ (Finset.range (m + 1)).filter (fun j ↦ ¬ f j ≤ 1 - ε), f j)
      ≤ (1 - ε) ^ c m * 1 := mul_le_mul h1 h2 h2_nn (pow_nonneg h01 _)
    _ = (1 - ε) ^ c m := mul_one _

end AnalyticRemark

/-! ### Section 5.3: Skew Cauchy Identity, Corollaries, and Berele–Regev Cauchy Identity -/

section SkewAndBereleRegevCauchy

variable {K : Type*} [Field K]

/-- **Proposition `lem:skewcauchy`** (Section 5.3, lines 1906–1922; finite-box form):
$\sum_{\lambda} s_{\lambda/\mu;a,b}(x/y)\widehat{s}_{\lambda/\nu;a,b}(z/w) =
\prod_{i,j} \frac{1+y_i z_j}{1-x_i z_j}\frac{1+x_i w_j}{1-y_i w_j}
\sum_{\rho \subseteq \mu \cap \nu} \widehat{s}_{\mu/\rho;a,b}(z/w) s_{\nu/\rho;a,b}(x/y)$. -/
theorem skew_cauchy_box (a b : ℤ → K) {n m : ℕ} (x y : Fin n → K) (z w : Fin m → K)
    {N M : ℕ} {μ ν : YoungDiagram} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hL : (μ.colLen 0 < N ∧ ∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.colLen 0 ≤ N ∧ ν.colLen 0 < N ∧
        ∀ j : Fin m, w j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hR : (μ.rowLen 0 < M ∧ ∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.rowLen 0 ≤ M ∧ ν.rowLen 0 < M ∧
        ∀ j : Fin m, z j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hxz : ∀ i : Fin n, ∀ j : Fin m, 1 - x i * z j ≠ 0)
    (hyw : ∀ i : Fin n, ∀ j : Fin m, 1 - y i * w j ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ N + n + m, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ M + n + m, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (hw : ∀ j : Fin m, ∀ k ≤ N + n + m, 1 + a (-(k : ℤ)) * w j ≠ 0)
    (hz : ∀ j : Fin m, ∀ k ≤ M + n + m, 1 - a ((k : ℤ) + 1) * z j ≠ 0) :
    (∑ lam ∈ boxDiagrams (N + max n m) (M + max n m),
        ffSchur a b x y μ lam * dualFFSchur a b z w ν lam) =
      (∏ i : Fin n, ∏ j : Fin m,
        ((1 + y i * z j) / (1 - x i * z j)) * ((1 + x i * w j) / (1 - y i * w j))) *
        ∑ ρ ∈ (μ ⊓ ν).subdiagrams,
          dualFFSchur a b z w ρ μ * ffSchur a b x y ρ ν := by
  simpa only [cauchyFactor_def] using
    operator_cauchy_iterated_box a b x y z w hN hM hL hR hxz hyw hy hx hw hz

/-- **Proposition `lem:skewcauchy`** (Section 5.3, lines 1906–1922; unconditional `tsum` form). -/
theorem skew_cauchy_tsum [TopologicalSpace K] (a b : ℤ → K) {n m : ℕ}
    (x y : Fin n → K) (z w : Fin m → K) {N M : ℕ} {μ ν : YoungDiagram} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hL : (μ.colLen 0 < N ∧ ∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.colLen 0 ≤ N ∧ ν.colLen 0 < N ∧
        ∀ j : Fin m, w j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hR : (μ.rowLen 0 < M ∧ ∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.rowLen 0 ≤ M ∧ ν.rowLen 0 < M ∧
        ∀ j : Fin m, z j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hxz : ∀ i : Fin n, ∀ j : Fin m, 1 - x i * z j ≠ 0)
    (hyw : ∀ i : Fin n, ∀ j : Fin m, 1 - y i * w j ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ N + n + m, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ M + n + m, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (hw : ∀ j : Fin m, ∀ k ≤ N + n + m, 1 + a (-(k : ℤ)) * w j ≠ 0)
    (hz : ∀ j : Fin m, ∀ k ≤ M + n + m, 1 - a ((k : ℤ) + 1) * z j ≠ 0) :
    (∑' lam : YoungDiagram, ffSchur a b x y μ lam * dualFFSchur a b z w ν lam) =
      (∏ i : Fin n, ∏ j : Fin m,
        ((1 + y i * z j) / (1 - x i * z j)) * ((1 + x i * w j) / (1 - y i * w j))) *
        ∑ ρ ∈ (μ ⊓ ν).subdiagrams,
          dualFFSchur a b z w ρ μ * ffSchur a b x y ρ ν := by
  simpa only [cauchyFactor_def] using
    operator_cauchy_iterated_tsum a b x y z w hN hM hL hR hxz hyw hy hx hw hz

/-- **Section 5.3 Corollary (first identity, line 1930)**: specialization `μ = ⊥` of the Skew
Cauchy Identity. -/
theorem skew_cauchy_bot_left [TopologicalSpace K] (a b : ℤ → K) {n m : ℕ}
    (x y : Fin n → K) (z w : Fin m → K) {N M : ℕ} {ν : YoungDiagram} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hL : (∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨
      (ν.colLen 0 < N ∧ ∀ j : Fin m, w j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hR : (∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨
      (ν.rowLen 0 < M ∧ ∀ j : Fin m, z j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hxz : ∀ i : Fin n, ∀ j : Fin m, 1 - x i * z j ≠ 0)
    (hyw : ∀ i : Fin n, ∀ j : Fin m, 1 - y i * w j ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ N + n + m, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ M + n + m, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (hw : ∀ j : Fin m, ∀ k ≤ N + n + m, 1 + a (-(k : ℤ)) * w j ≠ 0)
    (hz : ∀ j : Fin m, ∀ k ≤ M + n + m, 1 - a ((k : ℤ) + 1) * z j ≠ 0) :
    (∏ i : Fin n, ∏ j : Fin m,
        ((1 + y i * z j) / (1 - x i * z j)) * ((1 + x i * w j) / (1 - y i * w j))) *
        ffSchur a b x y ⊥ ν =
      ∑' lam : YoungDiagram, ffSchur a b x y ⊥ lam * dualFFSchur a b z w ν lam := by
  have h := skew_cauchy_tsum a b x y z w (μ := ⊥) (ν := ν) hN hM
    (hL.imp (fun h ↦ ⟨by simp; omega, h⟩) fun ⟨h1, h2⟩ ↦ ⟨by simp, h1, h2⟩)
    (hR.imp (fun h ↦ ⟨by simp; omega, h⟩) fun ⟨h1, h2⟩ ↦ ⟨by simp, h1, h2⟩)
    hxz hyw hy hx hw hz
  rw [bot_inf_eq, show (⊥ : YoungDiagram).subdiagrams = {⊥} by ext ρ; simp, Finset.sum_singleton,
    dualFFSchur_bot_bot a b z w (fun j ↦ by simpa using hw j 0 (Nat.zero_le _))
      (fun j ↦ by simpa using hz j 0 (Nat.zero_le _)), one_mul] at h
  exact h.symm

/-- **Section 5.3 Corollary (second identity, line 1931)**: specialization `ν = ⊥` of the Skew
Cauchy Identity. -/
theorem skew_cauchy_bot_right [TopologicalSpace K] (a b : ℤ → K) {n m : ℕ}
    (x y : Fin n → K) (z w : Fin m → K) {N M : ℕ} {μ : YoungDiagram} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hL : (μ.colLen 0 < N ∧ ∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.colLen 0 ≤ N ∧ ∀ j : Fin m, w j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hR : (μ.rowLen 0 < M ∧ ∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨
      (μ.rowLen 0 ≤ M ∧ ∀ j : Fin m, z j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hxz : ∀ i : Fin n, ∀ j : Fin m, 1 - x i * z j ≠ 0)
    (hyw : ∀ i : Fin n, ∀ j : Fin m, 1 - y i * w j ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ N + n + m, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ M + n + m, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (hw : ∀ j : Fin m, ∀ k ≤ N + n + m, 1 + a (-(k : ℤ)) * w j ≠ 0)
    (hz : ∀ j : Fin m, ∀ k ≤ M + n + m, 1 - a ((k : ℤ) + 1) * z j ≠ 0) :
    (∏ i : Fin n, ∏ j : Fin m,
        ((1 + y i * z j) / (1 - x i * z j)) * ((1 + x i * w j) / (1 - y i * w j))) *
        dualFFSchur a b z w ⊥ μ =
      ∑' lam : YoungDiagram, dualFFSchur a b z w ⊥ lam * ffSchur a b x y μ lam := by
  have h := skew_cauchy_tsum a b x y z w (μ := μ) (ν := ⊥) hN hM
    (hL.imp id fun ⟨h1, h2⟩ ↦ ⟨h1, by simp; omega, h2⟩)
    (hR.imp id fun ⟨h1, h2⟩ ↦ ⟨h1, by simp; omega, h2⟩)
    hxz hyw hy hx hw hz
  rw [inf_bot_eq, show (⊥ : YoungDiagram).subdiagrams = {⊥} by ext ρ; simp, Finset.sum_singleton,
    ffSchur_bot_bot a b x y (fun i ↦ by simpa using hy i 0 (Nat.zero_le _))
      (fun i ↦ by simpa using hx i 0 (Nat.zero_le _)), mul_one] at h
  simpa only [mul_comm] using h.symm

/-- **Theorem `thm:cauchy`** (Section 5.3, lines 1940–1948; finite-box form): Berele–Regev
Cauchy Identity. -/
theorem berele_regev_cauchy_box (a b : ℤ → K) {n m : ℕ} (x y : Fin n → K) (z w : Fin m → K)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hL : (∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨
      (∀ j : Fin m, w j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hR : (∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨
      (∀ j : Fin m, z j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hxz : ∀ i : Fin n, ∀ j : Fin m, 1 - x i * z j ≠ 0)
    (hyw : ∀ i : Fin n, ∀ j : Fin m, 1 - y i * w j ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ N + n + m, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ M + n + m, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (hw : ∀ j : Fin m, ∀ k ≤ N + n + m, 1 + a (-(k : ℤ)) * w j ≠ 0)
    (hz : ∀ j : Fin m, ∀ k ≤ M + n + m, 1 - a ((k : ℤ) + 1) * z j ≠ 0) :
    (∑ lam ∈ boxDiagrams (N + max n m) (M + max n m),
        ffSchur a b x y ⊥ lam * dualFFSchur a b z w ⊥ lam) =
      ∏ i : Fin n, ∏ j : Fin m,
        ((1 + y i * z j) / (1 - x i * z j)) * ((1 + x i * w j) / (1 - y i * w j)) := by
  have h := skew_cauchy_box a b x y z w (μ := ⊥) (ν := ⊥) hN hM
    (hL.imp (fun h ↦ ⟨by simp; omega, h⟩) fun h ↦ ⟨by simp, by simp; omega, h⟩)
    (hR.imp (fun h ↦ ⟨by simp; omega, h⟩) fun h ↦ ⟨by simp, by simp; omega, h⟩)
    hxz hyw hy hx hw hz
  rw [bot_inf_eq, show (⊥ : YoungDiagram).subdiagrams = {⊥} by ext ρ; simp, Finset.sum_singleton,
    dualFFSchur_bot_bot a b z w (fun j ↦ by simpa using hw j 0 (Nat.zero_le _))
      (fun j ↦ by simpa using hz j 0 (Nat.zero_le _)),
    ffSchur_bot_bot a b x y (fun i ↦ by simpa using hy i 0 (Nat.zero_le _))
      (fun i ↦ by simpa using hx i 0 (Nat.zero_le _)), mul_one, mul_one] at h
  exact h

/-- **Theorem `thm:cauchy`** (Section 5.3, lines 1940–1948; unconditional `tsum` form):
Berele–Regev Cauchy Identity. -/
theorem berele_regev_cauchy_tsum [TopologicalSpace K] (a b : ℤ → K) {n m : ℕ}
    (x y : Fin n → K) (z w : Fin m → K) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hL : (∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨
      (∀ j : Fin m, w j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hR : (∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨
      (∀ j : Fin m, z j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ)))
    (hxz : ∀ i : Fin n, ∀ j : Fin m, 1 - x i * z j ≠ 0)
    (hyw : ∀ i : Fin n, ∀ j : Fin m, 1 - y i * w j ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ N + n + m, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ M + n + m, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (hw : ∀ j : Fin m, ∀ k ≤ N + n + m, 1 + a (-(k : ℤ)) * w j ≠ 0)
    (hz : ∀ j : Fin m, ∀ k ≤ M + n + m, 1 - a ((k : ℤ) + 1) * z j ≠ 0) :
    (∑' lam : YoungDiagram, ffSchur a b x y ⊥ lam * dualFFSchur a b z w ⊥ lam) =
      ∏ i : Fin n, ∏ j : Fin m,
        ((1 + y i * z j) / (1 - x i * z j)) * ((1 + x i * w j) / (1 - y i * w j)) := by
  rw [tsum_eq_sum (s := boxDiagrams (N + max n m) (M + max n m)) fun lam hnot ↦
    ffSchur_mul_dualFFSchur_eq_zero_of_notMem_box a b x y z w hnot
      (hL.imp (fun h ↦ ⟨by simp; omega, h⟩) fun h ↦ ⟨by simp; omega, h⟩)
      (hR.imp (fun h ↦ ⟨by simp; omega, h⟩) fun h ↦ ⟨by simp; omega, h⟩)]
  exact berele_regev_cauchy_box a b x y z w hN hM hL hR hxz hyw hy hx hw hz

end SkewAndBereleRegevCauchy

/-! ### Hook Young diagrams, single-variable evaluations, and `lem:genseriesforhooks` -/

section HookGeneratingSeries

private lemma hook_rowLens_sortedGE (p q : ℕ) : ((p + 1) :: List.replicate q 1).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_cons]
  refine ⟨fun x hx ↦ ?_, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
  rw [List.mem_replicate] at hx; omega

/-- The hook Young diagram $(p \mid q)$ with first row of length $p + 1$ followed by $q$ rows of
length $1$. -/
def hook (p q : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens ((p + 1) :: List.replicate q 1) (hook_rowLens_sortedGE p q)

@[simp]
theorem mem_hook_iff {p q : ℕ} {c : ℕ × ℕ} :
    c ∈ hook p q ↔ (c.1 = 0 ∧ c.2 ≤ p) ∨ (c.1 ≤ q ∧ c.2 = 0) := by
  rcases c with ⟨i, j⟩
  simp only [hook, YoungDiagram.mem_ofRowLens]
  cases i with
  | zero =>
    simp only [List.length_cons, Nat.zero_lt_succ, List.getElem_cons_zero, exists_true_left,
      Nat.zero_le, true_and]
    omega
  | succ i =>
    simp only [List.length_cons, List.length_replicate, List.getElem_cons_succ,
      Nat.add_lt_add_iff_right, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, false_or]
    constructor
    · rintro ⟨hi, hj⟩
      rw [List.getElem_replicate] at hj
      omega
    · rintro ⟨hi, rfl⟩
      exact ⟨by omega, by rw [List.getElem_replicate]; omega⟩

@[simp]
theorem hook_rowLen (p q i : ℕ) :
    (hook p q).rowLen i = if i = 0 then p + 1 else if i ≤ q then 1 else 0 := by
  apply le_antisymm
  · by_contra hgt
    have hm : (i, if i = 0 then p + 1 else if i ≤ q then 1 else 0) ∈ hook p q :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hgt)
    simp only [mem_hook_iff] at hm
    split_ifs at hm <;> (rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
  · by_contra hlt
    have hm : (i, (hook p q).rowLen i) ∈ hook p q := by
      simp only [mem_hook_iff]
      split_ifs at hlt with h0 hq
      · exact Or.inl ⟨h0, by omega⟩
      · exact Or.inr ⟨hq, by omega⟩
      · omega
    exact Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hm)

theorem hook_rowLen_zero (p q : ℕ) : (hook p q).rowLen 0 = p + 1 := by simp

@[simp]
theorem hook_colLen_zero (p q : ℕ) : (hook p q).colLen 0 = q + 1 := by
  apply le_antisymm
  · by_contra hgt
    have hm : (q + 1, 0) ∈ hook p q :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hgt)
    simp only [mem_hook_iff] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · by_contra hlt
    have hm : ((hook p q).colLen 0, 0) ∈ hook p q := by
      simp only [mem_hook_iff]
      exact Or.inr ⟨by omega, trivial⟩
    exact Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hm)

@[simp]
theorem hook_transpose (p q : ℕ) : (hook p q).transpose = hook q p := by
  ext ⟨i, j⟩
  change (i, j) ∈ (hook p q).transpose ↔ (i, j) ∈ hook q p
  rw [YoungDiagram.mem_transpose, mem_hook_iff, mem_hook_iff]
  tauto

theorem hook_ne_bot (p q : ℕ) : hook p q ≠ ⊥ := fun h ↦ by
  have : (0, 0) ∈ (⊥ : YoungDiagram) := h ▸ mem_hook_iff.mpr (Or.inl ⟨rfl, Nat.zero_le p⟩)
  exact YoungDiagram.notMem_bot _ this

theorem hook_injective : Function.Injective (fun pq : ℕ × ℕ ↦ hook pq.1 pq.2) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
  have hr := congrArg (fun d : YoungDiagram ↦ d.rowLen 0) heq
  have hc := congrArg (fun d : YoungDiagram ↦ d.colLen 0) heq
  simp only [hook_rowLen_zero, hook_colLen_zero] at hr hc
  exact Prod.ext (by omega) (by omega)

/-- A Young diagram has no $2 \times 2$ block iff it is either empty or a hook $(p \mid q)$. -/
theorem hasNoTwoByTwo_bot_iff {lam : YoungDiagram} :
    HasNoTwoByTwo ⊥ lam ↔ lam = ⊥ ∨ ∃ p q : ℕ, lam = hook p q := by
  rw [hasNoTwoByTwo_iff_injOn_cellContent]
  constructor
  · intro hinj
    have h11 : (1, 1) ∉ lam := fun hm ↦ by
      have h00 : (0, 0) ∈ skewCells ⊥ lam :=
        mem_skewCells_iff.mpr ⟨lam.up_left_mem (Nat.zero_le 1) (Nat.zero_le 1) hm,
          YoungDiagram.notMem_bot _⟩
      have h11' : (1, 1) ∈ skewCells ⊥ lam :=
        mem_skewCells_iff.mpr ⟨hm, YoungDiagram.notMem_bot _⟩
      have heq := hinj h00 h11' (by simp [cellContent_apply])
      exact absurd (congrArg Prod.fst heq) (by decide)
    by_cases h0 : lam = ⊥
    · exact Or.inl h0
    · right
      have h00 : (0, 0) ∈ lam := by
        by_contra hnot
        apply h0; ext ⟨i, j⟩
        exact ⟨fun hm ↦ absurd (lam.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hm) hnot,
          fun hm ↦ absurd hm (YoungDiagram.notMem_bot _)⟩
      have hr : 0 < lam.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp h00
      have hc : 0 < lam.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h00
      refine ⟨lam.rowLen 0 - 1, lam.colLen 0 - 1, ?_⟩
      ext ⟨i, j⟩
      change (i, j) ∈ lam ↔ (i, j) ∈ hook (lam.rowLen 0 - 1) (lam.colLen 0 - 1)
      rw [mem_hook_iff]
      constructor
      · intro hm
        cases i with
        | zero => exact Or.inl ⟨rfl, by have := YoungDiagram.mem_iff_lt_rowLen.mp hm; omega⟩
        | succ i =>
          cases j with
          | zero => exact Or.inr ⟨by have := YoungDiagram.mem_iff_lt_colLen.mp hm; omega, rfl⟩
          | succ j =>
            exact absurd (lam.up_left_mem (Nat.succ_le_succ (Nat.zero_le i))
              (Nat.succ_le_succ (Nat.zero_le j)) hm) h11
      · rintro (⟨rfl, hj⟩ | ⟨hi, rfl⟩)
        · exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        · exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  · rintro (rfl | ⟨p, q, rfl⟩) ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
    · simp only [Finset.mem_coe, mem_skewCells_iff, YoungDiagram.notMem_bot] at h1
      exact h1.1.elim
    · simp only [Finset.mem_coe, mem_skewCells_iff, YoungDiagram.notMem_bot, mem_hook_iff,
        cellContent_apply] at h1 h2 heq
      rcases h1.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> rcases h2.1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
        exact Prod.ext (by omega) (by omega)

private lemma mem_alphaSet_zero_hook_iff (p q : ℕ) (r : ℤ) :
    r ∈ alphaSet 0 (hook p q) ↔ (r ≤ 0 ∧ r ≠ -(q : ℤ)) ∨ r = (p : ℤ) + 1 := by
  rw [mem_alphaSet_iff]
  constructor
  · rintro ⟨i, rfl⟩
    rw [hook_rowLen]; split_ifs with h0 hq <;> omega
  · rintro (⟨hr0, hrq⟩ | rfl)
    · by_cases hlt : -(q : ℤ) < r
      · refine ⟨(1 - r).toNat, ?_⟩
        rw [hook_rowLen]; split_ifs <;> omega
      · refine ⟨(-r).toNat, ?_⟩
        rw [hook_rowLen]; split_ifs <;> omega
    · exact ⟨0, by simp⟩

private lemma image_cellContent_skewCells_bot_hook (p q : ℕ) :
    (skewCells ⊥ (hook p q)).image cellContent = Finset.Icc (-(q : ℤ)) (p : ℤ) := by
  ext r; simp only [Finset.mem_image, mem_skewCells_iff, YoungDiagram.notMem_bot,
    mem_hook_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨⟨rfl, hj⟩ | ⟨hi, rfl⟩, _⟩, rfl⟩ <;> (simp only [cellContent_apply]; omega)
  · rintro ⟨h1, h2⟩
    rcases le_or_gt 0 r with hr | hr
    · exact ⟨(0, r.toNat), ⟨Or.inl ⟨rfl, by omega⟩, not_false⟩,
        by simp only [cellContent_apply]; omega⟩
    · exact ⟨((-r).toNat, 0), ⟨Or.inr ⟨by omega, rfl⟩, not_false⟩,
        by simp only [cellContent_apply]; omega⟩

variable {K : Type*} [Field K]

/-- Explicit single-variable evaluation of $\widehat{\mathcal{A}}_{a,b}(z, w)$ on a hook
$(p \mid q)$ (`lem:genseriesforhooks`). -/
theorem infOpAHat_hook_bot (a b : ℤ → K) (z w : K) (p q : ℕ)
    (hw : 1 + a (-((q + 1 : ℕ) : ℤ)) * w ≠ 0) (hz : 1 - a ((p + 1 : ℕ) + 1 : ℤ) * z ≠ 0) :
    infOpAHat a b z w 0 (hook p q) ⊥ =
      (z + w) * (1 - a ((p : ℤ) + 1) * b ((p : ℤ) + 1)) *
        (shiftedPowNat z b p / dualShiftedPowNat z a (p + 1)) *
        (shiftedPowNat w (dualSeq b) q / dualShiftedPowNat w (dualSeq a) (q + 1)) := by
  classical
  have hno : HasNoTwoByTwo ⊥ (hook p q) := hasNoTwoByTwo_bot_iff.mpr (Or.inr ⟨p, q, rfl⟩)
  rw [infOpAHat_def, finNormOpAHat_def, dualOpA_eq_ite_forcedHoriz,
    ite_eq_left_iff.mpr fun h ↦ absurd ((isRowAdmissible_windowState_iff le_rfl le_rfl).mpr
      ⟨bot_le, hno⟩) h]
  have hn : windowNegBound 0 ⊥ (hook p q) = q + 2 := by
    simp only [windowNegBound_def, YoungDiagram.colLen_bot, hook_colLen_zero, Nat.zero_max,
      Int.natAbs_zero, add_zero]; omega
  have hm : windowPosBound 0 ⊥ (hook p q) = p + 2 := by
    simp only [windowPosBound_def, YoungDiagram.rowLen_bot, hook_rowLen_zero, Nat.zero_max,
      Int.natAbs_zero, add_zero]; omega
  set n := windowNegBound 0 ⊥ (hook p q); set m := windowPosBound 0 ⊥ (hook p q)
  let C := (skewCells ⊥ (hook p q)).image cellContent
  let f : ℤ → K := fun r ↦ dualVertexWeight z w (a r) (b r)
    (decide (r - 1 ∈ C)) (decide (r ∈ alphaSet 0 (hook p q)))
    (decide (r ∈ alphaSet 0 ⊥)) (decide (r ∈ C))
  have hnum : (∏ k : Fin (n + m), dualVertexWeight z w (windowSeq n m a k) (windowSeq n m b k)
      (forcedHoriz (windowState n m 0 ⊥) (windowState n m 0 (hook p q)) k.castSucc)
      (windowState n m 0 (hook p q) k) (windowState n m 0 ⊥ k)
      (forcedHoriz (windowState n m 0 ⊥) (windowState n m 0 (hook p q)) k.succ)) =
      ∏ r ∈ Finset.Icc (-(n : ℤ) + 1) m, f r := by
    rw [← prod_window_eq_prod_Icc n m f]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hfk := forcedHoriz_windowState_eq (n := n) (m := m) 0 le_rfl bot_le hno k
    rw [hfk.1, hfk.2.1, hfk.2.2.1, hfk.2.2.2]
    simp only [f, C, sub_zero, windowSeq_apply]
  rw [hnum, hn, hm]
  have hIcc_split : Finset.Icc (-((q + 2 : ℕ) : ℤ) + 1) (p + 2 : ℕ) =
      insert (-((q + 1 : ℕ) : ℤ))
        (insert ((p + 2 : ℕ) : ℤ)
          (insert (-(q : ℤ))
            (insert ((p : ℤ) + 1)
              (Finset.Icc (-(q : ℤ) + 1) 0 ∪ Finset.Icc 1 (p : ℤ))))) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hC_eq : C = Finset.Icc (-(q : ℤ)) (p : ℤ) := image_cellContent_skewCells_bot_hook p q
  rw [hIcc_split,
    Finset.prod_insert (by simp [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp [Finset.mem_union, Finset.mem_Icc]),
    Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega)]
  have hf_left : f (-((q + 1 : ℕ) : ℤ)) = 1 + a (-((q + 1 : ℕ) : ℤ)) * w := by
    simp only [f, hC_eq, Finset.mem_Icc, mem_alphaSet_zero_hook_iff, alphaSet_bot,
      Set.mem_ofPred_eq]
    rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true (by omega),
      decide_eq_false (by omega), dualVertexWeight_fttf]
  have hf_right : f ((p + 2 : ℕ) : ℤ) = 1 - a ((p + 1 : ℕ) + 1 : ℤ) * z := by
    simp only [f, hC_eq, Finset.mem_Icc, mem_alphaSet_zero_hook_iff, alphaSet_bot,
      Set.mem_ofPred_eq]
    rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
      decide_eq_false (by omega), dualVertexWeight_ffff,
      show ((p + 2 : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) + 1 by push_cast; ring]
  have hf_min : f (-(q : ℤ)) = z + w := by
    simp only [f, hC_eq, Finset.mem_Icc, mem_alphaSet_zero_hook_iff, alphaSet_bot,
      Set.mem_ofPred_eq]
    rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true (by omega),
      decide_eq_true (by omega), dualVertexWeight_fftt]
  have hf_max : f ((p : ℤ) + 1) = 1 - b ((p : ℤ) + 1) * a ((p : ℤ) + 1) := by
    simp only [f, hC_eq, Finset.mem_Icc, mem_alphaSet_zero_hook_iff, alphaSet_bot,
      Set.mem_ofPred_eq]
    rw [decide_eq_true (by omega), decide_eq_true (Or.inr trivial), decide_eq_false (by omega),
      decide_eq_false (by omega), dualVertexWeight_ttff]
  have hf_neg : (∏ r ∈ Finset.Icc (-(q : ℤ) + 1) 0, f r) = shiftedPowNat w (dualSeq b) q := by
    rw [shiftedPowNat_dualSeq]
    refine (Finset.prod_bij (fun (i : ℕ) _ ↦ -(i : ℤ))
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hi; omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun r hr ↦ ⟨(-r).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega),
        by rw [Finset.mem_Icc] at hr; omega⟩) fun i hi ↦ ?_).symm
    rw [Finset.mem_range] at hi
    simp only [f, hC_eq, Finset.mem_Icc, mem_alphaSet_zero_hook_iff, alphaSet_bot,
      Set.mem_ofPred_eq]
    rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_true (by omega),
      decide_eq_true (by omega), dualVertexWeight_tttt]
  have hf_pos : (∏ r ∈ Finset.Icc (1 : ℤ) (p : ℤ), f r) = shiftedPowNat z b p := by
    rw [shiftedPowNat_def]
    refine (Finset.prod_bij (fun (i : ℕ) _ ↦ (i : ℤ) + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun r hr ↦ ⟨(r - 1).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega),
        by rw [Finset.mem_Icc] at hr; omega⟩) fun i hi ↦ ?_).symm
    rw [Finset.mem_range] at hi
    simp only [f, hC_eq, Finset.mem_Icc, mem_alphaSet_zero_hook_iff, alphaSet_bot,
      Set.mem_ofPred_eq]
    rw [decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
      decide_eq_true (by omega), dualVertexWeight_tfft]
  rw [hf_left, hf_right, hf_min, hf_max, hf_neg, hf_pos,
    dualShiftedPowNat_succ w (dualSeq a) (q + 1), dualShiftedPowNat_succ z a (p + 1),
    dualSeq_apply, show -(((q + 1 : ℕ) : ℤ) + 1) + 1 = -((q + 1 : ℕ) : ℤ) by push_cast; ring,
    neg_mul, sub_neg_eq_add]
  have hc : (1 + a (-((q + 1 : ℕ) : ℤ)) * w) * (1 - a ((p + 1 : ℕ) + 1 : ℤ) * z) ≠ 0 :=
    mul_ne_zero hw hz
  calc
    (1 + a (-((q + 1 : ℕ) : ℤ)) * w) *
        ((1 - a ((p + 1 : ℕ) + 1 : ℤ) * z) *
          ((z + w) * ((1 - b ((p : ℤ) + 1) * a ((p : ℤ) + 1)) *
            (shiftedPowNat w (dualSeq b) q * shiftedPowNat z b p)))) /
        (dualShiftedPowNat w (dualSeq a) (q + 1) * (1 + a (-((q + 1 : ℕ) : ℤ)) * w) *
          (dualShiftedPowNat z a (p + 1) * (1 - a ((p + 1 : ℕ) + 1 : ℤ) * z)))
      = ((1 + a (-((q + 1 : ℕ) : ℤ)) * w) * (1 - a ((p + 1 : ℕ) + 1 : ℤ) * z)) *
          ((z + w) * (1 - a ((p : ℤ) + 1) * b ((p : ℤ) + 1)) *
            shiftedPowNat z b p * shiftedPowNat w (dualSeq b) q) /
        (((1 + a (-((q + 1 : ℕ) : ℤ)) * w) * (1 - a ((p + 1 : ℕ) + 1 : ℤ) * z)) *
          (dualShiftedPowNat z a (p + 1) * dualShiftedPowNat w (dualSeq a) (q + 1))) := by ring
    _ = ((z + w) * (1 - a ((p : ℤ) + 1) * b ((p : ℤ) + 1)) *
          shiftedPowNat z b p * shiftedPowNat w (dualSeq b) q) /
        (dualShiftedPowNat z a (p + 1) * dualShiftedPowNat w (dualSeq a) (q + 1)) :=
          mul_div_mul_left _ _ hc
    _ = (z + w) * (1 - a ((p : ℤ) + 1) * b ((p : ℤ) + 1)) *
          (shiftedPowNat z b p / dualShiftedPowNat z a (p + 1)) *
          (shiftedPowNat w (dualSeq b) q / dualShiftedPowNat w (dualSeq a) (q + 1)) := by ring

/-- Explicit single-variable evaluation of $\mathcal{A}_{a,b}(z, w)$ on a hook $(p \mid q)$
(dual of `infOpAHat_hook_bot`). -/
theorem infOpA_bot_hook (a b : ℤ → K) (z w : K) (p q : ℕ)
    (hw : 1 + b (-((q + 1 : ℕ) : ℤ)) * w ≠ 0) (hz : 1 - b ((p + 1 : ℕ) + 1 : ℤ) * z ≠ 0) :
    infOpA a b z w 0 ⊥ (hook p q) =
      (z + w) * (1 - dualSeq a ((q : ℤ) + 1) * dualSeq b ((q : ℤ) + 1)) *
        (shiftedPowNat z a p / dualShiftedPowNat z b (p + 1)) *
        (shiftedPowNat w (dualSeq a) q / dualShiftedPowNat w (dualSeq b) (q + 1)) := by
  rw [infOpA_duality, hook_transpose, show (⊥ : YoungDiagram).transpose = ⊥ by ext ⟨i, j⟩; simp]
  rw [infOpAHat_hook_bot (dualSeq b) (dualSeq a) w z q p
    (by simpa only [dualSeq_apply, neg_mul, sub_eq_add_neg, neg_neg,
          show -(-((p + 1 : ℕ) : ℤ)) + 1 = ((p + 1 : ℕ) + 1 : ℤ) by push_cast; ring] using hz)
    (by simpa only [dualSeq_apply, neg_mul, sub_neg_eq_add,
          show -(((q + 1 : ℕ) + 1 : ℤ)) + 1 = -((q + 1 : ℕ) : ℤ) by push_cast; ring] using hw),
    dualSeq_dualSeq, dualSeq_dualSeq]
  ring

private lemma shiftedPowNat_eq_zero_of_lt {x : K} {d : ℤ → K} {k p : ℕ}
    (hk : 1 ≤ k) (hkp : k ≤ p) (hx : x = d (k : ℤ)) : shiftedPowNat x d p = 0 := by
  rw [shiftedPowNat_def]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : k - 1 < p))
    (by rw [show (((k - 1 : ℕ) : ℤ) + 1) = (k : ℤ) by omega, hx, sub_self])

/-- **Corollary `lem:genseriesforhooks` (first identity, line 1954)**: generating series for the
hook free fermionic Schur functions $s_{(p \mid q); a,b}(x/y)$. -/
theorem hook_genseries_ffSchur [TopologicalSpace K] (a b : ℤ → K) {n : ℕ}
    (x y : Fin n → K) (z w : K) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hL : (∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨ w = dualSeq b N)
    (hR : (∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨ z = b M)
    (hxz : ∀ i : Fin n, 1 - x i * z ≠ 0) (hyw : ∀ i : Fin n, 1 - y i * w ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ N + n + 1, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ M + n + 1, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (hw : ∀ k ≤ N + n + 1, 1 + a (-(k : ℤ)) * w ≠ 0)
    (hz : ∀ k ≤ M + n + 1, 1 - a ((k : ℤ) + 1) * z ≠ 0) :
    1 + (z + w) * ∑' pq : ℕ × ℕ,
        ffSchur a b x y ⊥ (hook pq.1 pq.2) *
          (1 - a ((pq.1 : ℤ) + 1) * b ((pq.1 : ℤ) + 1)) *
          (shiftedPowNat z b pq.1 / dualShiftedPowNat z a (pq.1 + 1)) *
          (shiftedPowNat w (dualSeq b) pq.2 / dualShiftedPowNat w (dualSeq a) (pq.2 + 1)) =
      ∏ i : Fin n, ((1 + y i * z) / (1 - x i * z)) * ((1 + x i * w) / (1 - y i * w)) := by
  classical
  set N' := N + max n 1; set M' := M + max n 1
  have hcauchy := berele_regev_cauchy_box a b x y ![z] ![w] hN hM
    (hL.imp id fun hw' j ↦ by fin_cases j; simpa using hw')
    (hR.imp id fun hz' j ↦ by fin_cases j; simpa using hz')
    (fun i j ↦ by fin_cases j; exact hxz i) (fun i j ↦ by fin_cases j; exact hyw i)
    hy hx (fun j k hk ↦ by fin_cases j; exact hw k hk)
    (fun j k hk ↦ by fin_cases j; exact hz k hk)
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at hcauchy
  rw [← hcauchy]
  have htsum : (∑' pq : ℕ × ℕ,
      ffSchur a b x y ⊥ (hook pq.1 pq.2) *
        (1 - a ((pq.1 : ℤ) + 1) * b ((pq.1 : ℤ) + 1)) *
        (shiftedPowNat z b pq.1 / dualShiftedPowNat z a (pq.1 + 1)) *
        (shiftedPowNat w (dualSeq b) pq.2 / dualShiftedPowNat w (dualSeq a) (pq.2 + 1))) =
      ∑ pq ∈ Finset.range M' ×ˢ Finset.range N',
        ffSchur a b x y ⊥ (hook pq.1 pq.2) *
          (1 - a ((pq.1 : ℤ) + 1) * b ((pq.1 : ℤ) + 1)) *
          (shiftedPowNat z b pq.1 / dualShiftedPowNat z a (pq.1 + 1)) *
          (shiftedPowNat w (dualSeq b) pq.2 / dualShiftedPowNat w (dualSeq a) (pq.2 + 1)) := by
    refine tsum_eq_sum fun ⟨p, q⟩ hnot ↦ ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hp | hq
    · rcases hR with hxR | hzR
      · rw [ffSchur_eq_zero_of_ge_rowLen a b x y (M := M) (by simp; omega) hxR
          (by simp only [hook_rowLen_zero]; omega), zero_mul, zero_mul, zero_mul]
      · rw [shiftedPowNat_eq_zero_of_lt hM (by omega) hzR, zero_div, mul_zero, zero_mul]
    · rcases hL with hyL | hwL
      · rw [ffSchur_eq_zero_of_ge_colLen a b x y (N := N) (by simp; omega) hyL
          (by simp only [hook_colLen_zero]; omega), zero_mul, zero_mul, zero_mul]
      · rw [shiftedPowNat_eq_zero_of_lt hN (by omega) hwL, zero_div, mul_zero]
  rw [htsum, Finset.mul_sum]
  let S : Finset YoungDiagram := insert ⊥ ((Finset.range M' ×ˢ Finset.range N').image
    fun pq : ℕ × ℕ ↦ hook pq.1 pq.2)
  have hS_sub : S ⊆ boxDiagrams N' M' := fun lam hlam ↦ by
    rw [Finset.mem_insert, Finset.mem_image] at hlam
    rcases hlam with rfl | ⟨⟨p, q⟩, hpq, rfl⟩
    · simp
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      rw [mem_boxDiagrams_iff, hook_colLen_zero, hook_rowLen_zero]; omega
  have hbox_eq : (∑ lam ∈ boxDiagrams N' M',
      ffSchur a b x y ⊥ lam * dualFFSchur a b ![z] ![w] ⊥ lam) =
      ∑ lam ∈ S, ffSchur a b x y ⊥ lam * dualFFSchur a b ![z] ![w] ⊥ lam :=
    (Finset.sum_subset hS_sub fun lam hlam hnot ↦ by
      rw [dualFFSchur_one, ite_eq_left bot_le]; dsimp only [Matrix.cons_val_zero]
      by_cases hno : HasNoTwoByTwo ⊥ lam
      · rcases hasNoTwoByTwo_bot_iff.mp hno with rfl | ⟨p, q, rfl⟩
        · exact absurd (Finset.mem_insert_self _ _) hnot
        · rw [mem_boxDiagrams_iff, hook_colLen_zero, hook_rowLen_zero] at hlam
          exact absurd (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(p, q), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩, rfl⟩)) hnot
      · rw [infOpAHat_eq_zero_of_not_le_or_twoByTwo a b z w 0 fun h ↦ hno h.2, mul_zero]).symm
  rw [hbox_eq, Finset.sum_insert (by
    simp only [Finset.mem_image, not_exists, not_and]; intro pq _ h; exact hook_ne_bot _ _ h),
    ffSchur_bot_bot a b x y (fun i ↦ by simpa using hy i 0 (Nat.zero_le _))
      (fun i ↦ by simpa using hx i 0 (Nat.zero_le _)),
    dualFFSchur_bot_bot a b ![z] ![w] (fun j ↦ by fin_cases j; simpa using hw 0 (Nat.zero_le _))
      (fun j ↦ by fin_cases j; simpa using hz 0 (Nat.zero_le _)), mul_one,
    Finset.sum_image fun _ _ _ _ h ↦ hook_injective h]
  congr 1
  refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq ↦ ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
  rw [dualFFSchur_one, ite_eq_left bot_le]; dsimp only [Matrix.cons_val_zero]
  rw [infOpAHat_hook_bot a b z w p q (hw (q + 1) (by omega))
    (by simpa using hz (p + 1) (by omega))]
  ring

/-- **Corollary `lem:genseriesforhooks` (second identity, line 1955)**: generating series for the
dual hook free fermionic Schur functions $\widehat{s}_{(p \mid q); a,b}(x/y)$. -/
theorem hook_genseries_dualFFSchur [TopologicalSpace K] (a b : ℤ → K) {m : ℕ}
    (x y : Fin m → K) (z w : K) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hL : w = dualSeq a N ∨
      ∀ j : Fin m, y j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ))
    (hR : z = a M ∨ ∀ j : Fin m, x j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ))
    (hzx : ∀ j : Fin m, 1 - z * x j ≠ 0) (hwy : ∀ j : Fin m, 1 - w * y j ≠ 0)
    (hw : ∀ k ≤ N + 1 + m, 1 + b (-(k : ℤ)) * w ≠ 0)
    (hz : ∀ k ≤ M + 1 + m, 1 - b ((k : ℤ) + 1) * z ≠ 0)
    (hy : ∀ j : Fin m, ∀ k ≤ N + 1 + m, 1 + a (-(k : ℤ)) * y j ≠ 0)
    (hx : ∀ j : Fin m, ∀ k ≤ M + 1 + m, 1 - a ((k : ℤ) + 1) * x j ≠ 0) :
    1 + (z + w) * ∑' pq : ℕ × ℕ,
        dualFFSchur a b x y ⊥ (hook pq.1 pq.2) *
          (1 - dualSeq a ((pq.2 : ℤ) + 1) * dualSeq b ((pq.2 : ℤ) + 1)) *
          (shiftedPowNat z a pq.1 / dualShiftedPowNat z b (pq.1 + 1)) *
          (shiftedPowNat w (dualSeq a) pq.2 / dualShiftedPowNat w (dualSeq b) (pq.2 + 1)) =
      ∏ j : Fin m, ((1 + x j * w) / (1 - x j * z)) * ((1 + y j * z) / (1 - y j * w)) := by
  classical
  set N' := N + max 1 m; set M' := M + max 1 m
  have hcauchy := berele_regev_cauchy_box a b ![z] ![w] x y hN hM
    (hL.imp (fun hw' i ↦ by fin_cases i; simpa using hw') id)
    (hR.imp (fun hz' i ↦ by fin_cases i; simpa using hz') id)
    (fun i j ↦ by fin_cases i; exact hzx j) (fun i j ↦ by fin_cases i; exact hwy j)
    (fun i k hk ↦ by fin_cases i; exact hw k hk) (fun i k hk ↦ by fin_cases i; exact hz k hk)
    hy hx
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at hcauchy
  have hrhs : (∏ j : Fin m,
        ((1 + w * x j) / (1 - z * x j)) * ((1 + z * y j) / (1 - w * y j))) =
      ∏ j : Fin m, ((1 + x j * w) / (1 - x j * z)) * ((1 + y j * z) / (1 - y j * w)) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  rw [← hrhs, ← hcauchy]
  have htsum : (∑' pq : ℕ × ℕ,
      dualFFSchur a b x y ⊥ (hook pq.1 pq.2) *
        (1 - dualSeq a ((pq.2 : ℤ) + 1) * dualSeq b ((pq.2 : ℤ) + 1)) *
        (shiftedPowNat z a pq.1 / dualShiftedPowNat z b (pq.1 + 1)) *
        (shiftedPowNat w (dualSeq a) pq.2 / dualShiftedPowNat w (dualSeq b) (pq.2 + 1))) =
      ∑ pq ∈ Finset.range M' ×ˢ Finset.range N',
        dualFFSchur a b x y ⊥ (hook pq.1 pq.2) *
          (1 - dualSeq a ((pq.2 : ℤ) + 1) * dualSeq b ((pq.2 : ℤ) + 1)) *
          (shiftedPowNat z a pq.1 / dualShiftedPowNat z b (pq.1 + 1)) *
          (shiftedPowNat w (dualSeq a) pq.2 / dualShiftedPowNat w (dualSeq b) (pq.2 + 1)) := by
    refine tsum_eq_sum fun ⟨p, q⟩ hnot ↦ ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hp | hq
    · rcases hR with hzR | hxR
      · rw [shiftedPowNat_eq_zero_of_lt hM (by omega) hzR, zero_div, mul_zero, zero_mul]
      · rw [dualFFSchur_eq_zero_of_ge_rowLen a b x y (M := M) (by simp; omega) hxR
          (by simp only [hook_rowLen_zero]; omega), zero_mul, zero_mul, zero_mul]
    · rcases hL with hwL | hyL
      · rw [shiftedPowNat_eq_zero_of_lt hN (by omega) hwL, zero_div, mul_zero]
      · rw [dualFFSchur_eq_zero_of_ge_colLen a b x y (N := N) (by simp; omega) hyL
          (by simp only [hook_colLen_zero]; omega), zero_mul, zero_mul, zero_mul]
  rw [htsum, Finset.mul_sum]
  let S : Finset YoungDiagram := insert ⊥ ((Finset.range M' ×ˢ Finset.range N').image
    fun pq : ℕ × ℕ ↦ hook pq.1 pq.2)
  have hS_sub : S ⊆ boxDiagrams N' M' := fun lam hlam ↦ by
    rw [Finset.mem_insert, Finset.mem_image] at hlam
    rcases hlam with rfl | ⟨⟨p, q⟩, hpq, rfl⟩
    · simp
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
      rw [mem_boxDiagrams_iff, hook_colLen_zero, hook_rowLen_zero]; omega
  have hbox_eq : (∑ lam ∈ boxDiagrams N' M',
      ffSchur a b ![z] ![w] ⊥ lam * dualFFSchur a b x y ⊥ lam) =
      ∑ lam ∈ S, ffSchur a b ![z] ![w] ⊥ lam * dualFFSchur a b x y ⊥ lam :=
    (Finset.sum_subset hS_sub fun lam hlam hnot ↦ by
      rw [ffSchur_one, ite_eq_left bot_le]; dsimp only [Matrix.cons_val_zero]
      by_cases hno : HasNoTwoByTwo ⊥ lam
      · rcases hasNoTwoByTwo_bot_iff.mp hno with rfl | ⟨p, q, rfl⟩
        · exact absurd (Finset.mem_insert_self _ _) hnot
        · rw [mem_boxDiagrams_iff, hook_colLen_zero, hook_rowLen_zero] at hlam
          exact absurd (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(p, q), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩, rfl⟩)) hnot
      · rw [infOpA_eq_zero_of_not_le_or_twoByTwo a b z w 0 fun h ↦ hno h.2, zero_mul]).symm
  rw [hbox_eq, Finset.sum_insert (by
    simp only [Finset.mem_image, not_exists, not_and]; intro pq _ h; exact hook_ne_bot _ _ h),
    ffSchur_bot_bot a b ![z] ![w] (fun i ↦ by fin_cases i; simpa using hw 0 (Nat.zero_le _))
      (fun i ↦ by fin_cases i; simpa using hz 0 (Nat.zero_le _)),
    dualFFSchur_bot_bot a b x y (fun j ↦ by simpa using hy j 0 (Nat.zero_le _))
      (fun j ↦ by simpa using hx j 0 (Nat.zero_le _)), mul_one,
    Finset.sum_image fun _ _ _ _ h ↦ hook_injective h]
  congr 1
  refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq ↦ ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpq
  rw [ffSchur_one, ite_eq_left bot_le]; dsimp only [Matrix.cons_val_zero]
  rw [infOpA_bot_hook a b z w p q (hw (q + 1) (by omega))
    (by simpa using hz (p + 1) (by omega))]
  ring

end HookGeneratingSeries

/-! ### Section 5.3: Example `ex:p0q0` and Complete/Elementary Generating Series -/

section CompleteAndElementary

variable {K : Type*} [Field K]

/-- **Example `ex:p0q0`** (Section 5.3, line 1967): specializing `lem:genseriesforhooks` at
$z = b_1$ and $w = b'_1 = -b_0$. -/
theorem example_single_box_eq (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (hxb1 : ∀ i : Fin n, 1 - x i * b 1 ≠ 0) (hyb0 : ∀ i : Fin n, 1 + y i * b 0 ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ 1 + n + 1, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ 1 + n + 1, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (ha_neg : ∀ k ≤ 1 + n + 1, 1 + a (-(k : ℤ)) * (-b 0) ≠ 0)
    (ha_pos : ∀ k ≤ 1 + n + 1, 1 - a ((k : ℤ) + 1) * b 1 ≠ 0) :
    1 + (b 1 - b 0) * (ffSchur a b x y ⊥ (hook 0 0) / (1 - a 0 * b 0)) =
      ∏ i : Fin n, ((1 + y i * b 1) / (1 - x i * b 1)) * ((1 - x i * b 0) / (1 + y i * b 0)) := by
  let : TopologicalSpace K := ⊥
  have h := hook_genseries_ffSchur a b x y (b 1) (-b 0) (N := 1) (M := 1) le_rfl le_rfl
    (Or.inr (by simp [dualSeq_apply])) (Or.inr rfl) hxb1
    (fun i ↦ by simpa [mul_neg, sub_neg_eq_add] using hyb0 i) hy hx ha_neg ha_pos
  have h00 : (∑' pq : ℕ × ℕ,
      ffSchur a b x y ⊥ (hook pq.1 pq.2) *
        (1 - a ((pq.1 : ℤ) + 1) * b ((pq.1 : ℤ) + 1)) *
        (shiftedPowNat (b 1) b pq.1 / dualShiftedPowNat (b 1) a (pq.1 + 1)) *
        (shiftedPowNat (-b 0) (dualSeq b) pq.2 / dualShiftedPowNat (-b 0) (dualSeq a) (pq.2 + 1))) =
      ffSchur a b x y ⊥ (hook 0 0) * (1 - a 1 * b 1) * (1 / (1 - a 1 * b 1)) *
        (1 / (1 - a 0 * b 0)) := by
    rw [tsum_eq_single (0, 0)]
    · simp [dualSeq_apply, sub_eq_add_neg]
    · rintro ⟨p, q⟩ hne
      rcases eq_or_ne p 0 with rfl | hp
      · have hq : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ hne (Prod.ext rfl h0)
        dsimp only
        rw [shiftedPowNat_eq_zero_of_lt (k := 1) le_rfl hq (by simp [dualSeq_apply]),
          zero_div, mul_zero]
      · dsimp only
        rw [shiftedPowNat_eq_zero_of_lt (k := 1) le_rfl (Nat.pos_of_ne_zero hp) (by norm_num),
          zero_div, mul_zero, zero_mul]
  rw [h00] at h
  have ha1b1 : 1 - a 1 * b 1 ≠ 0 := by simpa using ha_pos 0 (Nat.zero_le _)
  have hlhs : 1 + (b 1 + -b 0) * (ffSchur a b x y ⊥ (hook 0 0) * (1 - a 1 * b 1) *
        (1 / (1 - a 1 * b 1)) * (1 / (1 - a 0 * b 0))) =
      1 + (b 1 - b 0) * (ffSchur a b x y ⊥ (hook 0 0) / (1 - a 0 * b 0)) := by
    rw [mul_assoc (ffSchur a b x y ⊥ (hook 0 0)), mul_one_div_cancel ha1b1, mul_one]
    ring
  have hrhs : (∏ i : Fin n,
        ((1 + y i * b 1) / (1 - x i * b 1)) * ((1 + x i * -b 0) / (1 - y i * -b 0))) =
      ∏ i : Fin n, ((1 + y i * b 1) / (1 - x i * b 1)) * ((1 - x i * b 0) / (1 + y i * b 0)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [← hlhs, ← hrhs]
  exact h

/-- **Example `ex:p0q0`** (Section 5.3, explicit formula for $s_{(1);a,b}(x/y)$, with signs
corrected to match line 1967 rather than the flipped signs of line 1971). -/
theorem example_single_box_formula (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (hb : b 1 - b 0 ≠ 0)
    (hxb1 : ∀ i : Fin n, 1 - x i * b 1 ≠ 0) (hyb0 : ∀ i : Fin n, 1 + y i * b 0 ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ 1 + n + 1, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ 1 + n + 1, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (ha_neg : ∀ k ≤ 1 + n + 1, 1 + a (-(k : ℤ)) * (-b 0) ≠ 0)
    (ha_pos : ∀ k ≤ 1 + n + 1, 1 - a ((k : ℤ) + 1) * b 1 ≠ 0) :
    ffSchur a b x y ⊥ (hook 0 0) =
      ((1 - a 0 * b 0) / (b 1 - b 0)) *
        ((∏ i : Fin n, ((1 + y i * b 1) / (1 - x i * b 1)) *
            ((1 - x i * b 0) / (1 + y i * b 0))) - 1) := by
  have heq := example_single_box_eq a b x y hxb1 hyb0 hy hx ha_neg ha_pos
  have ha0b0 : 1 - a 0 * b 0 ≠ 0 := by
    simpa [mul_neg, sub_eq_add_neg] using ha_neg 0 (Nat.zero_le _)
  rw [← heq]
  field_simp [hb, ha0b0]
  ring

/-- Complete homogeneous free fermionic symmetric function $h_{k; a,b}(x/y)$ (line 1978). -/
noncomputable def ffComplete (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) : ℕ → K
  | 0 => 1
  | k + 1 => ffSchur a b x y ⊥ (hook k 0)

/-- Elementary free fermionic symmetric function $e_{k; a,b}(x/y)$ (line 1978). -/
noncomputable def ffElem (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) : ℕ → K
  | 0 => 1
  | k + 1 => ffSchur a b x y ⊥ (hook 0 k)

/-- Dual complete homogeneous free fermionic symmetric function $\widehat{h}_{k; a,b}(z/w)$
(line 1978). -/
noncomputable def dualFFComplete (a b : ℤ → K) {m : ℕ} (z w : Fin m → K) : ℕ → K
  | 0 => 1
  | k + 1 => dualFFSchur a b z w ⊥ (hook k 0)

/-- Dual elementary free fermionic symmetric function $\widehat{e}_{k; a,b}(z/w)$ (line 1978). -/
noncomputable def dualFFElem (a b : ℤ → K) {m : ℕ} (z w : Fin m → K) : ℕ → K
  | 0 => 1
  | k + 1 => dualFFSchur a b z w ⊥ (hook 0 k)

@[simp] theorem ffComplete_zero (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) :
    ffComplete a b x y 0 = 1 := by rw [ffComplete]
@[simp] theorem ffComplete_succ (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (k : ℕ) :
    ffComplete a b x y (k + 1) = ffSchur a b x y ⊥ (hook k 0) := by rw [ffComplete]
@[simp] theorem ffElem_zero (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) :
    ffElem a b x y 0 = 1 := by rw [ffElem]
@[simp] theorem ffElem_succ (a b : ℤ → K) {n : ℕ} (x y : Fin n → K) (k : ℕ) :
    ffElem a b x y (k + 1) = ffSchur a b x y ⊥ (hook 0 k) := by rw [ffElem]
@[simp] theorem dualFFComplete_zero (a b : ℤ → K) {m : ℕ} (z w : Fin m → K) :
    dualFFComplete a b z w 0 = 1 := by rw [dualFFComplete]
@[simp] theorem dualFFComplete_succ (a b : ℤ → K) {m : ℕ} (z w : Fin m → K) (k : ℕ) :
    dualFFComplete a b z w (k + 1) = dualFFSchur a b z w ⊥ (hook k 0) := by rw [dualFFComplete]
@[simp] theorem dualFFElem_zero (a b : ℤ → K) {m : ℕ} (z w : Fin m → K) :
    dualFFElem a b z w 0 = 1 := by rw [dualFFElem]
@[simp] theorem dualFFElem_succ (a b : ℤ → K) {m : ℕ} (z w : Fin m → K) (k : ℕ) :
    dualFFElem a b z w (k + 1) = dualFFSchur a b z w ⊥ (hook 0 k) := by rw [dualFFElem]

private lemma tsum_prod_eq_tsum_fst_of_snd_zero [TopologicalSpace K] (f : ℕ × ℕ → K)
    {M : ℕ} (hfin : ∀ p ≥ M, f (p, 0) = 0) (hsnd : ∀ p q, q ≠ 0 → f (p, q) = 0) :
    (∑' pq : ℕ × ℕ, f pq) = ∑' p : ℕ, f (p, 0) := by
  have h1 : (∑' pq : ℕ × ℕ, f pq) = ∑ pq ∈ Finset.range M ×ˢ {0}, f pq := by
    refine tsum_eq_sum fun ⟨p, q⟩ hnot ↦ ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_singleton, not_and_or, not_lt] at hnot
    rcases hnot with hp | hq
    · rcases eq_or_ne q 0 with rfl | hq0
      · exact hfin p hp
      · exact hsnd p q hq0
    · exact hsnd p q hq
  have h2 : (∑' p : ℕ, f (p, 0)) = ∑ p ∈ Finset.range M, f (p, 0) :=
    tsum_eq_sum fun p hp ↦ hfin p (not_lt.mp (Finset.mem_range.not.mp hp))
  rw [h1, h2, Finset.sum_product_right, Finset.sum_singleton]

private lemma tsum_prod_eq_tsum_snd_of_fst_zero [TopologicalSpace K] (f : ℕ × ℕ → K)
    {N : ℕ} (hfin : ∀ q ≥ N, f (0, q) = 0) (hfst : ∀ p q, p ≠ 0 → f (p, q) = 0) :
    (∑' pq : ℕ × ℕ, f pq) = ∑' q : ℕ, f (0, q) := by
  have h1 : (∑' pq : ℕ × ℕ, f pq) = ∑ pq ∈ ({0} : Finset ℕ) ×ˢ Finset.range N, f pq := by
    refine tsum_eq_sum fun ⟨p, q⟩ hnot ↦ ?_
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_range, not_and_or, not_lt] at hnot
    rcases hnot with hp | hq
    · exact hfst p q hp
    · rcases eq_or_ne p 0 with rfl | hp0
      · exact hfin q hq
      · exact hfst p q hp0
  have h2 : (∑' q : ℕ, f (0, q)) = ∑ q ∈ Finset.range N, f (0, q) :=
    tsum_eq_sum fun q hq ↦ hfin q (not_lt.mp (Finset.mem_range.not.mp hq))
  rw [h1, h2, Finset.sum_product, Finset.sum_singleton]

/-- **Corollary `lem:genseriesforhande` (eq. 1, line 1985)**: generating series for complete
homogeneous functions $h_{k;a,b}(x/y)$ ($k = p + 1 \ge 1$). -/
theorem genseries_ffComplete [TopologicalSpace K] (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (z : K) {M : ℕ} (hM : 1 ≤ M)
    (hR : (∀ i : Fin n, x i = a ((M + (i : ℕ) : ℕ) : ℤ)) ∨ z = b M)
    (hxz : ∀ i : Fin n, 1 - x i * z ≠ 0) (hyb0 : ∀ i : Fin n, 1 + b 0 * y i ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ 1 + n + 1, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ M + n + 1, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (ha_neg : ∀ k ≤ 1 + n + 1, 1 + a (-(k : ℤ)) * (-b 0) ≠ 0)
    (ha_pos : ∀ k ≤ M + n + 1, 1 - a ((k : ℤ) + 1) * z ≠ 0) :
    1 + ∑' p : ℕ,
        ffComplete a b x y (p + 1) *
          ((1 - a ((p + 1 : ℕ) : ℤ) * b ((p + 1 : ℕ) : ℤ)) / (1 - a 0 * b 0)) *
          (shiftedPowNat z (shiftSeq (-1) b) (p + 1) / dualShiftedPowNat z a (p + 1)) =
      ∏ i : Fin n, ((1 + y i * z) / (1 - x i * z)) * ((1 - b 0 * x i) / (1 + b 0 * y i)) := by
  have h := hook_genseries_ffSchur a b x y z (-b 0) (N := 1) (M := M) le_rfl hM
    (Or.inr (by simp [dualSeq_apply])) hR hxz
    (fun i ↦ by simpa [mul_neg, sub_neg_eq_add, mul_comm] using hyb0 i) hy hx ha_neg ha_pos
  have hred := tsum_prod_eq_tsum_fst_of_snd_zero (M := M + max n 1)
    (fun pq : ℕ × ℕ ↦
      ffSchur a b x y ⊥ (hook pq.1 pq.2) *
        (1 - a ((pq.1 : ℤ) + 1) * b ((pq.1 : ℤ) + 1)) *
        (shiftedPowNat z b pq.1 / dualShiftedPowNat z a (pq.1 + 1)) *
        (shiftedPowNat (-b 0) (dualSeq b) pq.2 / dualShiftedPowNat (-b 0) (dualSeq a) (pq.2 + 1)))
    (fun p hp ↦ by
      rcases hR with hxR | hzR
      · rw [ffSchur_eq_zero_of_ge_rowLen a b x y (M := M) (by simp; omega) hxR
          (by simp only [hook_rowLen_zero]; omega), zero_mul, zero_mul, zero_mul]
      · rw [shiftedPowNat_eq_zero_of_lt hM (by omega) hzR, zero_div, mul_zero, zero_mul])
    (fun p q hq ↦ by
      rw [shiftedPowNat_eq_zero_of_lt (k := 1) le_rfl (Nat.pos_of_ne_zero hq)
        (by simp [dualSeq_apply]), zero_div, mul_zero])
  rw [hred] at h
  have hterm : ∀ p : ℕ,
      (z + -b 0) * (ffSchur a b x y ⊥ (hook p 0) * (1 - a ((p : ℤ) + 1) * b ((p : ℤ) + 1)) *
        (shiftedPowNat z b p / dualShiftedPowNat z a (p + 1)) *
        (shiftedPowNat (-b 0) (dualSeq b) 0 / dualShiftedPowNat (-b 0) (dualSeq a) 1)) =
      ffComplete a b x y (p + 1) *
        ((1 - a ((p + 1 : ℕ) : ℤ) * b ((p + 1 : ℕ) : ℤ)) / (1 - a 0 * b 0)) *
        (shiftedPowNat z (shiftSeq (-1) b) (p + 1) / dualShiftedPowNat z a (p + 1)) := fun p ↦ by
    rw [ffComplete_succ, shiftedPowNat_zero, dualShiftedPowNat_one, dualSeq_apply,
      shiftedPowNat_shiftSeq_neg_one]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hfin : ∀ p ∉ Finset.range (M + max n 1),
      ffComplete a b x y (p + 1) *
        ((1 - a ((p + 1 : ℕ) : ℤ) * b ((p + 1 : ℕ) : ℤ)) / (1 - a 0 * b 0)) *
        (shiftedPowNat z (shiftSeq (-1) b) (p + 1) / dualShiftedPowNat z a (p + 1)) = 0 :=
    fun p hp ↦ by
      rw [Finset.mem_range, not_lt] at hp
      rcases hR with hxR | hzR
      · rw [ffComplete_succ, ffSchur_eq_zero_of_ge_rowLen a b x y (M := M) (by simp; omega) hxR
          (by simp only [hook_rowLen_zero]; omega), zero_mul, zero_mul]
      · rw [shiftedPowNat_shiftSeq_neg_one, shiftedPowNat_eq_zero_of_lt hM (by omega) hzR,
          mul_zero, zero_div, mul_zero]
  have hfin' : ∀ p ∉ Finset.range (M + max n 1),
      ffSchur a b x y ⊥ (hook p 0) * (1 - a ((p : ℤ) + 1) * b ((p : ℤ) + 1)) *
        (shiftedPowNat z b p / dualShiftedPowNat z a (p + 1)) *
        (shiftedPowNat (-b 0) (dualSeq b) 0 / dualShiftedPowNat (-b 0) (dualSeq a) 1) = 0 :=
    fun p hp ↦ by
      rw [Finset.mem_range, not_lt] at hp
      rcases hR with hxR | hzR
      · rw [ffSchur_eq_zero_of_ge_rowLen a b x y (M := M) (by simp; omega) hxR
          (by simp only [hook_rowLen_zero]; omega), zero_mul, zero_mul, zero_mul]
      · rw [shiftedPowNat_eq_zero_of_lt hM (by omega) hzR, zero_div, mul_zero, zero_mul]
  dsimp only at h
  rw [tsum_eq_sum hfin'] at h
  rw [tsum_eq_sum hfin, Finset.sum_congr rfl fun p _ ↦ (hterm p).symm, ← Finset.mul_sum]
  refine h.trans (Finset.prod_congr rfl fun i _ ↦ by ring)

/-- **Corollary `lem:genseriesforhande` (eq. 2, line 1986)**: generating series for elementary
functions $e_{k;a,b}(x/y)$ ($k = q + 1 \ge 1$). Note: specializing `lem:genseriesforhooks` at
$z = b_1$ cancels $(1 - a_1 b_1)$ against $(b_1; a)^1 = 1 - a_1 b_1$, leaving no $(1 - a_k b_k)$
factor, and $(b_1 + w)(w \mid b')^q = (w \mid \tau^{-1}(b'))^{q+1}$ (not $(\tau^{-1} b)'$). -/
theorem genseries_ffElem [TopologicalSpace K] (a b : ℤ → K) {n : ℕ} (x y : Fin n → K)
    (w : K) {N : ℕ} (hN : 1 ≤ N)
    (hL : (∀ i : Fin n, y i = dualSeq a ((N + (i : ℕ) : ℕ) : ℤ)) ∨ w = dualSeq b N)
    (hxb1 : ∀ i : Fin n, 1 - x i * b 1 ≠ 0) (hyw : ∀ i : Fin n, 1 - y i * w ≠ 0)
    (hy : ∀ i : Fin n, ∀ k ≤ N + n + 1, 1 + b (-(k : ℤ)) * y i ≠ 0)
    (hx : ∀ i : Fin n, ∀ k ≤ 1 + n + 1, 1 - b ((k : ℤ) + 1) * x i ≠ 0)
    (ha_neg : ∀ k ≤ N + n + 1, 1 + a (-(k : ℤ)) * w ≠ 0)
    (ha_pos : ∀ k ≤ 1 + n + 1, 1 - a ((k : ℤ) + 1) * b 1 ≠ 0) :
    1 + ∑' q : ℕ,
        ffElem a b x y (q + 1) *
          (shiftedPowNat w (shiftSeq (-1) (dualSeq b)) (q + 1) /
            dualShiftedPowNat w (dualSeq a) (q + 1)) =
      ∏ i : Fin n, ((1 + x i * w) / (1 - y i * w)) * ((1 + y i * b 1) / (1 - x i * b 1)) := by
  have h := hook_genseries_ffSchur a b x y (b 1) w (N := N) (M := 1) hN le_rfl
    hL (Or.inr rfl) hxb1 hyw hy hx ha_neg ha_pos
  have hred := tsum_prod_eq_tsum_snd_of_fst_zero (N := N + max n 1)
    (fun pq : ℕ × ℕ ↦
      ffSchur a b x y ⊥ (hook pq.1 pq.2) *
        (1 - a ((pq.1 : ℤ) + 1) * b ((pq.1 : ℤ) + 1)) *
        (shiftedPowNat (b 1) b pq.1 / dualShiftedPowNat (b 1) a (pq.1 + 1)) *
        (shiftedPowNat w (dualSeq b) pq.2 / dualShiftedPowNat w (dualSeq a) (pq.2 + 1)))
    (fun q hq ↦ by
      rcases hL with hyL | hwL
      · rw [ffSchur_eq_zero_of_ge_colLen a b x y (N := N) (by simp; omega) hyL
          (by simp only [hook_colLen_zero]; omega), zero_mul, zero_mul, zero_mul]
      · rw [shiftedPowNat_eq_zero_of_lt hN (by omega) hwL, zero_div, mul_zero])
    (fun p q hp ↦ by
      dsimp only
      rw [shiftedPowNat_eq_zero_of_lt (k := 1) le_rfl (Nat.pos_of_ne_zero hp) (by norm_num),
        zero_div, mul_zero, zero_mul])
  rw [hred] at h
  have ha1b1 : 1 - a 1 * b 1 ≠ 0 := by simpa using ha_pos 0 (Nat.zero_le _)
  have hterm : ∀ q : ℕ,
      (b 1 + w) * (ffSchur a b x y ⊥ (hook 0 q) * (1 - a ((0 : ℤ) + 1) * b ((0 : ℤ) + 1)) *
        (shiftedPowNat (b 1) b 0 / dualShiftedPowNat (b 1) a 1) *
        (shiftedPowNat w (dualSeq b) q / dualShiftedPowNat w (dualSeq a) (q + 1))) =
      ffElem a b x y (q + 1) *
        (shiftedPowNat w (shiftSeq (-1) (dualSeq b)) (q + 1) /
          dualShiftedPowNat w (dualSeq a) (q + 1)) := fun q ↦ by
    rw [ffElem_succ, shiftedPowNat_zero, dualShiftedPowNat_one, shiftedPowNat_shiftSeq_neg_one,
      dualSeq_apply]
    simp only [zero_add, neg_zero]
    rw [mul_assoc (ffSchur a b x y ⊥ (hook 0 q)), mul_one_div_cancel ha1b1, mul_one]
    ring
  have hfin : ∀ q ∉ Finset.range (N + max n 1),
      ffElem a b x y (q + 1) *
        (shiftedPowNat w (shiftSeq (-1) (dualSeq b)) (q + 1) /
          dualShiftedPowNat w (dualSeq a) (q + 1)) = 0 := fun q hq ↦ by
    rw [Finset.mem_range, not_lt] at hq
    rcases hL with hyL | hwL
    · rw [ffElem_succ, ffSchur_eq_zero_of_ge_colLen a b x y (N := N) (by simp; omega) hyL
        (by simp only [hook_colLen_zero]; omega), zero_mul]
    · rw [shiftedPowNat_shiftSeq_neg_one, shiftedPowNat_eq_zero_of_lt hN (by omega) hwL,
        mul_zero, zero_div, mul_zero]
  have hfin' : ∀ q ∉ Finset.range (N + max n 1),
      ffSchur a b x y ⊥ (hook 0 q) * (1 - a ((0 : ℤ) + 1) * b ((0 : ℤ) + 1)) *
        (shiftedPowNat (b 1) b 0 / dualShiftedPowNat (b 1) a 1) *
        (shiftedPowNat w (dualSeq b) q / dualShiftedPowNat w (dualSeq a) (q + 1)) = 0 :=
    fun q hq ↦ by
      rw [Finset.mem_range, not_lt] at hq
      rcases hL with hyL | hwL
      · rw [ffSchur_eq_zero_of_ge_colLen a b x y (N := N) (by simp; omega) hyL
          (by simp only [hook_colLen_zero]; omega), zero_mul, zero_mul, zero_mul]
      · rw [shiftedPowNat_eq_zero_of_lt hN (by omega) hwL, zero_div, mul_zero]
  dsimp only at h
  rw [Nat.cast_zero] at h
  rw [tsum_eq_sum hfin'] at h
  rw [tsum_eq_sum hfin, Finset.sum_congr rfl fun q _ ↦ (hterm q).symm, ← Finset.mul_sum]
  refine h.trans (Finset.prod_congr rfl fun i _ ↦ by ring)

/-- **Corollary `lem:genseriesforhande` (eq. 3, line 1987)**: generating series for dual complete
homogeneous functions $\widehat{h}_{k;a,b}(z/w)$ ($k = p + 1 \ge 1$). Note: the sum starts at
$k = 1$ (since $1$ is already outside), and specializing `lem:genseriesforhooks` at $y = -a_0$
cancels $(1 - a'_1 b'_1) = (1 - a_0 b_0)$ against $(-a_0; b')^1 = 1 - a_0 b_0$, leaving no
$(1 - a'_k b'_k)/(1 - a_0 b_0)$ factor. -/
theorem genseries_dualFFComplete [TopologicalSpace K] (a b : ℤ → K) {m : ℕ} (z w : Fin m → K)
    (x : K) {M : ℕ} (hM : 1 ≤ M)
    (hR : x = a M ∨ ∀ j : Fin m, z j = b ((M + (m - 1 - (j : ℕ)) : ℕ) : ℤ))
    (hxz : ∀ j : Fin m, 1 - x * z j ≠ 0) (ha0w : ∀ j : Fin m, 1 + a 0 * w j ≠ 0)
    (hb_neg : ∀ k ≤ 1 + 1 + m, 1 + b (-(k : ℤ)) * (-a 0) ≠ 0)
    (hb_pos : ∀ k ≤ M + 1 + m, 1 - b ((k : ℤ) + 1) * x ≠ 0)
    (hw : ∀ j : Fin m, ∀ k ≤ 1 + 1 + m, 1 + a (-(k : ℤ)) * w j ≠ 0)
    (hz : ∀ j : Fin m, ∀ k ≤ M + 1 + m, 1 - a ((k : ℤ) + 1) * z j ≠ 0) :
    1 + ∑' p : ℕ,
        dualFFComplete a b z w (p + 1) *
          (shiftedPowNat x (shiftSeq (-1) a) (p + 1) / dualShiftedPowNat x b (p + 1)) =
      ∏ j : Fin m, ((1 - z j * a 0) / (1 - z j * x)) * ((1 + w j * x) / (1 + a 0 * w j)) := by
  have h := hook_genseries_dualFFSchur a b z w x (-a 0) (N := 1) (M := M) le_rfl hM
    (Or.inl (by simp [dualSeq_apply])) hR hxz
    (fun j ↦ by simpa [neg_mul, sub_neg_eq_add] using ha0w j) hb_neg hb_pos hw hz
  have hred := tsum_prod_eq_tsum_fst_of_snd_zero (M := M + max 1 m)
    (fun pq : ℕ × ℕ ↦
      dualFFSchur a b z w ⊥ (hook pq.1 pq.2) *
        (1 - dualSeq a ((pq.2 : ℤ) + 1) * dualSeq b ((pq.2 : ℤ) + 1)) *
        (shiftedPowNat x a pq.1 / dualShiftedPowNat x b (pq.1 + 1)) *
        (shiftedPowNat (-a 0) (dualSeq a) pq.2 / dualShiftedPowNat (-a 0) (dualSeq b) (pq.2 + 1)))
    (fun p hp ↦ by
      rcases hR with hxR | hzR
      · rw [shiftedPowNat_eq_zero_of_lt hM (by omega) hxR, zero_div, mul_zero, zero_mul]
      · rw [dualFFSchur_eq_zero_of_ge_rowLen a b z w (M := M) (by simp; omega) hzR
          (by simp only [hook_rowLen_zero]; omega), zero_mul, zero_mul, zero_mul])
    (fun p q hq ↦ by
      rw [shiftedPowNat_eq_zero_of_lt (k := 1) le_rfl (Nat.pos_of_ne_zero hq)
        (by simp [dualSeq_apply]), zero_div, mul_zero])
  rw [hred] at h
  have ha0b0 : 1 - a 0 * b 0 ≠ 0 := by
    simpa [mul_neg, sub_eq_add_neg, mul_comm] using hb_neg 0 (Nat.zero_le _)
  have hc0 : (1 - dualSeq a ((0 : ℤ) + 1) * dualSeq b ((0 : ℤ) + 1)) *
      (1 / dualShiftedPowNat (-a 0) (dualSeq b) 1) = 1 := by
    simp only [dualShiftedPowNat_one, dualSeq_apply, zero_add, neg_add_cancel, neg_mul, mul_neg,
      neg_neg]
    rw [mul_comm (b 0) (a 0)]
    exact mul_one_div_cancel ha0b0
  have hterm : ∀ p : ℕ,
      (x + -a 0) * (dualFFSchur a b z w ⊥ (hook p 0) *
        (1 - dualSeq a ((0 : ℤ) + 1) * dualSeq b ((0 : ℤ) + 1)) *
        (shiftedPowNat x a p / dualShiftedPowNat x b (p + 1)) *
        (shiftedPowNat (-a 0) (dualSeq a) 0 / dualShiftedPowNat (-a 0) (dualSeq b) 1)) =
      dualFFComplete a b z w (p + 1) *
        (shiftedPowNat x (shiftSeq (-1) a) (p + 1) / dualShiftedPowNat x b (p + 1)) := fun p ↦ by
    rw [dualFFComplete_succ, shiftedPowNat_zero, shiftedPowNat_shiftSeq_neg_one]
    calc
      (x + -a 0) * (dualFFSchur a b z w ⊥ (hook p 0) *
          (1 - dualSeq a ((0 : ℤ) + 1) * dualSeq b ((0 : ℤ) + 1)) *
          (shiftedPowNat x a p / dualShiftedPowNat x b (p + 1)) *
          (1 / dualShiftedPowNat (-a 0) (dualSeq b) 1))
        = (x - a 0) * dualFFSchur a b z w ⊥ (hook p 0) *
            ((1 - dualSeq a ((0 : ℤ) + 1) * dualSeq b ((0 : ℤ) + 1)) *
              (1 / dualShiftedPowNat (-a 0) (dualSeq b) 1)) *
            (shiftedPowNat x a p / dualShiftedPowNat x b (p + 1)) := by ring
      _ = dualFFSchur a b z w ⊥ (hook p 0) *
            ((x - a 0) * shiftedPowNat x a p / dualShiftedPowNat x b (p + 1)) := by
          rw [hc0]; ring
  have hfin : ∀ p ∉ Finset.range (M + max 1 m),
      dualFFComplete a b z w (p + 1) *
        (shiftedPowNat x (shiftSeq (-1) a) (p + 1) / dualShiftedPowNat x b (p + 1)) = 0 :=
    fun p hp ↦ by
      rw [Finset.mem_range, not_lt] at hp
      rcases hR with hxR | hzR
      · rw [shiftedPowNat_shiftSeq_neg_one, shiftedPowNat_eq_zero_of_lt hM (by omega) hxR,
          mul_zero, zero_div, mul_zero]
      · rw [dualFFComplete_succ, dualFFSchur_eq_zero_of_ge_rowLen a b z w (M := M) (by simp; omega)
          hzR (by simp only [hook_rowLen_zero]; omega), zero_mul]
  have hfin' : ∀ p ∉ Finset.range (M + max 1 m),
      dualFFSchur a b z w ⊥ (hook p 0) *
        (1 - dualSeq a ((0 : ℤ) + 1) * dualSeq b ((0 : ℤ) + 1)) *
        (shiftedPowNat x a p / dualShiftedPowNat x b (p + 1)) *
        (shiftedPowNat (-a 0) (dualSeq a) 0 / dualShiftedPowNat (-a 0) (dualSeq b) 1) = 0 :=
    fun p hp ↦ by
      rw [Finset.mem_range, not_lt] at hp
      rcases hR with hxR | hzR
      · rw [shiftedPowNat_eq_zero_of_lt hM (by omega) hxR, zero_div, mul_zero, zero_mul]
      · rw [dualFFSchur_eq_zero_of_ge_rowLen a b z w (M := M) (by simp; omega) hzR
          (by simp only [hook_rowLen_zero]; omega), zero_mul, zero_mul, zero_mul]
  dsimp only at h
  rw [Nat.cast_zero] at h
  rw [tsum_eq_sum hfin'] at h
  rw [tsum_eq_sum hfin, Finset.sum_congr rfl fun p _ ↦ (hterm p).symm, ← Finset.mul_sum]
  refine h.trans (Finset.prod_congr rfl fun j _ ↦ by ring)

/-- **Corollary `lem:genseriesforhande` (eq. 4, line 1988)**: generating series for dual elementary
functions $\widehat{e}_{k;a,b}(z/w)$ ($k = q + 1 \ge 1$). Note: the sum starts at $k = 1$, the
numerator factor is $(1 - a'_k b'_k)/(1 - a_1 b_1)$, and the shifted power uses
$\tau^{-1}(a')$ rather than $(\tau^{-1} a)'$. -/
theorem genseries_dualFFElem [TopologicalSpace K] (a b : ℤ → K) {m : ℕ} (z w : Fin m → K)
    (y : K) {N : ℕ} (hN : 1 ≤ N)
    (hL : y = dualSeq a N ∨ ∀ j : Fin m, w j = dualSeq b ((N + (m - 1 - (j : ℕ)) : ℕ) : ℤ))
    (ha1z : ∀ j : Fin m, 1 - a 1 * z j ≠ 0) (hyw : ∀ j : Fin m, 1 - y * w j ≠ 0)
    (hb_neg : ∀ k ≤ N + 1 + m, 1 + b (-(k : ℤ)) * y ≠ 0)
    (hb_pos : ∀ k ≤ 1 + 1 + m, 1 - b ((k : ℤ) + 1) * a 1 ≠ 0)
    (hw : ∀ j : Fin m, ∀ k ≤ N + 1 + m, 1 + a (-(k : ℤ)) * w j ≠ 0)
    (hz : ∀ j : Fin m, ∀ k ≤ 1 + 1 + m, 1 - a ((k : ℤ) + 1) * z j ≠ 0) :
    1 + ∑' q : ℕ,
        dualFFElem a b z w (q + 1) *
          ((1 - dualSeq a ((q + 1 : ℕ) : ℤ) * dualSeq b ((q + 1 : ℕ) : ℤ)) / (1 - a 1 * b 1)) *
          (shiftedPowNat y (shiftSeq (-1) (dualSeq a)) (q + 1) /
            dualShiftedPowNat y (dualSeq b) (q + 1)) =
      ∏ j : Fin m, ((1 + z j * y) / (1 - w j * y)) * ((1 + a 1 * w j) / (1 - a 1 * z j)) := by
  have h := hook_genseries_dualFFSchur a b z w (a 1) y (N := N) (M := 1) hN le_rfl
    hL (Or.inl rfl) ha1z hyw hb_neg hb_pos hw hz
  have hred := tsum_prod_eq_tsum_snd_of_fst_zero (N := N + max 1 m)
    (fun pq : ℕ × ℕ ↦
      dualFFSchur a b z w ⊥ (hook pq.1 pq.2) *
        (1 - dualSeq a ((pq.2 : ℤ) + 1) * dualSeq b ((pq.2 : ℤ) + 1)) *
        (shiftedPowNat (a 1) a pq.1 / dualShiftedPowNat (a 1) b (pq.1 + 1)) *
        (shiftedPowNat y (dualSeq a) pq.2 / dualShiftedPowNat y (dualSeq b) (pq.2 + 1)))
    (fun q hq ↦ by
      rcases hL with hyL | hwL
      · rw [shiftedPowNat_eq_zero_of_lt hN (by omega) hyL, zero_div, mul_zero]
      · rw [dualFFSchur_eq_zero_of_ge_colLen a b z w (N := N) (by simp; omega) hwL
          (by simp only [hook_colLen_zero]; omega), zero_mul, zero_mul, zero_mul])
    (fun p q hp ↦ by
      dsimp only
      rw [shiftedPowNat_eq_zero_of_lt (k := 1) le_rfl (Nat.pos_of_ne_zero hp) (by norm_num),
        zero_div, mul_zero, zero_mul])
  rw [hred] at h
  have hterm : ∀ q : ℕ,
      (a 1 + y) * (dualFFSchur a b z w ⊥ (hook 0 q) *
        (1 - dualSeq a ((q : ℤ) + 1) * dualSeq b ((q : ℤ) + 1)) *
        (shiftedPowNat (a 1) a 0 / dualShiftedPowNat (a 1) b 1) *
        (shiftedPowNat y (dualSeq a) q / dualShiftedPowNat y (dualSeq b) (q + 1))) =
      dualFFElem a b z w (q + 1) *
        ((1 - dualSeq a ((q + 1 : ℕ) : ℤ) * dualSeq b ((q + 1 : ℕ) : ℤ)) / (1 - a 1 * b 1)) *
        (shiftedPowNat y (shiftSeq (-1) (dualSeq a)) (q + 1) /
          dualShiftedPowNat y (dualSeq b) (q + 1)) := fun q ↦ by
    rw [dualFFElem_succ, shiftedPowNat_zero, dualShiftedPowNat_one, shiftedPowNat_shiftSeq_neg_one,
      show dualSeq a 0 = -a 1 by simp [dualSeq_apply]]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hfin : ∀ q ∉ Finset.range (N + max 1 m),
      dualFFElem a b z w (q + 1) *
        ((1 - dualSeq a ((q + 1 : ℕ) : ℤ) * dualSeq b ((q + 1 : ℕ) : ℤ)) / (1 - a 1 * b 1)) *
        (shiftedPowNat y (shiftSeq (-1) (dualSeq a)) (q + 1) /
          dualShiftedPowNat y (dualSeq b) (q + 1)) = 0 := fun q hq ↦ by
    rw [Finset.mem_range, not_lt] at hq
    rcases hL with hyL | hwL
    · rw [shiftedPowNat_shiftSeq_neg_one, shiftedPowNat_eq_zero_of_lt hN (by omega) hyL,
        mul_zero, zero_div, mul_zero]
    · rw [dualFFElem_succ, dualFFSchur_eq_zero_of_ge_colLen a b z w (N := N) (by simp; omega) hwL
        (by simp only [hook_colLen_zero]; omega), zero_mul, zero_mul]
  have hfin' : ∀ q ∉ Finset.range (N + max 1 m),
      dualFFSchur a b z w ⊥ (hook 0 q) *
        (1 - dualSeq a ((q : ℤ) + 1) * dualSeq b ((q : ℤ) + 1)) *
        (shiftedPowNat (a 1) a 0 / dualShiftedPowNat (a 1) b 1) *
        (shiftedPowNat y (dualSeq a) q / dualShiftedPowNat y (dualSeq b) (q + 1)) = 0 :=
    fun q hq ↦ by
      rw [Finset.mem_range, not_lt] at hq
      rcases hL with hyL | hwL
      · rw [shiftedPowNat_eq_zero_of_lt hN (by omega) hyL, zero_div, mul_zero]
      · rw [dualFFSchur_eq_zero_of_ge_colLen a b z w (N := N) (by simp; omega) hwL
          (by simp only [hook_colLen_zero]; omega), zero_mul, zero_mul, zero_mul]
  dsimp only at h
  rw [tsum_eq_sum hfin'] at h
  rw [tsum_eq_sum hfin, Finset.sum_congr rfl fun q _ ↦ (hterm q).symm, ← Finset.mul_sum]
  refine h.trans (Finset.prod_congr rfl fun j _ ↦ by ring)

end CompleteAndElementary

end Papers.arxiv_2301_12110
