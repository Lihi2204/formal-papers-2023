module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.CavityApprox
public import Papers.arxiv_2312_15774.Rewrite

import Mathlib.Tactic

/-!
# Truncated Basis Overlap Factors, Last-Spin Factors, and Mixed Cavity Bounds

This module defines the truncated basis overlap factors $U^-_v$ (`basisOverlapFactorMinus`) and
last-spin factors $\epsilon(v)$ (`basisLastSpinFactor`) appearing in the general cavity
decomposition of Section 4 (`\label{eq: general rewrite}`), proves uniform bounds and exact
truncation identities ($U_v - U^-_v = (\epsilon(v) + c_v) / N$), extends the multi-factor
`isOrderNO` bounds and `prop_approx` to mixed products of $U^-_v$ and $U_v$, and proves the
basic $\nu_0$-vanishing and $\nu$-site-symmetry identities for $\epsilon(v)$.

## Main declarations

- **Truncated and last-spin basis factors**: `basisTargetConst`, `basisLastSpinFactor`,
  `basisLastSpinFactorSeq`, `basisOverlapFactorMinus`, `basisOverlapFactorMinusSeq`,
  `basisOverlapTerms`, `abs_basisOverlapFactor_le`, `abs_basisOverlapFactorMinus_le`,
  `abs_basisLastSpinFactor_le`, `basisOverlapFactor_sub_minus`,
  `basisOverlapFactorMinus_eq_of_eq_init`, `basisOverlapFactor_eq_of_comp`.
- **Mixed basis factor cavity approximations**: `isOrderNO_nu_abs_prod_basis_mixed`,
  `prop_approx_first_basis_mixed_bdd`, `prop_approx_second_basis_mixed_bdd`,
  `nu_prod_basisOverlapFactor_eq_nuDisorderReplica`.
- **Last-spin symmetry and decoupling helpers**: `nu_basisOverlapFactor_mul_eq_lastSpinFactor_mul`,
  `nu0_basisLastSpinFactor_eq_zero`, `nu0_basisLastSpinFactor_mul_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v2`):
  - Section 4 (`\label{eq: general rewrite}`, lines 1303–1325).
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. Truncated and Last-Spin Basis Factors (`\label{eq: general rewrite}`) -/

/-- Additive target constant appearing in $U_v - U^-_v = (\epsilon(v) + c_v) / N$: equal to `q`
for `.t`, `p` for `.s`, and `0` otherwise. -/
def basisTargetConst {n : ℕ} (p q : ℝ) (idx : BasisIdx n) : ℝ :=
  match idx with
  | .t => q
  | .s => p
  | _ => 0

@[simp] theorem basisTargetConst_tkl {n : ℕ} (p q : ℝ)
    (pair : {p : Fin n × Fin n // p.1 < p.2}) :
    basisTargetConst p q (.tkl pair) = 0 := by rfl

@[simp] theorem basisTargetConst_tk {n : ℕ} (p q : ℝ) (k : Fin n) :
    basisTargetConst p q (.tk k) = 0 := by rfl

@[simp] theorem basisTargetConst_t {n : ℕ} (p q : ℝ) :
    basisTargetConst (n := n) p q .t = q := by rfl

@[simp] theorem basisTargetConst_sk {n : ℕ} (p q : ℝ) (k : Fin n) :
    basisTargetConst p q (.sk k) = 0 := by rfl

@[simp] theorem basisTargetConst_s {n : ℕ} (p q : ℝ) :
    basisTargetConst (n := n) p q .s = p := by rfl

/-- Last-spin factor $\epsilon(v)$ (`main.tex:1316–1322` with repaired `q`/`p` assignment for
`T` and `S`). -/
noncomputable def basisLastSpinFactor {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ) (e : Fin n ↪ Fin m)
    (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) : ℝ :=
  match idx with
  | .tkl pair =>
    lastSpinProd hN (e pair.1.1) (e pair.1.2) σ - lastSpinProd hN (e pair.1.1) r₂ σ -
      lastSpinProd hN r₁ (e pair.1.2) σ + lastSpinProd hN r₁ r₂ σ
  | .tk k => lastSpinProd hN (e k) r₂ σ - lastSpinProd hN r₁ r₂ σ
  | .t => lastSpinProd hN r₁ r₂ σ - q
  | .sk k => lastSpinProd hN (e k) (e k) σ - lastSpinProd hN r₁ r₁ σ
  | .s => lastSpinProd hN r₁ r₁ σ - p

@[simp] theorem basisLastSpinFactor_tkl {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (pair : {p : Fin n × Fin n // p.1 < p.2})
    (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisLastSpinFactor hN p q e (.tkl pair) r₁ r₂ σ =
      lastSpinProd hN (e pair.1.1) (e pair.1.2) σ - lastSpinProd hN (e pair.1.1) r₂ σ -
        lastSpinProd hN r₁ (e pair.1.2) σ + lastSpinProd hN r₁ r₂ σ := by rfl

@[simp] theorem basisLastSpinFactor_tk {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (k : Fin n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisLastSpinFactor hN p q e (.tk k) r₁ r₂ σ =
      lastSpinProd hN (e k) r₂ σ - lastSpinProd hN r₁ r₂ σ := by rfl

@[simp] theorem basisLastSpinFactor_t {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisLastSpinFactor hN p q e .t r₁ r₂ σ = lastSpinProd hN r₁ r₂ σ - q := by rfl

@[simp] theorem basisLastSpinFactor_sk {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (k : Fin n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisLastSpinFactor hN p q e (.sk k) r₁ r₂ σ =
      lastSpinProd hN (e k) (e k) σ - lastSpinProd hN r₁ r₁ σ := by rfl

@[simp] theorem basisLastSpinFactor_s {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisLastSpinFactor hN p q e .s r₁ r₂ σ = lastSpinProd hN r₁ r₁ σ - p := by rfl

/-- Totalized wrapper for `basisLastSpinFactor` agreeing for `1 ≤ N` and `0` at `N = 0`. -/
noncomputable def basisLastSpinFactorSeq {N S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m)
    (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) : ℝ :=
  if hN : 1 ≤ N then basisLastSpinFactor hN p q e idx r₁ r₂ σ else 0

@[simp] theorem basisLastSpinFactorSeq_of_one_le {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisLastSpinFactorSeq p q e idx r₁ r₂ σ = basisLastSpinFactor hN p q e idx r₁ r₂ σ := by
  simp [basisLastSpinFactorSeq, hN]

/-- Truncated overlap factor $U^-_v$ (`main.tex:1323–1324`) formed from $R^-_{a, b}$ and keeping
the centering constants `- q` / `- p` on `.t` / `.s`. -/
noncomputable def basisOverlapFactorMinus {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) : ℝ :=
  match idx with
  | .tkl pair =>
    overlapMinus hN (e pair.1.1) (e pair.1.2) σ - overlapMinus hN (e pair.1.1) r₂ σ -
      overlapMinus hN r₁ (e pair.1.2) σ + overlapMinus hN r₁ r₂ σ
  | .tk k => overlapMinus hN (e k) r₂ σ - overlapMinus hN r₁ r₂ σ
  | .t => overlapMinus hN r₁ r₂ σ - q
  | .sk k => overlapMinus hN (e k) (e k) σ - overlapMinus hN r₁ r₁ σ
  | .s => overlapMinus hN r₁ r₁ σ - p

@[simp] theorem basisOverlapFactorMinus_tkl {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (pair : {p : Fin n × Fin n // p.1 < p.2})
    (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactorMinus hN p q e (.tkl pair) r₁ r₂ σ =
      overlapMinus hN (e pair.1.1) (e pair.1.2) σ - overlapMinus hN (e pair.1.1) r₂ σ -
        overlapMinus hN r₁ (e pair.1.2) σ + overlapMinus hN r₁ r₂ σ := by rfl

@[simp] theorem basisOverlapFactorMinus_tk {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (k : Fin n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactorMinus hN p q e (.tk k) r₁ r₂ σ =
      overlapMinus hN (e k) r₂ σ - overlapMinus hN r₁ r₂ σ := by rfl

@[simp] theorem basisOverlapFactorMinus_t {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactorMinus hN p q e .t r₁ r₂ σ = overlapMinus hN r₁ r₂ σ - q := by rfl

@[simp] theorem basisOverlapFactorMinus_sk {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (k : Fin n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactorMinus hN p q e (.sk k) r₁ r₂ σ =
      overlapMinus hN (e k) (e k) σ - overlapMinus hN r₁ r₁ σ := by rfl

@[simp] theorem basisOverlapFactorMinus_s {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactorMinus hN p q e .s r₁ r₂ σ = overlapMinus hN r₁ r₁ σ - p := by rfl

/-- Totalized wrapper for `basisOverlapFactorMinus` agreeing for `1 ≤ N` and `0` at `N = 0`. -/
noncomputable def basisOverlapFactorMinusSeq {N S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m)
    (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) : ℝ :=
  if hN : 1 ≤ N then basisOverlapFactorMinus hN p q e idx r₁ r₂ σ else 0

@[simp] theorem basisOverlapFactorMinusSeq_of_one_le {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactorMinusSeq p q e idx r₁ r₂ σ =
      basisOverlapFactorMinus hN p q e idx r₁ r₂ σ := by
  simp [basisOverlapFactorMinusSeq, hN]

theorem abs_basisOverlapFactor_le {N S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m)
    (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    |basisOverlapFactor p q e idx r₁ r₂ σ| ≤ 4 * (S : ℝ) ^ 2 + |p| + |q| := by
  have hb := abs_overlap_le (N := N) (S := S) (n := m)
  cases idx with
  | tkl pair =>
    rw [basisOverlapFactor_tkl]
    linarith [abs_add_le (overlap (e pair.1.1) (e pair.1.2) σ - overlap (e pair.1.1) r₂ σ -
        overlap r₁ (e pair.1.2) σ) (overlap r₁ r₂ σ),
      abs_sub (overlap (e pair.1.1) (e pair.1.2) σ - overlap (e pair.1.1) r₂ σ)
        (overlap r₁ (e pair.1.2) σ),
      abs_sub (overlap (e pair.1.1) (e pair.1.2) σ) (overlap (e pair.1.1) r₂ σ),
      hb (e pair.1.1) (e pair.1.2) σ, hb (e pair.1.1) r₂ σ,
      hb r₁ (e pair.1.2) σ, hb r₁ r₂ σ, abs_nonneg p, abs_nonneg q]
  | tk k =>
    rw [basisOverlapFactor_tk]
    linarith [abs_sub (overlap (e k) r₂ σ) (overlap r₁ r₂ σ),
      hb (e k) r₂ σ, hb r₁ r₂ σ, abs_nonneg p, abs_nonneg q, sq_nonneg (S : ℝ)]
  | t =>
    rw [basisOverlapFactor_t]
    linarith [abs_sub (overlap r₁ r₂ σ) q, hb r₁ r₂ σ, abs_nonneg p, sq_nonneg (S : ℝ)]
  | sk k =>
    rw [basisOverlapFactor_sk]
    linarith [abs_sub (overlap (e k) (e k) σ) (overlap r₁ r₁ σ),
      hb (e k) (e k) σ, hb r₁ r₁ σ, abs_nonneg p, abs_nonneg q, sq_nonneg (S : ℝ)]
  | s =>
    rw [basisOverlapFactor_s]
    linarith [abs_sub (overlap r₁ r₁ σ) p, hb r₁ r₁ σ, abs_nonneg q, sq_nonneg (S : ℝ)]

theorem abs_basisOverlapFactorMinus_le {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    |basisOverlapFactorMinus hN p q e idx r₁ r₂ σ| ≤ 4 * (S : ℝ) ^ 2 + |p| + |q| := by
  have hb := abs_overlapMinus_le (N := N) (S := S) (n := m) hN
  cases idx with
  | tkl pair =>
    rw [basisOverlapFactorMinus_tkl]
    linarith [abs_add_le (overlapMinus hN (e pair.1.1) (e pair.1.2) σ -
        overlapMinus hN (e pair.1.1) r₂ σ - overlapMinus hN r₁ (e pair.1.2) σ)
        (overlapMinus hN r₁ r₂ σ),
      abs_sub (overlapMinus hN (e pair.1.1) (e pair.1.2) σ - overlapMinus hN (e pair.1.1) r₂ σ)
        (overlapMinus hN r₁ (e pair.1.2) σ),
      abs_sub (overlapMinus hN (e pair.1.1) (e pair.1.2) σ) (overlapMinus hN (e pair.1.1) r₂ σ),
      hb (e pair.1.1) (e pair.1.2) σ, hb (e pair.1.1) r₂ σ,
      hb r₁ (e pair.1.2) σ, hb r₁ r₂ σ, abs_nonneg p, abs_nonneg q]
  | tk k =>
    rw [basisOverlapFactorMinus_tk]
    linarith [abs_sub (overlapMinus hN (e k) r₂ σ) (overlapMinus hN r₁ r₂ σ),
      hb (e k) r₂ σ, hb r₁ r₂ σ, abs_nonneg p, abs_nonneg q, sq_nonneg (S : ℝ)]
  | t =>
    rw [basisOverlapFactorMinus_t]
    linarith [abs_sub (overlapMinus hN r₁ r₂ σ) q, hb r₁ r₂ σ, abs_nonneg p, sq_nonneg (S : ℝ)]
  | sk k =>
    rw [basisOverlapFactorMinus_sk]
    linarith [abs_sub (overlapMinus hN (e k) (e k) σ) (overlapMinus hN r₁ r₁ σ),
      hb (e k) (e k) σ, hb r₁ r₁ σ, abs_nonneg p, abs_nonneg q, sq_nonneg (S : ℝ)]
  | s =>
    rw [basisOverlapFactorMinus_s]
    linarith [abs_sub (overlapMinus hN r₁ r₁ σ) p, hb r₁ r₁ σ, abs_nonneg q, sq_nonneg (S : ℝ)]

theorem abs_basisLastSpinFactor_le {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    |basisLastSpinFactor hN p q e idx r₁ r₂ σ| ≤ 4 * (S : ℝ) ^ 2 + |p| + |q| := by
  have hb := abs_lastSpinProd_le (N := N) (S := S) (n := m) hN
  cases idx with
  | tkl pair =>
    rw [basisLastSpinFactor_tkl]
    linarith [abs_add_le (lastSpinProd hN (e pair.1.1) (e pair.1.2) σ -
        lastSpinProd hN (e pair.1.1) r₂ σ - lastSpinProd hN r₁ (e pair.1.2) σ)
        (lastSpinProd hN r₁ r₂ σ),
      abs_sub (lastSpinProd hN (e pair.1.1) (e pair.1.2) σ - lastSpinProd hN (e pair.1.1) r₂ σ)
        (lastSpinProd hN r₁ (e pair.1.2) σ),
      abs_sub (lastSpinProd hN (e pair.1.1) (e pair.1.2) σ) (lastSpinProd hN (e pair.1.1) r₂ σ),
      hb (e pair.1.1) (e pair.1.2) σ, hb (e pair.1.1) r₂ σ,
      hb r₁ (e pair.1.2) σ, hb r₁ r₂ σ, abs_nonneg p, abs_nonneg q]
  | tk k =>
    rw [basisLastSpinFactor_tk]
    linarith [abs_sub (lastSpinProd hN (e k) r₂ σ) (lastSpinProd hN r₁ r₂ σ),
      hb (e k) r₂ σ, hb r₁ r₂ σ, abs_nonneg p, abs_nonneg q, sq_nonneg (S : ℝ)]
  | t =>
    rw [basisLastSpinFactor_t]
    linarith [abs_sub (lastSpinProd hN r₁ r₂ σ) q, hb r₁ r₂ σ, abs_nonneg p, sq_nonneg (S : ℝ)]
  | sk k =>
    rw [basisLastSpinFactor_sk]
    linarith [abs_sub (lastSpinProd hN (e k) (e k) σ) (lastSpinProd hN r₁ r₁ σ),
      hb (e k) (e k) σ, hb r₁ r₁ σ, abs_nonneg p, abs_nonneg q, sq_nonneg (S : ℝ)]
  | s =>
    rw [basisLastSpinFactor_s]
    linarith [abs_sub (lastSpinProd hN r₁ r₁ σ) p, hb r₁ r₁ σ, abs_nonneg q, sq_nonneg (S : ℝ)]

/-- Exact truncation identity
$U_v - U^-_v = \frac{\epsilon(v) + \mathrm{basisTargetConst}\;p\;q\;\mathrm{idx}}{N}$. -/
theorem basisOverlapFactor_sub_minus {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactor p q e idx r₁ r₂ σ - basisOverlapFactorMinus hN p q e idx r₁ r₂ σ =
      (basisLastSpinFactor hN p q e idx r₁ r₂ σ + basisTargetConst p q idx) / (N : ℝ) := by
  cases idx <;> simp only [basisOverlapFactor_tkl, basisOverlapFactor_tk, basisOverlapFactor_t,
    basisOverlapFactor_sk, basisOverlapFactor_s, basisOverlapFactorMinus_tkl,
    basisOverlapFactorMinus_tk, basisOverlapFactorMinus_t, basisOverlapFactorMinus_sk,
    basisOverlapFactorMinus_s, basisLastSpinFactor_tkl, basisLastSpinFactor_tk,
    basisLastSpinFactor_t, basisLastSpinFactor_sk, basisLastSpinFactor_s,
    basisTargetConst_tkl, basisTargetConst_tk, basisTargetConst_t, basisTargetConst_sk,
    basisTargetConst_s, overlapMinus_def] <;> ring

/-- `basisOverlapFactorMinus` depends only on the first $N - 1$ sites. -/
theorem basisOverlapFactorMinus_eq_of_eq_init {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (idx : BasisIdx n) (r₁ r₂ : Fin m) {σ τ : Fin m → Config N S}
    (hinit : ∀ r : Fin m, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) :
    basisOverlapFactorMinus hN p q e idx r₁ r₂ σ =
      basisOverlapFactorMinus hN p q e idx r₁ r₂ τ := by
  cases idx <;> simp only [basisOverlapFactorMinus_tkl, basisOverlapFactorMinus_tk,
    basisOverlapFactorMinus_t, basisOverlapFactorMinus_sk, basisOverlapFactorMinus_s,
    overlapMinus_eq_of_eq_init hN _ _ hinit]

/-- `basisOverlapFactor` depends only on the coordinates `r₁`, `r₂`, and `range e`. -/
theorem basisOverlapFactor_eq_of_comp {N S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m)
    (idx : BasisIdx n) {r₁ r₂ : Fin m} (σ τ : Fin m → Config N S)
    (h1 : σ r₁ = τ r₁) (h2 : σ r₂ = τ r₂) (he : ∀ k : Fin n, σ (e k) = τ (e k)) :
    basisOverlapFactor p q e idx r₁ r₂ σ = basisOverlapFactor p q e idx r₁ r₂ τ := by
  cases idx <;> simp only [basisOverlapFactor_tkl, basisOverlapFactor_tk, basisOverlapFactor_t,
    basisOverlapFactor_sk, basisOverlapFactor_s, overlap_def, h1, h2, he]

/-- Canonical expansion of `basisOverlapFactor` / `basisOverlapFactorMinus` into signed centered
overlaps `(coef, (a, b))`. -/
def basisOverlapTerms {n m : ℕ} (e : Fin n ↪ Fin m) (idx : BasisIdx n) (r₁ r₂ : Fin m) :
    List (ℝ × (Fin m × Fin m)) :=
  match idx with
  | .tkl pair =>
    [(1, (e pair.1.1, e pair.1.2)), (-1, (e pair.1.1, r₂)), (-1, (r₁, e pair.1.2)), (1, (r₁, r₂))]
  | .tk k => [(1, (e k, r₂)), (-1, (r₁, r₂))]
  | .t => [(1, (r₁, r₂))]
  | .sk k => [(1, (e k, e k)), (-1, (r₁, r₁))]
  | .s => [(1, (r₁, r₁))]

private lemma basisOverlapFactor_eq_sum_terms {N S n m : ℕ} (β D h : ℝ)
    (e : Fin n ↪ Fin m) (idx : BasisIdx n) {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂)
    (hr₁ : r₁ ∉ Set.range e) (hr₂ : r₂ ∉ Set.range e) (σ : Fin m → Config N S) :
    basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h) e idx r₁ r₂ σ =
      ∑ j : Fin (basisOverlapTerms e idx r₁ r₂).length,
        ((basisOverlapTerms e idx r₁ r₂).get j).1 *
          (overlap ((basisOverlapTerms e idx r₁ r₂).get j).2.1
              ((basisOverlapTerms e idx r₁ r₂).get j).2.2 σ -
            targetOverlap S β D h ((basisOverlapTerms e idx r₁ r₂).get j).2.1
              ((basisOverlapTerms e idx r₁ r₂).get j).2.2) := by
  have hne1 : ∀ k : Fin n, r₁ ≠ e k := fun k hk ↦ hr₁ ⟨k, hk.symm⟩
  have hne2 : ∀ k : Fin n, e k ≠ r₂ := fun k hk ↦ hr₂ ⟨k, hk⟩
  cases idx with
  | tkl pair =>
    have hkl : e pair.1.1 ≠ e pair.1.2 := e.injective.ne pair.2.ne
    change _ = ∑ j : Fin 4, _
    rw [Fin.sum_univ_four]
    simp only [basisOverlapFactor_tkl, basisOverlapTerms, List.get_eq_getElem,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 by rfl,
      List.getElem_cons_zero, List.getElem_cons_succ,
      targetOverlap_of_ne S β D h hkl, targetOverlap_of_ne S β D h (hne2 pair.1.1),
      targetOverlap_of_ne S β D h (hne1 pair.1.2), targetOverlap_of_ne S β D h hr]
    ring
  | tk k =>
    change _ = ∑ j : Fin 2, _
    rw [Fin.sum_univ_two]
    simp only [basisOverlapFactor_tk, basisOverlapTerms, List.get_eq_getElem,
      Fin.isValue, Fin.val_zero, Fin.val_one,
      List.getElem_cons_zero, List.getElem_cons_succ,
      targetOverlap_of_ne S β D h (hne2 k), targetOverlap_of_ne S β D h hr]
    ring
  | t =>
    change _ = ∑ j : Fin 1, _
    rw [Fin.sum_univ_one]
    simp only [basisOverlapFactor_t, basisOverlapTerms, List.get_eq_getElem,
      Fin.isValue, Fin.val_zero, List.getElem_cons_zero,
      targetOverlap_of_ne S β D h hr]
    ring
  | sk k =>
    change _ = ∑ j : Fin 2, _
    rw [Fin.sum_univ_two]
    simp only [basisOverlapFactor_sk, basisOverlapTerms, List.get_eq_getElem,
      Fin.isValue, Fin.val_zero, Fin.val_one,
      List.getElem_cons_zero, List.getElem_cons_succ, targetOverlap_self]
    ring
  | s =>
    change _ = ∑ j : Fin 1, _
    rw [Fin.sum_univ_one]
    simp only [basisOverlapFactor_s, basisOverlapTerms, List.get_eq_getElem,
      Fin.isValue, Fin.val_zero, List.getElem_cons_zero, targetOverlap_self]
    ring

private lemma basisOverlapFactorMinus_eq_sum_terms {N S n m : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (e : Fin n ↪ Fin m) (idx : BasisIdx n) {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂)
    (hr₁ : r₁ ∉ Set.range e) (hr₂ : r₂ ∉ Set.range e) (σ : Fin m → Config N S) :
    basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h) e idx r₁ r₂ σ =
      ∑ j : Fin (basisOverlapTerms e idx r₁ r₂).length,
        ((basisOverlapTerms e idx r₁ r₂).get j).1 *
          (overlapMinus hN ((basisOverlapTerms e idx r₁ r₂).get j).2.1
              ((basisOverlapTerms e idx r₁ r₂).get j).2.2 σ -
            targetOverlap S β D h ((basisOverlapTerms e idx r₁ r₂).get j).2.1
              ((basisOverlapTerms e idx r₁ r₂).get j).2.2) := by
  have hne1 : ∀ k : Fin n, r₁ ≠ e k := fun k hk ↦ hr₁ ⟨k, hk.symm⟩
  have hne2 : ∀ k : Fin n, e k ≠ r₂ := fun k hk ↦ hr₂ ⟨k, hk⟩
  cases idx with
  | tkl pair =>
    have hkl : e pair.1.1 ≠ e pair.1.2 := e.injective.ne pair.2.ne
    change _ = ∑ j : Fin 4, _
    rw [Fin.sum_univ_four]
    simp only [basisOverlapFactorMinus_tkl, basisOverlapTerms, List.get_eq_getElem,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).1 = 3 by rfl,
      List.getElem_cons_zero, List.getElem_cons_succ,
      targetOverlap_of_ne S β D h hkl, targetOverlap_of_ne S β D h (hne2 pair.1.1),
      targetOverlap_of_ne S β D h (hne1 pair.1.2), targetOverlap_of_ne S β D h hr]
    ring
  | tk k =>
    change _ = ∑ j : Fin 2, _
    rw [Fin.sum_univ_two]
    simp only [basisOverlapFactorMinus_tk, basisOverlapTerms, List.get_eq_getElem,
      Fin.isValue, Fin.val_zero, Fin.val_one,
      List.getElem_cons_zero, List.getElem_cons_succ,
      targetOverlap_of_ne S β D h (hne2 k), targetOverlap_of_ne S β D h hr]
    ring
  | t =>
    change _ = ∑ j : Fin 1, _
    rw [Fin.sum_univ_one]
    simp only [basisOverlapFactorMinus_t, basisOverlapTerms, List.get_eq_getElem,
      Fin.isValue, Fin.val_zero, List.getElem_cons_zero,
      targetOverlap_of_ne S β D h hr]
    ring
  | sk k =>
    change _ = ∑ j : Fin 2, _
    rw [Fin.sum_univ_two]
    simp only [basisOverlapFactorMinus_sk, basisOverlapTerms, List.get_eq_getElem,
      Fin.isValue, Fin.val_zero, Fin.val_one,
      List.getElem_cons_zero, List.getElem_cons_succ, targetOverlap_self]
    ring
  | s =>
    change _ = ∑ j : Fin 1, _
    rw [Fin.sum_univ_one]
    simp only [basisOverlapFactorMinus_s, basisOverlapTerms, List.get_eq_getElem,
      Fin.isValue, Fin.val_zero, List.getElem_cons_zero, targetOverlap_self]
    ring

/-! ### 2. Mixed Product Bounds and Cavity Approximations for Basis Factors -/

private lemma prod_coe_sort_eq_prod_toList {α : Type*} (s : Finset α) (g : ↥s → ℝ) :
    (∏ v : ↥s, g v) = ∏ v : Fin s.attach.toList.length, g (s.attach.toList.get v) := by
  classical
  have himg : (Finset.univ : Finset (Fin s.attach.toList.length)).image
      (fun v ↦ s.attach.toList.get v) = (Finset.univ : Finset ↥s) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact List.mem_iff_get.mp (Finset.mem_toList.mpr (Finset.mem_attach s x))
  conv_lhs => rw [← himg]
  rw [Finset.prod_image]
  intro a _ b _ hab
  exact (List.Nodup.get_inj_iff (Finset.nodup_toList _)).mp hab

private lemma prod_ofFn_eq {α : Type*} {m : ℕ} (g : Fin m → α) (F : α → ℝ) :
    (∏ v : Fin m, F (g v)) = ∏ v : Fin (List.ofFn g).length, F ((List.ofFn g).get v) := by
  refine (Finset.prod_equiv (finCongr List.length_ofFn) (fun _ ↦ by simp) (fun v _ ↦ ?_)).symm
  simp only [List.get_eq_getElem, List.getElem_ofFn, finCongr_apply]; rfl

private noncomputable def basisMixedPairList {n m : ℕ} {ι : Type*} (s : Finset ι)
    (e : ι → Fin n ↪ Fin m) (idx : ι → BasisIdx n) (r₁ r₂ : ι → Fin m)
    (c : (v : s) → Fin (basisOverlapTerms (e v.1) (idx v.1) (r₁ v.1) (r₂ v.1)).length) :
    List (Fin m × Fin m) :=
  List.ofFn fun v : Fin s.attach.toList.length ↦
    ((basisOverlapTerms (e (s.attach.toList.get v).1) (idx (s.attach.toList.get v).1)
        (r₁ (s.attach.toList.get v).1) (r₂ (s.attach.toList.get v).1)).get
      (c (s.attach.toList.get v))).2

private lemma length_basisMixedPairList {n m : ℕ} {ι : Type*} (s : Finset ι)
    (e : ι → Fin n ↪ Fin m) (idx : ι → BasisIdx n) (r₁ r₂ : ι → Fin m)
    (c : (v : s) → Fin (basisOverlapTerms (e v.1) (idx v.1) (r₁ v.1) (r₂ v.1)).length) :
    (basisMixedPairList s e idx r₁ r₂ c).length = s.card := by
  simp [basisMixedPairList]

private lemma prod_basisOverlapTerms_expand {N S n m : ℕ} (β D h : ℝ)
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (B : (Fin m → Config N S) → ℝ) (hN : 1 ≤ N) (σ : Fin m → Config N S) :
    B σ *
        (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
          (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
        (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
          (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ) =
      ∑ c : ((v : s₁) → Fin (basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).length) ×
            ((v : s₂) → Fin (basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).length),
        ((∏ v : s₁,
            ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get (c.1 v)).1) *
            (∏ v : s₂,
              ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get (c.2 v)).1)) *
          (B σ *
            (∏ v : Fin (basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).length,
              (overlapMinus hN ((basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).1
                  ((basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).2 σ -
                targetOverlap S β D h ((basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).1
                  ((basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).2)) *
            (∏ v : Fin (basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).length,
              (overlap ((basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).1
                  ((basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).2 σ -
                targetOverlap S β D h ((basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).1
                  ((basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).2))) := by
  have hp1 : (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
      (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) =
      ∑ c₁ : (v : s₁) → Fin (basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).length,
        (∏ v : s₁, ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get (c₁ v)).1) *
          (∏ v : Fin (basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c₁).length,
            (overlapMinus hN ((basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c₁).get v).1
                ((basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c₁).get v).2 σ -
              targetOverlap S β D h ((basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c₁).get v).1
                ((basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c₁).get v).2)) := by
    rw [← Finset.prod_coe_sort s₁]
    have hcongr : (∏ v : s₁, basisOverlapFactorMinus hN (fixedPointP S β D h)
        (fixedPointQ S β D h) (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1) σ) =
        ∏ v : s₁, ∑ j : Fin (basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).length,
          ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get j).1 *
            (overlapMinus hN
                ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get j).2.1
                ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get j).2.2 σ -
              targetOverlap S β D h
                ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get j).2.1
                ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get j).2.2) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      exact basisOverlapFactorMinus_eq_sum_terms hN β D h (e₁ v.1) (idx₁ v.1)
        (hr₁_ne v.1 v.2) (hr₁_n1 v.1 v.2) (hr₁_n2 v.1 v.2) σ
    rw [hcongr, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [prod_coe_sort_eq_prod_toList]
    exact prod_ofFn_eq
      (fun v : Fin s₁.attach.toList.length ↦
        ((basisOverlapTerms (e₁ (s₁.attach.toList.get v).1) (idx₁ (s₁.attach.toList.get v).1)
            (r₁₁ (s₁.attach.toList.get v).1) (r₁₂ (s₁.attach.toList.get v).1)).get
          (c₁ (s₁.attach.toList.get v))).2)
      (fun ab : Fin m × Fin m ↦ overlapMinus hN ab.1 ab.2 σ - targetOverlap S β D h ab.1 ab.2)
  have hp2 : (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
      (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ) =
      ∑ c₂ : (v : s₂) → Fin (basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).length,
        (∏ v : s₂, ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get (c₂ v)).1) *
          (∏ v : Fin (basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c₂).length,
            (overlap ((basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c₂).get v).1
                ((basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c₂).get v).2 σ -
              targetOverlap S β D h ((basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c₂).get v).1
                ((basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c₂).get v).2)) := by
    rw [← Finset.prod_coe_sort s₂]
    have hcongr : (∏ v : s₂, basisOverlapFactor (fixedPointP S β D h)
        (fixedPointQ S β D h) (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1) σ) =
        ∏ v : s₂, ∑ j : Fin (basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).length,
          ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get j).1 *
            (overlap
                ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get j).2.1
                ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get j).2.2 σ -
              targetOverlap S β D h
                ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get j).2.1
                ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get j).2.2) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      exact basisOverlapFactor_eq_sum_terms β D h (e₂ v.1) (idx₂ v.1)
        (hr₂_ne v.1 v.2) (hr₂_n1 v.1 v.2) (hr₂_n2 v.1 v.2) σ
    rw [hcongr, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [prod_coe_sort_eq_prod_toList]
    exact prod_ofFn_eq
      (fun v : Fin s₂.attach.toList.length ↦
        ((basisOverlapTerms (e₂ (s₂.attach.toList.get v).1) (idx₂ (s₂.attach.toList.get v).1)
            (r₂₁ (s₂.attach.toList.get v).1) (r₂₂ (s₂.attach.toList.get v).1)).get
          (c₂ (s₂.attach.toList.get v))).2)
      (fun ab : Fin m × Fin m ↦ overlap ab.1 ab.2 σ - targetOverlap S β D h ab.1 ab.2)
  rw [mul_assoc, hp1, hp2, Finset.sum_mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  ring

private lemma prod_list_append {α : Type*} (l₁ l₂ : List α) (f : α → ℝ) :
    (∏ v : Fin (l₁ ++ l₂).length, f ((l₁ ++ l₂).get v)) =
      (∏ v : Fin l₁.length, f (l₁.get v)) * (∏ v : Fin l₂.length, f (l₂.get v)) := by
  have h1 : (∏ v : Fin (l₁ ++ l₂).length, f ((l₁ ++ l₂).get v)) =
      ∏ v : Fin (l₁.length + l₂.length),
        f ((l₁ ++ l₂).get (finCongr List.length_append.symm v)) :=
    (Finset.prod_equiv (finCongr List.length_append.symm)
      (fun _ ↦ by simp) (fun _ _ ↦ rfl)).symm
  rw [h1, Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun v _ ↦ ?_
  · simp [List.get_eq_getElem, List.getElem_append_left v.isLt]
  · simp [List.get_eq_getElem, List.getElem_append_right]

private lemma prod_basisOverlapTerms_expand_lists {N S n m : ℕ} (β D h : ℝ)
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (mp₀ p₀ : List (Fin m × Fin m)) (B : (Fin m → Config N S) → ℝ)
    (hN : 1 ≤ N) (σ : Fin m → Config N S) :
    (B σ *
        (∏ v : Fin mp₀.length,
          (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 σ -
            targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
        (∏ v : Fin p₀.length,
          (overlap (p₀.get v).1 (p₀.get v).2 σ -
            targetOverlap S β D h (p₀.get v).1 (p₀.get v).2))) *
        (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
          (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
        (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
          (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ) =
      ∑ c : ((v : s₁) → Fin (basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).length) ×
            ((v : s₂) → Fin (basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).length),
        ((∏ v : s₁,
            ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get (c.1 v)).1) *
            (∏ v : s₂,
              ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get (c.2 v)).1)) *
          (B σ *
            (∏ v : Fin (mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).length,
              (overlapMinus hN ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).1
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).2 σ -
                targetOverlap S β D h
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).1
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).2)) *
            (∏ v : Fin (p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).length,
              (overlap ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).1
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).2 σ -
                targetOverlap S β D h
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).1
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).2))) := by
  let B' : (Fin m → Config N S) → ℝ := fun τ ↦
    B τ *
      (∏ v : Fin mp₀.length,
        (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 τ -
          targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
      (∏ v : Fin p₀.length,
        (overlap (p₀.get v).1 (p₀.get v).2 τ -
          targetOverlap S β D h (p₀.get v).1 (p₀.get v).2))
  rw [prod_basisOverlapTerms_expand β D h s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2
    e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2 B' hN σ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [prod_list_append mp₀ (basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1)
      (fun ab ↦ overlapMinus hN ab.1 ab.2 σ - targetOverlap S β D h ab.1 ab.2),
    prod_list_append p₀ (basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2)
      (fun ab ↦ overlap ab.1 ab.2 σ - targetOverlap S β D h ab.1 ab.2)]
  dsimp only [B']
  ring

private lemma isOrderNO_nuT_abs_overlap_basis_mixed {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (mp₀ p₀ : List (Fin m × Fin m))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v : Fin mp₀.length,
              (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 σ -
                targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
            (∏ v : Fin p₀.length,
              (overlap (p₀.get v).1 (p₀.get v).2 σ -
                targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
            (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ))| ≤
        K * (N : ℝ) ^ (-((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) : ℝ) / 2) := by
  classical
  let CIdx := ((v : s₁) → Fin (basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).length) ×
    ((v : s₂) → Fin (basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).length)
  have hterm : ∀ c : CIdx, ∃ K ≥ 0, ∀ (N : ℕ) (hN : 1 ≤ N) (t : ℝ), 0 ≤ t → t ≤ 1 →
      |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v : Fin (mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).length,
              (overlapMinus hN ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).1
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).2 σ -
                targetOverlap S β D h
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).1
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).2)) *
            (∏ v : Fin (p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).length,
              (overlap ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).1
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).2 σ -
                targetOverlap S β D h
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).1
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).2)))| ≤
        K * (N : ℝ) ^ (-((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) : ℝ) / 2) := fun c ↦ by
    obtain ⟨K, hK, hbd⟩ := isOrderNO_nuT_abs_bdd_mul_prod_minus_and_prod_sub (S := S) (n := m)
      D h hβ0 hβ (mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1)
      (p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2) B C hC
    refine ⟨K, hK, fun N hN t ht0 ht1 ↦ (hbd N hN t ht0 ht1).trans_eq ?_⟩
    rw [List.length_append, List.length_append, length_basisMixedPairList,
      length_basisMixedPairList,
      show mp₀.length + s₁.card + (p₀.length + s₂.card) =
        mp₀.length + p₀.length + s₁.card + s₂.card by omega]
  choose Kc hKc_nn hKc_bd using hterm
  let coef : CIdx → ℝ := fun c ↦
    |(∏ v : s₁, ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get (c.1 v)).1) *
      (∏ v : s₂, ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get (c.2 v)).1)|
  refine ⟨∑ c : CIdx, coef c * Kc c,
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (abs_nonneg _) (hKc_nn c),
    fun N hN t ht0 ht1 ↦ ?_⟩
  have hexp : (fun σ : Fin m → Config N S ↦
        B N σ *
          (∏ v : Fin mp₀.length,
            (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 σ -
              targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
          (∏ v : Fin p₀.length,
            (overlap (p₀.get v).1 (p₀.get v).2 σ -
              targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
          (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
          (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) =
      fun σ ↦ ∑ c : CIdx,
        ((∏ v : s₁, ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get (c.1 v)).1) *
            (∏ v : s₂,
              ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get (c.2 v)).1)) *
          (B N σ *
            (∏ v : Fin (mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).length,
              (overlapMinus hN ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).1
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).2 σ -
                targetOverlap S β D h
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).1
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).2)) *
            (∏ v : Fin (p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).length,
              (overlap ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).1
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).2 σ -
                targetOverlap S β D h
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).1
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).2))) :=
    funext fun σ ↦ prod_basisOverlapTerms_expand_lists β D h s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1
      hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2 mp₀ p₀ (B N) hN σ
  rw [hexp, nuT_finset_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ c : CIdx, |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t _|
      = ∑ c : CIdx, coef c *
          |nuT hN β D h (fixedPointP S β D h) (fixedPointQ S β D h) t _| := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [nuT_const_mul, abs_mul]
    _ ≤ ∑ c : CIdx, coef c *
          (Kc c * (N : ℝ) ^ (-((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) : ℝ) / 2)) :=
          Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left (hKc_bd c N hN t ht0 ht1) (abs_nonneg _)
    _ = (∑ c : CIdx, coef c * Kc c) *
          (N : ℝ) ^ (-((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) : ℝ) / 2) := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]

/-- Multi-factor `isOrderNO` bound for bounded products containing centered truncated overlaps
$R^- - Q$, centered full overlaps $R - Q$, `basisOverlapFactorMinus` (`U^-_v`), and
`basisOverlapFactor` (`U_v`). -/
theorem isOrderNO_nu_abs_overlap_basis_mixed {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (mp₀ p₀ : List (Fin m × Fin m))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v : Fin mp₀.length,
              (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 σ -
                targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
            (∏ v : Fin p₀.length,
              (overlap (p₀.get v).1 (p₀.get v).2 σ -
                targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
            (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ))
      else 0) := by
  obtain ⟨K, hK, hbd⟩ := isOrderNO_nuT_abs_overlap_basis_mixed (S := S) (n := n) (m := m) D h
    hβ0 hβ s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2
    mp₀ p₀ B C hC
  refine ⟨K, hK, fun N hN ↦ ?_⟩
  simp only [hN, ↓reduceDIte]
  simpa only [nuT_one_eq_nu] using hbd N hN 1 zero_le_one le_rfl

/-- Multi-factor `isOrderNO` bound for bounded products of `basisOverlapFactorMinus` (`U^-_v`)
and `basisOverlapFactor` (`U_v`). -/
theorem isOrderNO_nu_abs_prod_basis_mixed {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((s₁.card + s₂.card : ℕ) : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ))
      else 0) := by
  have h1 := isOrderNO_nu_abs_overlap_basis_mixed (S := S) (n := n) (m := m) D h hβ0 hβ
    s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2 [] []
    B C hC
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (by simpa using h1)
  simp only [hN, ↓reduceDIte]

private lemma isOrderNO_overlap_basis_mixed_linear {S n m : ℕ} (β D h : ℝ)
    {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (mp₀ p₀ : List (Fin m × Fin m)) (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (L : ∀ N : ℕ, 1 ≤ N → ((Fin m → Config N S) → ℝ) → ℝ)
    (hL_sum : ∀ (N : ℕ) (hN : 1 ≤ N)
      (f : ((v : s₁) → Fin (basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).length) ×
          ((v : s₂) → Fin (basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).length) →
          (Fin m → Config N S) → ℝ),
      L N hN (fun σ ↦ ∑ a, f a σ) = ∑ a, L N hN (f a))
    (hL_mul : ∀ (N : ℕ) (hN : 1 ≤ N) (c : ℝ) (f : (Fin m → Config N S) → ℝ),
      L N hN (fun σ ↦ c * f σ) = c * L N hN f)
    (k : ℝ)
    (hterm : ∀ (mp p : List (Fin m × Fin m)),
      mp.length + p.length = mp₀.length + p₀.length + s₁.card + s₂.card →
      isOrderNO k (fun N ↦
        if hN : 1 ≤ N then
          L N hN (fun σ ↦ B N σ *
            (∏ v : Fin mp.length,
              (overlapMinus hN (mp.get v).1 (mp.get v).2 σ -
                targetOverlap S β D h (mp.get v).1 (mp.get v).2)) *
            (∏ v : Fin p.length,
              (overlap (p.get v).1 (p.get v).2 σ -
                targetOverlap S β D h (p.get v).1 (p.get v).2)))
        else 0)) :
    isOrderNO k (fun N ↦
      if hN : 1 ≤ N then
        L N hN (fun σ ↦ B N σ *
          (∏ v : Fin mp₀.length,
            (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 σ -
              targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
          (∏ v : Fin p₀.length,
            (overlap (p₀.get v).1 (p₀.get v).2 σ -
              targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
          (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
          (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ))
      else 0) := by
  let CIdx := ((v : s₁) → Fin (basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).length) ×
    ((v : s₂) → Fin (basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).length)
  have hsum := isOrderNO_sum (Finset.univ : Finset CIdx) fun c _ ↦
    isOrderNO_const_mul
      ((∏ v : s₁, ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get (c.1 v)).1) *
        (∏ v : s₂, ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get (c.2 v)).1))
      (hterm (mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1)
        (p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2)
        (by
          rw [List.length_append, List.length_append, length_basisMixedPairList,
            length_basisMixedPairList]
          omega))
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hsum
  simp only [hN, ↓reduceDIte]
  have hexp : (fun σ : Fin m → Config N S ↦
        B N σ *
          (∏ v : Fin mp₀.length,
            (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 σ -
              targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
          (∏ v : Fin p₀.length,
            (overlap (p₀.get v).1 (p₀.get v).2 σ -
              targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
          (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
          (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) =
      fun σ ↦ ∑ c : CIdx,
        ((∏ v : s₁, ((basisOverlapTerms (e₁ v.1) (idx₁ v.1) (r₁₁ v.1) (r₁₂ v.1)).get (c.1 v)).1) *
            (∏ v : s₂,
              ((basisOverlapTerms (e₂ v.1) (idx₂ v.1) (r₂₁ v.1) (r₂₂ v.1)).get (c.2 v)).1)) *
          (B N σ *
            (∏ v : Fin (mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).length,
              (overlapMinus hN ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).1
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).2 σ -
                targetOverlap S β D h
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).1
                  ((mp₀ ++ basisMixedPairList s₁ e₁ idx₁ r₁₁ r₁₂ c.1).get v).2)) *
            (∏ v : Fin (p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).length,
              (overlap ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).1
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).2 σ -
                targetOverlap S β D h
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).1
                  ((p₀ ++ basisMixedPairList s₂ e₂ idx₂ r₂₁ r₂₂ c.2).get v).2))) :=
    funext fun σ ↦ prod_basisOverlapTerms_expand_lists β D h s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1
      hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2 mp₀ p₀ (B N) hN σ
  rw [hexp, hL_sum]
  refine Finset.sum_congr rfl fun c _ ↦ (hL_mul _ _ _ _).symm

/-- First-order cavity approximation for bounded products containing centered truncated overlaps
$R^- - Q$, centered full overlaps $R - Q$, `basisOverlapFactorMinus` (`U^-_v`), and
`basisOverlapFactor` (`U_v`). -/
theorem prop_approx_first_overlap_basis_mixed_bdd {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (mp₀ p₀ : List (Fin m × Fin m))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) + 1 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        let f : (Fin m → Config N S) → ℝ := fun σ ↦ B N σ *
          (∏ v : Fin mp₀.length,
            (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 σ -
              targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
          (∏ v : Fin p₀.length,
            (overlap (p₀.get v).1 (p₀.get v).2 σ -
              targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
          (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
          (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)
        nu0 hN β D h f - nu β D h f
      else 0) := by
  classical
  exact isOrderNO_overlap_basis_mixed_linear β D h s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2
    e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2 mp₀ p₀ B (fun N hN f ↦ nu0 hN β D h f - nu β D h f)
    (fun N hN f ↦ by
      rw [nu0_finset_sum, nu_finset_sum, ← Finset.sum_sub_distrib])
    (fun N hN c f ↦ by rw [nu0_const_mul, nu_const_mul, mul_sub])
    ((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) + 1 : ℝ) fun mp p hlen ↦ by
      have h1 := prop_approx_first_mixed_bdd (S := S) (n := m) D h hβ0 hβ mp p B C hC
      rwa [hlen] at h1

/-- First-order cavity approximation for bounded products of `basisOverlapFactorMinus` (`U^-_v`)
and `basisOverlapFactor` (`U_v`). -/
theorem prop_approx_first_basis_mixed_bdd {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((s₁.card + s₂.card : ℕ) + 1 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        let f : (Fin m → Config N S) → ℝ := fun σ ↦ B N σ *
          (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
          (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)
        nu0 hN β D h f - nu β D h f
      else 0) := by
  have h1 := prop_approx_first_overlap_basis_mixed_bdd (S := S) (n := n) (m := m) D h hβ0 hβ
    s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2 [] []
    B C hC
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (by simpa using h1)
  simp only [hN, ↓reduceDIte]

/-- Second-order cavity approximation for bounded products containing centered truncated overlaps
$R^- - Q$, centered full overlaps $R - Q$, `basisOverlapFactorMinus` (`U^-_v`), and
`basisOverlapFactor` (`U_v`). -/
theorem prop_approx_second_overlap_basis_mixed_bdd {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (mp₀ p₀ : List (Fin m × Fin m))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) + 2 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        let f : (Fin m → Config N S) → ℝ := fun σ ↦ B N σ *
          (∏ v : Fin mp₀.length,
            (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 σ -
              targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
          (∏ v : Fin p₀.length,
            (overlap (p₀.get v).1 (p₀.get v).2 σ -
              targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
          (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
          (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)
        nu0 hN β D h f + nu0Deriv hN β D h f - nu β D h f
      else 0) := by
  classical
  exact isOrderNO_overlap_basis_mixed_linear β D h s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2
    e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2 mp₀ p₀ B
    (fun N hN f ↦ nu0 hN β D h f + nu0Deriv hN β D h f - nu β D h f)
    (fun N hN f ↦ by
      rw [nu0_finset_sum, nu0Deriv_finset_sum, nu_finset_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib])
    (fun N hN c f ↦ by rw [nu0_const_mul, nu0Deriv_const_mul, nu_const_mul]; ring)
    ((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) + 2 : ℝ) fun mp p hlen ↦ by
      have h1 := prop_approx_second_mixed_bdd (S := S) (n := m) D h hβ0 hβ mp p B C hC
      rwa [hlen] at h1

/-- Second-order cavity approximation for bounded products of `basisOverlapFactorMinus` (`U^-_v`)
and `basisOverlapFactor` (`U_v`). -/
theorem prop_approx_second_basis_mixed_bdd {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((s₁.card + s₂.card : ℕ) + 2 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        let f : (Fin m → Config N S) → ℝ := fun σ ↦ B N σ *
          (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
          (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)
        nu0 hN β D h f + nu0Deriv hN β D h f - nu β D h f
      else 0) := by
  have h1 := prop_approx_second_overlap_basis_mixed_bdd (S := S) (n := n) (m := m) D h hβ0 hβ
    s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2 [] []
    B C hC
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (by simpa using h1)
  simp only [hN, ↓reduceDIte]

/-- Re-converting an arbitrary subset `s` of freshly-allocated `basisOverlapFactor` factors back
into `nuDisorderReplica` of the corresponding `basisEvalGen` product. -/
theorem nu_prod_basisOverlapFactor_eq_nuDisorderReplica {N S n : ℕ} (β D h p q : ℝ)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length)) :
    let e : Fin n ↪ Fin (n + 2 * factors.length) := Fin.castAddEmb (2 * factors.length)
    let r₁ : Fin factors.length → Fin (n + 2 * factors.length) :=
      fun v ↦ ⟨n + 2 * v.1, by omega⟩
    let r₂ : Fin factors.length → Fin (n + 2 * factors.length) :=
      fun v ↦ ⟨n + 2 * v.1 + 1, by omega⟩
    nu (N := N) (S := S) β D h
        (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
          ∏ v ∈ s, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ) =
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin n → Config N S) ↦
          ∏ v ∈ s, basisEvalGen β D h p q (factors.get v) g σ) := by
  dsimp only
  rw [nuDisorderReplica_def, nu_def]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  let e : Fin n ↪ Fin (n + 2 * factors.length) := Fin.castAddEmb (2 * factors.length)
  let r₁ : Fin factors.length → Fin (n + 2 * factors.length) :=
    fun v ↦ ⟨n + 2 * v.1, by omega⟩
  let r₂ : Fin factors.length → Fin (n + 2 * factors.length) :=
    fun v ↦ ⟨n + 2 * v.1 + 1, by omega⟩
  have hr_ne : ∀ v : Fin factors.length, r₁ v ≠ r₂ v := fun v hv ↦ by
    have := congrArg Fin.val hv; dsimp [r₁, r₂] at this; omega
  have hr₁_not : ∀ v : Fin factors.length, r₁ v ∉ Set.range e := fun v ⟨k, hk⟩ ↦ by
    have := congrArg Fin.val hk; dsimp [e, r₁] at this; omega
  have hr₂_not : ∀ v : Fin factors.length, r₂ v ∉ Set.range e := fun v ⟨k, hk⟩ ↦ by
    have := congrArg Fin.val hk; dsimp [e, r₂] at this; omega
  have hstep : ∀ (s₁ s₂ : Finset (Fin factors.length)), Disjoint s₁ s₂ →
      quenchedExpect β D h g (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
          (∏ v ∈ s₁, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ) *
            (∏ v ∈ s₂, basisEvalGen β D h p q (factors.get v) g (σ ∘ e))) =
        quenchedExpect β D h g (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
          ∏ v ∈ s₁ ∪ s₂, basisEvalGen β D h p q (factors.get v) g (σ ∘ e)) := by
    intro s₁
    induction s₁ using Finset.induction_on with
    | empty =>
      intro s₂ _
      simp
    | @insert v₀ s₁ hv₀ ih =>
      intro s₂ hdisj
      have hv₀2 : v₀ ∉ s₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v₀ s₁)
      have hdisj' : Disjoint s₁ (insert v₀ s₂) :=
        Finset.disjoint_insert_right.mpr
          ⟨hv₀, (Finset.disjoint_insert_left.mp hdisj).2⟩
      let Ψ : (Fin (n + 2 * factors.length) → Config N S) → ℝ := fun σ ↦
        (∏ v ∈ s₁, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ) *
          (∏ v ∈ s₂, basisEvalGen β D h p q (factors.get v) g (σ ∘ e))
      have hLHS : (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
          (∏ v ∈ insert v₀ s₁, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ) *
            (∏ v ∈ s₂, basisEvalGen β D h p q (factors.get v) g (σ ∘ e))) =
          fun σ ↦ basisOverlapFactor p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ * Ψ σ := by
        ext σ; rw [Finset.prod_insert hv₀]; dsimp [Ψ]; ring
      have hΨ1 : ∀ σ τ : Fin (n + 2 * factors.length) → Config N S,
          (∀ j ≠ r₁ v₀, σ j = τ j) → Ψ σ = Ψ τ := fun σ τ hst ↦ by
        dsimp [Ψ]; congr 1
        · refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hne : v.1 ≠ v₀.1 := fun h0 ↦ hv₀ (Fin.ext h0 ▸ hv)
          exact basisOverlapFactor_eq_of_comp p q e (factors.get v) σ τ
            (hst _ (by intro h0; have := congrArg Fin.val h0; dsimp [r₁] at this; omega))
            (hst _ (by intro h0; have := congrArg Fin.val h0; dsimp [r₁, r₂] at this; omega))
            (fun k ↦ hst _ fun h0 ↦ hr₁_not v₀ ⟨k, h0⟩)
        · have hcomp : σ ∘ e = τ ∘ e := funext fun k ↦ hst (e k) fun h0 ↦ hr₁_not v₀ ⟨k, h0⟩
          rw [hcomp]
      have hΨ2 : ∀ σ τ : Fin (n + 2 * factors.length) → Config N S,
          (∀ j ≠ r₂ v₀, σ j = τ j) → Ψ σ = Ψ τ := fun σ τ hst ↦ by
        dsimp [Ψ]; congr 1
        · refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hne : v.1 ≠ v₀.1 := fun h0 ↦ hv₀ (Fin.ext h0 ▸ hv)
          exact basisOverlapFactor_eq_of_comp p q e (factors.get v) σ τ
            (hst _ (by intro h0; have := congrArg Fin.val h0; dsimp [r₁, r₂] at this; omega))
            (hst _ (by intro h0; have := congrArg Fin.val h0; dsimp [r₂] at this; omega))
            (fun k ↦ hst _ fun h0 ↦ hr₂_not v₀ ⟨k, h0⟩)
        · have hcomp : σ ∘ e = τ ∘ e := funext fun k ↦ hst (e k) fun h0 ↦ hr₂_not v₀ ⟨k, h0⟩
          rw [hcomp]
      have hRHS : (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
          basisEvalGen β D h p q (factors.get v₀) g (σ ∘ e) * Ψ σ) =
          fun σ ↦ (∏ v ∈ s₁, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ) *
            (∏ v ∈ insert v₀ s₂, basisEvalGen β D h p q (factors.get v) g (σ ∘ e)) := by
        ext σ; rw [Finset.prod_insert hv₀2]; dsimp [Ψ]; ring
      rw [hLHS, quenchedExpect_basisEvalGen_mul β D h p q g e (factors.get v₀) (hr_ne v₀)
        (hr₁_not v₀) (hr₂_not v₀) Ψ hΨ1 hΨ2, hRHS, ih (insert v₀ s₂) hdisj',
        Finset.insert_union, Finset.union_insert]
  have hf := hstep s ∅ (Finset.disjoint_empty_right s)
  simp only [Finset.prod_empty, mul_one, Finset.union_empty] at hf
  refine hf.trans ?_
  exact quenchedExpect_reindex β D h g e
    (fun σ : Fin n → Config N S ↦ ∏ v ∈ s, basisEvalGen β D h p q (factors.get v) g σ)

/-! ### 3. Last-Spin Replacement and `nu0` Decoupling Helpers -/

/-- Site symmetry for a single `basisOverlapFactor` factor against a site-permutation-invariant
factor $G(\sigma)$. -/
theorem nu_basisOverlapFactor_mul_eq_lastSpinFactor_mul {N S n m : ℕ} (hN : 1 ≤ N)
    (β D h p q : ℝ) (e : Fin n ↪ Fin m) (idx : BasisIdx n) (r₁ r₂ : Fin m)
    {G : (Fin m → Config N S) → ℝ}
    (hG : ∀ (π : Equiv.Perm (Fin N)) (σ : Fin m → Config N S),
      G (fun r ↦ Config.sitePerm π (σ r)) = G σ) :
    nu (N := N) (S := S) β D h
        (fun σ ↦ basisOverlapFactor p q e idx r₁ r₂ σ * G σ) =
      nu (N := N) (S := S) β D h
        (fun σ ↦ basisLastSpinFactor hN p q e idx r₁ r₂ σ * G σ) := by
  cases idx with
  | tkl pair =>
    have hsplit1 : (fun σ : Fin m → Config N S ↦
        basisOverlapFactor p q e (.tkl pair) r₁ r₂ σ * G σ) =
        fun σ ↦ overlap (e pair.1.1) (e pair.1.2) σ * G σ -
          overlap (e pair.1.1) r₂ σ * G σ -
          overlap r₁ (e pair.1.2) σ * G σ +
          overlap r₁ r₂ σ * G σ := by
      ext σ; rw [basisOverlapFactor_tkl]; ring
    have hsplit2 : (fun σ : Fin m → Config N S ↦
        basisLastSpinFactor hN p q e (.tkl pair) r₁ r₂ σ * G σ) =
        fun σ ↦ lastSpinProd hN (e pair.1.1) (e pair.1.2) σ * G σ -
          lastSpinProd hN (e pair.1.1) r₂ σ * G σ -
          lastSpinProd hN r₁ (e pair.1.2) σ * G σ +
          lastSpinProd hN r₁ r₂ σ * G σ := by
      ext σ; rw [basisLastSpinFactor_tkl]; ring
    rw [hsplit1, hsplit2, nu_add, nu_sub, nu_sub, nu_add, nu_sub, nu_sub,
      nu_overlap_mul_eq_lastSpinProd_mul hN β D h (e pair.1.1) (e pair.1.2) hG,
      nu_overlap_mul_eq_lastSpinProd_mul hN β D h (e pair.1.1) r₂ hG,
      nu_overlap_mul_eq_lastSpinProd_mul hN β D h r₁ (e pair.1.2) hG,
      nu_overlap_mul_eq_lastSpinProd_mul hN β D h r₁ r₂ hG]
  | tk k =>
    have hsplit1 : (fun σ : Fin m → Config N S ↦
        basisOverlapFactor p q e (.tk k) r₁ r₂ σ * G σ) =
        fun σ ↦ overlap (e k) r₂ σ * G σ - overlap r₁ r₂ σ * G σ := by
      ext σ; rw [basisOverlapFactor_tk]; ring
    have hsplit2 : (fun σ : Fin m → Config N S ↦
        basisLastSpinFactor hN p q e (.tk k) r₁ r₂ σ * G σ) =
        fun σ ↦ lastSpinProd hN (e k) r₂ σ * G σ - lastSpinProd hN r₁ r₂ σ * G σ := by
      ext σ; rw [basisLastSpinFactor_tk]; ring
    rw [hsplit1, hsplit2, nu_sub, nu_sub,
      nu_overlap_mul_eq_lastSpinProd_mul hN β D h (e k) r₂ hG,
      nu_overlap_mul_eq_lastSpinProd_mul hN β D h r₁ r₂ hG]
  | t =>
    simp_rw [basisOverlapFactor_t, basisLastSpinFactor_t]
    exact nu_overlap_sub_mul_eq_lastSpinProd_sub_mul hN β D h q r₁ r₂ hG
  | sk k =>
    have hsplit1 : (fun σ : Fin m → Config N S ↦
        basisOverlapFactor p q e (.sk k) r₁ r₂ σ * G σ) =
        fun σ ↦ overlap (e k) (e k) σ * G σ - overlap r₁ r₁ σ * G σ := by
      ext σ; rw [basisOverlapFactor_sk]; ring
    have hsplit2 : (fun σ : Fin m → Config N S ↦
        basisLastSpinFactor hN p q e (.sk k) r₁ r₂ σ * G σ) =
        fun σ ↦ lastSpinProd hN (e k) (e k) σ * G σ - lastSpinProd hN r₁ r₁ σ * G σ := by
      ext σ; rw [basisLastSpinFactor_sk]; ring
    rw [hsplit1, hsplit2, nu_sub, nu_sub,
      nu_overlap_mul_eq_lastSpinProd_mul hN β D h (e k) (e k) hG,
      nu_overlap_mul_eq_lastSpinProd_mul hN β D h r₁ r₁ hG]
  | s =>
    simp_rw [basisOverlapFactor_s, basisLastSpinFactor_s]
    exact nu_overlap_sub_mul_eq_lastSpinProd_sub_mul hN β D h p r₁ r₁ hG

/-- Decoupled expectation $\nu_0(\epsilon(v)) = 0$ for every fresh-replica last-spin factor. -/
theorem nu0_basisLastSpinFactor_eq_zero {N S n m : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (e : Fin n ↪ Fin m) (idx : BasisIdx n)
    {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂) (hr₁ : r₁ ∉ Set.range e) (hr₂ : r₂ ∉ Set.range e) :
    nu0 (N := N) (S := S) hN β D h
        (basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h) e idx r₁ r₂) =
      0 := by
  have hne1 : ∀ k : Fin n, r₁ ≠ e k := fun k hk ↦ hr₁ ⟨k, hk.symm⟩
  have hne2 : ∀ k : Fin n, e k ≠ r₂ := fun k hk ↦ hr₂ ⟨k, hk⟩
  cases idx with
  | tkl pair =>
    have hkl : e pair.1.1 ≠ e pair.1.2 := e.injective.ne pair.2.ne
    have hadd : (basisLastSpinFactor (N := N) (S := S) hN
        (fixedPointP S β D h) (fixedPointQ S β D h) e (.tkl pair) r₁ r₂) =
        fun σ ↦ lastSpinProd hN (e pair.1.1) (e pair.1.2) σ -
          lastSpinProd hN (e pair.1.1) r₂ σ -
          lastSpinProd hN r₁ (e pair.1.2) σ +
          lastSpinProd hN r₁ r₂ σ := by
      ext σ; rw [basisLastSpinFactor_tkl]
    rw [hadd, nu0_add, nu0_sub, nu0_sub,
      nu0_lastSpinProd_eq_targetOverlap hN D h hβ0 hβ (e pair.1.1) (e pair.1.2),
      nu0_lastSpinProd_eq_targetOverlap hN D h hβ0 hβ (e pair.1.1) r₂,
      nu0_lastSpinProd_eq_targetOverlap hN D h hβ0 hβ r₁ (e pair.1.2),
      nu0_lastSpinProd_eq_targetOverlap hN D h hβ0 hβ r₁ r₂,
      targetOverlap_of_ne S β D h hkl, targetOverlap_of_ne S β D h (hne2 pair.1.1),
      targetOverlap_of_ne S β D h (hne1 pair.1.2), targetOverlap_of_ne S β D h hr]
    ring
  | tk k =>
    have hsub : (basisLastSpinFactor (N := N) (S := S) hN
        (fixedPointP S β D h) (fixedPointQ S β D h) e (.tk k) r₁ r₂) =
        fun σ ↦ lastSpinProd hN (e k) r₂ σ - lastSpinProd hN r₁ r₂ σ := by
      ext σ; rw [basisLastSpinFactor_tk]
    rw [hsub, nu0_sub, nu0_lastSpinProd_eq_targetOverlap hN D h hβ0 hβ (e k) r₂,
      nu0_lastSpinProd_eq_targetOverlap hN D h hβ0 hβ r₁ r₂,
      targetOverlap_of_ne S β D h (hne2 k), targetOverlap_of_ne S β D h hr, sub_self]
  | t =>
    have hsub : (basisLastSpinFactor (N := N) (S := S) hN
        (fixedPointP S β D h) (fixedPointQ S β D h) e .t r₁ r₂) =
        fun σ ↦ lastSpinProd hN r₁ r₂ σ - fixedPointQ S β D h := by
      ext σ; rw [basisLastSpinFactor_t]
    rw [hsub, nu0_sub, nu0_const, nu0_lastSpinProd_eq_targetOverlap hN D h hβ0 hβ r₁ r₂,
      targetOverlap_of_ne S β D h hr, sub_self]
  | sk k =>
    have hsub : (basisLastSpinFactor (N := N) (S := S) hN
        (fixedPointP S β D h) (fixedPointQ S β D h) e (.sk k) r₁ r₂) =
        fun σ ↦ lastSpinProd hN (e k) (e k) σ - lastSpinProd hN r₁ r₁ σ := by
      ext σ; rw [basisLastSpinFactor_sk]
    rw [hsub, nu0_sub, nu0_lastSpinProd_eq_targetOverlap hN D h hβ0 hβ (e k) (e k),
      nu0_lastSpinProd_eq_targetOverlap hN D h hβ0 hβ r₁ r₁,
      targetOverlap_self, targetOverlap_self, sub_self]
  | s =>
    have hsub : (basisLastSpinFactor (N := N) (S := S) hN
        (fixedPointP S β D h) (fixedPointQ S β D h) e .s r₁ r₂) =
        fun σ ↦ lastSpinProd hN r₁ r₁ σ - fixedPointP S β D h := by
      ext σ; rw [basisLastSpinFactor_s]
    rw [hsub, nu0_sub, nu0_const, nu0_lastSpinProd_eq_targetOverlap hN D h hβ0 hβ r₁ r₁,
      targetOverlap_self, sub_self]

/-- Single-site representation `F` on `Fin m → Spin S` for `basisLastSpinFactor`. -/
noncomputable def basisLastSpinFun {S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m) (idx : BasisIdx n)
    (r₁ r₂ : Fin m) (s : Fin m → Spin S) : ℝ :=
  match idx with
  | .tkl pair =>
    Spin.toReal (s (e pair.1.1)) * Spin.toReal (s (e pair.1.2)) -
      Spin.toReal (s (e pair.1.1)) * Spin.toReal (s r₂) -
      Spin.toReal (s r₁) * Spin.toReal (s (e pair.1.2)) +
      Spin.toReal (s r₁) * Spin.toReal (s r₂)
  | .tk k => Spin.toReal (s (e k)) * Spin.toReal (s r₂) - Spin.toReal (s r₁) * Spin.toReal (s r₂)
  | .t => Spin.toReal (s r₁) * Spin.toReal (s r₂) - q
  | .sk k =>
    Spin.toReal (s (e k)) * Spin.toReal (s (e k)) - Spin.toReal (s r₁) * Spin.toReal (s r₁)
  | .s => Spin.toReal (s r₁) * Spin.toReal (s r₁) - p

theorem basisLastSpinFactor_eq_lastSpinFun {N S n m : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : Fin n ↪ Fin m) (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisLastSpinFactor hN p q e idx r₁ r₂ σ =
      basisLastSpinFun p q e idx r₁ r₂ (fun r ↦ σ r (lastSiteIdx hN)) := by
  cases idx <;> simp only [basisLastSpinFactor_tkl, basisLastSpinFactor_tk,
    basisLastSpinFactor_t, basisLastSpinFactor_sk, basisLastSpinFactor_s,
    basisLastSpinFun, lastSpinProd_def, lastSpin_def, lastSiteIdx_def]

/-- Decoupled expectation $\nu_0(\epsilon(v) G) = 0$ whenever `G` depends only on the first
$N - 1$ sites. -/
theorem nu0_basisLastSpinFactor_mul_eq_zero {N S n m : ℕ} (hN : 1 ≤ N) {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (e : Fin n ↪ Fin m) (idx : BasisIdx n)
    {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂) (hr₁ : r₁ ∉ Set.range e) (hr₂ : r₂ ∉ Set.range e)
    (G : (Fin m → Config N S) → ℝ)
    (hG : ∀ σ τ : Fin m → Config N S,
      (∀ r : Fin m, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G σ = G τ) :
    nu0 (N := N) (S := S) hN β D h
        (fun σ ↦ basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h) e idx r₁ r₂ σ *
          G σ) =
      0 := by
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  let F := basisLastSpinFun (S := S) p q e idx r₁ r₂
  have hF_eq : ∀ σ : Fin m → Config N S,
      basisLastSpinFactor hN p q e idx r₁ r₂ σ = F (fun r ↦ σ r (lastSiteIdx hN)) :=
    basisLastSpinFactor_eq_lastSpinFun hN p q e idx r₁ r₂
  have hfun : (fun σ : Fin m → Config N S ↦
      basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h) e idx r₁ r₂ σ * G σ) =
      fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * G σ :=
    funext fun σ ↦ by rw [hF_eq σ]
  rw [hfun, nu0_lastSpin_mul_eq hN β D h F G hG]
  have hF0 : nu0Fixed (S := S) β D h F = 0 := by
    rw [← nu0_lastSpin_eq hN β D h F]
    have hback : (fun σ : Fin m → Config N S ↦ F (fun r ↦ σ r (lastSiteIdx hN))) =
        basisLastSpinFactor hN p q e idx r₁ r₂ := funext fun σ ↦ (hF_eq σ).symm
    rw [hback]
    exact nu0_basisLastSpinFactor_eq_zero hN D h hβ0 hβ e idx hr hr₁ hr₂
  rw [hF0, zero_mul]

end Papers.arxiv_2312_15774
