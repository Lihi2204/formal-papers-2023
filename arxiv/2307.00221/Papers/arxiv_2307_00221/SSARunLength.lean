module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Chaoping Xing, Yaqian Zhang,
   "Codes with Biochemical Constraints and Single Error Correction for DNA-Based Data Storage",
   arXiv:2307.00221 (v1), https://arxiv.org/abs/2307.00221v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00221.BitPairInterleave
public import Papers.arxiv_2307_00221.RLLCode
public import Papers.arxiv_2307_00221.ZeroDomGrowth

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construction I: $m$-SSA and $\ell$-Run-Length Limited DNA Codes

This module formalizes Table I (`\label{tm}`, lines 167–181), Construction I / Algorithm 1
(`\label{ALG:1}`, lines 212–228), and Remark 1 (lines 229–233) in Section III
of `main.tex` using standard Lean axioms, building on the
bit-pair interleaving (`Papers.arxiv_2307_00221.BitPairInterleave`), $1$-bit-redundancy binary
RLL encoder and block padding (`Papers.arxiv_2307_00221.RLLCode`), and $0$-$m$-dominant
growth analysis (`Papers.arxiv_2307_00221.ZeroDomGrowth`):

1. **Table I tabulated values `rhoTable`**:
   evaluation lemmas (`rhoTable_three`–`rhoTable_eleven`), strict monotonicity
   (`strictMonoOn_rhoTable`), and bounds $1 < \rho_m < 2$ (`one_lt_rhoTable_and_lt_two`).
2. **Construction I (Algorithm 1)**:
   * Message block slicing and reassembly (`sliceMsgBlock`, `concatMsgBlocks`,
     `concatMsgBlocks_sliceMsgBlock`, `sliceMsgBlock_concatMsgBlocks`).
   * Full encoder `constructionIEncode`, left-inverse decoder `constructionIDecode`,
     code `constructionICode`, injectivity `constructionIEncode_injective`, and verification of
     the $m$-SSA and $\ell$-run-length limited properties
     (`isSSA_and_isRunLengthLimited_constructionIEncode`, `isSSACode_constructionICode`,
     `isRunLengthLimitedCode_constructionICode`).
3. **Cardinality, finite-length rate, and Remark 1 asymptotics**:
   * Exact cardinality `card_constructionICode : (constructionICode m ℓ n t hn).card =
     2 ^ ((n - 1) * t) * (zeroDominantSet m ((n + 2) * t)).card` and exact finite-length rate
     `codeRate_constructionICode`.
   * Exact $m = 3$ asymptotic rate limit `tendsto_codeRate_constructionICode_three` tending to
     $(n - 1)/(n + 2) + \log_2 \mu_3$ (and `tendsto_codeRate_constructionICode_three_of_n_eq`
     when $n = 2^{\ell-1} + \ell - 1$), and the true $(m, \ell, n) = (3, 4, 11)$ bracket
     $1.3206 < 10/13 + \log_2 \mu_3 < 1.3208$ (`constructionI_three_four_true_rate_bounds`,
     `lt_constructionI_three_four_true_rate`).
   * Tabulated formula `constructionIAsymptoticRate`, explicit $(3, 4, 11)$ discrepancy proof
     `remark1_tableI_formula_exceeds_true_rate`, and full-table refutations
     `eventually_codeRate_constructionICode_lt_constructionIAsymptoticRate` and
     `not_tendsto_codeRate_constructionICode_tableI` for $m \in \{3, 5, 7, 9, 11\}$.

## Main declarations

* `Papers.arxiv_2307_00221.rhoTable`,
  `Papers.arxiv_2307_00221.strictMonoOn_rhoTable`,
  `Papers.arxiv_2307_00221.one_lt_rhoTable_and_lt_two`
* `Papers.arxiv_2307_00221.sliceMsgBlock`,
  `Papers.arxiv_2307_00221.concatMsgBlocks`,
  `Papers.arxiv_2307_00221.constructionIPaddedY`,
  `Papers.arxiv_2307_00221.constructionIEncode`,
  `Papers.arxiv_2307_00221.constructionIDecode`,
  `Papers.arxiv_2307_00221.constructionICode`
* `Papers.arxiv_2307_00221.isSSA_and_isRunLengthLimited_constructionIEncode`,
  `Papers.arxiv_2307_00221.isSSACode_constructionICode`,
  `Papers.arxiv_2307_00221.isRunLengthLimitedCode_constructionICode`
* `Papers.arxiv_2307_00221.card_constructionICode`,
  `Papers.arxiv_2307_00221.codeRate_constructionICode`,
  `Papers.arxiv_2307_00221.tendsto_codeRate_constructionICode_three`,
  `Papers.arxiv_2307_00221.tendsto_codeRate_constructionICode_three_of_n_eq`,
  `Papers.arxiv_2307_00221.constructionI_three_four_true_rate_bounds`,
  `Papers.arxiv_2307_00221.lt_constructionI_three_four_true_rate`,
  `Papers.arxiv_2307_00221.constructionIAsymptoticRate`,
  `Papers.arxiv_2307_00221.remark1_tableI_formula_exceeds_true_rate`,
  `Papers.arxiv_2307_00221.not_tendsto_codeRate_constructionICode_tableI`,
  `Papers.arxiv_2307_00221.eventually_codeRate_constructionICode_lt_constructionIAsymptoticRate`

## Source correspondence

* Section III, lines 167–181 (Table I `\label{tm}`):
  `rhoTable`, `rhoTable_three`–`rhoTable_eleven`, `strictMonoOn_rhoTable`,
  `one_lt_rhoTable_and_lt_two`.
* Section III, lines 212–228 (Algorithm 1 `\label{ALG:1}`):
  `sliceMsgBlock`, `concatMsgBlocks`, `constructionIPaddedY`, `constructionIEncode`,
  `constructionIDecode`, `constructionICode`, `constructionIDecode_constructionIEncode`,
  `constructionIEncode_injective`, `isRunLengthLimited_constructionIPaddedY`,
  `isSSA_and_isRunLengthLimited_constructionIEncode`, `isSSACode_constructionICode`,
  `isRunLengthLimitedCode_constructionICode`.
* Section III, lines 229–233 (Remark 1):
  `card_constructionICode`, `codeRate_constructionICode`,
  `tendsto_codeRate_constructionICode_three`, `tendsto_codeRate_constructionICode_three_of_n_eq`,
  `constructionI_three_four_true_rate_bounds`, `lt_constructionI_three_four_true_rate`,
  `constructionIAsymptoticRate`, `constructionIAsymptoticRate_eq_of_n_eq`,
  `constructionIAsymptoticRate_three_four`, `lt_constructionIAsymptoticRate_three_four`,
  `remark1_tableI_formula_exceeds_true_rate`,
  `eventually_codeRate_constructionICode_lt_constructionIAsymptoticRate`,
  `not_tendsto_codeRate_constructionICode_tableI`.

## Formalization Notes

* `main.tex:229–233` (Remark 1, `arXiv:2307.00221v1`): writes the asymptotic code rate of
  Construction I as $1 + \log_2 \rho_m - 3 / (2^{\ell - 1} + \ell + 1)$ and evaluates it at
  $(m, \ell, n) = (3, 4, 11)$ as $\frac{10}{13} + \log_2 \rho_3 \approx 1.3206$. Because Table I
  (`\label{tm}`, `main.tex:174–180`) lists $\rho_3 = 1.5515$ (approximating $1 + \log_2 \mu_3$,
  the rate of $S_{\mathrm{TC}}(3, n)$) instead of the true growth base $\mu_3 \approx 1.46557$
  (`zeroDomThreeGrowthBase`) of $S_0(3, n)$, substituting Table I's `rhoTable 3 = 1.5515` into
  the literal Remark 1 formula yields `constructionIAsymptoticRate 3 4 > 1.4028`, strictly
  exceeding the true asymptotic rate $10 / 13 + \log_2 \mu_3 \in (1.3206, 1.3208)$
  (`remark1_tableI_formula_exceeds_true_rate`, `tendsto_codeRate_constructionICode_three`,
  `tendsto_codeRate_constructionICode_three_of_n_eq`,
  `constructionI_three_four_true_rate_bounds`). The paper's numerical estimate `1.3206` matches
  the true limit with $\mu_3$, not the formula evaluated with Table I's `1.5515`. More generally,
  for every tabulated $m \in \{3, 5, 7, 9, 11\}$ and every $\ell \ge 1$ with
  $n = 2^{\ell - 1} + \ell - 1$, `rhoTable m` strictly exceeds the proven exponential upper
  bound on $|S_0(m, N)|^{1/N}$, so the finite-length rate of `constructionICode m ℓ n t hn`
  remains bounded away below `constructionIAsymptoticRate m ℓ` for large $t$
  (`eventually_codeRate_constructionICode_lt_constructionIAsymptoticRate`) and fails to converge
  to `constructionIAsymptoticRate m ℓ` (`not_tendsto_codeRate_constructionICode_tableI`).
-/

public section

namespace Papers.arxiv_2307_00221

/-! ### Table I: Growth Base $\rho_m$ for $S_0(m, n)$ (Odd $m \le 11$) -/

/-- The tabulated growth base $\rho_m$ reported in Table I for odd
$m \in \{3, 5, 7, 9, 11\}$ (defaulting to $1$ outside the tabulated range). -/
noncomputable def rhoTable (m : ℕ) : ℝ :=
  match m with
  | 3 => 1.5515 | 5 => 1.6980 | 7 => 1.7698 | 9 => 1.8131 | 11 => 1.8423 | _ => 1

theorem rhoTable_def (m : ℕ) :
    rhoTable m =
      match m with
      | 3 => 1.5515 | 5 => 1.6980 | 7 => 1.7698 | 9 => 1.8131 | 11 => 1.8423 | _ => 1 := by rfl

@[simp, grind =] theorem rhoTable_three : rhoTable 3 = 1.5515 := by rfl
@[simp, grind =] theorem rhoTable_five : rhoTable 5 = 1.6980 := by rfl
@[simp, grind =] theorem rhoTable_seven : rhoTable 7 = 1.7698 := by rfl
@[simp, grind =] theorem rhoTable_nine : rhoTable 9 = 1.8131 := by rfl
@[simp, grind =] theorem rhoTable_eleven : rhoTable 11 = 1.8423 := by rfl

theorem rhoTable_three_lt_five : rhoTable 3 < rhoTable 5 := by norm_num [rhoTable]
theorem rhoTable_five_lt_seven : rhoTable 5 < rhoTable 7 := by norm_num [rhoTable]
theorem rhoTable_seven_lt_nine : rhoTable 7 < rhoTable 9 := by norm_num [rhoTable]
theorem rhoTable_nine_lt_eleven : rhoTable 9 < rhoTable 11 := by norm_num [rhoTable]

/-- Strict monotonicity of $\rho_m$ across the tabulated odd stem lengths
$\{3, 5, 7, 9, 11\}$. -/
theorem strictMonoOn_rhoTable :
    StrictMonoOn rhoTable ({3, 5, 7, 9, 11} : Set ℕ) := by
  intro a ha b hb hab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    first | omega | norm_num [rhoTable]

/-- For every tabulated odd stem length $m \in \{3, 5, 7, 9, 11\}$, $1 < \rho_m < 2$. -/
theorem one_lt_rhoTable_and_lt_two {m : ℕ} (hm : m ∈ ({3, 5, 7, 9, 11} : Finset ℕ)) :
    1 < rhoTable m ∧ rhoTable m < 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num [rhoTable]

/-! ### Construction I (Algorithm 1): Message Block Slicing and Reassembly -/

/-- Extract the $i$-th message block $\bm{y}_i \in \mathbb{Z}_2^{n-1}$ ($i \in \mathrm{Fin}\,t$)
from a message $\bm{y} \in \mathbb{Z}_2^{(n-1)t}$. -/
def sliceMsgBlock {n t : ℕ} (y : Fin ((n - 1) * t) → ZMod 2) (i : Fin t) :
    Fin (n - 1) → ZMod 2 :=
  fun j ↦ y ⟨i.val * (n - 1) + j.val, by nlinarith [i.isLt, j.isLt]⟩

theorem sliceMsgBlock_def {n t : ℕ} (y : Fin ((n - 1) * t) → ZMod 2) (i : Fin t) :
    sliceMsgBlock y i =
      fun j ↦ y ⟨i.val * (n - 1) + j.val, by nlinarith [i.isLt, j.isLt]⟩ := by rfl

@[simp, grind =] theorem sliceMsgBlock_apply {n t : ℕ} (y : Fin ((n - 1) * t) → ZMod 2)
    (i : Fin t) (j : Fin (n - 1)) :
    sliceMsgBlock y i j = y ⟨i.val * (n - 1) + j.val, by nlinarith [i.isLt, j.isLt]⟩ := by rfl

private lemma pos_of_fin_mul {m t : ℕ} (k : Fin (m * t)) : 0 < m := by
  have hk : k.val < m * t := k.isLt
  by_contra h; have hm0 : m = 0 := by omega
  nlinarith

private lemma div_lt_of_fin_mul {m t : ℕ} (k : Fin (m * t)) : k.val / m < t :=
  (Nat.div_lt_iff_lt_mul (pos_of_fin_mul k)).mpr (by rw [Nat.mul_comm t m]; exact k.isLt)

private lemma mod_lt_of_fin_mul {m t : ℕ} (k : Fin (m * t)) : k.val % m < m :=
  Nat.mod_lt k.val (pos_of_fin_mul k)

/-- Concatenate $t$ message blocks $\bm{y}_i \in \mathbb{Z}_2^{n-1}$ ($i \in \mathrm{Fin}\,t$) into
a single sequence $\bm{y} \in \mathbb{Z}_2^{(n-1)t}$. -/
def concatMsgBlocks {n t : ℕ} (blocks : Fin t → Fin (n - 1) → ZMod 2) :
    Fin ((n - 1) * t) → ZMod 2 :=
  fun k ↦
    blocks
      ⟨k.val / (n - 1), div_lt_of_fin_mul k⟩
      ⟨k.val % (n - 1), mod_lt_of_fin_mul k⟩

theorem concatMsgBlocks_def {n t : ℕ} (blocks : Fin t → Fin (n - 1) → ZMod 2) :
    concatMsgBlocks blocks =
      fun k ↦
        blocks
          ⟨k.val / (n - 1),
            (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h ↦
              Nat.not_lt_zero k.val
                (Nat.lt_of_lt_of_eq k.isLt (by rw [h, Nat.zero_mul])))).mpr
              (by rw [Nat.mul_comm t (n - 1)]; exact k.isLt)⟩
          ⟨k.val % (n - 1),
            Nat.mod_lt k.val (Nat.pos_of_ne_zero fun h ↦
              Nat.not_lt_zero k.val
                (Nat.lt_of_lt_of_eq k.isLt (by rw [h, Nat.zero_mul])))⟩ := by rfl

@[simp, grind =] theorem concatMsgBlocks_sliceMsgBlock {n t : ℕ}
    (y : Fin ((n - 1) * t) → ZMod 2) :
    concatMsgBlocks (sliceMsgBlock y) = y := by
  funext k; simp only [concatMsgBlocks_def, sliceMsgBlock_apply]
  exact congrArg y (Fin.ext (by dsimp; exact Nat.div_add_mod' k.val (n - 1)))

@[simp, grind =] theorem sliceMsgBlock_concatMsgBlocks {n t : ℕ}
    (blocks : Fin t → Fin (n - 1) → ZMod 2) (i : Fin t) :
    sliceMsgBlock (concatMsgBlocks blocks) i = blocks i := by
  funext j
  have hm_pos : 0 < n - 1 := Nat.zero_lt_of_lt j.isLt
  have hdiv : (i.val * (n - 1) + j.val) / (n - 1) = i.val := by
    rw [Nat.mul_comm i.val (n - 1), Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * (n - 1) + j.val) % (n - 1) = j.val := by
    rw [Nat.mul_comm i.val (n - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [sliceMsgBlock_apply, concatMsgBlocks_def]
  exact congrArg₂ blocks (Fin.ext hdiv) (Fin.ext hmod)

/-! ### Construction I: Full Encoder, Decoder, and Code Properties -/

/-- The intermediate padded and concatenated $\ell$-run-length limited sequence
$\bm{y}'' \in \mathbb{Z}_2^{(n+2)t}$ produced in Steps 1–4 of Construction I from a binary message
$\bm{y} \in \mathbb{Z}_2^{(n-1)t}$. -/
noncomputable def constructionIPaddedY (ℓ n t : ℕ) (hn : 1 ≤ n)
    (y : Fin ((n - 1) * t) → ZMod 2) : Fin ((n + 2) * t) → ZMod 2 :=
  concatPaddedBlocks (fun i ↦ padRLLBlock hn (rllEncoder ℓ n (sliceMsgBlock y i)))

theorem constructionIPaddedY_def (ℓ n t : ℕ) (hn : 1 ≤ n)
    (y : Fin ((n - 1) * t) → ZMod 2) :
    constructionIPaddedY ℓ n t hn y =
      concatPaddedBlocks (fun i ↦ padRLLBlock hn (rllEncoder ℓ n (sliceMsgBlock y i))) := by rfl

/-- **Construction I Encoder (Algorithm 1)**: maps a $0$-$m$-dominant sequence
$\bm{x} \in S_0(m, (n + 2)t)$ and an unconstrained binary message
$\bm{y} \in \mathbb{Z}_2^{(n-1)t}$ to the DNA codeword
$\bm{c} = \tau^{-1}(\bm{x} \parallel \bm{y}'') \in \Sigma_{\mathrm{DNA}}^{(n+2)t}$. -/
noncomputable def constructionIEncode (ℓ n t : ℕ) (hn : 1 ≤ n)
    (x : Fin ((n + 2) * t) → ZMod 2) (y : Fin ((n - 1) * t) → ZMod 2) :
    Fin ((n + 2) * t) → DNABase :=
  interleaveToDNA x (constructionIPaddedY ℓ n t hn y)

theorem constructionIEncode_def (ℓ n t : ℕ) (hn : 1 ≤ n)
    (x : Fin ((n + 2) * t) → ZMod 2) (y : Fin ((n - 1) * t) → ZMod 2) :
    constructionIEncode ℓ n t hn x y =
      interleaveToDNA x (constructionIPaddedY ℓ n t hn y) := by rfl

/-- **Construction I Decoder**: recovers $(\bm{x}, \bm{y}) \in \mathbb{Z}_2^{(n+2)t} \times
\mathbb{Z}_2^{(n-1)t}$ from a DNA codeword $\bm{c} \in \Sigma_{\mathrm{DNA}}^{(n+2)t}$ by inverting
$\tau^{-1}$, stripping the boundary padding bits of each $(n + 2)$-bit block, applying
`rllDecoder ℓ n`, and reassembling the $t$ blocks of length $n - 1$. -/
noncomputable def constructionIDecode (ℓ n t : ℕ)
    (c : Fin ((n + 2) * t) → DNABase) :
    (Fin ((n + 2) * t) → ZMod 2) × (Fin ((n - 1) * t) → ZMod 2) :=
  (extractFirstBit c,
   concatMsgBlocks (fun i ↦
     rllDecoder ℓ n (unpadRLLBlock (extractPaddedBlock (extractSecondBit c) i))))

theorem constructionIDecode_def (ℓ n t : ℕ)
    (c : Fin ((n + 2) * t) → DNABase) :
    constructionIDecode ℓ n t c =
      (extractFirstBit c,
       concatMsgBlocks (fun i ↦
         rllDecoder ℓ n (unpadRLLBlock (extractPaddedBlock (extractSecondBit c) i)))) := by rfl

/-- For $1 \le \ell$ and $1 \le n \le 2^{\ell-1} + \ell - 1$, `constructionIDecode` is a left
inverse of `constructionIEncode`. -/
@[simp, grind =] theorem constructionIDecode_constructionIEncode {ℓ n t : ℕ}
    (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) (hn_ub : n ≤ 2 ^ (ℓ - 1) + ℓ - 1)
    (x : Fin ((n + 2) * t) → ZMod 2) (y : Fin ((n - 1) * t) → ZMod 2) :
    constructionIDecode ℓ n t (constructionIEncode ℓ n t hn x y) = (x, y) := by
  simp only [constructionIDecode_def, constructionIEncode_def, constructionIPaddedY_def,
    extractFirstBit_interleaveToDNA, extractSecondBit_interleaveToDNA,
    extractPaddedBlock_concatPaddedBlocks, unpadRLLBlock_padRLLBlock,
    rllDecoder_rllEncoder hℓ hn hn_ub, concatMsgBlocks_sliceMsgBlock]

/-- For $1 \le \ell$ and $1 \le n \le 2^{\ell-1} + \ell - 1$, `constructionIEncode ℓ n t hn` is
jointly injective in $(\bm{x}, \bm{y})$. -/
theorem constructionIEncode_injective {ℓ n t : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hn_ub : n ≤ 2 ^ (ℓ - 1) + ℓ - 1) :
    Function.Injective
      (fun xy : (Fin ((n + 2) * t) → ZMod 2) × (Fin ((n - 1) * t) → ZMod 2) ↦
        constructionIEncode ℓ n t hn xy.1 xy.2) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
  simpa [constructionIDecode_constructionIEncode hℓ hn hn_ub] using
    congrArg (constructionIDecode ℓ n t) heq

/-- For $\ell \ge 3$ and $1 \le n \le 2^{\ell-1} + \ell - 1$, the padded and concatenated binary
sequence $\bm{y}'' = \mathrm{constructionIPaddedY}(\ell, n, t, \bm{y})$ is $\ell$-run-length
limited. -/
theorem isRunLengthLimited_constructionIPaddedY {ℓ n t : ℕ} (hℓ : 3 ≤ ℓ) (hn : 1 ≤ n)
    (hn_ub : n ≤ 2 ^ (ℓ - 1) + ℓ - 1) (y : Fin ((n - 1) * t) → ZMod 2) :
    IsRunLengthLimited ℓ (constructionIPaddedY ℓ n t hn y) := by
  rw [constructionIPaddedY_def]
  exact isRunLengthLimited_concatPaddedBlocks hn hℓ
    (fun i ↦ rllEncoder ℓ n (sliceMsgBlock y i))
    (fun i ↦ isRunLengthLimited_rllEncoder (by omega) hn hn_ub (sliceMsgBlock y i))

/-- **Correctness of Construction I (Algorithm 1)**: for $\ell \ge 3$,
$1 \le n \le 2^{\ell-1} + \ell - 1$, $\bm{x} \in S_0(m, (n + 2)t)$, and
$\bm{y} \in \mathbb{Z}_2^{(n-1)t}$, the output codeword
$\bm{c} = \mathrm{constructionIEncode}(\ell, n, t, \bm{x}, \bm{y})$ is both $m$-SSA and
$\ell$-run-length limited. -/
theorem isSSA_and_isRunLengthLimited_constructionIEncode {m ℓ n t : ℕ}
    (hℓ : 3 ≤ ℓ) (hn : 1 ≤ n) (hn_ub : n ≤ 2 ^ (ℓ - 1) + ℓ - 1)
    {x : Fin ((n + 2) * t) → ZMod 2} (hx : IsZeroDominant m x)
    (y : Fin ((n - 1) * t) → ZMod 2) :
    IsSSA m (constructionIEncode ℓ n t hn x y) ∧
      IsRunLengthLimited ℓ (constructionIEncode ℓ n t hn x y) := by
  rw [constructionIEncode_def]
  exact interleaveToDNA_isSSA_and_isRunLengthLimited hx
    (isRunLengthLimited_constructionIPaddedY hℓ hn hn_ub y)

/-- Corollary of `isSSA_and_isRunLengthLimited_constructionIEncode` (originally stated for odd
stem lengths $m$; no parity hypothesis on $m$ is needed). -/
theorem isSSA_and_isRunLengthLimited_constructionIEncode_of_odd {m ℓ n t : ℕ}
    (hℓ : 3 ≤ ℓ) (hn : 1 ≤ n) (hn_ub : n ≤ 2 ^ (ℓ - 1) + ℓ - 1)
    {x : Fin ((n + 2) * t) → ZMod 2} (hx : IsZeroDominant m x)
    (y : Fin ((n - 1) * t) → ZMod 2) :
    IsSSA m (constructionIEncode ℓ n t hn x y) ∧
      IsRunLengthLimited ℓ (constructionIEncode ℓ n t hn x y) :=
  isSSA_and_isRunLengthLimited_constructionIEncode hℓ hn hn_ub hx y

/-- The DNA code $\mathcal{C} \subseteq \Sigma_{\mathrm{DNA}}^{(n+2)t}$ produced by Construction I
(Algorithm 1) as $(\bm{x}, \bm{y})$ ranges over
$S_0(m, (n + 2)t) \times \mathbb{Z}_2^{(n-1)t}$. -/
noncomputable def constructionICode (m ℓ n t : ℕ) (hn : 1 ≤ n) :
    Finset (Fin ((n + 2) * t) → DNABase) :=
  (zeroDominantSet m ((n + 2) * t) ×ˢ
    (Finset.univ : Finset (Fin ((n - 1) * t) → ZMod 2))).image
    (fun xy ↦ constructionIEncode ℓ n t hn xy.1 xy.2)

theorem constructionICode_def (m ℓ n t : ℕ) (hn : 1 ≤ n) :
    constructionICode m ℓ n t hn =
      (zeroDominantSet m ((n + 2) * t) ×ˢ
        (Finset.univ : Finset (Fin ((n - 1) * t) → ZMod 2))).image
        (fun xy ↦ constructionIEncode ℓ n t hn xy.1 xy.2) := by rfl

@[simp, grind =] theorem mem_constructionICode_iff {m ℓ n t : ℕ} {hn : 1 ≤ n}
    {c : Fin ((n + 2) * t) → DNABase} :
    c ∈ constructionICode m ℓ n t hn ↔
      ∃ (x : Fin ((n + 2) * t) → ZMod 2) (y : Fin ((n - 1) * t) → ZMod 2),
        IsZeroDominant m x ∧ constructionIEncode ℓ n t hn x y = c := by
  simp only [constructionICode_def, Finset.mem_image, Finset.mem_product, mem_zeroDominantSet,
    Finset.mem_univ, and_true, Prod.exists]

/-- For every $m$, `constructionICode m ℓ n t hn` is an $m$-SSA DNA code. -/
theorem isSSACode_constructionICode {m ℓ n t : ℕ} (hn : 1 ≤ n) :
    IsSSACode m (constructionICode m ℓ n t hn : Set (Fin ((n + 2) * t) → DNABase)) := by
  rw [isSSACode_def]
  intro c hc
  rw [Finset.mem_coe, mem_constructionICode_iff] at hc
  obtain ⟨x, y, hx, rfl⟩ := hc
  rw [constructionIEncode_def]
  exact ((isTCDominant_interleaveToDNA_iff m x (constructionIPaddedY ℓ n t hn y)).mpr hx).isSSA

/-- For $\ell \ge 3$ and $1 \le n \le 2^{\ell-1} + \ell - 1$, `constructionICode m ℓ n t hn` is an
$\ell$-run-length limited DNA code. -/
theorem isRunLengthLimitedCode_constructionICode {m ℓ n t : ℕ} (hℓ : 3 ≤ ℓ) (hn : 1 ≤ n)
    (hn_ub : n ≤ 2 ^ (ℓ - 1) + ℓ - 1) :
    IsRunLengthLimitedCode ℓ
      (constructionICode m ℓ n t hn : Set (Fin ((n + 2) * t) → DNABase)) := by
  rw [isRunLengthLimitedCode_def]
  intro c hc
  rw [Finset.mem_coe, mem_constructionICode_iff] at hc
  obtain ⟨x, y, _, rfl⟩ := hc
  rw [constructionIEncode_def]
  exact (isRunLengthLimited_constructionIPaddedY hℓ hn hn_ub y).interleaveToDNA_right x

/-! ### Cardinality and Code Rate Analysis of Construction I (Remark 1) -/

/-- **Exact cardinality of Construction I**: for $1 \le \ell$ and
$1 \le n \le 2^{\ell-1} + \ell - 1$, the DNA code $\mathcal{C}$ of length $(n + 2)t$ produced by
Algorithm 1 has cardinality $2^{(n-1)t}\,|S_0(m, (n + 2)t)|$. -/
theorem card_constructionICode {m ℓ n t : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hn_ub : n ≤ 2 ^ (ℓ - 1) + ℓ - 1) :
    (constructionICode m ℓ n t hn).card =
      2 ^ ((n - 1) * t) * (zeroDominantSet m ((n + 2) * t)).card := by
  rw [constructionICode_def,
    Finset.card_image_of_injective _ (constructionIEncode_injective hℓ hn hn_ub),
    Finset.card_product]
  simp [Nat.mul_comm]

/-- **Exact finite-length code rate of Construction I**: for $m > 0$, $1 \le \ell$, and
$1 \le n \le 2^{\ell-1} + \ell - 1$,
$$\mathrm{codeRate}\bigl((n+2)t,\, \mathcal{C}\bigr) =
  \frac{(n - 1)t + \log_2 |S_0(m, (n + 2)t)|}{(n + 2)t}.$$ -/
theorem codeRate_constructionICode {m ℓ n t : ℕ} (hm : 0 < m) (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hn_ub : n ≤ 2 ^ (ℓ - 1) + ℓ - 1) :
    codeRate ((n + 2) * t) (constructionICode m ℓ n t hn) =
      (((n : ℝ) - 1) * (t : ℝ) +
        Real.logb 2 ((zeroDominantSet m ((n + 2) * t)).card : ℝ)) /
      (((n : ℝ) + 2) * (t : ℝ)) := by
  rw [codeRate_def, card_constructionICode hℓ hn hn_ub]
  have hS_pos : (0 : ℝ) < ((zeroDominantSet m ((n + 2) * t)).card : ℝ) :=
    Nat.cast_pos.mpr (card_zeroDominantSet_pos hm)
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ ((n - 1) * t)) := by positivity
  have hlogb2 : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  have hcast_mul :
      ((2 ^ ((n - 1) * t) * (zeroDominantSet m ((n + 2) * t)).card : ℕ) : ℝ) =
        ((2 : ℝ) ^ ((n - 1) * t)) * ((zeroDominantSet m ((n + 2) * t)).card : ℝ) := by
    push_cast; rfl
  have hcast_n1 : (((n - 1) * t : ℕ) : ℝ) = ((n : ℝ) - 1) * (t : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  have hcast_n2 : (((n + 2) * t : ℕ) : ℝ) = ((n : ℝ) + 2) * (t : ℝ) := by push_cast; ring
  rw [hcast_mul, hcast_n2, Real.logb_mul hpow_pos.ne' hS_pos.ne',
    Real.logb_pow, hlogb2, mul_one, hcast_n1]

/-- **Exact asymptotic code rate of Construction I for $m = 3$ (Remark 1)**:
for $1 \le \ell$ and $1 \le n \le 2^{\ell - 1} + \ell - 1$, as $t \to \infty$,
$$\mathrm{codeRate}\bigl((n + 2)t,\, \mathcal{C}\bigr) \longrightarrow
  \frac{n - 1}{n + 2} + \log_2 \mu_3,$$
where $\mu_3 = \mathrm{zeroDomThreeGrowthBase} \approx 1.46557$ is the true exponential growth
base of $|S_0(3, n)|$. -/
theorem tendsto_codeRate_constructionICode_three {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hn_ub : n ≤ 2 ^ (ℓ - 1) + ℓ - 1) :
    Filter.Tendsto
      (fun t : ℕ ↦ codeRate ((n + 2) * t) (constructionICode 3 ℓ n t hn))
      Filter.atTop
      (nhds (((n : ℝ) - 1) / ((n : ℝ) + 2) + Real.logb 2 zeroDomThreeGrowthBase)) := by
  have hmul_top : Filter.Tendsto (fun t : ℕ ↦ (n + 2) * t) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ le_trans ht (Nat.le_mul_of_pos_left t
      (by omega))⟩
  have hlog_comp :
      Filter.Tendsto
        (fun t : ℕ ↦
          Real.logb 2 ((zeroDominantSet 3 ((n + 2) * t)).card : ℝ) / (((n + 2) * t : ℕ) : ℝ))
        Filter.atTop (nhds (Real.logb 2 zeroDomThreeGrowthBase)) :=
    tendsto_logb_card_zeroDominantSet_three.comp hmul_top
  have hsum := (tendsto_const_nhds (x := ((n : ℝ) - 1) / ((n : ℝ) + 2))).add hlog_comp
  refine hsum.congr' (Filter.eventually_atTop.mpr ⟨1, fun t _ht ↦ ?_⟩)
  dsimp only
  rw [codeRate_constructionICode (by norm_num) hℓ hn hn_ub]
  have ht_ne : (t : ℝ) ≠ 0 := by positivity
  have hcast : (((n + 2) * t : ℕ) : ℝ) = ((n : ℝ) + 2) * (t : ℝ) := by push_cast; ring
  rw [hcast, add_div, mul_div_mul_right _ _ ht_ne]

private lemma blockRate_eq_of_n_eq {ℓ n : ℕ} (hn : n = 2 ^ (ℓ - 1) + ℓ - 1) :
    ((n : ℝ) - 1) / ((n : ℝ) + 2) = 1 - 3 / ((2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) + 1) := by
  have hpow_ge : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_two_pow
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) - 1 := by
    subst hn
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) + 1 := by positivity
  have hden_eq : (2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) - 1 + 2 = (2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) + 1 := by ring
  rw [hn_cast, hden_eq, one_sub_div hden_pos.ne']
  ring

/-- **General asymptotic code rate of Construction I for $m = 3$**: for every $\ell \ge 1$ with
optimal RLL block length $n = 2^{\ell - 1} + \ell - 1 \ge 1$, as $t \to \infty$,
$$\mathrm{codeRate}\bigl((n + 2)t,\, \mathcal{C}\bigr) \longrightarrow
  1 + \log_2 \mu_3 - \frac{3}{2^{\ell - 1} + \ell + 1}.$$ -/
theorem tendsto_codeRate_constructionICode_three_of_n_eq {ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : 1 ≤ n) (hn_eq : n = 2 ^ (ℓ - 1) + ℓ - 1) :
    Filter.Tendsto
      (fun t : ℕ ↦ codeRate ((n + 2) * t) (constructionICode 3 ℓ n t hn))
      Filter.atTop
      (nhds (1 + Real.logb 2 zeroDomThreeGrowthBase -
        3 / ((2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) + 1))) := by
  have hlim := tendsto_codeRate_constructionICode_three hℓ hn (le_of_eq hn_eq)
  have hrate :
      ((n : ℝ) - 1) / ((n : ℝ) + 2) + Real.logb 2 zeroDomThreeGrowthBase =
        1 + Real.logb 2 zeroDomThreeGrowthBase - 3 / ((2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) + 1) := by
    rw [blockRate_eq_of_n_eq hn_eq]
    ring
  rwa [hrate] at hlim

/-- **True asymptotic code rate bracket for Construction I at $(m, \ell, n) = (3, 4, 11)$**:
$1.3206 < \frac{10}{13} + \log_2 \mu_3 < 1.3208$, matching Remark 1's reported value
$\approx 1.3206$. -/
theorem constructionI_three_four_true_rate_bounds :
    (1.3206 : ℝ) < 10 / 13 + Real.logb 2 zeroDomThreeGrowthBase ∧
      10 / 13 + Real.logb 2 zeroDomThreeGrowthBase < 1.3208 := by
  obtain ⟨hlo, hhi⟩ := one_add_logb_zeroDomThreeGrowthBase_bounds
  exact ⟨by linarith, by linarith⟩

/-- For $(m, \ell, n) = (3, 4, 11)$, the true asymptotic rate $\frac{10}{13} + \log_2 \mu_3$ of
Construction I strictly exceeds the benchmark rate $1.1609$ cited in Remark 1. -/
theorem lt_constructionI_three_four_true_rate :
    (1.1609 : ℝ) < 10 / 13 + Real.logb 2 zeroDomThreeGrowthBase := by
  linarith [constructionI_three_four_true_rate_bounds.1]

/-- The asymptotic rate formula $1 + \log_2 \rho_m - \frac{3}{2^{\ell-1} + \ell + 1}$ from Remark 1
evaluated at Table I's tabulated value `rhoTable m` when $n = 2^{\ell-1} + \ell - 1$. -/
noncomputable def constructionIAsymptoticRate (m ℓ : ℕ) : ℝ :=
  1 + Real.logb 2 (rhoTable m) - 3 / ((2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) + 1)

theorem constructionIAsymptoticRate_def (m ℓ : ℕ) :
    constructionIAsymptoticRate m ℓ =
      1 + Real.logb 2 (rhoTable m) - 3 / ((2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) + 1) := by rfl

/-- When $n = 2^{\ell-1} + \ell - 1$ ($\ell \ge 1$), the block rate formula
$\frac{n - 1}{n + 2} + \log_2 \rho_m$ equals
`constructionIAsymptoticRate m ℓ` $= 1 + \log_2 \rho_m - \frac{3}{2^{\ell-1} + \ell + 1}$. -/
theorem constructionIAsymptoticRate_eq_of_n_eq {m ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : n = 2 ^ (ℓ - 1) + ℓ - 1) :
    ((n : ℝ) - 1) / ((n : ℝ) + 2) + Real.logb 2 (rhoTable m) =
      constructionIAsymptoticRate m ℓ := by
  have hpow_ge : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_two_pow
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) - 1 := by
    subst hn; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) + 1 := by positivity
  rw [constructionIAsymptoticRate_def, hn_cast]
  have hfrac :
      ((2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) - 1 - 1) / ((2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) - 1 + 2) =
        1 - 3 / ((2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) + 1) := by
    have hden_eq : (2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) - 1 + 2 = (2 : ℝ) ^ (ℓ - 1) + (ℓ : ℝ) + 1 := by ring
    rw [hden_eq, one_sub_div hden_pos.ne']; ring
  linarith

/-- For $\ell = 4$, the optimal RLL block length is $n = 2^{4-1} + 4 - 1 = 11$. -/
@[grind =] theorem constructionI_blockLength_four :
    2 ^ (4 - 1) + 4 - 1 = 11 := by norm_num

/-- For $m = 3$ and $\ell = 4$ ($n = 11$), Remark 1's formula evaluated at `rhoTable 3 = 1.5515`
equals $\frac{10}{13} + \log_2(1.5515)$. -/
theorem constructionIAsymptoticRate_three_four :
    constructionIAsymptoticRate 3 4 = 10 / 13 + Real.logb 2 1.5515 := by
  rw [constructionIAsymptoticRate_def, rhoTable_three]; norm_num; ring

/-- For $m = 3$ and $\ell = 4$ ($n = 11$), the Remark 1 formula evaluated at `rhoTable 3 = 1.5515`
exceeds $1.1609$ (in fact $> 1.4028$, see `remark1_tableI_formula_exceeds_true_rate`; for the true
asymptotic rate $\frac{10}{13} + \log_2 \mu_3 \in (1.3206, 1.3208)$, see
`constructionI_three_four_true_rate_bounds`). -/
theorem lt_constructionIAsymptoticRate_three_four :
    1.1609 < constructionIAsymptoticRate 3 4 := by
  rw [constructionIAsymptoticRate_three_four]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_lt : (2 : ℝ) ^ 5 < (1.5515 : ℝ) ^ 8 := by norm_num
  have hlog_lt : Real.log ((2 : ℝ) ^ 5) < Real.log ((1.5515 : ℝ) ^ 8) :=
    Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  have hlogb_gt : (5 : ℝ) / 8 < Real.logb 2 1.5515 := by
    rw [Real.logb, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8) hlog2_pos]; linarith
  linarith

/-- **Remark 1 Table I formula discrepancy**: plugging Table I's `rhoTable 3 = 1.5515` into
Remark 1's formula `constructionIAsymptoticRate 3 4` gives a value $> 1.4028$, strictly exceeding
the true asymptotic code rate $10 / 13 + \log_2 \mu_3 < 1.3208$. -/
theorem remark1_tableI_formula_exceeds_true_rate :
    (1.4028 : ℝ) < constructionIAsymptoticRate 3 4 ∧
      10 / 13 + Real.logb 2 zeroDomThreeGrowthBase < 1.3208 := by
  rw [constructionIAsymptoticRate_three_four]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_lt : (2 : ℝ) ^ 64 < (1.5515 : ℝ) ^ 101 := by norm_num
  have hlog_lt : Real.log ((2 : ℝ) ^ 64) < Real.log ((1.5515 : ℝ) ^ 101) :=
    Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  have hlogb_gt : (64 : ℝ) / 101 < Real.logb 2 1.5515 := by
    rw [Real.logb, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 101) hlog2_pos]
    linarith
  exact ⟨by linarith, constructionI_three_four_true_rate_bounds.2⟩

private lemma zeroDominantSet_exp_upper_lt_rhoTable {m : ℕ}
    (hm : m ∈ ({3, 5, 7, 9, 11} : Finset ℕ)) :
    0 < m ∧ ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < rhoTable m ∧
      ∀ N : ℕ, 3 ≤ N → ((zeroDominantSet m N).card : ℝ) ≤ C * r ^ N := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by omega, 7 / 5, 1.4656, by norm_num, by norm_num, ?_, fun N hN ↦ ?_⟩
    · rw [rhoTable_three]; norm_num
    · have hbd := (card_zeroDominantSet_three_bounds hN).2
      have hμ_pos : 0 < zeroDomThreeGrowthBase := by linarith [zeroDomThreeGrowthBase_bounds.1]
      have hpow : zeroDomThreeGrowthBase ^ N ≤ (1.4656 : ℝ) ^ N :=
        pow_le_pow_left₀ hμ_pos.le zeroDomThreeGrowthBase_bounds.2.le N
      exact hbd.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  · obtain ⟨C, hC, hbd⟩ := card_zeroDominantSet_five_le
    exact ⟨by omega, C, 5 / 3, hC, by norm_num, by rw [rhoTable_five]; norm_num, fun N _ ↦ hbd N⟩
  · obtain ⟨C, hC, hbd⟩ := card_zeroDominantSet_seven_le
    exact ⟨by omega, C, 7 / 4, hC, by norm_num, by rw [rhoTable_seven]; norm_num, fun N _ ↦ hbd N⟩
  · obtain ⟨C, hC, hbd⟩ := card_zeroDominantSet_nine_le
    exact ⟨by omega, C, 9 / 5, hC, by norm_num, by rw [rhoTable_nine]; norm_num, fun N _ ↦ hbd N⟩
  · obtain ⟨C, hC, hbd⟩ := card_zeroDominantSet_eleven_le
    exact ⟨by omega, C, 46 / 25, hC, by norm_num, by rw [rhoTable_eleven]; norm_num,
      fun N _ ↦ hbd N⟩

private lemma exists_gap_codeRate_constructionICode_le_tableI {m ℓ n : ℕ}
    (hm : m ∈ ({3, 5, 7, 9, 11} : Finset ℕ)) (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n)
    (hn_eq : n = 2 ^ (ℓ - 1) + ℓ - 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in Filter.atTop,
      codeRate ((n + 2) * t) (constructionICode m ℓ n t hn) + δ ≤
        constructionIAsymptoticRate m ℓ := by
  obtain ⟨hm_pos, C, r, hC, hr_pos, hr_lt, hbd⟩ := zeroDominantSet_exp_upper_lt_rhoTable hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_lt : Real.logb 2 r < Real.logb 2 (rhoTable m) := by
    rw [Real.logb, Real.logb]
    exact div_lt_div_of_pos_right (Real.log_lt_log hr_pos hr_lt) hlog2_pos
  let δ : ℝ := (Real.logb 2 (rhoTable m) - Real.logb 2 r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hmul_top : Filter.Tendsto (fun t : ℕ ↦ (n + 2) * t) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun t ht ↦ le_trans ht (Nat.le_mul_of_pos_left t (by omega))⟩
  have hcomp0 :
      Filter.Tendsto (fun t : ℕ ↦ Real.logb 2 C / (((n + 2) * t : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
    ((tendsto_const_nhds (x := Real.logb 2 C)).div_atTop tendsto_natCast_atTop_atTop).comp
      hmul_top
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hcomp0.eventually (gt_mem_nhds hδ))
  refine ⟨δ, hδ, Filter.eventually_atTop.mpr ⟨max 1 T₀, fun t ht ↦ ?_⟩⟩
  have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 T₀) ht)
  have ht_T₀ : T₀ ≤ t := le_trans (le_max_right 1 T₀) ht
  have hN_ge : 3 ≤ (n + 2) * t := by nlinarith
  have hcard_pos : (0 : ℝ) < ((zeroDominantSet m ((n + 2) * t)).card : ℝ) :=
    Nat.cast_pos.mpr (card_zeroDominantSet_pos hm_pos)
  have hcard_le : ((zeroDominantSet m ((n + 2) * t)).card : ℝ) ≤ C * r ^ ((n + 2) * t) :=
    hbd ((n + 2) * t) hN_ge
  have hlog_le : Real.log ((zeroDominantSet m ((n + 2) * t)).card : ℝ) ≤
      Real.log (C * r ^ ((n + 2) * t)) :=
    Real.log_le_log hcard_pos hcard_le
  have hlogb_le : Real.logb 2 ((zeroDominantSet m ((n + 2) * t)).card : ℝ) ≤
      Real.logb 2 C + (((n + 2) * t : ℕ) : ℝ) * Real.logb 2 r := by
    have h1 : Real.logb 2 ((zeroDominantSet m ((n + 2) * t)).card : ℝ) ≤
        Real.logb 2 (C * r ^ ((n + 2) * t)) := by
      rw [Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right hlog_le hlog2_pos.le
    have hpow_ne : r ^ ((n + 2) * t) ≠ 0 := pow_ne_zero _ hr_pos.ne'
    rwa [Real.logb_mul hC.ne' hpow_ne, Real.logb_pow] at h1
  have hN_pos : (0 : ℝ) < (((n + 2) * t : ℕ) : ℝ) := by positivity
  have hdiv_le :
      Real.logb 2 ((zeroDominantSet m ((n + 2) * t)).card : ℝ) / (((n + 2) * t : ℕ) : ℝ) ≤
        Real.logb 2 C / (((n + 2) * t : ℕ) : ℝ) + Real.logb 2 r := by
    calc Real.logb 2 ((zeroDominantSet m ((n + 2) * t)).card : ℝ) / (((n + 2) * t : ℕ) : ℝ)
      _ ≤ (Real.logb 2 C + (((n + 2) * t : ℕ) : ℝ) * Real.logb 2 r) /
            (((n + 2) * t : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hlogb_le hN_pos.le
      _ = Real.logb 2 C / (((n + 2) * t : ℕ) : ℝ) + Real.logb 2 r := by
          rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne']
  have hsmall : Real.logb 2 C / (((n + 2) * t : ℕ) : ℝ) < δ := hT₀ t ht_T₀
  rw [codeRate_constructionICode hm_pos hℓ hn (le_of_eq hn_eq)]
  have ht_ne : (t : ℝ) ≠ 0 := by positivity
  have hcast : (((n + 2) * t : ℕ) : ℝ) = ((n : ℝ) + 2) * (t : ℝ) := by push_cast; ring
  have hrate_eq :
      (((n : ℝ) - 1) * (t : ℝ) +
          Real.logb 2 ((zeroDominantSet m ((n + 2) * t)).card : ℝ)) /
        (((n : ℝ) + 2) * (t : ℝ)) =
      ((n : ℝ) - 1) / ((n : ℝ) + 2) +
        Real.logb 2 ((zeroDominantSet m ((n + 2) * t)).card : ℝ) /
          (((n + 2) * t : ℕ) : ℝ) := by
    rw [add_div, mul_div_mul_right _ _ ht_ne, hcast]
  rw [hrate_eq, ← constructionIAsymptoticRate_eq_of_n_eq (m := m) hℓ hn_eq]
  have hδ_eq : δ + Real.logb 2 r + δ = Real.logb 2 (rhoTable m) := by dsimp [δ]; ring
  linarith

/-- For every tabulated odd stem length $m \in \{3, 5, 7, 9, 11\}$ and every $\ell \ge 1$ with
$n = 2^{\ell - 1} + \ell - 1 \ge 1$, the finite-length code rate of Construction I is eventually
strictly below Remark 1's Table I formula `constructionIAsymptoticRate m ℓ`. -/
theorem eventually_codeRate_constructionICode_lt_constructionIAsymptoticRate
    {m ℓ n : ℕ} (hm : m ∈ ({3, 5, 7, 9, 11} : Finset ℕ)) (hℓ : 1 ≤ ℓ)
    (hn : 1 ≤ n) (hn_eq : n = 2 ^ (ℓ - 1) + ℓ - 1) :
    ∀ᶠ t : ℕ in Filter.atTop,
      codeRate ((n + 2) * t) (constructionICode m ℓ n t hn) <
        constructionIAsymptoticRate m ℓ := by
  obtain ⟨δ, hδ, hev⟩ := exists_gap_codeRate_constructionICode_le_tableI hm hℓ hn hn_eq
  exact hev.mono fun _ ht ↦ by linarith

/-- **Full-table refutation of Remark 1's Table I rate formula**: for every tabulated odd stem
length $m \in \{3, 5, 7, 9, 11\}$ and every $\ell \ge 1$ with $n = 2^{\ell - 1} + \ell - 1 \ge 1$,
the code rate of Construction I does not converge to Remark 1's formula
`constructionIAsymptoticRate m ℓ` evaluated with Table I's `rhoTable m`. -/
theorem not_tendsto_codeRate_constructionICode_tableI
    {m ℓ n : ℕ} (hm : m ∈ ({3, 5, 7, 9, 11} : Finset ℕ)) (hℓ : 1 ≤ ℓ)
    (hn : 1 ≤ n) (hn_eq : n = 2 ^ (ℓ - 1) + ℓ - 1) :
    ¬ Filter.Tendsto
      (fun t : ℕ ↦ codeRate ((n + 2) * t) (constructionICode m ℓ n t hn))
      Filter.atTop (nhds (constructionIAsymptoticRate m ℓ)) := by
  intro hlim
  obtain ⟨δ, hδ, hev⟩ := exists_gap_codeRate_constructionICode_le_tableI hm hℓ hn hn_eq
  have hle : constructionIAsymptoticRate m ℓ ≤ constructionIAsymptoticRate m ℓ - δ :=
    le_of_tendsto hlim (hev.mono fun _ ht ↦ by linarith)
  linarith

end Papers.arxiv_2307_00221
