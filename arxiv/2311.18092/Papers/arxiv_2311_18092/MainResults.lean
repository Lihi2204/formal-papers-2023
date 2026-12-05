module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Fully lifted
   interpolating comparisons of bilinearly indexed random processes", arXiv:2311.18092,
   https://arxiv.org/abs/2311.18092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18092.GibbsContinuity
public import Papers.arxiv_2311_18092.ParametricDeriv
public import Papers.arxiv_2311_18092.LevelScaling
public import Papers.arxiv_2311_18092.Examples

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Fully Lifted Interpolating Derivative Identities and Endpoint Comparisons

This module establishes the headline interpolating derivative identities and integrated endpoint
comparisons of `arXiv:2311.18092v1` (`nflgscompxy.tex`), proved under standard Lean axioms:

- **Theorem 1** (`\label{thm:thm3}`, general $r$-th level of full lifting):
  `Papers.arxiv_2311_18092.hasDerivAt_psiInterp`, `Papers.arxiv_2311_18092.deriv_psiInterp`,
  and the unit-variance specialization $\mathbf{p}_0 = 1$ (covering $\mathbf{p}_0 = \mathbf{q}_0 =
  1$, where $\phi_{01}^{(r)}$ and $\phi_{02}^{(r)}$ vanish
  identically): `Papers.arxiv_2311_18092.hasDerivAt_psiInterp_unitVar` and
  `Papers.arxiv_2311_18092.deriv_psiInterp_unitVar`.
- **Proposition 1** (`\label{thm:thm1}`, $r = 1$):
  `Papers.arxiv_2311_18092.hasDerivAt_psiInterp_level1`,
  `Papers.arxiv_2311_18092.deriv_psiInterp_level1`, and explicit vector form
  `Papers.arxiv_2311_18092.hasDerivAt_psiInterp_level1_vec`.
- **Proposition 2** (`\label{thm:thm2}`, $r = 2$):
  `Papers.arxiv_2311_18092.hasDerivAt_psiInterp_level2`,
  `Papers.arxiv_2311_18092.deriv_psiInterp_level2`, and explicit vector form
  `Papers.arxiv_2311_18092.hasDerivAt_psiInterp_level2_vec`.
- **Integrated endpoint comparison on $[0, 1]$**:
  `Papers.arxiv_2311_18092.psiInterp_one_sub_zero`,
  `Papers.arxiv_2311_18092.psiInterp_one_sub_zero_unitVar`, and
  `Papers.arxiv_2311_18092.coupledFreeEnergy_eq_psiInterp_zero_add_integral`.
- **Ambient probability-space bridges and $r = 3$ intended-domain witness**:
  `Papers.arxiv_2311_18092.psiInterp_eq_integral_of_hasLaw_indepFun`,
  `Papers.arxiv_2311_18092.hasLaw_fullGaussianMeasure_of_iIndepFun`,
  `Papers.arxiv_2311_18092.integral_fullGaussianMeasure_eq_of_iIndepFun`,
  `Papers.arxiv_2311_18092.canonical_joint_gaussian_realization`, and concrete $r = 3$
  multi-level witnesses (`hasDerivAt_psiInterp_witness3`, `psiInterp_one_sub_zero_witness3`).

## Source correspondence

- `arXiv:2311.18092v1` (`nflgscompxy.tex`):
  - Proposition 1 (`\label{thm:thm1}`, lines 1218–1237, `\label{eq:cpt7}`–`\label{eq:prop1eq3}`).
  - Proposition 2 (`\label{thm:thm2}`, lines 2655–2678, `\label{eq:lev2cpt7}`–
    `\label{eq:lev2cpt8}`).
  - Theorem 1 (`\label{thm:thm3}`, lines 3400–3444, `\label{eq:thm3eq1}`–`\label{eq:thm3eq6}` and
    `\label{eq:rthlev2genanal43}`).

## Formalization Notes

In the non-unit-variance case $\mathbf{p}_0 \neq 1$, Proposition 1, Proposition 2, and Theorem 1
use `phi02Term` and `gamma02` (carrying the sign $-(s - 1)(1 - \mathbf{p}_0)$ and normalized
same-row weight $\gamma_0(i_1, i_2) A^{(i_1, p_2)} / C^{(i_1)}$); see
`README.md#formalization-notes` and
`ErrataCounterexamples.lean`. When $\mathbf{p}_0 = 1$,
`phi01Term = 0` and `phi02Term = 0` identically and the source formula holds verbatim.
-/

public section

namespace Papers.arxiv_2311_18092

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Theorem 1: General $r$-th level interpolating derivative -/

section GeneralLevel

variable {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
  (p q mVec : Fin (r + 2) → ℝ)

/-- **Theorem 1** (`\label{thm:thm3}`, `HasDerivAt` form): For any lifting depth $r \in \mathbb{N}$,
nonincreasing variance cascades $\mathbf{p}, \mathbf{q}$ vanishing at level $r + 1$, and cascade
exponents $\mathbf{m}$ with $\mathbf{m}_0 = 1$, $\mathbf{m}_{r+1} = 0$, and $\mathbf{m}_k \neq 0$
for $0 \le k \le r$, the interpolating free energy `psiInterp` has interior derivative
$$\frac{\mathrm{sign}(s)\,\beta}{2\sqrt{n}}
  \left(\sum_{k_1 = 1}^{r + 1} \phi_{k_1}^{(r)} + \phi_{01}^{(r)} + \phi_{02}^{(r)}\right)$$
for every $t \in (0, 1)$. -/
theorem hasDerivAt_psiInterp {β s t : ℝ} (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (hp_anti : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0)
    (hq_anti : Antitone q) (hq_last : q (Fin.last (r + 1)) = 0)
    (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (psiInterp x y p q mVec β s)
      ((Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
        ((∑ c : Fin (r + 1), phiTerm x y p q mVec β s t c) +
          phi01Term x y p q mVec β s t + phi02Term x y p q mVec β s t)) t := by
  refine (hasDerivAt_psiInterp_decomp x y p q mVec β s hn hβ hs hm0 hm_ne ht).congr_deriv ?_
  rw [sum_termTG_sub_termTk_eq_phi x y p q mVec β s t hm0 hm_last hm_ne
    hp_anti hp_last hq_anti hq_last ht]
  ring

/-- **Theorem 1** (`\label{thm:thm3}`, `deriv` form): Closed-form expression for
`deriv (psiInterp x y p q mVec β s) t` on $t \in (0, 1)$. -/
theorem deriv_psiInterp {β s t : ℝ} (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (hp_anti : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0)
    (hq_anti : Antitone q) (hq_last : q (Fin.last (r + 1)) = 0)
    (ht : t ∈ Set.Ioo 0 1) :
    deriv (psiInterp x y p q mVec β s) t =
      (Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
        ((∑ c : Fin (r + 1), phiTerm x y p q mVec β s t c) +
          phi01Term x y p q mVec β s t + phi02Term x y p q mVec β s t) :=
  (hasDerivAt_psiInterp x y p q mVec hn hβ hs hm0 hm_last hm_ne
    hp_anti hp_last hq_anti hq_last ht).deriv

/-- **Theorem 1, unit-variance specialization** (`\label{eq:rthlev2genanal43}`, `HasDerivAt` form):
When $\mathbf{p}_0 = 1$ (in particular when $\mathbf{p}_0 = \mathbf{q}_0 = 1$), both residual terms
`phi01Term` and `phi02Term` vanish identically and the derivative reduces to the pure two-replica
overlap sum. -/
theorem hasDerivAt_psiInterp_unitVar {β s t : ℝ} (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (hp0 : p 0 = 1) (hp_anti : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0)
    (hq_anti : Antitone q) (hq_last : q (Fin.last (r + 1)) = 0)
    (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (psiInterp x y p q mVec β s)
      ((Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
        ∑ c : Fin (r + 1), phiTerm x y p q mVec β s t c) t := by
  simpa only [phi01Term_of_p0_eq_one x y hp0, phi02Term_of_p0_eq_one x y hp0, add_zero] using
    hasDerivAt_psiInterp x y p q mVec hn hβ hs hm0 hm_last hm_ne hp_anti hp_last hq_anti hq_last ht

/-- **Theorem 1, unit-variance specialization** (`\label{eq:rthlev2genanal43}`, `deriv` form). -/
theorem deriv_psiInterp_unitVar {β s t : ℝ} (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (hp0 : p 0 = 1) (hp_anti : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0)
    (hq_anti : Antitone q) (hq_last : q (Fin.last (r + 1)) = 0)
    (ht : t ∈ Set.Ioo 0 1) :
    deriv (psiInterp x y p q mVec β s) t =
      (Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
        ∑ c : Fin (r + 1), phiTerm x y p q mVec β s t c :=
  (hasDerivAt_psiInterp_unitVar x y p q mVec hn hβ hs hm0 hm_last hm_ne
    hp0 hp_anti hp_last hq_anti hq_last ht).deriv

end GeneralLevel

/-! ### 2. Propositions 1 and 2: First and second levels of lifting ($r = 1$ and $r = 2$) -/

private lemma antitone_fin_of_succ_le {k : ℕ} {v : Fin (k + 1) → ℝ}
    (h : ∀ i : Fin k, v i.succ ≤ v i.castSucc) : Antitone v := by
  let g : ℕ → ℝ := fun t ↦ if ht : t < k + 1 then v ⟨t, ht⟩ else v (Fin.last k)
  have hg : Antitone g := antitone_nat_of_succ_le fun t ↦ by
    dsimp only [g]
    by_cases ht : t + 1 < k + 1
    · have ht0 : t < k + 1 := Nat.lt_of_succ_lt ht
      simp only [ht, ht0, ↓reduceDIte]
      exact h ⟨t, Nat.lt_of_succ_lt_succ ht⟩
    · by_cases ht0 : t < k + 1
      · have hEq : (⟨t, ht0⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp; omega)
        simp [ht, ht0, hEq]
      · simp [ht, ht0]
  intro i j hij
  simpa only [g, i.2, j.2, ↓reduceDIte] using hg (Fin.le_def.mp hij)

section Level1And2

variable {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂] {n m : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))

private lemma antitone_vec3 {a₀ a₁ : ℝ} (h01 : a₁ ≤ a₀) (h1 : 0 ≤ a₁) :
    Antitone ![a₀, a₁, 0] :=
  antitone_fin_of_succ_le fun i ↦ by
    fin_cases i
    · exact h01
    · exact h1

private lemma antitone_vec4 {a₀ a₁ a₂ : ℝ} (h01 : a₁ ≤ a₀) (h12 : a₂ ≤ a₁) (h2 : 0 ≤ a₂) :
    Antitone ![a₀, a₁, a₂, 0] :=
  antitone_fin_of_succ_le fun i ↦ by
    fin_cases i
    · exact h01
    · exact h12
    · exact h2

/-- **Proposition 1** (`\label{thm:thm1}`, $r = 1$, `HasDerivAt` form): First-level fully lifted
interpolating derivative with two overlap levels $\phi_1^{(1)}, \phi_2^{(1)}$ and residual terms
$\phi_{01}^{(1)}, \phi_{02}^{(1)}$. -/
theorem hasDerivAt_psiInterp_level1 {p q mVec : Fin 3 → ℝ} {β s t : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm2 : mVec 2 = 0) (hm1 : mVec 1 ≠ 0)
    (hp_anti : Antitone p) (hp2 : p 2 = 0)
    (hq_anti : Antitone q) (hq2 : q 2 = 0)
    (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (psiInterp (r := 1) x y p q mVec β s)
      ((Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
        (phiTerm (r := 1) x y p q mVec β s t 0 + phiTerm (r := 1) x y p q mVec β s t 1 +
          phi01Term (r := 1) x y p q mVec β s t + phi02Term (r := 1) x y p q mVec β s t)) t := by
  have hm_ne : ∀ j : Fin 2, mVec j.castSucc ≠ 0 := by
    intro j; fin_cases j
    · simp [hm0]
    · exact hm1
  refine (hasDerivAt_psiInterp (r := 1) x y p q mVec hn hβ hs hm0 hm2 hm_ne
    hp_anti hp2 hq_anti hq2 ht).congr_deriv ?_
  rw [Fin.sum_univ_two (fun c : Fin 2 ↦ phiTerm (r := 1) x y p q mVec β s t c)]

/-- **Proposition 1** (`\label{thm:thm1}`, $r = 1$, `deriv` form). -/
theorem deriv_psiInterp_level1 {p q mVec : Fin 3 → ℝ} {β s t : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm2 : mVec 2 = 0) (hm1 : mVec 1 ≠ 0)
    (hp_anti : Antitone p) (hp2 : p 2 = 0)
    (hq_anti : Antitone q) (hq2 : q 2 = 0)
    (ht : t ∈ Set.Ioo 0 1) :
    deriv (psiInterp (r := 1) x y p q mVec β s) t =
      (Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
        (phiTerm (r := 1) x y p q mVec β s t 0 + phiTerm (r := 1) x y p q mVec β s t 1 +
          phi01Term (r := 1) x y p q mVec β s t + phi02Term (r := 1) x y p q mVec β s t) :=
  (hasDerivAt_psiInterp_level1 x y hn hβ hs hm0 hm2 hm1 hp_anti hp2 hq_anti hq2 ht).deriv

/-- **Proposition 1** specialized to explicit tuple parameters
$\mathbf{p} = [\mathbf{p}_0, \mathbf{p}_1, 0]$, $\mathbf{q} = [\mathbf{q}_0, \mathbf{q}_1, 0]$, and
scalar lifting exponent $\mathbf{m}_1 \neq 0$. -/
theorem hasDerivAt_psiInterp_level1_vec {p₀ p₁ q₀ q₁ m₁ β s t : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0) (hm₁ : m₁ ≠ 0)
    (hp01 : p₁ ≤ p₀) (hp1 : 0 ≤ p₁) (hq01 : q₁ ≤ q₀) (hq1 : 0 ≤ q₁)
    (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (psiInterp (r := 1) x y ![p₀, p₁, 0] ![q₀, q₁, 0] ![1, m₁, 0] β s)
      ((Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
        (phiTerm (r := 1) x y ![p₀, p₁, 0] ![q₀, q₁, 0] ![1, m₁, 0] β s t 0 +
          phiTerm (r := 1) x y ![p₀, p₁, 0] ![q₀, q₁, 0] ![1, m₁, 0] β s t 1 +
          phi01Term (r := 1) x y ![p₀, p₁, 0] ![q₀, q₁, 0] ![1, m₁, 0] β s t +
          phi02Term (r := 1) x y ![p₀, p₁, 0] ![q₀, q₁, 0] ![1, m₁, 0] β s t)) t :=
  hasDerivAt_psiInterp_level1 x y hn hβ hs rfl rfl hm₁
    (antitone_vec3 hp01 hp1) rfl (antitone_vec3 hq01 hq1) rfl ht

/-- **Proposition 2** (`\label{thm:thm2}`, $r = 2$, `HasDerivAt` form): Second-level fully lifted
interpolating derivative with three overlap levels $\phi_1^{(2)}, \phi_2^{(2)}, \phi_3^{(2)}$ and
residual terms $\phi_{01}^{(2)}, \phi_{02}^{(2)}$. -/
theorem hasDerivAt_psiInterp_level2 {p q mVec : Fin 4 → ℝ} {β s t : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm3 : mVec 3 = 0) (hm1 : mVec 1 ≠ 0) (hm2 : mVec 2 ≠ 0)
    (hp_anti : Antitone p) (hp3 : p 3 = 0)
    (hq_anti : Antitone q) (hq3 : q 3 = 0)
    (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (psiInterp (r := 2) x y p q mVec β s)
      ((Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
        (phiTerm (r := 2) x y p q mVec β s t 0 + phiTerm (r := 2) x y p q mVec β s t 1 +
          phiTerm (r := 2) x y p q mVec β s t 2 + phi01Term (r := 2) x y p q mVec β s t +
          phi02Term (r := 2) x y p q mVec β s t)) t := by
  have hm_ne : ∀ j : Fin 3, mVec j.castSucc ≠ 0 := by
    intro j; fin_cases j
    · simp [hm0]
    · exact hm1
    · exact hm2
  refine (hasDerivAt_psiInterp (r := 2) x y p q mVec hn hβ hs hm0 hm3 hm_ne
    hp_anti hp3 hq_anti hq3 ht).congr_deriv ?_
  rw [Fin.sum_univ_three (fun c : Fin 3 ↦ phiTerm (r := 2) x y p q mVec β s t c)]

/-- **Proposition 2** (`\label{thm:thm2}`, $r = 2$, `deriv` form). -/
theorem deriv_psiInterp_level2 {p q mVec : Fin 4 → ℝ} {β s t : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm3 : mVec 3 = 0) (hm1 : mVec 1 ≠ 0) (hm2 : mVec 2 ≠ 0)
    (hp_anti : Antitone p) (hp3 : p 3 = 0)
    (hq_anti : Antitone q) (hq3 : q 3 = 0)
    (ht : t ∈ Set.Ioo 0 1) :
    deriv (psiInterp (r := 2) x y p q mVec β s) t =
      (Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
        (phiTerm (r := 2) x y p q mVec β s t 0 + phiTerm (r := 2) x y p q mVec β s t 1 +
          phiTerm (r := 2) x y p q mVec β s t 2 + phi01Term (r := 2) x y p q mVec β s t +
          phi02Term (r := 2) x y p q mVec β s t) :=
  (hasDerivAt_psiInterp_level2 x y hn hβ hs hm0 hm3 hm1 hm2 hp_anti hp3 hq_anti hq3 ht).deriv

/-- **Proposition 2** specialized to explicit tuple parameters
$\mathbf{p} = [\mathbf{p}_0, \mathbf{p}_1, \mathbf{p}_2, 0]$,
$\mathbf{q} = [\mathbf{q}_0, \mathbf{q}_1, \mathbf{q}_2, 0]$, and
$\mathbf{m} = [1, \mathbf{m}_1, \mathbf{m}_2, 0]$. -/
theorem hasDerivAt_psiInterp_level2_vec {p₀ p₁ p₂ q₀ q₁ q₂ m₁ m₂ β s t : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hp01 : p₁ ≤ p₀) (hp12 : p₂ ≤ p₁) (hp2 : 0 ≤ p₂)
    (hq01 : q₁ ≤ q₀) (hq12 : q₂ ≤ q₁) (hq2 : 0 ≤ q₂)
    (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt
      (psiInterp (r := 2) x y ![p₀, p₁, p₂, 0] ![q₀, q₁, q₂, 0] ![1, m₁, m₂, 0] β s)
      ((Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
        (phiTerm (r := 2) x y ![p₀, p₁, p₂, 0] ![q₀, q₁, q₂, 0] ![1, m₁, m₂, 0] β s t 0 +
          phiTerm (r := 2) x y ![p₀, p₁, p₂, 0] ![q₀, q₁, q₂, 0] ![1, m₁, m₂, 0] β s t 1 +
          phiTerm (r := 2) x y ![p₀, p₁, p₂, 0] ![q₀, q₁, q₂, 0] ![1, m₁, m₂, 0] β s t 2 +
          phi01Term (r := 2) x y ![p₀, p₁, p₂, 0] ![q₀, q₁, q₂, 0] ![1, m₁, m₂, 0] β s t +
          phi02Term (r := 2) x y ![p₀, p₁, p₂, 0] ![q₀, q₁, q₂, 0] ![1, m₁, m₂, 0] β s t)) t :=
  hasDerivAt_psiInterp_level2 x y hn hβ hs rfl rfl hm₁ hm₂
    (antitone_vec4 hp01 hp12 hp2) rfl (antitone_vec4 hq01 hq12 hq2) rfl ht

end Level1And2

/-! ### 3. Fundamental Theorem of Calculus endpoint comparisons on $[0, 1]$ -/

section EndpointComparison

variable {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))

private lemma continuousOn_psiDerivRHS (p q mVec : Fin (r + 2) → ℝ) (β s : ℝ) :
    ContinuousOn
      (fun t ↦ (Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
        ((∑ c : Fin (r + 1), phiTerm x y p q mVec β s t c) +
          phi01Term x y p q mVec β s t + phi02Term x y p q mVec β s t))
      (Set.Icc 0 1) := by
  have hsum : ContinuousOn (fun t ↦ ∑ c : Fin (r + 1), phiTerm x y p q mVec β s t c)
      (Set.Icc 0 1) := by
    classical
    refine Finset.induction_on Finset.univ (by simpa using continuousOn_const) ?_
    intro c s' hc ih
    have hEq : (fun t ↦ ∑ i ∈ insert c s', phiTerm x y p q mVec β s t i) =
        fun t ↦ phiTerm x y p q mVec β s t c + ∑ i ∈ s', phiTerm x y p q mVec β s t i := by
      ext t; exact Finset.sum_insert hc
    rw [hEq]
    exact (continuousOn_phiTerm x y p q mVec β s c).add ih
  exact continuousOn_const.mul
    ((hsum.add (continuousOn_phi01Term x y p q mVec β s)).add
      (continuousOn_phi02Term x y p q mVec β s))

/-- **Integrated endpoint comparison**: Integrating Theorem 1 over $t \in [0, 1]$ via the
Fundamental Theorem of Calculus expresses the difference between the coupled endpoint
`psiInterp ... 1` and the decoupled endpoint `psiInterp ... 0` as the integral of the reweighted
overlap functionals. -/
theorem psiInterp_one_sub_zero (p q mVec : Fin (r + 2) → ℝ) {β s : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (hp_anti : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0)
    (hq_anti : Antitone q) (hq_last : q (Fin.last (r + 1)) = 0) :
    psiInterp x y p q mVec β s 1 - psiInterp x y p q mVec β s 0 =
      ∫ t in (0 : ℝ)..1,
        (Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
          ((∑ c : Fin (r + 1), phiTerm x y p q mVec β s t c) +
            phi01Term x y p q mVec β s t + phi02Term x y p q mVec β s t) := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuousOn_psiInterp x y p q mVec β s)
    (fun t ht ↦ hasDerivAt_psiInterp x y p q mVec hn hβ hs hm0 hm_last hm_ne
      hp_anti hp_last hq_anti hq_last ht)
    ((continuousOn_psiDerivRHS x y p q mVec β s).intervalIntegrable_of_Icc zero_le_one)

/-- **Unit-variance integrated endpoint comparison**: When $\mathbf{p}_0 = 1$, the endpoint
difference `psiInterp ... 1 - psiInterp ... 0` equals the $[0, 1]$ integral of the pure two-replica
overlap sum. -/
theorem psiInterp_one_sub_zero_unitVar (p q mVec : Fin (r + 2) → ℝ) {β s : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm_last : mVec (Fin.last (r + 1)) = 0)
    (hm_ne : ∀ j : Fin (r + 1), mVec j.castSucc ≠ 0)
    (hp0 : p 0 = 1) (hp_anti : Antitone p) (hp_last : p (Fin.last (r + 1)) = 0)
    (hq_anti : Antitone q) (hq_last : q (Fin.last (r + 1)) = 0) :
    psiInterp x y p q mVec β s 1 - psiInterp x y p q mVec β s 0 =
      ∫ t in (0 : ℝ)..1,
        (Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
          ∑ c : Fin (r + 1), phiTerm x y p q mVec β s t c := by
  rw [psiInterp_one_sub_zero x y p q mVec hn hβ hs hm0 hm_last hm_ne
    hp_anti hp_last hq_anti hq_last]
  simp only [phi01Term_of_p0_eq_one x y hp0, phi02Term_of_p0_eq_one x y hp0, add_zero]

/-- **First-level coupled free energy identity** (`\label{eq:genanal2}`–`\label{eq:genanal3}`):
At $r = 1$, `coupledFreeEnergy` ($\xi$) equals the fully decoupled linearly indexed free energy
`psiInterp ... 0` plus the $[0, 1]$ integral of the Proposition 1 derivative. -/
theorem coupledFreeEnergy_eq_psiInterp_zero_add_integral {p q mVec : Fin 3 → ℝ} {β s : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hs : s ≠ 0)
    (hm0 : mVec 0 = 1) (hm2 : mVec 2 = 0) (hm1 : mVec 1 ≠ 0)
    (hp_anti : Antitone p) (hp2 : p 2 = 0)
    (hq_anti : Antitone q) (hq2 : q 2 = 0) :
    coupledFreeEnergy x y p q (mVec 1) β s =
      psiInterp (r := 1) x y p q mVec β s 0 +
        ∫ t in (0 : ℝ)..1,
          (Real.sign s * β / (2 * Real.sqrt (n : ℝ))) *
            (phiTerm (r := 1) x y p q mVec β s t 0 + phiTerm (r := 1) x y p q mVec β s t 1 +
              phi01Term (r := 1) x y p q mVec β s t + phi02Term (r := 1) x y p q mVec β s t) := by
  have hm_ne : ∀ j : Fin 2, mVec j.castSucc ≠ 0 := by
    intro j; fin_cases j
    · simp [hm0]
    · exact hm1
  have hsub := psiInterp_one_sub_zero (r := 1) x y p q mVec hn hβ hs hm0 hm2 hm_ne
    hp_anti hp2 hq_anti hq2
  rw [psiInterp_one_level1_eq_coupledFreeEnergy x y hm0 hp2 hq2 β s] at hsub
  have hsum_two (t : ℝ) :
      (∑ c : Fin 2, phiTerm (r := 1) x y p q mVec β s t c) =
        phiTerm (r := 1) x y p q mVec β s t 0 + phiTerm (r := 1) x y p q mVec β s t 1 :=
    Fin.sum_univ_two _
  simp_rw [hsum_two] at hsub
  linarith

end EndpointComparison

/-! ### 4. Ambient probability-space realizations via `HasLaw` and `IndepFun` / `iIndepFun` -/

section ProbabilitySpaceRealization

/-- For any probability space $(\Omega, P)$ carrying independent random variables `G_rv` with law
`matrixStdGaussian m n` and `U_last_rv` with law `levelMeasure m n p q (Fin.last r)`, `psiInterp`
coincides with the expectation on $(\Omega, P)$. -/
theorem psiInterp_eq_integral_of_hasLaw_indepFun
    {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G_rv : Ω → Matrix (Fin m) (Fin n) ℝ} {U_last_rv : Ω → LevelSample m n}
    (hG : HasLaw G_rv (matrixStdGaussian m n) P)
    (hU : HasLaw U_last_rv (levelMeasure m n p q (Fin.last r)) P)
    (hindep : IndepFun G_rv U_last_rv P) :
    psiInterp x y p q mVec β s t =
      ∫ ω, (1 / (β * |s| * Real.sqrt (n : ℝ) *
          mVec ⟨r, Nat.lt_add_of_pos_right zero_lt_two⟩)) *
        Real.log (zetaCascade x y p q mVec β s t r le_rfl (G_rv ω)
          (Function.update 0 (Fin.last r) (U_last_rv ω))) ∂P := by
  have hpair : HasLaw (fun ω ↦ (G_rv ω, U_last_rv ω))
      ((matrixStdGaussian m n).prod (levelMeasure m n p q (Fin.last r))) P :=
    (indepFun_iff_hasLaw_prodMk_prod hG hU).mp hindep
  let c₀ : ℝ := 1 / (β * |s| * Real.sqrt (n : ℝ) * mVec ⟨r, Nat.lt_add_of_pos_right zero_lt_two⟩)
  let f : Matrix (Fin m) (Fin n) ℝ × LevelSample m n → ℝ := fun z ↦
    c₀ * Real.log (zetaCascade x y p q mVec β s t r le_rfl z.1
      (Function.update 0 (Fin.last r) z.2))
  have hcont_upd : Continuous (fun u : LevelSample m n ↦
      Function.update (0 : Fin (r + 1) → LevelSample m n) (Fin.last r) u) := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k = Fin.last r
    · subst hk; simpa only [Function.update_self] using continuous_id'
    · simpa only [Function.update_of_ne hk] using continuous_const
  have hf_cont : Continuous f := by
    refine continuous_const.mul (Continuous.log ?_ fun z ↦
      (zetaCascade_pos x y p q mVec β s t r le_rfl z.1 _).ne')
    exact (continuous_zetaCascade x y p q mVec β s r le_rfl).comp
      (continuous_const.prodMk (continuous_fst.prodMk (hcont_upd.comp continuous_snd)))
  rw [psiInterp_def, expectOuter_def]
  exact (hpair.integral_comp hf_cont.aestronglyMeasurable).symm

/-- Joint `HasLaw` characterization: on any probability space $(\Omega, P)$, if the auxiliary levels
`U_rv k` are mutually independent with laws `levelMeasure m n p q k` and the tuple
`fun ω k ↦ U_rv k ω` is independent of `G_rv` (with law `matrixStdGaussian m n`), then the joint
sample `(G_rv ω, fun k ↦ U_rv k ω)` has law `fullGaussianMeasure m n p q`. -/
theorem hasLaw_fullGaussianMeasure_of_iIndepFun {m n r : ℕ} (p q : Fin (r + 2) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G_rv : Ω → Matrix (Fin m) (Fin n) ℝ} {U_rv : Fin (r + 1) → Ω → LevelSample m n}
    (hG : HasLaw G_rv (matrixStdGaussian m n) P)
    (hU : ∀ k : Fin (r + 1), HasLaw (U_rv k) (levelMeasure m n p q k) P)
    (hU_indep : iIndepFun U_rv P)
    (hGU_indep : IndepFun G_rv (fun ω k ↦ U_rv k ω) P) :
    HasLaw (fun ω ↦ (G_rv ω, fun k ↦ U_rv k ω)) (fullGaussianMeasure m n p q) P := by
  have hU_pi : HasLaw (fun ω k ↦ U_rv k ω) (allLevelsMeasure m n p q) P := by
    rw [allLevelsMeasure_def]
    exact hU_indep.hasLaw_pi hU
  rw [fullGaussianMeasure_def]
  exact (indepFun_iff_hasLaw_prodMk_prod hG hU_pi).mp hGU_indep

/-- Expectation transfer from any ambient probability space $(\Omega, P)$ carrying mutually
independent Gaussian levels `(G_rv, U_rv)` to `fullGaussianMeasure`. -/
theorem integral_fullGaussianMeasure_eq_of_iIndepFun {m n r : ℕ} (p q : Fin (r + 2) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G_rv : Ω → Matrix (Fin m) (Fin n) ℝ} {U_rv : Fin (r + 1) → Ω → LevelSample m n}
    (hG : HasLaw G_rv (matrixStdGaussian m n) P)
    (hU : ∀ k : Fin (r + 1), HasLaw (U_rv k) (levelMeasure m n p q k) P)
    (hU_indep : iIndepFun U_rv P)
    (hGU_indep : IndepFun G_rv (fun ω k ↦ U_rv k ω) P)
    {F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ}
    (hF : AEStronglyMeasurable (fun z : Matrix (Fin m) (Fin n) ℝ ×
        (Fin (r + 1) → LevelSample m n) ↦ F z.1 z.2) (fullGaussianMeasure m n p q)) :
    (∫ ω, F (G_rv ω) (fun k ↦ U_rv k ω) ∂P) =
      ∫ z, F z.1 z.2 ∂fullGaussianMeasure m n p q :=
  (hasLaw_fullGaussianMeasure_of_iIndepFun p q P hG hU hU_indep hGU_indep).integral_comp hF

/-- Canonical probability-space realization: on `fullGaussianMeasure m n p q`, the coordinate
projections `G_rv := Prod.fst` and `U_rv k := fun ω ↦ ω.2 k` satisfy `HasLaw` for the coupling
matrix and each lifting level together with joint independence `iIndepFun` and `IndepFun`. -/
theorem canonical_joint_gaussian_realization (m n r : ℕ) (p q : Fin (r + 2) → ℝ) :
    let P := fullGaussianMeasure m n p q
    let G_rv : Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n) →
        Matrix (Fin m) (Fin n) ℝ := Prod.fst
    let U_rv : Fin (r + 1) → Matrix (Fin m) (Fin n) ℝ × (Fin (r + 1) → LevelSample m n) →
        LevelSample m n := fun k ω ↦ ω.2 k
    HasLaw G_rv (matrixStdGaussian m n) P ∧
      (∀ k : Fin (r + 1), HasLaw (U_rv k) (levelMeasure m n p q k) P) ∧
      iIndepFun U_rv P ∧
      IndepFun G_rv (fun ω k ↦ U_rv k ω) P := by
  intro P G_rv U_rv
  have hG : HasLaw G_rv (matrixStdGaussian m n) P := by
    dsimp only [P, G_rv]
    rw [fullGaussianMeasure_def]
    exact MeasureTheory.measurePreserving_fst.hasLaw
  have hSnd : MeasurePreserving Prod.snd P (allLevelsMeasure m n p q) := by
    dsimp only [P]
    rw [fullGaussianMeasure_def]
    exact MeasureTheory.measurePreserving_snd
  have hU : ∀ k : Fin (r + 1), HasLaw (U_rv k) (levelMeasure m n p q k) P := fun k ↦ by
    have heval : MeasurePreserving (Function.eval k) (allLevelsMeasure m n p q)
        (levelMeasure m n p q k) := by
      rw [allLevelsMeasure_def]
      exact MeasureTheory.measurePreserving_eval (μ := levelMeasure m n p q) k
    exact (heval.comp hSnd).hasLaw
  have hU_indep : iIndepFun U_rv P := by
    rw [iIndepFun_iff_hasLaw_pi_pi hU]
    simpa only [allLevelsMeasure_def] using hSnd.hasLaw
  have hGU_indep : IndepFun G_rv (fun ω k ↦ U_rv k ω) P := by
    rw [indepFun_iff_hasLaw_prodMk_prod hG hSnd.hasLaw, ← fullGaussianMeasure_def]
    exact HasLaw.id
  exact ⟨hG, hU, hU_indep, hGU_indep⟩

end ProbabilitySpaceRealization

/-! ### 5. Intended-domain multi-level non-vacuity witness ($r = 3$, $n = 3$, $m = 2$) -/

section MultiLevelWitness

/-- Strictly decreasing 3-level unit-variance cascade $\mathbf{p} = [1, 3/4, 1/2, 1/4, 0]$. -/
noncomputable def witnessPUnit : Fin 5 → ℝ := ![1, 3 / 4, 1 / 2, 1 / 4, 0]

/-- Strictly decreasing 3-level non-unit-variance cascade $\mathbf{p} = [4/5, 3/5, 2/5, 1/5, 0]$. -/
noncomputable def witnessPNonUnit : Fin 5 → ℝ := ![4 / 5, 3 / 5, 2 / 5, 1 / 5, 0]

/-- Strictly decreasing 3-level dual variance cascade $\mathbf{q} = [5/6, 2/3, 1/3, 1/6, 0]$. -/
noncomputable def witnessQ : Fin 5 → ℝ := ![5 / 6, 2 / 3, 1 / 3, 1 / 6, 0]

/-- Strictly decreasing 3-level lifting exponent cascade $\mathbf{m} = [1, 4/5, 3/5, 1/5, 0]$. -/
noncomputable def witnessM : Fin 5 → ℝ := ![1, 4 / 5, 3 / 5, 1 / 5, 0]

/-- Joint satisfiability of all hypotheses of Theorem 1 (both general and unit-variance forms) on
the non-degenerate $r = 3$, $n = 3$, $m = 2$ hypercube spin-glass configuration with $\beta = 2$,
$s = -1$, and $t = 1 / 3$. -/
theorem witness3_hypotheses :
    (0 < 3) ∧ (0 < (2 : ℝ)) ∧ ((-1 : ℝ) ≠ 0) ∧
      witnessM 0 = 1 ∧ witnessM (Fin.last 4) = 0 ∧
      (∀ j : Fin 4, witnessM j.castSucc ≠ 0) ∧
      witnessPUnit 0 = 1 ∧ Antitone witnessPUnit ∧ witnessPUnit (Fin.last 4) = 0 ∧
      Antitone witnessPNonUnit ∧ witnessPNonUnit (Fin.last 4) = 0 ∧
      Antitone witnessQ ∧ witnessQ (Fin.last 4) = 0 ∧
      ((1 / 3 : ℝ) ∈ Set.Ioo 0 1) := by
  refine ⟨by decide, by norm_num, by norm_num, rfl, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_⟩
  · intro j; fin_cases j <;> simp [witnessM]
  · exact antitone_fin_of_succ_le fun i ↦ by fin_cases i <;> norm_num [witnessPUnit]
  · exact antitone_fin_of_succ_le fun i ↦ by fin_cases i <;> norm_num [witnessPNonUnit]
  · exact antitone_fin_of_succ_le fun i ↦ by fin_cases i <;> norm_num [witnessQ]
  · constructor <;> norm_num

/-- Concrete instantiation of Theorem 1 (`hasDerivAt_psiInterp`) on the $r = 3$, $n = 3$, $m = 2$
non-unit-variance hypercube spin-glass model at $\beta = 2$, $s = -1$, $t = 1 / 3$. -/
theorem hasDerivAt_psiInterp_witness3 :
    HasDerivAt
      (psiInterp (r := 3) (hypercubeVec 3) (hypercubeVec 2)
        witnessPNonUnit witnessQ witnessM 2 (-1))
      ((Real.sign (-1 : ℝ) * 2 / (2 * Real.sqrt (3 : ℝ))) *
        ((∑ c : Fin 4, phiTerm (r := 3) (hypercubeVec 3) (hypercubeVec 2)
            witnessPNonUnit witnessQ witnessM 2 (-1) (1 / 3) c) +
          phi01Term (r := 3) (hypercubeVec 3) (hypercubeVec 2)
            witnessPNonUnit witnessQ witnessM 2 (-1) (1 / 3) +
          phi02Term (r := 3) (hypercubeVec 3) (hypercubeVec 2)
            witnessPNonUnit witnessQ witnessM 2 (-1) (1 / 3)))
      (1 / 3) := by
  obtain ⟨hn, hβ, hs, hm0, hml, hmne, _, _, _, hpA, hpl, hqA, hql, ht⟩ := witness3_hypotheses
  exact hasDerivAt_psiInterp (r := 3) (hypercubeVec 3) (hypercubeVec 2)
    witnessPNonUnit witnessQ witnessM hn hβ hs hm0 hml hmne hpA hpl hqA hql ht

/-- Concrete instantiation of the unit-variance integrated comparison
(`psiInterp_one_sub_zero_unitVar`) on the $r = 3$, $n = 3$, $m = 2$ hypercube spin-glass model. -/
theorem psiInterp_one_sub_zero_witness3 :
    psiInterp (r := 3) (hypercubeVec 3) (hypercubeVec 2) witnessPUnit witnessQ witnessM 2 (-1) 1 -
      psiInterp (r := 3) (hypercubeVec 3) (hypercubeVec 2) witnessPUnit witnessQ witnessM 2 (-1) 0 =
      ∫ t in (0 : ℝ)..1,
        (Real.sign (-1 : ℝ) * 2 / (2 * Real.sqrt (3 : ℝ))) *
          ∑ c : Fin 4, phiTerm (r := 3) (hypercubeVec 3) (hypercubeVec 2)
            witnessPUnit witnessQ witnessM 2 (-1) t c := by
  obtain ⟨hn, hβ, hs, hm0, hml, hmne, hp0, hpA, hpl, _, _, hqA, hql, _⟩ := witness3_hypotheses
  exact psiInterp_one_sub_zero_unitVar (r := 3) (hypercubeVec 3) (hypercubeVec 2)
    witnessPUnit witnessQ witnessM hn hβ hs hm0 hml hmne hp0 hpA hpl hqA hql

end MultiLevelWitness

end Papers.arxiv_2311_18092
