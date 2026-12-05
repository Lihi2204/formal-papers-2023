module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Kumar, Sudhan Majhi, Subhabrata
   Paul, "A Direct Construction of Optimal Symmetrical Z-Complementary Code Sets of Prime Power
   Lengths", arXiv:2305.01442 (v1), https://arxiv.org/abs/2305.01442v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ComplementaryCode.CorrelationBound
public import PaperLib.InformationTheory.Coding.ComplementaryCode.MultivariablePhase
public import PaperLib.InformationTheory.Coding.ComplementaryCode.SymmetricalBound

/-!
# Preliminaries: $q$-ary Sequences, ZCCS, Symmetrical ZCCS, MVFs, and Set-Size Bound

This module formalizes Section II of Kumar, Majhi, and Paul (`arXiv:2305.01442v1`,
`accepted_isit_v1.tex`, lines 212–254) directly on the canonical carriers of
`PaperLib.InformationTheory.ComplementaryCode`:

1. **Phase sequences, matrices, and code sets** (`phaseSeq`, `phaseMatrix`, `phaseCodeSet`):
   maps $\mathbb{Z}_q$-valued sequences, matrices, and code sets into unimodular complex
   vectors and matrices via `InformationTheory.rootOfUnity q hq`.
2. **Definition 1 (`def1`, Eq. (1))**: `qaryACCF`, `qaryAACF`, and `qaryACCF_eq_piecewise`
   identifying `Matrix.aperiodicCrossCorrSum` on single-row phase sequences with the paper's
   three-branch piecewise ACCF formula.
3. **Definition 2 (`def2`, Eq. (2))**: `qaryCodeSetACCF`, `IsQaryZCCS`,
   `isQaryZCCS_iff_piecewise` (requiring $0 < Z$ so that $0 < |\tau| < Z$ is non-vacuous),
   `IsQaryCCC`, and `IsQaryOptimalZCCS`, bridged directly to `InformationTheory.IsTypeIZCCS`,
   `InformationTheory.IsOptimalTypeIZCCS`, and `InformationTheory.IsCompleteComplementaryCode`.
4. **Definition 3 (`DEF3`, Eq. (3))**: `IsQarySZCCS`, `isQarySZCCS_iff_paper_zones`, and
   `IsQaryOptimalSZCCS`, bridged to `InformationTheory.IsSymmetricalZCCS` and
   `InformationTheory.IsOptimalSymmetricalZCCS`.
5. **Multivariable functions (`eqn5`)**: `mvfSeq` and `mvfComplexSeq` using little-endian
   base-$p$ digit decomposition (`InformationTheory.littleEndianDigit`).
6. **Lemma 1 (`lem5.1`)**: `qarySZCCS_setSize_upper_bound` ($K \le M \lfloor N / (Z + 1) \rfloor$
   for $0 < M$ and $Z < N$), together with boundary sharpness counterexamples
   `not_szccs_bound_at_Z_eq_N` ($Z = N = 2$) and `not_zccs_bound_when_not_dvd`
   ($Z = 2 \nmid 3 = N$).

## Main declarations

* `Papers.arxiv_2305_01442.phaseSeq`, `Papers.arxiv_2305_01442.phaseMatrix`,
  `Papers.arxiv_2305_01442.phaseCodeSet`: canonical unimodular complex liftings over
  $\mathbb{Z}_q$.
* `Papers.arxiv_2305_01442.qaryACCF`, `Papers.arxiv_2305_01442.qaryAACF`,
  `Papers.arxiv_2305_01442.qaryACCF_eq_piecewise`: Definition 1 (`def1`, Eq. (1)).
* `Papers.arxiv_2305_01442.qaryCodeSetACCF`, `Papers.arxiv_2305_01442.IsQaryZCCS`,
  `Papers.arxiv_2305_01442.IsQaryCCC`, `Papers.arxiv_2305_01442.IsQaryOptimalZCCS`:
  Definition 2 (`def2`, Eq. (2)).
* `Papers.arxiv_2305_01442.IsQarySZCCS`, `Papers.arxiv_2305_01442.IsQaryOptimalSZCCS`:
  Definition 3 (`DEF3`, Eq. (3)).
* `Papers.arxiv_2305_01442.mvfSeq`, `Papers.arxiv_2305_01442.mvfComplexSeq`:
  $\mathbb{Z}_q$-valued and complex-valued sequences associated to a multivariable function.
* `Papers.arxiv_2305_01442.qarySZCCS_setSize_upper_bound`: Lemma 1 (`lem5.1`).

## Source correspondence

* `accepted_isit_v1.tex` (`arXiv:2305.01442v1`):
  - Definition 1 (`\label{def1}`, lines 214–223): `qaryACCF`, `qaryAACF`, `qaryACCF_eq_piecewise`.
  - Definition 2 (`\label{def2}`, lines 225–235): `qaryCodeSetACCF`, `IsQaryZCCS`,
    `isQaryZCCS_iff_piecewise`, `IsQaryCCC`, `IsQaryOptimalZCCS`.
  - Definition 3 (`\label{DEF3}`, lines 236–245): `IsQarySZCCS`, `isQarySZCCS_iff_paper_zones`,
    `IsQaryOptimalSZCCS`.
  - MVF sequence correspondence (lines 247–251): `mvfSeq`, `mvfComplexSeq`.
  - Lemma 1 (`\label{lem5.1}`, line 253): `qarySZCCS_setSize_upper_bound`,
    `not_szccs_bound_at_Z_eq_N`, `not_zccs_bound_when_not_dvd`.

## Formalization Notes

* In Lemma 1 (`\label{lem5.1}`, line 253), the paper states $K \le M \lfloor N / (Z + 1) \rfloor$
  for any unimodular $(K, M, N, Z)$-SZCCS without explicitly writing $Z < N$ (and $0 < M$). At
  $Z = N$, Definition 3 permits $Z \le N$ and $\mathcal{T}_2 = \{0, \dots, N-1\}$
  yields $\mathcal{T}_1 \cup \mathcal{T}_2 = \{0, \dots, N-1\}$, so any $(M, N)$-CCC (such as the
  $2 \times 2$ Golay pair) is a $(2, 2, 2, 2)$-SZCCS with $K = 2 > 0 = 2 \lfloor 2 / 3 \rfloor$
  (`not_szccs_bound_at_Z_eq_N`).
* In Definition 2 (`\label{def2}`, lines 225–235), the paper states $K \le M \lfloor N / Z \rfloor$
  without noting $Z \mid N$ (or $\lceil N / Z \rceil = \lfloor (N + Z - 1) / Z \rfloor$); for
  $Z \nmid N$, `not_zccs_bound_when_not_dvd` exhibits a unimodular senary $(3, 2, 2, 3)$-ZCCS with
  $K = 3 > 2 = 2 \lfloor 3 / 2 \rfloor$.
* In Definition 3 (`\label{DEF3}`, lines 240–241), `P1` and `P2` write $\mathcal{T}_1 \cup
  \mathcal{T}_2$ where $\mathcal{T}_2 = \{N - Z, \dots, N - 1\}$; in Lean `ℕ` truncated
  subtraction `N - Z` equals `0` when $Z = N$, so `InformationTheory.symmZCZSet N Z` intersects
  the tail range with `0 < ·` and `isQarySZCCS_iff_paper_zones` proves equivalence for $Z < N$.
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2305_01442

/-! ### Phase Liftings from `ZMod q` to Unimodular Complex Sequences and Matrices -/

section PhaseLiftings

/-- Complex phase sequence $\Psi(\mathbf{u}) = (\omega_q^{u_0}, \dots, \omega_q^{u_{N-1}})$
associated with a $\mathbb{Z}_q$-valued sequence `u : Fin N → ZMod q`. -/
noncomputable def phaseSeq {q N : ℕ} (hq : 0 < q) (u : Fin N → ZMod q) : Fin N → ℂ :=
  fun i ↦ InformationTheory.rootOfUnity q hq (u i)

/-- Definitional formula for `phaseSeq`. -/
theorem phaseSeq_def {q N : ℕ} (hq : 0 < q) (u : Fin N → ZMod q) :
    phaseSeq hq u = fun i ↦ InformationTheory.rootOfUnity q hq (u i) := by
  rfl

/-- Pointwise evaluation of `phaseSeq`. -/
@[simp, grind =]
theorem phaseSeq_apply {q N : ℕ} (hq : 0 < q) (u : Fin N → ZMod q) (i : Fin N) :
    phaseSeq hq u i = InformationTheory.rootOfUnity q hq (u i) := by
  rfl

/-- Every entry of `phaseSeq hq u` has unit complex norm. -/
theorem norm_phaseSeq {q N : ℕ} (hq : 0 < q) (u : Fin N → ZMod q) (i : Fin N) :
    ‖phaseSeq hq u i‖ = 1 :=
  InformationTheory.norm_rootOfUnity hq (u i)

/-- Complex phase matrix associated with a $\mathbb{Z}_q$-valued matrix
`C : Fin M → Fin N → ZMod q`. -/
noncomputable def phaseMatrix {q M N : ℕ} (hq : 0 < q) (C : Fin M → Fin N → ZMod q) :
    Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun l i ↦ InformationTheory.rootOfUnity q hq (C l i)

/-- Definitional formula for `phaseMatrix`. -/
theorem phaseMatrix_def {q M N : ℕ} (hq : 0 < q) (C : Fin M → Fin N → ZMod q) :
    phaseMatrix hq C = Matrix.of fun l i ↦ InformationTheory.rootOfUnity q hq (C l i) := by
  rfl

/-- Entrywise evaluation of `phaseMatrix`. -/
@[simp, grind =]
theorem phaseMatrix_apply {q M N : ℕ} (hq : 0 < q) (C : Fin M → Fin N → ZMod q)
    (l : Fin M) (i : Fin N) :
    phaseMatrix hq C l i = InformationTheory.rootOfUnity q hq (C l i) := by
  rfl

/-- Every entry of `phaseMatrix hq C` has unit complex norm. -/
theorem norm_phaseMatrix {q M N : ℕ} (hq : 0 < q) (C : Fin M → Fin N → ZMod q)
    (l : Fin M) (i : Fin N) :
    ‖phaseMatrix hq C l i‖ = 1 :=
  InformationTheory.norm_rootOfUnity hq (C l i)

/-- Complex phase code set obtained by applying `phaseMatrix hq` to each code in `C`. -/
noncomputable def phaseCodeSet {q K M N : ℕ} (hq : 0 < q)
    (C : Fin K → Fin M → Fin N → ZMod q) : Fin K → Matrix (Fin M) (Fin N) ℂ :=
  fun e ↦ phaseMatrix hq (C e)

/-- Definitional formula for `phaseCodeSet`. -/
theorem phaseCodeSet_def {q K M N : ℕ} (hq : 0 < q)
    (C : Fin K → Fin M → Fin N → ZMod q) :
    phaseCodeSet hq C = fun e ↦ phaseMatrix hq (C e) := by
  rfl

/-- Code-level evaluation of `phaseCodeSet`. -/
@[simp, grind =]
theorem phaseCodeSet_apply {q K M N : ℕ} (hq : 0 < q)
    (C : Fin K → Fin M → Fin N → ZMod q) (e : Fin K) :
    phaseCodeSet hq C e = phaseMatrix hq (C e) := by
  rfl

/-- Every entry of `phaseCodeSet hq C` has unit complex norm. -/
theorem norm_phaseCodeSet {q K M N : ℕ} (hq : 0 < q)
    (C : Fin K → Fin M → Fin N → ZMod q) (e : Fin K) (l : Fin M) (i : Fin N) :
    ‖phaseCodeSet hq C e l i‖ = 1 :=
  norm_phaseMatrix hq (C e) l i

end PhaseLiftings

/-! ### Definition 1: Aperiodic Cross-Correlation and Auto-Correlation Functions -/

section Definition1

/-- **Definition 1 (`def1`, Eq. (1))**: Aperiodic cross-correlation function
$\mathcal{C}(u, v)(\tau)$ of two length-$N$ sequences $u, v$ over $\mathbb{Z}_q$ at integer
shift $\tau$, defined via `Matrix.aperiodicCrossCorrSum` on single-row phase matrices. -/
noncomputable def qaryACCF {q N : ℕ} (hq : 0 < q) (u v : Fin N → ZMod q) (τ : ℤ) : ℂ :=
  Matrix.aperiodicCrossCorrSum (Matrix.of fun (_ : Fin 1) i ↦ phaseSeq hq u i)
    (Matrix.of fun (_ : Fin 1) i ↦ phaseSeq hq v i) τ

/-- Definitional formula for `qaryACCF`. -/
theorem qaryACCF_def {q N : ℕ} (hq : 0 < q) (u v : Fin N → ZMod q) (τ : ℤ) :
    qaryACCF hq u v τ =
      Matrix.aperiodicCrossCorrSum (Matrix.of fun (_ : Fin 1) i ↦ phaseSeq hq u i)
        (Matrix.of fun (_ : Fin 1) i ↦ phaseSeq hq v i) τ := by
  rfl

/-- **Definition 1 (`def1`, AACF)**: Aperiodic auto-correlation function
$\mathcal{A}(u)(\tau) = \mathcal{C}(u, u)(\tau)$ of a sequence $u$ over $\mathbb{Z}_q$. -/
noncomputable def qaryAACF {q N : ℕ} (hq : 0 < q) (u : Fin N → ZMod q) (τ : ℤ) : ℂ :=
  qaryACCF hq u u τ

/-- Definitional formula for `qaryAACF`. -/
theorem qaryAACF_def {q N : ℕ} (hq : 0 < q) (u : Fin N → ZMod q) (τ : ℤ) :
    qaryAACF hq u τ = qaryACCF hq u u τ := by
  rfl

/-- **Equation (1) (`eqn5.1`)**: Equivalence of `qaryACCF hq u v τ` with the paper's three-branch
piecewise sum over $\omega_q^{u_i - v_{i + \tau}}$, $\omega_q^{u_{i - \tau} - v_i}$, and $0$. -/
theorem qaryACCF_eq_piecewise {q N : ℕ} (hq : 0 < q) (u v : Fin N → ZMod q) (τ : ℤ) :
    qaryACCF hq u v τ =
      if h0 : 0 ≤ τ ∧ τ ≤ (N : ℤ) - 1 then
        ∑ i : Fin (N - τ.toNat),
          InformationTheory.rootOfUnity q hq
            (u ⟨i.1, by omega⟩ - v ⟨i.1 + τ.toNat, by omega⟩)
      else if hneg : -((N : ℤ) - 1) ≤ τ ∧ τ ≤ -1 then
        ∑ i : Fin (N - (-τ).toNat),
          InformationTheory.rootOfUnity q hq
            (u ⟨i.1 + (-τ).toNat, by omega⟩ - v ⟨i.1, by omega⟩)
      else 0 := by
  rw [qaryACCF_def]
  split_ifs with h0 hneg
  · rw [Matrix.aperiodicCrossCorrSum_of_nonneg _ _ h0.1, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.of_apply, phaseSeq_apply, InformationTheory.rootOfUnity_mul_star hq]
  · rw [Matrix.aperiodicCrossCorrSum_of_neg _ _ (by omega), Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.of_apply, phaseSeq_apply, InformationTheory.rootOfUnity_mul_star hq]
  · refine Matrix.aperiodicCrossCorrSum_eq_zero_of_le _ _ ?_
    rcases le_or_gt 0 τ with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega

end Definition1

/-! ### Definition 2: $q$-ary Z-Complementary Code Sets and Complete Complementary Codes -/

section Definition2

/-- Code-set aperiodic cross-correlation sum
$\mathcal{C}(C^e, C^{e'})(\tau) =
\sum_{l = 0}^{M - 1} \mathcal{C}(\mathbf{c}_l^e, \mathbf{c}_l^{e'})(\tau)$
for two $M \times N$ matrices over $\mathbb{Z}_q$. -/
noncomputable def qaryCodeSetACCF {q M N : ℕ} (hq : 0 < q)
    (C₁ C₂ : Fin M → Fin N → ZMod q) (τ : ℤ) : ℂ :=
  ∑ l : Fin M, qaryACCF hq (C₁ l) (C₂ l) τ

/-- Definitional formula for `qaryCodeSetACCF`. -/
theorem qaryCodeSetACCF_def {q M N : ℕ} (hq : 0 < q)
    (C₁ C₂ : Fin M → Fin N → ZMod q) (τ : ℤ) :
    qaryCodeSetACCF hq C₁ C₂ τ = ∑ l : Fin M, qaryACCF hq (C₁ l) (C₂ l) τ := by
  rfl

/-- `qaryCodeSetACCF hq C₁ C₂ τ` coincides with `Matrix.aperiodicCrossCorrSum` of their phase
matrices. -/
theorem qaryCodeSetACCF_eq_aperiodicCrossCorrSum {q M N : ℕ} (hq : 0 < q)
    (C₁ C₂ : Fin M → Fin N → ZMod q) (τ : ℤ) :
    qaryCodeSetACCF hq C₁ C₂ τ =
      Matrix.aperiodicCrossCorrSum (phaseMatrix hq C₁) (phaseMatrix hq C₂) τ := by
  rw [qaryCodeSetACCF_def, Matrix.aperiodicCrossCorrSum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [qaryACCF_def, Matrix.aperiodicCrossCorrSum_apply, Fin.sum_univ_one]
  rfl

/-- **Definition 2 (`def2`, Eq. (2))**: A family `C : Fin K → Fin M → Fin N → ZMod q` is a
$q$-ary $(K, M, N, Z)$-ZCCS (with $0 < Z$) if its lifted phase code set `phaseCodeSet hq C` is a
canonical `InformationTheory.IsTypeIZCCS K M Z N`. -/
def IsQaryZCCS {q K M N : ℕ} (hq : 0 < q) (C : Fin K → Fin M → Fin N → ZMod q)
    (Z : ℕ) : Prop :=
  0 < Z ∧ InformationTheory.IsTypeIZCCS K M Z N (phaseCodeSet hq C)

/-- Definitional formula for `IsQaryZCCS`. -/
theorem isQaryZCCS_def {q K M N : ℕ} (hq : 0 < q) (C : Fin K → Fin M → Fin N → ZMod q)
    (Z : ℕ) :
    IsQaryZCCS hq C Z = (0 < Z ∧ InformationTheory.IsTypeIZCCS K M Z N (phaseCodeSet hq C)) := by
  rfl

/-- **Equation (2) (`eqn5.2`)**: Piecewise characterization of `IsQaryZCCS hq C Z` in terms of
`qaryCodeSetACCF hq (C e) (C e') τ`. -/
theorem isQaryZCCS_iff_piecewise {q K M N Z : ℕ} (hq : 0 < q)
    (C : Fin K → Fin M → Fin N → ZMod q) :
    IsQaryZCCS hq C Z ↔
      0 < Z ∧
      ∀ (e e' : Fin K) (τ : ℤ),
        (|τ| < (Z : ℤ) →
          qaryCodeSetACCF hq (C e) (C e') τ =
            if τ = 0 ∧ e = e' then (M * N : ℂ) else 0) := by
  rw [isQaryZCCS_def, InformationTheory.isTypeIZCCS_def]
  refine and_congr_right fun hZ ↦ ?_
  constructor
  · rintro ⟨h0, hpos⟩ e e' τ hτ
    have hcorr : qaryCodeSetACCF hq (C e) (C e') τ =
        InformationTheory.codeCrossCorr (phaseCodeSet hq C e) (phaseCodeSet hq C e') (-τ) := by
      rw [InformationTheory.codeCrossCorr_eq_aperiodicCrossCorrSum_neg,
        qaryCodeSetACCF_eq_aperiodicCrossCorrSum, phaseCodeSet_apply, phaseCodeSet_apply]
    rw [hcorr]
    rcases eq_or_ne τ 0 with rfl | hτ0
    · simp only [neg_zero, true_and]
      rw [h0 e e']
      split_ifs <;> ring
    · rw [ite_eq_right (fun h ↦ hτ0 h.1)]
      exact hpos e e' (-τ) (by rw [abs_neg]; exact Int.one_le_abs hτ0)
        (by rw [abs_neg]; exact hτ)
  · intro h
    refine ⟨fun e e' ↦ ?_, fun e e' τ hτ1 hτZ ↦ ?_⟩
    · have h0 := h e e' 0 (by exact_mod_cast hZ)
      simp only [phaseCodeSet_apply]
      rw [← neg_zero, InformationTheory.codeCrossCorr_eq_aperiodicCrossCorrSum_neg,
        ← qaryCodeSetACCF_eq_aperiodicCrossCorrSum, h0]
      simp only [true_and]
      split_ifs <;> ring
    · simp only [phaseCodeSet_apply]
      rw [← neg_neg τ, InformationTheory.codeCrossCorr_eq_aperiodicCrossCorrSum_neg,
        ← qaryCodeSetACCF_eq_aperiodicCrossCorrSum]
      have hτ0 : -τ ≠ 0 := by
        intro h0
        have : τ = 0 := neg_eq_zero.mp h0
        subst this; simp at hτ1
      have hneg := h e e' (-τ) (by rw [abs_neg]; exact hτZ)
      rwa [ite_eq_right (fun h' ↦ hτ0 h'.1)] at hneg

/-- **Definition 2 (`def2`, CCC)**: A $q$-ary $(K, K, N)$-complete complementary code (`K = M` and
`Z = N`), bridged to `InformationTheory.IsCompleteComplementaryCode`. -/
def IsQaryCCC {q K N : ℕ} (hq : 0 < q) (C : Fin K → Fin K → Fin N → ZMod q) : Prop :=
  InformationTheory.IsCompleteComplementaryCode K K N (phaseCodeSet hq C)

/-- Definitional formula for `IsQaryCCC`. -/
theorem isQaryCCC_def {q K N : ℕ} (hq : 0 < q) (C : Fin K → Fin K → Fin N → ZMod q) :
    IsQaryCCC hq C = InformationTheory.IsCompleteComplementaryCode K K N (phaseCodeSet hq C) := by
  rfl

/-- **Definition 2 (`def2`, optimal ZCCS)**: A $q$-ary $(K, M, N, Z)$-ZCCS attaining
$K = M \lfloor N / Z \rfloor$. -/
def IsQaryOptimalZCCS {q K M N : ℕ} (hq : 0 < q) (C : Fin K → Fin M → Fin N → ZMod q)
    (Z : ℕ) : Prop :=
  IsQaryZCCS hq C Z ∧ K = M * (N / Z)

/-- Definitional formula for `IsQaryOptimalZCCS`. -/
theorem isQaryOptimalZCCS_def {q K M N : ℕ} (hq : 0 < q)
    (C : Fin K → Fin M → Fin N → ZMod q) (Z : ℕ) :
    IsQaryOptimalZCCS hq C Z = (IsQaryZCCS hq C Z ∧ K = M * (N / Z)) := by
  rfl

end Definition2

/-! ### Definition 3: Symmetrical Z-Complementary Code Sets -/

section Definition3

/-- **Definition 3 (`DEF3`, Eq. (3))**: A family `C : Fin K → Fin M → Fin N → ZMod q` is a
$q$-ary $(K, M, N, Z)$-SZCCS if its lifted phase code set `phaseCodeSet hq C` satisfies
`InformationTheory.IsSymmetricalZCCS (phaseCodeSet hq C) Z`. -/
def IsQarySZCCS {q K M N : ℕ} (hq : 0 < q) (C : Fin K → Fin M → Fin N → ZMod q)
    (Z : ℕ) : Prop :=
  InformationTheory.IsSymmetricalZCCS (phaseCodeSet hq C) Z

/-- Definitional formula for `IsQarySZCCS`. -/
theorem isQarySZCCS_def {q K M N : ℕ} (hq : 0 < q) (C : Fin K → Fin M → Fin N → ZMod q)
    (Z : ℕ) :
    IsQarySZCCS hq C Z = InformationTheory.IsSymmetricalZCCS (phaseCodeSet hq C) Z := by
  rfl

/-- **Equation (3) (`eqn5.3`, P1 and P2)**: For $Z < N$, `IsQarySZCCS hq C Z` is equivalent to
code injectivity together with properties `P1` and `P2` on $\mathcal{T}_1 = \{1, \dots, Z\}$,
$\mathcal{T}_2 = \{N - Z, \dots, N - 1\}$, and $\mathcal{T} = \{1, \dots, N - 1\}$. -/
theorem isQarySZCCS_iff_paper_zones {q K M N Z : ℕ} (hq : 0 < q) (hZN : Z < N)
    (C : Fin K → Fin M → Fin N → ZMod q) :
    IsQarySZCCS hq C Z ↔
      Function.Injective (phaseCodeSet hq C) ∧
      (∀ (e : Fin K) (τ : ℤ),
        τ.natAbs ∈ (Finset.Icc 1 Z ∪ Finset.Icc (N - Z) (N - 1)) ∩ Finset.Icc 1 (N - 1) →
          ∑ l : Fin M, qaryAACF hq (C e l) τ = 0) ∧
      (∀ (e e' : Fin K), e ≠ e' → ∀ (τ : ℤ),
        τ.natAbs ∈ insert 0 (Finset.Icc 1 Z ∪ Finset.Icc (N - Z) (N - 1)) →
          ∑ l : Fin M, qaryACCF hq (C e l) (C e' l) τ = 0) := by
  have hzone : InformationTheory.symmZCZSet N Z =
      Finset.Icc 1 Z ∪ Finset.Icc (N - Z) (N - 1) := by
    ext t
    rw [InformationTheory.mem_symmZCZSet_iff, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hinter :
      (Finset.Icc 1 Z ∪ Finset.Icc (N - Z) (N - 1)) ∩ Finset.Icc 1 (N - 1) =
        InformationTheory.symmZCZSet N Z := by
    rw [← hzone]
    ext t
    rw [Finset.mem_inter, InformationTheory.mem_symmZCZSet_iff, Finset.mem_Icc]
    omega
  rw [isQarySZCCS_def, InformationTheory.isSymmetricalZCCS_iff, hinter, ← hzone]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall₂_congr fun e τ ↦ imp_congr_right fun _ ↦ ?_
    have hsum : (∑ l : Fin M, qaryAACF hq (C e l) τ) =
        Matrix.aperiodicAutoCorrSum (phaseCodeSet hq C e) τ := by
      simp only [phaseCodeSet_apply]
      rw [Matrix.aperiodicAutoCorrSum_apply, ← qaryCodeSetACCF_eq_aperiodicCrossCorrSum,
        qaryCodeSetACCF_def]
      rfl
    rw [hsum]
  · refine forall₃_congr fun e e' _ ↦ forall₂_congr fun τ _ ↦ ?_
    have hsum : (∑ l : Fin M, qaryACCF hq (C e l) (C e' l) τ) =
        Matrix.aperiodicCrossCorrSum (phaseCodeSet hq C e) (phaseCodeSet hq C e') τ := by
      simp only [phaseCodeSet_apply]
      rw [← qaryCodeSetACCF_eq_aperiodicCrossCorrSum, qaryCodeSetACCF_def]
    rw [hsum]

/-- **Lemma 1 optimality (`lem5.1`)**: A $q$-ary $(K, M, N, Z)$-SZCCS is optimal if
$K = \lfloor M N / (Z + 1) \rfloor$, bridged to `InformationTheory.IsOptimalSymmetricalZCCS`. -/
def IsQaryOptimalSZCCS {q K M N : ℕ} (hq : 0 < q) (C : Fin K → Fin M → Fin N → ZMod q)
    (Z : ℕ) : Prop :=
  InformationTheory.IsOptimalSymmetricalZCCS (phaseCodeSet hq C) Z

/-- Definitional formula for `IsQaryOptimalSZCCS`. -/
theorem isQaryOptimalSZCCS_def {q K M N : ℕ} (hq : 0 < q)
    (C : Fin K → Fin M → Fin N → ZMod q) (Z : ℕ) :
    IsQaryOptimalSZCCS hq C Z =
      InformationTheory.IsOptimalSymmetricalZCCS (phaseCodeSet hq C) Z := by
  rfl

end Definition3

/-! ### Multivariable Functions and Little-Endian $p$-ary Sequences -/

section MultivariableFunctions

/-- $\mathbb{Z}_q$-valued sequence $\mathbf{f} = (f_0, f_1, \dots, f_{p^m - 1})$ associated to
a multivariable function $f : \{0, \dots, p-1\}^m \to \mathbb{Z}_q$ via the little-endian base-$p$
digit vector $r = \sum_{i = 1}^m r_i p^{i - 1}$ (`InformationTheory.littleEndianDigit`). -/
def mvfSeq (p q m : ℕ) (hp : 0 < p) (f : (Fin m → Fin p) → ZMod q) :
    Fin (p ^ m) → ZMod q :=
  fun r ↦ f (InformationTheory.littleEndianDigit p m hp r)

/-- Definitional formula for `mvfSeq`. -/
theorem mvfSeq_def (p q m : ℕ) (hp : 0 < p) (f : (Fin m → Fin p) → ZMod q) :
    mvfSeq p q m hp f = fun r ↦ f (InformationTheory.littleEndianDigit p m hp r) := by
  rfl

/-- Pointwise evaluation of `mvfSeq`. -/
@[simp, grind =]
theorem mvfSeq_apply (p q m : ℕ) (hp : 0 < p) (f : (Fin m → Fin p) → ZMod q)
    (r : Fin (p ^ m)) :
    mvfSeq p q m hp f r = f (InformationTheory.littleEndianDigit p m hp r) := by
  rfl

/-- Complex-valued sequence
$\Psi(f) = (\omega_q^{f_0}, \omega_q^{f_1}, \dots, \omega_q^{f_{p^m - 1}})$
associated to a multivariable function $f : \{0, \dots, p-1\}^m \to \mathbb{Z}_q$. -/
noncomputable def mvfComplexSeq (p q m : ℕ) (hp : 0 < p) (hq : 0 < q)
    (f : (Fin m → Fin p) → ZMod q) : Fin (p ^ m) → ℂ :=
  phaseSeq hq (mvfSeq p q m hp f)

/-- Definitional formula for `mvfComplexSeq`. -/
theorem mvfComplexSeq_def (p q m : ℕ) (hp : 0 < p) (hq : 0 < q)
    (f : (Fin m → Fin p) → ZMod q) :
    mvfComplexSeq p q m hp hq f = phaseSeq hq (mvfSeq p q m hp f) := by
  rfl

/-- Pointwise evaluation of `mvfComplexSeq`. -/
@[simp, grind =]
theorem mvfComplexSeq_apply (p q m : ℕ) (hp : 0 < p) (hq : 0 < q)
    (f : (Fin m → Fin p) → ZMod q) (r : Fin (p ^ m)) :
    mvfComplexSeq p q m hp hq f r =
      InformationTheory.rootOfUnity q hq (f (InformationTheory.littleEndianDigit p m hp r)) := by
  rfl

end MultivariableFunctions

/-! ### Lemma 1: Set-Size Upper Bound and Boundary Counterexamples -/

section Lemma1

/-- **Lemma 1 (`lem5.1`, repaired with $0 < M$ and $Z < N$)**: Any unimodular symmetrical
$(K, M, N, Z)$-ZCCS with $0 < M$ and $Z < N$ satisfies
$K \le M \lfloor N / (Z + 1) \rfloor$. -/
theorem qarySZCCS_setSize_upper_bound {K M N Z : ℕ} (hM : 0 < M) (hZN : Z < N)
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ}
    (hC : InformationTheory.IsSymmetricalZCCS C Z)
    (hUnim : ∀ (k : Fin K) (i : Fin M) (j : Fin N), ‖C k i j‖ = 1) :
    K ≤ M * (N / (Z + 1)) :=
  hC.card_le_of_norm_eq_one hM hZN hUnim

/-- **Boundary sharpness for Lemma 1 (`lem5.1`) at $Z = N$**:
`InformationTheory.unitGolayPair` is a unimodular symmetrical $(2, 2, 2, 2)$-ZCCS with $Z = N = 2$
violating $K \le M \lfloor N / (Z + 1) \rfloor$ (`2 > 0`). -/
theorem not_szccs_bound_at_Z_eq_N :
    InformationTheory.IsSymmetricalZCCS InformationTheory.unitGolayPair 2 ∧
      (∀ k i j : Fin 2, ‖InformationTheory.unitGolayPair k i j‖ = 1) ∧
      ¬ (2 ≤ 2 * (2 / (2 + 1))) :=
  InformationTheory.isSymmetricalZCCS_unitGolayPair_two

/-- **Boundary sharpness for Definition 2 (`def2`) when $Z \nmid N$**:
`InformationTheory.zccsDivisibilityCodes` is a unimodular senary type-I $(3, 2, 2, 3)$-ZCCS with
$Z = 2 \nmid 3 = N$ violating $K \le M \lfloor N / Z \rfloor$ (`3 > 2`). -/
theorem not_zccs_bound_when_not_dvd :
    InformationTheory.IsTypeIZCCS 3 2 2 3 InformationTheory.zccsDivisibilityCodes ∧
      ¬ (3 ≤ 2 * (3 / 2)) :=
  InformationTheory.isTypeIZCCS_zccsDivisibilityCodes

end Lemma1

end Papers.arxiv_2305_01442
