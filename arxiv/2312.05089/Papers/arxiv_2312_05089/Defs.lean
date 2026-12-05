module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.EntireLagrange
public import PaperLib.Analysis.Complex.RegularSupershift
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Sort

/-!
# Core Definitions for Analyticity and Supershift with Irregular Sampling

Formalizes the foundational definitions for irregular-sampling superoscillations and supershift of
F. Colombo, I. Sabadini, D. C. Struppa, and A. Yger, *Analyticity and supershift with irregular
sampling* (`arXiv:2312.05089`):

1. **Frequency arrays and generalized trigonometric polynomials**:
   triangular arrays `FreqArray` of non-increasing frequencies in $[-1, 1]$, generalized
   trigonometric polynomials `genTrigPoly`, and superoscillating sequences `IsSuperoscillating`.
2. **Regular sampling and supershift properties**:
   regular sampling frequencies `regularFreq` ($H^{\boldsymbol{\epsilon}}$) and binomial
   amplitudes `regularCoeff` ($T_N^{\boldsymbol{\epsilon}}$), the Supershift Property
   `HasSupershiftProperty` ($({\rm SP})_{\mathscr F}$), the Translation-Commuting Supershift
   Property `HasTranslationCommutingSupershiftProperty` ($({\rm TCSP})_{\mathscr F}$), and
   regular $\mathbb{C}$-supershifts `IsRegularSupershift`, along with
   `regularTrigPoly_printed_phase_counterexample` contrasting the binomial sum with a positive
   exponential prefactor.
3. **Almost regular, irregular, and Lagrange–Hermite sequences**:
   almost regular sampling via Minkowski sums `almostRegularFreqArray` ($H^{\boldsymbol{\Xi}}$),
   almost regular product polynomials `almostRegularTrigPoly` ($T_N^{\boldsymbol{\Xi}}$),
   irregular sampling arrays `IsIrregularSampling`, Lagrange–Hermite interpolatory sequences
   `lagrangeTrigPoly` ($T_{H,N}^{\mathrm{Lag}}$), and uniform convergence in
   $\mathrm{Exp}(\mathbb{C})$ (`TendstoUniformlyInExpC`).

## Main declarations

* `FreqArray`, `genTrigPoly`, `IsParamTrigSeq`, `IsSuperoscillating`: triangular frequency tables,
  generalized trigonometric polynomial sequences, and superoscillation.
* `regularFreq`, `regularFreqArray`, `regularCoeff`, `regularTrigPoly`,
  `regularTrigPoly_eq_mul_pow`, `regularTrigPoly_printed_phase_counterexample`: regular sampling
  and binomial superoscillating sequence.
* `HasSupershiftProperty`, `supershiftDomain`, `HasTranslationCommutingSupershiftProperty`,
  `IsRegularSupershift`: $({\rm SP})_{\mathscr F}$, $({\rm TCSP})_{\mathscr F}$, and regular
  $\mathbb{C}$-supershifts.
* `almostRegularNodes`, `almostRegularFreqArray`, `almostRegularTrigPoly`,
  `IsIrregularSampling`, `lagrangeTrigPoly`, `TendstoUniformlyInExpC`: almost regular and
  irregular sampling constructions and exponential-type convergence.

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* `\label{sect1-eq0}` — `FreqArray`.
* Section 1, Definition 1.1 — `genTrigPoly`, `IsParamTrigSeq`.
* Section 1, Definition 1.2 — `IsSuperoscillating`.
* Section 1, Definition 1.3 — `regularFreq`, `regularFreqArray`.
* Section 1, Example 1.4 — `regularCoeff`, `regularTrigPoly`,
  `regularTrigPoly_eq_mul_pow`, `regularTrigPoly_printed_phase_counterexample`.
* `\label{sect1-def1}` — `HasSupershiftProperty`.
* `\label{sect1-def2}` — `supershiftDomain`, `HasTranslationCommutingSupershiftProperty`.
* `\label{sect2new-def1}` — `IsRegularSupershift`.
* Section 2, Definitions 2.1–2.2 — `almostRegularNodes`,
  `almostRegularFreqArray`, `IsIrregularSampling`.
* `\label{sect1-eq5}`, `\label{sect1-eq5bis}` — `almostRegularTrigPoly`, `lagrangeTrigPoly`.
* `\label{sect3-prop1bis-eq1}` — `TendstoUniformlyInExpC`.

## Formalization notes

* In `main.tex:219`, the closed-form identity prints a positive prefactor
  $\exp(i \epsilon_N x)$, whereas expanding the binomial sum at $h_{N,\nu}^{\boldsymbol{\epsilon}} =
  1 - 2(\nu + \epsilon_N (N - \nu))/N$ yields $\exp(-i \epsilon_N x)$
  (`regularTrigPoly_eq_mul_pow`); `regularTrigPoly_printed_phase_counterexample` refutes the
  positive-phase form at $N = 1$, $\lambda = 1$, $x = \pi/2$ for the null offset sequence with
  $\epsilon_1 = 1/2$ and $\epsilon_N = 0$ ($N \ge 2$).
* Minor typographical slips in `main.tex:669` ($\mathcal{C}(\mathbb{R}, \mathbb{R})$ vs.
  $\mathcal{C}(\mathbb{R}, \mathbb{C})$) and `main.tex:888` (omitted modulus inside
  $(a_{M\kappa,\kappa}^{\boldsymbol{\epsilon}})^{1/\kappa}$) do not affect the formal statements.
-/

public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2312_05089

/-! ### 1. Frequency Arrays and Generalized Trigonometric Polynomials -/

/-- A triangular array $H = [h_{N,\nu}]_{N \ge 1,\, 0 \le \nu \le \nu(N)}$ of non-increasing
frequencies in $[-1, 1]$, indexed by `n : ℕ` corresponding to $N = n + 1 \ge 1$ and
`ν : Fin (deg n + 1)` corresponding to $0 \le \nu \le \nu(N)$. -/
@[ext]
structure FreqArray where
  /-- Upper column index $\nu(n + 1)$ in row $n + 1$. -/
  deg : ℕ → ℕ
  /-- Frequency value $h_{n + 1, \nu}$ at row $n + 1$ and column $\nu$. -/
  freq : ∀ n : ℕ, Fin (deg n + 1) → ℝ
  /-- Every frequency lies in the closed interval $[-1, 1]$. -/
  mem_Icc : ∀ (n : ℕ) (ν : Fin (deg n + 1)), freq n ν ∈ Icc (-1 : ℝ) 1
  /-- Frequencies in each row are ordered non-increasingly: $h_{N,\nu} \ge h_{N,\nu+1}$. -/
  antitone_row : ∀ n : ℕ, Antitone (freq n)

/-- The $(n + 1)$-st generalized trigonometric polynomial
$T_{H, n+1}[a](x) = \sum_{\nu=0}^{\nu(n+1)} C_{H,\nu}(n+1, a) \exp(i x h_{n+1,\nu})$. -/
@[expose] noncomputable def genTrigPoly (H : FreqArray)
    (coeff : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ) (n : ℕ) (a x : ℝ) : ℂ :=
  ∑ ν : Fin (H.deg n + 1),
    coeff n ν a * Complex.exp (Complex.I * (x : ℂ) * (H.freq n ν : ℂ))

/-- Definitional unfolding of `genTrigPoly`. -/
theorem genTrigPoly_def (H : FreqArray) (coeff : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ)
    (n : ℕ) (a x : ℝ) :
    genTrigPoly H coeff n a x =
      ∑ ν : Fin (H.deg n + 1),
        coeff n ν a * Complex.exp (Complex.I * (x : ℂ) * (H.freq n ν : ℂ)) :=
  rfl

/-- An $(A, H)$-sequence of generalized trigonometric polynomials has amplitudes continuous on the
open subset $A \subseteq \mathbb{R}$. -/
@[expose] def IsParamTrigSeq (A : Set ℝ) (H : FreqArray)
    (coeff : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ) : Prop :=
  IsOpen A ∧ ∀ (n : ℕ) (ν : Fin (H.deg n + 1)), ContinuousOn (coeff n ν) A

/-- Definitional unfolding of `IsParamTrigSeq`. -/
theorem isParamTrigSeq_def (A : Set ℝ) (H : FreqArray)
    (coeff : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ) :
    IsParamTrigSeq A H coeff ↔
      IsOpen A ∧ ∀ (n : ℕ) (ν : Fin (H.deg n + 1)), ContinuousOn (coeff n ν) A :=
  Iff.rfl

/-- An $(A, H)$-sequence is **superoscillating** on a nonempty open superoscillating subset
$U \subseteq \mathbb{R}$ if there exist continuous functions $g_H : A \to \mathbb{C}$ and
$C_H : A \to \mathbb{R}$ such that $V = \{a \in A : C_H(a) \ne 0,\, \|g_H(a)\| > 1\}$ is a
nonempty open subset of $\mathbb{R}$ and $T_{H,n+1}[a](x) \to C_H(a) \exp(i g_H(a) x)$ locally
uniformly on $A \times U$. -/
@[expose] def IsSuperoscillating (A U : Set ℝ) (H : FreqArray)
    (coeff : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ) : Prop :=
  IsParamTrigSeq A H coeff ∧
    IsOpen U ∧ U.Nonempty ∧
    ∃ (g : ℝ → ℂ) (C : ℝ → ℝ),
      ContinuousOn g A ∧ ContinuousOn C A ∧
      let V : Set ℝ := {a ∈ A | C a ≠ 0 ∧ 1 < ‖g a‖}
      IsOpen V ∧ V.Nonempty ∧
      TendstoLocallyUniformlyOn (fun n (p : ℝ × ℝ) ↦ genTrigPoly H coeff n p.1 p.2)
        (fun p ↦ (C p.1 : ℂ) * Complex.exp (Complex.I * g p.1 * (p.2 : ℂ))) atTop (A ×ˢ U)

/-! ### 2. Regular Sampling and Supershift Properties -/

/-- A sequence $\boldsymbol{\epsilon} = (\epsilon_{n+1})_{n \ge 0}$ in $[0, 1)$ converging to
$0$. -/
abbrev IsNullOffsetSeq : (ℕ → ℝ) → Prop := PaperLib.Complex.IsNullOffsetSeq

/-- Regular sampling frequency $h_{n+1, \nu}^{\boldsymbol{\epsilon}} =
1 - 2 \frac{\nu + \epsilon_n (n + 1 - \nu)}{n + 1}$ for $0 \le \nu \le n + 1$. -/
noncomputable abbrev regularFreq := PaperLib.Complex.regularFreq

/-- Definitional unfolding of `regularFreq`. -/
theorem regularFreq_def (ε : ℕ → ℝ) (n : ℕ) (ν : Fin (n + 2)) :
    regularFreq ε n ν =
      1 - 2 * (((ν : ℝ) + ε n * (((n + 1 : ℕ) : ℝ) - (ν : ℝ))) / ((n + 1 : ℕ) : ℝ)) :=
  rfl

/-- Every regular sampling frequency lies in $[-1, 1]$ when $\epsilon_n \in [0, 1)$. -/
theorem regularFreq_mem_Icc {ε : ℕ → ℝ} (hε : ∀ n, ε n ∈ Ico (0 : ℝ) 1)
    (n : ℕ) (ν : Fin (n + 2)) :
    regularFreq ε n ν ∈ Icc (-1 : ℝ) 1 :=
  PaperLib.Complex.regularFreq_mem_Icc (Ico_subset_Icc_self (hε n)) ν

/-- Regular sampling frequencies are non-increasing in $\nu$ when $\epsilon_n \in [0, 1)$. -/
theorem regularFreq_antitone {ε : ℕ → ℝ} (hε : ∀ n, ε n ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    Antitone (regularFreq ε n) :=
  PaperLib.Complex.regularFreq_antitone (hε n).2.le

/-- The regular sampling triangular frequency array $H^{\boldsymbol{\epsilon}}$. -/
@[expose] noncomputable def regularFreqArray {ε : ℕ → ℝ} (hε : ∀ n, ε n ∈ Ico (0 : ℝ) 1) :
    FreqArray where
  deg n := n + 1
  freq := regularFreq ε
  mem_Icc := regularFreq_mem_Icc hε
  antitone_row := regularFreq_antitone hε

/-- Binomial superoscillating amplitude
$C_{n+1, \nu}(a) = \binom{n+1}{\nu} \left(\frac{1+a}{2}\right)^{n+1-\nu}
\left(\frac{1-a}{2}\right)^\nu$. -/
noncomputable abbrev regularCoeff := PaperLib.Complex.regularCoeff

/-- Definitional unfolding of `regularCoeff`. -/
theorem regularCoeff_def (n : ℕ) (ν : Fin (n + 2)) (a : ℝ) :
    regularCoeff n ν a =
      ((Nat.choose (n + 1) (ν : ℕ) : ℝ) : ℂ) *
        (((1 + a) / 2 : ℝ) : ℂ) ^ (n + 1 - (ν : ℕ)) *
        (((1 - a) / 2 : ℝ) : ℂ) ^ (ν : ℕ) :=
  rfl

/-- `regularCoeff n ν` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_regularCoeff (n : ℕ) (ν : Fin (n + 2)) : Continuous (regularCoeff n ν) :=
  PaperLib.Complex.continuous_regularCoeff n ν

/-- The regular superoscillating polynomial
$T_{n+1}^{\boldsymbol{\epsilon}}[\lambda](x) = \sum_{\nu=0}^{n+1} C_{n+1,\nu}(\lambda)
\exp(i h_{n+1,\nu}^{\boldsymbol{\epsilon}} x)$. -/
noncomputable abbrev regularTrigPoly := PaperLib.Complex.regularTrigPoly

/-- Closed-form binomial power identity for `regularTrigPoly`:
$T_{n+1}^{\boldsymbol{\epsilon}}[\lambda](x) = \exp(-i \epsilon_n x)
\left(\cos\left(x \frac{1-\epsilon_n}{n+1}\right) + i \lambda
\sin\left(x \frac{1-\epsilon_n}{n+1}\right)\right)^{n+1}$. -/
theorem regularTrigPoly_eq_mul_pow (ε : ℕ → ℝ) (n : ℕ) (lam x : ℝ) :
    regularTrigPoly ε n lam x =
      Complex.exp (-(Complex.I * (ε n : ℂ) * (x : ℂ))) *
        (Complex.cos ((x : ℂ) * ((1 - ε n : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ)) +
          Complex.I * (lam : ℂ) *
            Complex.sin ((x : ℂ) * ((1 - ε n : ℝ) : ℂ) / ((n + 1 : ℕ) : ℂ))) ^ (n + 1) := by
  set N : ℕ := n + 1
  set w : ℂ := (x : ℂ) * ((1 - ε n : ℝ) : ℂ) / (N : ℂ)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hbase :
      (((1 - lam) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * w) +
        (((1 + lam) / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * w) =
      Complex.cos w + Complex.I * (lam : ℂ) * Complex.sin w := by
    rw [show -Complex.I * w = (-w) * Complex.I by ring,
      show Complex.I * w = w * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  have hbin := add_pow
    ((((1 - lam) / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * w))
    ((((1 + lam) / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * w)) (n + 1)
  rw [hbase] at hbin
  change (∑ ν : Fin (n + 2),
      regularCoeff n ν lam * Complex.exp (Complex.I * (x : ℂ) * (regularFreq ε n ν : ℂ))) = _
  rw [hbin, Finset.mul_sum, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_lt : ν < n + 2 := Finset.mem_range.mp hν
  have hν_le : ν ≤ n + 1 := Nat.le_of_lt_succ hν_lt
  simp only [dite_eq_left, hν_lt, regularCoeff_def, mul_pow, ← Complex.exp_nat_mul]
  have hexp_eq :
      -(Complex.I * (ε n : ℂ) * (x : ℂ)) +
        ((ν : ℂ) * (-Complex.I * w) + (((n + 1 - ν : ℕ) : ℂ) * (Complex.I * w))) =
      Complex.I * (x : ℂ) * (regularFreq ε n ⟨ν, hν_lt⟩ : ℂ) := by
    rw [regularFreq_def, Nat.cast_sub hν_le]
    dsimp [w, N]
    push_cast
    field_simp [hN_ne]
    ring
  calc
    ((Nat.choose (n + 1) ν : ℝ) : ℂ) * (((1 + lam) / 2 : ℝ) : ℂ) ^ (n + 1 - ν) *
        (((1 - lam) / 2 : ℝ) : ℂ) ^ ν *
        Complex.exp (Complex.I * (x : ℂ) * (regularFreq ε n ⟨ν, hν_lt⟩ : ℂ))
      = ((Nat.choose (n + 1) ν : ℝ) : ℂ) * (((1 + lam) / 2 : ℝ) : ℂ) ^ (n + 1 - ν) *
          (((1 - lam) / 2 : ℝ) : ℂ) ^ ν *
          (Complex.exp (-(Complex.I * (ε n : ℂ) * (x : ℂ))) *
            (Complex.exp ((ν : ℂ) * (-Complex.I * w)) *
              Complex.exp (((n + 1 - ν : ℕ) : ℂ) * (Complex.I * w)))) := by
        rw [← hexp_eq, Complex.exp_add, Complex.exp_add]
    _ = Complex.exp (-(Complex.I * (ε n : ℂ) * (x : ℂ))) *
          ((((1 - lam) / 2 : ℝ) : ℂ) ^ ν * Complex.exp ((ν : ℂ) * (-Complex.I * w)) *
            ((((1 + lam) / 2 : ℝ) : ℂ) ^ (n + 1 - ν) *
              Complex.exp (((n + 1 - ν : ℕ) : ℂ) * (Complex.I * w))) *
            ((n + 1).choose ν : ℂ)) := by
        push_cast
        ring

/-- Counterexample refuting the positive-phase prefactor $\exp(i \epsilon_N x)$ in place of
$\exp(-i \epsilon_N x)$: for the null offset sequence with $\epsilon_1 = 1/2$ and $\epsilon_N = 0$
($N \ge 2$), at $N = 1$, $\lambda = 1$, and $x = \pi/2$, `regularTrigPoly ε 0 1 (π / 2) = 1`,
whereas the positive-phase formula evaluates to $i$. -/
theorem regularTrigPoly_printed_phase_counterexample :
    let ε : ℕ → ℝ := fun n ↦ if n = 0 then (1 / 2 : ℝ) else 0
    let x : ℝ := Real.pi / 2
    IsNullOffsetSeq ε ∧
      regularTrigPoly ε 0 1 x ≠
        Complex.exp (Complex.I * (ε 0 : ℂ) * (x : ℂ)) *
          (Complex.cos ((x : ℂ) * ((1 - ε 0 : ℝ) : ℂ) / ((0 + 1 : ℕ) : ℂ)) +
            Complex.I * (1 : ℂ) *
              Complex.sin ((x : ℂ) * ((1 - ε 0 : ℝ) : ℂ) / ((0 + 1 : ℕ) : ℂ))) ^ 1 := by
  intro ε x
  refine ⟨⟨fun n ↦ by by_cases hn : n = 0 <;> simp [ε, hn]; norm_num,
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        simp [ε, Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hn)]⟩)⟩, ?_⟩
  intro h_eq
  have hε0 : ε 0 = 1 / 2 := rfl
  rw [regularTrigPoly_eq_mul_pow] at h_eq
  have hw_eq : (x : ℂ) * ((1 - ε 0 : ℝ) : ℂ) / ((0 + 1 : ℕ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by
    rw [hε0]
    dsimp [x]
    push_cast
    ring
  have harg_pos : Complex.I * (ε 0 : ℂ) * (x : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    rw [hε0]
    dsimp [x]
    push_cast
    ring
  have hcos_add_sin :
      Complex.cos ((Real.pi / 4 : ℝ) : ℂ) + Complex.I * (1 : ℂ) *
        Complex.sin ((Real.pi / 4 : ℝ) : ℂ) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, mul_one]
    ring
  rw [hw_eq, harg_pos] at h_eq
  rw [show (0 + 1 : ℕ) = 1 from rfl, show ((1 : ℝ) : ℂ) = 1 from Complex.ofReal_one,
    pow_one, hcos_add_sin, ← Complex.exp_add, ← Complex.exp_add] at h_eq
  have h0 : -(((Real.pi / 4 : ℝ) : ℂ) * Complex.I) + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I = 0 :=
    neg_add_cancel _
  have hpi2 : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I +
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [show ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [h0, Complex.exp_zero, hpi2] at h_eq
  have him := congr_arg Complex.im h_eq
  simp at him

/-- **Supershift Property $({\rm SP})_{\mathscr F}$**:
a map $\psi : A \to \mathscr{F}$ continuous on an open interval $A \supseteq [-1, 1]$ satisfies
$({\rm SP})_{\mathscr F}$ with respect to a superoscillating $(\mathbb{R}, H)$-sequence `(H, coeff)`
if $a \mapsto \sum_{\nu=0}^{\nu(n+1)} C_{H,\nu}(n+1, a) \psi(h_{n+1,\nu})$ converges to $\psi$
uniformly on every compact subset of $A$. -/
@[expose] def HasSupershiftProperty {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
    (A : Set ℝ) (H : FreqArray) (coeff : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ)
    (ψ : ℝ → F) : Prop :=
  IsOpen A ∧ OrdConnected A ∧ Icc (-1 : ℝ) 1 ⊆ A ∧ ContinuousOn ψ A ∧
    (∃ U : Set ℝ, IsSuperoscillating univ U H coeff) ∧
    ∀ K ⊆ A, IsCompact K →
      TendstoUniformlyOn
        (fun n a ↦ ∑ ν : Fin (H.deg n + 1), coeff n ν a • ψ (H.freq n ν))
        ψ atTop K

/-- The translation-commuting supershift domain
$\mathbb{A}(A) = \{(a, a') \in \mathbb{R} \times A : a' + [-1, 1] \subseteq A,\, a + a' \in A\}$. -/
abbrev supershiftDomain := PaperLib.Complex.supershiftDomain

/-- Definitional membership characterization for `supershiftDomain`. -/
@[grind =]
theorem mem_supershiftDomain_iff {A : Set ℝ} {p : ℝ × ℝ} :
    p ∈ supershiftDomain A ↔
      p.2 ∈ A ∧ (∀ h ∈ Icc (-1 : ℝ) 1, p.2 + h ∈ A) ∧ p.1 + p.2 ∈ A :=
  PaperLib.Complex.mem_supershiftDomain_iff A p

/-- **Translation-Commuting Supershift Property $({\rm TCSP})_{\mathscr F}$**:
for a superoscillating $(\mathbb{R}, H)$-sequence `(H, coeff)`, $(a, a') \mapsto
\sum_{\nu=0}^{\nu(n+1)} C_{H,\nu}(n+1, a) \psi(a' + h_{n+1,\nu})$ converges to
$(a, a') \mapsto \psi(a + a')$ uniformly on every compact subset of $\mathbb{A}(A)$. -/
@[expose] def HasTranslationCommutingSupershiftProperty {F : Type*} [AddCommGroup F] [Module ℂ F]
    [UniformSpace F] (A : Set ℝ) (H : FreqArray)
    (coeff : ∀ n : ℕ, Fin (H.deg n + 1) → ℝ → ℂ) (ψ : ℝ → F) : Prop :=
  IsOpen A ∧ OrdConnected A ∧ Icc (-1 : ℝ) 1 ⊆ A ∧ ContinuousOn ψ A ∧
    (∃ U : Set ℝ, IsSuperoscillating univ U H coeff) ∧
    ∀ K ⊆ supershiftDomain A, IsCompact K →
      TendstoUniformlyOn
        (fun n (p : ℝ × ℝ) ↦
          ∑ ν : Fin (H.deg n + 1), coeff n ν p.1 • ψ (p.2 + H.freq n ν))
        (fun p ↦ ψ (p.1 + p.2)) atTop K

/-- **Regular $\mathbb{C}$-supershift**: on an open interval $A \subseteq \mathbb{R}$ of length
strictly greater than $2$, $\psi : A \to \mathbb{C}$ satisfies $({\rm TCSP})_{\mathbb{C}}$ for
every null offset sequence $\boldsymbol{\epsilon} \in [0, 1)^{\mathbb{N}^*}$, and uniformly across
every uniformly null family $\{\boldsymbol{\epsilon}_{\iota'} : \iota' \in I'\}$. -/
abbrev IsRegularSupershift.{u} := PaperLib.Complex.IsRegularSupershift.{u}

/-! ### 3. Almost Regular, Irregular, and Lagrange–Hermite Samplings -/

/-- Almost regular sampling data $\boldsymbol{\Xi} = (\xi_{n+1, k})_{n \ge 0,\, 0 \le k \le n}$
with $\xi_{n+1, k} \in [0, 1]$. -/
@[expose] def IsAlmostRegularData (Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ) : Prop :=
  ∀ (n : ℕ) (k : Fin (n + 1)), Ξ n k ∈ Icc (0 : ℝ) 1

/-- The elementary step $\alpha_{n,k}(\boldsymbol{\Xi}) = \frac{1}{n+1}(1 - \frac{\xi_{n+1,k}}{n+1})
\in [0, \frac{1}{n+1}]$. -/
@[expose] noncomputable def almostRegularStep (Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ) (n : ℕ)
    (k : Fin (n + 1)) : ℝ :=
  (1 - Ξ n k / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `almostRegularStep`. -/
theorem almostRegularStep_def (Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ) (n : ℕ)
    (k : Fin (n + 1)) :
    almostRegularStep Ξ n k = (1 - Ξ n k / ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) :=
  rfl

/-- Signed sum $\sum_{k=0}^n (-1)^{\sigma_k} \alpha_{n,k}(\boldsymbol{\Xi})$ for a sign pattern
$\sigma : \mathrm{Fin}(n+1) \to \mathrm{Bool}$. -/
@[expose] noncomputable def almostRegularSignedSum (Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ) (n : ℕ)
    (σ : Fin (n + 1) → Bool) : ℝ :=
  ∑ k : Fin (n + 1), (if σ k then (-1 : ℝ) else 1) * almostRegularStep Ξ n k

/-- Definitional unfolding of `almostRegularSignedSum`. -/
theorem almostRegularSignedSum_def (Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ) (n : ℕ)
    (σ : Fin (n + 1) → Bool) :
    almostRegularSignedSum Ξ n σ =
      ∑ k : Fin (n + 1), (if σ k then (-1 : ℝ) else 1) * almostRegularStep Ξ n k :=
  rfl

/-- The finite set of Minkowski-sum frequencies
$A_{n+1,1} + \dots + A_{n+1,n+1} \subseteq [-1, 1]$. -/
@[expose] noncomputable def almostRegularNodeFinset (Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ) (n : ℕ) :
    Finset ℝ :=
  Finset.univ.image (almostRegularSignedSum Ξ n)

/-- Every signed sum frequency lies in $[-1, 1]$ and `almostRegularNodeFinset Ξ n` has at most
$2^{n+1}$ elements. -/
theorem almostRegularSignedSum_mem_Icc {Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hΞ : IsAlmostRegularData Ξ) (n : ℕ) (σ : Fin (n + 1) → Bool) :
    almostRegularSignedSum Ξ n σ ∈ Icc (-1 : ℝ) 1 := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hstep_bound : ∀ k : Fin (n + 1), |almostRegularStep Ξ n k| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    intro k
    have h0 : 0 ≤ Ξ n k := (hΞ n k).1
    have h1 : Ξ n k ≤ 1 := (hΞ n k).2
    have hdiv_nn : 0 ≤ Ξ n k / ((n + 1 : ℕ) : ℝ) := div_nonneg h0 hN.le
    have hdiv_le : Ξ n k / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hN).mpr (h1.trans (by exact_mod_cast Nat.le_add_left 1 n))
    rw [almostRegularStep, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hdiv_le) hN.le)]
    exact div_le_div_of_nonneg_right (by linarith) hN.le
  rw [mem_Icc, ← abs_le, almostRegularSignedSum]
  calc
    |∑ k : Fin (n + 1), (if σ k then (-1 : ℝ) else 1) * almostRegularStep Ξ n k|
        ≤ ∑ k : Fin (n + 1), |(if σ k then (-1 : ℝ) else 1) * almostRegularStep Ξ n k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin (n + 1), |almostRegularStep Ξ n k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul]; split_ifs <;> simp
    _ ≤ ∑ _k : Fin (n + 1), (1 / ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ hstep_bound k
    _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_one_div_cancel (ne_of_gt hN)

/-- Cardinality of `almostRegularNodeFinset Ξ n` is positive and at most $2^{n+1}$. -/
theorem card_almostRegularNodeFinset_pos_and_le (Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ) (n : ℕ) :
    0 < (almostRegularNodeFinset Ξ n).card ∧ (almostRegularNodeFinset Ξ n).card ≤ 2 ^ (n + 1) := by
  refine ⟨Finset.card_pos.mpr ⟨almostRegularSignedSum Ξ n (fun _ ↦ false),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
  calc
    (almostRegularNodeFinset Ξ n).card ≤ (Finset.univ : Finset (Fin (n + 1) → Bool)).card :=
      Finset.card_image_le
    _ = 2 ^ (n + 1) := by simp

/-- Decreasingly ordered list of almost regular nodes in row $n + 1$. -/
@[expose] noncomputable def almostRegularNodes (Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ) (n : ℕ) :
    List ℝ :=
  (almostRegularNodeFinset Ξ n).sort (· ≥ ·)

/-- Definitional unfolding of `almostRegularNodes`. -/
theorem almostRegularNodes_def (Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ) (n : ℕ) :
    almostRegularNodes Ξ n = (almostRegularNodeFinset Ξ n).sort (· ≥ ·) :=
  rfl

/-- The almost regular sampling frequency array $H^{\boldsymbol{\Xi}}$ built from
Minkowski sums $A_{n+1,1} + \dots + A_{n+1,n+1}$. -/
@[expose] noncomputable def almostRegularFreqArray {Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hΞ : IsAlmostRegularData Ξ) : FreqArray where
  deg n := (almostRegularNodes Ξ n).length - 1
  freq n ν := (almostRegularNodes Ξ n)[ν.1]'(by
    have hpos : 0 < (almostRegularNodes Ξ n).length := by
      rw [almostRegularNodes, Finset.length_sort]
      exact (card_almostRegularNodeFinset_pos_and_le Ξ n).1
    omega)
  mem_Icc n ν := by
    have hmem : (almostRegularNodes Ξ n)[ν.1]'(by
        have hpos : 0 < (almostRegularNodes Ξ n).length := by
          rw [almostRegularNodes, Finset.length_sort]
          exact (card_almostRegularNodeFinset_pos_and_le Ξ n).1
        omega) ∈ almostRegularNodeFinset Ξ n := by
      rw [← Finset.mem_sort (r := (· ≥ ·))]
      exact List.getElem_mem _
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    rw [← hσ]
    exact almostRegularSignedSum_mem_Icc hΞ n σ
  antitone_row n ν₁ ν₂ hle := by
    have hsort : (almostRegularNodes Ξ n).Pairwise (· ≥ ·) :=
      (almostRegularNodeFinset Ξ n).pairwise_sort (· ≥ ·)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort ν₁.1 ν₂.1 _ _ hlt

/-- Definitional row degree of `almostRegularFreqArray`. -/
theorem almostRegularFreqArray_deg {Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hΞ : IsAlmostRegularData Ξ) (n : ℕ) :
    (almostRegularFreqArray hΞ).deg n = (almostRegularNodes Ξ n).length - 1 :=
  rfl

/-- The almost regular superoscillating product polynomial
$T_{n+1}^{\boldsymbol{\Xi}}[\lambda](x) = \prod_{k=0}^n
\left(\frac{1+\lambda}{2} \exp\left(\frac{ix}{n+1}\left(1 - \frac{\xi_{n+1,k}}{n+1}\right)\right) +
\frac{1-\lambda}{2} \exp\left(-\frac{ix}{n+1}\left(1 - \frac{\xi_{n+1,k}}{n+1}\right)\right)
\right)$. -/
@[expose] noncomputable def almostRegularTrigPoly (Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ) (n : ℕ)
    (lam : ℝ) (z : ℂ) : ℂ :=
  ∏ k : Fin (n + 1),
    ((((1 + lam) / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * z * (almostRegularStep Ξ n k : ℂ)) +
      (((1 - lam) / 2 : ℝ) : ℂ) *
        Complex.exp (-Complex.I * z * (almostRegularStep Ξ n k : ℂ)))

/-- Definitional unfolding of `almostRegularTrigPoly`. -/
theorem almostRegularTrigPoly_def (Ξ : ∀ n : ℕ, Fin (n + 1) → ℝ) (n : ℕ)
    (lam : ℝ) (z : ℂ) :
    almostRegularTrigPoly Ξ n lam z =
      ∏ k : Fin (n + 1),
        ((((1 + lam) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * z * (almostRegularStep Ξ n k : ℂ)) +
          (((1 - lam) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * z * (almostRegularStep Ξ n k : ℂ))) :=
  rfl

/-- **Irregular sampling**: $\nu(N) = N$ for every $N \ge 1$ (`deg n = n + 1`), and for
infinitely many $N$ the step sizes $h_{N,\nu} - h_{N,\nu+1} > 0$ are strictly positive and
non-constant. -/
@[expose] def IsIrregularSampling (H : FreqArray) : Prop :=
  (∀ n : ℕ, H.deg n = n + 1) ∧
    ∃ᶠ n in atTop,
      (∀ (ν : ℕ) (hν : ν < H.deg n),
        0 < H.freq n ⟨ν, by omega⟩ - H.freq n ⟨ν + 1, by omega⟩) ∧
      ∃ (ν₁ ν₂ : ℕ) (h₁ : ν₁ < H.deg n) (h₂ : ν₂ < H.deg n),
        H.freq n ⟨ν₁, by omega⟩ - H.freq n ⟨ν₁ + 1, by omega⟩ ≠
          H.freq n ⟨ν₂, by omega⟩ - H.freq n ⟨ν₂ + 1, by omega⟩

/-- Lagrange–Hermite interpolation amplitude
$L_{H, n+1, \nu}(a) = \prod_{\nu' \ne \nu} \frac{a - h_{n+1,\nu'}}{h_{n+1,\nu} - h_{n+1,\nu'}}$
expressed via `Lagrange.cramerWeight`. -/
@[expose] noncomputable def lagrangeCoeff (H : FreqArray) (n : ℕ) (ν : Fin (H.deg n + 1))
    (a : ℝ) : ℂ :=
  ((Lagrange.cramerWeight (H.freq n) a ν : ℝ) : ℂ)

/-- Definitional unfolding of `lagrangeCoeff`. -/
theorem lagrangeCoeff_def (H : FreqArray) (n : ℕ) (ν : Fin (H.deg n + 1)) (a : ℝ) :
    lagrangeCoeff H n ν a = ((Lagrange.cramerWeight (H.freq n) a ν : ℝ) : ℂ) :=
  rfl

/-- The Lagrange–Hermite superoscillating interpolant
$T_{H,n+1}^{\mathrm{Lag}}[a](z) = \sum_{\nu=0}^{\nu(n+1)} L_{H,n+1,\nu}(a) e^{i h_{n+1,\nu} z}$. -/
@[expose] noncomputable def lagrangeTrigPoly (H : FreqArray) (n : ℕ) (a : ℝ) (z : ℂ) : ℂ :=
  ∑ ν : Fin (H.deg n + 1),
    lagrangeCoeff H n ν a * Complex.exp (Complex.I * (H.freq n ν : ℂ) * z)

/-- Definitional unfolding of `lagrangeTrigPoly`. -/
theorem lagrangeTrigPoly_def (H : FreqArray) (n : ℕ) (a : ℝ) (z : ℂ) :
    lagrangeTrigPoly H n a z =
      ∑ ν : Fin (H.deg n + 1),
        lagrangeCoeff H n ν a * Complex.exp (Complex.I * (H.freq n ν : ℂ) * z) :=
  rfl

/-- Uniform convergence in the space $\mathrm{Exp}(\mathbb{C})$ of entire functions of exponential
type with respect to an auxiliary parameter $\alpha \in \Lambda$: each $f_{n,\alpha}$ is entire,
the family satisfies a uniform exponential growth bound $\|f_{n,\alpha}(z)\| \le A e^{B \|z\|}$,
and $f_{n,\alpha}(z) \to f_\infty(\alpha, z)$ uniformly on $\Lambda \times K_{\mathbb{C}}$ for
every compact $K_{\mathbb{C}} \subseteq \mathbb{C}$. -/
@[expose] def TendstoUniformlyInExpC {Λ : Type*} (f : ℕ → Λ → ℂ → ℂ) (fLim : Λ → ℂ → ℂ) :
    Prop :=
  (∀ n α, Differentiable ℂ (f n α)) ∧
    (∃ A > 0, ∃ B > 0, ∀ n α z, ‖f n α z‖ ≤ A * Real.exp (B * ‖z‖)) ∧
    ∀ KC : Set ℂ, IsCompact KC →
      TendstoUniformlyOn (fun n (q : Λ × ℂ) ↦ f n q.1 q.2)
        (fun q ↦ fLim q.1 q.2) atTop (univ ×ˢ KC)

end Papers.arxiv_2312_05089
