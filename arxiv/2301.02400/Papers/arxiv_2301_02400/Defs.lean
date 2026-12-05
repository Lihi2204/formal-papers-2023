module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Ghosh, Sudhan Majhi, Shubhabrata
   Paul, "A Direct Construction of Optimal 2D-ZCACS with Flexible Array Size and Large Set
   Size", arXiv:2301.02400 (v1), https://arxiv.org/abs/2301.02400. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ComplementaryCode.ArrayCorrelation2D
public import PaperLib.InformationTheory.Coding.ComplementaryCode.BlockModulation2D
public import PaperLib.InformationTheory.Coding.ComplementaryCode.CorrelationBound
public import PaperLib.InformationTheory.Coding.ComplementaryCode.MultivariablePhase
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Definitions for `arXiv:2301.02400v1`: MVF Construction of 2D-CCC and 2D-ZCACS

This module defines the paper-specific parameter scales, radix/mixed-radix coordinate maps,
multivariable phase functions $f$, $a_t^\theta$, $M^{\mathbf{c},\mathbf{d}}$, and
$b_t^{\theta,\mathbf{c},\mathbf{d}}$, and the resulting 2D array families $\mathbf{A}^t$ and
$\Omega_t^{\mathbf{c},\mathbf{d}}$ from Sections 2–3 of Ghosh–Majhi–Paul (`arXiv:2301.02400v1`).

## Main declarations

* `omegaRoot`, `phaseMatrix`: complex root $\omega_n = \exp(2\pi i / n)$ and phase array
  $\psi_\lambda(g)$.
* `innerRowLen`, `innerColLen`, `outerRowLen`, `outerColLen`, `lambdaVal`, `deltaVal`, `alphaVal`,
  `setSizeVal`: array dimensions, modulus LCMs $\lambda, \delta$, and code set sizes $\alpha,
  \alpha_1$.
* `innerRowCoord`, `innerColCoord`, `innerRowEquiv`, `innerColEquiv`, `thetaEquiv`,
  `outerWeightEquiv`, `proposedSetEquiv`: little-endian radix and mixed-radix coordinate
  bijections matching $\phi(\gamma), \phi(\mu), \phi(\gamma'), \phi(\mu'), \Theta, T, S$.
* `mvfF`, `aFun`, `cccArrayA`, `mvfM`, `bFun`, `zcacsArrayOmega`, `proposedFamilyS`,
  `outerWeightMatrix`: paper multivariable functions and constructed array families, together
  with the block-modulation bridge `zcacsArrayOmega_eq_blockModArray2D`.

## Source correspondence

* `sn-article.tex`:
  - Section 2 (`sn-article.tex:175,240-338`): `omegaRoot`, `phaseMatrix`, `innerRowLen`,
    `innerColLen`, `lambdaVal`, `innerRowCoord`, `innerColCoord`, `thetaEquiv`, `mvfF`, `aFun`,
    `cccArrayA`.
  - Section 3 (`sn-article.tex:351-447`): `outerRowLen`, `outerColLen`, `deltaVal`, `alphaVal`,
    `setSizeVal`, `mvfM`, `bFun`, `zcacsArrayOmega`, `proposedFamilyS`,
    `zcacsArrayOmega_eq_blockModArray2D`.
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2301_02400

section RootsAndMatrices

/-- Primitive $n$-th root of unity $\omega_n = \exp(2\pi i / n)$ for positive $n \in \mathbb{N}$.
-/
noncomputable def omegaRoot (n : ℕ) (_hn : 0 < n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- Definitional formula for `omegaRoot`. -/
theorem omegaRoot_def (n : ℕ) (hn : 0 < n) :
    omegaRoot n hn = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by rfl

/-- Integer power of `omegaRoot` equals `InformationTheory.rootOfUnity`. -/
@[simp]
theorem omegaRoot_zpow_eq_rootOfUnity (n : ℕ) (hn : 0 < n) (k : ℤ) :
    omegaRoot n hn ^ k = InformationTheory.rootOfUnity n hn (k : ZMod n) := by
  rw [omegaRoot_def, InformationTheory.rootOfUnity_intCast hn k, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Natural-number power of `omegaRoot` equals `InformationTheory.rootOfUnity`. -/
@[simp]
theorem omegaRoot_pow_eq_rootOfUnity (n : ℕ) (hn : 0 < n) (k : ℕ) :
    omegaRoot n hn ^ k = InformationTheory.rootOfUnity n hn (k : ZMod n) := by
  simpa using omegaRoot_zpow_eq_rootOfUnity n hn (k : ℤ)

/-- `omegaRoot n hn` equals `InformationTheory.rootOfUnity n hn 1`. -/
theorem omegaRoot_eq_rootOfUnity_one (n : ℕ) (hn : 0 < n) :
    omegaRoot n hn = InformationTheory.rootOfUnity n hn (1 : ZMod n) := by
  simpa using omegaRoot_pow_eq_rootOfUnity n hn 1

/-- Every power of `omegaRoot` has unit norm. -/
theorem norm_omegaRoot_zpow (n : ℕ) (hn : 0 < n) (k : ℤ) :
    ‖omegaRoot n hn ^ k‖ = 1 := by
  rw [omegaRoot_zpow_eq_rootOfUnity, InformationTheory.norm_rootOfUnity]

/-- Phase matrix $\psi_\lambda(g)$ with $(r, c)$-entry $\omega_\lambda^{g(r, c)}$. -/
noncomputable def phaseMatrix {R C : ℕ} (q : ℕ) (hq : 0 < q)
    (g : Fin R → Fin C → ℤ) : Matrix (Fin R) (Fin C) ℂ :=
  Matrix.of fun r c ↦ omegaRoot q hq ^ g r c

/-- Definitional formula for `phaseMatrix`. -/
theorem phaseMatrix_def {R C : ℕ} (q : ℕ) (hq : 0 < q) (g : Fin R → Fin C → ℤ) :
    phaseMatrix q hq g = Matrix.of fun r c ↦ omegaRoot q hq ^ g r c := by rfl

/-- Entrywise evaluation of `phaseMatrix`. -/
@[simp]
theorem phaseMatrix_apply {R C : ℕ} (q : ℕ) (hq : 0 < q) (g : Fin R → Fin C → ℤ)
    (r : Fin R) (c : Fin C) :
    phaseMatrix q hq g r c = omegaRoot q hq ^ g r c := by rfl

/-- Entrywise norm of `phaseMatrix` is $1$. -/
theorem norm_phaseMatrix_apply {R C : ℕ} (q : ℕ) (hq : 0 < q) (g : Fin R → Fin C → ℤ)
    (r : Fin R) (c : Fin C) :
    ‖phaseMatrix q hq g r c‖ = 1 := by
  rw [phaseMatrix_apply, norm_omegaRoot_zpow]

end RootsAndMatrices

section DimensionParameters

/-- Inner row length $m = \prod_{i = 1}^{a} p_i^{m_i}$. -/
@[expose] def innerRowLen {a : ℕ} (p m : Fin a → ℕ) : ℕ :=
  ∏ i : Fin a, p i ^ m i

/-- Definitional formula for `innerRowLen`. -/
theorem innerRowLen_def {a : ℕ} (p m : Fin a → ℕ) :
    innerRowLen p m = ∏ i : Fin a, p i ^ m i := by rfl

/-- Positivity of `innerRowLen` whenever every base $p_i > 0$. -/
theorem innerRowLen_pos {a : ℕ} {p m : Fin a → ℕ} (hp : ∀ i, 0 < p i) :
    0 < innerRowLen p m :=
  Finset.prod_pos fun i _ ↦ pow_pos (hp i) (m i)

/-- Inner column length $n = \prod_{j = 1}^{b} q_j^{n_j}$. -/
@[expose] def innerColLen {b : ℕ} (q n : Fin b → ℕ) : ℕ :=
  ∏ j : Fin b, q j ^ n j

/-- Definitional formula for `innerColLen`. -/
theorem innerColLen_def {b : ℕ} (q n : Fin b → ℕ) :
    innerColLen q n = ∏ j : Fin b, q j ^ n j := by rfl

/-- Positivity of `innerColLen` whenever every base $q_j > 0$. -/
theorem innerColLen_pos {b : ℕ} {q n : Fin b → ℕ} (hq : ∀ j, 0 < q j) :
    0 < innerColLen q n :=
  Finset.prod_pos fun j _ ↦ pow_pos (hq j) (n j)

/-- Outer row block count $m' = \prod_{i' = 1}^{a'} p'_{i'}$. -/
@[expose] def outerRowLen {a' : ℕ} (p' : Fin a' → ℕ) : ℕ :=
  ∏ i' : Fin a', p' i'

/-- Definitional formula for `outerRowLen`. -/
theorem outerRowLen_def {a' : ℕ} (p' : Fin a' → ℕ) :
    outerRowLen p' = ∏ i' : Fin a', p' i' := by rfl

/-- Positivity of `outerRowLen` whenever every factor $p'_{i'} > 0$. -/
theorem outerRowLen_pos {a' : ℕ} {p' : Fin a' → ℕ} (hp' : ∀ i', 0 < p' i') :
    0 < outerRowLen p' :=
  Finset.prod_pos fun i' _ ↦ hp' i'

/-- Outer column block count $n' = \prod_{j' = 1}^{b'} q'_{j'}$. -/
@[expose] def outerColLen {b' : ℕ} (q' : Fin b' → ℕ) : ℕ :=
  ∏ j' : Fin b', q' j'

/-- Definitional formula for `outerColLen`. -/
theorem outerColLen_def {b' : ℕ} (q' : Fin b' → ℕ) :
    outerColLen q' = ∏ j' : Fin b', q' j' := by rfl

/-- Positivity of `outerColLen` whenever every factor $q'_{j'} > 0$. -/
theorem outerColLen_pos {b' : ℕ} {q' : Fin b' → ℕ} (hq' : ∀ j', 0 < q' j') :
    0 < outerColLen q' :=
  Finset.prod_pos fun j' _ ↦ hq' j'

/-- Inner phase modulus $\lambda = \mathrm{lcm}(p_1, \dots, p_a, q_1, \dots, q_b)$. -/
def lambdaVal {a b : ℕ} (p : Fin a → ℕ) (q : Fin b → ℕ) : ℕ :=
  Nat.lcm (Finset.univ.lcm p) (Finset.univ.lcm q)

/-- Definitional formula for `lambdaVal`. -/
theorem lambdaVal_def {a b : ℕ} (p : Fin a → ℕ) (q : Fin b → ℕ) :
    lambdaVal p q = Nat.lcm (Finset.univ.lcm p) (Finset.univ.lcm q) := by rfl

private lemma finset_lcm_pos {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ x ∈ s, 0 < f x) :
    0 < s.lcm f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.lcm_insert]
    have hfx : 0 < f x := hf x (Finset.mem_insert_self x s)
    have hfs : 0 < s.lcm f := ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hfx) (Nat.ne_of_gt hfs))

/-- Positivity of `lambdaVal` when all bases are positive. -/
theorem lambdaVal_pos {a b : ℕ} {p : Fin a → ℕ} {q : Fin b → ℕ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    0 < lambdaVal p q := by
  rw [lambdaVal_def]
  have hp0 : Finset.univ.lcm p ≠ 0 := Nat.ne_of_gt (finset_lcm_pos _ _ fun i _ ↦ hp i)
  have hq0 : Finset.univ.lcm q ≠ 0 := Nat.ne_of_gt (finset_lcm_pos _ _ fun j _ ↦ hq j)
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hp0 hq0)

/-- Each $p_i$ divides `lambdaVal p q`. -/
theorem dvd_lambdaVal_left {a b : ℕ} (p : Fin a → ℕ) (q : Fin b → ℕ) (i : Fin a) :
    p i ∣ lambdaVal p q :=
  dvd_trans (Finset.dvd_lcm (Finset.mem_univ i)) (Nat.dvd_lcm_left _ _)

/-- Each $q_j$ divides `lambdaVal p q`. -/
theorem dvd_lambdaVal_right {a b : ℕ} (p : Fin a → ℕ) (q : Fin b → ℕ) (j : Fin b) :
    q j ∣ lambdaVal p q :=
  dvd_trans (Finset.dvd_lcm (Finset.mem_univ j)) (Nat.dvd_lcm_right _ _)

/-- Outer phase modulus
$\delta = \mathrm{lcm}(\lambda, p'_1, \dots, p'_{a'}, q'_1, \dots, q'_{b'})$. -/
def deltaVal {a b a' b' : ℕ} (p : Fin a → ℕ) (q : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ) : ℕ :=
  Nat.lcm (lambdaVal p q) (Nat.lcm (Finset.univ.lcm p') (Finset.univ.lcm q'))

/-- Definitional formula for `deltaVal`. -/
theorem deltaVal_def {a b a' b' : ℕ} (p : Fin a → ℕ) (q : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ) :
    deltaVal p q p' q' =
      Nat.lcm (lambdaVal p q) (Nat.lcm (Finset.univ.lcm p') (Finset.univ.lcm q')) := by rfl

/-- Positivity of `deltaVal` when all bases are positive. -/
theorem deltaVal_pos {a b a' b' : ℕ} {p : Fin a → ℕ} {q : Fin b → ℕ}
    {p' : Fin a' → ℕ} {q' : Fin b' → ℕ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j') :
    0 < deltaVal p q p' q' := by
  rw [deltaVal_def]
  have h1 : lambdaVal p q ≠ 0 := Nat.ne_of_gt (lambdaVal_pos hp hq)
  have h2 : Finset.univ.lcm p' ≠ 0 := Nat.ne_of_gt (finset_lcm_pos _ _ fun i' _ ↦ hp' i')
  have h3 : Finset.univ.lcm q' ≠ 0 := Nat.ne_of_gt (finset_lcm_pos _ _ fun j' _ ↦ hq' j')
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero h1 (Nat.lcm_ne_zero h2 h3))

/-- `lambdaVal p q` divides `deltaVal p q p' q'`. -/
theorem lambdaVal_dvd_deltaVal {a b a' b' : ℕ} (p : Fin a → ℕ) (q : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ) :
    lambdaVal p q ∣ deltaVal p q p' q' :=
  Nat.dvd_lcm_left _ _

/-- Each $p'_{i'}$ divides `deltaVal p q p' q'`. -/
theorem dvd_deltaVal_outer_left {a b a' b' : ℕ} (p : Fin a → ℕ) (q : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ) (i' : Fin a') :
    p' i' ∣ deltaVal p q p' q' :=
  dvd_trans (Finset.dvd_lcm (Finset.mem_univ i'))
    (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))

/-- Each $q'_{j'}$ divides `deltaVal p q p' q'`. -/
theorem dvd_deltaVal_outer_right {a b a' b' : ℕ} (p : Fin a → ℕ) (q : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ) (j' : Fin b') :
    q' j' ∣ deltaVal p q p' q' :=
  dvd_trans (Finset.dvd_lcm (Finset.mem_univ j'))
    (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _))

/-- Constituent count $\alpha = \left(\prod_{i = 1}^a p_i^{k_i}\right)
\left(\prod_{j = 1}^b q_j^{r_j}\right)$. -/
@[expose] def alphaVal {a b : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ) : ℕ :=
  (∏ i : Fin a, p i ^ k i) * (∏ j : Fin b, q j ^ r j)

/-- Definitional formula for `alphaVal`. -/
theorem alphaVal_def {a b : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ) :
    alphaVal p k q r = (∏ i : Fin a, p i ^ k i) * (∏ j : Fin b, q j ^ r j) := by rfl

/-- Positivity of `alphaVal` whenever all bases are positive. -/
theorem alphaVal_pos {a b : ℕ} {p k : Fin a → ℕ} {q r : Fin b → ℕ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    0 < alphaVal p k q r :=
  Nat.mul_pos (Finset.prod_pos fun i _ ↦ pow_pos (hp i) _)
    (Finset.prod_pos fun j _ ↦ pow_pos (hq j) _)

/-- Constructed 2D-ZCACS set size $\alpha_1 = m' n' \alpha$. -/
@[expose] def setSizeVal {a b a' b' : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ) : ℕ :=
  alphaVal p k q r * (outerRowLen p' * outerColLen q')

/-- Definitional formula for `setSizeVal`. -/
theorem setSizeVal_def {a b a' b' : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ) :
    setSizeVal p k q r p' q' = alphaVal p k q r * (outerRowLen p' * outerColLen q') := by rfl

/-- Equivalence $\alpha_1 = (\prod p'_{i'})(\prod q'_{j'}) \alpha$. -/
theorem setSizeVal_eq_mul_alphaVal {a b a' b' : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ) :
    setSizeVal p k q r p' q' = outerRowLen p' * outerColLen q' * alphaVal p k q r := by
  rw [setSizeVal_def]; ring

end DimensionParameters

section RadixCoordinates

/-- Mixed-radix coordinate extraction on `Fin (∏ i, B i)`. -/
def blockDigit {a : ℕ} (B : Fin a → ℕ) (hB : ∀ i, 0 < B i)
    (x : Fin (∏ i : Fin a, B i)) (i : Fin a) : Fin (B i) :=
  InformationTheory.mixedRadixDigit B hB x i

/-- Definitional formula for `blockDigit`. -/
theorem blockDigit_def {a : ℕ} (B : Fin a → ℕ) (hB : ∀ i, 0 < B i)
    (x : Fin (∏ i : Fin a, B i)) (i : Fin a) :
    blockDigit B hB x i = InformationTheory.mixedRadixDigit B hB x i := by rfl

/-- Evaluation of `blockDigit` as `mixedRadixDigit`. -/
@[simp]
theorem blockDigit_val {a : ℕ} (B : Fin a → ℕ) (hB : ∀ i, 0 < B i)
    (x : Fin (∏ i : Fin a, B i)) (i : Fin a) :
    (blockDigit B hB x i).val =
      (x.val / InformationTheory.mixedRadixStride B i) % B i := by
  rw [blockDigit_def, InformationTheory.mixedRadixDigit_val]

/-- Little-endian base-$p_i$ digit vector $\boldsymbol{\gamma}_i \in \mathbb{A}_{p_i}^{m_i}$
associated to $\gamma \in \mathrm{Fin}\, m$. -/
def innerRowCoord {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    (γ : Fin (innerRowLen p m)) (i : Fin a) (e : Fin (m i)) : Fin (p i) :=
  InformationTheory.littleEndianDigit (p i) (m i) (hp i)
    (blockDigit (fun i ↦ p i ^ m i) (fun i ↦ pow_pos (hp i) _) γ i) e

/-- Definitional formula for `innerRowCoord`. -/
theorem innerRowCoord_def {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    (γ : Fin (innerRowLen p m)) (i : Fin a) (e : Fin (m i)) :
    innerRowCoord p m hp γ i e =
      InformationTheory.littleEndianDigit (p i) (m i) (hp i)
        (blockDigit (fun i ↦ p i ^ m i) (fun i ↦ pow_pos (hp i) _) γ i) e := by rfl

/-- Bijection $\phi \colon \mathrm{Fin}\, m \xrightarrow{\sim}
\prod_{i=1}^a \mathbb{A}_{p_i}^{m_i}$. -/
def innerRowEquiv {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i) :
    Fin (innerRowLen p m) ≃ ((i : Fin a) → Fin (m i) → Fin (p i)) :=
  (InformationTheory.mixedRadixEquiv (fun i ↦ p i ^ m i) (fun i ↦ pow_pos (hp i) _)).trans
    (Equiv.piCongrRight fun i ↦ InformationTheory.littleEndianDigitEquiv (p i) (m i) (hp i))

/-- Forward evaluation of `innerRowEquiv`. -/
@[simp]
theorem innerRowEquiv_apply {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    (γ : Fin (innerRowLen p m)) (i : Fin a) (e : Fin (m i)) :
    innerRowEquiv p m hp γ i e = innerRowCoord p m hp γ i e := by
  change (InformationTheory.littleEndianDigitEquiv (p i) (m i) (hp i))
    ((InformationTheory.mixedRadixEquiv (fun i ↦ p i ^ m i) (fun i ↦ pow_pos (hp i) _)) γ i) e = _
  rw [InformationTheory.littleEndianDigitEquiv_apply]
  exact congrArg (InformationTheory.littleEndianDigit (p i) (m i) (hp i) · e)
    (congrFun (InformationTheory.mixedRadixEquiv_apply _ _ γ) i)

/-- Natural-number value of `(innerRowEquiv p m hp).symm x`. -/
theorem innerRowEquiv_symm_val {a : ℕ} (p m : Fin a → ℕ) (hp : ∀ i, 0 < p i)
    (x : (i : Fin a) → Fin (m i) → Fin (p i)) :
    ((innerRowEquiv p m hp).symm x).val =
      ∑ i : Fin a, (∑ e : Fin (m i), (x i e).val * p i ^ e.val) *
        InformationTheory.mixedRadixStride (fun i ↦ p i ^ m i) i := by
  change ((InformationTheory.mixedRadixEquiv (fun i ↦ p i ^ m i)
      (fun i ↦ pow_pos (hp i) _)).symm
    (fun i ↦ (InformationTheory.littleEndianDigitEquiv (p i) (m i) (hp i)).symm (x i))).val = _
  rw [InformationTheory.mixedRadixEquiv_symm_val]
  simp only [InformationTheory.littleEndianDigitEquiv_symm_val]

/-- Little-endian base-$q_j$ digit vector $\boldsymbol{\mu}_j \in \mathbb{A}_{q_j}^{n_j}$
associated to $\mu \in \mathrm{Fin}\, n$. -/
def innerColCoord {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    (μ : Fin (innerColLen q n)) (j : Fin b) (o : Fin (n j)) : Fin (q j) :=
  InformationTheory.littleEndianDigit (q j) (n j) (hq j)
    (blockDigit (fun j ↦ q j ^ n j) (fun j ↦ pow_pos (hq j) _) μ j) o

/-- Definitional formula for `innerColCoord`. -/
theorem innerColCoord_def {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    (μ : Fin (innerColLen q n)) (j : Fin b) (o : Fin (n j)) :
    innerColCoord q n hq μ j o =
      InformationTheory.littleEndianDigit (q j) (n j) (hq j)
        (blockDigit (fun j ↦ q j ^ n j) (fun j ↦ pow_pos (hq j) _) μ j) o := by rfl

/-- Bijection $\phi \colon \mathrm{Fin}\, n \xrightarrow{\sim}
\prod_{j=1}^b \mathbb{A}_{q_j}^{n_j}$. -/
def innerColEquiv {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j) :
    Fin (innerColLen q n) ≃ ((j : Fin b) → Fin (n j) → Fin (q j)) :=
  (InformationTheory.mixedRadixEquiv (fun j ↦ q j ^ n j) (fun j ↦ pow_pos (hq j) _)).trans
    (Equiv.piCongrRight fun j ↦ InformationTheory.littleEndianDigitEquiv (q j) (n j) (hq j))

/-- Forward evaluation of `innerColEquiv`. -/
@[simp]
theorem innerColEquiv_apply {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    (μ : Fin (innerColLen q n)) (j : Fin b) (o : Fin (n j)) :
    innerColEquiv q n hq μ j o = innerColCoord q n hq μ j o := by
  change (InformationTheory.littleEndianDigitEquiv (q j) (n j) (hq j))
    ((InformationTheory.mixedRadixEquiv (fun j ↦ q j ^ n j) (fun j ↦ pow_pos (hq j) _)) μ j) o = _
  rw [InformationTheory.littleEndianDigitEquiv_apply]
  exact congrArg (InformationTheory.littleEndianDigit (q j) (n j) (hq j) · o)
    (congrFun (InformationTheory.mixedRadixEquiv_apply _ _ μ) j)

/-- Natural-number value of `(innerColEquiv q n hq).symm y`. -/
theorem innerColEquiv_symm_val {b : ℕ} (q n : Fin b → ℕ) (hq : ∀ j, 0 < q j)
    (y : (j : Fin b) → Fin (n j) → Fin (q j)) :
    ((innerColEquiv q n hq).symm y).val =
      ∑ j : Fin b, (∑ o : Fin (n j), (y j o).val * q j ^ o.val) *
        InformationTheory.mixedRadixStride (fun j ↦ q j ^ n j) j := by
  change ((InformationTheory.mixedRadixEquiv (fun j ↦ q j ^ n j)
      (fun j ↦ pow_pos (hq j) _)).symm
    (fun j ↦ (InformationTheory.littleEndianDigitEquiv (q j) (n j) (hq j)).symm (y j))).val = _
  rw [InformationTheory.mixedRadixEquiv_symm_val]
  simp only [InformationTheory.littleEndianDigitEquiv_symm_val]

/-- Bijection identifying `Fin (alphaVal p k q r)` with the paper index set
$\Theta = T = \prod_i \mathrm{Fin}(p_i^{k_i}) \times \prod_j \mathrm{Fin}(q_j^{r_j})$. -/
def thetaEquiv {a b : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    Fin (alphaVal p k q r) ≃
      ((i : Fin a) → Fin (p i ^ k i)) × ((j : Fin b) → Fin (q j ^ r j)) :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr
      (InformationTheory.mixedRadixEquiv (fun i ↦ p i ^ k i) (fun i ↦ pow_pos (hp i) _))
      (InformationTheory.mixedRadixEquiv (fun j ↦ q j ^ r j) (fun j ↦ pow_pos (hq j) _)))

/-- Forward evaluation of `thetaEquiv`. -/
@[simp]
theorem thetaEquiv_apply {a b : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (θ : Fin (alphaVal p k q r)) :
    thetaEquiv p k q r hp hq θ =
      (InformationTheory.mixedRadixDigit (fun i ↦ p i ^ k i) (fun i ↦ pow_pos (hp i) _)
        (finProdFinEquiv.symm θ).1,
       InformationTheory.mixedRadixDigit (fun j ↦ q j ^ r j) (fun j ↦ pow_pos (hq j) _)
        (finProdFinEquiv.symm θ).2) := by
  change ((InformationTheory.mixedRadixEquiv (fun i ↦ p i ^ k i) (fun i ↦ pow_pos (hp i) _))
      (finProdFinEquiv.symm θ).1,
    (InformationTheory.mixedRadixEquiv (fun j ↦ q j ^ r j) (fun j ↦ pow_pos (hq j) _))
      (finProdFinEquiv.symm θ).2) = _
  rw [InformationTheory.mixedRadixEquiv_apply, InformationTheory.mixedRadixEquiv_apply]

/-- Bijection identifying `Fin (outerRowLen p' * outerColLen q')` with outer block indices
$(\mathbf{c}, \mathbf{d}) \in \prod_{i'} \mathrm{Fin}(p'_{i'}) \times
\prod_{j'} \mathrm{Fin}(q'_{j'})$. -/
def outerWeightEquiv {a' b' : ℕ} (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j') :
    Fin (outerRowLen p' * outerColLen q') ≃
      ((i' : Fin a') → Fin (p' i')) × ((j' : Fin b') → Fin (q' j')) :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr
      (InformationTheory.mixedRadixEquiv p' hp')
      (InformationTheory.mixedRadixEquiv q' hq'))

/-- Forward evaluation of `outerWeightEquiv`. -/
@[simp]
theorem outerWeightEquiv_apply {a' b' : ℕ} (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (w : Fin (outerRowLen p' * outerColLen q')) :
    outerWeightEquiv p' q' hp' hq' w =
      (InformationTheory.mixedRadixDigit p' hp' (finProdFinEquiv.symm w).1,
       InformationTheory.mixedRadixDigit q' hq' (finProdFinEquiv.symm w).2) :=
  Prod.ext (InformationTheory.mixedRadixEquiv_apply p' hp' _)
    (InformationTheory.mixedRadixEquiv_apply q' hq' _)

/-- Bijection identifying `Fin (setSizeVal p k q r p' q')` with
$T \times \left(\prod_{i'} \mathrm{Fin}(p'_{i'})\right) \times
\left(\prod_{j'} \mathrm{Fin}(q'_{j'})\right)$. -/
def proposedSetEquiv {a b a' b' : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j') :
    Fin (setSizeVal p k q r p' q') ≃
      Fin (alphaVal p k q r) ×
        (((i' : Fin a') → Fin (p' i')) × ((j' : Fin b') → Fin (q' j'))) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (outerWeightEquiv p' q' hp' hq'))

/-- Forward evaluation of `proposedSetEquiv`. -/
@[simp]
theorem proposedSetEquiv_apply {a b a' b' : ℕ} (p k : Fin a → ℕ) (q r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (idx : Fin (setSizeVal p k q r p' q')) :
    proposedSetEquiv p k q r p' q' hp' hq' idx =
      ((finProdFinEquiv.symm idx).1,
        outerWeightEquiv p' q' hp' hq' (finProdFinEquiv.symm idx).2) := by rfl

end RadixCoordinates

section MultivariableConstructions

/-- Base multivariable function $f(\phi(\gamma), \phi(\mu))$ from (7) of `arXiv:2301.02400v1`. -/
def mvfF {a b : ℕ} (p m : Fin a → ℕ) (q n : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (γ : Fin (innerRowLen p m)) (μ : Fin (innerColLen q n)) : ℤ :=
  let lam := lambdaVal p q
  let γDig := innerRowCoord p m hp γ
  let μDig := innerColCoord q n hq μ
  (∑ i : Fin a, ((lam / p i : ℕ) : ℤ) *
    ∑ e : Fin (m i - 1),
      (γDig i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
      (γDig i (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ)) +
  (∑ i : Fin a, ∑ e : Fin (m i), d i e * (γDig i e : ℤ)) +
  (∑ j : Fin b, ((lam / q j : ℕ) : ℤ) *
    ∑ o : Fin (n j - 1),
      (μDig j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
      (μDig j (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ)) +
  (∑ j : Fin b, ∑ o : Fin (n j), c j o * (μDig j o : ℤ))

/-- Definitional formula for `mvfF`. -/
theorem mvfF_def {a b : ℕ} (p m : Fin a → ℕ) (q n : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (γ : Fin (innerRowLen p m)) (μ : Fin (innerColLen q n)) :
    mvfF p m q n hp hq π σ d c γ μ =
      (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
        ∑ e : Fin (m i - 1),
          (innerRowCoord p m hp γ i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
          (innerRowCoord p m hp γ i (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ)) +
      (∑ i : Fin a, ∑ e : Fin (m i), d i e * (innerRowCoord p m hp γ i e : ℤ)) +
      (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
        ∑ o : Fin (n j - 1),
          (innerColCoord q n hq μ j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
          (innerColCoord q n hq μ j (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ)) +
      (∑ j : Fin b, ∑ o : Fin (n j), c j o * (innerColCoord q n hq μ j o : ℤ)) := by rfl

/-- Phase function $a_t^\theta(\phi(\gamma), \phi(\mu))$ from (9) of `arXiv:2301.02400v1`. -/
def aFun {a b : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (t θ : Fin (alphaVal p k q r))
    (γ : Fin (innerRowLen p m)) (μ : Fin (innerColLen q n)) : ℤ :=
  let lam := lambdaVal p q
  let γDig := innerRowCoord p m hp γ
  let μDig := innerColCoord q n hq μ
  let θPair := thetaEquiv p k q r hp hq θ
  let tPair := thetaEquiv p k q r hp hq t
  mvfF p m q n hp hq π σ d c γ μ +
    (∑ i : Fin a, ((lam / p i : ℕ) : ℤ) *
      (γDig i (π i ⟨0, hm i⟩) : ℤ) * (θPair.1 i : ℤ)) +
    (∑ j : Fin b, ((lam / q j : ℕ) : ℤ) *
      (μDig j (σ j ⟨0, hn j⟩) : ℤ) * (θPair.2 j : ℤ)) +
    (∑ i : Fin a, ((lam / p i : ℕ) : ℤ) *
      (γDig i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) * (tPair.1 i : ℤ)) +
    (∑ j : Fin b, ((lam / q j : ℕ) : ℤ) *
      (μDig j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) * (tPair.2 j : ℤ)) +
    dTheta θ

/-- Definitional formula for `aFun`. -/
theorem aFun_def {a b : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (t θ : Fin (alphaVal p k q r))
    (γ : Fin (innerRowLen p m)) (μ : Fin (innerColLen q n)) :
    aFun p m k q n r hp hq hm hn π σ d c dTheta t θ γ μ =
      mvfF p m q n hp hq π σ d c γ μ +
        (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
          (innerRowCoord p m hp γ i (π i ⟨0, hm i⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq θ).1 i : ℤ)) +
        (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
          (innerColCoord q n hq μ j (σ j ⟨0, hn j⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq θ).2 j : ℤ)) +
        (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
          (innerRowCoord p m hp γ i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).1 i : ℤ)) +
        (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
          (innerColCoord q n hq μ j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).2 j : ℤ)) +
        dTheta θ := by rfl

/-- Ordered set of arrays $\mathbf{A}^t = \{\psi_\lambda(a_t^\theta) : \theta \in \Theta\}$ from
Lemma 3 of `arXiv:2301.02400v1`. -/
noncomputable def cccArrayA {a b : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (t θ : Fin (alphaVal p k q r)) :
    Matrix (Fin (innerRowLen p m)) (Fin (innerColLen q n)) ℂ :=
  phaseMatrix (lambdaVal p q) (lambdaVal_pos hp hq)
    (aFun p m k q n r hp hq hm hn π σ d c dTheta t θ)

/-- Entrywise evaluation of `cccArrayA`. -/
@[simp]
theorem cccArrayA_apply {a b : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (t θ : Fin (alphaVal p k q r))
    (γ : Fin (innerRowLen p m)) (μ : Fin (innerColLen q n)) :
    cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ γ μ =
      omegaRoot (lambdaVal p q) (lambdaVal_pos hp hq) ^
        aFun p m k q n r hp hq hm hn π σ d c dTheta t θ γ μ := by rfl

/-- Outer multivariable function $M^{\mathbf{c}',\mathbf{d}'}(\phi(\gamma'), \phi(\mu'))$ from
(16) of `arXiv:2301.02400v1`. -/
def mvfM {a b a' b' : ℕ} (p m : Fin a → ℕ) (q n : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (c' : Fin a' → ℕ) (d' : Fin b' → ℕ)
    (γ' : Fin (outerRowLen p' * innerRowLen p m))
    (μ' : Fin (outerColLen q' * innerColLen q n)) : ℤ :=
  let lam := lambdaVal p q
  let delt := deltaVal p q p' q'
  let γSplit := finProdFinEquiv.symm γ'
  let μSplit := finProdFinEquiv.symm μ'
  let γOuter := InformationTheory.mixedRadixDigit p' hp' γSplit.1
  let μOuter := InformationTheory.mixedRadixDigit q' hq' μSplit.1
  ((delt / lam : ℕ) : ℤ) * mvfF p m q n hp hq π σ d c γSplit.2 μSplit.2 +
    (∑ i' : Fin a', (c' i' : ℤ) * ((delt / p' i' : ℕ) : ℤ) * (γOuter i' : ℤ)) +
    (∑ j' : Fin b', (d' j' : ℤ) * ((delt / q' j' : ℕ) : ℤ) * (μOuter j' : ℤ))

/-- Phase function $b_t^{\theta,\mathbf{c}',\mathbf{d}'}$ from (17) of `arXiv:2301.02400v1`. -/
def bFun {a b a' b' : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (c' : Fin a' → ℕ) (d' : Fin b' → ℕ)
    (t θ : Fin (alphaVal p k q r))
    (γ' : Fin (outerRowLen p' * innerRowLen p m))
    (μ' : Fin (outerColLen q' * innerColLen q n)) : ℤ :=
  let lam := lambdaVal p q
  let delt := deltaVal p q p' q'
  let γSplit := finProdFinEquiv.symm γ'
  let μSplit := finProdFinEquiv.symm μ'
  let γDig := innerRowCoord p m hp γSplit.2
  let μDig := innerColCoord q n hq μSplit.2
  let θPair := thetaEquiv p k q r hp hq θ
  let tPair := thetaEquiv p k q r hp hq t
  mvfM p m q n p' q' hp hq hp' hq' π σ d c c' d' γ' μ' +
    (∑ i : Fin a, ((delt / p i : ℕ) : ℤ) *
      (γDig i (π i ⟨0, hm i⟩) : ℤ) * (θPair.1 i : ℤ)) +
    (∑ j : Fin b, ((delt / q j : ℕ) : ℤ) *
      (μDig j (σ j ⟨0, hn j⟩) : ℤ) * (θPair.2 j : ℤ)) +
    (∑ i : Fin a, ((delt / p i : ℕ) : ℤ) *
      (γDig i (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) * (tPair.1 i : ℤ)) +
    (∑ j : Fin b, ((delt / q j : ℕ) : ℤ) *
      (μDig j (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) * (tPair.2 j : ℤ)) +
    ((delt / lam : ℕ) : ℤ) * dTheta θ

private lemma div_mul_div_eq_div {delt lam p : ℕ} (hp : 0 < p) (hlam : 0 < lam)
    (hpl : p ∣ lam) (hld : lam ∣ delt) :
    (delt / lam) * (lam / p) = delt / p := by
  rcases hpl with ⟨k1, rfl⟩
  rcases hld with ⟨k2, rfl⟩
  have hk1 : 0 < k1 := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hlam
  have h1 : p * k1 * k2 / (p * k1) = k2 := Nat.mul_div_right k2 (Nat.mul_pos hp hk1)
  have h2 : p * k1 / p = k1 := Nat.mul_div_right k1 hp
  have h3 : p * k1 * k2 / p = k1 * k2 := by
    rw [mul_assoc, Nat.mul_div_right _ hp]
  rw [h1, h2, h3, mul_comm k2 k1]

/-- Equation (18) of `arXiv:2301.02400v1`:
$b_t^{\theta,\mathbf{c}',\mathbf{d}'} = \frac{\delta}{\lambda} a_t^\theta +
\sum_{i'=1}^{a'} c'_{i'} \frac{\delta}{p'_{i'}} \gamma'_{i'} +
\sum_{j'=1}^{b'} d'_{j'} \frac{\delta}{q'_{j'}} \mu'_{j'}$. -/
theorem bFun_eq_aFun_add {a b a' b' : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (c' : Fin a' → ℕ) (d' : Fin b' → ℕ)
    (t θ : Fin (alphaVal p k q r))
    (γ' : Fin (outerRowLen p' * innerRowLen p m))
    (μ' : Fin (outerColLen q' * innerColLen q n)) :
    bFun p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta c' d' t θ γ' μ' =
      ((deltaVal p q p' q' / lambdaVal p q : ℕ) : ℤ) *
          aFun p m k q n r hp hq hm hn π σ d c dTheta t θ
            (finProdFinEquiv.symm γ').2 (finProdFinEquiv.symm μ').2 +
        (∑ i' : Fin a', (c' i' : ℤ) * ((deltaVal p q p' q' / p' i' : ℕ) : ℤ) *
          (InformationTheory.mixedRadixDigit p' hp' (finProdFinEquiv.symm γ').1 i' : ℤ)) +
        (∑ j' : Fin b', (d' j' : ℤ) * ((deltaVal p q p' q' / q' j' : ℕ) : ℤ) *
          (InformationTheory.mixedRadixDigit q' hq' (finProdFinEquiv.symm μ').1 j' : ℤ)) := by
  have hp_div : ∀ i : Fin a,
      (deltaVal p q p' q' / lambdaVal p q) * (lambdaVal p q / p i) = deltaVal p q p' q' / p i :=
    fun i ↦ div_mul_div_eq_div (hp i) (lambdaVal_pos hp hq) (dvd_lambdaVal_left p q i)
      (lambdaVal_dvd_deltaVal p q p' q')
  have hq_div : ∀ j : Fin b,
      (deltaVal p q p' q' / lambdaVal p q) * (lambdaVal p q / q j) = deltaVal p q p' q' / q j :=
    fun j ↦ div_mul_div_eq_div (hq j) (lambdaVal_pos hp hq) (dvd_lambdaVal_right p q j)
      (lambdaVal_dvd_deltaVal p q p' q')
  dsimp only [bFun, mvfM, aFun]
  have hp_divZ : ∀ i : Fin a,
      ((deltaVal p q p' q' / lambdaVal p q : ℕ) : ℤ) * ((lambdaVal p q / p i : ℕ) : ℤ) =
        ((deltaVal p q p' q' / p i : ℕ) : ℤ) := fun i ↦ by
    exact_mod_cast hp_div i
  have hq_divZ : ∀ j : Fin b,
      ((deltaVal p q p' q' / lambdaVal p q : ℕ) : ℤ) * ((lambdaVal p q / q j : ℕ) : ℤ) =
        ((deltaVal p q p' q' / q j : ℕ) : ℤ) := fun j ↦ by
    exact_mod_cast hq_div j
  simp only [mul_add, Finset.mul_sum]
  have h1 : ∀ i : Fin a,
      ((deltaVal p q p' q' / lambdaVal p q : ℕ) : ℤ) *
        (((lambdaVal p q / p i : ℕ) : ℤ) *
          (innerRowCoord p m hp (finProdFinEquiv.symm γ').2 i (π i ⟨0, hm i⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq θ).1 i : ℤ)) =
        ((deltaVal p q p' q' / p i : ℕ) : ℤ) *
          (innerRowCoord p m hp (finProdFinEquiv.symm γ').2 i (π i ⟨0, hm i⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq θ).1 i : ℤ) := fun i ↦ by
    rw [← mul_assoc, ← mul_assoc, hp_divZ i]
  have h2 : ∀ j : Fin b,
      ((deltaVal p q p' q' / lambdaVal p q : ℕ) : ℤ) *
        (((lambdaVal p q / q j : ℕ) : ℤ) *
          (innerColCoord q n hq (finProdFinEquiv.symm μ').2 j (σ j ⟨0, hn j⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq θ).2 j : ℤ)) =
        ((deltaVal p q p' q' / q j : ℕ) : ℤ) *
          (innerColCoord q n hq (finProdFinEquiv.symm μ').2 j (σ j ⟨0, hn j⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq θ).2 j : ℤ) := fun j ↦ by
    rw [← mul_assoc, ← mul_assoc, hq_divZ j]
  have h3 : ∀ i : Fin a,
      ((deltaVal p q p' q' / lambdaVal p q : ℕ) : ℤ) *
        (((lambdaVal p q / p i : ℕ) : ℤ) *
          (innerRowCoord p m hp (finProdFinEquiv.symm γ').2 i
            (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).1 i : ℤ)) =
        ((deltaVal p q p' q' / p i : ℕ) : ℤ) *
          (innerRowCoord p m hp (finProdFinEquiv.symm γ').2 i
            (π i ⟨m i - 1, Nat.sub_lt (hm i) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).1 i : ℤ) := fun i ↦ by
    rw [← mul_assoc, ← mul_assoc, hp_divZ i]
  have h4 : ∀ j : Fin b,
      ((deltaVal p q p' q' / lambdaVal p q : ℕ) : ℤ) *
        (((lambdaVal p q / q j : ℕ) : ℤ) *
          (innerColCoord q n hq (finProdFinEquiv.symm μ').2 j
            (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).2 j : ℤ)) =
        ((deltaVal p q p' q' / q j : ℕ) : ℤ) *
          (innerColCoord q n hq (finProdFinEquiv.symm μ').2 j
            (σ j ⟨n j - 1, Nat.sub_lt (hn j) zero_lt_one⟩) : ℤ) *
          ((thetaEquiv p k q r hp hq t).2 j : ℤ) := fun j ↦ by
    rw [← mul_assoc, ← mul_assoc, hq_divZ j]
  simp_rw [h1, h2, h3, h4]
  ring

/-- Outer block-weight matrix $W_{\mathbf{c}',\mathbf{d}'}(\sigma, \rho) =
\left(\prod_{i'=1}^{a'} \omega_{p'_{i'}}^{c'_{i'} \sigma_{i'}}\right)
\left(\prod_{j'=1}^{b'} \omega_{q'_{j'}}^{d'_{j'} \rho_{j'}}\right)$. -/
noncomputable def outerWeightMatrix {a' b' : ℕ} (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (c' : Fin a' → ℕ) (d' : Fin b' → ℕ) :
    Matrix (Fin (outerRowLen p')) (Fin (outerColLen q')) ℂ :=
  Matrix.of fun σ ρ ↦
    (∏ i' : Fin a',
      omegaRoot (p' i') (hp' i') ^
        ((c' i' : ℤ) * (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ))) *
    (∏ j' : Fin b',
      omegaRoot (q' j') (hq' j') ^
        ((d' j' : ℤ) * (InformationTheory.mixedRadixDigit q' hq' ρ j' : ℤ)))

/-- Entrywise evaluation of `outerWeightMatrix`. -/
@[simp]
theorem outerWeightMatrix_apply {a' b' : ℕ} (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (c' : Fin a' → ℕ) (d' : Fin b' → ℕ)
    (σ : Fin (outerRowLen p')) (ρ : Fin (outerColLen q')) :
    outerWeightMatrix p' q' hp' hq' c' d' σ ρ =
      (∏ i' : Fin a',
        omegaRoot (p' i') (hp' i') ^
          ((c' i' : ℤ) * (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ))) *
      (∏ j' : Fin b',
        omegaRoot (q' j') (hq' j') ^
          ((d' j' : ℤ) * (InformationTheory.mixedRadixDigit q' hq' ρ j' : ℤ))) := by rfl

/-- Ordered set of arrays $\Omega_t^{\mathbf{c}',\mathbf{d}'} =
\{\psi_\delta(b_t^{\theta,\mathbf{c}',\mathbf{d}'}) : \theta \in \Theta\}$ from (19) of
`arXiv:2301.02400v1`. -/
noncomputable def zcacsArrayOmega {a b a' b' : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (c' : Fin a' → ℕ) (d' : Fin b' → ℕ)
    (t θ : Fin (alphaVal p k q r)) :
    Matrix (Fin (outerRowLen p' * innerRowLen p m))
      (Fin (outerColLen q' * innerColLen q n)) ℂ :=
  phaseMatrix (deltaVal p q p' q') (deltaVal_pos hp hq hp' hq')
    (bFun p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta c' d' t θ)

/-- Entrywise evaluation of `zcacsArrayOmega`. -/
@[simp]
theorem zcacsArrayOmega_apply {a b a' b' : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (c' : Fin a' → ℕ) (d' : Fin b' → ℕ)
    (t θ : Fin (alphaVal p k q r))
    (γ' : Fin (outerRowLen p' * innerRowLen p m))
    (μ' : Fin (outerColLen q' * innerColLen q n)) :
    zcacsArrayOmega p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta c' d' t θ γ' μ' =
      omegaRoot (deltaVal p q p' q') (deltaVal_pos hp hq hp' hq') ^
        bFun p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta c' d' t θ γ' μ' := by rfl

/-- Indexed family $S = \{\Omega_t^{\mathbf{c}',\mathbf{d}'} : t \in T,\,
0 \le c'_{i'} < p'_{i'},\, 0 \le d'_{j'} < q'_{j'}\}$ from Theorem 1 of
`arXiv:2301.02400v1`. -/
noncomputable def proposedFamilyS {a b a' b' : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (idx : Fin (setSizeVal p k q r p' q'))
    (θ : Fin (alphaVal p k q r)) :
    Matrix (Fin (outerRowLen p' * innerRowLen p m))
      (Fin (outerColLen q' * innerColLen q n)) ℂ :=
  let decoded := proposedSetEquiv p k q r p' q' hp' hq' idx
  zcacsArrayOmega p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta
    (fun i' ↦ (decoded.2.1 i').val) (fun j' ↦ (decoded.2.2 j').val) decoded.1 θ

/-- Definitional evaluation of `proposedFamilyS` in terms of `zcacsArrayOmega`. -/
@[simp]
theorem proposedFamilyS_apply {a b a' b' : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (idx : Fin (setSizeVal p k q r p' q'))
    (θ : Fin (alphaVal p k q r)) :
    proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta idx θ =
      zcacsArrayOmega p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta
        (fun i' ↦ ((proposedSetEquiv p k q r p' q' hp' hq' idx).2.1 i').val)
        (fun j' ↦ ((proposedSetEquiv p k q r p' q' hp' hq' idx).2.2 j').val)
        (proposedSetEquiv p k q r p' q' hp' hq' idx).1 θ := by rfl

private lemma omegaRoot_zpow_mul_div {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ∣ q)
    (x : ℤ) :
    omegaRoot q hq ^ (((q / p : ℕ) : ℤ) * x) = omegaRoot p hp ^ x := by
  rw [omegaRoot_zpow_eq_rootOfUnity, omegaRoot_zpow_eq_rootOfUnity,
    Int.cast_mul, Int.cast_natCast]
  exact InformationTheory.rootOfUnity_mul_div hp hq hpq x

private lemma outerTerm_eq {a' delt : ℕ} (p' : Fin a' → ℕ) (hp' : ∀ i', 0 < p' i')
    (hdelt : 0 < delt) (hdvd : ∀ i', p' i' ∣ delt) (c' : Fin a' → ℕ)
    (σ : Fin (∏ i', p' i')) (i' : Fin a') :
    InformationTheory.rootOfUnity delt hdelt
      (((c' i' : ℤ) * ((delt / p' i' : ℕ) : ℤ) *
        (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ) : ℤ) : ZMod delt) =
    omegaRoot (p' i') (hp' i') ^
      ((c' i' : ℤ) * (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ)) := by
  have hmul :
      (((c' i' : ℤ) * ((delt / p' i' : ℕ) : ℤ) *
        (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ) : ℤ) : ZMod delt) =
      ((delt / p' i' : ℕ) : ZMod delt) *
        (((c' i' : ℤ) * (InformationTheory.mixedRadixDigit p' hp' σ i' : ℤ) : ℤ) : ZMod delt) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    ring
  rw [hmul, InformationTheory.rootOfUnity_mul_div (hp' i') hdelt (hdvd i'),
    omegaRoot_zpow_eq_rootOfUnity]

/-- Every constructed outer array $\Omega_t^{\mathbf{c}',\mathbf{d}'}_\theta$ equals the 2D block
modulation of $\mathbf{A}^t_\theta$ by `outerWeightMatrix`. -/
theorem zcacsArrayOmega_eq_blockModArray2D {a b a' b' : ℕ} (p m k : Fin a → ℕ)
    (q n r : Fin b → ℕ) (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ)
    (c' : Fin a' → ℕ) (d' : Fin b' → ℕ)
    (t θ : Fin (alphaVal p k q r)) :
    zcacsArrayOmega p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta c' d' t θ =
      Matrix.blockModArray2D (innerRowLen_pos hp) (innerColLen_pos hq)
        (cccArrayA p m k q n r hp hq hm hn π σ d c dTheta t θ)
        (outerWeightMatrix p' q' hp' hq' c' d') := by
  ext γ' μ'
  rw [zcacsArrayOmega_apply, bFun_eq_aFun_add, Matrix.blockModArray2D_apply, cccArrayA_apply,
    outerWeightMatrix_apply]
  have hlam : 0 < lambdaVal p q := lambdaVal_pos hp hq
  have hdelt : 0 < deltaVal p q p' q' := deltaVal_pos hp hq hp' hq'
  have hγSplit : finProdFinEquiv.symm γ' =
      (⟨γ'.val / innerRowLen p m, (Nat.div_lt_iff_lt_mul (innerRowLen_pos hp)).mpr γ'.isLt⟩,
       ⟨γ'.val % innerRowLen p m, Nat.mod_lt _ (innerRowLen_pos hp)⟩) := by rfl
  have hμSplit : finProdFinEquiv.symm μ' =
      (⟨μ'.val / innerColLen q n, (Nat.div_lt_iff_lt_mul (innerColLen_pos hq)).mpr μ'.isLt⟩,
       ⟨μ'.val % innerColLen q n, Nat.mod_lt _ (innerColLen_pos hq)⟩) := by rfl
  rw [omegaRoot_zpow_eq_rootOfUnity, Int.cast_add, Int.cast_add, Int.cast_sum, Int.cast_sum,
    InformationTheory.rootOfUnity_add hdelt, InformationTheory.rootOfUnity_add hdelt,
    InformationTheory.rootOfUnity_sum hdelt, InformationTheory.rootOfUnity_sum hdelt]
  have hpart1 :
      InformationTheory.rootOfUnity (deltaVal p q p' q') hdelt
        ((((deltaVal p q p' q' / lambdaVal p q : ℕ) : ℤ) *
          aFun p m k q n r hp hq hm hn π σ d c dTheta t θ
            (finProdFinEquiv.symm γ').2 (finProdFinEquiv.symm μ').2 : ℤ) :
          ZMod (deltaVal p q p' q')) =
      omegaRoot (lambdaVal p q) hlam ^
        aFun p m k q n r hp hq hm hn π σ d c dTheta t θ
          ⟨γ'.val % innerRowLen p m, Nat.mod_lt _ (innerRowLen_pos hp)⟩
          ⟨μ'.val % innerColLen q n, Nat.mod_lt _ (innerColLen_pos hq)⟩ := by
    rw [← omegaRoot_zpow_eq_rootOfUnity (deltaVal p q p' q') hdelt,
      omegaRoot_zpow_mul_div hlam hdelt (lambdaVal_dvd_deltaVal p q p' q'), hγSplit, hμSplit]
  have hpart2 :
      (∏ i' : Fin a', InformationTheory.rootOfUnity (deltaVal p q p' q') hdelt
        (((c' i' : ℤ) * ((deltaVal p q p' q' / p' i' : ℕ) : ℤ) *
          (InformationTheory.mixedRadixDigit p' hp' (finProdFinEquiv.symm γ').1 i' : ℤ) : ℤ) :
          ZMod (deltaVal p q p' q'))) =
      ∏ i' : Fin a', omegaRoot (p' i') (hp' i') ^
        ((c' i' : ℤ) * (InformationTheory.mixedRadixDigit p' hp'
          ⟨γ'.val / innerRowLen p m,
            (Nat.div_lt_iff_lt_mul (innerRowLen_pos hp)).mpr γ'.isLt⟩ i' : ℤ)) := by
    refine Finset.prod_congr rfl fun i' _ ↦ ?_
    exact (outerTerm_eq p' hp' hdelt (dvd_deltaVal_outer_left p q p' q') c'
      (finProdFinEquiv.symm γ').1 i')
  have hpart3 :
      (∏ j' : Fin b', InformationTheory.rootOfUnity (deltaVal p q p' q') hdelt
        (((d' j' : ℤ) * ((deltaVal p q p' q' / q' j' : ℕ) : ℤ) *
          (InformationTheory.mixedRadixDigit q' hq' (finProdFinEquiv.symm μ').1 j' : ℤ) : ℤ) :
          ZMod (deltaVal p q p' q'))) =
      ∏ j' : Fin b', omegaRoot (q' j') (hq' j') ^
        ((d' j' : ℤ) * (InformationTheory.mixedRadixDigit q' hq'
          ⟨μ'.val / innerColLen q n,
            (Nat.div_lt_iff_lt_mul (innerColLen_pos hq)).mpr μ'.isLt⟩ j' : ℤ)) := by
    refine Finset.prod_congr rfl fun j' _ ↦ ?_
    exact (outerTerm_eq q' hq' hdelt (dvd_deltaVal_outer_right p q p' q') d'
      (finProdFinEquiv.symm μ').1 j')
  rw [hpart1, hpart2, hpart3, mul_assoc]
  rfl

end MultivariableConstructions

end Papers.arxiv_2301_02400
