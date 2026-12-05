module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge R. Bolaños-Servín, "Asymptotic
   equivalence of a subclass of WCLT non degenerate GKSL generator", arXiv:2305.10514 (v1),
   https://arxiv.org/abs/2305.10514v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10514.CPAsymptoticEquivalence

/-!
# Toeplitz Class of Non-Degenerate WCLT QMS Generators

This module formalizes Definition 5 in Section 2.3 and Section 5 of Bolaños-Servín
(`arXiv:2305.10514v1`):
- **Definition 5**: Toeplitz and circulant QMS generators via invariance of
  the diagonal subspaces $\mathcal{V}_l$ or cyclic-diagonal subspaces $\mathcal{B}_j$ together with
  a GKSL representation having a CP Toeplitz or CP circulant dissipative part.
- **Harmonic oscillator WCLT construction** (Equation (15) / `\label{WCLT}`): Non-degenerate system
  Hamiltonian $H_S = \sum_{m=0}^{n-1} m\omega |e_m\rangle\langle e_m|$, interaction operator
  $D = \sum_{i=0}^{n-1} S^i$, Bohr-frequency jump operators
  $D_m = \sum_{i=0}^{n-(m+1)} P_i D P_{m+i} = S^m$,
  and WCLT generator $\mathcal{L}_T^{(n)}(x) = \Phi^{(n)}(x) + G^{(n)*} x + x G^{(n)}$, bridged
  to `Matrix.gklsGenerator` and `Matrix.IsQDSGenerator`.
- **Definition 16** and **Lemma 17(1)–(3)**: Partial sums
  $s, \tilde{s}, s(k), \tilde{s}(k)$ and their exact summation identities.
- **Theorem 18(1)–(3)** (`\label{WCLT-iso}` and Equation (16) / `\label{G-theo}`) and
  **Theorem 19**: Diagonal-block and cyclic-diagonal-block representations of the non-dissipative
  part $\Psi(x) = G^{(n)*} x + x G^{(n)}$ and of the full WCLT generator $\mathcal{L}_T^{(n)}$.

## Source correspondence
- Section 2.3 (Definition 5 / `\label{GKSL-def}`) and Section 5 (`\label{wclt-ae}`: Equation (15) /
  `\label{WCLT}`, Definition 16, Lemma 17 / `\label{aux}`, Theorem 18 / `\label{WCLT-iso}`,
  Equation (16) / `\label{G-theo}`, and Theorem 19).

## Formalization Notes
- Lemma 17(1): under the standing assumption $\Gamma_m^\pm \ge 0$, the non-strict inequality
  $\frac{s(k) + s(k + j)}{2} \le s$ holds unconditionally (`wcltRatePartialSum_avg_le`), whereas
  strict inequality $<$ requires $\Gamma_m^+ > 0$ (`wcltRatePartialSum_avg_lt`).
- Lemma 17(2): missing factor $\frac{1}{2}$ on the right-hand side corrected to
  $\frac{n - 1}{2} \sum_{m=1}^{n-1} m(\Gamma_m^+ + \Gamma_m^-)$.
- Theorem 18(3): bound $\|\Psi\| \le s$ omits the imaginary Hamiltonian contribution
  $\tilde{s}(k) - \tilde{s}(k + |l|)$; corrected to
  $\|\Psi\|_{\mathrm{op}} \le \sqrt{s^2 + \tilde{s}_{\mathrm{abs}}^2}$ (with
  $\|\Psi\|_{\mathrm{op}} \le s$ when $\zeta = 0$).
-/

@[expose] public section

namespace Papers.arxiv_2305_10514

open scoped BigOperators Matrix ComplexOrder

section QMSGeneratorDefinitions

/-- A linear operator $\mathcal{L} : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ is a *Toeplitz QMS
generator* if every diagonal subspace $\mathcal{V}_l$ is $\mathcal{L}$-invariant and $\mathcal{L}$
admits a GKSL representation $\mathcal{L}(x) = \Phi(x) + G^* x + x G$ where $\Phi$ is a CP
Toeplitz operator ($t_m \ge 0$) and $G = -\frac{1}{2} \Phi(1_n) - \mathrm{i} H$ with $H = H^*$. -/
def IsToeplitzQMSGenerator (n : ℕ) (ℒ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  (∀ l : DiagIdx n, ∀ x ∈ diagSubspace n l.1, ℒ x ∈ diagSubspace n l.1) ∧
    ∃ (t : ℤ → ℝ) (H : Matrix (Fin n) (Fin n) ℂ),
      (∀ m : ℤ, 0 ≤ t m) ∧ H.IsHermitian ∧
      ∀ x : Matrix (Fin n) (Fin n) ℂ,
        let G : Matrix (Fin n) (Fin n) ℂ :=
          -((1 / 2 : ℂ) • cpToeplitzOp n t 1) - Complex.I • H
        ℒ x = cpToeplitzOp n t x + Gᴴ * x + x * G

/-- A linear operator $\mathcal{L} : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ is a *circulant QMS
generator* if every cyclic-diagonal subspace $\mathcal{B}_j$ is $\mathcal{L}$-invariant and
$\mathcal{L}$ admits a GKSL representation $\mathcal{L}(x) = \tilde{\Phi}(x) + G^* x + x G$ where
$\tilde{\Phi}$ is a CP circulant operator ($c_j \ge 0$) and
$G = -\frac{1}{2} \tilde{\Phi}(1_n) - \mathrm{i} H$ with $H = H^*$. -/
def IsCirculantQMSGenerator (n : ℕ) (ℒ : Module.End ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  (∀ j : Fin n, ∀ x ∈ cyclicDiagSubspace n j, ℒ x ∈ cyclicDiagSubspace n j) ∧
    ∃ (c : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℂ),
      (∀ j : Fin n, 0 ≤ c j) ∧ H.IsHermitian ∧
      ∀ x : Matrix (Fin n) (Fin n) ℂ,
        let G : Matrix (Fin n) (Fin n) ℂ :=
          -((1 / 2 : ℂ) • cpCirculantOp n c 1) - Complex.I • H
        ℒ x = cpCirculantOp n c x + Gᴴ * x + x * G

end QMSGeneratorDefinitions

section HarmonicOscillatorWCLT

/-- Non-degenerate harmonic oscillator Hamiltonian
$H_S = \sum_{m=0}^{n-1} m \omega |e_m\rangle\langle e_m|$. -/
noncomputable def wcltHarmonicHamiltonian (n : ℕ) (ω : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ m : Fin n, (((m : ℕ) : ℂ) * (ω : ℂ)) • Matrix.single m m (1 : ℂ)

/-- Interaction operator $D = \sum_{i=0}^{n-1} S^i$ in the canonical eigenbasis of $H_S$. -/
def wcltInteractionOp (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ i ∈ Finset.range n, leftShift n ^ i

/-- Bohr-frequency jump operator $D_m = \sum_{i=0}^{n - (m + 1)} P_i D P_{m + i}$ associated to
the Bohr frequency $\omega_m = m\omega$ ($1 \le m \le n - 1$). -/
def wcltJumpOp (n m : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ i ∈ (Finset.range (n - m)).attach,
    have hi : i.1 < n - m := Finset.mem_range.mp i.2
    Matrix.single (⟨i.1, by omega⟩ : Fin n) (⟨i.1, by omega⟩ : Fin n) (1 : ℂ) *
      wcltInteractionOp n *
      Matrix.single (⟨i.1 + m, by omega⟩ : Fin n) (⟨i.1 + m, by omega⟩ : Fin n) (1 : ℂ)

private lemma single_diag_mul_single_diag_apply {n : ℕ} (i j a b : Fin n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.single i i (1 : ℂ) * M * Matrix.single j j (1 : ℂ)) a b =
      if a = i ∧ b = j then M i j else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = j
    · subst hb
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ b) h
    · simp only [hb, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [Ne.symm hb]
  · simp only [ha, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [Ne.symm ha]

/-- Derivation of $D_m = S^m$ for $m < n$ from the Bohr-frequency projection formula
$D_m = \sum_{i=0}^{n - (m + 1)} P_i D P_{m + i}$ with $D = \sum_{r=0}^{n-1} S^r$. -/
theorem wcltJumpOp_eq_leftShift_pow (n m : ℕ) (hmn : m < n) :
    wcltJumpOp n m = leftShift n ^ m := by
  ext a b
  simp only [wcltJumpOp, Matrix.sum_apply, single_diag_mul_single_diag_apply,
    wcltInteractionOp, leftShift_pow_apply]
  by_cases hab : (a : ℕ) + m = (b : ℕ)
  · simp only [hab, ↓reduceIte]
    have ha_mem : (a : ℕ) ∈ Finset.range (n - m) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single ⟨(a : ℕ), ha_mem⟩]
    · have hb1 : (⟨(a : ℕ) + m, by omega⟩ : Fin n) = b := Fin.ext hab
      simp only [hb1, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro r _ hr
        split_ifs with h1
        · omega
        · rfl
      · intro hm_mem; exact absurd (Finset.mem_range.mpr hmn) hm_mem
    · intro ⟨i, hi⟩ _ hne
      have hi_ne : i ≠ (a : ℕ) := fun h ↦ hne (Subtype.ext h)
      split_ifs with h1
      · exfalso; apply hi_ne; exact (congrArg Fin.val h1.1).symm
      · rfl
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨i, hi⟩ _ ↦ ?_
    split_ifs with h1
    · exfalso; apply hab
      have ha_eq : (a : ℕ) = i := congrArg Fin.val h1.1
      have hb_eq : (b : ℕ) = i + m := congrArg Fin.val h1.2
      omega
    · rfl

/-- Real Toeplitz symbol $t : \mathbb{Z} \to \mathbb{R}$ associated to WCLT decay rates
$\Gamma_m^+, \Gamma_m^-$ via $t_0 = 0$, $t_m = \Gamma_m^-$, and $t_{-m} = \Gamma_m^+$ for
$m \ge 1$. -/
def wcltDissipativeCoeff (Γp Γm : ℕ → ℝ) : ℤ → ℝ
  | 0 => 0
  | Int.ofNat (k + 1) => Γm (k + 1)
  | Int.negSucc k => Γp (k + 1)

@[simp]
theorem wcltDissipativeCoeff_zero (Γp Γm : ℕ → ℝ) : wcltDissipativeCoeff Γp Γm 0 = 0 := rfl

@[simp]
theorem wcltDissipativeCoeff_ofNat_succ (Γp Γm : ℕ → ℝ) (k : ℕ) :
    wcltDissipativeCoeff Γp Γm ((k : ℤ) + 1) = Γm (k + 1) := rfl

@[simp]
theorem wcltDissipativeCoeff_neg_ofNat_succ (Γp Γm : ℕ → ℝ) (k : ℕ) :
    wcltDissipativeCoeff Γp Γm (-((k : ℤ) + 1)) = Γp (k + 1) := rfl

theorem wcltDissipativeCoeff_nonneg {Γp Γm : ℕ → ℝ}
    (hΓp : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γp m) (hΓm : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γm m) (z : ℤ) :
    0 ≤ wcltDissipativeCoeff Γp Γm z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ k => exact hΓm (k + 1) (by omega)
  | negSucc k => exact hΓp (k + 1) (by omega)

/-- Evaluation of the WCLT dissipative part
$\Phi^{(n)}(x) = \sum_{m=1}^{n-1} (\Gamma_m^- S^{*m} x S^m + \Gamma_m^+ S^m x S^{*m})$. -/
theorem cpToeplitzOp_wcltDissipativeCoeff (n : ℕ) (Γp Γm : ℕ → ℝ)
    (x : Matrix (Fin n) (Fin n) ℂ) :
    cpToeplitzOp n (wcltDissipativeCoeff Γp Γm) x =
      ∑ m ∈ Finset.Ico 1 n,
        ((Γm m : ℂ) • (((leftShift n)ᴴ ^ m) * x * (leftShift n ^ m)) +
          (Γp m : ℂ) • ((leftShift n ^ m) * x * ((leftShift n)ᴴ ^ m))) := by
  rw [cpToeplitzOp_apply]
  cases n with
  | zero => simp
  | succ n' =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, wcltDissipativeCoeff_zero, Complex.ofReal_zero, zero_smul, add_zero]
    have hshift :
        (∑ k ∈ Finset.range n',
          (wcltDissipativeCoeff Γp Γm ((k + 1 : ℕ) : ℤ) : ℂ) •
            (((leftShift (n' + 1))ᴴ ^ (k + 1)) * x * (leftShift (n' + 1) ^ (k + 1)))) =
        ∑ m ∈ Finset.Ico 1 (n' + 1),
          (Γm m : ℂ) • (((leftShift (n' + 1))ᴴ ^ m) * x * (leftShift (n' + 1) ^ m)) := by
      refine Finset.sum_bij (fun (r : ℕ) _ ↦ r + 1)
        (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, by rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Ico] at hm; omega⟩)
        (fun _ _ ↦ rfl)
    have hneg :
        (∑ j ∈ Finset.Ico 1 (n' + 1),
          (wcltDissipativeCoeff Γp Γm (-((j : ℕ) : ℤ)) : ℂ) •
            ((leftShift (n' + 1) ^ j) * x * ((leftShift (n' + 1))ᴴ ^ j))) =
        ∑ m ∈ Finset.Ico 1 (n' + 1),
          (Γp m : ℂ) • ((leftShift (n' + 1) ^ m) * x * ((leftShift (n' + 1))ᴴ ^ m)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rfl
    rw [hshift, hneg, ← Finset.sum_add_distrib]

/-- Lamb-shift Hamiltonian
$H^{(n)} = \sum_{m=1}^{n-1} (\zeta_m^- S^{*m} S^m + \zeta_m^+ S^m S^{*m})$
of the WCLT generator. -/
noncomputable def wcltHamiltonian (n : ℕ) (ζp ζm : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ m ∈ Finset.Ico 1 n,
    ((ζm m : ℂ) • (((leftShift n)ᴴ ^ m) * (leftShift n ^ m)) +
      (ζp m : ℂ) • ((leftShift n ^ m) * ((leftShift n)ᴴ ^ m)))

theorem wcltHamiltonian_isHermitian (n : ℕ) (ζp ζm : ℕ → ℝ) :
    (wcltHamiltonian n ζp ζm).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [wcltHamiltonian, Matrix.conjTranspose_sum, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose]

/-- Non-dissipative drift operator $G^{(n)} = -\frac{1}{2} \Phi^{(n)}(1_n) - \mathrm{i} H^{(n)}$. -/
noncomputable def wcltDriftOp (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  -((1 / 2 : ℂ) • cpToeplitzOp n (wcltDissipativeCoeff Γp Γm) 1) -
    Complex.I • wcltHamiltonian n ζp ζm

/-- Non-dissipative superoperator $\Psi(x) = G^{(n)*} x + x G^{(n)}$ on $M_n(\mathbb{C})$. -/
noncomputable def wcltNonDissipativeOp (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) :
    Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun x := (wcltDriftOp n Γp Γm ζp ζm)ᴴ * x + x * wcltDriftOp n Γp Γm ζp ζm
  map_add' x y := by simp only [mul_add, add_mul]; abel
  map_smul' c x := by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

theorem wcltNonDissipativeOp_apply (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ)
    (x : Matrix (Fin n) (Fin n) ℂ) :
    wcltNonDissipativeOp n Γp Γm ζp ζm x =
      (wcltDriftOp n Γp Γm ζp ζm)ᴴ * x + x * wcltDriftOp n Γp Γm ζp ζm := rfl

/-- Full WCLT Markov generator $\mathcal{L}_T^{(n)}(x) = \Phi^{(n)}(x) + G^{(n)*} x + x G^{(n)}$. -/
noncomputable def wcltGenerator (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) :
    Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  cpToeplitzOp n (wcltDissipativeCoeff Γp Γm) + wcltNonDissipativeOp n Γp Γm ζp ζm

theorem wcltGenerator_def (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) :
    wcltGenerator n Γp Γm ζp ζm =
      cpToeplitzOp n (wcltDissipativeCoeff Γp Γm) + wcltNonDissipativeOp n Γp Γm ζp ζm := rfl

theorem wcltGenerator_apply (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) (x : Matrix (Fin n) (Fin n) ℂ) :
    wcltGenerator n Γp Γm ζp ζm x =
      cpToeplitzOp n (wcltDissipativeCoeff Γp Γm) x +
        (wcltDriftOp n Γp Γm ζp ζm)ᴴ * x + x * wcltDriftOp n Γp Γm ζp ζm := by
  simp [wcltGenerator, wcltNonDissipativeOp, add_assoc]

private lemma hsInner_commutator_dual {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (ρ x : Matrix (Fin n) (Fin n) ℂ) :
    hsInner ((-Complex.I) • (H * ρ - ρ * H)) x =
      hsInner ρ (Complex.I • (H * x - x * H)) := by
  have hH' : Hᴴ = H := hH
  have hstarI : star (-Complex.I) = Complex.I := by simp
  rw [hsInner_smul_left, hstarI, hsInner_smul_right]
  congr 1
  simp only [hsInner_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH',
    sub_mul, mul_sub, Matrix.trace_sub]
  congr 1
  · simp only [Matrix.mul_assoc]
  · calc (H * ρᴴ * x).trace
        = (H * (ρᴴ * x)).trace := by rw [Matrix.mul_assoc]
      _ = ((ρᴴ * x) * H).trace := Matrix.trace_mul_comm H (ρᴴ * x)
      _ = (ρᴴ * (x * H)).trace := by rw [Matrix.mul_assoc]

private lemma hsInner_lindbladTerm_dual {n : ℕ} (V ρ x : Matrix (Fin n) (Fin n) ℂ) :
    hsInner (V * ρ * Vᴴ - (1 / 2 : ℂ) • (Vᴴ * V * ρ + ρ * Vᴴ * V)) x =
      hsInner ρ (Vᴴ * x * V - (1 / 2 : ℂ) • ((Vᴴ * V) * x + x * (Vᴴ * V))) := by
  have h1 : hsInner (V * ρ * Vᴴ) x = hsInner ρ (Vᴴ * x * V) := by
    simp only [hsInner_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (V * (ρᴴ * Vᴴ) * x).trace
        = (V * (ρᴴ * Vᴴ * x)).trace := by simp only [Matrix.mul_assoc]
      _ = ((ρᴴ * Vᴴ * x) * V).trace := Matrix.trace_mul_comm V (ρᴴ * Vᴴ * x)
      _ = (ρᴴ * (Vᴴ * x * V)).trace := by simp only [Matrix.mul_assoc]
  have h2 : hsInner (Vᴴ * V * ρ) x = hsInner ρ ((Vᴴ * V) * x) := by
    simp only [hsInner_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have h3 : hsInner (ρ * Vᴴ * V) x = hsInner ρ (x * (Vᴴ * V)) := by
    simp only [hsInner_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (Vᴴ * (V * ρᴴ) * x).trace
        = ((Vᴴ * V) * (ρᴴ * x)).trace := by simp only [Matrix.mul_assoc]
      _ = ((ρᴴ * x) * (Vᴴ * V)).trace := Matrix.trace_mul_comm (Vᴴ * V) (ρᴴ * x)
      _ = (ρᴴ * (x * (Vᴴ * V))).trace := by simp only [Matrix.mul_assoc]
  have hsub1 :
      hsInner (V * ρ * Vᴴ - (1 / 2 : ℂ) • (Vᴴ * V * ρ + ρ * Vᴴ * V)) x =
        hsInner (V * ρ * Vᴴ) x -
          (1 / 2 : ℂ) * (hsInner (Vᴴ * V * ρ) x + hsInner (ρ * Vᴴ * V) x) := by
    rw [sub_eq_add_neg, hsInner_add_left, ← neg_smul, hsInner_smul_left, hsInner_add_left]
    have hhalf : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by simp
    rw [hhalf]
    ring
  have hsub2 :
      hsInner ρ (Vᴴ * x * V - (1 / 2 : ℂ) • ((Vᴴ * V) * x + x * (Vᴴ * V))) =
        hsInner ρ (Vᴴ * x * V) -
          (1 / 2 : ℂ) * (hsInner ρ ((Vᴴ * V) * x) + hsInner ρ (x * (Vᴴ * V))) := by
    rw [sub_eq_add_neg, hsInner_add_right, ← neg_smul, hsInner_smul_right, hsInner_add_right]
    ring
  rw [hsub1, hsub2, h1, h2, h3]

private lemma hsInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n) (Fin n) ℂ) (x : Matrix (Fin n) (Fin n) ℂ) :
    hsInner (∑ i ∈ s, f i) x = ∑ i ∈ s, hsInner (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, hsInner_add_left, ih, Finset.sum_insert ha]

private lemma hsInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (f : ι → Matrix (Fin n) (Fin n) ℂ) :
    hsInner ρ (∑ i ∈ s, f i) = ∑ i ∈ s, hsInner ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, hsInner_add_right, ih, Finset.sum_insert ha]

/-- When $\Gamma_m^\pm \ge 0$ for $1 \le m < n$, the Schrödinger-picture operator
`Matrix.gklsGenerator (wcltHamiltonian n ζp ζm) L` with jump operators
$\sqrt{\Gamma_m^-} S^m$ and $\sqrt{\Gamma_m^+} S^{*m}$ generates a quantum dynamical semigroup
(`Matrix.IsQDSGenerator`) and is the exact Hilbert–Schmidt dual of the Heisenberg-picture WCLT
generator $\mathcal{L}_T^{(n)}$:
$\langle \mathcal{L}_*(\rho), x \rangle_{HS} =
\langle \rho, \mathcal{L}_T^{(n)}(x) \rangle_{HS}$. -/
theorem isQDSGenerator_wcltGenerator_dual (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ)
    (hΓp : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γp m) (hΓm : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γm m) :
    let L : Fin (n - 1) ⊕ Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ := fun idx ↦
      match idx with
      | Sum.inl k => (Real.sqrt (Γm ((k : ℕ) + 1)) : ℂ) • (leftShift n ^ ((k : ℕ) + 1))
      | Sum.inr k => (Real.sqrt (Γp ((k : ℕ) + 1)) : ℂ) • ((leftShift n)ᴴ ^ ((k : ℕ) + 1))
    Matrix.IsQDSGenerator (Matrix.gklsGenerator (wcltHamiltonian n ζp ζm) L) ∧
      ∀ ρ x : Matrix (Fin n) (Fin n) ℂ,
        hsInner (Matrix.gklsGenerator (wcltHamiltonian n ζp ζm) L ρ) x =
          hsInner ρ (wcltGenerator n Γp Γm ζp ζm x) := by
  intro L
  refine ⟨Matrix.isQDSGenerator_gklsGenerator (wcltHamiltonian_isHermitian n ζp ζm) L,
    fun ρ x ↦ ?_⟩
  rw [Matrix.gklsGenerator_apply, hsInner_add_left,
    hsInner_commutator_dual (wcltHamiltonian_isHermitian n ζp ζm) ρ x, hsInner_sum_left]
  have hlind :
      (∑ idx : Fin (n - 1) ⊕ Fin (n - 1),
        hsInner (L idx * ρ * (L idx)ᴴ -
          (1 / 2 : ℂ) • ((L idx)ᴴ * L idx * ρ + ρ * (L idx)ᴴ * L idx)) x) =
      hsInner ρ
        (∑ m ∈ Finset.Ico 1 n,
          (((Γm m : ℂ) • (((leftShift n)ᴴ ^ m) * x * (leftShift n ^ m)) -
              (1 / 2 : ℂ) • ((Γm m : ℂ) • (((leftShift n)ᴴ ^ m) * (leftShift n ^ m) * x +
                x * (((leftShift n)ᴴ ^ m) * (leftShift n ^ m))))) +
            ((Γp m : ℂ) • ((leftShift n ^ m) * x * ((leftShift n)ᴴ ^ m)) -
              (1 / 2 : ℂ) • ((Γp m : ℂ) • ((leftShift n ^ m) * ((leftShift n)ᴴ ^ m) * x +
                x * ((leftShift n ^ m) * ((leftShift n)ᴴ ^ m))))))) := by
    simp_rw [hsInner_lindbladTerm_dual]
    rw [Fintype.sum_sum_type, ← hsInner_sum_right, ← hsInner_sum_right, ← hsInner_add_right,
      hsInner_sum_right]
    rw [← hsInner_sum_right]
    congr 1
    have hbij (g : ℕ → Matrix (Fin n) (Fin n) ℂ) :
        (∑ k : Fin (n - 1), g ((k : ℕ) + 1)) = ∑ m ∈ Finset.Ico 1 n, g m := by
      refine Finset.sum_bij (fun (k : Fin (n - 1)) _ ↦ (k : ℕ) + 1)
        (fun k _ ↦ by rw [Finset.mem_Ico]; have := k.2; omega)
        (fun k₁ _ k₂ _ h ↦ Fin.ext (by omega))
        (fun m hm ↦ ⟨⟨m - 1, by rw [Finset.mem_Ico] at hm; omega⟩, Finset.mem_univ _,
          by dsimp; rw [Finset.mem_Ico] at hm; omega⟩)
        (fun _ _ ↦ rfl)
    have hinl :
        (∑ k : Fin (n - 1),
          ((L (Sum.inl k))ᴴ * x * L (Sum.inl k) -
            (1 / 2 : ℂ) • (((L (Sum.inl k))ᴴ * L (Sum.inl k)) * x +
              x * ((L (Sum.inl k))ᴴ * L (Sum.inl k))))) =
        ∑ m ∈ Finset.Ico 1 n,
          ((Γm m : ℂ) • (((leftShift n)ᴴ ^ m) * x * (leftShift n ^ m)) -
            (1 / 2 : ℂ) • ((Γm m : ℂ) • (((leftShift n)ᴴ ^ m) * (leftShift n ^ m) * x +
              x * (((leftShift n)ᴴ ^ m) * (leftShift n ^ m))))) := by
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hbij fun m ↦
        (Γm m : ℂ) • (((leftShift n)ᴴ ^ m) * x * (leftShift n ^ m)) -
          (1 / 2 : ℂ) • ((Γm m : ℂ) • (((leftShift n)ᴴ ^ m) * (leftShift n ^ m) * x +
            x * (((leftShift n)ᴴ ^ m) * (leftShift n ^ m)))))
      dsimp only [L]
      have hsq : ((Real.sqrt (Γm ((k : ℕ) + 1)) : ℂ) * (Real.sqrt (Γm ((k : ℕ) + 1)) : ℂ)) =
          (Γm ((k : ℕ) + 1) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hΓm ((k : ℕ) + 1) (by omega))
      simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hsq, smul_add]
    have hinr :
        (∑ k : Fin (n - 1),
          ((L (Sum.inr k))ᴴ * x * L (Sum.inr k) -
            (1 / 2 : ℂ) • (((L (Sum.inr k))ᴴ * L (Sum.inr k)) * x +
              x * ((L (Sum.inr k))ᴴ * L (Sum.inr k))))) =
        ∑ m ∈ Finset.Ico 1 n,
          ((Γp m : ℂ) • ((leftShift n ^ m) * x * ((leftShift n)ᴴ ^ m)) -
            (1 / 2 : ℂ) • ((Γp m : ℂ) • ((leftShift n ^ m) * ((leftShift n)ᴴ ^ m) * x +
              x * ((leftShift n ^ m) * ((leftShift n)ᴴ ^ m))))) := by
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hbij fun m ↦
        (Γp m : ℂ) • ((leftShift n ^ m) * x * ((leftShift n)ᴴ ^ m)) -
          (1 / 2 : ℂ) • ((Γp m : ℂ) • ((leftShift n ^ m) * ((leftShift n)ᴴ ^ m) * x +
            x * ((leftShift n ^ m) * ((leftShift n)ᴴ ^ m)))))
      dsimp only [L]
      have hsq : ((Real.sqrt (Γp ((k : ℕ) + 1)) : ℂ) * (Real.sqrt (Γp ((k : ℕ) + 1)) : ℂ)) =
          (Γp ((k : ℕ) + 1) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hΓp ((k : ℕ) + 1) (by omega))
      have hconj : (((leftShift n)ᴴ ^ ((k : ℕ) + 1)))ᴴ = leftShift n ^ ((k : ℕ) + 1) := by
        rw [← Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hconj,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, smul_add]
    rw [hinl, hinr, ← Finset.sum_add_distrib]
  rw [hlind, ← hsInner_add_right]
  congr 1
  have hH_herm : (wcltHamiltonian n ζp ζm)ᴴ = wcltHamiltonian n ζp ζm :=
    wcltHamiltonian_isHermitian n ζp ζm
  have hphi1 :
      cpToeplitzOp n (wcltDissipativeCoeff Γp Γm) 1 =
        ∑ m ∈ Finset.Ico 1 n,
          ((Γm m : ℂ) • (((leftShift n)ᴴ ^ m) * (leftShift n ^ m)) +
            (Γp m : ℂ) • ((leftShift n ^ m) * ((leftShift n)ᴴ ^ m))) := by
    simpa [Matrix.mul_one] using cpToeplitzOp_wcltDissipativeCoeff n Γp Γm 1
  have hphi1_herm : (cpToeplitzOp n (wcltDissipativeCoeff Γp Γm) 1)ᴴ =
      cpToeplitzOp n (wcltDissipativeCoeff Γp Γm) 1 := by
    rw [hphi1]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
      Matrix.conjTranspose_conjTranspose]
  rw [wcltGenerator_apply, wcltDriftOp, cpToeplitzOp_wcltDissipativeCoeff]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
    hphi1_herm, hH_herm, Complex.star_def, map_div₀, map_one, map_ofNat, Complex.conj_I]
  rw [hphi1]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, neg_mul, mul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub,
    Matrix.mul_assoc]
  ext a b
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, sub_eq_add_neg, neg_add_rev]
  ring

private lemma cpToeplitzOp_mem_diagSubspace (n : ℕ) (t : ℤ → ℝ) (l : DiagIdx n)
    (x : Matrix (Fin n) (Fin n) ℂ) (hx : x ∈ diagSubspace n l.1) :
    cpToeplitzOp n t x ∈ diagSubspace n l.1 := by
  rw [mem_diagSubspace_iff] at hx ⊢
  intro i j hij
  rw [cpToeplitzOp_apply]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 :
      (∑ m ∈ Finset.range n,
        (t (m : ℤ) : ℂ) * (((leftShift n)ᴴ ^ m) * x * (leftShift n ^ m)) i j) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hentry : (((leftShift n)ᴴ ^ m) * x * (leftShift n ^ m)) i j = 0 := by
      simp only [Matrix.mul_apply, leftShift_conjTranspose_pow_apply, leftShift_pow_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hs : (s : ℕ) + m = (j : ℕ)
      · simp only [hs, ↓reduceIte, mul_one]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : (r : ℕ) + m = (i : ℕ)
        · have hdiff : (r : ℤ) - (s : ℤ) ≠ l.1 := by omega
          simp [hr, hx r s hdiff]
        · simp [hr]
      · simp [hs]
    simp [hentry]
  have h2 :
      (∑ m ∈ Finset.Ico 1 n,
        (t (-(m : ℤ)) : ℂ) * ((leftShift n ^ m) * x * ((leftShift n)ᴴ ^ m)) i j) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hentry : ((leftShift n ^ m) * x * ((leftShift n)ᴴ ^ m)) i j = 0 := by
      simp only [Matrix.mul_apply, leftShift_pow_apply, leftShift_conjTranspose_pow_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hs : (j : ℕ) + m = (s : ℕ)
      · simp only [hs, ↓reduceIte, mul_one]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : (i : ℕ) + m = (r : ℕ)
        · have hdiff : (r : ℤ) - (s : ℤ) ≠ l.1 := by omega
          simp [hr, hx r s hdiff]
        · simp [hr]
      · simp [hs]
    simp [hentry]
  simp [h1, h2]

private lemma wcltDriftOp_offDiag_eq_zero (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) (r i : Fin n)
    (hri : r ≠ i) :
    wcltDriftOp n Γp Γm ζp ζm r i = 0 := by
  have h1 : cpToeplitzOp n (wcltDissipativeCoeff Γp Γm) 1 r i = 0 := by
    have hmem : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ diagSubspace n 0 := by
      rw [mem_diagSubspace_iff]
      intro a b hab
      have hne : a ≠ b := fun h ↦ hab (by subst h; simp)
      simp [hne]
    by_cases hn : 0 < n
    · let l0 : DiagIdx n := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hsub := cpToeplitzOp_mem_diagSubspace n (wcltDissipativeCoeff Γp Γm) l0 1 hmem
      exact mem_diagSubspace_iff.mp hsub r i (by
        dsimp [l0]; intro h; apply hri; ext; omega)
    · exact False.elim (by have := r.2; omega)
  have h2 : wcltHamiltonian n ζp ζm r i = 0 := by
    simp only [wcltHamiltonian, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, leftShift_conjTranspose_pow_apply, leftShift_pow_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have ha : (∑ x : Fin n, if (x : ℕ) + m = (i : ℕ) then
        if (x : ℕ) + m = (r : ℕ) then (1 : ℂ) else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h1 h2
      · exfalso; apply hri; ext; omega
      · rfl
      · rfl
    have hb : (∑ x : Fin n, if (i : ℕ) + m = (x : ℕ) then
        if (r : ℕ) + m = (x : ℕ) then (1 : ℂ) else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h1 h2
      · exfalso; apply hri; ext; omega
      · rfl
      · rfl
    simp [ha, hb]
  simp [wcltDriftOp, h1, h2]

/-- $\mathcal{L}_T^{(n)}$ satisfies `IsToeplitzQMSGenerator` whenever $\Gamma_m^\pm \ge 0$ for
$m \ge 1$. -/
theorem isToeplitzQMSGenerator_wcltGenerator (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ)
    (hΓp : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γp m) (hΓm : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γm m) :
    IsToeplitzQMSGenerator n (wcltGenerator n Γp Γm ζp ζm) := by
  refine ⟨?_, wcltDissipativeCoeff Γp Γm, wcltHamiltonian n ζp ζm,
    wcltDissipativeCoeff_nonneg hΓp hΓm, wcltHamiltonian_isHermitian n ζp ζm, fun x ↦ ?_⟩
  · intro l x hx
    rw [mem_diagSubspace_iff] at hx ⊢
    intro i j hij
    rw [wcltGenerator_apply, Matrix.add_apply, Matrix.add_apply]
    have h1 : cpToeplitzOp n (wcltDissipativeCoeff Γp Γm) x i j = 0 :=
      mem_diagSubspace_iff.mp
        (cpToeplitzOp_mem_diagSubspace n (wcltDissipativeCoeff Γp Γm) l x hx) i j hij
    have h2 : ((wcltDriftOp n Γp Γm ζp ζm)ᴴ * x) i j = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [hx i j hij]
      · intro r _ hr
        simp [Matrix.conjTranspose_apply, wcltDriftOp_offDiag_eq_zero n Γp Γm ζp ζm r i hr]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h3 : (x * wcltDriftOp n Γp Γm ζp ζm) i j = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [hx i j hij]
      · intro r _ hr
        simp [wcltDriftOp_offDiag_eq_zero n Γp Γm ζp ζm r j hr]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp [h1, h2, h3]
  · simp [wcltGenerator_apply, wcltDriftOp, add_assoc]

end HarmonicOscillatorWCLT

section PartialSumIdentities

/-- Total decay rate $s = \sum_{m=1}^{n-1} (\Gamma_m^+ + \Gamma_m^-)$. -/
def wcltRateSum (n : ℕ) (Γp Γm : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico 1 n, (Γp m + Γm m)

theorem wcltRateSum_def (n : ℕ) (Γp Γm : ℕ → ℝ) :
    wcltRateSum n Γp Γm = ∑ m ∈ Finset.Ico 1 n, (Γp m + Γm m) := rfl

/-- Total frequency shift $\tilde{s} = \sum_{m=1}^{n-1} (\zeta_m^+ + \zeta_m^-)$. -/
def wcltFreqSum (n : ℕ) (ζp ζm : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico 1 n, (ζp m + ζm m)

/-- Level-$k$ decay rate partial sum
$s(k) = \sum_{m=1}^{n - 1 - k} \Gamma_m^+ + \sum_{m=1}^k \Gamma_m^-$ for $0 \le k \le n - 1$. -/
def wcltRatePartialSum (n : ℕ) (Γp Γm : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 (n - 1 - k), Γp m) + ∑ m ∈ Finset.Icc 1 k, Γm m

theorem wcltRatePartialSum_def (n : ℕ) (Γp Γm : ℕ → ℝ) (k : ℕ) :
    wcltRatePartialSum n Γp Γm k =
      (∑ m ∈ Finset.Icc 1 (n - 1 - k), Γp m) + ∑ m ∈ Finset.Icc 1 k, Γm m := rfl

/-- Level-$k$ frequency shift partial sum
$\tilde{s}(k) = \sum_{m=1}^{n - 1 - k} \zeta_m^+ + \sum_{m=1}^k \zeta_m^-$
for $0 \le k \le n - 1$. -/
def wcltFreqPartialSum (n : ℕ) (ζp ζm : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 (n - 1 - k), ζp m) + ∑ m ∈ Finset.Icc 1 k, ζm m

theorem wcltFreqPartialSum_def (n : ℕ) (ζp ζm : ℕ → ℝ) (k : ℕ) :
    wcltFreqPartialSum n ζp ζm k =
      (∑ m ∈ Finset.Icc 1 (n - 1 - k), ζp m) + ∑ m ∈ Finset.Icc 1 k, ζm m := rfl

/-- Complement identity
$s - s(k) = \sum_{m = n - k}^{n - 1} \Gamma_m^+ + \sum_{m = k + 1}^{n - 1} \Gamma_m^-$
for $0 \le k \le n - 1$. -/
theorem wcltRateSum_sub_wcltRatePartialSum (n : ℕ) (Γp Γm : ℕ → ℝ) (k : ℕ) (hk : k < n) :
    wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm k =
      (∑ m ∈ Finset.Ico (n - k) n, Γp m) + ∑ m ∈ Finset.Ico (k + 1) n, Γm m := by
  have hp :
      (∑ m ∈ Finset.Ico 1 n, Γp m) =
        (∑ m ∈ Finset.Icc 1 (n - 1 - k), Γp m) + ∑ m ∈ Finset.Ico (n - k) n, Γp m := by
    have heq : Finset.Icc 1 (n - 1 - k) = Finset.Ico 1 (n - k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [heq, Finset.sum_Ico_consecutive _ (by omega : 1 ≤ n - k) (by omega : n - k ≤ n)]
  have hm :
      (∑ m ∈ Finset.Ico 1 n, Γm m) =
        (∑ m ∈ Finset.Icc 1 k, Γm m) + ∑ m ∈ Finset.Ico (k + 1) n, Γm m := by
    have heq : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [heq, Finset.sum_Ico_consecutive _ (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ n)]
  simp only [wcltRateSum, wcltRatePartialSum, Finset.sum_add_distrib]
  linarith

theorem wcltRatePartialSum_nonneg (n : ℕ) (Γp Γm : ℕ → ℝ)
    (hΓp : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γp m) (hΓm : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γm m) (k : ℕ) :
    0 ≤ wcltRatePartialSum n Γp Γm k := by
  refine add_nonneg (Finset.sum_nonneg fun m hm ↦ ?_) (Finset.sum_nonneg fun m hm ↦ ?_)
  · exact hΓp m (Finset.mem_Icc.mp hm).1
  · exact hΓm m (Finset.mem_Icc.mp hm).1

theorem wcltRatePartialSum_le_wcltRateSum (n : ℕ) (Γp Γm : ℕ → ℝ)
    (hΓp : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γp m) (hΓm : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γm m)
    (k : ℕ) (hk : k < n) :
    wcltRatePartialSum n Γp Γm k ≤ wcltRateSum n Γp Γm := by
  have hsub := wcltRateSum_sub_wcltRatePartialSum n Γp Γm k hk
  have hrhs : 0 ≤ (∑ m ∈ Finset.Ico (n - k) n, Γp m) + ∑ m ∈ Finset.Ico (k + 1) n, Γm m :=
    add_nonneg
      (Finset.sum_nonneg fun m hm ↦ hΓp m (by rw [Finset.mem_Ico] at hm; omega))
      (Finset.sum_nonneg fun m hm ↦ hΓm m (by rw [Finset.mem_Ico] at hm; omega))
  linarith

/-- For $\Gamma_m^\pm \ge 0$ ($m \ge 1$), $\frac{s(k) + s(k + j)}{2} \le s$ whenever
$k + j < n$. -/
theorem wcltRatePartialSum_avg_le (n : ℕ) (Γp Γm : ℕ → ℝ)
    (hΓp : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γp m) (hΓm : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γm m)
    (j k : ℕ) (hkj : k + j < n) :
    (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2 ≤
      wcltRateSum n Γp Γm := by
  have h1 := wcltRatePartialSum_le_wcltRateSum n Γp Γm hΓp hΓm k (by omega)
  have h2 := wcltRatePartialSum_le_wcltRateSum n Γp Γm hΓp hΓm (k + j) hkj
  linarith

/-- When $\Gamma_m^+ > 0$ for $1 \le m \le n - 1$ and $\Gamma_m^- \ge 0$, the strict inequality
$\frac{s(k) + s(k + j)}{2} < s$ holds for all $1 \le j$ with $k + j < n$. -/
theorem wcltRatePartialSum_avg_lt (n : ℕ) (Γp Γm : ℕ → ℝ)
    (hΓp : ∀ m : ℕ, 1 ≤ m → m < n → 0 < Γp m) (hΓm : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γm m)
    (j k : ℕ) (hj : 1 ≤ j) (hkj : k + j < n) :
    (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2 <
      wcltRateSum n Γp Γm := by
  have hsub1 := wcltRateSum_sub_wcltRatePartialSum n Γp Γm k (by omega)
  have h1_nonneg :
      0 ≤ (∑ m ∈ Finset.Ico (n - k) n, Γp m) + ∑ m ∈ Finset.Ico (k + 1) n, Γm m :=
    add_nonneg
      (Finset.sum_nonneg fun m hm ↦
        (hΓp m (by rw [Finset.mem_Ico] at hm; omega) (Finset.mem_Ico.mp hm).2).le)
      (Finset.sum_nonneg fun m hm ↦ hΓm m (by rw [Finset.mem_Ico] at hm; omega))
  have hsub2 := wcltRateSum_sub_wcltRatePartialSum n Γp Γm (k + j) hkj
  have hmem : n - 1 ∈ Finset.Ico (n - (k + j)) n := by
    rw [Finset.mem_Ico]; omega
  have hpos : 0 < ∑ m ∈ Finset.Ico (n - (k + j)) n, Γp m :=
    Finset.sum_pos' (fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      exact (hΓp m (by omega) hm.2).le) ⟨n - 1, hmem, hΓp (n - 1) (by omega) (by omega)⟩
  have hm_nonneg : 0 ≤ ∑ m ∈ Finset.Ico (k + j + 1) n, Γm m :=
    Finset.sum_nonneg fun m hm ↦ hΓm m (by rw [Finset.mem_Ico] at hm; omega)
  linarith

/-- Exact tail-sum identity
$$\sum_{k=0}^{n-1} \left(\sum_{m=n-k}^{n-1} \Gamma_m^+ + \sum_{m=k+1}^{n-1} \Gamma_m^-\right) =
\sum_{m=1}^{n-1} m (\Gamma_m^+ + \Gamma_m^-).$$ -/
theorem sum_wcltRateTail (n : ℕ) (Γp Γm : ℕ → ℝ) :
    (∑ k ∈ Finset.range n,
      ((∑ m ∈ Finset.Ico (n - k) n, Γp m) + ∑ m ∈ Finset.Ico (k + 1) n, Γm m)) =
      ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m) := by
  rw [Finset.sum_add_distrib]
  have hp :
      (∑ k ∈ Finset.range n, ∑ m ∈ Finset.Ico (n - k) n, Γp m) =
        ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * Γp m := by
    let P := Finset.univ.filter (fun p : Fin n × Fin n ↦
      1 ≤ (p.2 : ℕ) ∧ n - (p.1 : ℕ) ≤ (p.2 : ℕ))
    have hP :
        (∑ k ∈ Finset.range n, ∑ m ∈ Finset.Ico (n - k) n, Γp m) =
          ∑ p ∈ P, Γp (p.2 : ℕ) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      symm
      refine Finset.sum_bij (fun (k : Fin n) _ ↦ (k : ℕ))
        (fun k _ ↦ Finset.mem_range.mpr k.2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ ↦ ?_)
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (m : Fin n) _ ↦ (m : ℕ))
        (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rw [Finset.mem_Ico]; exact ⟨hm.2, m.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by rw [Finset.mem_Ico] at hm; dsimp only; omega, (Finset.mem_Ico.mp hm).1⟩⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hP]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := P) (t := Finset.Ico 1 n) (g := fun p : Fin n × Fin n ↦ (p.2 : ℕ))
      (f := fun p : Fin n × Fin n ↦ Γp (p.2 : ℕ))
      (fun p hp ↦ by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_Ico]; exact ⟨hp.1, p.2.2⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hval : ∀ p ∈ P.filter (fun p : Fin n × Fin n ↦ (p.2 : ℕ) = m), Γp (p.2 : ℕ) = Γp m := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : P.filter (fun p : Fin n × Fin n ↦ (p.2 : ℕ) = m) =
        Finset.image (fun a : Fin m ↦ (⟨n - m + (a : ℕ), by omega⟩, ⟨m, hm.2⟩)) Finset.univ := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hnk⟩, rfl⟩
        refine ⟨⟨(p.1 : ℕ) - (n - (p.2 : ℕ)), by omega⟩, Prod.ext (Fin.ext ?_) (Fin.ext rfl)⟩
        dsimp only; omega
      · rintro ⟨a, rfl⟩
        dsimp only; omega
    rw [hcard, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
      have := congrArg (fun p : Fin n × Fin n ↦ (p.1 : ℕ)) h
      dsimp only at this; omega)), Finset.card_fin]
  have hm :
      (∑ k ∈ Finset.range n, ∑ m ∈ Finset.Ico (k + 1) n, Γm m) =
        ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * Γm m := by
    let Q := Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℕ) < (p.2 : ℕ))
    have hQ :
        (∑ k ∈ Finset.range n, ∑ m ∈ Finset.Ico (k + 1) n, Γm m) =
          ∑ p ∈ Q, Γm (p.2 : ℕ) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      symm
      refine Finset.sum_bij (fun (k : Fin n) _ ↦ (k : ℕ))
        (fun k _ ↦ Finset.mem_range.mpr k.2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ ↦ ?_)
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (m : Fin n) _ ↦ (m : ℕ))
        (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rw [Finset.mem_Ico]; exact ⟨by omega, m.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [Finset.mem_Ico] at hm; dsimp only; omega⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hQ]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Q) (t := Finset.Ico 1 n) (g := fun p : Fin n × Fin n ↦ (p.2 : ℕ))
      (f := fun p : Fin n × Fin n ↦ Γm (p.2 : ℕ))
      (fun p hp ↦ by
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.mem_Ico]; exact ⟨by omega, p.2.2⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hval : ∀ p ∈ Q.filter (fun p : Fin n × Fin n ↦ (p.2 : ℕ) = m), Γm (p.2 : ℕ) = Γm m := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : Q.filter (fun p : Fin n × Fin n ↦ (p.2 : ℕ) = m) =
        Finset.image (fun a : Fin m ↦ (⟨(a : ℕ), by omega⟩, ⟨m, hm.2⟩)) Finset.univ := by
      ext p
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hlt, rfl⟩
        exact ⟨⟨(p.1 : ℕ), hlt⟩, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      · rintro ⟨a, rfl⟩
        dsimp only; omega
    rw [hcard, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
      have := congrArg (fun p : Fin n × Fin n ↦ (p.1 : ℕ)) h
      dsimp only at this; omega)), Finset.card_fin]
  rw [hp, hm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Exact triangular summation identity
$$\sum_{j=1}^{n-1} \sum_{k=0}^{n-1-j} \left(s - \frac{s(k) + s(k+j)}{2}\right) =
\frac{n - 1}{2} \sum_{m=1}^{n-1} m (\Gamma_m^+ + \Gamma_m^-).$$ -/
theorem sum_wcltRateSum_sub_avg (n : ℕ) (Γp Γm : ℕ → ℝ) :
    (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
      (wcltRateSum n Γp Γm -
        (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2)) =
      (((n - 1 : ℕ) : ℝ) / 2) * ∑ m ∈ Finset.Ico 1 n, (m : ℝ) * (Γp m + Γm m) := by
  let P := Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℕ) < (p.2 : ℕ))
  have hP :
      (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
        (wcltRateSum n Γp Γm -
          (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2)) =
        ∑ p ∈ P,
          (wcltRateSum n Γp Γm -
            (wcltRatePartialSum n Γp Γm (p.1 : ℕ) + wcltRatePartialSum n Γp Γm (p.2 : ℕ)) / 2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hsplit :
        (∑ p₁ : Fin n, ∑ p₂ : Fin n,
          if (p₁ : ℕ) < (p₂ : ℕ) then
            wcltRateSum n Γp Γm -
              (wcltRatePartialSum n Γp Γm (p₁ : ℕ) + wcltRatePartialSum n Γp Γm (p₂ : ℕ)) / 2
          else 0) =
        ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
          (wcltRateSum n Γp Γm -
            (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2) := by
      let Q := Finset.univ.filter (fun q : Fin n × Fin n ↦
        1 ≤ (q.1 : ℕ) ∧ (q.2 : ℕ) < n - (q.1 : ℕ))
      have hQ :
          (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
            (wcltRateSum n Γp Γm -
              (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2)) =
            ∑ q ∈ Q,
              (wcltRateSum n Γp Γm -
                (wcltRatePartialSum n Γp Γm (q.2 : ℕ) +
                  wcltRatePartialSum n Γp Γm ((q.2 : ℕ) + (q.1 : ℕ))) / 2) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        have hJ :
            (∑ j ∈ Finset.Ico 1 n, ∑ k ∈ Finset.range (n - j),
              (wcltRateSum n Γp Γm -
                (wcltRatePartialSum n Γp Γm k + wcltRatePartialSum n Γp Γm (k + j)) / 2)) =
            ∑ j : Fin n, if 1 ≤ (j : ℕ) then
              ∑ k ∈ Finset.range (n - (j : ℕ)),
                (wcltRateSum n Γp Γm -
                  (wcltRatePartialSum n Γp Γm k +
                    wcltRatePartialSum n Γp Γm (k + (j : ℕ))) / 2) else 0 := by
          symm
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ))
            (fun j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [Finset.mem_Ico]; exact ⟨hj, j.2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hJ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj1 : 1 ≤ (j : ℕ)
        · simp only [hj1, ↓reduceIte, true_and]
          symm
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (k : Fin n) _ ↦ (k : ℕ))
            (fun k hk ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact Finset.mem_range.mpr hk)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        · simp [hj1]
      refine Eq.trans ?_ hQ.symm
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      refine Finset.sum_bij (fun (p : Fin n × Fin n) _ ↦
          ((⟨(p.2 : ℕ) - (p.1 : ℕ), by omega⟩ : Fin n), p.1))
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          have h1 : (p₁.1 : ℕ) = (p₂.1 : ℕ) :=
            congrArg (fun q : Fin n × Fin n ↦ (q.2 : ℕ)) h
          have h2 : (p₁.2 : ℕ) - (p₁.1 : ℕ) = (p₂.2 : ℕ) - (p₂.1 : ℕ) :=
            congrArg (fun q : Fin n × Fin n ↦ (q.1 : ℕ)) h
          exact Prod.ext (Fin.ext h1) (Fin.ext (by omega)))
        (fun q hq ↦ by
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(q.2, ⟨(q.2 : ℕ) + (q.1 : ℕ), by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl))
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          dsimp only
          have heq : (p.1 : ℕ) + ((p.2 : ℕ) - (p.1 : ℕ)) = (p.2 : ℕ) := by omega
          rw [heq])
    rw [hsplit]
  rw [hP]
  have hsymm :
      2 * (∑ p ∈ P,
        (wcltRateSum n Γp Γm -
          (wcltRatePartialSum n Γp Γm (p.1 : ℕ) + wcltRatePartialSum n Γp Γm (p.2 : ℕ)) / 2)) =
      ∑ p ∈ P,
        ((wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (p.1 : ℕ)) +
          (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (p.2 : ℕ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hfull :
      (∑ p ∈ P,
        ((wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (p.1 : ℕ)) +
          (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (p.2 : ℕ)))) =
      ∑ a : Fin n, ∑ b : Fin n,
        if a ≠ b then (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (a : ℕ)) else 0 := by
    rw [Finset.sum_add_distrib]
    have h1 :
        (∑ p ∈ P, (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (p.1 : ℕ))) =
        ∑ a : Fin n, ∑ b : Fin n,
          if (a : ℕ) < (b : ℕ) then
            (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (a : ℕ)) else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
    have h2 :
        (∑ p ∈ P, (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (p.2 : ℕ))) =
        ∑ a : Fin n, ∑ b : Fin n,
          if (b : ℕ) < (a : ℕ) then
            (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (a : ℕ)) else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hlt : (a : ℕ) < (b : ℕ)
    · have hne : a ≠ b := fun h ↦ by subst h; omega
      have hgt : ¬((b : ℕ) < (a : ℕ)) := by omega
      simp [hlt, hne, hgt]
    · by_cases hgt : (b : ℕ) < (a : ℕ)
      · have hne : a ≠ b := fun h ↦ by subst h; omega
        simp [hlt, hne, hgt]
      · have hab : a = b := Fin.ext (by omega)
        subst hab
        simp
  have hdiag :
      (∑ a : Fin n, ∑ b : Fin n,
        if a ≠ b then (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (a : ℕ)) else 0) =
      ((n - 1 : ℕ) : ℝ) *
        ∑ k ∈ Finset.range n,
          ((∑ m ∈ Finset.Ico (n - k) n, Γp m) + ∑ m ∈ Finset.Ico (k + 1) n, Γm m) := by
    have hrow :
        ∀ a : Fin n,
          (∑ b : Fin n,
            if a ≠ b then (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (a : ℕ)) else 0) =
          ((n - 1 : ℕ) : ℝ) * (wcltRateSum n Γp Γm - wcltRatePartialSum n Γp Γm (a : ℕ)) := by
      intro a
      rw [← Finset.sum_filter]
      have hcard : (Finset.univ.filter (fun b : Fin n ↦ a ≠ b)).card = n - 1 := by
        have hcompl : Finset.univ.filter (fun b : Fin n ↦ a ≠ b) = ({a} : Finset (Fin n))ᶜ := by
          ext b; simp [ne_comm]
        rw [hcompl, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    simp_rw [hrow, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun (a : Fin n) _ ↦ (a : ℕ))
      (fun a _ ↦ Finset.mem_range.mpr a.2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ ↦ wcltRateSum_sub_wcltRatePartialSum n Γp Γm (a : ℕ) a.2)
  rw [sum_wcltRateTail] at hdiag
  linarith

end PartialSumIdentities

section DriftAndGeneratorBlockRepresentations

/-- Explicit entry formula for $G^{(n)} = -\frac{1}{2}\Phi^{(n)}(1_n) - \mathrm{i} H^{(n)}$. -/
theorem wcltDriftOp_apply (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) (i j : Fin n) :
    wcltDriftOp n Γp Γm ζp ζm i j =
      if i = j then
        -(((wcltRatePartialSum n Γp Γm (i : ℕ) : ℂ) / 2) +
          Complex.I * (wcltFreqPartialSum n ζp ζm (i : ℕ) : ℂ))
      else 0 := by
  have hPhi1 :
      cpToeplitzOp n (wcltDissipativeCoeff Γp Γm) 1 i j =
        if i = j then (wcltRatePartialSum n Γp Γm (i : ℕ) : ℂ) else 0 := by
    rw [cpToeplitzOp_wcltDissipativeCoeff]
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_one,
      leftShift_conjTranspose_pow_mul_pow_apply, leftShift_pow_mul_conjTranspose_pow_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero, wcltRatePartialSum,
        Complex.ofReal_add, Complex.ofReal_sum]
      rw [Finset.sum_add_distrib, add_comm]
      congr 1
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr
          (by ext m; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega)
          fun _ _ ↦ rfl
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr
          (by ext m; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega)
          fun _ _ ↦ rfl
    · simp only [hij, false_and, ↓reduceIte, mul_zero, add_zero, Finset.sum_const_zero]
  have hHam :
      wcltHamiltonian n ζp ζm i j =
        if i = j then (wcltFreqPartialSum n ζp ζm (i : ℕ) : ℂ) else 0 := by
    simp only [wcltHamiltonian, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      leftShift_conjTranspose_pow_mul_pow_apply, leftShift_pow_mul_conjTranspose_pow_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [true_and, ↓reduceIte, mul_ite, mul_one, mul_zero, wcltFreqPartialSum,
        Complex.ofReal_add, Complex.ofReal_sum]
      rw [Finset.sum_add_distrib, add_comm]
      congr 1
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr
          (by ext m; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega)
          fun _ _ ↦ rfl
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr
          (by ext m; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega)
          fun _ _ ↦ rfl
    · simp only [hij, false_and, ↓reduceIte, mul_zero, add_zero, Finset.sum_const_zero]
  simp only [wcltDriftOp, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hPhi1, hHam]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    ring
  · simp [hij]

/-- Diagonal block $G_l$ of size $(n - |l|) \times (n - |l|)$ representing $\Psi|_{\mathcal{V}_l}$
for $-(n - 1) \le l \le n - 1$. -/
noncomputable def wcltDriftDiagBlock (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) (l : DiagIdx n) :
    Matrix (Fin (n - l.1.natAbs)) (Fin (n - l.1.natAbs)) ℂ :=
  Matrix.diagonal fun k : Fin (n - l.1.natAbs) ↦
    if l.1 = 0 then
      -(wcltRatePartialSum n Γp Γm (k : ℕ) : ℂ)
    else
      -((((wcltRatePartialSum n Γp Γm (k : ℕ) +
            wcltRatePartialSum n Γp Γm ((k : ℕ) + l.1.natAbs)) / 2 : ℝ) : ℂ) +
        Complex.I * (((if 0 < l.1 then (1 : ℝ) else -1) *
          (wcltFreqPartialSum n ζp ζm (k : ℕ) -
            wcltFreqPartialSum n ζp ζm ((k : ℕ) + l.1.natAbs)) : ℝ) : ℂ))

theorem wcltDriftDiagBlock_def (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) (l : DiagIdx n) :
    wcltDriftDiagBlock n Γp Γm ζp ζm l =
      Matrix.diagonal fun k : Fin (n - l.1.natAbs) ↦
        if l.1 = 0 then
          -(wcltRatePartialSum n Γp Γm (k : ℕ) : ℂ)
        else
          -((((wcltRatePartialSum n Γp Γm (k : ℕ) +
                wcltRatePartialSum n Γp Γm ((k : ℕ) + l.1.natAbs)) / 2 : ℝ) : ℂ) +
            Complex.I * (((if 0 < l.1 then (1 : ℝ) else -1) *
              (wcltFreqPartialSum n ζp ζm (k : ℕ) -
                wcltFreqPartialSum n ζp ζm ((k : ℕ) + l.1.natAbs)) : ℝ) : ℂ)) := rfl

private lemma wcltNonDissipativeOp_single_apply (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ)
    (idx₁ idx₂ : Fin n × Fin n) :
    wcltNonDissipativeOp n Γp Γm ζp ζm (Matrix.single idx₂.1 idx₂.2 1) idx₁.1 idx₁.2 =
      (if idx₁ = idx₂ then
        -(((wcltRatePartialSum n Γp Γm (idx₁.1 : ℕ) : ℂ) / 2) -
          Complex.I * (wcltFreqPartialSum n ζp ζm (idx₁.1 : ℕ) : ℂ))
      else 0) +
      (if idx₁ = idx₂ then
        -(((wcltRatePartialSum n Γp Γm (idx₁.2 : ℕ) : ℂ) / 2) +
          Complex.I * (wcltFreqPartialSum n ζp ζm (idx₁.2 : ℕ) : ℂ))
      else 0) := by
  simp only [wcltNonDissipativeOp_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, wcltDriftOp_apply, single_one_apply]
  congr 1
  · rw [Finset.sum_eq_single idx₁.1]
    · by_cases h12 : idx₁ = idx₂
      · rw [h12]; simp; ring
      · have hne : ¬(idx₁.1 = idx₂.1 ∧ idx₁.2 = idx₂.2) := fun ⟨h1, h2⟩ ↦ h12 (Prod.ext h1 h2)
        simp [h12, hne]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ idx₁.1) h
  · rw [Finset.sum_eq_single idx₁.2]
    · by_cases h12 : idx₁ = idx₂
      · rw [h12]; simp
      · have hne : ¬(idx₁.1 = idx₂.1 ∧ idx₁.2 = idx₂.2) := fun ⟨h1, h2⟩ ↦ h12 (Prod.ext h1 h2)
        simp [h12, hne]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ idx₁.2) h

/-- In the diagonal ordering induced by $\mathcal{V} = \{\mathcal{V}_l\}_{l=-(n-1)}^{n-1}$, the
non-dissipative superoperator $\Psi(x) = G^{(n)*} x + x G^{(n)}$ has the diagonal-block matrix
representation $[\Psi]_v = \overline{\bigoplus}_{l=-(n-1)}^{n-1} G_l$. -/
theorem diagSuperopMatrix_wcltNonDissipativeOp (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) :
    diagSuperopMatrix n (wcltNonDissipativeOp n Γp Γm ζp ζm) =
      Matrix.blockDiagonal' (wcltDriftDiagBlock n Γp Γm ζp ζm) := by
  ext p q
  rcases p with ⟨l₁, a⟩
  rcases q with ⟨l₂, b⟩
  simp only [diagSuperopMatrix_apply, diagVec_apply]
  let idx₁ := diagCoordEquiv n ⟨l₁, a⟩
  let idx₂ := diagCoordEquiv n ⟨l₂, b⟩
  rw [show (diagCoordEquiv n ⟨l₂, b⟩).1 = idx₂.1 from rfl,
    show (diagCoordEquiv n ⟨l₂, b⟩).2 = idx₂.2 from rfl,
    show (diagCoordEquiv n ⟨l₁, a⟩).1 = idx₁.1 from rfl,
    show (diagCoordEquiv n ⟨l₁, a⟩).2 = idx₁.2 from rfl,
    wcltNonDissipativeOp_single_apply]
  by_cases hl : l₁ = l₂
  · subst hl
    rw [Matrix.blockDiagonal'_apply_eq]
    by_cases hab : a = b
    · subst hab
      have hidx : idx₁ = idx₂ := rfl
      rw [← hidx]
      simp only [↓reduceIte, wcltDriftDiagBlock, Matrix.diagonal_apply_eq]
      by_cases hl0 : l₁.1 = 0
      · have h1 : (idx₁.1 : ℕ) = (a : ℕ) := by
          dsimp [idx₁]; simp [diagCoordEquiv_apply, diagCoordToFun_def, hl0]
        have h2 : (idx₁.2 : ℕ) = (a : ℕ) := by
          dsimp [idx₁]; simp [diagCoordEquiv_apply, diagCoordToFun_def, hl0]
        simp only [hl0, ↓reduceIte, h1, h2]
        ring
      · by_cases hlpos : 0 < l₁.1
        · have hlneg : ¬(l₁.1 < 0) := by omega
          have h1 : (idx₁.1 : ℕ) = (a : ℕ) + l₁.1.natAbs := by
            dsimp [idx₁]; simp [diagCoordEquiv_apply, diagCoordToFun_def, hlneg]
          have h2 : (idx₁.2 : ℕ) = (a : ℕ) := by
            dsimp [idx₁]; simp [diagCoordEquiv_apply, diagCoordToFun_def, hlneg]
          simp only [hl0, hlpos, ↓reduceIte, h1, h2, Complex.ofReal_add, Complex.ofReal_sub,
            Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_one]
          ring
        · have hlneg : l₁.1 < 0 := by omega
          have h1 : (idx₁.1 : ℕ) = (a : ℕ) := by
            dsimp [idx₁]; simp [diagCoordEquiv_apply, diagCoordToFun_def, hlneg]
          have h2 : (idx₁.2 : ℕ) = (a : ℕ) + l₁.1.natAbs := by
            dsimp [idx₁]; simp [diagCoordEquiv_apply, diagCoordToFun_def, hlneg]
          simp only [hl0, hlpos, ↓reduceIte, h1, h2, Complex.ofReal_add, Complex.ofReal_sub,
            Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_neg,
            Complex.ofReal_one]
          ring
    · have hidx : idx₁ ≠ idx₂ := fun h ↦ hab (by
        have hinj := (diagCoordEquiv n).injective h
        exact eq_of_heq (Sigma.mk.inj hinj).2)
      simp [hidx, wcltDriftDiagBlock, Matrix.diagonal_apply_ne _ hab]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hl]
    have hidx : idx₁ ≠ idx₂ := fun h ↦ hl (by
      have := (diagCoordEquiv n).injective h
      exact (Sigma.mk.inj this).1)
    simp [hidx]

/-- For $\Gamma_m^\pm \ge 0$, the operator norm of the non-dissipative part
$\Psi(x) = G^{(n)*} x + x G^{(n)}$ satisfies
$$\|\Psi\|_{\mathrm{op}} \le \sqrt{s^2 + \tilde{s}_{\mathrm{abs}}^2}, \qquad
\tilde{s}_{\mathrm{abs}} = \sum_{m=1}^{n-1} (|\zeta_m^+| + |\zeta_m^-|).$$ -/
theorem wcltNonDissipativeOp_l2OpNorm_le (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ)
    (hΓp : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γp m) (hΓm : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γm m) :
    let s : ℝ := wcltRateSum n Γp Γm
    let sTildeAbs : ℝ := ∑ m ∈ Finset.Ico 1 n, (|ζp m| + |ζm m|)
    Matrix.l2OpNorm (stdSuperopMatrixFin n (wcltNonDissipativeOp n Γp Γm ζp ζm)) ≤
      Real.sqrt (s ^ 2 + sTildeAbs ^ 2) := by
  intro s sTildeAbs
  have hs_nonneg : 0 ≤ s :=
    Finset.sum_nonneg fun m hm ↦ add_nonneg
      (hΓp m (Finset.mem_Ico.mp hm).1) (hΓm m (Finset.mem_Ico.mp hm).1)
  rw [stdSuperopMatrixFin_def, Matrix.l2OpNorm_reindex,
    ← Matrix.l2OpNorm_reindex (diagCoordEquiv n).symm (diagCoordEquiv n).symm,
    ← diagSuperopMatrix_eq_reindex, diagSuperopMatrix_wcltNonDissipativeOp]
  by_cases hne : Nonempty (DiagIdx n)
  · have : Nonempty (DiagIdx n) := hne
    rw [l2OpNorm_blockDiagonal']
    refine Finset.sup'_le _ _ fun l _ ↦ ?_
    refine l2OpNorm_le_of_sq_le _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hdiag :
        ∑ a : Fin (n - l.1.natAbs),
          ‖∑ b : Fin (n - l.1.natAbs), wcltDriftDiagBlock n Γp Γm ζp ζm l a b * v b‖ ^ 2 =
        ∑ a : Fin (n - l.1.natAbs),
          ‖wcltDriftDiagBlock n Γp Γm ζp ζm l a a‖ ^ 2 * ‖v a‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · rw [norm_mul, mul_pow]
      · intro b _ hba
        simp [wcltDriftDiagBlock, Matrix.diagonal_apply_ne _ (Ne.symm hba)]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hdiag, Real.sq_sqrt (by positivity), Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have ha_lt : (a : ℕ) + l.1.natAbs < n := by
      have hm := Finset.mem_Icc.mp l.2
      have ha := a.2
      omega
    by_cases hl0 : l.1 = 0
    · simp only [wcltDriftDiagBlock, Matrix.diagonal_apply_eq, hl0, ↓reduceIte,
        norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h0 := wcltRatePartialSum_nonneg n Γp Γm hΓp hΓm (a : ℕ)
      have hle := wcltRatePartialSum_le_wcltRateSum n Γp Γm hΓp hΓm (a : ℕ) (by omega)
      rw [abs_of_nonneg h0]
      nlinarith [sq_nonneg sTildeAbs]
    · simp only [wcltDriftDiagBlock, Matrix.diagonal_apply_eq, hl0, ↓reduceIte,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_neg]
      set x : ℝ :=
        (wcltRatePartialSum n Γp Γm (a : ℕ) +
          wcltRatePartialSum n Γp Γm ((a : ℕ) + l.1.natAbs)) / 2
      set signL : ℝ := if 0 < l.1 then 1 else -1
      set y : ℝ :=
        signL * (wcltFreqPartialSum n ζp ζm (a : ℕ) -
          wcltFreqPartialSum n ζp ζm ((a : ℕ) + l.1.natAbs))
      have hnormSq : Complex.normSq ((x : ℂ) + Complex.I * (y : ℂ)) = x ^ 2 + y ^ 2 := by
        simp [Complex.normSq_apply, sq]
      rw [hnormSq]
      have hx0 : 0 ≤ x := div_nonneg
        (add_nonneg (wcltRatePartialSum_nonneg n Γp Γm hΓp hΓm _)
          (wcltRatePartialSum_nonneg n Γp Γm hΓp hΓm _)) zero_le_two
      have hxs : x ≤ s := wcltRatePartialSum_avg_le n Γp Γm hΓp hΓm l.1.natAbs (a : ℕ) ha_lt
      have hsign : |signL| = 1 := by
        dsimp only [signL]; split_ifs <;> simp
      have hy_abs : |y| ≤ sTildeAbs := by
        dsimp only [y]
        rw [abs_mul, hsign, one_mul]
        -- `s̃(k) - s̃(k + |l|) = ∑_{m=n-k-|l|}^{n-1-k} ζ_m^+ - ∑_{m=k+1}^{k+|l|} ζ_m^-`
        have hexact :
            wcltFreqPartialSum n ζp ζm (a : ℕ) -
              wcltFreqPartialSum n ζp ζm ((a : ℕ) + l.1.natAbs) =
            (∑ m ∈ Finset.Ico (n - ((a : ℕ) + l.1.natAbs)) (n - (a : ℕ)), ζp m) -
              ∑ m ∈ Finset.Ico ((a : ℕ) + 1) ((a : ℕ) + l.1.natAbs + 1), ζm m := by
          simp only [wcltFreqPartialSum]
          have hp_split :
              (∑ m ∈ Finset.Icc 1 (n - 1 - (a : ℕ)), ζp m) =
                (∑ m ∈ Finset.Icc 1 (n - 1 - ((a : ℕ) + l.1.natAbs)), ζp m) +
                  ∑ m ∈ Finset.Ico (n - ((a : ℕ) + l.1.natAbs)) (n - (a : ℕ)), ζp m := by
            have heq1 : Finset.Icc 1 (n - 1 - (a : ℕ)) = Finset.Ico 1 (n - (a : ℕ)) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            have heq2 : Finset.Icc 1 (n - 1 - ((a : ℕ) + l.1.natAbs)) =
                Finset.Ico 1 (n - ((a : ℕ) + l.1.natAbs)) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [heq1, heq2, Finset.sum_Ico_consecutive _
              (by omega : 1 ≤ n - ((a : ℕ) + l.1.natAbs))
              (by omega : n - ((a : ℕ) + l.1.natAbs) ≤ n - (a : ℕ))]
          have hm_split :
              (∑ m ∈ Finset.Icc 1 ((a : ℕ) + l.1.natAbs), ζm m) =
                (∑ m ∈ Finset.Icc 1 (a : ℕ), ζm m) +
                  ∑ m ∈ Finset.Ico ((a : ℕ) + 1) ((a : ℕ) + l.1.natAbs + 1), ζm m := by
            have heq1 : Finset.Icc 1 ((a : ℕ) + l.1.natAbs) =
                Finset.Ico 1 ((a : ℕ) + l.1.natAbs + 1) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            have heq2 : Finset.Icc 1 (a : ℕ) = Finset.Ico 1 ((a : ℕ) + 1) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [heq1, heq2, Finset.sum_Ico_consecutive _
              (by omega : 1 ≤ (a : ℕ) + 1)
              (by omega : (a : ℕ) + 1 ≤ (a : ℕ) + l.1.natAbs + 1)]
          linarith
        rw [hexact]
        calc |(∑ m ∈ Finset.Ico (n - ((a : ℕ) + l.1.natAbs)) (n - (a : ℕ)), ζp m) -
              ∑ m ∈ Finset.Ico ((a : ℕ) + 1) ((a : ℕ) + l.1.natAbs + 1), ζm m|
            ≤ |∑ m ∈ Finset.Ico (n - ((a : ℕ) + l.1.natAbs)) (n - (a : ℕ)), ζp m| +
                |∑ m ∈ Finset.Ico ((a : ℕ) + 1) ((a : ℕ) + l.1.natAbs + 1), ζm m| := by
              simpa [sub_eq_add_neg] using abs_add_le
                (∑ m ∈ Finset.Ico (n - ((a : ℕ) + l.1.natAbs)) (n - (a : ℕ)), ζp m)
                (-∑ m ∈ Finset.Ico ((a : ℕ) + 1) ((a : ℕ) + l.1.natAbs + 1), ζm m)
          _ ≤ (∑ m ∈ Finset.Ico (n - ((a : ℕ) + l.1.natAbs)) (n - (a : ℕ)), |ζp m|) +
                ∑ m ∈ Finset.Ico ((a : ℕ) + 1) ((a : ℕ) + l.1.natAbs + 1), |ζm m| :=
              add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ (∑ m ∈ Finset.Ico 1 n, |ζp m|) + ∑ m ∈ Finset.Ico 1 n, |ζm m| :=
              add_le_add
                (Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Ico_subset_Ico (by omega) (by omega)) fun _ _ _ ↦ abs_nonneg _)
                (Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Ico_subset_Ico (by omega) (by omega)) fun _ _ _ ↦ abs_nonneg _)
          _ = sTildeAbs := by simp [sTildeAbs, Finset.sum_add_distrib]
      have hy_sq : y ^ 2 ≤ sTildeAbs ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
      have hx_sq : x ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hx0 hxs 2
      linarith
  · have : IsEmpty (DiagIdx n) := not_nonempty_iff.mp hne
    have hzero : Matrix.blockDiagonal' (wcltDriftDiagBlock n Γp Γm ζp ζm) = 0 :=
      Subsingleton.elim _ 0
    rw [hzero, Matrix.l2OpNorm_zero]
    exact Real.sqrt_nonneg _

/-- When the frequency shifts vanish ($\zeta_m^\pm = 0$), the operator norm of the non-dissipative
part $\Psi$ satisfies $\|\Psi\|_{\mathrm{op}} \le s$. -/
theorem wcltNonDissipativeOp_l2OpNorm_le_of_freq_zero (n : ℕ) (Γp Γm : ℕ → ℝ)
    (hΓp : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γp m) (hΓm : ∀ m : ℕ, 1 ≤ m → 0 ≤ Γm m) :
    Matrix.l2OpNorm
        (stdSuperopMatrixFin n (wcltNonDissipativeOp n Γp Γm (fun _ ↦ 0) (fun _ ↦ 0))) ≤
      wcltRateSum n Γp Γm := by
  have hs0 : 0 ≤ wcltRateSum n Γp Γm :=
    Finset.sum_nonneg fun m hm ↦ add_nonneg
      (hΓp m (Finset.mem_Ico.mp hm).1) (hΓm m (Finset.mem_Ico.mp hm).1)
  have h := wcltNonDissipativeOp_l2OpNorm_le n Γp Γm (fun _ ↦ 0) (fun _ ↦ 0) hΓp hΓm
  dsimp only at h
  simp only [abs_zero, add_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h
  rwa [Real.sqrt_sq hs0] at h

/-- In the diagonal ordering $v$, the full WCLT generator $\mathcal{L}_T^{(n)}$ has the
diagonal-block matrix representation
$$[\mathcal{L}_T^{(n)}]_v = \overline{\bigoplus}_{l=-(n-1)}^{n-1} (T_{|l|}^{(n)} + G_l).$$ -/
theorem diagSuperopMatrix_wcltGenerator (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) :
    diagSuperopMatrix n (wcltGenerator n Γp Γm ζp ζm) =
      Matrix.blockDiagonal' (fun l : DiagIdx n ↦
        toeplitzDiagBlock n (wcltDissipativeCoeff Γp Γm) l +
          wcltDriftDiagBlock n Γp Γm ζp ζm l) := by
  have hadd :
      diagSuperopMatrix n (wcltGenerator n Γp Γm ζp ζm) =
        diagSuperopMatrix n (cpToeplitzOp n (wcltDissipativeCoeff Γp Γm)) +
          diagSuperopMatrix n (wcltNonDissipativeOp n Γp Γm ζp ζm) := by
    ext p q
    simp [diagSuperopMatrix_apply, diagVec_apply, wcltGenerator]
  rw [hadd, diagSuperopMatrix_cpToeplitzOp, diagSuperopMatrix_wcltNonDissipativeOp]
  ext p q
  rcases p with ⟨l₁, a⟩
  rcases q with ⟨l₂, b⟩
  by_cases hl : l₁ = l₂
  · subst hl
    simp [Matrix.blockDiagonal'_apply_eq]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hl]

/-- Cyclic-diagonal block of $\Psi$ on $\mathcal{B}_j$: $G_0$ for $j = 0$ and
$G_{-j} \oplus G_{n-j}$ for $1 \le j \le n - 1$. -/
noncomputable def wcltDriftCyclicBlock (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  if hj0 : (j : ℕ) = 0 then
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1) := by
      rw [Finset.mem_Icc]; have := j.2; omega
    let e0 : Fin (n - (0 : ℤ).natAbs) ≃ Fin n := finCongr (by simp)
    Matrix.reindex e0 e0 (wcltDriftDiagBlock n Γp Γm ζp ζm ⟨0, h0_mem⟩)
  else
    have hm_mem : (-(j : ℤ)) ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1) := by
      rw [Finset.mem_Icc]; have := j.2; omega
    have hp_mem : (((n - (j : ℕ) : ℕ) : ℤ)) ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1) := by
      rw [Finset.mem_Icc]; have := j.2; omega
    let em : Fin (n - (-(j : ℤ)).natAbs) ≃ Fin (n - (j : ℕ)) := finCongr (by simp)
    let ep : Fin (n - (((n - (j : ℕ) : ℕ) : ℤ)).natAbs) ≃ Fin (j : ℕ) :=
      finCongr (by have := j.2; simp; omega)
    let e : Fin ((n - (j : ℕ)) + (j : ℕ)) ≃ Fin n := finCongr (by have := j.2; omega)
    Matrix.reindex e e
      (Matrix.finBlockDiag
        (Matrix.reindex em em (wcltDriftDiagBlock n Γp Γm ζp ζm ⟨-(j : ℤ), hm_mem⟩))
        (Matrix.reindex ep ep (wcltDriftDiagBlock n Γp Γm ζp ζm ⟨((n - (j : ℕ) : ℕ) : ℤ), hp_mem⟩)))

/-- Cyclic-diagonal block representation of the non-dissipative superoperator $\Psi$:
$$[\Psi]_b = G_0 \oplus \bigoplus_{j=1}^{n-1} (G_{-j} \oplus G_{n-j}).$$ -/
theorem cyclicSuperopMatrix_wcltNonDissipativeOp (n : ℕ) (Γp Γm ζp ζm : ℕ → ℝ) :
    cyclicSuperopMatrix n (wcltNonDissipativeOp n Γp Γm ζp ζm) =
      Matrix.reindex (Equiv.sigmaEquivProd (Fin n) (Fin n)) (Equiv.sigmaEquivProd (Fin n) (Fin n))
        (Matrix.blockDiagonal' (wcltDriftCyclicBlock n Γp Γm ζp ζm)) := by
  ext p q
  rcases p with ⟨j₁, i₁⟩
  rcases q with ⟨j₂, i₂⟩
  simp only [cyclicSuperopMatrix_apply, cyclicVec_apply]
  let idx₁ := cyclicCoordEquiv n (j₁, i₁)
  let idx₂ := cyclicCoordEquiv n (j₂, i₂)
  rw [show (cyclicCoordEquiv n (j₂, i₂)).1 = idx₂.1 from rfl,
    show (cyclicCoordEquiv n (j₂, i₂)).2 = idx₂.2 from rfl,
    show (cyclicCoordEquiv n (j₁, i₁)).1 = idx₁.1 from rfl,
    show (cyclicCoordEquiv n (j₁, i₁)).2 = idx₁.2 from rfl,
    wcltNonDissipativeOp_single_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sigmaEquivProd_symm_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    rw [Matrix.blockDiagonal'_apply_eq]
    by_cases hi : i₁ = i₂
    · subst hi
      have hidx : idx₁ = idx₂ := rfl
      rw [← hidx]
      simp only [↓reduceIte, wcltDriftCyclicBlock]
      by_cases hj0 : (j₁ : ℕ) = 0
      · simp only [hj0, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
          finCongr_apply, wcltDriftDiagBlock, Matrix.diagonal_apply_eq, Fin.val_cast, ↓reduceIte]
        have hc1 : (idx₁.1 : ℕ) = (i₁ : ℕ) := rfl
        have hc2 : (idx₁.2 : ℕ) = (i₁ : ℕ) := by
          dsimp only [idx₁]; rw [cyclicCoordEquiv_apply]; dsimp only
          rw [hj0, add_zero, Nat.mod_eq_of_lt i₁.2]
        rw [hc1, hc2]; ring
      · simp only [hj0, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply]
        by_cases hlt : (i₁ : ℕ) < n - (j₁ : ℕ)
        · have hs : (finCongr (by have := j₁.2; omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₁ =
              Fin.castAdd (j₁ : ℕ) ⟨(i₁ : ℕ), hlt⟩ := Fin.ext rfl
          rw [hs, Matrix.finBlockDiag_castAdd_castAdd]
          simp only [Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
            wcltDriftDiagBlock, Matrix.diagonal_apply_eq, Fin.val_cast]
          have hneg : ¬((-(j₁ : ℤ)) = 0) := by omega
          have hnotpos : ¬(0 < -(j₁ : ℤ)) := by omega
          have hc1 : (idx₁.1 : ℕ) = (i₁ : ℕ) := rfl
          have hc2 : (idx₁.2 : ℕ) = (i₁ : ℕ) + (j₁ : ℕ) := by
            dsimp only [idx₁]; rw [cyclicCoordEquiv_apply]; dsimp only
            exact Nat.mod_eq_of_lt (by omega)
          have hna : (-(j₁ : ℤ)).natAbs = (j₁ : ℕ) := by simp
          simp only [hneg, hnotpos, ↓reduceIte, hc1, hc2, hna, Complex.ofReal_add,
            Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul,
            Complex.ofReal_neg, Complex.ofReal_one]
          ring
        · have hs : (finCongr (by have := j₁.2; omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₁ =
              Fin.natAdd (n - (j₁ : ℕ)) ⟨(i₁ : ℕ) - (n - (j₁ : ℕ)), by have := i₁.2; omega⟩ :=
            Fin.ext (by dsimp; have := j₁.2; omega)
          rw [hs, Matrix.finBlockDiag_natAdd_natAdd]
          simp only [Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
            wcltDriftDiagBlock, Matrix.diagonal_apply_eq, Fin.val_cast]
          have hpos_int : 0 < (((n - (j₁ : ℕ) : ℕ) : ℤ)) := by have := j₁.2; omega
          have hnz_int : ¬((((n - (j₁ : ℕ) : ℕ) : ℤ)) = 0) := by omega
          have hc1 : (idx₁.1 : ℕ) = (i₁ : ℕ) - (n - (j₁ : ℕ)) + (n - (j₁ : ℕ)) := by
            dsimp only [idx₁]; rw [cyclicCoordEquiv_apply]; dsimp only
            have := j₁.2; omega
          have hc2 : (idx₁.2 : ℕ) = (i₁ : ℕ) - (n - (j₁ : ℕ)) := by
            dsimp only [idx₁]; rw [cyclicCoordEquiv_apply]; dsimp only
            have heq : (i₁ : ℕ) + (j₁ : ℕ) = n + ((i₁ : ℕ) - (n - (j₁ : ℕ))) := by
              have := j₁.2; omega
            rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := i₁.2; omega)]
          have hna : (((n - (j₁ : ℕ) : ℕ) : ℤ)).natAbs = n - (j₁ : ℕ) :=
            Int.natAbs_natCast (n - (j₁ : ℕ))
          simp only [hnz_int, hpos_int, ↓reduceIte, hc1, hc2, hna, Complex.ofReal_add,
            Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul,
            Complex.ofReal_one]
          ring
    · have hidx : idx₁ ≠ idx₂ := fun h ↦ hi (Prod.mk.inj ((cyclicCoordEquiv n).injective h)).2
      simp only [hidx, ↓reduceIte, add_zero, wcltDriftCyclicBlock]
      by_cases hj0 : (j₁ : ℕ) = 0
      · simp only [hj0, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
          wcltDriftDiagBlock]
        exact (Matrix.diagonal_apply_ne _ (fun h ↦ hi ((finCongr _).symm.injective h))).symm
      · simp only [hj0, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply]
        set u₁ := (finCongr (by have := j₁.2; omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₁
        set u₂ := (finCongr (by have := j₁.2; omega : (n - (j₁ : ℕ)) + (j₁ : ℕ) = n)).symm i₂
        have hu : u₁ ≠ u₂ := fun h ↦ hi ((finCongr _).symm.injective h)
        rcases finSumFinEquiv.surjective u₁ with ⟨s₁, hs₁⟩
        rcases finSumFinEquiv.surjective u₂ with ⟨s₂, hs₂⟩
        rw [← hs₁, ← hs₂]
        rcases s₁ with a₁ | b₁ <;> rcases s₂ with a₂ | b₂
        · simp only [finSumFinEquiv_apply_left, Matrix.finBlockDiag_castAdd_castAdd,
            Matrix.submatrix_apply, wcltDriftDiagBlock]
          exact (Matrix.diagonal_apply_ne _ (fun h ↦ hu (by
            rw [← hs₁, ← hs₂]; congr 1
            exact congrArg Sum.inl ((finCongr _).symm.injective h)))).symm
        · simp [Matrix.finBlockDiag_castAdd_natAdd]
        · simp [Matrix.finBlockDiag_natAdd_castAdd]
        · simp only [finSumFinEquiv_apply_right, Matrix.finBlockDiag_natAdd_natAdd,
            Matrix.submatrix_apply, wcltDriftDiagBlock]
          exact (Matrix.diagonal_apply_ne _ (fun h ↦ hu (by
            rw [← hs₁, ← hs₂]; congr 1
            exact congrArg Sum.inr ((finCongr _).symm.injective h)))).symm
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj]
    have hidx : idx₁ ≠ idx₂ := fun h ↦ hj (Prod.mk.inj ((cyclicCoordEquiv n).injective h)).1
    simp [hidx]

/-- Cyclic-diagonal block representation of the full WCLT generator $\mathcal{L}_T^{(n)}$:
$$[\mathcal{L}_T^{(n)}]_b = (T_0 + G_0) \oplus
  \bigoplus_{j=1}^{n-1} \bigl((T_{-j} + G_{-j}) \oplus (T_{n-j} + G_{n-j})\bigr).$$ -/
theorem cyclicSuperopMatrix_wcltGenerator (n : ℕ) [NeZero n] (Γp Γm ζp ζm : ℕ → ℝ) :
    cyclicSuperopMatrix n (wcltGenerator n Γp Γm ζp ζm) =
      Matrix.reindex (Equiv.sigmaEquivProd (Fin n) (Fin n)) (Equiv.sigmaEquivProd (Fin n) (Fin n))
        (Matrix.blockDiagonal' (fun j : Fin n ↦
          cpToeplitzCyclicBlock (wcltDissipativeCoeff Γp Γm) n j +
            wcltDriftCyclicBlock n Γp Γm ζp ζm j)) := by
  have hadd :
      cyclicSuperopMatrix n (wcltGenerator n Γp Γm ζp ζm) =
        cyclicSuperopMatrix n (cpToeplitzOp n (wcltDissipativeCoeff Γp Γm)) +
          cyclicSuperopMatrix n (wcltNonDissipativeOp n Γp Γm ζp ζm) := by
    ext p q
    simp [cyclicSuperopMatrix_apply, cyclicVec_apply, wcltGenerator]
  rw [hadd, cyclicSuperopMatrix_cpToeplitzOp, cyclicSuperopMatrix_wcltNonDissipativeOp]
  ext p q
  rcases p with ⟨j₁, i₁⟩
  rcases q with ⟨j₂, i₂⟩
  by_cases hj : j₁ = j₂
  · subst hj
    simp [Matrix.reindex_apply, Matrix.blockDiagonal'_apply_eq]
  · simp [Matrix.reindex_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hj]

end DriftAndGeneratorBlockRepresentations

end Papers.arxiv_2305_10514
end
