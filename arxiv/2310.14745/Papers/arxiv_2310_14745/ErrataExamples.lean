module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Vlachos, Aryan Kaushik, Yonina C.
   Eldar, George C. Alexandropoulos, "Time-Domain Channel Estimation for Extremely Large MIMO
   THz Communication Systems Under Dual-Wideband Fading Conditions", arXiv:2310.14745 (v2),
   https://arxiv.org/abs/2310.14745. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14745.AdmmOptimization
public import Papers.arxiv_2310_14745.SignalFactorization

/-!
# Counterexamples for Source Statement Discrepancies (`README.md#formalization-notes`)

This module provides compiling concrete counterexamples demonstrating each typographical
discrepancy documented in `README.md#formalization-notes` for `arXiv:2310.14745v2`:

1. **Proposition 1 (`manuscript.tex:207, 210`)**: scalar delay entries $e_{m,n,\ell} \in \{0,1\}$
   cannot represent $K \ge 2$ distinct delay bins when $q_0 \neq q_1$, and $\mathbb{C}^{M \times N}
   \neq \mathbb{C}^{M \times T}$ when $N \neq T$.
2. **Proposition 2 (`manuscript.tex:321`)**: substituting $\mathbf{F}_{\mathrm{TX}}$ for
   $\mathbf{F}_{\mathrm{RX}}$ in $\mathbf{F}_1$ yields an incorrect channel matrix
   whenever $\mathbf{F}_{\mathrm{TX}} \neq \mathbf{F}_{\mathrm{RX}}$.
3. **$\mathbf{H}$-subproblem stationarity (`manuscript.tex:424, 432, 436`)**: omitting the
   right factor $\mathbf{A}^{\mathrm{H}}$ and flipping the sign of the penalty derivative fails to
   characterize minimizers of $\mathcal{L}_\rho(\mathbf{H})$.
4. **Receiver steering vector length (`manuscript.tex:471`)**: indexing up to $N - 1$ instead of
   $M - 1$ yields $N \neq M$ entries when $M \neq N$.
5. **$\mathcal{OP}_2$ projected Moore–Penrose formula (`manuscript.tex:286–289, 304`)**:
   projecting the unconstrained least-squares solution $\mathcal{P}(\mathbf{Y}
   (\mathbf{\Phi}\mathbf{E}^*)^\dagger)$ does not in general minimize the constrained
   $\mathcal{OP}_2$ objective over block-diagonal matrices $\mathbf{H}$.

## Main declarations

- `erratum_prop1_scalar_delay_insufficient`: concrete $1 \times 1$ system with $K = 2$ delay
  bins where distinct delays produce received values $2$ and $5$, outside $\{0 \cdot 2,
  1 \cdot 2\}$.
- `erratum_prop2_tx_for_rx_mismatch`: concrete $2 \times 2$ channel where replacing
  $\mathbf{F}_{\mathrm{RX}}$ by $\mathbf{F}_{\mathrm{TX}}$ in $\mathbf{F}_1$
  changes the reconstructed matrix entry from $2$ to $1$.
- `erratum_admm_h_gradient_counterexample`: concrete $1 \times 1$ ADMM $\mathbf{H}$-subproblem
  with $\rho = 1$, $\mathbf{A} = [2]$, $\mathbf{Y} = [0]$, $\mathbf{R}_0 = [1]$, $\mathbf{C} = [0]$,
  where the global minimizer $H^\star = [1/9]$ achieves objective $4/9 < 6$ (the objective at
  the source equation's root $H_{\mathrm{src}} = [-1]$) and fails the source equation.
- `erratum_op2_proj_pinv_suboptimal`: concrete $M = 2, N = L_t = L_p = K = T = 1$ instance
  with $\mathbf{A} = \mathbf{\Phi}\mathbf{E} = [1, 1]^{\mathrm{T}}$ and
  $\mathbf{Y} = [1, 0]^{\mathrm{T}}$ where $\mathcal{P}(\mathbf{Y}\mathbf{A}^\dagger)$ gives
  objective $1/4 > 0$.

## Source correspondence

- `manuscript.tex` (Proposition 1, `manuscript.tex:183`; Algorithm 1, `manuscript.tex:291`;
  Proposition 2 / Eq. (22), `manuscript.tex:314–318`; Eq. (44), `manuscript.tex:435`;
  Eq. (49), `manuscript.tex:481`).
-/

public section

namespace Papers.arxiv_2310_14745

open Complex Matrix

/-- **Erratum 1 counterexample (`manuscript.tex:207`)**: for $M = N = L_t = L_p = T = 1$, $K = 2$,
unit channel gain $h = 1$, and training samples $(q_0, q_1) = (2, 5)$, the received signal for
delay bin $\kappa = 0$ is $2$ while for $\kappa = 1$ it is $5$. A single scalar indicator
$e_{1,1,1} \in \{0, 1\}$ multiplying a single sample $q_0 = 2$ can only yield $0$ or $2$, never
$5$. -/
theorem erratum_prop1_scalar_delay_insufficient :
    let h : Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ ↦ 1
    let q : Fin 1 → Fin 1 → Fin 1 → Fin 2 → ℂ := fun _ _ _ k ↦ if k = 0 then 2 else 5
    let κ₀ : Fin 1 → Fin 1 → Fin 1 → Fin 1 → Fin 2 := fun _ _ _ _ ↦ 0
    let κ₁ : Fin 1 → Fin 1 → Fin 1 → Fin 1 → Fin 2 := fun _ _ _ _ ↦ 1
    noiselessReceived h q κ₀ 0 0 = 2 ∧
      noiselessReceived h q κ₁ 0 0 = 5 ∧
      ∀ e : ℂ, e ∈ ({0, 1} : Set ℂ) → e * 2 ≠ 5 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [noiselessReceived_apply]
  · simp [noiselessReceived_apply]
  · intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> norm_num

/-- **Erratum 2 counterexample (`manuscript.tex:321`)**: for $M = N = 2$, $L_p = 1$,
$\bar{\alpha}_0 = 1$, $\mathbf{z}_{\mathrm{RX}}(0) = \mathbf{z}_{\mathrm{TX}}(0) =
(1, 1)^{\mathrm{T}}$, $\mathbf{F}_{\mathrm{TX}} = \mathbf{I}_2$, and
$\mathbf{F}_{\mathrm{RX}}(i, j) = (-1)^{i \cdot j}$, using $\mathbf{F}_{\mathrm{RX}}$
in $\mathbf{F}_1$ yields $H_{0, (0, 0, 0)} = 2$, whereas substituting $\mathbf{F}_{\mathrm{TX}}$
yields $1 \neq 2$. -/
theorem erratum_prop2_tx_for_rx_mismatch :
    let αBar : Fin 1 → ℂ := fun _ ↦ 1
    let F_RX : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    let F_TX : Matrix (Fin 2) (Fin 2) ℂ := 1
    let zRX : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ 1
    let zTX : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ 1
    (beamspaceLeftFactor 2 1 F_RX *
        beamspaceMiddleMatrix αBar zRX zTX *
        beamspaceRightFactor 2 1 F_TX) 0 (0, 0, 0) = 2 ∧
      (beamspaceLeftFactor 2 1 F_TX *
        beamspaceMiddleMatrix αBar zRX zTX *
        beamspaceRightFactor 2 1 F_TX) 0 (0, 0, 0) = 1 := by
  intro αBar F_RX F_TX zRX zTX
  rw [← channelMatrix_eq_beamspace_factorization αBar F_RX F_TX zRX zTX,
    ← channelMatrix_eq_beamspace_factorization αBar F_TX F_TX zRX zTX]
  constructor
  · simp only [channelMatrix_apply, ↓reduceIte, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      F_RX, F_TX, αBar, zRX, zTX, Matrix.of_apply, Matrix.one_apply, mul_one, one_mul]
    norm_num
  · simp only [channelMatrix_apply, ↓reduceIte, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      F_TX, αBar, zRX, zTX, Matrix.one_apply, mul_one, one_mul]
    norm_num

/-- **Erratum 3 counterexample (`manuscript.tex:424, 432, 436`)**: for $1 \times 1$ matrices
$\mathbf{Y} = [0]$, $\mathbf{A} = [2]$, $\mathbf{C} = [0]$, $\mathbf{R}_0 = [1]$, and $\rho = 1$,
the true unique minimizer of $\mathcal{L}_1(\mathbf{H})$ is $\mathbf{H}^\star = [1/9]$ (with
objective $4/9$), whereas the source paper's stationarity equation
$-2(\mathbf{Y} - \mathbf{H}\mathbf{A}) + \mathbf{C}^{\mathrm{H}} + \mathbf{C} -
2(\mathbf{H} - \mathbf{R}_0) = \mathbf{0}$ has root $\mathbf{H}_{\mathrm{src}} = [-1]$ (with
objective $6 > 4/9$) and evaluates to $[20/9] \neq \mathbf{0}$ at $\mathbf{H}^\star$. -/
theorem erratum_admm_h_gradient_counterexample :
    let Y : Matrix (Fin 1) (Fin 1) ℂ := 0
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 2
    let C : Matrix (Fin 1) (Fin 1) ℂ := 0
    let R₀ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let HStar : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (1 / 9 : ℂ)
    let HSrc : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (-1 : ℂ)
    admmHObjective Y A C R₀ 1 HStar = 4 / 9 ∧
      admmHObjective Y A C R₀ 1 HSrc = 6 ∧
      (∀ H' : Matrix (Fin 1) (Fin 1) ℂ,
        admmHObjective Y A C R₀ 1 HStar ≤ admmHObjective Y A C R₀ 1 H') ∧
      (-2 : ℂ) • (Y - HSrc * A) + Cᴴ + C - (2 : ℂ) • (HSrc - R₀) = 0 ∧
      (-2 : ℂ) • (Y - HStar * A) + Cᴴ + C - (2 : ℂ) • (HStar - R₀) ≠ 0 := by
  intro Y A C R₀ HStar HSrc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [admmHObjective_def, frobeniusNormSq_def, hermitianInner_def, hermitianSymProd_def,
      Matrix.mul_apply, Y, A, C, R₀, HStar]
    norm_num
  · simp [admmHObjective_def, frobeniusNormSq_def, hermitianInner_def, hermitianSymProd_def,
      Matrix.mul_apply, Y, A, C, R₀, HSrc]
    norm_num
  · intro H'
    refine admmHObjective_le_of_normal_eq Y A C R₀ (by norm_num) HStar ?_ H'
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Y, A, C, R₀, HStar]
    norm_num
  · ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Y, A, C, R₀, HSrc]
    norm_num
  · intro hzero
    have h00 := congr_fun (congr_fun hzero 0) 0
    simp [Matrix.mul_apply, Y, A, C, R₀, HStar] at h00
    norm_num at h00

/-- **Erratum 5 counterexample (`manuscript.tex:286–289, 304`)**: for $M = 2$,
$N = L_t = L_p = K = T = 1$, unit training symbols $q \equiv 1$, zero delay $\kappa \equiv 0$,
$\mathbf{A} = \mathbf{\Phi}\mathbf{E} = [1, 1]^{\mathrm{T}}$, and
$\mathbf{Y} = [1, 0]^{\mathrm{T}}$, the unique Moore–Penrose pseudoinverse is
$\mathbf{A}^\dagger = [1/2, 1/2]$, so
$\mathcal{P}(\mathbf{Y}\mathbf{A}^\dagger) = \mathrm{diag}(1/2, 0)$ yields objective $1/4$,
whereas the block-diagonal matrix $\mathbf{H}_{\mathrm{opt}} = \mathrm{diag}(1, 0)$ achieves
objective $0 < 1/4$. -/
theorem erratum_op2_proj_pinv_suboptimal :
    let q : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ _ ↦ 1
    let κ : Fin 2 → Fin 1 → Fin 1 → Fin 1 → Fin 1 := fun _ _ _ _ ↦ 0
    let A : Matrix (Fin 2 × Fin 1 × Fin 1) (Fin 1) ℂ :=
      phiMatrix 2 1 q * delayMatrix 1 (delayIndicator κ)
    let B : Matrix (Fin 1) (Fin 2 × Fin 1 × Fin 1) ℂ := Matrix.of fun _ _ ↦ (1 / 2 : ℂ)
    let Y : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun m _ ↦ if m = 0 then 1 else 0
    let hOpt : Fin 2 → Fin 1 → Fin 1 → ℂ := fun m _ _ ↦ if m = 0 then 1 else 0
    IsMoorePenrose A B ∧
      frobeniusNormSq (Y - blockDiagProj (Y * B) * A) = 1 / 4 ∧
      frobeniusNormSq (Y - channelMatrix hOpt * A) = 0 := by
  intro q κ A B Y hOpt
  have hA : A = Matrix.of fun _ _ ↦ (1 : ℂ) := by
    ext ⟨m, n, ℓ⟩ t
    fin_cases m <;> fin_cases n <;> fin_cases ℓ <;> fin_cases t <;>
      (simp only [A, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.isValue,
        phiMatrix_apply, delayMatrix_apply, delayIndicator_apply, q, κ, Matrix.of_apply];
        norm_num)
  rw [hA]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · ext ⟨m, n, ℓ⟩ t
    fin_cases n; fin_cases ℓ; fin_cases t
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      B, Matrix.of_apply]
    norm_num
  · ext t ⟨m, n, ℓ⟩
    fin_cases t; fin_cases n; fin_cases ℓ
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      B, Matrix.of_apply]
    norm_num
  · ext ⟨m, n, ℓ⟩ ⟨m', n', ℓ'⟩
    fin_cases n; fin_cases ℓ; fin_cases n'; fin_cases ℓ'
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_one, B,
      Matrix.of_apply]
    norm_num
  · ext t t'
    fin_cases t; fin_cases t'
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_two, B, Matrix.of_apply]
    norm_num
  · simp only [frobeniusNormSq_def, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, blockDiagProj_apply, Y, B, Matrix.of_apply]
    norm_num
  · simp only [frobeniusNormSq_def, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, channelMatrix_apply, hOpt, Y, Matrix.of_apply]
    norm_num

end Papers.arxiv_2310_14745
