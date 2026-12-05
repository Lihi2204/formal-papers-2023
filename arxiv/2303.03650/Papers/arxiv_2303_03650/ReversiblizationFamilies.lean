module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Geoffrey Wolfer,
   "Systematic Approaches to Generate Reversiblizations of Markov Chains", arXiv:2303.03650
   (arXiv:2303.03650v4), https://arxiv.org/abs/2303.03650,
   DOI: https://doi.org/10.1109/tit.2023.3304685. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/
public import Papers.arxiv_2303_03650.BinaryMeans
public import Papers.arxiv_2303_03650.GeneratorDivergence

/-!
# Families of Markov Chain Reversiblizations via Generalized Means and Balancing Functions
Constructs the families of finite-state continuous-time Markov generator reversiblizations studied
in `arXiv:2303.03650v4`, unifying power-mean projections, Kolmogorov–Nagumo–de Finetti
quasi-arithmetic means, locally-balanced scaling operators, Stolarsky–Cauchy and generalized
logarithmic means, dual-mean generalized Barker proposals, and zero-diagonal convex $*$-conjugate
difference operators:
1. **Power-mean reversiblizations** `powerMeanRev π p L` ($p \in [-\infty, +\infty]$),
   recovering Metropolis–Hastings ($p = \bot$), Barker/harmonic ($p = -1$), geometric ($p = 0$),
   Lorentz ($p = 1/3$), additive ($p = 1$), and $M_2$ ($p = \top$) reversiblizations, together with
   $\pi$-reversibility, $\pi$-dual invariance, reversible fixed-point characterization,
   $\pi$-stationary $\ell^2(\pi)$-adjoint formulas, limits as $p \to 0$ and $p \to \pm\infty$, and
   monotonicity/equality characterizations in $p$.
2. **Quasi-arithmetic and locally-balanced reversiblizations** `quasiArithRev` and
   `balancingRev` ($F_g$), bridging power and geometric reversiblizations to quasi-arithmetic
   means on positive off-diagonal generators and realizing `powerMeanRev` inside the
   locally-balanced framework via `powerBalancingFun`.
3. **Cauchy–Stolarsky and generalized logarithmic mean reversiblizations** `cauchyMeanRev`
   ($C_{p, q}$) and `logMeanRev` ($C_{p, \ln}$), their $\pi$-reversibility, difference-ratio
   formulas, integer geometric-sum expansion for $C_{n, 1}$, right-hand convergence
   $C_{p, q} \to C_{p, \ln}$ as $q \to 0^+$, and off-diagonal
   arithmetic–logarithmic–Lorentz–geometric inequalities.
4. **Dual-mean reversiblizations and generalized Barker proposals** `dualMeanRev`
   ($D_{\mathcal{M}}$), with specializations `dualPowerMeanRev`, `dualStolarskyRev`,
   and `dualLogMeanRev`, recovering `powerMeanRev π (-p)` and the Barker proposal
   at $p = 1$.
5. **Zero-diagonal balancing operators $\mathcal{F}_g$ and convex $*$-conjugate difference
   reversiblizations** `zeroDiagBalancingRev`, symmetrized $*$-conjugate balancing functions,
   and the total variation (`tvRev`), squared Hellinger (`hellingerDiffRev`),
   Jensen–Shannon (`jensenShannonDiffRev`), Vincze–Le Cam (`vinczeLeCamDiffRev`), and
   Jeffreys (`jeffreysDiffRev`) difference reversiblizations, including the exact matrix
   decomposition $P_\infty - P_{-\infty} = \mathrm{TV}$.
## Main declarations
* `isBalancingFunction_symmStarConjugate`, `symmStarConjugate_ite_apply_one`.
* `powerMeanRev`, `isReversibleGenerator_powerMeanRev`,
  `isPosReversibleGenerator_powerMeanRev`, `powerMeanRev_piDual`,
  `powerMeanRev_eq_self_of_reversible`, `powerMeanRev_one_eq`,
  `tendsto_powerMeanRev_zero`, `tendsto_powerMeanRev_atTop`,
  `tendsto_powerMeanRev_atBot`, `tendsto_powerMeanRev_zero_matrix`,
  `tendsto_powerMeanRev_atTop_matrix`, `tendsto_powerMeanRev_atBot_matrix`.
* `quasiArithRev`, `powerMeanRev_coe_eq_quasiArithRev`,
  `powerMeanRev_zero_eq_quasiArithRev`, `balancingRev`,
  `balancingRev_of_ne_eq_ite`, `isReversibleGenerator_balancingRev`,
  `balancingRev_eq_self_of_reversible`, `balancingRev_powerBalancingFun`.
* `cauchyMeanRev`, `isReversibleGenerator_cauchyMeanRev`,
  `cauchyMeanRev_of_ne_eq_stolarsky`, `cauchyMeanRev_of_ne_of_rate_ne`,
  `cauchyMeanRev_two_one_eq`, `cauchyMeanRev_nat_one_of_ne`,
  `logMeanRev`, `isReversibleGenerator_logMeanRev`,
  `logMeanRev_of_ne_eq_genLogarithmicMean`, `logMeanRev_of_ne_of_pos_ne`,
  `logMeanRev_one_of_ne`, `hasPosOffDiag_logMeanRev`,
  `tendsto_cauchyMeanRev_zero_right`.
* `dualMeanRev`, `isReversibleGenerator_dualMeanRev`,
  `dualMeanRev_of_ne_eq_dualBinaryMean`, `dualPowerMeanRev`,
  `dualPowerMeanRev_eq_powerMeanRev_neg`, `dualPowerMeanRev_one_eq_barker`,
  `dualStolarskyRev`, `isReversibleGenerator_dualStolarskyRev`,
  `dualLogMeanRev`, `isReversibleGenerator_dualLogMeanRev`.
* `zeroDiagBalancingRev`, `isReversibleGenerator_zeroDiagBalancingRev`,
  `zeroDiagBalancingRev_eq_zero_of_reversible`, `tvRev`, `tvRev_of_ne`,
  `powerMeanRev_top_sub_bot_eq_tvRev`, `powerMeanRev_top_eq_bot_add_tvRev`,
  `hellingerDiffRev`, `hellingerDiffRev_of_ne`,
  `jensenShannonDiffRev`, `jensenShannonDiffRev_of_ne_of_pos`,
  `vinczeLeCamDiffRev`, `vinczeLeCamDiffRev_of_ne`,
  `jeffreysDiffRev`, `jeffreysDiffRev_of_ne_of_pos`.
## Source correspondence
Corresponds to `paper.tex` (`arXiv:2303.03650v4`):
* Section 2 (`\label{def:Pp}`, lines 231–248): `powerMeanRev`, $\pi$-reversibility,
  specializations at $p \in \{\bot, -1, 0, 1, \top\}$, $\ell^2(\pi)$-adjoint form under
  $\pi L = 0$, and limits as $p \to 0, \pm\infty$.
* Section 4 introduction (`\label{sec:gmean}`, `\label{eq:Fg}`, lines 1417–1456):
  `quasiArithRev`, `balancingRev`, `isReversibleGenerator_balancingRev`,
  `balancingRev_powerBalancingFun`.
* Section 4.1 (`\label{subsec:cauchy}`, `\label{thm:cauchymean}`, `\label{def:cauchym}`,
  `\label{thm:logmean}`, `\label{def:logm}`, `\label{rk:logcauchymean}`,
  `\label{subsubsec:stolarsky}`, `\label{subsubsec:log}`, lines 1457–1570):
  `cauchyMeanRev`, `logMeanRev`, Stolarsky and logarithmic closed forms, and
  `tendsto_cauchyMeanRev_zero_right`.
* Section 4.2 (`\label{subsec:dual}`, `\label{thm:dualrev}`, `\label{def:dualm}`, lines 1609–1670):
  `dualMeanRev`, `dualPowerMeanRev`, `dualStolarskyRev`,
  `dualLogMeanRev`.
* Section 4.3 (`\label{sec:third}`, `\label{eq:Fcalg}`, `\label{eq:maxminTV}`, lines 1671–1722):
  `isBalancingFunction_symmStarConjugate`, `zeroDiagBalancingRev`, `tvRev`,
  `powerMeanRev_top_sub_bot_eq_tvRev`, `hellingerDiffRev`,
  `jensenShannonDiffRev`, `vinczeLeCamDiffRev`, `jeffreysDiffRev`.
## Formalization notes
None.
-/
@[expose] public section
open Filter Set
open scoped BigOperators Matrix Topology
/-! ### 1. Symmetrized $*$-Conjugate Balancing Kernels on `[0, ∞)` -/
namespace Papers.arxiv_2303_03650
section RealBlock1
open Real
/-- Extending `symmStarConjugate f` by a nonnegative constant `c₀` on `(-∞, 0]` yields a
valid balancing function whenever `f` is nonnegative on `(0, ∞)`. -/
theorem isBalancingFunction_symmStarConjugate {f : ℝ → ℝ} (hf : ∀ t > 0, 0 ≤ f t) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) :
    IsBalancingFunction (fun t ↦ if 0 < t then symmStarConjugate f t else c₀) := by
  refine ⟨fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · split_ifs with hpos
    · rw [symmStarConjugate_def]
      exact div_nonneg (add_nonneg (hf t hpos) (starConjugate_nonneg hf hpos.le)) zero_le_two
    · exact hc₀
  · simp only [ht, one_div_pos.mpr ht, ↓reduceIte]
    exact symmStarConjugate_func_eq f ht
/-- If `f 1 = 0`, the boundary-extended symmetrized $*$-conjugate vanishes at `1`. -/
theorem symmStarConjugate_ite_apply_one {f : ℝ → ℝ} (hf1 : f 1 = 0) (c₀ : ℝ) :
    (if (0 : ℝ) < 1 then symmStarConjugate f 1 else c₀) = 0 := by
  simp [zero_lt_one, symmStarConjugate_one hf1]
end RealBlock1
section MatrixBlock2
open Matrix ProbabilityTheory
/-! ### 2. Unifying Private Helpers for Conservative Rate Kernels -/
section Helpers
variable {X : Type*} [Fintype X]
private lemma jumpRateMatrix_congr_offDiag {q₁ q₂ : X → X → ℝ}
    (hoff : ∀ ⦃x y : X⦄, x ≠ y → q₁ x y = q₂ x y) :
    ProbabilityTheory.jumpRateMatrix q₁ = ProbabilityTheory.jumpRateMatrix q₂ :=
  eq_of_offDiag_eq_of_row_sum_eq
    (fun x ↦ by
      rw [ProbabilityTheory.sum_jumpRateMatrix_row, ProbabilityTheory.sum_jumpRateMatrix_row])
    (fun _ _ hxy ↦ by
      rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hxy,
        ProbabilityTheory.jumpRateMatrix_of_ne _ hxy, hoff hxy])
private lemma isMarkovGenerator_jumpRateMatrix_of_nonneg {q : X → X → ℝ}
    (hq : ∀ ⦃x y : X⦄, x ≠ y → 0 ≤ q x y) :
    (ProbabilityTheory.jumpRateMatrix q).IsMarkovGenerator :=
  (isMarkovGenerator_jumpRateMatrix_iff q).mpr (ProbabilityTheory.hasNonnegOffDiag_iff.mpr hq)
private lemma isReversibleGenerator_jumpRateMatrix_of_symm_homog {K : ℝ → ℝ → ℝ}
    (hnn : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → 0 ≤ K a b)
    (hcomm : ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → K a b = K b a)
    (hhom : ∀ ⦃c a b : ℝ⦄, 0 ≤ c → 0 ≤ a → 0 ≤ b → K (c * a) (c * b) = c * K a b)
    {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (ProbabilityTheory.jumpRateMatrix
      (fun x y ↦ K (L x y) (piDual π L x y))) := by
  have hLπ : (piDual π L).IsMarkovGenerator := (isMarkovGenerator_piDual hπ hL)
  refine ⟨isMarkovGenerator_jumpRateMatrix_of_nonneg
    (fun x y hxy ↦ hnn (hL.offDiag hxy) (hLπ.offDiag hxy)), fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hxy,
      ProbabilityTheory.jumpRateMatrix_of_ne _ (Ne.symm hxy),
      ← hhom (hπ x).le (hL.offDiag hxy) (hLπ.offDiag hxy),
      ← hhom (hπ y).le (hL.offDiag (Ne.symm hxy)) (hLπ.offDiag (Ne.symm hxy)),
      mul_piDual_of_ne (hπ x).ne' hxy, mul_piDual_of_ne (hπ y).ne' (Ne.symm hxy),
      hcomm (mul_nonneg (hπ x).le (hL.offDiag hxy))
        (mul_nonneg (hπ y).le (hL.offDiag (Ne.symm hxy)))]
private lemma tendsto_jumpRateMatrix_apply_of_offDiag {α : Type*} {l : Filter α}
    {q : α → X → X → ℝ} {q₀ : X → X → ℝ}
    (hoff : ∀ ⦃x y : X⦄, x ≠ y → Tendsto (fun r ↦ q r x y) l (𝓝 (q₀ x y))) (x y : X) :
    Tendsto (fun r ↦ ProbabilityTheory.jumpRateMatrix (q r) x y) l
      (𝓝 (ProbabilityTheory.jumpRateMatrix q₀ x y)) := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp_rw [ProbabilityTheory.jumpRateMatrix_diag]
    exact (tendsto_finsetSum _ fun z hz ↦ hoff (Finset.ne_of_mem_erase hz).symm).neg
  · simp_rw [ProbabilityTheory.jumpRateMatrix_of_ne _ hxy]
    exact hoff hxy
private lemma tendsto_jumpRateMatrix_of_offDiag {α : Type*} {l : Filter α}
    {q : α → X → X → ℝ} {q₀ : X → X → ℝ}
    (hoff : ∀ ⦃x y : X⦄, x ≠ y → Tendsto (fun r ↦ q r x y) l (𝓝 (q₀ x y))) :
    Tendsto (fun r ↦ ProbabilityTheory.jumpRateMatrix (q r)) l
      (𝓝 (ProbabilityTheory.jumpRateMatrix q₀)) :=
  tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦
    tendsto_jumpRateMatrix_apply_of_offDiag hoff x y
end Helpers
/-! ### 3. Power-Mean Reversiblizations `powerMeanRev` -/
section PowerMeanRev
variable {X : Type*} [Fintype X]
/-- Power-mean reversiblization $P_p$ of order `p : EReal` with respect to weights `π`, with
off-diagonal jump rates `binPowerMean p (L x y) (piDual π L x y)` and zero row sums. -/
noncomputable def powerMeanRev (π : X → ℝ) (p : EReal) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  ProbabilityTheory.jumpRateMatrix (fun x y ↦ binPowerMean p (L x y) (piDual π L x y))
/-- Definitional expansion of `powerMeanRev`. -/
theorem powerMeanRev_def (π : X → ℝ) (p : EReal) (L : Matrix X X ℝ) :
    powerMeanRev π p L = ProbabilityTheory.jumpRateMatrix
      (fun x y ↦ binPowerMean p (L x y) (piDual π L x y)) := rfl
/-- Off-diagonal evaluation of `powerMeanRev`. -/
@[simp, grind =] theorem powerMeanRev_of_ne (π : X → ℝ) (p : EReal) (L : Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) :
    powerMeanRev π p L x y = binPowerMean p (L x y) (piDual π L x y) :=
  ProbabilityTheory.jumpRateMatrix_of_ne _ hxy
/-- Diagonal entry of `powerMeanRev`. -/
theorem powerMeanRev_diag [DecidableEq X] (π : X → ℝ) (p : EReal) (L : Matrix X X ℝ) (x : X) :
    powerMeanRev π p L x x =
      -∑ z ∈ Finset.univ.erase x, binPowerMean p (L x z) (piDual π L x z) :=
  ProbabilityTheory.jumpRateMatrix_diag _ x
/-- Every row of `(powerMeanRev π p L)` sums to `0`. -/
theorem sum_powerMeanRev_row (π : X → ℝ) (p : EReal) (L : Matrix X X ℝ) (x : X) :
    ∑ y, powerMeanRev π p L x y = 0 := ProbabilityTheory.sum_jumpRateMatrix_row _ x
/-- `(powerMeanRev π p L)` is always a Markov generator. -/
theorem isMarkovGenerator_powerMeanRev (π : X → ℝ) (p : EReal) (L : Matrix X X ℝ) :
    (powerMeanRev π p L).IsMarkovGenerator :=
  isMarkovGenerator_jumpRateMatrix_of_nonneg fun _ _ _ ↦ binPowerMean_nonneg p _ _
/-- For strictly positive weights `π` and any Markov generator `L`, `(powerMeanRev π p L)` is a
`π`-reversible Markov generator for every `p : EReal`. -/
theorem isReversibleGenerator_powerMeanRev {π : X → ℝ} (hπ : ∀ x, 0 < π x) (p : EReal)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (powerMeanRev π p L) :=
  isReversibleGenerator_jumpRateMatrix_of_symm_homog
    (fun _ _ _ _ ↦ binPowerMean_nonneg p _ _)
    (fun a b _ _ ↦ binPowerMean_comm p a b)
    (fun _ _ _ hc ha hb ↦ binPowerMean_mul_left p hc ha hb) hπ hL
/-- For strictly positive weights `π`, `powerMeanRev` preserves `HasPosOffDiag`. -/
theorem hasPosOffDiag_powerMeanRev {π : X → ℝ} (hπ : ∀ x, 0 < π x) (p : EReal)
    {L : Matrix X X ℝ} (hL : HasPosOffDiag L) :
    HasPosOffDiag (powerMeanRev π p L) :=
  hasPosOffDiag_jumpRateMatrix_iff.mpr fun _ _ hxy ↦
    binPowerMean_pos p (hL hxy) ((hL.piDual hπ) hxy)
/-- For strictly positive weights `π` and a positive off-diagonal Markov generator `L`,
`(powerMeanRev π p L)` is a positive off-diagonal `π`-reversible generator. -/
theorem isPosReversibleGenerator_powerMeanRev {π : X → ℝ} (hπ : ∀ x, 0 < π x) (p : EReal)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) :
    IsPosReversibleGenerator π (powerMeanRev π p L) :=
  ⟨isReversibleGenerator_powerMeanRev hπ p hL, hasPosOffDiag_powerMeanRev hπ p hpos⟩
/-- Invariance of `powerMeanRev` under replacing `L` by its `π`-dual `(piDual π L)`. -/
theorem powerMeanRev_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (p : EReal)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    powerMeanRev π p (piDual π L) = powerMeanRev π p L := by
  refine jumpRateMatrix_congr_offDiag fun x y _ ↦ ?_
  rw [piDual_piDual (fun z ↦ (hπ z).ne') hL.row_sum, binPowerMean_comm]
/-- Every `π`-reversible Markov generator is a fixed point of `powerMeanRev` when `π > 0`. -/
theorem powerMeanRev_eq_self_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (p : EReal)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) : powerMeanRev π p L = L := by
  refine eq_of_offDiag_eq_of_row_sum_eq
    (fun x ↦ by rw [sum_powerMeanRev_row, hL.isMarkovGenerator.row_sum]) (fun x y hxy ↦ ?_)
  rw [powerMeanRev_of_ne _ _ _ hxy, hL.piDual_eq hπ,
    binPowerMean_self p (hL.isMarkovGenerator.offDiag hxy)]
/-- Nonnegative scalar homogeneity of `powerMeanRev`. -/
theorem powerMeanRev_smul (π : X → ℝ) (p : EReal) {c : ℝ} (hc : 0 ≤ c) (L : Matrix X X ℝ) :
    powerMeanRev π p (c • L) = c • powerMeanRev π p L := by
  refine eq_of_offDiag_eq_of_row_sum_eq
    (fun x ↦ by
      simp only [sum_powerMeanRev_row, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_zero])
    (fun x y hxy ↦ ?_)
  change powerMeanRev π p (c • L) x y = c * powerMeanRev π p L x y
  rw [powerMeanRev_of_ne _ _ _ hxy, powerMeanRev_of_ne _ _ _ hxy, piDual_smul,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  rcases eq_or_lt_of_le hc with rfl | hcp
  · simp
  · by_cases hab : 0 ≤ L x y ∧ 0 ≤ piDual π L x y
    · exact binPowerMean_mul_left p hc hab.1 hab.2
    · have hab' : ¬(0 ≤ c * L x y ∧ 0 ≤ c * piDual π L x y) := fun h ↦
        hab ⟨nonneg_of_mul_nonneg_right h.1 hcp, nonneg_of_mul_nonneg_right h.2 hcp⟩
      simp [binPowerMean_def, hab, hab']
/-- The power-mean reversiblization of the zero matrix is `0`. -/
@[simp, grind =] theorem powerMeanRev_zero_matrix (π : X → ℝ) (p : EReal) :
    powerMeanRev π p (0 : Matrix X X ℝ) = 0 := by
  simpa using powerMeanRev_smul π p le_rfl (0 : Matrix X X ℝ)
/-- Off-diagonally, `powerMeanRev` evaluates `binPowerMean` on `L` and the
`ℓ²(π)`-adjoint `ProbabilityTheory.weightedAdjoint π L`. -/
theorem powerMeanRev_of_ne_eq_weightedAdjoint (π : X → ℝ) (p : EReal) (L : Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) :
    powerMeanRev π p L x y =
      binPowerMean p (L x y) (ProbabilityTheory.weightedAdjoint π L x y) := by
  rw [powerMeanRev_of_ne _ _ _ hxy, piDual_of_ne _ _ hxy, ProbabilityTheory.weightedAdjoint_apply]
/-- When `L` is `π`-stationary (`π ᵥ* L = 0`) and `π > 0`, `powerMeanRev` is invariant under
replacing `L` by its `ℓ²(π)`-adjoint `ProbabilityTheory.weightedAdjoint π L`. -/
theorem powerMeanRev_weightedAdjoint_of_stationary {π : X → ℝ} (hπ : ∀ x, 0 < π x) (p : EReal)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hstat : π ᵥ* L = 0) :
    powerMeanRev π p (ProbabilityTheory.weightedAdjoint π L) = powerMeanRev π p L := by
  rw [← piDual_eq_weightedAdjoint_of_stationary (fun x ↦ (hπ x).ne') hstat,
    powerMeanRev_piDual hπ p hL]
/-- Off-diagonal formula for the classical Metropolis–Hastings reversiblization `P_⊥`. -/
theorem powerMeanRev_bot_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π ⊥ L x y = min (L x y) (piDual π L x y) := by
  rw [powerMeanRev_of_ne _ _ _ hxy,
    binPowerMean_bot (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)]
/-- Off-diagonal formula for the maximum ($M_2$) reversiblization `P_⊤`. -/
theorem powerMeanRev_top_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π ⊤ L x y = max (L x y) (piDual π L x y) := by
  rw [powerMeanRev_of_ne _ _ _ hxy,
    binPowerMean_top (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)]
/-- Off-diagonal formula for the geometric-mean reversiblization `P_0`. -/
theorem powerMeanRev_zero_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π 0 L x y = √(L x y * piDual π L x y) := by
  rw [powerMeanRev_of_ne _ _ _ hxy,
    binPowerMean_zero (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)]
/-- Off-diagonal formula for the additive reversiblization `P_1`. -/
theorem powerMeanRev_one_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π 1 L x y = (L x y + piDual π L x y) / 2 := by
  rw [powerMeanRev_of_ne _ _ _ hxy,
    binPowerMean_one (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)]
/-- Exact matrix identity `(powerMeanRev π 1 L) = (1 / 2) • (L + piDual π L)`. -/
theorem powerMeanRev_one_eq {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) : powerMeanRev π 1 L = (1 / 2 : ℝ) • (L + piDual π L) := by
  refine eq_of_offDiag_eq_of_row_sum_eq
    (fun x ↦ by
      simp only [sum_powerMeanRev_row, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib, hL.row_sum, sum_piDual_row, add_zero, mul_zero])
    (fun x y hxy ↦ by
      rw [powerMeanRev_one_of_ne hπ hL hxy]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring)
/-- When `L` is `π`-stationary (`π ᵥ* L = 0`) and `π > 0`, `(powerMeanRev π 1 L)` equals
`(1 / 2) • (L + ProbabilityTheory.weightedAdjoint π L)`. -/
theorem powerMeanRev_one_eq_weightedAdjoint_of_stationary {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hstat : π ᵥ* L = 0) :
    powerMeanRev π 1 L = (1 / 2 : ℝ) • (L + ProbabilityTheory.weightedAdjoint π L) := by
  rw [powerMeanRev_one_eq hπ hL, piDual_eq_weightedAdjoint_of_stationary (fun x ↦ (hπ x).ne') hstat]
/-- Off-diagonal formula for the Barker / harmonic-mean reversiblization `P_{-1}` when
`0 < L x y + piDual π L x y`. -/
theorem powerMeanRev_neg_one_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) (hab : 0 < L x y + piDual π L x y) :
    powerMeanRev π (-1) L x y = 2 * L x y * piDual π L x y / (L x y + piDual π L x y) := by
  rw [powerMeanRev_of_ne _ _ _ hxy,
    binPowerMean_coe_neg_one (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy) hab]
/-- Off-diagonal piecewise formula for the Barker / harmonic-mean reversiblization `P_{-1}`. -/
theorem powerMeanRev_neg_one_of_ne_eq_ite {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π (-1) L x y =
      if 0 < L x y + piDual π L x y then 2 * L x y * piDual π L x y / (L x y + piDual π L x y)
      else 0 := by
  rw [powerMeanRev_of_ne _ _ _ hxy,
    binPowerMean_coe_neg_one_eq_ite (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)]
/-- Off-diagonal formula for `P_{-1}` on positive off-diagonal matrices. -/
theorem powerMeanRev_neg_one_of_pos_offDiag {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π (-1) L x y = 2 * L x y * piDual π L x y / (L x y + piDual π L x y) := by
  rw [powerMeanRev_of_ne _ _ _ hxy, binPowerMean_coe_neg_one (hpos hxy).le
    ((hpos.piDual hπ) hxy).le (add_pos (hpos hxy) ((hpos.piDual hπ) hxy))]
/-- Off-diagonal formula for `P_r` when `0 < r`. -/
theorem powerMeanRev_coe_of_pos_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {r : ℝ} (hr : 0 < r)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π (r : EReal) L x y = ((L x y ^ r + piDual π L x y ^ r) / 2) ^ (1 / r) := by
  rw [powerMeanRev_of_ne _ _ _ hxy,
    binPowerMean_coe_of_pos hr (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)]
/-- Off-diagonal formula for `P_r` when `r < 0` and `L` has positive off-diagonal entries. -/
theorem powerMeanRev_coe_of_neg_of_pos_offDiag {π : X → ℝ} (hπ : ∀ x, 0 < π x) {r : ℝ}
    (hr : r < 0) {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π (r : EReal) L x y = ((L x y ^ r + piDual π L x y ^ r) / 2) ^ (1 / r) := by
  rw [powerMeanRev_of_ne _ _ _ hxy,
    binPowerMean_coe_of_neg_of_pos hr (hpos hxy) ((hpos.piDual hπ) hxy)]
/-- Off-diagonal formula for `P_r` when `r ≠ 0` and `L` has positive off-diagonal entries. -/
theorem powerMeanRev_coe_of_ne_zero_of_pos_offDiag {π : X → ℝ} (hπ : ∀ x, 0 < π x) {r : ℝ}
    (hr : r ≠ 0) {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π (r : EReal) L x y = ((L x y ^ r + piDual π L x y ^ r) / 2) ^ (1 / r) := by
  rw [powerMeanRev_of_ne _ _ _ hxy,
    binPowerMean_coe_of_ne_zero hr (hpos hxy) ((hpos.piDual hπ) hxy)]
/-- Off-diagonal `ℓ²(π)`-adjoint formula for `P_r` when `r ≠ 0` and `(HasPosOffDiag L)`. -/
theorem powerMeanRev_coe_of_ne_zero_eq_weightedAdjoint {π : X → ℝ} (hπ : ∀ x, 0 < π x) {r : ℝ}
    (hr : r ≠ 0) {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π (r : EReal) L x y =
      ((L x y ^ r + (ProbabilityTheory.weightedAdjoint π L x y) ^ r) / 2) ^ (1 / r) := by
  rw [powerMeanRev_coe_of_ne_zero_of_pos_offDiag hπ hr hpos hxy, piDual_of_ne _ _ hxy,
    ProbabilityTheory.weightedAdjoint_apply]
/-- Entrywise limit `lim_{r → 0} P_r(x, y) = P_0(x, y)` for any Markov generator `L` and `π > 0`. -/
theorem tendsto_powerMeanRev_zero {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (x y : X) :
    Tendsto (fun r : ℝ ↦ powerMeanRev π (r : EReal) L x y) (𝓝 0) (𝓝 (powerMeanRev π 0 L x y)) :=
  tendsto_jumpRateMatrix_apply_of_offDiag (fun _ _ hxy ↦
    tendsto_binPowerMean_nhds_zero (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag
      hxy)) x y
/-- Matrix-level limit `lim_{r → 0} P_r = P_0` for any Markov generator `L` and `π > 0`. -/
theorem tendsto_powerMeanRev_zero_matrix {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    Tendsto (fun r : ℝ ↦ powerMeanRev π (r : EReal) L) (𝓝 0) (𝓝 (powerMeanRev π 0 L)) :=
  tendsto_jumpRateMatrix_of_offDiag fun _ _ hxy ↦
    tendsto_binPowerMean_nhds_zero (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)
/-- Entrywise upper limit `lim_{r → +∞} P_r(x, y) = P_⊤(x, y)` for any Markov generator `L` and
`π > 0`. -/
theorem tendsto_powerMeanRev_atTop {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (x y : X) :
    Tendsto (fun r : ℝ ↦ powerMeanRev π (r : EReal) L x y) atTop (𝓝 (powerMeanRev π ⊤ L x y)) :=
  tendsto_jumpRateMatrix_apply_of_offDiag (fun _ _ hxy ↦
    tendsto_binPowerMean_atTop (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)) x y
/-- Matrix-level upper limit `lim_{r → +∞} P_r = P_⊤` for any Markov generator `L` and `π > 0`. -/
theorem tendsto_powerMeanRev_atTop_matrix {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    Tendsto (fun r : ℝ ↦ powerMeanRev π (r : EReal) L) atTop (𝓝 (powerMeanRev π ⊤ L)) :=
  tendsto_jumpRateMatrix_of_offDiag fun _ _ hxy ↦
    tendsto_binPowerMean_atTop (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)
/-- Entrywise lower limit `lim_{r → -∞} P_r(x, y) = P_⊥(x, y)` for any Markov generator `L` and
`π > 0`. -/
theorem tendsto_powerMeanRev_atBot {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) (x y : X) :
    Tendsto (fun r : ℝ ↦ powerMeanRev π (r : EReal) L x y) atBot (𝓝 (powerMeanRev π ⊥ L x y)) :=
  tendsto_jumpRateMatrix_apply_of_offDiag (fun _ _ hxy ↦
    tendsto_binPowerMean_atBot (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)) x y
/-- Matrix-level lower limit `lim_{r → -∞} P_r = P_⊥` for any Markov generator `L` and `π > 0`. -/
theorem tendsto_powerMeanRev_atBot_matrix {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    Tendsto (fun r : ℝ ↦ powerMeanRev π (r : EReal) L) atBot (𝓝 (powerMeanRev π ⊥ L)) :=
  tendsto_jumpRateMatrix_of_offDiag fun _ _ hxy ↦
    tendsto_binPowerMean_atBot (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)
/-- Off-diagonal monotonicity `(powerMeanRev π p L) x y ≤ powerMeanRev π q L x y` for `p ≤ q`. -/
theorem powerMeanRev_mono_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {p q : EReal} (hpq : p ≤ q)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π p L x y ≤ powerMeanRev π q L x y := by
  rw [powerMeanRev_of_ne _ _ _ hxy, powerMeanRev_of_ne _ _ _ hxy]
  exact binPowerMean_mono (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy) hpq
/-- Equality characterization on positive off-diagonal generators: for `p < q`,
`(powerMeanRev π p L) = powerMeanRev π q L ↔ IsReversibleGenerator π L`. -/
theorem powerMeanRev_eq_iff_isReversibleGenerator_of_pos_offDiag {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {p q : EReal} (hpq : p < q) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    (hpos : HasPosOffDiag L) :
    powerMeanRev π p L = powerMeanRev π q L ↔ IsReversibleGenerator π L := by
  refine ⟨fun heq ↦ (piDual_eq_self_iff hπ hL).mp ?_,
    fun hrev ↦ by rw [powerMeanRev_eq_self_of_reversible hπ p hrev,
      powerMeanRev_eq_self_of_reversible hπ q hrev]⟩
  refine eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by rw [sum_piDual_row, hL.row_sum])
    (fun x y hxy ↦ ?_)
  have hxy_eq : powerMeanRev π p L x y = powerMeanRev π q L x y := congrFun (congrFun heq x) y
  rw [powerMeanRev_of_ne _ _ _ hxy, powerMeanRev_of_ne _ _ _ hxy] at hxy_eq
  exact ((binPowerMean_eq_iff_of_pos (hpos hxy) ((hpos.piDual hπ) hxy) hpq).mp hxy_eq).symm
/-- Equality characterization on general Markov generators when `0 < q`: for `p < q` and `0 < q`,
`(powerMeanRev π p L) = powerMeanRev π q L ↔ IsReversibleGenerator π L`. -/
theorem powerMeanRev_eq_iff_isReversibleGenerator_of_zero_lt_right {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {p q : EReal} (hpq : p < q) (hq0 : (0 : EReal) < q) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) :
    powerMeanRev π p L = powerMeanRev π q L ↔ IsReversibleGenerator π L := by
  refine ⟨fun heq ↦ (piDual_eq_self_iff hπ hL).mp ?_,
    fun hrev ↦ by rw [powerMeanRev_eq_self_of_reversible hπ p hrev,
      powerMeanRev_eq_self_of_reversible hπ q hrev]⟩
  refine eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by rw [sum_piDual_row, hL.row_sum])
    (fun x y hxy ↦ ?_)
  have hxy_eq : powerMeanRev π p L x y = powerMeanRev π q L x y := congrFun (congrFun heq x) y
  rw [powerMeanRev_of_ne _ _ _ hxy, powerMeanRev_of_ne _ _ _ hxy] at hxy_eq
  exact ((binPowerMean_eq_iff_of_zero_lt_right (hL.offDiag hxy)
    ((isMarkovGenerator_piDual hπ hL).offDiag hxy) hpq hq0).mp hxy_eq).symm
end PowerMeanRev
/-! ### 4. Quasi-Arithmetic and Locally-Balanced Reversiblizations -/
section QuasiArithAndBalancing
variable {X : Type*} [Fintype X]
/-- Kolmogorov–Nagumo–de Finetti quasi-arithmetic mean operator with off-diagonal jump rates
`quasiArithMean φ φInv (L x y) (piDual π L x y)` and zero row sums. -/
noncomputable def quasiArithRev (π : X → ℝ) (φ φInv : ℝ → ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  ProbabilityTheory.jumpRateMatrix (fun x y ↦ quasiArithMean φ φInv (L x y) (piDual π L x y))
/-- Definitional expansion of `quasiArithRev`. -/
theorem quasiArithRev_def (π : X → ℝ) (φ φInv : ℝ → ℝ) (L : Matrix X X ℝ) :
    quasiArithRev π φ φInv L = ProbabilityTheory.jumpRateMatrix
      (fun x y ↦ quasiArithMean φ φInv (L x y) (piDual π L x y)) := rfl
/-- Off-diagonal evaluation of `quasiArithRev`. -/
@[simp, grind =] theorem quasiArithRev_of_ne (π : X → ℝ) (φ φInv : ℝ → ℝ) (L : Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) :
    quasiArithRev π φ φInv L x y = quasiArithMean φ φInv (L x y) (piDual π L x y) :=
  ProbabilityTheory.jumpRateMatrix_of_ne _ hxy
/-- Diagonal entry of `quasiArithRev`. -/
theorem quasiArithRev_diag [DecidableEq X] (π : X → ℝ) (φ φInv : ℝ → ℝ) (L : Matrix X X ℝ)
    (x : X) :
    quasiArithRev π φ φInv L x x =
      -∑ z ∈ Finset.univ.erase x, quasiArithMean φ φInv (L x z) (piDual π L x z) :=
  ProbabilityTheory.jumpRateMatrix_diag _ x
/-- Every row of `(quasiArithRev π φ φInv L)` sums to `0`. -/
theorem sum_quasiArithRev_row (π : X → ℝ) (φ φInv : ℝ → ℝ) (L : Matrix X X ℝ) (x : X) :
    ∑ y, quasiArithRev π φ φInv L x y = 0 := ProbabilityTheory.sum_jumpRateMatrix_row _ x
/-- Invariance of `quasiArithRev` under replacing `L` by `(piDual π L)`. -/
theorem quasiArithRev_piDual {π : X → ℝ} (hπ : ∀ x, 0 < π x) (φ φInv : ℝ → ℝ)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    quasiArithRev π φ φInv (piDual π L) = quasiArithRev π φ φInv L := by
  refine jumpRateMatrix_congr_offDiag fun x y _ ↦ ?_
  rw [piDual_piDual (fun z ↦ (hπ z).ne') hL.row_sum, quasiArithMean_comm]
/-- If `φInv (φ t) = t` on `[0, ∞)`, every `π`-reversible Markov generator is fixed by
`quasiArithRev` when `π > 0`. -/
theorem quasiArithRev_eq_self_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) {φ φInv : ℝ → ℝ}
    (hinv : ∀ ⦃t : ℝ⦄, 0 ≤ t → φInv (φ t) = t) {L : Matrix X X ℝ}
    (hL : IsReversibleGenerator π L) : quasiArithRev π φ φInv L = L := by
  refine eq_of_offDiag_eq_of_row_sum_eq
    (fun x ↦ by rw [sum_quasiArithRev_row, hL.isMarkovGenerator.row_sum]) (fun x y hxy ↦ ?_)
  rw [quasiArithRev_of_ne _ _ _ _ hxy, hL.piDual_eq hπ,
    quasiArithMean_self φ φInv (hinv (hL.isMarkovGenerator.offDiag hxy))]
/-- For `r ≠ 0`, `π > 0`, and `(HasPosOffDiag L)`, `(powerMeanRev π (r : EReal) L)` coincides
with the
quasi-arithmetic mean operator for `φ(t) = t ^ r` and `φ⁻¹(u) = u ^ (1 / r)`. -/
theorem powerMeanRev_coe_eq_quasiArithRev {π : X → ℝ} (hπ : ∀ x, 0 < π x) {r : ℝ} (hr : r ≠ 0)
    {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) :
    powerMeanRev π (r : EReal) L = quasiArithRev π (fun t ↦ t ^ r) (fun u ↦ u ^ (1 / r)) L :=
  jumpRateMatrix_congr_offDiag fun _ _ hxy ↦
    binPowerMean_coe_eq_quasiArithMean hr (hpos hxy) ((hpos.piDual hπ) hxy)
/-- For `π > 0` and `(HasPosOffDiag L)`, `(powerMeanRev π 0 L)` coincides with
`(quasiArithRev π Real.log Real.exp L)`. -/
theorem powerMeanRev_zero_eq_quasiArithRev {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) :
    powerMeanRev π 0 L = quasiArithRev π Real.log Real.exp L :=
  jumpRateMatrix_congr_offDiag fun _ _ hxy ↦
    binPowerMean_zero_eq_quasiArithMean (hpos hxy) ((hpos.piDual hπ) hxy)
/-- Locally-balanced reversiblization $F_g$ generated by a function `g : ℝ → ℝ`, with off-diagonal
entries `balancedMean g (L x y) (piDual π L x y)` and zero row sums. -/
noncomputable def balancingRev (π : X → ℝ) (g : ℝ → ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  ProbabilityTheory.jumpRateMatrix (fun x y ↦ balancedMean g (L x y) (piDual π L x y))
/-- Definitional expansion of `balancingRev`. -/
theorem balancingRev_def (π : X → ℝ) (g : ℝ → ℝ) (L : Matrix X X ℝ) :
    balancingRev π g L = ProbabilityTheory.jumpRateMatrix
      (fun x y ↦ balancedMean g (L x y) (piDual π L x y)) := rfl
/-- Off-diagonal evaluation of `balancingRev`. -/
@[simp, grind =] theorem balancingRev_of_ne (π : X → ℝ) (g : ℝ → ℝ) (L : Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) :
    balancingRev π g L x y = balancedMean g (L x y) (piDual π L x y) :=
  ProbabilityTheory.jumpRateMatrix_of_ne _ hxy
/-- Diagonal entry of `balancingRev`. -/
theorem balancingRev_diag [DecidableEq X] (π : X → ℝ) (g : ℝ → ℝ) (L : Matrix X X ℝ) (x : X) :
    balancingRev π g L x x =
      -∑ z ∈ Finset.univ.erase x, balancedMean g (L x z) (piDual π L x z) :=
  ProbabilityTheory.jumpRateMatrix_diag _ x
/-- Every row of `(balancingRev π g L)` sums to `0`. -/
theorem sum_balancingRev_row (π : X → ℝ) (g : ℝ → ℝ) (L : Matrix X X ℝ) (x : X) :
    ∑ y, balancingRev π g L x y = 0 := ProbabilityTheory.sum_jumpRateMatrix_row _ x
/-- Explicit three-branch off-diagonal formula for `balancingRev` on Markov generators when
`π > 0`. -/
theorem balancingRev_of_ne_eq_ite {π : X → ℝ} (hπ : ∀ x, 0 < π x) (g : ℝ → ℝ)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    balancingRev π g L x y =
      if L x y = piDual π L x y then L x y
      else if L x y = 0 then g 0 * piDual π L x y
      else g (piDual π L x y / L x y) * L x y := by
  rw [balancingRev_of_ne _ _ _ hxy, balancedMean_def]
  simp [hL.offDiag hxy, (isMarkovGenerator_piDual hπ hL).offDiag hxy]
/-- When `g` is a balancing function, `(balancingRev π g L)` is a Markov generator. -/
theorem isMarkovGenerator_balancingRev (π : X → ℝ) {g : ℝ → ℝ} (hg : IsBalancingFunction g)
    (L : Matrix X X ℝ) : (balancingRev π g L).IsMarkovGenerator :=
  isMarkovGenerator_jumpRateMatrix_of_nonneg fun _ _ _ ↦ balancedMean_nonneg hg _ _
/-- Locally-balanced reversibility: for any balancing function `g`, strictly positive weights `π`,
and Markov generator `L`, `(balancingRev π g L)` is `π`-reversible. -/
theorem isReversibleGenerator_balancingRev {π : X → ℝ} {g : ℝ → ℝ}
    (hg : IsBalancingFunction g) (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) : IsReversibleGenerator π (balancingRev π g L) :=
  isReversibleGenerator_jumpRateMatrix_of_symm_homog
    (fun _ _ _ _ ↦ balancedMean_nonneg hg _ _)
    (fun a b _ _ ↦ balancedMean_comm hg a b)
    (fun _ _ _ hc _ _ ↦ balancedMean_mul_left g hc) hπ hL
/-- Invariance of `balancingRev` under `piDual` when `g` is a balancing function. -/
theorem balancingRev_piDual {π : X → ℝ} {g : ℝ → ℝ} (hg : IsBalancingFunction g)
    (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    balancingRev π g (piDual π L) = balancingRev π g L := by
  refine jumpRateMatrix_congr_offDiag fun x y _ ↦ ?_
  rw [piDual_piDual (fun z ↦ (hπ z).ne') hL.row_sum, balancedMean_comm hg]
/-- Every `π`-reversible Markov generator is fixed by `balancingRev` when `π > 0`. -/
theorem balancingRev_eq_self_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (g : ℝ → ℝ)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) : balancingRev π g L = L := by
  refine eq_of_offDiag_eq_of_row_sum_eq
    (fun x ↦ by rw [sum_balancingRev_row, hL.isMarkovGenerator.row_sum]) (fun x y hxy ↦ ?_)
  rw [balancingRev_of_ne _ _ _ hxy, hL.piDual_eq hπ,
    balancedMean_self g (hL.isMarkovGenerator.offDiag hxy)]
/-- Nonnegative scalar homogeneity of `balancingRev`. -/
theorem balancingRev_smul (π : X → ℝ) (g : ℝ → ℝ) {c : ℝ} (hc : 0 ≤ c) (L : Matrix X X ℝ) :
    balancingRev π g (c • L) = c • balancingRev π g L := by
  refine eq_of_offDiag_eq_of_row_sum_eq
    (fun x ↦ by
      simp only [sum_balancingRev_row, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_zero])
    (fun x y hxy ↦ ?_)
  change balancingRev π g (c • L) x y = c * balancingRev π g L x y
  rw [balancingRev_of_ne _ _ _ hxy, balancingRev_of_ne _ _ _ hxy, piDual_smul,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, balancedMean_mul_left g hc]
/-- Realization of finite-order power-mean reversiblizations `(powerMeanRev π (p : EReal) L)` as
`(balancingRev π (powerBalancingFun p) L)`. -/
theorem balancingRev_powerBalancingFun (π : X → ℝ) (p : ℝ) (L : Matrix X X ℝ) :
    balancingRev π (powerBalancingFun p) L = powerMeanRev π (p : EReal) L := by
  refine jumpRateMatrix_congr_offDiag fun x y _ ↦ ?_
  by_cases hab : 0 ≤ L x y ∧ 0 ≤ piDual π L x y
  · exact balancedMean_powerBalancingFun p hab.1 hab.2
  · simp [balancedMean_def, binPowerMean_def, hab]
end QuasiArithAndBalancing
/-! ### 5. Cauchy–Stolarsky and Logarithmic Mean Reversiblizations -/
section CauchyAndLogMeanRev
variable {X : Type*} [Fintype X]
/-- Homogeneous Cauchy–Stolarsky mean reversiblization $C_{p, q} = F_g$ with balancing function
`cauchyBalancingFun p q`. -/
noncomputable def cauchyMeanRev (π : X → ℝ) (p q : ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  balancingRev π (cauchyBalancingFun p q) L
/-- Definitional expansion of `cauchyMeanRev`. -/
theorem cauchyMeanRev_def (π : X → ℝ) (p q : ℝ) (L : Matrix X X ℝ) :
    cauchyMeanRev π p q L = balancingRev π (cauchyBalancingFun p q) L := rfl
/-- Off-diagonal evaluation of `cauchyMeanRev`. -/
@[simp, grind =] theorem cauchyMeanRev_of_ne (π : X → ℝ) (p q : ℝ) (L : Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) :
    cauchyMeanRev π p q L x y =
      balancedMean (cauchyBalancingFun p q) (L x y) (piDual π L x y) :=
  balancingRev_of_ne π _ L hxy
/-- Diagonal entry of `cauchyMeanRev`. -/
theorem cauchyMeanRev_diag [DecidableEq X] (π : X → ℝ) (p q : ℝ) (L : Matrix X X ℝ) (x : X) :
    cauchyMeanRev π p q L x x =
      -∑ z ∈ Finset.univ.erase x,
        balancedMean (cauchyBalancingFun p q) (L x z) (piDual π L x z) :=
  balancingRev_diag π _ L x
/-- Every row of `(cauchyMeanRev π p q L)` sums to `0`. -/
theorem sum_cauchyMeanRev_row (π : X → ℝ) (p q : ℝ) (L : Matrix X X ℝ) (x : X) :
    ∑ y, cauchyMeanRev π p q L x y = 0 := sum_balancingRev_row π _ L x
/-- Identification of `(cauchyMeanRev π p q L)` with `ProbabilityTheory.jumpRateMatrix` of
`stolarskyCauchyMean p q` when `0 < p`, `0 < q`, and `p ≠ q`. -/
theorem cauchyMeanRev_eq_jumpRateMatrix_stolarsky (π : X → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (L : Matrix X X ℝ) :
    cauchyMeanRev π p q L = ProbabilityTheory.jumpRateMatrix
      (fun x y ↦ stolarskyCauchyMean p q (L x y) (piDual π L x y)) := by
  refine jumpRateMatrix_congr_offDiag fun x y _ ↦ ?_
  by_cases hab : 0 ≤ L x y ∧ 0 ≤ piDual π L x y
  · exact balancedMean_cauchyBalancingFun hp hq hpq hab.1 hab.2
  · simp [balancedMean_def, stolarskyCauchyMean_def, hab]
/-- Off-diagonal evaluation of `cauchyMeanRev` as `stolarskyCauchyMean p q` when
`0 < p`, `0 < q`, and `p ≠ q`. -/
theorem cauchyMeanRev_of_ne_eq_stolarsky (π : X → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (L : Matrix X X ℝ) {x y : X} (hxy : x ≠ y) :
    cauchyMeanRev π p q L x y = stolarskyCauchyMean p q (L x y) (piDual π L x y) := by
  rw [cauchyMeanRev_eq_jumpRateMatrix_stolarsky π hp hq hpq L,
    ProbabilityTheory.jumpRateMatrix_of_ne _ hxy]
/-- `(cauchyMeanRev π p q L)` is always a Markov generator. -/
theorem isMarkovGenerator_cauchyMeanRev (π : X → ℝ) (p q : ℝ) (L : Matrix X X ℝ) :
    (cauchyMeanRev π p q L).IsMarkovGenerator :=
  isMarkovGenerator_balancingRev π (isBalancingFunction_cauchyBalancingFun p q) L
/-- For `0 < p`, `0 < q`, `p ≠ q`, `π > 0`, and any Markov generator `L`, `(cauchyMeanRev π p q L)`
is `π`-reversible. -/
theorem isReversibleGenerator_cauchyMeanRev {π : X → ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (cauchyMeanRev π p q L) := by
  rw [cauchyMeanRev_eq_jumpRateMatrix_stolarsky π hp hq hpq L]
  exact isReversibleGenerator_jumpRateMatrix_of_symm_homog
    (fun _ _ ha hb ↦ (isBinaryMean_stolarskyCauchyMean hp hq hpq).nonneg ha hb)
    (fun a b _ _ ↦ stolarskyCauchyMean_comm p q a b)
    (fun _ _ _ hc _ _ ↦ stolarskyCauchyMean_mul_left p q hc) hπ hL
/-- For `0 < p`, `0 < q`, `p ≠ q`, and `π > 0`, `cauchyMeanRev` preserves
`HasPosOffDiag`. -/
theorem hasPosOffDiag_cauchyMeanRev {π : X → ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) :
    HasPosOffDiag (cauchyMeanRev π p q L) := by
  rw [cauchyMeanRev_eq_jumpRateMatrix_stolarsky π hp hq hpq L]
  exact hasPosOffDiag_jumpRateMatrix_iff.mpr fun _ _ hxy ↦
    (isBinaryMean_stolarskyCauchyMean hp hq hpq).pos (hpos hxy) ((hpos.piDual hπ) hxy)
/-- Every `π`-reversible Markov generator is fixed by `cauchyMeanRev` when `π > 0`. -/
theorem cauchyMeanRev_eq_self_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (p q : ℝ)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) : cauchyMeanRev π p q L = L :=
  balancingRev_eq_self_of_reversible hπ _ hL
/-- Explicit Stolarsky difference-ratio off-diagonal formula for `(cauchyMeanRev π p q L) x y` when
`0 < p`, `0 < q`, `p ≠ q`, `x ≠ y`, and `L x y ≠ piDual π L x y`. -/
theorem cauchyMeanRev_of_ne_of_rate_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hpq : p ≠ q) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    {x y : X} (hxy : x ≠ y) (hne : L x y ≠ piDual π L x y) :
    cauchyMeanRev π p q L x y =
      (q * (L x y ^ p - piDual π L x y ^ p) /
        (p * (L x y ^ q - piDual π L x y ^ q))) ^ (1 / (p - q)) := by
  rw [cauchyMeanRev_of_ne_eq_stolarsky π hp hq hpq L hxy,
    stolarskyCauchyMean_of_ne hp hq hpq (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ
      hL).offDiag hxy) hne]
/-- At `(p, q) = (2, 1)`, `cauchyMeanRev` coincides with `(powerMeanRev π 1 L)`. -/
theorem cauchyMeanRev_two_one_eq (π : X → ℝ) (L : Matrix X X ℝ) :
    cauchyMeanRev π 2 1 L = powerMeanRev π 1 L := by
  rw [cauchyMeanRev_eq_jumpRateMatrix_stolarsky π two_pos one_pos (by norm_num) L, powerMeanRev_def]
  refine jumpRateMatrix_congr_offDiag fun x y _ ↦ ?_
  by_cases hab : 0 ≤ L x y ∧ 0 ≤ piDual π L x y
  · rw [stolarskyCauchyMean_two_one hab.1 hab.2, binPowerMean_one hab.1 hab.2]
  · simp [stolarskyCauchyMean_def, binPowerMean_def, hab]
/-- Polynomial geometric-sum expansion of `(cauchyMeanRev π (n : ℝ) 1 L) x y` for `2 ≤ n`. -/
theorem cauchyMeanRev_nat_one_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {n : ℕ} (hn : 2 ≤ n)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    cauchyMeanRev π (n : ℝ) 1 L x y =
      ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, L x y ^ (n - 1 - i) * piDual π L x y ^ i) ^
        (1 / ((n : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hn
  rw [cauchyMeanRev_of_ne_eq_stolarsky π (zero_lt_one.trans hn1) one_pos hn1.ne' L hxy,
    stolarskyCauchyMean_nat_one hn (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)]
/-- Generalized logarithmic mean reversiblization $C_{p, \ln} = F_g$ with balancing function
`logBalancingFun p`. -/
noncomputable def logMeanRev (π : X → ℝ) (p : ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  balancingRev π (logBalancingFun p) L
/-- Definitional expansion of `logMeanRev`. -/
theorem logMeanRev_def (π : X → ℝ) (p : ℝ) (L : Matrix X X ℝ) :
    logMeanRev π p L = balancingRev π (logBalancingFun p) L := rfl
/-- Off-diagonal evaluation of `logMeanRev`. -/
@[simp, grind =] theorem logMeanRev_of_ne (π : X → ℝ) (p : ℝ) (L : Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) :
    logMeanRev π p L x y = balancedMean (logBalancingFun p) (L x y) (piDual π L x y) :=
  balancingRev_of_ne π _ L hxy
/-- Diagonal entry of `logMeanRev`. -/
theorem logMeanRev_diag [DecidableEq X] (π : X → ℝ) (p : ℝ) (L : Matrix X X ℝ) (x : X) :
    logMeanRev π p L x x =
      -∑ z ∈ Finset.univ.erase x,
        balancedMean (logBalancingFun p) (L x z) (piDual π L x z) :=
  balancingRev_diag π _ L x
/-- Every row of `(logMeanRev π p L)` sums to `0`. -/
theorem sum_logMeanRev_row (π : X → ℝ) (p : ℝ) (L : Matrix X X ℝ) (x : X) :
    ∑ y, logMeanRev π p L x y = 0 := sum_balancingRev_row π _ L x
/-- Identification of `(logMeanRev π p L)` with `ProbabilityTheory.jumpRateMatrix` of
`genLogarithmicMean p` when `0 < p`. -/
theorem logMeanRev_eq_jumpRateMatrix_genLogarithmicMean (π : X → ℝ) {p : ℝ} (hp : 0 < p)
    (L : Matrix X X ℝ) :
    logMeanRev π p L = ProbabilityTheory.jumpRateMatrix
      (fun x y ↦ genLogarithmicMean p (L x y) (piDual π L x y)) := by
  refine jumpRateMatrix_congr_offDiag fun x y _ ↦ ?_
  by_cases hab : 0 ≤ L x y ∧ 0 ≤ piDual π L x y
  · exact balancedMean_logBalancingFun hp hab.1 hab.2
  · have h' : ¬(0 < p ∧ 0 < L x y ∧ 0 < piDual π L x y) :=
      fun k ↦ hab ⟨k.2.1.le, k.2.2.le⟩
    simp [balancedMean_def, genLogarithmicMean_def, hab, h']
/-- Off-diagonal evaluation of `logMeanRev` as `genLogarithmicMean p` when `0 < p`. -/
theorem logMeanRev_of_ne_eq_genLogarithmicMean (π : X → ℝ) {p : ℝ} (hp : 0 < p)
    (L : Matrix X X ℝ) {x y : X} (hxy : x ≠ y) :
    logMeanRev π p L x y = genLogarithmicMean p (L x y) (piDual π L x y) := by
  rw [logMeanRev_eq_jumpRateMatrix_genLogarithmicMean π hp L,
    ProbabilityTheory.jumpRateMatrix_of_ne _ hxy]
/-- `(logMeanRev π p L)` is always a Markov generator. -/
theorem isMarkovGenerator_logMeanRev (π : X → ℝ) (p : ℝ) (L : Matrix X X ℝ) :
    (logMeanRev π p L).IsMarkovGenerator :=
  isMarkovGenerator_balancingRev π (isBalancingFunction_logBalancingFun p) L
/-- For `0 < p`, `π > 0`, and any Markov generator `L`, `(logMeanRev π p L)` is `π`-reversible. -/
theorem isReversibleGenerator_logMeanRev {π : X → ℝ} {p : ℝ} (hp : 0 < p) (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (logMeanRev π p L) := by
  rw [logMeanRev_eq_jumpRateMatrix_genLogarithmicMean π hp L]
  exact isReversibleGenerator_jumpRateMatrix_of_symm_homog
    (fun _ _ ha hb ↦ (isBinaryMean_genLogarithmicMean hp).nonneg ha hb)
    (fun a b _ _ ↦ genLogarithmicMean_comm p a b)
    (fun _ _ _ hc _ _ ↦ genLogarithmicMean_mul_left p hc) hπ hL
/-- For `0 < p` and `π > 0`, `logMeanRev` preserves `HasPosOffDiag`. -/
theorem hasPosOffDiag_logMeanRev {π : X → ℝ} {p : ℝ} (hp : 0 < p) (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) : HasPosOffDiag (logMeanRev π p L) := by
  rw [logMeanRev_eq_jumpRateMatrix_genLogarithmicMean π hp L]
  exact hasPosOffDiag_jumpRateMatrix_iff.mpr fun _ _ hxy ↦
    (isBinaryMean_genLogarithmicMean hp).pos (hpos hxy) ((hpos.piDual hπ) hxy)
/-- For `0 < p`, `π > 0`, and a positive off-diagonal Markov generator `L`, `(logMeanRev π p
L)` is a
positive off-diagonal `π`-reversible generator. -/
theorem isPosReversibleGenerator_logMeanRev {π : X → ℝ} {p : ℝ} (hp : 0 < p) (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) (hpos : HasPosOffDiag L) :
    IsPosReversibleGenerator π (logMeanRev π p L) :=
  ⟨isReversibleGenerator_logMeanRev hp hπ hL, hasPosOffDiag_logMeanRev hp hπ hpos⟩
/-- Every `π`-reversible Markov generator is fixed by `logMeanRev` when `π > 0`. -/
theorem logMeanRev_eq_self_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (p : ℝ)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) : logMeanRev π p L = L :=
  balancingRev_eq_self_of_reversible hπ _ hL
/-- Explicit logarithmic-difference off-diagonal formula for `(logMeanRev π p L) x y` when `0 < p`,
`x ≠ y`, `0 < L x y`, `0 < piDual π L x y`, and `L x y ≠ piDual π L x y`. -/
theorem logMeanRev_of_ne_of_pos_ne {π : X → ℝ} {p : ℝ} (hp : 0 < p) {L : Matrix X X ℝ}
    {x y : X} (hxy : x ≠ y) (ha : 0 < L x y) (hb : 0 < piDual π L x y)
    (hne : L x y ≠ piDual π L x y) :
    logMeanRev π p L x y =
      ((L x y ^ p - piDual π L x y ^ p) /
        (p * (Real.log (L x y) - Real.log (piDual π L x y)))) ^ (1 / p) := by
  rw [logMeanRev_of_ne_eq_genLogarithmicMean π hp L hxy,
    genLogarithmicMean_of_pos_ne hp ha hb hne]
/-- Explicit logarithmic-difference off-diagonal formula on `HasPosOffDiag` matrices. -/
theorem logMeanRev_of_ne_of_pos_offDiag {π : X → ℝ} (hπ : ∀ x, 0 < π x) {p : ℝ} (hp : 0 < p)
    {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) {x y : X} (hxy : x ≠ y)
    (hne : L x y ≠ piDual π L x y) :
    logMeanRev π p L x y =
      ((L x y ^ p - piDual π L x y ^ p) /
        (p * (Real.log (L x y) - Real.log (piDual π L x y)))) ^ (1 / p) :=
  logMeanRev_of_ne_of_pos_ne hp hxy (hpos hxy) ((hpos.piDual hπ) hxy) hne
/-- At `p = 1`, `(logMeanRev π 1 L)` evaluates off-diagonally to `Real.logarithmicMean`. -/
theorem logMeanRev_one_of_ne (π : X → ℝ) (L : Matrix X X ℝ) {x y : X} (hxy : x ≠ y) :
    logMeanRev π 1 L x y = Real.logarithmicMean (L x y) (piDual π L x y) := by
  rw [logMeanRev_of_ne_eq_genLogarithmicMean π one_pos L hxy,
    genLogarithmicMean_one_eq_logarithmicMean]
/-- Classical logarithmic-mean quotient at `p = 1` for distinct positive rates. -/
theorem logMeanRev_one_of_ne_of_pos_ne {π : X → ℝ} {L : Matrix X X ℝ} {x y : X} (hxy : x ≠ y)
    (ha : 0 < L x y) (hb : 0 < piDual π L x y) (hne : L x y ≠ piDual π L x y) :
    logMeanRev π 1 L x y =
      (L x y - piDual π L x y) / (Real.log (L x y) - Real.log (piDual π L x y)) := by
  rw [logMeanRev_one_of_ne π L hxy, Real.logarithmicMean_of_pos_ne ha hb hne]
/-- Right-hand convergence `lim_{q → 0⁺} C_{p, q}(x, y) = C_{p, ln}(x, y)` for `0 < p`, `π > 0`,
and `(HasPosOffDiag L)`. -/
theorem tendsto_cauchyMeanRev_zero_right {π : X → ℝ} (hπ : ∀ x, 0 < π x) {p : ℝ} (hp : 0 < p)
    {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) (x y : X) :
    Tendsto (fun q : ℝ ↦ cauchyMeanRev π p q L x y) (𝓝[>] 0) (𝓝 (logMeanRev π p L x y)) := by
  rw [logMeanRev_eq_jumpRateMatrix_genLogarithmicMean π hp L]
  have hmem : Ioo 0 p ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hp
  refine (tendsto_jumpRateMatrix_apply_of_offDiag (q := fun q x y ↦
      stolarskyCauchyMean p q (L x y) (piDual π L x y))
    (fun u v huv ↦ tendsto_stolarskyCauchyMean_zero_right hp (hpos huv)
      ((hpos.piDual hπ) huv)) x y).congr' ?_
  filter_upwards [hmem] with q hq
  rw [cauchyMeanRev_eq_jumpRateMatrix_stolarsky π hp hq.1 hq.2.ne' L]
/-- Matrix-level right-hand convergence `lim_{q → 0⁺} C_{p, q} = C_{p, ln}` for `0 < p`, `π > 0`,
and `(HasPosOffDiag L)`. -/
theorem tendsto_cauchyMeanRev_zero_right_matrix {π : X → ℝ} (hπ : ∀ x, 0 < π x) {p : ℝ}
    (hp : 0 < p) {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) :
    Tendsto (fun q : ℝ ↦ cauchyMeanRev π p q L) (𝓝[>] 0) (𝓝 (logMeanRev π p L)) :=
  tendsto_pi_nhds.mpr fun x ↦ tendsto_pi_nhds.mpr fun y ↦
    tendsto_cauchyMeanRev_zero_right hπ hp hpos x y
/-- Off-diagonal geometric–logarithmic inequality `P_0(x, y) ≤ C_{1, ln}(x, y)`. -/
theorem powerMeanRev_zero_le_logMeanRev_one_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π 0 L x y ≤ logMeanRev π 1 L x y := by
  rw [powerMeanRev_of_ne _ _ _ hxy, logMeanRev_one_of_ne _ _ hxy]
  exact binPowerMean_zero_le_logarithmicMean (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ
    hL).offDiag hxy)
/-- Off-diagonal logarithmic–Lorentz inequality `C_{1, ln}(x, y) ≤ P_{1/3}(x, y)`. -/
theorem logMeanRev_one_le_powerMeanRev_third_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    logMeanRev π 1 L x y ≤ powerMeanRev π ((1 / 3 : ℝ) : EReal) L x y := by
  rw [logMeanRev_one_of_ne _ _ hxy, powerMeanRev_of_ne _ _ _ hxy]
  exact logarithmicMean_le_binPowerMean_third (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ
    hL).offDiag hxy)
/-- Off-diagonal Lorentz–arithmetic inequality `P_{1/3}(x, y) ≤ P_1(x, y)`. -/
theorem powerMeanRev_third_le_one_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    powerMeanRev π ((1 / 3 : ℝ) : EReal) L x y ≤ powerMeanRev π 1 L x y :=
  powerMeanRev_mono_of_ne hπ (EReal.coe_le_coe_iff.mpr (by norm_num)) hL hxy
end CauchyAndLogMeanRev
/-! ### 6. Dual-Mean Reversiblizations and Generalized Barker Proposals -/
section DualMeanRev
variable {X : Type*} [Fintype X]
/-- Dual-mean reversiblization $D_{\mathcal{M}} = F_g$ generated by a binary mean `M` via
`dualMeanBalancingFun M`. -/
noncomputable def dualMeanRev (π : X → ℝ) (M : ℝ → ℝ → ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  balancingRev π (dualMeanBalancingFun M) L
/-- Definitional expansion of `dualMeanRev`. -/
theorem dualMeanRev_def (π : X → ℝ) (M : ℝ → ℝ → ℝ) (L : Matrix X X ℝ) :
    dualMeanRev π M L = balancingRev π (dualMeanBalancingFun M) L := rfl
/-- Off-diagonal evaluation of `dualMeanRev`. -/
@[simp, grind =] theorem dualMeanRev_of_ne (π : X → ℝ) (M : ℝ → ℝ → ℝ) (L : Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) :
    dualMeanRev π M L x y =
      balancedMean (dualMeanBalancingFun M) (L x y) (piDual π L x y) :=
  balancingRev_of_ne π _ L hxy
/-- Diagonal entry of `dualMeanRev`. -/
theorem dualMeanRev_diag [DecidableEq X] (π : X → ℝ) (M : ℝ → ℝ → ℝ) (L : Matrix X X ℝ)
    (x : X) :
    dualMeanRev π M L x x =
      -∑ z ∈ Finset.univ.erase x,
        balancedMean (dualMeanBalancingFun M) (L x z) (piDual π L x z) :=
  balancingRev_diag π _ L x
/-- Every row of `(dualMeanRev π M L)` sums to `0`. -/
theorem sum_dualMeanRev_row (π : X → ℝ) (M : ℝ → ℝ → ℝ) (L : Matrix X X ℝ) (x : X) :
    ∑ y, dualMeanRev π M L x y = 0 := sum_balancingRev_row π _ L x
/-- For any symmetric, positively homogeneous binary mean `M` on `[0, ∞)²`, `(dualMeanRev π M
L)` is a
Markov generator. -/
theorem isMarkovGenerator_dualMeanRev (π : X → ℝ) {M : ℝ → ℝ → ℝ} (hM : IsBinaryMean M)
    (hSymm : IsSymmBinaryMean M) (hHom : IsHomogBinaryMean M) (L : Matrix X X ℝ) :
    (dualMeanRev π M L).IsMarkovGenerator :=
  isMarkovGenerator_balancingRev π (isBalancingFunction_dualMeanBalancingFun hM hSymm hHom) L
/-- Dual-mean reversibility: for any symmetric, positively homogeneous binary mean `M`, strictly
positive weights `π`, and Markov generator `L`, `(dualMeanRev π M L)` is `π`-reversible. -/
theorem isReversibleGenerator_dualMeanRev {π : X → ℝ} {M : ℝ → ℝ → ℝ} (hM : IsBinaryMean M)
    (hSymm : IsSymmBinaryMean M) (hHom : IsHomogBinaryMean M) (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (dualMeanRev π M L) :=
  isReversibleGenerator_balancingRev (isBalancingFunction_dualMeanBalancingFun hM hSymm hHom)
    hπ hL
/-- Off-diagonal evaluation of `dualMeanRev` as `dualBinaryMean M` on Markov generators
when `π > 0`. -/
theorem dualMeanRev_of_ne_eq_dualBinaryMean {π : X → ℝ} {M : ℝ → ℝ → ℝ} (hM : IsBinaryMean M)
    (hHom : IsHomogBinaryMean M) (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    dualMeanRev π M L x y = dualBinaryMean M (L x y) (piDual π L x y) := by
  rw [dualMeanRev_of_ne _ _ _ hxy]
  exact balancedMean_dualMeanBalancingFun hM hHom (hL.offDiag hxy)
    ((isMarkovGenerator_piDual hπ hL).offDiag hxy)
/-- For any positively homogeneous binary mean `M` and `π > 0`, `dualMeanRev` preserves
`HasPosOffDiag`. -/
theorem hasPosOffDiag_dualMeanRev {π : X → ℝ} {M : ℝ → ℝ → ℝ} (hM : IsBinaryMean M)
    (hHom : IsHomogBinaryMean M) (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hpos : HasPosOffDiag L) : HasPosOffDiag (dualMeanRev π M L) := by
  refine hasPosOffDiag_jumpRateMatrix_iff.mpr fun x y hxy ↦ ?_
  rw [balancedMean_dualMeanBalancingFun hM hHom (hpos hxy).le ((hpos.piDual hπ) hxy).le]
  exact (isBinaryMean_dualBinaryMean hM).pos (hpos hxy) ((hpos.piDual hπ) hxy)
/-- Every `π`-reversible Markov generator is fixed by `dualMeanRev` when `π > 0`. -/
theorem dualMeanRev_eq_self_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (M : ℝ → ℝ → ℝ)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) : dualMeanRev π M L = L :=
  balancingRev_eq_self_of_reversible hπ _ hL
/-- Dual power-mean reversiblization generated by `binPowerMean (p : EReal)`. -/
noncomputable def dualPowerMeanRev (π : X → ℝ) (p : ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  dualMeanRev π (binPowerMean (p : EReal)) L
/-- Definitional expansion of `dualPowerMeanRev`. -/
theorem dualPowerMeanRev_def (π : X → ℝ) (p : ℝ) (L : Matrix X X ℝ) :
    dualPowerMeanRev π p L = dualMeanRev π (binPowerMean (p : EReal)) L := rfl
/-- For `π > 0` and any Markov generator `L`, `(dualPowerMeanRev π p L)` is `π`-reversible. -/
theorem isReversibleGenerator_dualPowerMeanRev {π : X → ℝ} (p : ℝ) (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (dualPowerMeanRev π p L) :=
  isReversibleGenerator_dualMeanRev (instIsBinaryMean_binPowerMean _)
    (instIsSymmBinaryMean_binPowerMean _) (instIsHomogBinaryMean_binPowerMean _) hπ hL
/-- For `0 < p`, `π > 0`, and any Markov generator `L`, `(dualPowerMeanRev π p L)` equals
`(powerMeanRev π ((-p : ℝ) : EReal) L)`. -/
theorem dualPowerMeanRev_eq_powerMeanRev_neg {π : X → ℝ} {p : ℝ} (hp : 0 < p)
    (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    dualPowerMeanRev π p L = powerMeanRev π ((-p : ℝ) : EReal) L := by
  refine jumpRateMatrix_congr_offDiag fun x y hxy ↦ ?_
  rw [balancedMean_dualMeanBalancingFun (instIsBinaryMean_binPowerMean _)
      (instIsHomogBinaryMean_binPowerMean _) (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ
        hL).offDiag hxy),
    dualBinaryMean_binPowerMean hp (hL.offDiag hxy) ((isMarkovGenerator_piDual hπ hL).offDiag hxy)]
/-- For any `p ≠ 0`, `π > 0`, and `(HasPosOffDiag L)`, `(dualPowerMeanRev π p L)` equals
`(powerMeanRev π ((-p : ℝ) : EReal) L)`. -/
theorem dualPowerMeanRev_eq_powerMeanRev_neg_of_pos_offDiag {π : X → ℝ} {p : ℝ} (hp : p ≠ 0)
    (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) :
    dualPowerMeanRev π p L = powerMeanRev π ((-p : ℝ) : EReal) L := by
  refine jumpRateMatrix_congr_offDiag fun x y hxy ↦ ?_
  rw [balancedMean_dualMeanBalancingFun (instIsBinaryMean_binPowerMean _)
      (instIsHomogBinaryMean_binPowerMean _) (hpos hxy).le ((hpos.piDual hπ) hxy).le,
    dualBinaryMean_binPowerMean_of_pos hp (hpos hxy) ((hpos.piDual hπ) hxy)]
/-- Explicit off-diagonal ratio formula for `(dualPowerMeanRev π p L) x y` when `p ≠ 0` and
`(HasPosOffDiag L)`. -/
theorem dualPowerMeanRev_of_ne_of_pos_offDiag {π : X → ℝ} {p : ℝ} (hp : p ≠ 0)
    (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) {x y : X} (hxy : x ≠ y) :
    dualPowerMeanRev π p L x y =
      (L x y * piDual π L x y) / (((L x y ^ p + piDual π L x y ^ p) / 2) ^ (1 / p)) := by
  rw [dualPowerMeanRev_def, dualMeanRev_of_ne _ _ _ hxy,
    balancedMean_dualMeanBalancingFun (instIsBinaryMean_binPowerMean _)
      (instIsHomogBinaryMean_binPowerMean _) (hpos hxy).le ((hpos.piDual hπ) hxy).le,
    dualBinaryMean_of_pos_or_pos _ (Or.inl (hpos hxy)),
    binPowerMean_coe_of_ne_zero hp (hpos hxy) ((hpos.piDual hπ) hxy)]
/-- At `p = 1`, `dualPowerMeanRev` recovers the Barker / harmonic-mean reversiblization
`(powerMeanRev π (-1) L)`. -/
theorem dualPowerMeanRev_one_eq_barker {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) : dualPowerMeanRev π 1 L = powerMeanRev π (-1) L := by
  simpa using dualPowerMeanRev_eq_powerMeanRev_neg one_pos hπ hL
/-- Dual Stolarsky–Cauchy mean reversiblization generated by `stolarskyCauchyMean p q`. -/
noncomputable def dualStolarskyRev (π : X → ℝ) (p q : ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  dualMeanRev π (stolarskyCauchyMean p q) L
/-- Definitional expansion of `dualStolarskyRev`. -/
theorem dualStolarskyRev_def (π : X → ℝ) (p q : ℝ) (L : Matrix X X ℝ) :
    dualStolarskyRev π p q L = dualMeanRev π (stolarskyCauchyMean p q) L := rfl
/-- For `0 < p`, `0 < q`, `p ≠ q`, `π > 0`, and any Markov generator `L`,
`(dualStolarskyRev π p q L)` is `π`-reversible. -/
theorem isReversibleGenerator_dualStolarskyRev {π : X → ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (dualStolarskyRev π p q L) :=
  isReversibleGenerator_dualMeanRev (isBinaryMean_stolarskyCauchyMean hp hq hpq)
    (isSymmBinaryMean_stolarskyCauchyMean p q)
    (isHomogBinaryMean_stolarskyCauchyMean p q) hπ hL
/-- Off-diagonal evaluation of `dualStolarskyRev` as `dualBinaryMean`. -/
theorem dualStolarskyRev_of_ne_eq_dualBinaryMean {π : X → ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    {x y : X} (hxy : x ≠ y) :
    dualStolarskyRev π p q L x y =
      dualBinaryMean (stolarskyCauchyMean p q) (L x y) (piDual π L x y) :=
  dualMeanRev_of_ne_eq_dualBinaryMean (isBinaryMean_stolarskyCauchyMean hp hq hpq)
    (isHomogBinaryMean_stolarskyCauchyMean p q) hπ hL hxy
/-- Explicit off-diagonal quotient formula for `(dualStolarskyRev π p q L) x y` when `0 < p`,
`0 < q`, `p ≠ q`, `x ≠ y`, and `L x y ≠ piDual π L x y`. -/
theorem dualStolarskyRev_of_ne_of_rate_ne {π : X → ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator)
    {x y : X} (hxy : x ≠ y) (hne : L x y ≠ piDual π L x y) :
    dualStolarskyRev π p q L x y =
      (L x y * piDual π L x y) /
        ((q * (L x y ^ p - piDual π L x y ^ p) /
          (p * (L x y ^ q - piDual π L x y ^ q))) ^ (1 / (p - q))) := by
  have ha : 0 ≤ L x y := hL.offDiag hxy
  have hb : 0 ≤ piDual π L x y := (isMarkovGenerator_piDual hπ hL).offDiag hxy
  have hpos_or : 0 < L x y ∨ 0 < piDual π L x y := by
    rcases eq_or_lt_of_le ha with ha0 | hap
    · exact Or.inr (lt_of_le_of_ne hb (ha0 ▸ hne))
    · exact Or.inl hap
  rw [dualStolarskyRev_of_ne_eq_dualBinaryMean hp hq hpq hπ hL hxy,
    dualBinaryMean_of_pos_or_pos _ hpos_or,
    stolarskyCauchyMean_of_ne hp hq hpq ha hb hne]
/-- Dual generalized logarithmic mean reversiblization generated by `genLogarithmicMean p`. -/
noncomputable def dualLogMeanRev (π : X → ℝ) (p : ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  dualMeanRev π (genLogarithmicMean p) L
/-- Definitional expansion of `dualLogMeanRev`. -/
theorem dualLogMeanRev_def (π : X → ℝ) (p : ℝ) (L : Matrix X X ℝ) :
    dualLogMeanRev π p L = dualMeanRev π (genLogarithmicMean p) L := rfl
/-- For `0 < p`, `π > 0`, and any Markov generator `L`, `(dualLogMeanRev π p L)` is
`π`-reversible. -/
theorem isReversibleGenerator_dualLogMeanRev {π : X → ℝ} {p : ℝ} (hp : 0 < p) (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (dualLogMeanRev π p L) :=
  isReversibleGenerator_dualMeanRev (isBinaryMean_genLogarithmicMean hp)
    (isSymmBinaryMean_genLogarithmicMean p) (isHomogBinaryMean_genLogarithmicMean p) hπ hL
/-- Off-diagonal evaluation of `dualLogMeanRev` as `dualBinaryMean`. -/
theorem dualLogMeanRev_of_ne_eq_dualBinaryMean {π : X → ℝ} {p : ℝ} (hp : 0 < p)
    (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    dualLogMeanRev π p L x y =
      dualBinaryMean (genLogarithmicMean p) (L x y) (piDual π L x y) :=
  dualMeanRev_of_ne_eq_dualBinaryMean (isBinaryMean_genLogarithmicMean hp)
    (isHomogBinaryMean_genLogarithmicMean p) hπ hL hxy
/-- Explicit off-diagonal quotient formula for `(dualLogMeanRev π p L) x y` when `0 < p`, `x ≠ y`,
`0 < L x y`, `0 < piDual π L x y`, and `L x y ≠ piDual π L x y`. -/
theorem dualLogMeanRev_of_ne_of_pos_ne {π : X → ℝ} {p : ℝ} (hp : 0 < p) {L : Matrix X X ℝ}
    {x y : X} (hxy : x ≠ y) (ha : 0 < L x y) (hb : 0 < piDual π L x y)
    (hne : L x y ≠ piDual π L x y) :
    dualLogMeanRev π p L x y =
      (L x y * piDual π L x y) /
        (((L x y ^ p - piDual π L x y ^ p) /
          (p * (Real.log (L x y) - Real.log (piDual π L x y)))) ^ (1 / p)) := by
  rw [dualLogMeanRev_def, dualMeanRev_of_ne _ _ _ hxy,
    balancedMean_dualMeanBalancingFun (isBinaryMean_genLogarithmicMean hp)
      (isHomogBinaryMean_genLogarithmicMean p) ha.le hb.le,
    dualBinaryMean_of_pos_or_pos _ (Or.inl ha),
    genLogarithmicMean_of_pos_ne hp ha hb hne]
/-- Explicit off-diagonal quotient formula for `(dualLogMeanRev π p L) x y` on `HasPosOffDiag`
matrices. -/
theorem dualLogMeanRev_of_ne_of_pos_offDiag {π : X → ℝ} (hπ : ∀ x, 0 < π x) {p : ℝ} (hp : 0 < p)
    {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) {x y : X} (hxy : x ≠ y)
    (hne : L x y ≠ piDual π L x y) :
    dualLogMeanRev π p L x y =
      (L x y * piDual π L x y) /
        (((L x y ^ p - piDual π L x y ^ p) /
          (p * (Real.log (L x y) - Real.log (piDual π L x y)))) ^ (1 / p)) :=
  dualLogMeanRev_of_ne_of_pos_ne hp hxy (hpos hxy) ((hpos.piDual hπ) hxy) hne
end DualMeanRev
/-! ### 7. Zero-Diagonal Balancing Operators $\mathcal{F}_g$ and Difference Reversiblizations -/
section ZeroDiagAndDiffRev
variable {X : Type*} [Fintype X]
/-- Zero-diagonal locally-balanced operator $\mathcal{F}_g$, vanishing off-diagonally where
`L x y = piDual π L x y` and scaling by `g` elsewhere, with zero row sums. -/
noncomputable def zeroDiagBalancingRev (π : X → ℝ) (g : ℝ → ℝ) (L : Matrix X X ℝ) :
    Matrix X X ℝ :=
  ProbabilityTheory.jumpRateMatrix (fun x y ↦
    if L x y = piDual π L x y then 0
    else if L x y = 0 then g 0 * piDual π L x y
    else g (piDual π L x y / L x y) * L x y)
/-- Definitional expansion of `zeroDiagBalancingRev`. -/
theorem zeroDiagBalancingRev_def (π : X → ℝ) (g : ℝ → ℝ) (L : Matrix X X ℝ) :
    zeroDiagBalancingRev π g L = ProbabilityTheory.jumpRateMatrix (fun x y ↦
      if L x y = piDual π L x y then 0
      else if L x y = 0 then g 0 * piDual π L x y
      else g (piDual π L x y / L x y) * L x y) := rfl
/-- Off-diagonal evaluation of `zeroDiagBalancingRev`. -/
@[simp, grind =] theorem zeroDiagBalancingRev_of_ne (π : X → ℝ) (g : ℝ → ℝ) (L : Matrix X X ℝ)
    {x y : X} (hxy : x ≠ y) :
    zeroDiagBalancingRev π g L x y =
      if L x y = piDual π L x y then 0
      else if L x y = 0 then g 0 * piDual π L x y
      else g (piDual π L x y / L x y) * L x y :=
  ProbabilityTheory.jumpRateMatrix_of_ne _ hxy
/-- Diagonal entry of `zeroDiagBalancingRev`. -/
theorem zeroDiagBalancingRev_diag [DecidableEq X] (π : X → ℝ) (g : ℝ → ℝ) (L : Matrix X X ℝ)
    (x : X) :
    zeroDiagBalancingRev π g L x x =
      -∑ z ∈ Finset.univ.erase x,
        (if L x z = piDual π L x z then 0
         else if L x z = 0 then g 0 * piDual π L x z
         else g (piDual π L x z / L x z) * L x z) :=
  ProbabilityTheory.jumpRateMatrix_diag _ x
/-- Every row of `(zeroDiagBalancingRev π g L)` sums to `0`. -/
theorem sum_zeroDiagBalancingRev_row (π : X → ℝ) (g : ℝ → ℝ) (L : Matrix X X ℝ) (x : X) :
    ∑ y, zeroDiagBalancingRev π g L x y = 0 := ProbabilityTheory.sum_jumpRateMatrix_row _ x
/-- When `g 1 = 0`, the `L x y = piDual π L x y` guard in `zeroDiagBalancingRev` is
redundant off-diagonally. -/
theorem zeroDiagBalancingRev_of_ne_of_apply_one_eq_zero (π : X → ℝ) {g : ℝ → ℝ} (hg1 : g 1 = 0)
    (L : Matrix X X ℝ) {x y : X} (hxy : x ≠ y) :
    zeroDiagBalancingRev π g L x y =
      if L x y = 0 then g 0 * piDual π L x y else g (piDual π L x y / L x y) * L x y := by
  rw [zeroDiagBalancingRev_of_ne _ _ _ hxy]
  split_ifs with heq ha0
  · rw [← heq, ha0, mul_zero]
  · rw [← heq, div_self ha0, hg1, zero_mul]
  · rfl
  · rfl
private lemma zeroDiagBalancingRev_offDiag_eq_balancedMean {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    (g : ℝ → ℝ) {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    zeroDiagBalancingRev π g L x y =
      if L x y = piDual π L x y then 0 else balancedMean g (L x y) (piDual π L x y) := by
  rw [zeroDiagBalancingRev_of_ne _ _ _ hxy, balancedMean_def]
  simp only [hL.offDiag hxy, (isMarkovGenerator_piDual hπ hL).offDiag hxy, and_self, ↓reduceIte]
  split_ifs <;> rfl
/-- When `g` is a balancing function, `π > 0`, and `L` is a Markov generator,
`(zeroDiagBalancingRev π g L)` is a Markov generator. -/
theorem isMarkovGenerator_zeroDiagBalancingRev {π : X → ℝ} {g : ℝ → ℝ}
    (hg : IsBalancingFunction g) (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) : (zeroDiagBalancingRev π g L).IsMarkovGenerator := by
  refine isMarkovGenerator_jumpRateMatrix_of_nonneg fun x y hxy ↦ ?_
  rw [← zeroDiagBalancingRev_of_ne π g L hxy,
    zeroDiagBalancingRev_offDiag_eq_balancedMean hπ g hL hxy]
  split_ifs
  · exact le_rfl
  · exact balancedMean_nonneg hg _ _
/-- Zero-diagonal locally-balanced reversibility: for any balancing function `g`, `π > 0`, and
Markov generator `L`, `(zeroDiagBalancingRev π g L)` is `π`-reversible. -/
theorem isReversibleGenerator_zeroDiagBalancingRev {π : X → ℝ} {g : ℝ → ℝ}
    (hg : IsBalancingFunction g) (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) : IsReversibleGenerator π (zeroDiagBalancingRev π g L) := by
  refine ⟨isMarkovGenerator_zeroDiagBalancingRev hg hπ hL, fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [zeroDiagBalancingRev_offDiag_eq_balancedMean hπ g hL hxy,
      zeroDiagBalancingRev_offDiag_eq_balancedMean hπ g hL (Ne.symm hxy)]
    have heq_iff : L x y = piDual π L x y ↔ L y x = piDual π L y x := by
      have hx : π x * L x y = π x * piDual π L x y ↔ L x y = piDual π L x y :=
        mul_right_inj' (hπ x).ne'
      have hy : π y * L y x = π y * piDual π L y x ↔ L y x = piDual π L y x :=
        mul_right_inj' (hπ y).ne'
      rw [← hx, ← hy, mul_piDual_of_ne (hπ x).ne' hxy, mul_piDual_of_ne (hπ y).ne' (Ne.symm hxy),
        eq_comm]
    by_cases hrate : L x y = piDual π L x y
    · simp [hrate, heq_iff.mp hrate]
    · simp only [hrate, mt heq_iff.mpr hrate, ↓reduceIte]
      have hbal := (isReversibleGenerator_balancingRev hg hπ hL).detailed_balance x y
      rwa [balancingRev_of_ne _ _ _ hxy, balancingRev_of_ne _ _ _ (Ne.symm hxy)] at hbal
/-- Every `π`-reversible Markov generator is annihilated by `zeroDiagBalancingRev` when
`π > 0`. -/
theorem zeroDiagBalancingRev_eq_zero_of_reversible {π : X → ℝ} (hπ : ∀ x, 0 < π x) (g : ℝ → ℝ)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) : zeroDiagBalancingRev π g L = 0 := by
  refine eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by simp [sum_zeroDiagBalancingRev_row])
    (fun x y hxy ↦ ?_)
  rw [zeroDiagBalancingRev_of_ne _ _ _ hxy, hL.piDual_eq hπ]
  simp
/-- Total variation reversiblization $\mathrm{TV} = \mathcal{F}_{|t - 1|}$. -/
noncomputable def tvRev (π : X → ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  zeroDiagBalancingRev π (fun t ↦ |t - 1|) L
/-- Definitional expansion of `tvRev`. -/
theorem tvRev_def (π : X → ℝ) (L : Matrix X X ℝ) :
    tvRev π L = zeroDiagBalancingRev π (fun t ↦ |t - 1|) L := rfl
private lemma isBalancingFunction_abs_sub_one : IsBalancingFunction (fun t : ℝ ↦ |t - 1|) := by
  refine ⟨fun _ _ ↦ abs_nonneg _, fun t ht ↦ ?_⟩
  calc |t - 1| = |1 - t| := abs_sub_comm t 1
    _ = |t * (1 / t - 1)| := by congr 1; field_simp [ht.ne']
    _ = t * |1 / t - 1| := by rw [abs_mul, abs_of_pos ht]
/-- For `π > 0` and any Markov generator `L`, `(tvRev π L)` is `π`-reversible. -/
theorem isReversibleGenerator_tvRev {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) : IsReversibleGenerator π (tvRev π L) :=
  isReversibleGenerator_zeroDiagBalancingRev isBalancingFunction_abs_sub_one hπ hL
/-- Off-diagonal formula `(tvRev π L) x y = |L x y - piDual π L x y|` for any Markov generator `L`,
`π > 0`, and `x ≠ y`. -/
theorem tvRev_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    tvRev π L x y = |L x y - piDual π L x y| := by
  rw [tvRev_def, zeroDiagBalancingRev_of_ne_of_apply_one_eq_zero π (by norm_num) L hxy]
  have ha : 0 ≤ L x y := hL.offDiag hxy
  have hb : 0 ≤ piDual π L x y := (isMarkovGenerator_piDual hπ hL).offDiag hxy
  split_ifs with ha0
  · rw [ha0, zero_sub, zero_sub, abs_neg, abs_one, one_mul, abs_neg, abs_of_nonneg hb]
  · have hap : 0 < L x y := lt_of_le_of_ne ha (Ne.symm ha0)
    calc |(piDual π L) x y / L x y - 1| * L x y
        = |(piDual π L) x y / L x y - 1| * |L x y| := by rw [abs_of_pos hap]
      _ = |(piDual π L x y / L x y - 1) * L x y| := (abs_mul _ _).symm
      _ = |(piDual π L) x y - L x y| := by congr 1; field_simp [ha0]
      _ = |L x y - piDual π L x y| := abs_sub_comm _ _
/-- Exact matrix decomposition $P_\infty - P_{-\infty} = \mathrm{TV}$ on all of `X × X`. -/
theorem powerMeanRev_top_sub_bot_eq_tvRev {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) : powerMeanRev π ⊤ L - powerMeanRev π ⊥ L = tvRev π L := by
  refine eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, sum_powerMeanRev_row, sub_zero,
        tvRev_def, sum_zeroDiagBalancingRev_row])
    (fun x y hxy ↦ ?_)
  rw [Matrix.sub_apply, powerMeanRev_top_of_ne hπ hL hxy, powerMeanRev_bot_of_ne hπ hL hxy,
    tvRev_of_ne hπ hL hxy]
  rcases le_total (L x y) (piDual π L x y) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
/-- Additive form $P_\infty = P_{-\infty} + \mathrm{TV}$. -/
theorem powerMeanRev_top_eq_bot_add_tvRev {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) : powerMeanRev π ⊤ L = powerMeanRev π ⊥ L + tvRev π L := by
  rw [← powerMeanRev_top_sub_bot_eq_tvRev hπ hL, add_sub_cancel]
/-- Squared Hellinger difference reversiblization generated by `(√t - 1) ^ 2` on `[0, ∞)`. -/
noncomputable def hellingerDiffRev (π : X → ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  zeroDiagBalancingRev π (fun t ↦ if 0 ≤ t then (√t - 1) ^ 2 else 0) L
/-- Definitional expansion of `hellingerDiffRev`. -/
theorem hellingerDiffRev_def (π : X → ℝ) (L : Matrix X X ℝ) :
    hellingerDiffRev π L =
      zeroDiagBalancingRev π (fun t ↦ if 0 ≤ t then (√t - 1) ^ 2 else 0) L := rfl
private lemma isBalancingFunction_hellinger :
    IsBalancingFunction (fun t : ℝ ↦ if 0 ≤ t then (√t - 1) ^ 2 else 0) := by
  refine ⟨fun _ _ ↦ ?_, fun t ht ↦ ?_⟩
  · split_ifs
    · exact sq_nonneg _
  simp only [ht.le, (one_div_pos.mpr ht).le, ↓reduceIte, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  calc (√t - 1) ^ 2 = (1 - √t) ^ 2 := by ring
    _ = (√t * (1 / √t - 1)) ^ 2 := by congr 1; field_simp [hst]
    _ = t * (1 / √t - 1) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]
/-- For `π > 0` and any Markov generator `L`, `(hellingerDiffRev π L)` is `π`-reversible. -/
theorem isReversibleGenerator_hellingerDiffRev {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (hellingerDiffRev π L) :=
  isReversibleGenerator_zeroDiagBalancingRev isBalancingFunction_hellinger hπ hL
/-- Off-diagonal closed form `(hellingerDiffRev π L) x y = (√(L x y) - √(piDual π L x y)) ^ 2` for
any Markov generator `L`, `π > 0`, and `x ≠ y`. -/
theorem hellingerDiffRev_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    hellingerDiffRev π L x y = (√(L x y) - √(piDual π L x y)) ^ 2 := by
  have h1 : (if (0 : ℝ) ≤ 1 then (√(1 : ℝ) - 1) ^ 2 else 0) = 0 := by simp
  rw [hellingerDiffRev_def, zeroDiagBalancingRev_of_ne_of_apply_one_eq_zero π h1 L hxy]
  have ha : 0 ≤ L x y := hL.offDiag hxy
  have hb : 0 ≤ piDual π L x y := (isMarkovGenerator_piDual hπ hL).offDiag hxy
  by_cases ha0 : L x y = 0
  · simp [ha0, Real.sq_sqrt hb]
  · have hap : 0 < L x y := lt_of_le_of_ne ha (Ne.symm ha0)
    have hsa : √(L x y) ≠ 0 := (Real.sqrt_pos.mpr hap).ne'
    simp only [ha0, ↓reduceIte, div_nonneg hb ha, Real.sqrt_div hb]
    calc (√(piDual π L x y) / √(L x y) - 1) ^ 2 * L x y
        = ((√(piDual π L x y) / √(L x y) - 1) * √(L x y)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ha]
      _ = (√(piDual π L x y) - √(L x y)) ^ 2 := by congr 1; field_simp [hsa]
      _ = (√(L x y) - √(piDual π L x y)) ^ 2 := by ring
/-- Exact matrix identity `(hellingerDiffRev π L) = 2 • (powerMeanRev π 1 L - powerMeanRev π 0
L)`. -/
theorem hellingerDiffRev_eq_two_smul_powerMeanRev_sub {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    hellingerDiffRev π L = (2 : ℝ) • (powerMeanRev π 1 L - powerMeanRev π 0 L) := by
  refine eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by
      simp only [hellingerDiffRev_def, sum_zeroDiagBalancingRev_row, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_powerMeanRev_row, sub_zero, mul_zero])
    (fun x y hxy ↦ ?_)
  rw [hellingerDiffRev_of_ne hπ hL hxy, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    powerMeanRev_one_of_ne hπ hL hxy, powerMeanRev_zero_of_ne hπ hL hxy]
  have ha : 0 ≤ L x y := hL.offDiag hxy
  have hb : 0 ≤ piDual π L x y := (isMarkovGenerator_piDual hπ hL).offDiag hxy
  rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha]; ring
/-- Jensen–Shannon difference reversiblization generated by
`t ↦ t * log t - (1 + t) * log ((1 + t) / 2)` on `(0, ∞)` and `log 2` at `0`. -/
noncomputable def jensenShannonDiffRev (π : X → ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  zeroDiagBalancingRev π (fun t ↦
    if 0 < t then t * Real.log t - (1 + t) * Real.log ((1 + t) / 2)
    else if t = 0 then Real.log 2 else 0) L
/-- Definitional expansion of `jensenShannonDiffRev`. -/
theorem jensenShannonDiffRev_def (π : X → ℝ) (L : Matrix X X ℝ) :
    jensenShannonDiffRev π L = zeroDiagBalancingRev π (fun t ↦
      if 0 < t then t * Real.log t - (1 + t) * Real.log ((1 + t) / 2)
      else if t = 0 then Real.log 2 else 0) L := rfl
private lemma isBalancingFunction_jensenShannon :
    IsBalancingFunction (fun t : ℝ ↦
      if 0 < t then t * Real.log t - (1 + t) * Real.log ((1 + t) / 2)
      else if t = 0 then Real.log 2 else 0) := by
  refine ⟨fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · split_ifs with hpos _
    · have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (1 + t) / 2) hpos)
      have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < (1 + t) / 2)
      rw [Real.log_div (by positivity) hpos.ne'] at h1
      have h1' : t * (Real.log ((1 + t) / 2) - Real.log t) ≤ (1 - t) / 2 := by
        have hm := mul_le_mul_of_nonneg_left h1 hpos.le
        have hrhs : t * ((1 + t) / 2 / t - 1) = (1 - t) / 2 := by field_simp [hpos.ne']; ring
        rwa [hrhs] at hm
      linarith
    · exact Real.log_nonneg one_le_two
    · exact le_rfl
  · simp only [ht, one_div, inv_pos, ↓reduceIte, Real.log_inv]
    have harg : (1 + t⁻¹) / 2 = (1 + t) / 2 / t := by field_simp [ht.ne']; ring
    rw [harg, Real.log_div (by positivity) ht.ne']
    have hmul : t * (t⁻¹ * -Real.log t - (1 + t⁻¹) * (Real.log ((1 + t) / 2) - Real.log t)) =
        t * (t⁻¹ * -Real.log t) - (t * (1 + t⁻¹)) * (Real.log ((1 + t) / 2) - Real.log t) := by
      ring
    have hc1 : t * (t⁻¹ * -Real.log t) = -Real.log t := by field_simp [ht.ne']
    have hc2 : t * (1 + t⁻¹) = 1 + t := by field_simp [ht.ne']; ring
    rw [hmul, hc1, hc2]; ring
/-- For `π > 0` and any Markov generator `L`, `(jensenShannonDiffRev π L)` is `π`-reversible. -/
theorem isReversibleGenerator_jensenShannonDiffRev {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (jensenShannonDiffRev π L) :=
  isReversibleGenerator_zeroDiagBalancingRev isBalancingFunction_jensenShannon hπ hL
/-- Explicit off-diagonal formula for `(jensenShannonDiffRev π L) x y` when `x ≠ y`, `0 < L x
y`, and
`0 < piDual π L x y`. -/
theorem jensenShannonDiffRev_of_ne_of_pos {π : X → ℝ} {L : Matrix X X ℝ} {x y : X} (hxy : x ≠ y)
    (ha : 0 < L x y) (hb : 0 < piDual π L x y) :
    jensenShannonDiffRev π L x y =
      piDual π L x y * Real.log (piDual π L x y / L x y) -
        (L x y + piDual π L x y) * Real.log ((L x y + piDual π L x y) / (2 * L x y)) := by
  have h1 : (if (0 : ℝ) < 1 then (1 : ℝ) * Real.log 1 - (1 + 1) * Real.log ((1 + 1) / 2)
      else if (1 : ℝ) = 0 then Real.log 2 else 0) = 0 := by norm_num
  rw [jensenShannonDiffRev_def, zeroDiagBalancingRev_of_ne_of_apply_one_eq_zero π h1 L hxy]
  simp only [ha.ne', ↓reduceIte, div_pos hb ha]
  have harg : (1 + piDual π L x y / L x y) / 2 = (L x y + piDual π L x y) / (2 * L x y) := by
    field_simp [ha.ne']
  rw [harg]; field_simp [ha.ne']
/-- Symmetric Kullback–Leibler midpoint sum formula for `(jensenShannonDiffRev π L) x y` when
`x ≠ y`,
`0 < L x y`, and `0 < piDual π L x y`. -/
theorem jensenShannonDiffRev_of_ne_eq_symm_of_pos {π : X → ℝ} {L : Matrix X X ℝ} {x y : X}
    (hxy : x ≠ y) (ha : 0 < L x y) (hb : 0 < piDual π L x y) :
    jensenShannonDiffRev π L x y =
      L x y * Real.log (2 * L x y / (L x y + piDual π L x y)) +
        piDual π L x y * Real.log (2 * piDual π L x y / (L x y + piDual π L x y)) := by
  rw [jensenShannonDiffRev_of_ne_of_pos hxy ha hb]
  have hsum : 0 < L x y + piDual π L x y := add_pos ha hb
  rw [Real.log_div hb.ne' ha.ne', Real.log_div hsum.ne' (mul_pos two_pos ha).ne',
    Real.log_div (mul_pos two_pos ha).ne' hsum.ne',
    Real.log_div (mul_pos two_pos hb).ne' hsum.ne',
    Real.log_mul two_ne_zero ha.ne', Real.log_mul two_ne_zero hb.ne']
  ring
/-- Symmetric off-diagonal formula for `(jensenShannonDiffRev π L) x y` across all nonnegative jump
rates (including boundary zeros) when `π > 0` and `L` is a Markov generator. -/
theorem jensenShannonDiffRev_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    jensenShannonDiffRev π L x y =
      L x y * Real.log (2 * L x y / (L x y + piDual π L x y)) +
        piDual π L x y * Real.log (2 * piDual π L x y / (L x y + piDual π L x y)) := by
  have ha : 0 ≤ L x y := hL.offDiag hxy
  have hb : 0 ≤ piDual π L x y := (isMarkovGenerator_piDual hπ hL).offDiag hxy
  have h1 : (if (0 : ℝ) < 1 then (1 : ℝ) * Real.log 1 - (1 + 1) * Real.log ((1 + 1) / 2)
      else if (1 : ℝ) = 0 then Real.log 2 else 0) = 0 := by norm_num
  rcases eq_or_lt_of_le ha with ha0 | hap
  · rw [jensenShannonDiffRev_def, zeroDiagBalancingRev_of_ne_of_apply_one_eq_zero π h1 L hxy,
      ← ha0]
    rcases eq_or_lt_of_le hb with hb0 | hbp
    · simp [← hb0]
    · simp only [↓reduceIte, lt_self_iff_false, Real.log_zero, mul_zero, zero_add, zero_div]
      rw [mul_div_cancel_right₀ (2 : ℝ) hbp.ne', mul_comm]
  · rcases eq_or_lt_of_le hb with hb0 | hbp
    · rw [jensenShannonDiffRev_def, zeroDiagBalancingRev_of_ne_of_apply_one_eq_zero π h1 L hxy,
        ← hb0]
      simp only [hap.ne', ↓reduceIte, zero_div, lt_self_iff_false, zero_mul, add_zero, mul_zero]
      rw [mul_div_cancel_right₀ (2 : ℝ) hap.ne', mul_comm]
    · exact jensenShannonDiffRev_of_ne_eq_symm_of_pos hxy hap hbp
/-- Vincze–Le Cam difference reversiblization generated by `(t - 1) ^ 2 / (1 + t)` on `[0, ∞)`. -/
noncomputable def vinczeLeCamDiffRev (π : X → ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  zeroDiagBalancingRev π (fun t ↦ if 0 ≤ t then (t - 1) ^ 2 / (1 + t) else 0) L
/-- Definitional expansion of `vinczeLeCamDiffRev`. -/
theorem vinczeLeCamDiffRev_def (π : X → ℝ) (L : Matrix X X ℝ) :
    vinczeLeCamDiffRev π L =
      zeroDiagBalancingRev π (fun t ↦ if 0 ≤ t then (t - 1) ^ 2 / (1 + t) else 0) L := rfl
private lemma isBalancingFunction_vinczeLeCam :
    IsBalancingFunction (fun t : ℝ ↦ if 0 ≤ t then (t - 1) ^ 2 / (1 + t) else 0) := by
  refine ⟨fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · split_ifs
    · exact div_nonneg (sq_nonneg _) (by linarith)
  · simp only [ht.le, (one_div_pos.mpr ht).le, ↓reduceIte]
    field_simp [ht.ne', (by linarith : 1 + t ≠ 0), (by positivity : t + 1 ≠ 0)]
    ring
/-- For `π > 0` and any Markov generator `L`, `(vinczeLeCamDiffRev π L)` is `π`-reversible. -/
theorem isReversibleGenerator_vinczeLeCamDiffRev {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (vinczeLeCamDiffRev π L) :=
  isReversibleGenerator_zeroDiagBalancingRev isBalancingFunction_vinczeLeCam hπ hL
/-- Off-diagonal closed form
`(vinczeLeCamDiffRev π L) x y = (L x y - piDual π L x y) ^ 2 / (L x y + piDual π L x y)` for any
Markov generator `L`, `π > 0`, and `x ≠ y`. -/
theorem vinczeLeCamDiffRev_of_ne {π : X → ℝ} (hπ : ∀ x, 0 < π x) {L : Matrix X X ℝ}
    (hL : L.IsMarkovGenerator) {x y : X} (hxy : x ≠ y) :
    vinczeLeCamDiffRev π L x y =
      (L x y - piDual π L x y) ^ 2 / (L x y + piDual π L x y) := by
  have h1 : (if (0 : ℝ) ≤ 1 then ((1 : ℝ) - 1) ^ 2 / (1 + 1) else 0) = 0 := by norm_num
  rw [vinczeLeCamDiffRev_def, zeroDiagBalancingRev_of_ne_of_apply_one_eq_zero π h1 L hxy]
  have ha : 0 ≤ L x y := hL.offDiag hxy
  have hb : 0 ≤ piDual π L x y := (isMarkovGenerator_piDual hπ hL).offDiag hxy
  by_cases ha0 : L x y = 0
  · by_cases hb0 : piDual π L x y = 0
    · simp [ha0, hb0]
    · simp only [ha0, ↓reduceIte, le_refl, zero_sub, add_zero, div_one, zero_add]
      norm_num; rw [sq, mul_div_cancel_right₀ _ hb0]
  · have hap : 0 < L x y := lt_of_le_of_ne ha (Ne.symm ha0)
    have hsum : L x y + piDual π L x y ≠ 0 := (add_pos_of_pos_of_nonneg hap hb).ne'
    simp only [ha0, ↓reduceIte, div_nonneg hb ha]
    field_simp [ha0, hsum, (by positivity : 1 + piDual π L x y / L x y ≠ 0)]
    ring
/-- Exact matrix identity
`(vinczeLeCamDiffRev π L) = 2 • (powerMeanRev π 1 L - powerMeanRev π (-1) L)`. -/
theorem vinczeLeCamDiffRev_eq_two_smul_powerMeanRev_sub {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    vinczeLeCamDiffRev π L = (2 : ℝ) • (powerMeanRev π 1 L - powerMeanRev π (-1) L) := by
  refine eq_of_offDiag_eq_of_row_sum_eq (fun x ↦ by
      simp only [vinczeLeCamDiffRev_def, sum_zeroDiagBalancingRev_row, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_powerMeanRev_row, sub_zero, mul_zero])
    (fun x y hxy ↦ ?_)
  rw [vinczeLeCamDiffRev_of_ne hπ hL hxy, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    powerMeanRev_one_of_ne hπ hL hxy, powerMeanRev_neg_one_of_ne_eq_ite hπ hL hxy]
  have ha : 0 ≤ L x y := hL.offDiag hxy
  have hb : 0 ≤ piDual π L x y := (isMarkovGenerator_piDual hπ hL).offDiag hxy
  split_ifs with hsum
  · field_simp [hsum.ne']; ring
  · have ha0 : L x y = 0 := by linarith
    have hb0 : piDual π L x y = 0 := by linarith
    simp [ha0, hb0]
/-- Jeffreys difference reversiblization generated by `(t - 1) * log t` on `(0, ∞)`. -/
noncomputable def jeffreysDiffRev (π : X → ℝ) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  zeroDiagBalancingRev π (fun t ↦ if 0 < t then (t - 1) * Real.log t else 0) L
/-- Definitional expansion of `jeffreysDiffRev`. -/
theorem jeffreysDiffRev_def (π : X → ℝ) (L : Matrix X X ℝ) :
    jeffreysDiffRev π L =
      zeroDiagBalancingRev π (fun t ↦ if 0 < t then (t - 1) * Real.log t else 0) L := rfl
private lemma isBalancingFunction_jeffreys :
    IsBalancingFunction (fun t : ℝ ↦ if 0 < t then (t - 1) * Real.log t else 0) := by
  refine ⟨fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · split_ifs with hpos
    · rcases le_total t 1 with hle | hge
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (Real.log_nonpos hpos.le hle)
      · exact mul_nonneg (sub_nonneg.mpr hge) (Real.log_nonneg hge)
    · exact le_rfl
  · simp only [ht, one_div, inv_pos, ↓reduceIte, Real.log_inv]
    have hc : t * ((t⁻¹ - 1) * -Real.log t) = (t * (t⁻¹ - 1)) * -Real.log t := by ring
    have hc2 : t * (t⁻¹ - 1) = 1 - t := by field_simp [ht.ne']
    rw [hc, hc2]; ring
/-- For `π > 0` and any Markov generator `L`, `(jeffreysDiffRev π L)` is `π`-reversible. -/
theorem isReversibleGenerator_jeffreysDiffRev {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : L.IsMarkovGenerator) :
    IsReversibleGenerator π (jeffreysDiffRev π L) :=
  isReversibleGenerator_zeroDiagBalancingRev isBalancingFunction_jeffreys hπ hL
/-- Explicit off-diagonal closed form
`(jeffreysDiffRev π L) x y = (L x y - piDual π L x y) * (log (L x y) - log (piDual π L x y))` when
`x ≠ y`, `0 < L x y`, and `0 < piDual π L x y`. -/
theorem jeffreysDiffRev_of_ne_of_pos {π : X → ℝ} {L : Matrix X X ℝ} {x y : X} (hxy : x ≠ y)
    (ha : 0 < L x y) (hb : 0 < piDual π L x y) :
    jeffreysDiffRev π L x y =
      (L x y - piDual π L x y) * (Real.log (L x y) - Real.log (piDual π L x y)) := by
  have h1 : (if (0 : ℝ) < 1 then ((1 : ℝ) - 1) * Real.log 1 else 0) = 0 := by norm_num
  rw [jeffreysDiffRev_def, zeroDiagBalancingRev_of_ne_of_apply_one_eq_zero π h1 L hxy]
  simp only [ha.ne', ↓reduceIte, div_pos hb ha, Real.log_div hb.ne' ha.ne']
  field_simp [ha.ne']; ring
/-- Explicit off-diagonal closed form for `(jeffreysDiffRev π L) x y` on `HasPosOffDiag`
matrices. -/
theorem jeffreysDiffRev_of_ne_of_pos_offDiag {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hpos : HasPosOffDiag L) {x y : X} (hxy : x ≠ y) :
    jeffreysDiffRev π L x y =
      (L x y - piDual π L x y) * (Real.log (L x y) - Real.log (piDual π L x y)) :=
  jeffreysDiffRev_of_ne_of_pos hxy (hpos hxy) ((hpos.piDual hπ) hxy)
end ZeroDiagAndDiffRev
/-! ### 8. Intended-Domain Non-Vacuity Benchmark on `Fin 3` -/
section Benchmark
/-- Concrete verification on the biased 3-cycle Markov generator `cyclicGeneratorFinThree`
with uniform target `π = (1/3, 1/3, 1/3)`: all generalized-mean and difference reversiblizations are
`π`-reversible, the off-diagonal rates strictly separate `P_⊥ < P_{-1} < P_0 < C_{1, ln} < P_{1/3}
< P_1 < P_⊤`, `TV` is nontrivial on `L`, and `TV` vanishes on `P_1`. -/
theorem cyclicGeneratorFinThree_reversiblizations :
    let π : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
    let L := cyclicGeneratorFinThree
    (∀ p : EReal, IsPosReversibleGenerator π (powerMeanRev π p L)) ∧
      IsReversibleGenerator π (cauchyMeanRev π 3 1 L) ∧
      IsPosReversibleGenerator π (logMeanRev π 1 L) ∧
      IsReversibleGenerator π (dualPowerMeanRev π 1 L) ∧
      IsReversibleGenerator π (tvRev π L) ∧
      powerMeanRev π ⊥ L 0 1 < powerMeanRev π (-1) L 0 1 ∧
      powerMeanRev π (-1) L 0 1 < powerMeanRev π 0 L 0 1 ∧
      powerMeanRev π 0 L 0 1 < logMeanRev π 1 L 0 1 ∧
      logMeanRev π 1 L 0 1 < powerMeanRev π ((1 / 3 : ℝ) : EReal) L 0 1 ∧
      powerMeanRev π ((1 / 3 : ℝ) : EReal) L 0 1 < powerMeanRev π 1 L 0 1 ∧
      powerMeanRev π 1 L 0 1 < powerMeanRev π ⊤ L 0 1 ∧
      tvRev π L 0 1 = 1 ∧
      tvRev π (powerMeanRev π 1 L) = 0 := by
  obtain ⟨_, hπ, hL, hpos, _, _, _⟩ := cyclicGeneratorFinThree_properties
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hL01 : cyclicGeneratorFinThree 0 1 = 2 := by
    rw [show cyclicGeneratorFinThree = Matrix.of fun x y ↦
      if x = y then -3 else if y = x + 1 then (2 : ℝ) else 1 by rfl]
    simp
  have hLπ01 : piDual (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) cyclicGeneratorFinThree 0 1 = 1 := by
    rw [piDual_of_ne _ _ h01, show cyclicGeneratorFinThree 1 0 = 1 by
      rw [show cyclicGeneratorFinThree = Matrix.of fun x y ↦
        if x = y then -3 else if y = x + 1 then (2 : ℝ) else 1 by rfl]
      simp]
    norm_num
  have hne : cyclicGeneratorFinThree 0 1 ≠
      piDual (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) cyclicGeneratorFinThree 0 1 := by
    rw [hL01, hLπ01]; norm_num
  have hp01 : 0 < cyclicGeneratorFinThree 0 1 := hpos h01
  have hpπ01 : 0 < piDual (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) cyclicGeneratorFinThree 0 1 :=
    (hpos.piDual hπ) h01
  refine ⟨fun p ↦ isPosReversibleGenerator_powerMeanRev hπ p hL hpos,
    isReversibleGenerator_cauchyMeanRev (by norm_num) one_pos (by norm_num) hπ hL,
    isPosReversibleGenerator_logMeanRev one_pos hπ hL hpos,
    isReversibleGenerator_dualPowerMeanRev 1 hπ hL,
    isReversibleGenerator_tvRev hπ hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [powerMeanRev_of_ne _ _ _ h01, powerMeanRev_of_ne _ _ _ h01]
    exact binPowerMean_strictMono_of_pos hp01 hpπ01 hne (EReal.bot_lt_coe (-1))
  · rw [powerMeanRev_of_ne _ _ _ h01, powerMeanRev_of_ne _ _ _ h01]
    exact binPowerMean_strictMono_of_pos hp01 hpπ01 hne
      (EReal.coe_lt_coe_iff.mpr (by norm_num))
  · rw [powerMeanRev_zero_of_ne hπ hL h01, logMeanRev_one_of_ne _ _ h01, hL01, hLπ01]
    have hexp : (2 : ℝ) < Real.exp (0.7 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
      norm_num at hsum; linarith
    have hlog2 : Real.log 2 < 0.7 := (Real.log_lt_iff_lt_exp two_pos).mpr hexp
    have hsqrt2 : (√2 : ℝ) < 1.42 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hneq21 : (2 : ℝ) ≠ 1 := by norm_num
    rw [Real.logarithmicMean_of_pos_ne two_pos one_pos hneq21, Real.log_one, sub_zero, mul_one,
      lt_div_iff₀ (Real.log_pos one_lt_two)]
    nlinarith [Real.log_pos one_lt_two, Real.sqrt_nonneg 2]
  · rw [logMeanRev_one_of_ne _ _ h01, powerMeanRev_of_ne _ _ _ h01]
    exact logarithmicMean_lt_binPowerMean_third hp01 hpπ01 hne
  · rw [powerMeanRev_of_ne _ _ _ h01, powerMeanRev_of_ne _ _ _ h01]
    exact binPowerMean_strictMono_of_pos hp01 hpπ01 hne
      (EReal.coe_lt_coe_iff.mpr (by norm_num))
  · rw [powerMeanRev_of_ne _ _ _ h01, powerMeanRev_of_ne _ _ _ h01]
    exact binPowerMean_strictMono_of_pos hp01 hpπ01 hne (EReal.coe_lt_top 1)
  · rw [tvRev_of_ne hπ hL h01, hL01, hLπ01]; norm_num
  · exact zeroDiagBalancingRev_eq_zero_of_reversible hπ _
      (isReversibleGenerator_powerMeanRev hπ 1 hL)
end Benchmark
end MatrixBlock2
end Papers.arxiv_2303_03650
