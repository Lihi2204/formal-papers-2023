module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RISs: Signal Modeling,
   Asymptotic Analysis, and Beamforming Design", arXiv:2301.00161 (v1),
   https://arxiv.org/abs/2301.00161v1, DOI: https://doi.org/10.1109/GLOBECOM48099.2022.10001687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00161/README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Active RIS Signal Modeling and MU-MISO Network Carriers

Core definitions, structures, `@[simp]` simplification APIs, and a concrete intended-domain
benchmark witness for active reconfigurable intelligent surface (RIS) signal modeling and
joint transmit precoding and reflect beamforming in multi-user MISO (MU-MISO) systems,
formalized from `arXiv:2301.00161v1`.

## Main declarations

* `Papers.arxiv_2301_00161.phaseShiftMatrix`: diagonal RIS phase-shift matrix
  $\mathbf{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$.
* `Papers.arxiv_2301_00161.amplificationMatrix`: diagonal active RIS amplification factor
  matrix $\mathbf{P} = \mathrm{diag}(p_1, \dots, p_N)$.
* `Papers.arxiv_2301_00161.risBeamformingMatrix`: merged RIS beamforming matrix
  $\mathbf{\Psi} = \mathrm{diag}(\bm{\psi}^{\mathrm{H}})$.
* `Papers.arxiv_2301_00161.passiveReflectedSignal`,
  `Papers.arxiv_2301_00161.activeReflectedSignal`,
  `Papers.arxiv_2301_00161.activeReflectedSignalNoStatic`: passive and active RIS reflection
  signal models (with and without static thermal noise).
* `Papers.arxiv_2301_00161.ActiveRISNetwork`,
  `Papers.arxiv_2301_00161.ActiveRISBeamforming`,
  `Papers.arxiv_2301_00161.MergedRISBeamforming`: MU-MISO network channels, power budgets,
  noise variances, and original/merged beamforming configurations.
* `Papers.arxiv_2301_00161.equivChannelConj`, `Papers.arxiv_2301_00161.equivChannel`,
  `Papers.arxiv_2301_00161.receivedSignal`, `Papers.arxiv_2301_00161.userSINR`,
  `Papers.arxiv_2301_00161.sumRate`, `Papers.arxiv_2301_00161.sumRateMerged`: effective
  BS-to-user channels, received user signal, SINR, and sum-rate objectives.
* `Papers.arxiv_2301_00161.bsPowerUsed`, `Papers.arxiv_2301_00161.risReflectPowerUsed`,
  `Papers.arxiv_2301_00161.IsFeasibleOriginal`, `Papers.arxiv_2301_00161.IsFeasibleMerged`:
  BS transmit power and active RIS reflection power constraints.
* `Papers.arxiv_2301_00161.surrogateTerm`, `Papers.arxiv_2301_00161.surrogateSumRate`:
  fractional programming surrogate objective for sum-rate maximization.
* `Papers.arxiv_2301_00161.benchmarkNetwork`,
  `Papers.arxiv_2301_00161.benchmarkBeamforming`,
  `Papers.arxiv_2301_00161.isFeasibleOriginal_benchmarkBeamforming`: concrete 4-antenna,
  4-user, 256-element active RIS benchmark witness and feasibility proof.

## Source correspondence

* Section II-A (`sec:model`, `subsec:model1`, `eqn:passive_model`): `phaseShiftMatrix`,
  `passiveReflectedSignal`.
* Section II-B (`subsec:model2`, `eqn:active_model`): `amplificationMatrix`,
  `activeReflectedSignal`, `activeReflectedSignalNoStatic`.
* Section II-C (`subsec:model3`, `eqn:signal`): `ActiveRISNetwork`, `equivChannelConj`,
  `equivChannel`, `receivedSignal`.
* Section IV (`sec:Precoding`, `eqn:problem`, `eqn:sum-rate`, `eqn:problem_6`):
  `ActiveRISBeamforming`, `MergedRISBeamforming`, `risBeamformingMatrix`, `risNoiseGainSq`,
  `userInterferencePlusNoise`, `userSINR`, `sumRate`, `sumRateMerged`, `bsPowerUsed`,
  `risReflectPowerUsed`, `IsFeasibleOriginal`, `IsFeasibleMerged`, `surrogateTerm`,
  `surrogateSumRate`.
* Section V-B (`sec:sim`, `sub:vr:2`): `benchmarkNetwork`, `benchmarkBeamforming`,
  `isFeasibleOriginal_benchmarkBeamforming`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_00161

/-! ### RIS Reflection Matrices and Signal Equations -/

/-- Diagonal phase-shift matrix $\mathbf{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots,
e^{j\theta_N})$ of an $N$-element RIS with phase shifts
$\theta : \mathrm{Fin}\ N \to \mathbb{R}$. -/
def phaseShiftMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I))

/-- Definitional unfolding of `phaseShiftMatrix`. -/
theorem phaseShiftMatrix_def {N : ℕ} (θ : Fin N → ℝ) :
    phaseShiftMatrix θ = Matrix.diagonal (fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I)) :=
  rfl

@[simp, grind =]
theorem phaseShiftMatrix_apply {N : ℕ} (θ : Fin N → ℝ) (i j : Fin N) :
    phaseShiftMatrix θ i j = if i = j then Complex.exp ((θ i : ℂ) * Complex.I) else 0 :=
  rfl

@[simp]
theorem phaseShiftMatrix_mulVec {N : ℕ} (θ : Fin N → ℝ) (x : Fin N → ℂ) (n : Fin N) :
    (phaseShiftMatrix θ).mulVec x n = Complex.exp ((θ n : ℂ) * Complex.I) * x n :=
  Matrix.mulVec_diagonal _ x n

/-- Diagonal amplification factor matrix $\mathbf{P} = \mathrm{diag}(p_1, \dots, p_N)$ of an
$N$-element active RIS with element gains $p : \mathrm{Fin}\ N \to \mathbb{R}$. -/
def amplificationMatrix {N : ℕ} (p : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ (p n : ℂ))

/-- Definitional unfolding of `amplificationMatrix`. -/
theorem amplificationMatrix_def {N : ℕ} (p : Fin N → ℝ) :
    amplificationMatrix p = Matrix.diagonal (fun n ↦ (p n : ℂ)) :=
  rfl

@[simp, grind =]
theorem amplificationMatrix_apply {N : ℕ} (p : Fin N → ℝ) (i j : Fin N) :
    amplificationMatrix p i j = if i = j then (p i : ℂ) else 0 :=
  rfl

@[simp]
theorem amplificationMatrix_mulVec {N : ℕ} (p : Fin N → ℝ) (x : Fin N → ℂ) (n : Fin N) :
    (amplificationMatrix p).mulVec x n = (p n : ℂ) * x n :=
  Matrix.mulVec_diagonal _ x n

@[simp]
theorem amplificationMatrix_zero {N : ℕ} :
    amplificationMatrix (0 : Fin N → ℝ) = 0 := by
  ext i j
  simp

@[simp]
theorem amplificationMatrix_mul_phaseShiftMatrix {N : ℕ} (p θ : Fin N → ℝ) :
    amplificationMatrix p * phaseShiftMatrix θ =
      Matrix.diagonal (fun n ↦ (p n : ℂ) * Complex.exp ((θ n : ℂ) * Complex.I)) :=
  Matrix.diagonal_mul_diagonal _ _

/-- Merged active RIS beamforming matrix $\mathbf{\Psi} = \mathrm{diag}(\bm{\psi}^{\mathrm{H}})$
parameterized by the conjugate beamforming vector $\bm{\psi} \in \mathbb{C}^N$. -/
def risBeamformingMatrix {N : ℕ} (ψ : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ star (ψ n))

/-- Definitional unfolding of `risBeamformingMatrix`. -/
theorem risBeamformingMatrix_def {N : ℕ} (ψ : Fin N → ℂ) :
    risBeamformingMatrix ψ = Matrix.diagonal (fun n ↦ star (ψ n)) :=
  rfl

@[simp, grind =]
theorem risBeamformingMatrix_apply {N : ℕ} (ψ : Fin N → ℂ) (i j : Fin N) :
    risBeamformingMatrix ψ i j = if i = j then star (ψ i) else 0 :=
  rfl

@[simp]
theorem risBeamformingMatrix_mulVec {N : ℕ} (ψ : Fin N → ℂ) (x : Fin N → ℂ) (n : Fin N) :
    (risBeamformingMatrix ψ).mulVec x n = star (ψ n) * x n :=
  Matrix.mulVec_diagonal _ x n

@[simp]
theorem risBeamformingMatrix_zero {N : ℕ} :
    risBeamformingMatrix (0 : Fin N → ℂ) = 0 := by
  ext i j
  simp

/-- Signal $\mathbf{y} = \mathbf{\Theta}\mathbf{x}$ reflected by an $N$-element passive RIS
with phase shifts $\theta$ on incident signal $\mathbf{x} \in \mathbb{C}^N$. -/
def passiveReflectedSignal {N : ℕ} (θ : Fin N → ℝ) (x : Fin N → ℂ) : Fin N → ℂ :=
  (phaseShiftMatrix θ).mulVec x

/-- Definitional unfolding of `passiveReflectedSignal`. -/
theorem passiveReflectedSignal_def {N : ℕ} (θ : Fin N → ℝ) (x : Fin N → ℂ) :
    passiveReflectedSignal θ x = (phaseShiftMatrix θ).mulVec x :=
  rfl

@[simp, grind =]
theorem passiveReflectedSignal_apply {N : ℕ} (θ : Fin N → ℝ) (x : Fin N → ℂ) (n : Fin N) :
    passiveReflectedSignal θ x n = Complex.exp ((θ n : ℂ) * Complex.I) * x n := by
  simp [passiveReflectedSignal, phaseShiftMatrix, Matrix.mulVec_diagonal]

/-- Signal $\mathbf{y} = \mathbf{P}\mathbf{\Theta}\mathbf{x} + \mathbf{P}\mathbf{\Theta}\mathbf{v}
+ \mathbf{n}_{\mathrm{s}}$ reflected and amplified by an $N$-element active RIS with amplification
factors $p$, phase shifts $\theta$, incident signal $\mathbf{x}$, dynamic noise $\mathbf{v}$,
and static noise $\mathbf{n}_{\mathrm{s}}$. -/
def activeReflectedSignal {N : ℕ} (p θ : Fin N → ℝ) (x v ns : Fin N → ℂ) : Fin N → ℂ :=
  (amplificationMatrix p * phaseShiftMatrix θ).mulVec x +
    (amplificationMatrix p * phaseShiftMatrix θ).mulVec v + ns

/-- Definitional unfolding of `activeReflectedSignal`. -/
theorem activeReflectedSignal_def {N : ℕ} (p θ : Fin N → ℝ) (x v ns : Fin N → ℂ) :
    activeReflectedSignal p θ x v ns =
      (amplificationMatrix p * phaseShiftMatrix θ).mulVec x +
        (amplificationMatrix p * phaseShiftMatrix θ).mulVec v + ns :=
  rfl

@[simp, grind =]
theorem activeReflectedSignal_apply {N : ℕ} (p θ : Fin N → ℝ) (x v ns : Fin N → ℂ)
    (n : Fin N) :
    activeReflectedSignal p θ x v ns n =
      (p n : ℂ) * Complex.exp ((θ n : ℂ) * Complex.I) * x n +
        (p n : ℂ) * Complex.exp ((θ n : ℂ) * Complex.I) * v n + ns n := by
  simp [activeReflectedSignal, Matrix.mulVec_diagonal]

/-- Active RIS reflected signal $\mathbf{y} = \mathbf{P}\mathbf{\Theta}\mathbf{x} +
\mathbf{P}\mathbf{\Theta}\mathbf{v}$ when static thermal noise $\mathbf{n}_{\mathrm{s}}$ is
neglected. -/
def activeReflectedSignalNoStatic {N : ℕ} (p θ : Fin N → ℝ) (x v : Fin N → ℂ) : Fin N → ℂ :=
  activeReflectedSignal p θ x v 0

/-- Definitional unfolding of `activeReflectedSignalNoStatic`. -/
theorem activeReflectedSignalNoStatic_def {N : ℕ} (p θ : Fin N → ℝ) (x v : Fin N → ℂ) :
    activeReflectedSignalNoStatic p θ x v = activeReflectedSignal p θ x v 0 :=
  rfl

@[simp, grind =]
theorem activeReflectedSignalNoStatic_apply {N : ℕ} (p θ : Fin N → ℝ) (x v : Fin N → ℂ)
    (n : Fin N) :
    activeReflectedSignalNoStatic p θ x v n =
      (p n : ℂ) * Complex.exp ((θ n : ℂ) * Complex.I) * x n +
        (p n : ℂ) * Complex.exp ((θ n : ℂ) * Complex.I) * v n := by
  simp [activeReflectedSignalNoStatic]

/-- Squared Euclidean norm $\|\mathbf{x}\|_2^2 = \sum_i |x_i|^2$ of a finite complex vector
$x : \iota \to \mathbb{C}$. -/
def euclideanNormSq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ :=
  ∑ i, ‖x i‖ ^ 2

/-- Definitional unfolding of `euclideanNormSq`. -/
theorem euclideanNormSq_def {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    euclideanNormSq x = ∑ i, ‖x i‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem euclideanNormSq_zero {ι : Type*} [Fintype ι] :
    euclideanNormSq (0 : ι → ℂ) = 0 := by
  simp [euclideanNormSq]

/-- Nonnegativity of `euclideanNormSq x` for any finite complex vector `x`. -/
theorem euclideanNormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    0 ≤ euclideanNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### MU-MISO Network and Beamforming Carriers -/

/-- Downlink MU-MISO communication network aided by an active RIS, with $M$ BS antennas,
$K$ single-antenna users, and $N$ active RIS elements. -/
@[ext]
structure ActiveRISNetwork (M K N : ℕ) where
  /-- BS-to-RIS channel matrix $\mathbf{G} \in \mathbb{C}^{N \times M}$. -/
  G : Matrix (Fin N) (Fin M) ℂ
  /-- Direct BS-to-user channel vectors $\mathbf{h}_k \in \mathbb{C}^M$ for each user $k$. -/
  h : Fin K → Fin M → ℂ
  /-- RIS-to-user channel vectors $\mathbf{f}_k \in \mathbb{C}^N$ for each user $k$. -/
  f : Fin K → Fin N → ℂ
  /-- Active RIS dynamic thermal noise variance $\sigma_v^2 \ge 0$. -/
  σvSq : ℝ
  /-- User AWGN noise variance $\sigma^2 > 0$. -/
  σSq : ℝ
  /-- Maximum BS transmit power budget $P_{\mathrm{BS}}^{\max} \ge 0$. -/
  pBSMax : ℝ
  /-- Maximum active RIS reflection power budget $P_{\mathrm{A}}^{\max} \ge 0$. -/
  pAMax : ℝ
  /-- Nonnegativity of the active RIS dynamic noise variance $\sigma_v^2$. -/
  σvSq_nonneg : 0 ≤ σvSq
  /-- Strict positivity of the user AWGN noise variance $\sigma^2$. -/
  σSq_pos : 0 < σSq
  /-- Nonnegativity of the BS transmit power budget $P_{\mathrm{BS}}^{\max}$. -/
  pBSMax_nonneg : 0 ≤ pBSMax
  /-- Nonnegativity of the active RIS reflection power budget $P_{\mathrm{A}}^{\max}$. -/
  pAMax_nonneg : 0 ≤ pAMax

/-- Joint BS transmit precoding and active RIS amplification/phase-shift configuration
$(\mathbf{w}, \mathbf{p}, \bm{\theta})$. -/
@[ext]
structure ActiveRISBeamforming (M K N : ℕ) where
  /-- BS transmit precoding vectors $\mathbf{w}_k \in \mathbb{C}^M$ for each user $k$. -/
  w : Fin K → Fin M → ℂ
  /-- Active RIS element amplification factors $p_n \in \mathbb{R}$. -/
  p : Fin N → ℝ
  /-- Active RIS element phase shifts $\theta_n \in \mathbb{R}$. -/
  θ : Fin N → ℝ

/-- Merged BS transmit precoding and complex RIS beamforming configuration $(\mathbf{w}, \bm{\psi})$
where $\mathbf{\Psi} = \mathrm{diag}(\bm{\psi}^{\mathrm{H}})$. -/
@[ext]
structure MergedRISBeamforming (M K N : ℕ) where
  /-- BS transmit precoding vectors $\mathbf{w}_k \in \mathbb{C}^M$ for each user $k$. -/
  w : Fin K → Fin M → ℂ
  /-- Vectorized conjugate RIS beamforming vector $\bm{\psi} \in \mathbb{C}^N$. -/
  ψ : Fin N → ℂ

/-- Convert an original active RIS beamforming configuration $(\mathbf{w}, \mathbf{p}, \bm{\theta})$
into its merged form $(\mathbf{w}, \bm{\psi})$ with $\psi_n = (p_n e^{j\theta_n})^*$. -/
def ActiveRISBeamforming.toMerged {M K N : ℕ} (bf : ActiveRISBeamforming M K N) :
    MergedRISBeamforming M K N where
  w := bf.w
  ψ := fun n ↦ star ((bf.p n : ℂ) * Complex.exp ((bf.θ n : ℂ) * Complex.I))

@[simp]
theorem ActiveRISBeamforming.toMerged_w {M K N : ℕ} (bf : ActiveRISBeamforming M K N) :
    bf.toMerged.w = bf.w :=
  rfl

@[simp]
theorem ActiveRISBeamforming.toMerged_ψ {M K N : ℕ} (bf : ActiveRISBeamforming M K N)
    (n : Fin N) :
    bf.toMerged.ψ n = star ((bf.p n : ℂ) * Complex.exp ((bf.θ n : ℂ) * Complex.I)) :=
  rfl

@[simp]
theorem risBeamformingMatrix_toMerged {M K N : ℕ} (bf : ActiveRISBeamforming M K N) :
    risBeamformingMatrix bf.toMerged.ψ = amplificationMatrix bf.p * phaseShiftMatrix bf.θ := by
  rw [risBeamformingMatrix_def, amplificationMatrix_mul_phaseShiftMatrix]
  congr 1
  ext n
  simp

/-! ### Effective Channels, Received Signal, SINR, Sum-Rate, and Constraints -/

/-- Conjugate-transpose equivalent BS-to-user channel row vector
$\bar{\mathbf{h}}_k^{\mathrm{H}} = \mathbf{h}_k^{\mathrm{H}} +
\mathbf{f}_k^{\mathrm{H}} \mathbf{\Psi} \mathbf{G}$ for user $k$. -/
def equivChannelConj {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : Fin M → ℂ :=
  fun m ↦ star (net.h k m) +
    ∑ n : Fin N, star (net.f k n) * (Ψ.mulVec (fun r ↦ net.G r m)) n

/-- Definitional unfolding of `equivChannelConj`. -/
theorem equivChannelConj_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    equivChannelConj net Ψ k =
      fun m ↦ star (net.h k m) +
        ∑ n : Fin N, star (net.f k n) * (Ψ.mulVec (fun r ↦ net.G r m)) n :=
  rfl

@[simp]
theorem equivChannelConj_apply {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) (m : Fin M) :
    equivChannelConj net Ψ k m =
      star (net.h k m) +
        ∑ n : Fin N,
          star (net.f k n) * (Ψ.mulVec (fun r ↦ net.G r m)) n :=
  rfl

/-- Equivalent BS-to-user channel column vector
$\bar{\mathbf{h}}_k = \mathbf{h}_k +
\mathbf{G}^{\mathrm{H}} \mathbf{\Psi}^{\mathrm{H}} \mathbf{f}_k$ for user $k$. -/
def equivChannel {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : Fin M → ℂ :=
  fun m ↦ star (equivChannelConj net Ψ k m)

/-- Definitional unfolding of `equivChannel`. -/
theorem equivChannel_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    equivChannel net Ψ k = fun m ↦ star (equivChannelConj net Ψ k m) :=
  rfl

@[simp]
theorem equivChannel_apply {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) (m : Fin M) :
    equivChannel net Ψ k m = star (equivChannelConj net Ψ k m) :=
  rfl

/-- Entrywise conjugate relation between `equivChannel` and `equivChannelConj`. -/
theorem star_equivChannel_eq {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) (m : Fin M) :
    star (equivChannel net Ψ k m) = equivChannelConj net Ψ k m :=
  star_star _

/-- Specialization of `equivChannelConj` to a diagonal RIS beamforming matrix
$\mathbf{\Psi} = \mathrm{diag}(d)$. -/
theorem equivChannelConj_diagonal {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (d : Fin N → ℂ) (k : Fin K) (m : Fin M) :
    equivChannelConj net (Matrix.diagonal d) k m =
      star (net.h k m) + ∑ n : Fin N, star (net.f k n) * d n * net.G n m := by
  simp [Matrix.mulVec_diagonal, mul_assoc]

/-- Baseband signal $r_k \in \mathbb{C}$ received at user $k$ given transmitted symbols
$s : \mathrm{Fin}\ K \to \mathbb{C}$, active RIS dynamic noise $v : \mathrm{Fin}\ N \to \mathbb{C}$,
and user AWGN $z : \mathrm{Fin}\ K \to \mathbb{C}$. -/
def receivedSignal {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) (s : Fin K → ℂ) (v : Fin N → ℂ)
    (z : Fin K → ℂ) (k : Fin K) : ℂ :=
  let Ψ := amplificationMatrix bf.p * phaseShiftMatrix bf.θ
  dotProduct (equivChannelConj net Ψ k) (∑ j : Fin K, s j • bf.w j) +
    dotProduct (fun n ↦ star (net.f k n)) (Ψ.mulVec v) + z k

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) (s : Fin K → ℂ) (v : Fin N → ℂ)
    (z : Fin K → ℂ) (k : Fin K) :
    receivedSignal net bf s v z k =
      dotProduct (equivChannelConj net (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k)
          (∑ j : Fin K, s j • bf.w j) +
        dotProduct (fun n ↦ star (net.f k n))
          ((amplificationMatrix bf.p * phaseShiftMatrix bf.θ).mulVec v) + z k :=
  rfl

/-- Expansion of `receivedSignal` into per-user signal contributions, active RIS dynamic noise,
and user AWGN. -/
theorem receivedSignal_eq {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) (s : Fin K → ℂ) (v : Fin N → ℂ)
    (z : Fin K → ℂ) (k : Fin K) :
    receivedSignal net bf s v z k =
      (∑ j : Fin K,
          dotProduct (equivChannelConj net (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k)
            (bf.w j) * s j) +
        (∑ n : Fin N,
          star (net.f k n) * (bf.p n : ℂ) * Complex.exp ((bf.θ n : ℂ) * Complex.I) * v n) +
        z k := by
  rw [receivedSignal_def, dotProduct_sum]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    amplificationMatrix_mul_phaseShiftMatrix, Matrix.mulVec_diagonal, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Squared Euclidean norm $\|\mathbf{f}_k^{\mathrm{H}} \mathbf{\Psi}\|_2^2$ of the active RIS
noise amplification vector at user $k$. -/
def risNoiseGainSq {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : ℝ :=
  ∑ n : Fin N, ‖∑ r : Fin N, star (net.f k r) * Ψ r n‖ ^ 2

/-- Definitional unfolding of `risNoiseGainSq`. -/
theorem risNoiseGainSq_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    risNoiseGainSq net Ψ k = ∑ n : Fin N, ‖∑ r : Fin N, star (net.f k r) * Ψ r n‖ ^ 2 :=
  rfl

/-- Nonnegativity of `risNoiseGainSq net Ψ k`. -/
theorem risNoiseGainSq_nonneg {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    0 ≤ risNoiseGainSq net Ψ k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem risNoiseGainSq_diagonal {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (d : Fin N → ℂ) (k : Fin K) :
    risNoiseGainSq net (Matrix.diagonal d) k = ∑ n : Fin N, ‖net.f k n‖ ^ 2 * ‖d n‖ ^ 2 := by
  simp only [risNoiseGainSq, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, norm_mul, norm_star, mul_pow]

/-- Total multi-user interference plus active RIS dynamic noise plus user AWGN power at user $k$:
$\sum_{j \ne k} |\bar{\mathbf{h}}_k^{\mathrm{H}} \mathbf{w}_j|^2 +
\|\mathbf{f}_k^{\mathrm{H}} \mathbf{\Psi}\|_2^2 \sigma_v^2 + \sigma^2$. -/
def userInterferencePlusNoise {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : ℝ :=
  (∑ j ∈ Finset.univ.erase k, ‖dotProduct (equivChannelConj net Ψ k) (w j)‖ ^ 2) +
    risNoiseGainSq net Ψ k * net.σvSq + net.σSq

/-- Definitional unfolding of `userInterferencePlusNoise`. -/
theorem userInterferencePlusNoise_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    userInterferencePlusNoise net w Ψ k =
      (∑ j ∈ Finset.univ.erase k, ‖dotProduct (equivChannelConj net Ψ k) (w j)‖ ^ 2) +
        risNoiseGainSq net Ψ k * net.σvSq + net.σSq :=
  rfl

/-- Strict positivity of `userInterferencePlusNoise net w Ψ k` for any precoding `w` and
RIS beamforming matrix `Ψ`. -/
theorem userInterferencePlusNoise_pos {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    0 < userInterferencePlusNoise net w Ψ k := by
  rw [userInterferencePlusNoise_def]
  refine add_pos_of_nonneg_of_pos (add_nonneg ?_ ?_) net.σSq_pos
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact mul_nonneg (risNoiseGainSq_nonneg net Ψ k) net.σvSq_nonneg

/-- Nonnegativity of `userInterferencePlusNoise net w Ψ k`. -/
theorem userInterferencePlusNoise_nonneg {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    0 ≤ userInterferencePlusNoise net w Ψ k :=
  (userInterferencePlusNoise_pos net w Ψ k).le

/-- Signal-to-interference-plus-noise ratio (SINR) $\gamma_k$ at user $k$. -/
def userSINR {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) : ℝ :=
  ‖dotProduct (equivChannelConj net Ψ k) (w k)‖ ^ 2 / userInterferencePlusNoise net w Ψ k

/-- Definitional unfolding of `userSINR`. -/
theorem userSINR_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    userSINR net w Ψ k =
      ‖dotProduct (equivChannelConj net Ψ k) (w k)‖ ^ 2 / userInterferencePlusNoise net w Ψ k :=
  rfl

/-- Nonnegativity of `userSINR net w Ψ k`. -/
theorem userSINR_nonneg {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    0 ≤ userSINR net w Ψ k :=
  div_nonneg (sq_nonneg _) (userInterferencePlusNoise_nonneg net w Ψ k)

/-- Achievable downlink sum-rate $R_{\mathrm{sum}}(\mathbf{w}, \mathbf{P}, \mathbf{\Theta}) =
\sum_{k=1}^K \log_2(1 + \gamma_k)$ in bps/Hz for an original active RIS beamforming design. -/
def sumRate {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) : ℝ :=
  ∑ k : Fin K,
    Real.logb 2 (1 + userSINR net bf.w (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k)

/-- Definitional unfolding of `sumRate`. -/
theorem sumRate_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) :
    sumRate net bf =
      ∑ k : Fin K,
        Real.logb 2 (1 + userSINR net bf.w (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k) :=
  rfl

/-- Nonnegativity of `sumRate net bf`. -/
theorem sumRate_nonneg {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) :
    0 ≤ sumRate net bf := by
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hsinr := userSINR_nonneg net bf.w (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) k
  exact Real.logb_nonneg (by norm_num) (by linarith)

/-- Achievable downlink sum-rate $R_{\mathrm{sum}}(\mathbf{w}, \mathbf{\Psi}) =
\sum_{k=1}^K \log_2(1 + \gamma_k)$ in bps/Hz for a merged RIS beamforming design. -/
def sumRateMerged {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) : ℝ :=
  ∑ k : Fin K, Real.logb 2 (1 + userSINR net mb.w (risBeamformingMatrix mb.ψ) k)

/-- Definitional unfolding of `sumRateMerged`. -/
theorem sumRateMerged_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) :
    sumRateMerged net mb =
      ∑ k : Fin K, Real.logb 2 (1 + userSINR net mb.w (risBeamformingMatrix mb.ψ) k) :=
  rfl

/-- Nonnegativity of `sumRateMerged net mb`. -/
theorem sumRateMerged_nonneg {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) :
    0 ≤ sumRateMerged net mb := by
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hsinr := userSINR_nonneg net mb.w (risBeamformingMatrix mb.ψ) k
  exact Real.logb_nonneg (by norm_num) (by linarith)

@[simp]
theorem sumRate_eq_sumRateMerged {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) :
    sumRate net bf = sumRateMerged net bf.toMerged := by
  simp [sumRate, sumRateMerged]

/-- Total BS transmit power $\sum_{k=1}^K \|\mathbf{w}_k\|_2^2$. -/
def bsPowerUsed {M K : ℕ} (w : Fin K → Fin M → ℂ) : ℝ :=
  ∑ k : Fin K, euclideanNormSq (w k)

/-- Definitional unfolding of `bsPowerUsed`. -/
theorem bsPowerUsed_def {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    bsPowerUsed w = ∑ k : Fin K, euclideanNormSq (w k) :=
  rfl

/-- Nonnegativity of `bsPowerUsed w`. -/
theorem bsPowerUsed_nonneg {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    0 ≤ bsPowerUsed w :=
  Finset.sum_nonneg fun _ _ ↦ euclideanNormSq_nonneg _

@[simp]
theorem bsPowerUsed_zero {M K : ℕ} :
    bsPowerUsed (0 : Fin K → Fin M → ℂ) = 0 := by
  simp [bsPowerUsed]

/-- Total active RIS reflection power $\sum_{k=1}^K \|\mathbf{\Psi}\mathbf{G}\mathbf{w}_k\|_2^2
+ \|\mathbf{\Psi}\|_F^2 \sigma_v^2$. -/
def risReflectPowerUsed {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ k : Fin K, euclideanNormSq (Ψ.mulVec (net.G.mulVec (w k)))) +
    (∑ i : Fin N, ∑ j : Fin N, ‖Ψ i j‖ ^ 2) * net.σvSq

/-- Definitional unfolding of `risReflectPowerUsed`. -/
theorem risReflectPowerUsed_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    risReflectPowerUsed net w Ψ =
      (∑ k : Fin K, euclideanNormSq (Ψ.mulVec (net.G.mulVec (w k)))) +
        (∑ i : Fin N, ∑ j : Fin N, ‖Ψ i j‖ ^ 2) * net.σvSq :=
  rfl

/-- Nonnegativity of `risReflectPowerUsed net w Ψ`. -/
theorem risReflectPowerUsed_nonneg {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (Ψ : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ risReflectPowerUsed net w Ψ := by
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ euclideanNormSq_nonneg _) ?_
  refine mul_nonneg ?_ net.σvSq_nonneg
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem risReflectPowerUsed_zero {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) :
    risReflectPowerUsed net w 0 = 0 := by
  simp [risReflectPowerUsed]

@[simp]
theorem risReflectPowerUsed_diagonal {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (w : Fin K → Fin M → ℂ) (d : Fin N → ℂ) :
    risReflectPowerUsed net w (Matrix.diagonal d) =
      (∑ k : Fin K, euclideanNormSq (fun n ↦ d n * (net.G.mulVec (w k)) n)) +
        (∑ n : Fin N, ‖d n‖ ^ 2) * net.σvSq := by
  simp only [risReflectPowerUsed, euclideanNormSq, Matrix.mulVec_diagonal, Matrix.diagonal_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [hij.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Feasibility predicate for an original active RIS beamforming design
$(\mathbf{w}, \mathbf{p}, \bm{\theta})$, enforcing the BS transmit power constraint $\mathrm{C}_1$
and the active RIS reflection power constraint $\mathrm{C}_2$. -/
def IsFeasibleOriginal {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) : Prop :=
  bsPowerUsed bf.w ≤ net.pBSMax ∧
    risReflectPowerUsed net bf.w (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) ≤ net.pAMax

/-- Definitional unfolding of `IsFeasibleOriginal`. -/
theorem isFeasibleOriginal_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) :
    IsFeasibleOriginal net bf ↔
      bsPowerUsed bf.w ≤ net.pBSMax ∧
        risReflectPowerUsed net bf.w (amplificationMatrix bf.p * phaseShiftMatrix bf.θ) ≤
          net.pAMax :=
  Iff.rfl

/-- Feasibility predicate for a merged RIS beamforming design $(\mathbf{w}, \bm{\psi})$,
enforcing the BS transmit power constraint $\mathrm{C}_1$ and the active RIS reflection power
constraint $\mathrm{C}_2$. -/
def IsFeasibleMerged {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) : Prop :=
  bsPowerUsed mb.w ≤ net.pBSMax ∧
    risReflectPowerUsed net mb.w (risBeamformingMatrix mb.ψ) ≤ net.pAMax

/-- Definitional unfolding of `IsFeasibleMerged`. -/
theorem isFeasibleMerged_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) :
    IsFeasibleMerged net mb ↔
      bsPowerUsed mb.w ≤ net.pBSMax ∧
        risReflectPowerUsed net mb.w (risBeamformingMatrix mb.ψ) ≤ net.pAMax :=
  Iff.rfl

@[simp]
theorem isFeasibleOriginal_iff_isFeasibleMerged {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) :
    IsFeasibleOriginal net bf ↔ IsFeasibleMerged net bf.toMerged := by
  simp [IsFeasibleOriginal, IsFeasibleMerged]

/-- Zero-power beamforming configuration `⟨0, 0, 0⟩` is always feasible on any
`ActiveRISNetwork`. -/
theorem isFeasibleOriginal_zero {M K N : ℕ} (net : ActiveRISNetwork M K N) :
    IsFeasibleOriginal net ⟨0, 0, 0⟩ := by
  simp [IsFeasibleOriginal, net.pBSMax_nonneg, net.pAMax_nonneg]

/-- Zero-power merged beamforming configuration `⟨0, 0⟩` is always feasible on any
`ActiveRISNetwork`. -/
theorem isFeasibleMerged_zero {M K N : ℕ} (net : ActiveRISNetwork M K N) :
    IsFeasibleMerged net ⟨0, 0⟩ := by
  simp [IsFeasibleMerged, net.pBSMax_nonneg, net.pAMax_nonneg]

/-- Per-user quadratic surrogate term $g(\mathbf{w}, \mathbf{\Psi}, \rho_k, \varpi_k)$ in the
fractional programming reformulation of the sum-rate maximization problem. -/
def surrogateTerm {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ρk : ℝ) (ϖk : ℂ) (k : Fin K) : ℝ :=
  let Ψ := risBeamformingMatrix mb.ψ
  let hBarConj := equivChannelConj net Ψ k
  2 * Real.sqrt (1 + ρk) * (star ϖk * dotProduct hBarConj (mb.w k)).re -
    ‖ϖk‖ ^ 2 * ((∑ j : Fin K, ‖dotProduct hBarConj (mb.w j)‖ ^ 2) +
      risNoiseGainSq net Ψ k * net.σvSq + net.σSq)

/-- Definitional unfolding of `surrogateTerm`. -/
theorem surrogateTerm_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ρk : ℝ) (ϖk : ℂ) (k : Fin K) :
    surrogateTerm net mb ρk ϖk k =
      2 * Real.sqrt (1 + ρk) *
          (star ϖk * dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)).re -
        ‖ϖk‖ ^ 2 *
          ((∑ j : Fin K,
              ‖dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w j)‖ ^ 2) +
            risNoiseGainSq net (risBeamformingMatrix mb.ψ) k * net.σvSq + net.σSq) :=
  rfl

/-- Rewriting `surrogateTerm` by separating user $k$'s desired signal power from
`userInterferencePlusNoise`. -/
theorem surrogateTerm_eq_interferencePlusNoise {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ρk : ℝ) (ϖk : ℂ) (k : Fin K) :
    surrogateTerm net mb ρk ϖk k =
      2 * Real.sqrt (1 + ρk) *
          (star ϖk * dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)).re -
        ‖ϖk‖ ^ 2 *
          (‖dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)‖ ^ 2 +
            userInterferencePlusNoise net mb.w (risBeamformingMatrix mb.ψ) k) := by
  rw [surrogateTerm_def, userInterferencePlusNoise_def]
  have hsum :
      (∑ j : Fin K,
          ‖dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w j)‖ ^ 2) =
        ‖dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase k,
            ‖dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w j)‖ ^ 2 :=
    (Finset.add_sum_erase Finset.univ
      (fun j ↦ ‖dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w j)‖ ^ 2)
      (Finset.mem_univ k)).symm
  rw [hsum]
  ring

/-- Surrogate sum-rate objective $R_{\mathrm{sum}}'(\mathbf{w}, \mathbf{\Psi}, \bm{\rho},
\bm{\varpi})$ in the fractional programming reformulation of the active RIS sum-rate
maximization problem. -/
def surrogateSumRate {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) : ℝ :=
  (∑ k : Fin K, Real.log (1 + ρ k)) - (∑ k : Fin K, ρ k) +
    ∑ k : Fin K, surrogateTerm net mb (ρ k) (ϖ k) k

/-- Definitional unfolding of `surrogateSumRate`. -/
theorem surrogateSumRate_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) :
    surrogateSumRate net mb ρ ϖ =
      (∑ k : Fin K, Real.log (1 + ρ k)) - (∑ k : Fin K, ρ k) +
        ∑ k : Fin K, surrogateTerm net mb (ρ k) (ϖ k) k :=
  rfl

/-! ### Concrete Intended-Domain Benchmark Witness -/

private lemma norm_exp_ofReal_mul_I (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by
  have hmul :
      Complex.exp ((x : ℂ) * Complex.I) *
        starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_conj]
    simp [← Complex.exp_add]
  have hns : Complex.normSq (Complex.exp ((x : ℂ) * Complex.I)) = 1 := by
    have hre := congrArg Complex.re hmul
    simpa [Complex.mul_conj] using hre
  have hsq : ‖Complex.exp ((x : ℂ) * Complex.I)‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, hns]
  nlinarith [norm_nonneg (Complex.exp ((x : ℂ) * Complex.I))]

private lemma norm_exp_nat_mul_I (n : ℕ) :
    ‖Complex.exp ((n : ℂ) * Complex.I)‖ = 1 := by
  simpa using norm_exp_ofReal_mul_I (n : ℝ)

/-- Concrete 4-antenna BS, 4-user, 256-element active RIS MU-MISO benchmark network with
non-zero complex channels, $-70\text{ dBm}$ ($10^{-10}\text{ W}$) noise variances, and
$1\text{ W}$ BS and active RIS power budgets. -/
def benchmarkNetwork : ActiveRISNetwork 4 4 256 where
  G := Matrix.of fun n m ↦
    ((1 : ℂ) / 1000) * Complex.exp ((((n : ℕ) + (m : ℕ) : ℕ) : ℝ) * Complex.I)
  h := fun k m ↦
    ((1 : ℂ) / 10000) * Complex.exp ((((k : ℕ) + (m : ℕ) : ℕ) : ℝ) * Complex.I)
  f := fun k n ↦
    ((1 : ℂ) / 1000) * Complex.exp ((((k : ℕ) + (n : ℕ) : ℕ) : ℝ) * Complex.I)
  σvSq := 1 / 10 ^ 10
  σSq := 1 / 10 ^ 10
  pBSMax := 1
  pAMax := 1
  σvSq_nonneg := by norm_num
  σSq_pos := by norm_num
  pBSMax_nonneg := by norm_num
  pAMax_nonneg := by norm_num

/-- Active RIS dynamic thermal noise variance `1 / 10 ^ 10` of `benchmarkNetwork`. -/
@[simp]
theorem benchmarkNetwork_σvSq : benchmarkNetwork.σvSq = 1 / 10 ^ 10 :=
  rfl

/-- Concrete active RIS beamforming configuration on `benchmarkNetwork` with full-power
unit-modulus precoding, $6\text{ dB}$ ($p_n = 2$) active amplification, and linear phase shifts. -/
def benchmarkBeamforming : ActiveRISBeamforming 4 4 256 where
  w := fun k m ↦
    ((1 : ℂ) / 4) * Complex.exp ((((k : ℕ) * (m : ℕ) : ℕ) : ℝ) * Complex.I)
  p := fun _ ↦ 2
  θ := fun n ↦ -((n : ℕ) : ℝ)

/-- Feasibility of `benchmarkBeamforming` on `benchmarkNetwork` under both the BS transmit
power constraint and the active RIS reflection power constraint. -/
theorem isFeasibleOriginal_benchmarkBeamforming :
    IsFeasibleOriginal benchmarkNetwork benchmarkBeamforming := by
  rw [isFeasibleOriginal_def]
  have hwNorm : ∀ k m : Fin 4, ‖benchmarkBeamforming.w k m‖ = 1 / 4 := by
    intro k m
    dsimp [benchmarkBeamforming]
    rw [norm_mul, norm_exp_nat_mul_I, mul_one]
    norm_num
  have hGNorm : ∀ n : Fin 256, ∀ m : Fin 4, ‖benchmarkNetwork.G n m‖ = 1 / 1000 := by
    intro n m
    dsimp [benchmarkNetwork]
    rw [norm_mul, norm_exp_nat_mul_I, mul_one]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [bsPowerUsed_def]
    have huser : ∀ k : Fin 4, euclideanNormSq (benchmarkBeamforming.w k) = 1 / 4 := by
      intro k
      rw [euclideanNormSq_def]
      simp [hwNorm k]
      norm_num
    simp [huser]
    rfl
  · rw [amplificationMatrix_mul_phaseShiftMatrix, risReflectPowerUsed_diagonal]
    set d : Fin 256 → ℂ := fun n ↦
      (benchmarkBeamforming.p n : ℂ) * Complex.exp ((benchmarkBeamforming.θ n : ℂ) * Complex.I)
    have hdNorm : ∀ n : Fin 256, ‖d n‖ = 2 := by
      intro n
      dsimp [d, benchmarkBeamforming]
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
      norm_num
    have hGwNorm : ∀ k : Fin 4, ∀ n : Fin 256,
        ‖(benchmarkNetwork.G.mulVec (benchmarkBeamforming.w k)) n‖ ≤ 1 / 1000 := by
      intro k n
      rw [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, hGNorm n, hwNorm k]
      simp
      norm_num
    have hRefUser : ∀ k : Fin 4,
        euclideanNormSq (fun n ↦ d n * (benchmarkNetwork.G.mulVec (benchmarkBeamforming.w k)) n) ≤
          256 * (1 / 500 : ℝ) ^ 2 := by
      intro k
      rw [euclideanNormSq_def]
      refine (Finset.sum_le_card_nsmul Finset.univ _ ((1 / 500 : ℝ) ^ 2) fun n _ ↦ ?_).trans
        (by simp)
      rw [norm_mul, hdNorm n]
      have h1 : 0 ≤ 2 * ‖(benchmarkNetwork.G.mulVec (benchmarkBeamforming.w k)) n‖ := by positivity
      have h2 : 2 * ‖(benchmarkNetwork.G.mulVec (benchmarkBeamforming.w k)) n‖ ≤ 1 / 500 := by
        linarith [hGwNorm k n]
      exact pow_le_pow_left₀ h1 h2 2
    have hSum1 :
        (∑ k : Fin 4,
            euclideanNormSq
              (fun n ↦ d n * (benchmarkNetwork.G.mulVec (benchmarkBeamforming.w k)) n)) ≤
          4 * (256 * (1 / 500 : ℝ) ^ 2) :=
      (Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ ↦ hRefUser k).trans (by simp)
    have hSum2 : (∑ n : Fin 256, ‖d n‖ ^ 2) * benchmarkNetwork.σvSq = 1024 / 10 ^ 10 := by
      simp [hdNorm, benchmarkNetwork]
      norm_num
    have hPMax : benchmarkNetwork.pAMax = 1 := rfl
    linarith

end Papers.arxiv_2301_00161
