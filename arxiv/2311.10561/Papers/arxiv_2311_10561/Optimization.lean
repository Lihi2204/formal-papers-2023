module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Marco Di Renzo, Bruno Clerckx, "A Universal Framework for Multiport Network Analysis of
   Reconfigurable Intelligent Surfaces", arXiv:2311.10561 (v2),
   https://arxiv.org/abs/2311.10561. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10561.Defs
public import Papers.arxiv_2311_10561.Architectures
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases

/-!
# RIS-Aided MIMO Power Optimization in Z-, Y-, and S-Parameters

Formalizes Sections VI-B through VI-D (`sec:opt-z`, `sec:opt-y`, `sec:opt-s`, `main.tex`
lines 1148–1279) and the uncoupled channel-equivalence observations from Section VII
(`main.tex:1307, 1310`) of *A Universal Framework for Multiport Network Analysis of
Reconfigurable Intelligent Surfaces* (`arXiv:2311.10561v2`), all proved under standard Lean
axioms.

## Main declarations

- `mimoTxSignal`, `mimoRxSignal`, `mimoCombinedSignal`, `mimoPower`,
  `integral_norm_sq_mimoCombinedSignal`: MIMO signal model and received power `P_R = P_T |g H w|^2`.
- `dominantSingularValue`, `dominantRightSingularVec`, `dominantLeftSingularVec`,
  `mimoPower_le_mimoPower_dominantSingularVec`, `mimoPower_unit_sup_eq`: singular-vector global
  optimality over unit precoders and combiners.
- `effDirectChannel`, `effOutChannel`, `effInChannel`, `effectiveChannel{Z,Y,S}`,
  `IsStrictlyPassiveImpedance`, `mimoPower_effectiveChannel{Z,Y,S}_le`: effective-channel
  reductions (`eq:PR-z2`, `eq:PR-y2`, `eq:PR-s2`) and uniform power upper bounds.
- `effectiveChannelY_eq_effectiveChannelZ_of_mappings`,
  `effectiveChannelS_eq_effectiveChannelZ_of_mappings`: algebraic equivalence of the three
  optimization effective channels in the absence of mutual coupling (`Z_II = Z₀ I`,
  `main.tex:1307, 1310`).
- `alternatingOpt_tendsto`, `alternatingOpt{Z,Y,S}_tendsto`, `optimization_nonvacuity_witness`:
  monotone-bounded convergence of the three alternating optimization algorithms and joint
  non-vacuity witness.

## Source correspondence

- `main.tex`, Sections VI-B through VI-D (`sec:opt-z`, `sec:opt-y`, `sec:opt-s`,
  lines 1148–1279), equations `eq:PR-z`–`eq:PR-s2` (lines 1173–1267), and Section VII
  observations (`main.tex:1307, 1310`).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_10561
open Matrix
open scoped InnerProductSpace Topology

/-! ### 1. MIMO Signal Model and Received Power -/
section SignalModel

/-- Transmitted MIMO signal vector `v_T = w s` from precoder `w` and symbol `s`. -/
def mimoTxSignal {ιT : Type*} (w : ιT → ℂ) (s : ℂ) : ιT → ℂ := s • w
theorem mimoTxSignal_def {ιT : Type*} (w : ιT → ℂ) (s : ℂ) :
    mimoTxSignal w s = s • w := by rfl

/-- Received MIMO signal vector `v_R = H v_T`. -/
def mimoRxSignal {ιT ιR : Type*} [Fintype ιT] (H : Matrix ιR ιT ℂ) (v_T : ιT → ℂ) : ιR → ℂ :=
  H *ᵥ v_T
theorem mimoRxSignal_def {ιT ιR : Type*} [Fintype ιT] (H : Matrix ιR ιT ℂ) (v_T : ιT → ℂ) :
    mimoRxSignal H v_T = H *ᵥ v_T := by rfl

/-- Combined scalar detection signal `z = g v_R`. -/
def mimoCombinedSignal {ιR : Type*} [Fintype ιR] (g : ιR → ℂ) (v_R : ιR → ℂ) : ℂ := g ⬝ᵥ v_R
theorem mimoCombinedSignal_def {ιR : Type*} [Fintype ιR] (g : ιR → ℂ) (v_R : ιR → ℂ) :
    mimoCombinedSignal g v_R = g ⬝ᵥ v_R := by rfl

variable {ιT ιR : Type*} [Fintype ιT] [Fintype ιR]

/-- Received signal power `P_R = P_T |g H w|^2`. -/
def mimoPower (P_T : ℝ) (g : ιR → ℂ) (H : Matrix ιR ιT ℂ) (w : ιT → ℂ) : ℝ :=
  P_T * ‖g ⬝ᵥ (H *ᵥ w)‖ ^ 2
theorem mimoPower_def (P_T : ℝ) (g : ιR → ℂ) (H : Matrix ιR ιT ℂ) (w : ιT → ℂ) :
    mimoPower P_T g H w = P_T * ‖g ⬝ᵥ (H *ᵥ w)‖ ^ 2 := by rfl

theorem mimoPower_nonneg {P_T : ℝ} (hPT : 0 ≤ P_T) (g : ιR → ℂ) (H : Matrix ιR ιT ℂ)
    (w : ιT → ℂ) : 0 ≤ mimoPower P_T g H w := mul_nonneg hPT (sq_nonneg _)

theorem mimoCombinedSignal_mimoRxSignal_mimoTxSignal (g : ιR → ℂ) (H : Matrix ιR ιT ℂ)
    (w : ιT → ℂ) (s : ℂ) :
    mimoCombinedSignal g (mimoRxSignal H (mimoTxSignal w s)) = s * (g ⬝ᵥ (H *ᵥ w)) := by
  simp [mimoCombinedSignal, mimoRxSignal, mimoTxSignal, mulVec_smul, dotProduct_smul]

/-- Stochastic symbol expectation identity: `E[|z|^2] = P_T |g H w|^2` when `E[|s|^2] = P_T`. -/
theorem integral_norm_sq_mimoCombinedSignal {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {s : Ω → ℂ} {P_T : ℝ}
    (hs : MeasureTheory.Integrable (fun ω ↦ ‖s ω‖ ^ 2) μ) (hPT : ∫ ω, ‖s ω‖ ^ 2 ∂μ = P_T)
    (g : ιR → ℂ) (H : Matrix ιR ιT ℂ) (w : ιT → ℂ) :
    MeasureTheory.Integrable
        (fun ω ↦ ‖mimoCombinedSignal g (mimoRxSignal H (mimoTxSignal w (s ω)))‖ ^ 2) μ ∧
      ∫ ω, ‖mimoCombinedSignal g (mimoRxSignal H (mimoTxSignal w (s ω)))‖ ^ 2 ∂μ =
        mimoPower P_T g H w := by
  simp_rw [mimoCombinedSignal_mimoRxSignal_mimoTxSignal, norm_mul, mul_pow]
  exact ⟨hs.mul_const _, by rw [MeasureTheory.integral_mul_const, hPT, mimoPower_def]⟩

/-- Inner-product form `g ⬝ᵥ (H *ᵥ w) = ⟪toLp 2 (star g), toEuclideanLin H (toLp 2 w)⟫`. -/
theorem dotProduct_mulVec_eq_inner [DecidableEq ιT] (g : ιR → ℂ) (H : Matrix ιR ιT ℂ)
    (w : ιT → ℂ) :
    g ⬝ᵥ (H *ᵥ w) = ⟪WithLp.toLp 2 (star g), Matrix.toEuclideanLin H (WithLp.toLp 2 w)⟫_ℂ := by
  change g ⬝ᵥ (H *ᵥ w) = ⟪WithLp.toLp 2 (star g), WithLp.toLp 2 (H *ᵥ w)⟫_ℂ
  rw [EuclideanSpace.inner_toLp_toLp, star_star, dotProduct_comm]

private theorem norm_toLp_star {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    ‖WithLp.toLp 2 (star g)‖ = ‖WithLp.toLp 2 g‖ := by simp [EuclideanSpace.norm_eq]
end SignalModel

/-! ### 2. Dominant Singular-Vector Global Optimality -/
section SingularValueOptimality
variable {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT]

/-- Dominant singular value `σ₀(H)` of a MIMO channel matrix `H`. -/
def dominantSingularValue (H : Matrix ιR ιT ℂ) : ℝ := (Matrix.toEuclideanLin H).singularValues 0
theorem dominantSingularValue_def (H : Matrix ιR ιT ℂ) :
    dominantSingularValue H = (Matrix.toEuclideanLin H).singularValues 0 := by rfl

theorem dominantSingularValue_nonneg (H : Matrix ιR ιT ℂ) : 0 ≤ dominantSingularValue H :=
  LinearMap.singularValues_nonneg _ 0

theorem dominantSingularValue_conjTranspose [DecidableEq ιR] (H : Matrix ιR ιT ℂ) :
    dominantSingularValue Hᴴ = dominantSingularValue H := by
  rw [dominantSingularValue_def, dominantSingularValue_def,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

theorem norm_toEuclideanLin_le_dominantSingularValue (H : Matrix ιR ιT ℂ)
    (x : EuclideanSpace ℂ ιT) : ‖Matrix.toEuclideanLin H x‖ ≤ dominantSingularValue H * ‖x‖ :=
  LinearMap.norm_apply_le_singularValues_mul_norm (n := 0) (A := Matrix.toEuclideanLin H) <| by
    rw [OrthonormalBasis.mem_spanIndices_iff]; exact fun i hi ↦ absurd (Nat.zero_le (i : ℕ)) hi

theorem norm_dotProduct_mulVec_le_dominantSingularValue (g : ιR → ℂ) (H : Matrix ιR ιT ℂ)
    (w : ιT → ℂ) :
    ‖g ⬝ᵥ (H *ᵥ w)‖ ≤ dominantSingularValue H * ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 w‖ := by
  rw [dotProduct_mulVec_eq_inner]
  refine (norm_inner_le_norm _ _).trans ?_; rw [norm_toLp_star]
  exact (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_dominantSingularValue H _)
    (norm_nonneg _)).trans_eq (by ring)

/-- Upper bound `P_T |g H w|^2 ≤ P_T σ₀(H)^2` for unit precoders and combiners. -/
theorem mimoPower_le_dominantSingularValue {P_T : ℝ} (hPT : 0 ≤ P_T) {g : ιR → ℂ} {w : ιT → ℂ}
    (hg : ‖WithLp.toLp 2 g‖ = 1) (hw : ‖WithLp.toLp 2 w‖ = 1) (H : Matrix ιR ιT ℂ) :
    mimoPower P_T g H w ≤ P_T * dominantSingularValue H ^ 2 := by
  have hnorm : ‖g ⬝ᵥ (H *ᵥ w)‖ ≤ dominantSingularValue H := by
    simpa [hg, hw, mul_one] using norm_dotProduct_mulVec_le_dominantSingularValue g H w
  rw [mimoPower_def]; gcongr

/-- Canonical unit dominant right singular vector `w` of `H`. -/
def dominantRightSingularVec [Nonempty ιT] (H : Matrix ιR ιT ℂ) : ιT → ℂ :=
  WithLp.ofLp ((Matrix.toEuclideanLin H).rightSingularBasis
    ⟨0, by rw [finrank_euclideanSpace]; exact Fintype.card_pos⟩)
theorem dominantRightSingularVec_def [Nonempty ιT] (H : Matrix ιR ιT ℂ) :
    dominantRightSingularVec H = WithLp.ofLp ((Matrix.toEuclideanLin H).rightSingularBasis
      ⟨0, by rw [finrank_euclideanSpace]; exact Fintype.card_pos⟩) := by rfl

/-- Canonical unit dominant left singular vector `g` (row combiner conjugate) of `H`. -/
def dominantLeftSingularVec [Nonempty ιT] [Nonempty ιR] (H : Matrix ιR ιT ℂ) : ιR → ℂ := by
  classical exact if dominantSingularValue H = 0 then
    fun i ↦ if i = Classical.arbitrary ιR then 1 else 0 else star (WithLp.ofLp
    ((Matrix.toEuclideanLin H).leftSingularVector
      ⟨0, by rw [finrank_euclideanSpace]; exact Fintype.card_pos⟩))
theorem dominantLeftSingularVec_def [Nonempty ιT] [Nonempty ιR] (H : Matrix ιR ιT ℂ) :
    dominantLeftSingularVec H = by
      classical exact if dominantSingularValue H = 0 then
        fun i ↦ if i = Classical.arbitrary ιR then 1 else 0 else star (WithLp.ofLp
        ((Matrix.toEuclideanLin H).leftSingularVector
          ⟨0, by rw [finrank_euclideanSpace]; exact Fintype.card_pos⟩)) := by rfl

private theorem inner_leftSingularVector_zero [Nonempty ιT] (H : Matrix ιR ιT ℂ)
    (hσ : dominantSingularValue H ≠ 0) :
    ⟪(Matrix.toEuclideanLin H).leftSingularVector
        ⟨0, by rw [finrank_euclideanSpace]; exact Fintype.card_pos⟩,
      (Matrix.toEuclideanLin H).leftSingularVector
        ⟨0, by rw [finrank_euclideanSpace]; exact Fintype.card_pos⟩⟫_ℂ = 1 :=
  ((Matrix.toEuclideanLin H).inner_leftSingularVector _ _).trans
    (ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hσ⟩ h)

theorem norm_dominantRightSingularVec [Nonempty ιT] (H : Matrix ιR ιT ℂ) :
    ‖WithLp.toLp 2 (dominantRightSingularVec H)‖ = 1 := by
  rw [dominantRightSingularVec_def, WithLp.toLp_ofLp]
  exact (Matrix.toEuclideanLin H).rightSingularBasis.norm_eq_one _

theorem norm_dominantLeftSingularVec [Nonempty ιT] [Nonempty ιR] (H : Matrix ιR ιT ℂ) :
    ‖WithLp.toLp 2 (dominantLeftSingularVec H)‖ = 1 := by
  classical
  rw [dominantLeftSingularVec_def]; split_ifs with hσ
  · rw [EuclideanSpace.norm_eq]; simp [Finset.sum_eq_single (Classical.arbitrary ιR)]
  · rw [norm_toLp_star, WithLp.toLp_ofLp]
    have hre := congr_arg RCLike.re (inner_leftSingularVector_zero H hσ)
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.one_re] at hre
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hre)

theorem norm_dotProduct_dominantSingularVec [Nonempty ιT] [Nonempty ιR] (H : Matrix ιR ιT ℂ) :
    ‖dominantLeftSingularVec H ⬝ᵥ (H *ᵥ dominantRightSingularVec H)‖ =
      dominantSingularValue H := by
  classical
  rw [dotProduct_mulVec_eq_inner, dominantRightSingularVec_def, WithLp.toLp_ofLp,
    dominantLeftSingularVec_def]
  let L := Matrix.toEuclideanLin H
  let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ ιT)) :=
    ⟨0, by rw [finrank_euclideanSpace]; exact Fintype.card_pos⟩
  split_ifs with hσ
  · rw [L.apply_rightSingularBasis i₀, show L.singularValues i₀ = 0 from hσ]; simp [hσ]
  · change ‖⟪WithLp.toLp 2 (star (star (WithLp.ofLp (L.leftSingularVector i₀)))),
      L (L.rightSingularBasis i₀)⟫_ℂ‖ = dominantSingularValue H
    rw [star_star, WithLp.toLp_ofLp, L.apply_rightSingularBasis i₀, inner_smul_right,
      inner_leftSingularVector_zero H hσ, mul_one]
    change ‖(dominantSingularValue H : ℂ)‖ = dominantSingularValue H
    rw [Complex.norm_real, Real.norm_of_nonneg (dominantSingularValue_nonneg H)]

theorem mimoPower_dominantSingularVec_eq [Nonempty ιT] [Nonempty ιR] (P_T : ℝ)
    (H : Matrix ιR ιT ℂ) : mimoPower P_T (dominantLeftSingularVec H) H
      (dominantRightSingularVec H) = P_T * dominantSingularValue H ^ 2 := by
  rw [mimoPower_def, norm_dotProduct_dominantSingularVec]

/-- Achievability of `dominantSingularValue H` by unit dominant singular vectors. -/
theorem exists_unit_dominantSingularVectors [Nonempty ιT] [Nonempty ιR] (H : Matrix ιR ιT ℂ) :
    ∃ (w : ιT → ℂ) (g : ιR → ℂ), ‖WithLp.toLp 2 w‖ = 1 ∧ ‖WithLp.toLp 2 g‖ = 1 ∧
      ‖g ⬝ᵥ (H *ᵥ w)‖ = dominantSingularValue H :=
  ⟨dominantRightSingularVec H, dominantLeftSingularVec H, norm_dominantRightSingularVec H,
    norm_dominantLeftSingularVec H, norm_dotProduct_dominantSingularVec H⟩

/-- Global optimality of dominant singular vectors over all unit `(w, g)` pairs. -/
theorem mimoPower_le_mimoPower_dominantSingularVec [Nonempty ιT] [Nonempty ιR] {P_T : ℝ}
    (hPT : 0 ≤ P_T) (H : Matrix ιR ιT ℂ) {w : ιT → ℂ} {g : ιR → ℂ}
    (hw : ‖WithLp.toLp 2 w‖ = 1) (hg : ‖WithLp.toLp 2 g‖ = 1) :
    mimoPower P_T g H w ≤
      mimoPower P_T (dominantLeftSingularVec H) H (dominantRightSingularVec H) := by
  rw [mimoPower_dominantSingularVec_eq]; exact mimoPower_le_dominantSingularValue hPT hg hw H

/-- Exact supremum of `mimoPower` over unit precoders and combiners. -/
theorem mimoPower_unit_sup_eq [Nonempty ιT] [Nonempty ιR] {P_T : ℝ} (hPT : 0 ≤ P_T)
    (H : Matrix ιR ιT ℂ) : sSup {p : ℝ | ∃ (w : ιT → ℂ) (g : ιR → ℂ),
      ‖WithLp.toLp 2 w‖ = 1 ∧ ‖WithLp.toLp 2 g‖ = 1 ∧ p = mimoPower P_T g H w} =
      P_T * dominantSingularValue H ^ 2 := by
  have hle : ∀ p ∈ {p : ℝ | ∃ (w : ιT → ℂ) (g : ιR → ℂ), ‖WithLp.toLp 2 w‖ = 1 ∧
      ‖WithLp.toLp 2 g‖ = 1 ∧ p = mimoPower P_T g H w}, p ≤ P_T * dominantSingularValue H ^ 2 :=
    fun p ⟨w, g, hw, hg, hp⟩ ↦ hp ▸ mimoPower_le_dominantSingularValue hPT hg hw H
  exact le_antisymm
    (csSup_le ⟨_, _, _, norm_dominantRightSingularVec H, norm_dominantLeftSingularVec H, rfl⟩ hle)
    (le_csSup ⟨_, hle⟩ ⟨_, _, norm_dominantRightSingularVec H, norm_dominantLeftSingularVec H,
      (mimoPower_dominantSingularVec_eq P_T H).symm⟩)
end SingularValueOptimality

/-! ### 3. Effective Channels and Three Optimization Case Studies (`Z`, `Y`, `S`) -/
section EffectiveChannels

/-- Effective scalar direct channel `m_RT^eff = g M_RT w` for fixed `(w, g)`. -/
def effDirectChannel {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] (M_RT : Matrix ιR ιT ℂ)
    (g : ιR → ℂ) (w : ιT → ℂ) : ℂ := g ⬝ᵥ (M_RT *ᵥ w)
theorem effDirectChannel_def {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] (M_RT : Matrix ιR ιT ℂ)
    (g : ιR → ℂ) (w : ιT → ℂ) : effDirectChannel M_RT g w = g ⬝ᵥ (M_RT *ᵥ w) := by rfl

/-- Effective row channel from RIS to receiver `m_RI^eff = g M_RI`. -/
def effOutChannel {ιI ιR : Type*} [Fintype ιR] (M_RI : Matrix ιR ιI ℂ) (g : ιR → ℂ) :
    ιI → ℂ := g ᵥ* M_RI
theorem effOutChannel_def {ιI ιR : Type*} [Fintype ιR] (M_RI : Matrix ιR ιI ℂ) (g : ιR → ℂ) :
    effOutChannel M_RI g = g ᵥ* M_RI := by rfl

/-- Effective column channel from transmitter to RIS `m_IT^eff = M_IT w`. -/
def effInChannel {ιT ιI : Type*} [Fintype ιT] (M_IT : Matrix ιI ιT ℂ) (w : ιT → ℂ) :
    ιI → ℂ := M_IT *ᵥ w
theorem effInChannel_def {ιT ιI : Type*} [Fintype ιT] (M_IT : Matrix ιI ιT ℂ) (w : ιT → ℂ) :
    effInChannel M_IT w = M_IT *ᵥ w := by rfl

variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]

private theorem dotProduct_mul_mulVec_eq (g : ιR → ℂ) (M_RI : Matrix ιR ιI ℂ)
    (A : Matrix ιI ιI ℂ) (M_IT : Matrix ιI ιT ℂ) (w : ιT → ℂ) :
    g ⬝ᵥ ((M_RI * A * M_IT) *ᵥ w) = effOutChannel M_RI g ⬝ᵥ (A *ᵥ effInChannel M_IT w) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    effOutChannel_def, effInChannel_def]

/-- Algebraic effective-channel reduction for the `Z`-case (`eq:PR-z2`). -/
theorem effChannel_sub_eq (M_RT : Matrix ιR ιT ℂ) (M_RI : Matrix ιR ιI ℂ) (A : Matrix ιI ιI ℂ)
    (M_IT : Matrix ιI ιT ℂ) (g : ιR → ℂ) (w : ιT → ℂ) : g ⬝ᵥ ((M_RT - M_RI * A * M_IT) *ᵥ w) =
      effDirectChannel M_RT g w - effOutChannel M_RI g ⬝ᵥ (A *ᵥ effInChannel M_IT w) := by
  rw [sub_mulVec, dotProduct_sub, effDirectChannel_def, dotProduct_mul_mulVec_eq]

/-- Algebraic effective-channel reduction for the `Y`-case (`eq:PR-y2`). -/
theorem effChannel_neg_add_eq (M_RT : Matrix ιR ιT ℂ) (M_RI : Matrix ιR ιI ℂ) (A : Matrix ιI ιI ℂ)
    (M_IT : Matrix ιI ιT ℂ) (g : ιR → ℂ) (w : ιT → ℂ) : g ⬝ᵥ ((-M_RT + M_RI * A * M_IT) *ᵥ w) =
      -effDirectChannel M_RT g w + effOutChannel M_RI g ⬝ᵥ (A *ᵥ effInChannel M_IT w) := by
  rw [add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg, effDirectChannel_def,
    dotProduct_mul_mulVec_eq]

/-- Algebraic effective-channel reduction for the `S`-case (`eq:PR-s2`). -/
theorem effChannel_add_eq (M_RT : Matrix ιR ιT ℂ) (M_RI : Matrix ιR ιI ℂ) (A : Matrix ιI ιI ℂ)
    (M_IT : Matrix ιI ιT ℂ) (g : ιR → ℂ) (w : ιT → ℂ) : g ⬝ᵥ ((M_RT + M_RI * A * M_IT) *ᵥ w) =
      effDirectChannel M_RT g w + effOutChannel M_RI g ⬝ᵥ (A *ᵥ effInChannel M_IT w) := by
  rw [add_mulVec, dotProduct_add, effDirectChannel_def, dotProduct_mul_mulVec_eq]

private theorem norm_effOutChannel_le [DecidableEq ιI] (M_RI : Matrix ιR ιI ℂ) (g : ιR → ℂ) :
    ‖WithLp.toLp 2 (effOutChannel M_RI g)‖ ≤ dominantSingularValue M_RI * ‖WithLp.toLp 2 g‖ := by
  classical
  have hstar : star (effOutChannel M_RI g) = M_RIᴴ *ᵥ star g := by
    ext j; simp [effOutChannel_def, vecMul, dotProduct, mulVec, mul_comm]
  rw [← norm_toLp_star, hstar]
  simpa [dominantSingularValue_conjTranspose, norm_toLp_star] using
    norm_toEuclideanLin_le_dominantSingularValue M_RIᴴ (WithLp.toLp 2 (star g))

private theorem mimoPower_eff_bound_aux [DecidableEq ιT] [DecidableEq ιI] {α C : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) {A : Matrix ιI ιI ℂ}
    (hA : ∀ u : EuclideanSpace ℂ ιI, ‖Matrix.toEuclideanLin A u‖ ≤ C * ‖u‖)
    (M_RT : Matrix ιR ιT ℂ) (M_RI : Matrix ιR ιI ℂ) (M_IT : Matrix ιI ιT ℂ)
    {g : ιR → ℂ} {w : ιT → ℂ} (hg : ‖WithLp.toLp 2 g‖ = 1) (hw : ‖WithLp.toLp 2 w‖ = 1)
    {z : ℂ} (hz : ‖z‖ ≤ ‖effDirectChannel M_RT g w‖ +
      ‖effOutChannel M_RI g ⬝ᵥ (A *ᵥ effInChannel M_IT w)‖) : α * ‖z‖ ^ 2 ≤ α *
      (dominantSingularValue M_RT + dominantSingularValue M_RI * C * dominantSingularValue M_IT) ^
        2 := by
  have h1 : ‖effDirectChannel M_RT g w‖ ≤ dominantSingularValue M_RT := by
    simpa [effDirectChannel_def, hg, hw, mul_one] using
      norm_dotProduct_mulVec_le_dominantSingularValue g M_RT w
  have hL : ‖WithLp.toLp 2 (star (effOutChannel M_RI g))‖ ≤ dominantSingularValue M_RI := by
    rw [norm_toLp_star]; simpa [hg, mul_one] using norm_effOutChannel_le M_RI g
  have hR : ‖Matrix.toEuclideanLin A (WithLp.toLp 2 (effInChannel M_IT w))‖ ≤
      C * dominantSingularValue M_IT := (hA _).trans <| mul_le_mul_of_nonneg_left (by
    simpa [effInChannel_def, hw, mul_one] using
      norm_toEuclideanLin_le_dominantSingularValue M_IT (WithLp.toLp 2 w)) hC
  have h2 : ‖effOutChannel M_RI g ⬝ᵥ (A *ᵥ effInChannel M_IT w)‖ ≤
      dominantSingularValue M_RI * C * dominantSingularValue M_IT := by
    rw [dotProduct_mulVec_eq_inner]; exact (norm_inner_le_norm _ _).trans <|
      (mul_le_mul hL hR (norm_nonneg _) (dominantSingularValue_nonneg _)).trans_eq (by ring)
  have hsum := hz.trans (add_le_add h1 h2); gcongr

private theorem mimoPower_smul_real_inv (P_T c : ℝ) (g : ιR → ℂ) (M : Matrix ιR ιT ℂ)
    (w : ιT → ℂ) : mimoPower P_T g (((2 * c : ℝ) : ℂ)⁻¹ • M) w =
      (P_T / (4 * c ^ 2)) * ‖g ⬝ᵥ (M *ᵥ w)‖ ^ 2 := by
  rw [mimoPower_def, smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]; ring

private theorem blockDiagonal_I_smul_map_eq {G N_G : ℕ}
    (M : Fin G → Matrix (Fin N_G) (Fin N_G) ℝ) : Complex.I • (blockDiagonal M).map Complex.ofReal =
      blockDiagonal (fun g ↦ Complex.I • (M g).map Complex.ofReal) := by
  rw [blockDiagonal_map _ Complex.ofReal Complex.ofReal_zero, ← blockDiagonal_smul]; rfl
end EffectiveChannels

section CaseStudyZ

/-- Group-connected reactance equivalence (`eq:PR-z-c1`, `eq:PR-z-c2`). -/
theorem isGroupConnectedZ_I_smul_iff {G N_G : ℕ}
    (X_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℝ) :
    IsGroupConnectedZ (Complex.I • X_I.map Complex.ofReal) ↔ ∃ X_blk : Fin G →
      Matrix (Fin N_G) (Fin N_G) ℝ, (∀ g, (X_blk g)ᵀ = X_blk g) ∧ X_I = blockDiagonal X_blk := by
  rw [isGroupConnectedZ_def]; constructor
  · rintro ⟨X_blk, hsym, hZ⟩; rw [← blockDiagonal_I_smul_map_eq] at hZ; refine ⟨X_blk, hsym, ?_⟩
    ext i j; simpa using congr_arg Complex.im (congr_fun (congr_fun hZ i) j)
  · rintro ⟨X_blk, hsym, rfl⟩; exact ⟨X_blk, hsym, blockDiagonal_I_smul_map_eq X_blk⟩

/-- Strictly passive RIS mutual coupling impedance (`Re(Z_II) >= r I` with `r > 0`). -/
def IsStrictlyPassiveImpedance {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    (Z_II : Matrix ιI ιI ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ x : EuclideanSpace ℂ ιI, r * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Matrix.toEuclideanLin Z_II x⟫_ℂ
theorem isStrictlyPassiveImpedance_def {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    (Z_II : Matrix ιI ιI ℂ) (r : ℝ) : IsStrictlyPassiveImpedance Z_II r ↔ 0 < r ∧
      ∀ x : EuclideanSpace ℂ ιI, r * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Matrix.toEuclideanLin Z_II x⟫_ℂ :=
  Iff.rfl

private theorem re_inner_I_smul_ofReal_eq_zero {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {X : Matrix ιI ιI ℝ} (hXT : Xᵀ = X) (x : EuclideanSpace ℂ ιI) :
    RCLike.re ⟪x, Matrix.toEuclideanLin (Complex.I • X.map Complex.ofReal) x⟫_ℂ = 0 := by
  let A : Matrix ιI ιI ℂ := X.map Complex.ofReal
  have hAH : Aᴴ = A := by
    ext i j; simpa [A] using congr_arg Complex.ofReal (congr_fun (congr_fun hXT i) j)
  have hconj : star ⟪x, Matrix.toEuclideanLin A x⟫_ℂ = ⟪x, Matrix.toEuclideanLin A x⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hAH]
  have him : (⟪x, Matrix.toEuclideanLin A x⟫_ℂ).im = 0 := by
    have h0 := congr_arg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h0; linarith
  rw [map_smul, LinearMap.smul_apply, inner_smul_right]
  change (Complex.I * ⟪x, Matrix.toEuclideanLin A x⟫_ℂ).re = 0; simp [him]

/-- Coercivity of `j X + Z_II` for real symmetric `X` and strictly passive `Z_II`. -/
theorem re_inner_I_smul_ofReal_add_ge {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {Z_II : Matrix ιI ιI ℂ} {r : ℝ} (hZ : IsStrictlyPassiveImpedance Z_II r)
    {X : Matrix ιI ιI ℝ} (hXT : Xᵀ = X) (x : EuclideanSpace ℂ ιI) : r * ‖x‖ ^ 2 ≤
      RCLike.re ⟪x, Matrix.toEuclideanLin (Complex.I • X.map Complex.ofReal + Z_II) x⟫_ℂ := by
  rw [map_add, LinearMap.add_apply, inner_add_right, map_add,
    re_inner_I_smul_ofReal_eq_zero hXT x, zero_add]; exact hZ.2 x

/-- Invertibility of `j X + Z_II` from strict passivity of `Z_II` and symmetry of `X`. -/
theorem isUnit_det_I_smul_ofReal_add_of_strictlyPassive {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {Z_II : Matrix ιI ιI ℂ} {r : ℝ} (hZ : IsStrictlyPassiveImpedance Z_II r)
    {X : Matrix ιI ιI ℝ} (hXT : Xᵀ = X) : IsUnit (Complex.I • X.map Complex.ofReal + Z_II).det := by
  rw [isUnit_iff_ne_zero]; intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv0, hMv⟩
  let x : EuclideanSpace ℂ ιI := WithLp.toLp 2 v
  have hx0 : x ≠ 0 := fun h ↦ hv0 (congr_arg WithLp.ofLp h)
  have hMx : Matrix.toEuclideanLin (Complex.I • X.map Complex.ofReal + Z_II) x = 0 := by
    change WithLp.toLp 2 ((Complex.I • X.map Complex.ofReal + Z_II) *ᵥ v) = 0; rw [hMv]; rfl
  have hcoer := re_inner_I_smul_ofReal_add_ge hZ hXT x
  rw [hMx, inner_zero_right, map_zero] at hcoer
  linarith [mul_pos hZ.1 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0))]

/-- Resolvent operator norm bound `‖(j X + Z_II)⁻¹ u‖ ≤ r⁻¹ ‖u‖`. -/
theorem norm_toEuclideanLin_inv_I_smul_ofReal_add_le {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {Z_II : Matrix ιI ιI ℂ} {r : ℝ} (hZ : IsStrictlyPassiveImpedance Z_II r)
    {X : Matrix ιI ιI ℝ} (hXT : Xᵀ = X) (u : EuclideanSpace ℂ ιI) :
    ‖Matrix.toEuclideanLin (Complex.I • X.map Complex.ofReal + Z_II)⁻¹ u‖ ≤ r⁻¹ * ‖u‖ := by
  let M : Matrix ιI ιI ℂ := Complex.I • X.map Complex.ofReal + Z_II
  let y : EuclideanSpace ℂ ιI := Matrix.toEuclideanLin M⁻¹ u
  have hMy : Matrix.toEuclideanLin M y = u := by
    change (Matrix.toEuclideanLin M ∘ₗ Matrix.toEuclideanLin M⁻¹) u = u
    rw [← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ (isUnit_det_I_smul_ofReal_add_of_strictlyPassive hZ hXT),
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hcoer : r * ‖y‖ ^ 2 ≤ ‖y‖ * ‖u‖ := (re_inner_I_smul_ofReal_add_ge hZ hXT y).trans <| by
    rw [hMy]; exact (RCLike.re_le_norm _).trans (norm_inner_le_norm y u)
  change ‖y‖ ≤ r⁻¹ * ‖u‖
  rcases (norm_nonneg y).eq_or_lt with hy | _
  · rw [← hy]; exact mul_nonneg (inv_nonneg.mpr hZ.1.le) (norm_nonneg u)
  · rw [← inv_mul_cancel_left₀ hZ.1.ne' ‖y‖]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hZ.1.le)

/-- Effective `Z`-parameterized MIMO channel `(2 Z₀)⁻¹ (Z_RT - Z_RI (Z_I + Z_II)⁻¹ Z_IT)`. -/
def effectiveChannelZ {ιT ιI ιR : Type*} [Fintype ιI] [DecidableEq ιI] (Z₀ : ℝ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RI : Matrix ιR ιI ℂ) (Z_IT : Matrix ιI ιT ℂ)
    (Z_II Z_I : Matrix ιI ιI ℂ) : Matrix ιR ιT ℂ :=
  ((2 * Z₀ : ℝ) : ℂ)⁻¹ • (Z_RT - Z_RI * (Z_I + Z_II)⁻¹ * Z_IT)
theorem effectiveChannelZ_def {ιT ιI ιR : Type*} [Fintype ιI] [DecidableEq ιI] (Z₀ : ℝ)
    (Z_RT : Matrix ιR ιT ℂ) (Z_RI : Matrix ιR ιI ℂ) (Z_IT : Matrix ιI ιT ℂ)
    (Z_II Z_I : Matrix ιI ιI ℂ) : effectiveChannelZ Z₀ Z_RT Z_RI Z_IT Z_II Z_I =
      ((2 * Z₀ : ℝ) : ℂ)⁻¹ • (Z_RT - Z_RI * (Z_I + Z_II)⁻¹ * Z_IT) := by rfl

section ZPower
variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR] [DecidableEq ιI]

/-- Objective equivalences for `effectiveChannelZ` (`eq:PR-z` and `eq:PR-z2`). -/
theorem mimoPower_effectiveChannelZ_eq (P_T Z₀ : ℝ) (g : ιR → ℂ) (Z_RT : Matrix ιR ιT ℂ)
    (Z_RI : Matrix ιR ιI ℂ) (Z_IT : Matrix ιI ιT ℂ) (Z_II Z_I : Matrix ιI ιI ℂ) (w : ιT → ℂ) :
    mimoPower P_T g (effectiveChannelZ Z₀ Z_RT Z_RI Z_IT Z_II Z_I) w = (P_T / (4 * Z₀ ^ 2)) *
      ‖g ⬝ᵥ ((Z_RT - Z_RI * (Z_I + Z_II)⁻¹ * Z_IT) *ᵥ w)‖ ^ 2 ∧
    mimoPower P_T g (effectiveChannelZ Z₀ Z_RT Z_RI Z_IT Z_II Z_I) w = (P_T / (4 * Z₀ ^ 2)) *
      ‖effDirectChannel Z_RT g w -
        effOutChannel Z_RI g ⬝ᵥ ((Z_I + Z_II)⁻¹ *ᵥ effInChannel Z_IT w)‖ ^ 2 :=
  ⟨by rw [effectiveChannelZ_def, mimoPower_smul_real_inv],
    by rw [effectiveChannelZ_def, mimoPower_smul_real_inv, effChannel_sub_eq]⟩

/-- Uniform upper bound on `Z`-case MIMO power across unit `(w, g)` and `IsFullyConnectedZ`. -/
theorem mimoPower_effectiveChannelZ_le [DecidableEq ιT] {P_T Z₀ r : ℝ} (hPT : 0 ≤ P_T)
    {Z_II : Matrix ιI ιI ℂ} (hZ : IsStrictlyPassiveImpedance Z_II r) (Z_RT : Matrix ιR ιT ℂ)
    (Z_RI : Matrix ιR ιI ℂ) (Z_IT : Matrix ιI ιT ℂ) {Z_I : Matrix ιI ιI ℂ}
    (hZI : IsFullyConnectedZ Z_I) {g : ιR → ℂ} {w : ιT → ℂ} (hg : ‖WithLp.toLp 2 g‖ = 1)
    (hw : ‖WithLp.toLp 2 w‖ = 1) : mimoPower P_T g (effectiveChannelZ Z₀ Z_RT Z_RI Z_IT Z_II Z_I)
      w ≤ (P_T / (4 * Z₀ ^ 2)) * (dominantSingularValue Z_RT +
        dominantSingularValue Z_RI * r⁻¹ * dominantSingularValue Z_IT) ^ 2 := by
  rw [isFullyConnectedZ_def] at hZI; rcases hZI with ⟨X, hXT, rfl⟩
  rw [(mimoPower_effectiveChannelZ_eq P_T Z₀ g Z_RT Z_RI Z_IT Z_II _ w).2]
  exact mimoPower_eff_bound_aux (by positivity) (inv_nonneg.mpr hZ.1.le)
    (norm_toEuclideanLin_inv_I_smul_ofReal_add_le hZ hXT) Z_RT Z_RI Z_IT hg hw (norm_sub_le _ _)
end ZPower
end CaseStudyZ

section CaseStudyY

/-- Forest-connected susceptance equivalence (`eq:PR-y-c1`, `eq:PR-y-c2`). -/
theorem isForestConnectedY_I_smul_iff {G N_G : ℕ}
    (B_I : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℝ) :
    IsForestConnectedY (Complex.I • B_I.map Complex.ofReal) ↔ ∃ B_blk : Fin G →
      Matrix (Fin N_G) (Fin N_G) ℝ, (∀ g, (B_blk g)ᵀ = B_blk g ∧ (B_blk g).IsTridiagonal) ∧
      B_I = blockDiagonal B_blk := by
  rw [isForestConnectedY_def]; constructor
  · rintro ⟨B_blk, hblk, hY⟩; rw [← blockDiagonal_I_smul_map_eq] at hY; refine ⟨B_blk, hblk, ?_⟩
    ext i j; simpa using congr_arg Complex.im (congr_fun (congr_fun hY i) j)
  · rintro ⟨B_blk, hblk, rfl⟩; exact ⟨B_blk, hblk, blockDiagonal_I_smul_map_eq B_blk⟩

theorem isStrictlyPassiveImpedance_smul_one {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {Y₀ : ℝ} (hY₀ : 0 < Y₀) : IsStrictlyPassiveImpedance ((Y₀ : ℂ) • (1 : Matrix ιI ιI ℂ)) Y₀ := by
  refine ⟨hY₀, fun x ↦ ?_⟩
  rw [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right]
  change Y₀ * ‖x‖ ^ 2 ≤ ((Y₀ : ℂ) * ⟪x, x⟫_ℂ).re; rw [Complex.re_ofReal_mul]
  change _ ≤ Y₀ * RCLike.re ⟪x, x⟫_ℂ; rw [inner_self_eq_norm_sq (𝕜 := ℂ)]

theorem isUnit_det_I_smul_ofReal_add_smul_one {ιI : Type*} [Fintype ιI] [DecidableEq ιI]
    {Y₀ : ℝ} (hY₀ : 0 < Y₀) {B : Matrix ιI ιI ℝ} (hBT : Bᵀ = B) :
    IsUnit (Complex.I • B.map Complex.ofReal + (Y₀ : ℂ) • 1).det :=
  isUnit_det_I_smul_ofReal_add_of_strictlyPassive (isStrictlyPassiveImpedance_smul_one hY₀) hBT

theorem norm_toEuclideanLin_inv_I_smul_ofReal_add_smul_one_le {ιI : Type*} [Fintype ιI]
    [DecidableEq ιI] {Y₀ : ℝ} (hY₀ : 0 < Y₀) {B : Matrix ιI ιI ℝ} (hBT : Bᵀ = B)
    (u : EuclideanSpace ℂ ιI) :
    ‖Matrix.toEuclideanLin (Complex.I • B.map Complex.ofReal + (Y₀ : ℂ) • 1)⁻¹ u‖ ≤ Y₀⁻¹ * ‖u‖ :=
  norm_toEuclideanLin_inv_I_smul_ofReal_add_le (isStrictlyPassiveImpedance_smul_one hY₀) hBT u

/-- Effective `Y`-parameterized MIMO channel `(2 Y₀)⁻¹ (-Y_RT + Y_RI (Y_I + Y₀ I)⁻¹ Y_IT)`. -/
def effectiveChannelY {ιT ιI ιR : Type*} [Fintype ιI] [DecidableEq ιI] (Y₀ : ℝ)
    (Y_RT : Matrix ιR ιT ℂ) (Y_RI : Matrix ιR ιI ℂ) (Y_IT : Matrix ιI ιT ℂ)
    (Y_I : Matrix ιI ιI ℂ) : Matrix ιR ιT ℂ :=
  ((2 * Y₀ : ℝ) : ℂ)⁻¹ • (-Y_RT + Y_RI * (Y_I + (Y₀ : ℂ) • 1)⁻¹ * Y_IT)
theorem effectiveChannelY_def {ιT ιI ιR : Type*} [Fintype ιI] [DecidableEq ιI] (Y₀ : ℝ)
    (Y_RT : Matrix ιR ιT ℂ) (Y_RI : Matrix ιR ιI ℂ) (Y_IT : Matrix ιI ιT ℂ)
    (Y_I : Matrix ιI ιI ℂ) : effectiveChannelY Y₀ Y_RT Y_RI Y_IT Y_I =
      ((2 * Y₀ : ℝ) : ℂ)⁻¹ • (-Y_RT + Y_RI * (Y_I + (Y₀ : ℂ) • 1)⁻¹ * Y_IT) := by rfl

section YPower
variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR] [DecidableEq ιI]

/-- Objective equivalences for `effectiveChannelY` (`eq:PR-y` and `eq:PR-y2`). -/
theorem mimoPower_effectiveChannelY_eq (P_T Y₀ : ℝ) (g : ιR → ℂ) (Y_RT : Matrix ιR ιT ℂ)
    (Y_RI : Matrix ιR ιI ℂ) (Y_IT : Matrix ιI ιT ℂ) (Y_I : Matrix ιI ιI ℂ) (w : ιT → ℂ) :
    mimoPower P_T g (effectiveChannelY Y₀ Y_RT Y_RI Y_IT Y_I) w = (P_T / (4 * Y₀ ^ 2)) *
      ‖g ⬝ᵥ ((-Y_RT + Y_RI * (Y_I + (Y₀ : ℂ) • 1)⁻¹ * Y_IT) *ᵥ w)‖ ^ 2 ∧
    mimoPower P_T g (effectiveChannelY Y₀ Y_RT Y_RI Y_IT Y_I) w = (P_T / (4 * Y₀ ^ 2)) *
      ‖-effDirectChannel Y_RT g w +
        effOutChannel Y_RI g ⬝ᵥ ((Y_I + (Y₀ : ℂ) • 1)⁻¹ *ᵥ effInChannel Y_IT w)‖ ^ 2 :=
  ⟨by rw [effectiveChannelY_def, mimoPower_smul_real_inv],
    by rw [effectiveChannelY_def, mimoPower_smul_real_inv, effChannel_neg_add_eq]⟩

/-- Uniform upper bound on `Y`-case MIMO power across unit `(w, g)` and `IsFullyConnectedY`. -/
theorem mimoPower_effectiveChannelY_le [DecidableEq ιT] {P_T Y₀ : ℝ} (hPT : 0 ≤ P_T)
    (hY₀ : 0 < Y₀) (Y_RT : Matrix ιR ιT ℂ) (Y_RI : Matrix ιR ιI ℂ) (Y_IT : Matrix ιI ιT ℂ)
    {Y_I : Matrix ιI ιI ℂ} (hYI : IsFullyConnectedY Y_I) {g : ιR → ℂ} {w : ιT → ℂ}
    (hg : ‖WithLp.toLp 2 g‖ = 1) (hw : ‖WithLp.toLp 2 w‖ = 1) :
    mimoPower P_T g (effectiveChannelY Y₀ Y_RT Y_RI Y_IT Y_I) w ≤ (P_T / (4 * Y₀ ^ 2)) *
      (dominantSingularValue Y_RT +
        dominantSingularValue Y_RI * Y₀⁻¹ * dominantSingularValue Y_IT) ^ 2 := by
  rw [isFullyConnectedY_def] at hYI; rcases hYI with ⟨B, hBT, rfl⟩
  rw [(mimoPower_effectiveChannelY_eq P_T Y₀ g Y_RT Y_RI Y_IT _ w).2]
  refine mimoPower_eff_bound_aux (by positivity) (inv_nonneg.mpr hY₀.le)
    (norm_toEuclideanLin_inv_I_smul_ofReal_add_smul_one_le hY₀ hBT) Y_RT Y_RI Y_IT hg hw ?_
  simpa [norm_neg] using norm_add_le (-effDirectChannel Y_RT g w) _
end YPower
end CaseStudyY

section CaseStudyS

/-- Effective `S`-parameterized MIMO channel `S_RT + S_RI Θ S_IT` (`eq:Hsimp-s`). -/
def effectiveChannelS {ιT ιI ιR : Type*} [Fintype ιI] (S_RT : Matrix ιR ιT ℂ)
    (S_RI : Matrix ιR ιI ℂ) (S_IT : Matrix ιI ιT ℂ) (Θ : Matrix ιI ιI ℂ) : Matrix ιR ιT ℂ :=
  S_RT + S_RI * Θ * S_IT
theorem effectiveChannelS_def {ιT ιI ιR : Type*} [Fintype ιI] (S_RT : Matrix ιR ιT ℂ)
    (S_RI : Matrix ιR ιI ℂ) (S_IT : Matrix ιI ιT ℂ) (Θ : Matrix ιI ιI ℂ) :
    effectiveChannelS S_RT S_RI S_IT Θ = S_RT + S_RI * Θ * S_IT := by rfl

section SPower
variable {ιT ιI ιR : Type*} [Fintype ιT] [Fintype ιI] [Fintype ιR]

/-- Objective equivalences for `effectiveChannelS` (`eq:PR-s` and `eq:PR-s2`). -/
theorem mimoPower_effectiveChannelS_eq (P_T : ℝ) (g : ιR → ℂ) (S_RT : Matrix ιR ιT ℂ)
    (S_RI : Matrix ιR ιI ℂ) (S_IT : Matrix ιI ιT ℂ) (Θ : Matrix ιI ιI ℂ) (w : ιT → ℂ) :
    mimoPower P_T g (effectiveChannelS S_RT S_RI S_IT Θ) w =
      P_T * ‖g ⬝ᵥ ((S_RT + S_RI * Θ * S_IT) *ᵥ w)‖ ^ 2 ∧
    mimoPower P_T g (effectiveChannelS S_RT S_RI S_IT Θ) w = P_T * ‖effDirectChannel S_RT g w +
      effOutChannel S_RI g ⬝ᵥ (Θ *ᵥ effInChannel S_IT w)‖ ^ 2 :=
  ⟨by rw [mimoPower_def, effectiveChannelS_def],
    by rw [mimoPower_def, effectiveChannelS_def, effChannel_add_eq]⟩

/-- A unitary matrix preserves the Euclidean `L²` norm. -/
theorem norm_toEuclideanLin_unitary [DecidableEq ιI] {Θ : Matrix ιI ιI ℂ}
    (hΘ : Θ ∈ Matrix.unitaryGroup ιI ℂ) (u : EuclideanSpace ℂ ιI) :
    ‖Matrix.toEuclideanLin Θ u‖ = ‖u‖ := by
  have hmul : Θᴴ * Θ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hΘ
  have hinner : ⟪Matrix.toEuclideanLin Θ u, Matrix.toEuclideanLin Θ u⟫_ℂ = ⟪u, u⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hre := congr_arg RCLike.re hinner
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hre

/-- Uniform upper bound on `S`-case MIMO power across unit `(w, g)` and unitary `Θ`. -/
theorem mimoPower_effectiveChannelS_le [DecidableEq ιT] [DecidableEq ιI] {P_T : ℝ} (hPT : 0 ≤ P_T)
    (S_RT : Matrix ιR ιT ℂ) (S_RI : Matrix ιR ιI ℂ) (S_IT : Matrix ιI ιT ℂ) {Θ : Matrix ιI ιI ℂ}
    (hΘ : Θ ∈ Matrix.unitaryGroup ιI ℂ) {g : ιR → ℂ} {w : ιT → ℂ} (hg : ‖WithLp.toLp 2 g‖ = 1)
    (hw : ‖WithLp.toLp 2 w‖ = 1) : mimoPower P_T g (effectiveChannelS S_RT S_RI S_IT Θ) w ≤
      P_T * (dominantSingularValue S_RT +
        dominantSingularValue S_RI * dominantSingularValue S_IT) ^ 2 := by
  rw [(mimoPower_effectiveChannelS_eq P_T g S_RT S_RI S_IT Θ w).2]
  simpa [mul_one] using mimoPower_eff_bound_aux hPT zero_le_one
    (fun u ↦ by rw [one_mul, norm_toEuclideanLin_unitary hΘ u])
    S_RT S_RI S_IT hg hw (norm_add_le _ _)
end SPower
end CaseStudyS

section EffectiveChannelEquivalence

private theorem inv_add_inv_smul_one {ιI : Type*} [Fintype ιI] [DecidableEq ιI] {Z₀ : ℂ}
    (hZ₀ : Z₀ ≠ 0) {Z_I : Matrix ιI ιI ℂ} (hZI : IsUnit Z_I.det)
    (hZIZ₀ : IsUnit (Z_I + Z₀ • 1).det) :
    (Z_I⁻¹ + Z₀⁻¹ • 1)⁻¹ = Z₀ • (1 - Z₀ • (Z_I + Z₀ • 1)⁻¹) := by
  have hadd : Z_I⁻¹ + Z₀⁻¹ • (1 : Matrix ιI ιI ℂ) = Z₀⁻¹ • (Z_I⁻¹ * (Z_I + Z₀ • 1)) := by
    rw [Matrix.mul_add, nonsing_inv_mul _ hZI, mul_smul_comm, Matrix.mul_one, smul_add, smul_smul,
      inv_mul_cancel₀ hZ₀, one_smul, add_comm]
  have hsub : 1 - Z₀ • (Z_I + Z₀ • 1)⁻¹ = (Z_I + Z₀ • 1)⁻¹ * Z_I := sub_eq_iff_eq_add.mpr <| by
    have h1 := (nonsing_inv_mul _ hZIZ₀).symm
    rwa [Matrix.mul_add, mul_smul_comm, Matrix.mul_one] at h1
  rw [hadd, hsub]; apply inv_eq_right_inv
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hZ₀, one_smul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Z_I + Z₀ • 1), mul_nonsing_inv _ hZIZ₀, Matrix.one_mul,
    nonsing_inv_mul _ hZI]

/-- Equivalence of the `Y`- and `Z`-parameterized optimization effective channels under the
`Z -> Y` parameter mappings in the absence of mutual coupling (`Z_II = Z₀ I`,
`eq:YRI-YIT`, `eq:YRT`). -/
theorem effectiveChannelY_eq_effectiveChannelZ_of_mappings {ιT ιI ιR : Type*} [Fintype ιI]
    [DecidableEq ιI] {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {Z_RT Y_RT : Matrix ιR ιT ℂ}
    {Z_RI Y_RI : Matrix ιR ιI ℂ} {Z_IT Y_IT : Matrix ιI ιT ℂ} {Z_I : Matrix ιI ιI ℂ}
    (hRI : Y_RI = -(((Z₀ ^ 2 : ℝ) : ℂ)⁻¹ • Z_RI))
    (hIT : Y_IT = -(((Z₀ ^ 2 : ℝ) : ℂ)⁻¹ • Z_IT))
    (hRT : Y_RT = ((Z₀ ^ 2 : ℝ) : ℂ)⁻¹ • (-Z_RT + ((Z₀ : ℂ)⁻¹ • (Z_RI * Z_IT))))
    (hZI : IsUnit Z_I.det) (hZIZ₀ : IsUnit (Z_I + (Z₀ : ℂ) • 1).det) :
    effectiveChannelY Z₀⁻¹ Y_RT Y_RI Y_IT Z_I⁻¹ =
      effectiveChannelZ Z₀ Z_RT Z_RI Z_IT ((Z₀ : ℂ) • 1) Z_I := by
  have hz : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  have hinv : (Z_I⁻¹ + ((Z₀⁻¹ : ℝ) : ℂ) • 1)⁻¹ =
      (Z₀ : ℂ) • (1 - (Z₀ : ℂ) • (Z_I + (Z₀ : ℂ) • 1)⁻¹) := by
    push_cast; exact inv_add_inv_smul_one hz hZI hZIZ₀
  have hmid : Y_RI * (Z_I⁻¹ + ((Z₀⁻¹ : ℝ) : ℂ) • 1)⁻¹ * Y_IT =
      (((Z₀ : ℂ) ^ 2)⁻¹ * (Z₀ : ℂ)⁻¹) • (Z_RI * Z_IT) -
        ((Z₀ : ℂ) ^ 2)⁻¹ • (Z_RI * (Z_I + (Z₀ : ℂ) • 1)⁻¹ * Z_IT) := by
    rw [hRI, hIT, hinv, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    push_cast
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      smul_sub, smul_smul]
    congr 2 <;> field_simp [hz]
  have hsum : -Y_RT + Y_RI * (Z_I⁻¹ + ((Z₀⁻¹ : ℝ) : ℂ) • 1)⁻¹ * Y_IT =
      ((Z₀ : ℂ) ^ 2)⁻¹ • (Z_RT - Z_RI * (Z_I + (Z₀ : ℂ) • 1)⁻¹ * Z_IT) := by
    rw [hmid, hRT]
    push_cast
    simp only [smul_add, smul_neg, smul_smul, smul_sub]
    abel
  rw [effectiveChannelY_def, effectiveChannelZ_def, hsum]
  push_cast
  rw [smul_smul]
  congr 1
  field_simp [hz]

/-- Equivalence of the `S`- and `Z`-parameterized optimization effective channels under the
`Z -> S` parameter mappings in the absence of mutual coupling (`Z_II = Z₀ I`,
`eq:SRI-SIT`, `eq:SRT`). -/
theorem effectiveChannelS_eq_effectiveChannelZ_of_mappings {ιT ιI ιR : Type*} [Fintype ιI]
    [DecidableEq ιI] {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {Z_RT S_RT : Matrix ιR ιT ℂ}
    {Z_RI S_RI : Matrix ιR ιI ℂ} {Z_IT S_IT : Matrix ιI ιT ℂ} {Z_I : Matrix ιI ιI ℂ}
    (hRI : S_RI = ((2 * Z₀ : ℝ) : ℂ)⁻¹ • Z_RI)
    (hIT : S_IT = ((2 * Z₀ : ℝ) : ℂ)⁻¹ • Z_IT)
    (hRT : S_RT = ((2 * Z₀ : ℝ) : ℂ)⁻¹ • (Z_RT - ((2 * Z₀ : ℝ) : ℂ)⁻¹ • (Z_RI * Z_IT)))
    (hZIZ₀ : IsUnit (Z_I + (Z₀ : ℂ) • 1).det) :
    effectiveChannelS S_RT S_RI S_IT (impedanceToScattering (Z₀ : ℂ) Z_I) =
      effectiveChannelZ Z₀ Z_RT Z_RI Z_IT ((Z₀ : ℂ) • 1) Z_I := by
  have hz : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  have hmid : S_RI * impedanceToScattering (Z₀ : ℂ) Z_I * S_IT =
      ((2 * (Z₀ : ℂ))⁻¹ * (2 * (Z₀ : ℂ))⁻¹) • (Z_RI * Z_IT) -
        (2 * (Z₀ : ℂ))⁻¹ • (Z_RI * (Z_I + (Z₀ : ℂ) • 1)⁻¹ * Z_IT) := by
    rw [hRI, hIT, ← sub_sub_cancel 1 (impedanceToScattering (Z₀ : ℂ) Z_I),
      one_sub_impedanceToScattering hZIZ₀]
    push_cast
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, smul_smul]
    congr 2; field_simp [hz]
  rw [effectiveChannelS_def, effectiveChannelZ_def, hmid, hRT]
  push_cast
  simp only [smul_sub, smul_smul]
  abel

end EffectiveChannelEquivalence

/-! ### 4. Alternating Optimization Convergence and Non-Vacuity Witness -/
section AlternatingOptimization

/-- Abstract monotone-bounded convergence for two-block alternating optimization. -/
theorem alternatingOpt_tendsto {W G Φ : Type*} (PW : W → Prop) (PG : G → Prop) (PΦ : Φ → Prop)
    (J : W → G → Φ → ℝ) (hbdd : ∃ M : ℝ, ∀ w g φ, PW w → PG g → PΦ φ → J w g φ ≤ M)
    (w : ℕ → W) (g : ℕ → G) (φ : ℕ → Φ) (hw : ∀ n, PW (w n)) (hg : ∀ n, PG (g n))
    (hφ : ∀ n, PΦ (φ n))
    (hstepWG : ∀ n w' g', PW w' → PG g' → J w' g' (φ n) ≤ J (w (n + 1)) (g (n + 1)) (φ n))
    (hstepΦ : ∀ n, J (w (n + 1)) (g (n + 1)) (φ n) ≤ J (w (n + 1)) (g (n + 1)) (φ (n + 1))) :
    Monotone (fun n ↦ J (w n) (g n) (φ n)) ∧ BddAbove (Set.range fun n ↦ J (w n) (g n) (φ n)) ∧
      Filter.Tendsto (fun n ↦ J (w n) (g n) (φ n)) Filter.atTop (𝓝 (⨆ n, J (w n) (g n) (φ n))) := by
  have hmono : Monotone (fun n ↦ J (w n) (g n) (φ n)) :=
    monotone_nat_of_le_succ fun n ↦ (hstepWG n (w n) (g n) (hw n) (hg n)).trans (hstepΦ n)
  rcases hbdd with ⟨M, hM⟩
  have hbdd' : BddAbove (Set.range fun n ↦ J (w n) (g n) (φ n)) :=
    ⟨M, Set.forall_mem_range.mpr fun n ↦ hM _ _ _ (hw n) (hg n) (hφ n)⟩
  exact ⟨hmono, hbdd', tendsto_atTop_ciSup hmono hbdd'⟩

section CaseConvergence
variable {ιT ιR : Type*} [Fintype ιT] [Fintype ιR] [DecidableEq ιT] {G N_G : ℕ}

private theorem alternatingOpt_mimo_tendsto {Φ : Type*} {P_T : ℝ} (hPT : 0 ≤ P_T) (PΦ : Φ → Prop)
    (H_eff : Φ → Matrix ιR ιT ℂ) (hbdd : ∃ M : ℝ, ∀ φ, PΦ φ → ∀ (w : ιT → ℂ) (g : ιR → ℂ),
      ‖WithLp.toLp 2 w‖ = 1 → ‖WithLp.toLp 2 g‖ = 1 → mimoPower P_T g (H_eff φ) w ≤ M)
    (w : ℕ → (ιT → ℂ)) (g : ℕ → (ιR → ℂ)) (φ : ℕ → Φ) (hw : ∀ n, ‖WithLp.toLp 2 (w n)‖ = 1)
    (hg : ∀ n, ‖WithLp.toLp 2 (g n)‖ = 1) (hφ : ∀ n, PΦ (φ n))
    (hstepWG : ∀ n, mimoPower P_T (g (n + 1)) (H_eff (φ n)) (w (n + 1)) =
      P_T * dominantSingularValue (H_eff (φ n)) ^ 2)
    (hstepΦ : ∀ n, mimoPower P_T (g (n + 1)) (H_eff (φ n)) (w (n + 1)) ≤
      mimoPower P_T (g (n + 1)) (H_eff (φ (n + 1))) (w (n + 1))) :
    let obj := fun n ↦ mimoPower P_T (g n) (H_eff (φ n)) (w n)
    Monotone obj ∧ BddAbove (Set.range obj) ∧ Filter.Tendsto obj Filter.atTop (𝓝 (⨆ n, obj n)) :=
  alternatingOpt_tendsto (fun w' : ιT → ℂ ↦ ‖WithLp.toLp 2 w'‖ = 1)
    (fun g' : ιR → ℂ ↦ ‖WithLp.toLp 2 g'‖ = 1) PΦ (fun w' g' x ↦ mimoPower P_T g' (H_eff x) w')
    (let ⟨M, hM⟩ := hbdd; ⟨M, fun w' g' x hw' hg' hx ↦ hM x hx w' g' hw' hg'⟩) w g φ hw hg hφ
    (fun n _ _ hw' hg' ↦
      (mimoPower_le_dominantSingularValue hPT hg' hw' _).trans_eq (hstepWG n).symm) hstepΦ

/-- Convergence of the `Z`-parameter alternating optimization algorithm (`sec:opt-z`). -/
theorem alternatingOptZ_tendsto {P_T Z₀ r : ℝ} (hPT : 0 ≤ P_T) (Z_RT : Matrix ιR ιT ℂ)
    (Z_RI : Matrix ιR (Fin N_G × Fin G) ℂ) (Z_IT : Matrix (Fin N_G × Fin G) ιT ℂ)
    {Z_II : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ} (hZ : IsStrictlyPassiveImpedance Z_II r)
    (w : ℕ → (ιT → ℂ)) (g : ℕ → (ιR → ℂ)) (X_I : ℕ → Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℝ)
    (hw : ∀ n, ‖WithLp.toLp 2 (w n)‖ = 1) (hg : ∀ n, ‖WithLp.toLp 2 (g n)‖ = 1)
    (hX : ∀ n, IsGroupConnectedZ (Complex.I • (X_I n).map Complex.ofReal))
    (hstepWG : ∀ n, mimoPower P_T (g (n + 1)) (effectiveChannelZ Z₀ Z_RT Z_RI Z_IT Z_II
        (Complex.I • (X_I n).map Complex.ofReal)) (w (n + 1)) = P_T * dominantSingularValue
      (effectiveChannelZ Z₀ Z_RT Z_RI Z_IT Z_II (Complex.I • (X_I n).map Complex.ofReal)) ^ 2)
    (hstepX : ∀ n, mimoPower P_T (g (n + 1)) (effectiveChannelZ Z₀ Z_RT Z_RI Z_IT Z_II
        (Complex.I • (X_I n).map Complex.ofReal)) (w (n + 1)) ≤ mimoPower P_T (g (n + 1))
      (effectiveChannelZ Z₀ Z_RT Z_RI Z_IT Z_II (Complex.I • (X_I (n + 1)).map Complex.ofReal))
      (w (n + 1))) : let obj := fun n ↦ mimoPower P_T (g n) (effectiveChannelZ Z₀ Z_RT Z_RI Z_IT
      Z_II (Complex.I • (X_I n).map Complex.ofReal)) (w n)
    Monotone obj ∧ BddAbove (Set.range obj) ∧ Filter.Tendsto obj Filter.atTop (𝓝 (⨆ n, obj n)) :=
  alternatingOpt_mimo_tendsto hPT (fun X' : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℝ ↦
      IsGroupConnectedZ (Complex.I • X'.map Complex.ofReal))
    (fun X' ↦ effectiveChannelZ Z₀ Z_RT Z_RI Z_IT Z_II (Complex.I • X'.map Complex.ofReal))
    ⟨_, fun _ hX' _ _ hw' hg' ↦
      mimoPower_effectiveChannelZ_le hPT hZ Z_RT Z_RI Z_IT hX'.isFullyConnectedZ hg' hw'⟩
    w g X_I hw hg hX hstepWG hstepX

/-- Convergence of the `Y`-parameter alternating optimization algorithm (`sec:opt-y`). -/
theorem alternatingOptY_tendsto {P_T Y₀ : ℝ} (hPT : 0 ≤ P_T) (hY₀ : 0 < Y₀)
    (Y_RT : Matrix ιR ιT ℂ) (Y_RI : Matrix ιR (Fin N_G × Fin G) ℂ)
    (Y_IT : Matrix (Fin N_G × Fin G) ιT ℂ) (w : ℕ → (ιT → ℂ)) (g : ℕ → (ιR → ℂ))
    (B_I : ℕ → Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℝ) (hw : ∀ n, ‖WithLp.toLp 2 (w n)‖ = 1)
    (hg : ∀ n, ‖WithLp.toLp 2 (g n)‖ = 1)
    (hB : ∀ n, IsForestConnectedY (Complex.I • (B_I n).map Complex.ofReal))
    (hstepWG : ∀ n, mimoPower P_T (g (n + 1)) (effectiveChannelY Y₀ Y_RT Y_RI Y_IT
        (Complex.I • (B_I n).map Complex.ofReal)) (w (n + 1)) = P_T * dominantSingularValue
      (effectiveChannelY Y₀ Y_RT Y_RI Y_IT (Complex.I • (B_I n).map Complex.ofReal)) ^ 2)
    (hstepB : ∀ n, mimoPower P_T (g (n + 1)) (effectiveChannelY Y₀ Y_RT Y_RI Y_IT
        (Complex.I • (B_I n).map Complex.ofReal)) (w (n + 1)) ≤ mimoPower P_T (g (n + 1))
      (effectiveChannelY Y₀ Y_RT Y_RI Y_IT (Complex.I • (B_I (n + 1)).map Complex.ofReal))
      (w (n + 1))) : let obj := fun n ↦ mimoPower P_T (g n) (effectiveChannelY Y₀ Y_RT Y_RI Y_IT
      (Complex.I • (B_I n).map Complex.ofReal)) (w n)
    Monotone obj ∧ BddAbove (Set.range obj) ∧ Filter.Tendsto obj Filter.atTop (𝓝 (⨆ n, obj n)) :=
  alternatingOpt_mimo_tendsto hPT (fun B' : Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℝ ↦
      IsForestConnectedY (Complex.I • B'.map Complex.ofReal))
    (fun B' ↦ effectiveChannelY Y₀ Y_RT Y_RI Y_IT (Complex.I • B'.map Complex.ofReal))
    ⟨_, fun _ hB' _ _ hw' hg' ↦
      mimoPower_effectiveChannelY_le hPT hY₀ Y_RT Y_RI Y_IT hB'.isFullyConnectedY hg' hw'⟩
    w g B_I hw hg hB hstepWG hstepB

/-- Convergence of the `S`-parameter alternating optimization algorithm (`sec:opt-s`). -/
theorem alternatingOptS_tendsto {P_T : ℝ} (hPT : 0 ≤ P_T) (S_RT : Matrix ιR ιT ℂ)
    (S_RI : Matrix ιR (Fin N_G × Fin G) ℂ) (S_IT : Matrix (Fin N_G × Fin G) ιT ℂ)
    (w : ℕ → (ιT → ℂ)) (g : ℕ → (ιR → ℂ))
    (Θ : ℕ → Matrix (Fin N_G × Fin G) (Fin N_G × Fin G) ℂ)
    (hw : ∀ n, ‖WithLp.toLp 2 (w n)‖ = 1) (hg : ∀ n, ‖WithLp.toLp 2 (g n)‖ = 1)
    (hΘ : ∀ n, IsGroupConnectedS (Θ n))
    (hstepWG : ∀ n, mimoPower P_T (g (n + 1)) (effectiveChannelS S_RT S_RI S_IT (Θ n)) (w (n + 1)) =
      P_T * dominantSingularValue (effectiveChannelS S_RT S_RI S_IT (Θ n)) ^ 2)
    (hstepΘ : ∀ n, mimoPower P_T (g (n + 1)) (effectiveChannelS S_RT S_RI S_IT (Θ n)) (w (n + 1)) ≤
      mimoPower P_T (g (n + 1)) (effectiveChannelS S_RT S_RI S_IT (Θ (n + 1))) (w (n + 1))) :
    let obj := fun n ↦ mimoPower P_T (g n) (effectiveChannelS S_RT S_RI S_IT (Θ n)) (w n)
    Monotone obj ∧ BddAbove (Set.range obj) ∧ Filter.Tendsto obj Filter.atTop (𝓝 (⨆ n, obj n)) :=
  alternatingOpt_mimo_tendsto hPT IsGroupConnectedS (effectiveChannelS S_RT S_RI S_IT)
    ⟨_, fun _ hΘ' _ _ hw' hg' ↦ mimoPower_effectiveChannelS_le hPT S_RT S_RI S_IT
      ((isFullyConnectedS_def _).mp hΘ'.isFullyConnectedS).1 hg' hw'⟩
    w g Θ hw hg hΘ hstepWG hstepΘ
end CaseConvergence
end AlternatingOptimization

section NonVacuityWitness

private def wCoupledZII : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  blockDiagonal fun _ : Fin 1 ↦ !![((2 : ℝ) : ℂ), ((1 : ℝ) : ℂ); ((1 : ℝ) : ℂ), ((2 : ℝ) : ℂ)]
private def wReactanceXI : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
  blockDiagonal fun _ : Fin 1 ↦ !![(1 : ℝ), 1; 1, 1]
private def wScatteringTheta : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  blockDiagonal fun _ : Fin 1 ↦ !![(0 : ℂ), 1; 1, 0]
private def wLinkRI : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ :=
  Matrix.of fun r i ↦ if r = i.1 then 1 else 0
private def wLinkIT : Matrix (Fin 2 × Fin 1) (Fin 2) ℂ :=
  Matrix.of fun i t ↦ if i.1 = t then 1 else 0

private theorem wCoupledZII_strictlyPassive : IsStrictlyPassiveImpedance wCoupledZII 1 := by
  refine ⟨one_pos, fun x ↦ ?_⟩; change 1 * ‖x‖ ^ 2 ≤ (⟪x, Matrix.toEuclideanLin wCoupledZII x⟫_ℂ).re
  let a : ℂ := x.ofLp (0, 0); let b : ℂ := x.ofLp (1, 0)
  have hnorm : ‖x‖ ^ 2 = (a.re * a.re + a.im * a.im) + (b.re * b.re + b.im * b.im) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [a, b, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq]
  have hre : (⟪x, Matrix.toEuclideanLin wCoupledZII x⟫_ℂ).re =
      2 * (a.re * a.re + a.im * a.im + (b.re * b.re + b.im * b.im)) +
        2 * (a.re * b.re + a.im * b.im) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ((wCoupledZII *ᵥ x.ofLp) ⬝ᵥ star x.ofLp).re = _
    simp [wCoupledZII, a, b, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re]; ring
  rw [hnorm, hre]; nlinarith [sq_nonneg (a.re + b.re), sq_nonneg (a.im + b.im)]

private theorem block2x2_inv {a b : ℂ} (hd : a * a - b * b ≠ 0) :
    (blockDiagonal fun _ : Fin 1 ↦ !![a, b; b, a])⁻¹ =
      (a * a - b * b)⁻¹ • blockDiagonal fun _ : Fin 1 ↦ !![a, -b; -b, a] := by
  refine inv_eq_right_inv ?_; rw [Matrix.mul_smul, ← blockDiagonal_mul]
  have hmul : !![a, b; b, a] * !![a, -b; -b, a] =
      (a * a - b * b) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, mul_comm, add_comm]
  rw [show (fun _ : Fin 1 ↦ !![a, b; b, a] * !![a, -b; -b, a]) =
      (a * a - b * b) • (1 : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) from funext fun _ ↦ hmul,
    blockDiagonal_smul, blockDiagonal_one, smul_smul, inv_mul_cancel₀ hd, one_smul]

private theorem wReactance_inv_dot_ne {a b : ℝ} (ha : a ≠ 0) (hab : a ^ 2 - b ^ 2 ≠ 0) :
    (![1, 0] : Fin 2 → ℂ) ⬝ᵥ ((wLinkRI * (Complex.I • wReactanceXI.map Complex.ofReal +
      blockDiagonal fun _ : Fin 1 ↦ !![(a : ℂ), b; b, a])⁻¹ * wLinkIT) *ᵥ ![1, 0]) ≠ 0 := by
  have hsum : Complex.I • wReactanceXI.map Complex.ofReal +
      blockDiagonal (fun _ : Fin 1 ↦ !![(a : ℂ), b; b, a]) = blockDiagonal fun _ : Fin 1 ↦
        !![(a : ℂ) + Complex.I, (b : ℂ) + Complex.I; (b : ℂ) + Complex.I, a + Complex.I] := by
    ext ⟨i, g⟩ ⟨j, g'⟩; obtain rfl := Fin.eq_zero g; obtain rfl := Fin.eq_zero g'
    fin_cases i <;> fin_cases j <;> simp [wReactanceXI, add_comm]
  have hd : ((a : ℂ) + Complex.I) * (a + Complex.I) -
      ((b : ℂ) + Complex.I) * (b + Complex.I) ≠ 0 := fun h ↦ hab <| by
    have h1 := congr_arg Complex.re h; simp [Complex.mul_re] at h1; linarith [sq a, sq b]
  rw [hsum, block2x2_inv hd]
  have hdot : (![1, 0] : Fin 2 → ℂ) ⬝ᵥ ((wLinkRI * (((a + Complex.I) * (a + Complex.I) -
      (b + Complex.I) * (b + Complex.I))⁻¹ • blockDiagonal fun _ : Fin 1 ↦
        !![(a : ℂ) + Complex.I, -(b + Complex.I); -(b + Complex.I), a + Complex.I]) *
      wLinkIT) *ᵥ ![1, 0]) = (((a : ℂ) + Complex.I) * (a + Complex.I) -
        ((b : ℂ) + Complex.I) * (b + Complex.I))⁻¹ * (a + Complex.I) := by
    simp [wLinkRI, wLinkIT, dotProduct, mulVec, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  rw [hdot]; exact mul_ne_zero (inv_ne_zero hd) fun h ↦ ha <| by simpa using congr_arg Complex.re h

private theorem mimoPower_opt_pos_of_dot {H : Matrix (Fin 2) (Fin 2) ℂ} {g w : Fin 2 → ℂ}
    (hg : ‖WithLp.toLp 2 g‖ = 1) (hw : ‖WithLp.toLp 2 w‖ = 1) (hdot : g ⬝ᵥ (H *ᵥ w) ≠ 0) :
    0 < mimoPower 1 (dominantLeftSingularVec H) H (dominantRightSingularVec H) :=
  lt_of_lt_of_le (mul_pos one_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdot)))
    (mimoPower_le_mimoPower_dominantSingularVec zero_le_one H hw hg)

/-- Concrete `N_T = 2`, `N_I = 2`, `N_R = 2` non-vacuity witness jointly satisfying strict
passivity with mutual coupling, group-connected `Z`, forest-connected `Y`, group-connected `S`,
and strictly positive achievable MIMO received power across all three formulations. -/
theorem optimization_nonvacuity_witness :
    ∃ (Z_II : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)
      (X_I B_I : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
      (Θ : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)
      (Z_RI : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ) (Z_IT : Matrix (Fin 2 × Fin 1) (Fin 2) ℂ),
      let Z_I := Complex.I • X_I.map Complex.ofReal; let Y_I := Complex.I • B_I.map Complex.ofReal
      let H_Z := effectiveChannelZ 1 (0 : Matrix (Fin 2) (Fin 2) ℂ) Z_RI Z_IT Z_II Z_I
      let H_Y := effectiveChannelY 1 (0 : Matrix (Fin 2) (Fin 2) ℂ) Z_RI Z_IT Y_I
      let H_S := effectiveChannelS (0 : Matrix (Fin 2) (Fin 2) ℂ) Z_RI Z_IT Θ
      IsStrictlyPassiveImpedance Z_II 1 ∧ Z_II (0, 0) (1, 0) ≠ 0 ∧
        IsGroupConnectedZ Z_I ∧ IsForestConnectedY Y_I ∧ IsGroupConnectedS Θ ∧
        ‖WithLp.toLp 2 (dominantRightSingularVec H_Z)‖ = 1 ∧
        ‖WithLp.toLp 2 (dominantLeftSingularVec H_Z)‖ = 1 ∧
        0 < mimoPower 1 (dominantLeftSingularVec H_Z) H_Z (dominantRightSingularVec H_Z) ∧
        0 < mimoPower 1 (dominantLeftSingularVec H_Y) H_Y (dominantRightSingularVec H_Y) ∧
        0 < mimoPower 1 (dominantLeftSingularVec H_S) H_S (dominantRightSingularVec H_S) := by
  refine ⟨wCoupledZII, wReactanceXI, wReactanceXI, wScatteringTheta, wLinkRI, wLinkIT, ?_⟩
  have hsym : ∀ _ : Fin 1, (!![(1 : ℝ), 1; 1, 1])ᵀ = !![(1 : ℝ), 1; 1, 1] := fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hX : IsGroupConnectedZ (Complex.I • wReactanceXI.map Complex.ofReal) :=
    (isGroupConnectedZ_I_smul_iff wReactanceXI).mpr ⟨_, hsym, rfl⟩
  have hB : IsForestConnectedY (Complex.I • wReactanceXI.map Complex.ofReal) :=
    (isForestConnectedY_I_smul_iff wReactanceXI).mpr ⟨_, fun g ↦ ⟨hsym g,
      Matrix.isTridiagonal_iff.mpr fun i j hij ↦ by fin_cases i <;> fin_cases j <;> omega⟩, rfl⟩
  have hΘ : IsGroupConnectedS wScatteringTheta := by
    rw [isGroupConnectedS_def]; refine ⟨fun _ ↦ !![(0 : ℂ), 1; 1, 0], fun _ ↦ ⟨?_, ?_⟩, rfl⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp
  have hw0 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hg1 : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℂ)‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine ⟨wCoupledZII_strictlyPassive, by simp [wCoupledZII], hX, hB, hΘ,
    norm_dominantRightSingularVec _, norm_dominantLeftSingularVec _,
    mimoPower_opt_pos_of_dot hw0 hw0 ?_, mimoPower_opt_pos_of_dot hw0 hw0 ?_,
    mimoPower_opt_pos_of_dot hg1 hw0 ?_⟩
  · rw [effectiveChannelZ_def, zero_sub, smul_mulVec, dotProduct_smul, neg_mulVec,
      dotProduct_neg, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (by norm_num))
      (neg_ne_zero.mpr (wReactance_inv_dot_ne (by norm_num) (by norm_num)))
  · have h1blk : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) =
        blockDiagonal fun _ : Fin 1 ↦ !![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ);
          ((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] := by
      ext ⟨i, g⟩ ⟨j, g'⟩; obtain rfl := Fin.eq_zero g; obtain rfl := Fin.eq_zero g'
      fin_cases i <;> fin_cases j <;> simp
    rw [effectiveChannelY_def, neg_zero, zero_add, smul_mulVec, dotProduct_smul, h1blk, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (by norm_num))
      (wReactance_inv_dot_ne (by norm_num) (by norm_num))
  · simp [effectiveChannelS_def, wLinkRI, wLinkIT, wScatteringTheta, dotProduct, mulVec,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Joint non-vacuity witness showing all hypotheses of `alternatingOptZ_tendsto`,
`alternatingOptY_tendsto`, and `alternatingOptS_tendsto` are jointly satisfied on a nontrivial
coupled network with strictly positive convergent objective limits. -/
theorem alternatingOpt_nonvacuity_witness :
    ∃ (Z_II : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)
      (Z_RI : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ) (Z_IT : Matrix (Fin 2 × Fin 1) (Fin 2) ℂ)
      (wZ wY wS : ℕ → Fin 2 → ℂ) (gZ gY gS : ℕ → Fin 2 → ℂ)
      (X_I B_I : ℕ → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)
      (Θ : ℕ → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ),
      let H_Z := fun n ↦ effectiveChannelZ 1 (0 : Matrix (Fin 2) (Fin 2) ℂ) Z_RI Z_IT Z_II
        (Complex.I • (X_I n).map Complex.ofReal)
      let H_Y := fun n ↦ effectiveChannelY 1 (0 : Matrix (Fin 2) (Fin 2) ℂ) Z_RI Z_IT
        (Complex.I • (B_I n).map Complex.ofReal)
      let H_S := fun n ↦ effectiveChannelS (0 : Matrix (Fin 2) (Fin 2) ℂ) Z_RI Z_IT (Θ n)
      IsStrictlyPassiveImpedance Z_II 1 ∧ Z_II (0, 0) (1, 0) ≠ 0 ∧
      (∀ n, ‖WithLp.toLp 2 (wZ n)‖ = 1 ∧ ‖WithLp.toLp 2 (gZ n)‖ = 1) ∧
      (∀ n, ‖WithLp.toLp 2 (wY n)‖ = 1 ∧ ‖WithLp.toLp 2 (gY n)‖ = 1) ∧
      (∀ n, ‖WithLp.toLp 2 (wS n)‖ = 1 ∧ ‖WithLp.toLp 2 (gS n)‖ = 1) ∧
      (∀ n, IsGroupConnectedZ (Complex.I • (X_I n).map Complex.ofReal)) ∧
      (∀ n, IsForestConnectedY (Complex.I • (B_I n).map Complex.ofReal)) ∧
      (∀ n, IsGroupConnectedS (Θ n)) ∧
      (∀ n, mimoPower 1 (gZ (n + 1)) (H_Z n) (wZ (n + 1)) =
        1 * dominantSingularValue (H_Z n) ^ 2) ∧
      (∀ n, mimoPower 1 (gZ (n + 1)) (H_Z n) (wZ (n + 1)) ≤
        mimoPower 1 (gZ (n + 1)) (H_Z (n + 1)) (wZ (n + 1))) ∧
      (∀ n, mimoPower 1 (gY (n + 1)) (H_Y n) (wY (n + 1)) =
        1 * dominantSingularValue (H_Y n) ^ 2) ∧
      (∀ n, mimoPower 1 (gY (n + 1)) (H_Y n) (wY (n + 1)) ≤
        mimoPower 1 (gY (n + 1)) (H_Y (n + 1)) (wY (n + 1))) ∧
      (∀ n, mimoPower 1 (gS (n + 1)) (H_S n) (wS (n + 1)) =
        1 * dominantSingularValue (H_S n) ^ 2) ∧
      (∀ n, mimoPower 1 (gS (n + 1)) (H_S n) (wS (n + 1)) ≤
        mimoPower 1 (gS (n + 1)) (H_S (n + 1)) (wS (n + 1))) ∧
      Filter.Tendsto (fun n ↦ mimoPower 1 (gZ n) (H_Z n) (wZ n)) Filter.atTop
        (𝓝 (⨆ n, mimoPower 1 (gZ n) (H_Z n) (wZ n))) ∧
      Filter.Tendsto (fun n ↦ mimoPower 1 (gY n) (H_Y n) (wY n)) Filter.atTop
        (𝓝 (⨆ n, mimoPower 1 (gY n) (H_Y n) (wY n))) ∧
      Filter.Tendsto (fun n ↦ mimoPower 1 (gS n) (H_S n) (wS n)) Filter.atTop
        (𝓝 (⨆ n, mimoPower 1 (gS n) (H_S n) (wS n))) ∧
      0 < ⨆ n, mimoPower 1 (gZ n) (H_Z n) (wZ n) ∧
      0 < ⨆ n, mimoPower 1 (gY n) (H_Y n) (wY n) ∧
      0 < ⨆ n, mimoPower 1 (gS n) (H_S n) (wS n) := by
  let HZ₀ := effectiveChannelZ 1 (0 : Matrix (Fin 2) (Fin 2) ℂ) wLinkRI wLinkIT wCoupledZII
    (Complex.I • wReactanceXI.map Complex.ofReal)
  let HY₀ := effectiveChannelY 1 (0 : Matrix (Fin 2) (Fin 2) ℂ) wLinkRI wLinkIT
    (Complex.I • wReactanceXI.map Complex.ofReal)
  let HS₀ := effectiveChannelS (0 : Matrix (Fin 2) (Fin 2) ℂ) wLinkRI wLinkIT wScatteringTheta
  let wZ : ℕ → Fin 2 → ℂ := fun _ ↦ dominantRightSingularVec HZ₀
  let gZ : ℕ → Fin 2 → ℂ := fun _ ↦ dominantLeftSingularVec HZ₀
  let wY : ℕ → Fin 2 → ℂ := fun _ ↦ dominantRightSingularVec HY₀
  let gY : ℕ → Fin 2 → ℂ := fun _ ↦ dominantLeftSingularVec HY₀
  let wS : ℕ → Fin 2 → ℂ := fun _ ↦ dominantRightSingularVec HS₀
  let gS : ℕ → Fin 2 → ℂ := fun _ ↦ dominantLeftSingularVec HS₀
  let X_I : ℕ → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := fun _ ↦ wReactanceXI
  let Θ : ℕ → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ := fun _ ↦ wScatteringTheta
  have hsym : ∀ _ : Fin 1, (!![(1 : ℝ), 1; 1, 1])ᵀ = !![(1 : ℝ), 1; 1, 1] := fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hX : IsGroupConnectedZ (Complex.I • wReactanceXI.map Complex.ofReal) :=
    (isGroupConnectedZ_I_smul_iff wReactanceXI).mpr ⟨_, hsym, rfl⟩
  have hB : IsForestConnectedY (Complex.I • wReactanceXI.map Complex.ofReal) :=
    (isForestConnectedY_I_smul_iff wReactanceXI).mpr ⟨_, fun g ↦ ⟨hsym g,
      Matrix.isTridiagonal_iff.mpr fun i j hij ↦ by fin_cases i <;> fin_cases j <;> omega⟩, rfl⟩
  have hΘ : IsGroupConnectedS wScatteringTheta := by
    rw [isGroupConnectedS_def]; refine ⟨fun _ ↦ !![(0 : ℂ), 1; 1, 0], fun _ ↦ ⟨?_, ?_⟩, rfl⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp
  have hw0 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hg1 : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℂ)‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hZpos :
      0 < mimoPower 1 (dominantLeftSingularVec HZ₀) HZ₀ (dominantRightSingularVec HZ₀) := by
    refine mimoPower_opt_pos_of_dot hw0 hw0 ?_
    dsimp only [HZ₀]
    rw [effectiveChannelZ_def, zero_sub, smul_mulVec, dotProduct_smul, neg_mulVec, dotProduct_neg,
      smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (by norm_num))
      (neg_ne_zero.mpr (wReactance_inv_dot_ne (by norm_num) (by norm_num)))
  have hYpos :
      0 < mimoPower 1 (dominantLeftSingularVec HY₀) HY₀ (dominantRightSingularVec HY₀) := by
    refine mimoPower_opt_pos_of_dot hw0 hw0 ?_
    have h1blk : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) =
        blockDiagonal fun _ : Fin 1 ↦ !![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ);
          ((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] := by
      ext ⟨i, g⟩ ⟨j, g'⟩; obtain rfl := Fin.eq_zero g; obtain rfl := Fin.eq_zero g'
      fin_cases i <;> fin_cases j <;> simp
    dsimp only [HY₀]
    rw [effectiveChannelY_def, neg_zero, zero_add, smul_mulVec, dotProduct_smul, h1blk, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (by norm_num))
      (wReactance_inv_dot_ne (by norm_num) (by norm_num))
  have hSpos :
      0 < mimoPower 1 (dominantLeftSingularVec HS₀) HS₀ (dominantRightSingularVec HS₀) := by
    refine mimoPower_opt_pos_of_dot hg1 hw0 ?_
    simp [HS₀, effectiveChannelS_def, wLinkRI, wLinkIT, wScatteringTheta, dotProduct, mulVec,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hconvZ := alternatingOptZ_tendsto zero_le_one (0 : Matrix (Fin 2) (Fin 2) ℂ) wLinkRI wLinkIT
    wCoupledZII_strictlyPassive wZ gZ X_I (fun _ ↦ norm_dominantRightSingularVec _)
    (fun _ ↦ norm_dominantLeftSingularVec _) (fun _ ↦ hX)
    (fun _ ↦ mimoPower_dominantSingularVec_eq 1 HZ₀) (fun _ ↦ le_rfl)
  have hconvY := alternatingOptY_tendsto zero_le_one zero_lt_one (0 : Matrix (Fin 2) (Fin 2) ℂ)
    wLinkRI wLinkIT wY gY X_I (fun _ ↦ norm_dominantRightSingularVec _)
    (fun _ ↦ norm_dominantLeftSingularVec _) (fun _ ↦ hB)
    (fun _ ↦ mimoPower_dominantSingularVec_eq 1 HY₀) (fun _ ↦ le_rfl)
  have hconvS := alternatingOptS_tendsto zero_le_one (0 : Matrix (Fin 2) (Fin 2) ℂ) wLinkRI wLinkIT
    wS gS Θ (fun _ ↦ norm_dominantRightSingularVec _) (fun _ ↦ norm_dominantLeftSingularVec _)
    (fun _ ↦ hΘ) (fun _ ↦ mimoPower_dominantSingularVec_eq 1 HS₀) (fun _ ↦ le_rfl)
  refine ⟨wCoupledZII, wLinkRI, wLinkIT, wZ, wY, wS, gZ, gY, gS, X_I, X_I, Θ,
    wCoupledZII_strictlyPassive, by simp [wCoupledZII],
    fun _ ↦ ⟨norm_dominantRightSingularVec _, norm_dominantLeftSingularVec _⟩,
    fun _ ↦ ⟨norm_dominantRightSingularVec _, norm_dominantLeftSingularVec _⟩,
    fun _ ↦ ⟨norm_dominantRightSingularVec _, norm_dominantLeftSingularVec _⟩,
    fun _ ↦ hX, fun _ ↦ hB, fun _ ↦ hΘ,
    fun _ ↦ mimoPower_dominantSingularVec_eq 1 HZ₀, fun _ ↦ le_rfl,
    fun _ ↦ mimoPower_dominantSingularVec_eq 1 HY₀, fun _ ↦ le_rfl,
    fun _ ↦ mimoPower_dominantSingularVec_eq 1 HS₀, fun _ ↦ le_rfl,
    hconvZ.2.2, hconvY.2.2, hconvS.2.2,
    lt_of_lt_of_le hZpos (le_ciSup hconvZ.2.1 0),
    lt_of_lt_of_le hYpos (le_ciSup hconvY.2.1 0),
    lt_of_lt_of_le hSpos (le_ciSup hconvS.2.1 0)⟩

end NonVacuityWitness
end Papers.arxiv_2311_10561
