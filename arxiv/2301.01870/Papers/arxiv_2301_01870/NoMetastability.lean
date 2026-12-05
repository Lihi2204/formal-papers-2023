module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Grabovsky, Lev Truskinovsky, "A class
   of nonlinear elasticity problems with no local but many global minimizers",
   arXiv:2301.01870 (v1), https://arxiv.org/abs/2301.01870. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01870.ClapeyronGlobalMinimizers
public import Papers.arxiv_2301_01870.HadamardQuasiconvexification

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Rank-One Jump Segments and Absence of Metastability in Hard Devices

This module formalizes the remaining results of Section 2 of Yury Grabovsky and
Lev Truskinovsky, *A class of nonlinear elasticity problems with no local but many global
minimizers* (`arXiv:2301.01870v1`), under standard Lean axioms:

1. **Jump set equations and rank-one line instability (`\eqref{js}`,
   `\eqref{Weiert}`, `\eqref{phii}`, Lemma 2.3)**:
   - `SatisfiesJumpSetEquations`: the rank-one compatibility, traction continuity, conjugate
     continuity, and Maxwell jump equations across a phase interface.
   - `phase_interchange_stability_of_rankOneSupport`: proof of the phase interchange stability
     inequality $\langle \mathbf{P}_t - \mathbf{P}_-, \mathbf{H}_t - \mathbf{H}_- \rangle \le 0$
     (`\eqref{phii}`) along an open segment $\mathbf{H}_t = (1-t)\mathbf{H}_- + t\mathbf{H}_+$.
   - `not_rankOneSupportAt_openSegment_of_jumpSet` (Lemma 2.3): for $C^1$ energy densities, every
     interior point $\mathbf{H}_t$ ($0 < t < 1$) fails the Weierstrass rank-one convexity
     inequality `\eqref{Weiert}` whenever $(\mathbf{H}_-, \mathbf{H}_t)$ does not belong to the
     jump set.
2. **Absence of metastable strong local minimizers (`\eqref{translcalss}`,
   `\eqref{cx}`, Theorem 2.4, and Remark 2.5)**:
   - `eq_gradMatrix_of_sub_nonneg_eq_zero`: equality of first Piola–Kirchhoff stresses
     $W_{\mathbf{F}}(\mathbf{H}) = QW_{\mathbf{F}}(\mathbf{H})$ on the admissible gradient set
     $\mathcal{A}$.
   - `globalMinimizer_of_nullLagrangian_plus_supported` and
     `globalMinimizer_of_nullLagrangian_plus_convex`: if $QW(\mathbf{H}) = N(\mathbf{H}) +
     C(\mathbf{H})$ where $N$ is a null-Lagrangian and $C$ is $C^1$ smooth and convex (or
     supported at $\nabla u(x)$ a.e., Remark 2.5), then every Lipschitz equilibrium configuration
     with $\nabla u(x) \in \mathcal{A}$ a.e. is a global minimizer for prescribed Dirichlet
     boundary conditions.
   - `differentiable_biQuadraticPhiEnv` and `biQuadraticQuasiconvexRegularPart`: verification
     that the bi-quadratic Hadamard model (`\eqref{linisel}`) admits the $C^1$-convex
     decomposition $QW_0(\mathbf{H}) = -2\mu J_2(\mathbf{H}) + C(\mathbf{H})$.
-/

@[expose] public section

namespace Papers.arxiv_2301_01870

open Filter MeasureTheory Metric Set Topology
open scoped Matrix Matrix.Norms.Frobenius NNReal Topology

/-! ### 1. Jump Set Equations and Rank-One Segment Instability (Lemma 2.3) -/

section JumpSet

/-- **Jump set equations (`\eqref{js}`)**: a pair of matrices $(\mathbf{H}_-, \mathbf{H}_+)$ lies
on the jump set $\mathfrak{J}$ of $W$ if there exist $\mathbf{a} \in \mathbb{R}^m$ and
$\mathbf{n} \in \mathbb{R}^d$ such that
$$\llbracket \mathbf{H} \rrbracket = \mathbf{a} \otimes \mathbf{n}, \quad
  \llbracket W_{\mathbf{H}} \rrbracket \mathbf{n} = \mathbf{0}, \quad
  \llbracket W_{\mathbf{H}} \rrbracket^{\mathsf{T}} \mathbf{a} = \mathbf{0}, \quad
  \llbracket W \rrbracket = \langle \{W_{\mathbf{H}}\}, \llbracket \mathbf{H} \rrbracket \rangle,$$
where $\{W_{\mathbf{H}}\} = \frac{1}{2}(W_{\mathbf{H}}(\mathbf{H}_+) +
W_{\mathbf{H}}(\mathbf{H}_-))$. -/
def SatisfiesJumpSetEquations {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (HMinus HPlus : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  ∃ (a : Fin m → ℝ) (n : Fin d → ℝ),
    HPlus - HMinus = Matrix.vecMulVec a n ∧
    (gradMatrix W HPlus - gradMatrix W HMinus) *ᵥ n = 0 ∧
    (gradMatrix W HPlus - gradMatrix W HMinus)ᵀ *ᵥ a = 0 ∧
    W HPlus - W HMinus =
      Matrix.frobInner ((1 / 2 : ℝ) • (gradMatrix W HPlus + gradMatrix W HMinus))
        (HPlus - HMinus)

/-- Definitional formula for `SatisfiesJumpSetEquations`. -/
lemma satisfiesJumpSetEquations_def {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (HMinus HPlus : Matrix (Fin m) (Fin d) ℝ) :
    SatisfiesJumpSetEquations W HMinus HPlus =
      ∃ (a : Fin m → ℝ) (n : Fin d → ℝ),
        HPlus - HMinus = Matrix.vecMulVec a n ∧
        (gradMatrix W HPlus - gradMatrix W HMinus) *ᵥ n = 0 ∧
        (gradMatrix W HPlus - gradMatrix W HMinus)ᵀ *ᵥ a = 0 ∧
        W HPlus - W HMinus =
          Matrix.frobInner ((1 / 2 : ℝ) • (gradMatrix W HPlus + gradMatrix W HMinus))
            (HPlus - HMinus) := rfl

/-- Reflexivity of `SatisfiesJumpSetEquations`: every pair `(H, H)` trivially satisfies `\eqref{js}`
with `a = 0` and `n = 0`. -/
@[simp] theorem satisfiesJumpSetEquations_self {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (H : Matrix (Fin m) (Fin d) ℝ) :
    SatisfiesJumpSetEquations W H H :=
  ⟨0, 0, by ext i j; simp [Matrix.vecMulVec_apply], by simp, by simp, by simp⟩

/-- Pointwise Weierstrass rank-one convexity inequality (`\eqref{Weiert}`) at $\mathbf{H}_0$:
$$W(\mathbf{H}) \ge W(\mathbf{H}_0) + \langle W_{\mathbf{H}}(\mathbf{H}_0),
\mathbf{H} - \mathbf{H}_0 \rangle_{\mathrm{F}}
\quad \forall \mathbf{H} \text{ with } \mathrm{rank}(\mathbf{H} - \mathbf{H}_0) = 1.$$ -/
def IsRankOneSupportAt {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (H₀ : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  ∀ H : Matrix (Fin m) (Fin d) ℝ, (H - H₀).rank = 1 →
    W H ≥ W H₀ + Matrix.frobInner (gradMatrix W H₀) (H - H₀)

private lemma rank_vecMulVec_eq_one {m d : ℕ} {u : Fin m → ℝ} {v : Fin d → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) : (Matrix.vecMulVec u v).rank = 1 := by
  let A := Matrix.vecMulVec u v
  have hrange_le : LinearMap.range A.mulVecLin ≤ Submodule.span ℝ ({u} : Set (Fin m → ℝ)) := by
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨dotProduct v w, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hle1 : A.rank ≤ 1 :=
    (Submodule.finrank_mono hrange_le).trans (finrank_span_singleton hu).le
  have hne0 : A ≠ 0 := by
    intro h0
    obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    have hent := congr_fun (congr_fun h0 i₀) j₀
    simp [A, Matrix.vecMulVec_apply, hi₀, hj₀] at hent
  have hpos : 0 < A.rank := by
    by_contra h0
    have hr0 : A.rank = 0 := by omega
    have hbot : LinearMap.range A.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hr0
    apply hne0
    ext i j
    have hcol : A.mulVecLin (Pi.single j (1 : ℝ)) = 0 := by
      rw [← Submodule.mem_bot (R := ℝ), ← hbot]
      exact ⟨Pi.single j (1 : ℝ), rfl⟩
    have hcoli := congr_fun hcol i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoli
    exact hcoli
  exact le_antisymm hle1 hpos

private lemma frobInner_jump_eq_of_jumpSet {m d : ℕ} {W : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {HMinus HPlus : Matrix (Fin m) (Fin d) ℝ}
    (hjs : SatisfiesJumpSetEquations W HMinus HPlus) :
    W HPlus - W HMinus =
      Matrix.frobInner (gradMatrix W HMinus) (HPlus - HMinus) := by
  obtain ⟨a, n, hdiff, hPn, _, hMaxw⟩ := hjs
  have hPdiff : Matrix.frobInner (gradMatrix W HPlus - gradMatrix W HMinus) (HPlus
    - HMinus) = 0 := by
    rw [hdiff]
    change Matrix.frobInner (piolaKirchhoff W HPlus - piolaKirchhoff W HMinus)
      (Matrix.vecMulVec a n) = 0
    rw [Matrix.frobInner_sub_left, frobInner_piolaKirchhoff_vecMulVec,
      frobInner_piolaKirchhoff_vecMulVec, ← sub_dotProduct, ← Matrix.sub_mulVec]
    have h0 : (gradMatrix W HPlus - gradMatrix W HMinus) *ᵥ n = 0 := hPn
    rw [show (piolaKirchhoff W HPlus - piolaKirchhoff W HMinus) *ᵥ n = 0 from h0, zero_dotProduct]
  have hPeq : Matrix.frobInner (gradMatrix W HPlus) (HPlus - HMinus) =
      Matrix.frobInner (gradMatrix W HMinus) (HPlus - HMinus) := by
    rw [Matrix.frobInner_sub_left] at hPdiff; linarith
  rw [hMaxw, Matrix.frobInner_smul_left, Matrix.frobInner_add_left, hPeq]; ring

/-- **Phase interchange stability inequality (`\eqref{phii}`)** from the proof of Lemma 2.3:
if $(\mathbf{H}_-, \mathbf{H}_+)$ satisfies `\eqref{js}` with $\mathbf{H}_+ \ne \mathbf{H}_-$,
(i) `IsRankOneSupportAt W HMinus` holds, and $\mathbf{H}_t = (1-t)\mathbf{H}_- + t\mathbf{H}_+$
($0 < t < 1$) satisfies `IsRankOneSupportAt W Ht`, then
$$\langle \mathbf{P}_t - \mathbf{P}_-, \mathbf{H}_t - \mathbf{H}_- \rangle_{\mathrm{F}} \le 0$$
(and in fact equals zero, with Maxwell energy jump equality). -/
theorem phase_interchange_stability_of_rankOneSupport {m d : ℕ}
    {W : Matrix (Fin m) (Fin d) ℝ → ℝ} {HMinus HPlus : Matrix (Fin m) (Fin d) ℝ}
    (hjs : SatisfiesJumpSetEquations W HMinus HPlus)
    (hne : HPlus ≠ HMinus)
    (hsupp_minus : IsRankOneSupportAt W HMinus)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hsupp_t : IsRankOneSupportAt W ((1 - t) • HMinus + t • HPlus)) :
    let Ht := (1 - t) • HMinus + t • HPlus
    Matrix.frobInner (gradMatrix W Ht - gradMatrix W HMinus) (Ht - HMinus) ≤ 0 ∧
    W Ht - W HMinus =
      Matrix.frobInner ((1 / 2 : ℝ) • (gradMatrix W Ht + gradMatrix W HMinus)) (Ht - HMinus) := by
  dsimp only
  set Ht := (1 - t) • HMinus + t • HPlus
  have hjumpW := frobInner_jump_eq_of_jumpSet hjs
  obtain ⟨a, n, hdiff, _, _, _⟩ := hjs
  have ha0 : a ≠ 0 := by
    intro h0; apply hne; apply sub_eq_zero.mp
    rw [hdiff, h0]; ext i j; simp [Matrix.vecMulVec_apply]
  have hn0 : n ≠ 0 := by
    intro h0; apply hne; apply sub_eq_zero.mp
    rw [hdiff, h0]; ext i j; simp [Matrix.vecMulVec_apply]
  have hHt_sub_Hm : Ht - HMinus = t • (HPlus - HMinus) := by
    dsimp only [Ht]; ext i j; simp; ring
  have hHp_sub_Ht : HPlus - Ht = (1 - t) • (HPlus - HMinus) := by
    dsimp only [Ht]; ext i j; simp; ring
  have hHm_sub_Ht : HMinus - Ht = (-t) • (HPlus - HMinus) := by
    dsimp only [Ht]; ext i j; simp; ring
  have hrk1 : (Ht - HMinus).rank = 1 := by
    rw [hHt_sub_Hm, hdiff, show t • Matrix.vecMulVec a n = Matrix.vecMulVec (t • a) n by
      ext i j; simp [Matrix.vecMulVec_apply]; ring]
    exact rank_vecMulVec_eq_one (smul_ne_zero ht0.ne' ha0) hn0
  have hrk2 : (HPlus - Ht).rank = 1 := by
    rw [hHp_sub_Ht, hdiff, show (1 - t) • Matrix.vecMulVec a n = Matrix.vecMulVec ((1 - t) • a) n by
      ext i j; simp [Matrix.vecMulVec_apply]; ring]
    exact rank_vecMulVec_eq_one (smul_ne_zero (sub_ne_zero.mpr ht1.ne') ha0) hn0
  have hrk3 : (HMinus - Ht).rank = 1 := by
    rw [hHm_sub_Ht, hdiff, show (-t) • Matrix.vecMulVec a n = Matrix.vecMulVec ((-t) • a) n by
      ext i j; simp [Matrix.vecMulVec_apply]; ring]
    exact rank_vecMulVec_eq_one (smul_ne_zero (neg_ne_zero.mpr ht0.ne') ha0) hn0
  have h1 := hsupp_minus Ht hrk1
  have h2 := hsupp_t HPlus hrk2
  have h3 := hsupp_t HMinus hrk3
  rw [hHt_sub_Hm, Matrix.frobInner_smul_right] at h1
  rw [hHp_sub_Ht, Matrix.frobInner_smul_right] at h2
  rw [hHm_sub_Ht, Matrix.frobInner_smul_right] at h3
  have h_le : (1 - t) * Matrix.frobInner (gradMatrix W Ht - gradMatrix W HMinus) (HPlus
    - HMinus) ≤ 0 := by
    rw [Matrix.frobInner_sub_left]; nlinarith
  have h_ge : t * Matrix.frobInner (gradMatrix W Ht - gradMatrix W HMinus) (HPlus
    - HMinus) ≥ 0 := by
    rw [Matrix.frobInner_sub_left]; nlinarith
  have h_zero : Matrix.frobInner (gradMatrix W Ht - gradMatrix W HMinus) (HPlus - HMinus) = 0 := by
    have hle0 : Matrix.frobInner (gradMatrix W Ht - gradMatrix W HMinus) (HPlus - HMinus) ≤ 0 :=
      nonpos_of_mul_nonpos_right h_le (sub_pos.mpr ht1)
    have hge0 : 0 ≤ Matrix.frobInner (gradMatrix W Ht - gradMatrix W HMinus) (HPlus - HMinus) :=
      nonneg_of_mul_nonneg_right h_ge ht0
    linarith
  refine ⟨?_, ?_⟩
  · rw [hHt_sub_Hm, Matrix.frobInner_smul_right, h_zero, mul_zero]
  · rw [Matrix.frobInner_sub_left] at h_zero
    have ht_zero : t * Matrix.frobInner (gradMatrix W Ht) (HPlus - HMinus) =
        t * Matrix.frobInner (gradMatrix W HMinus) (HPlus - HMinus) := by
      linear_combination t * h_zero
    rw [hHt_sub_Hm, Matrix.frobInner_smul_left, Matrix.frobInner_add_left,
      Matrix.frobInner_smul_right, Matrix.frobInner_smul_right, sub_eq_zero.mp h_zero]
    ring_nf at *
    linarith

/-- **Lemma 2.3**: Let $(\mathbf{H}_-, \mathbf{H}_+)$ satisfy the jump
set equations `\eqref{js}` for a differentiable stored-energy density $W$. Suppose:
1. $W(\mathbf{H}) \ge W(\mathbf{H}_-) + \langle W_{\mathbf{H}}(\mathbf{H}_-),
   \mathbf{H} - \mathbf{H}_- \rangle_{\mathrm{F}}$ for all $\mathbf{H}$ with
   $\mathrm{rank}(\mathbf{H} - \mathbf{H}_-) = 1$;
2. None of the open-segment matrices $\mathbf{H}_t = (1-t)\mathbf{H}_- + t\mathbf{H}_+$
   ($0 < t < 1$) satisfies the jump set equations `\eqref{js}` with $\mathbf{H}_-$.
Then every $\mathbf{H}_t$ ($0 < t < 1$) fails the Weierstrass rank-one convexity inequality
`\eqref{Weiert}`. -/
theorem not_rankOneSupportAt_openSegment_of_jumpSet {m d : ℕ}
    {W : Matrix (Fin m) (Fin d) ℝ → ℝ} {HMinus HPlus : Matrix (Fin m) (Fin d) ℝ}
    (hW_diff : Differentiable ℝ W)
    (hjs : SatisfiesJumpSetEquations W HMinus HPlus)
    (hsupp_minus : IsRankOneSupportAt W HMinus)
    (hno_js : ∀ t : ℝ, 0 < t → t < 1 →
      ¬ SatisfiesJumpSetEquations W HMinus ((1 - t) • HMinus + t • HPlus)) :
    ∀ t : ℝ, 0 < t → t < 1 →
      ¬ IsRankOneSupportAt W ((1 - t) • HMinus + t • HPlus) := by
  intro t ht0 ht1 hsupp_t
  have hne : HPlus ≠ HMinus := by
    intro heq_H
    have heq : (1 - t) • HMinus + t • HPlus = HMinus := by
      rw [heq_H]; ext i j; simp; ring
    apply hno_js t ht0 ht1
    rw [heq]
    exact satisfiesJumpSetEquations_self W HMinus
  set Ht := (1 - t) • HMinus + t • HPlus
  obtain ⟨hphii, hMaxw⟩ :=
    phase_interchange_stability_of_rankOneSupport hjs hne hsupp_minus ht0 ht1 hsupp_t
  obtain ⟨a, n, hdiff, _, _, _⟩ := hjs
  have ha0 : a ≠ 0 := by
    intro h0; apply hne; apply sub_eq_zero.mp
    rw [hdiff, h0]; ext i j; simp [Matrix.vecMulVec_apply]
  have hn0 : n ≠ 0 := by
    intro h0; apply hne; apply sub_eq_zero.mp
    rw [hdiff, h0]; ext i j; simp [Matrix.vecMulVec_apply]
  have hHt_sub : Ht - HMinus = Matrix.vecMulVec (t • a) n := by
    have h1 : Ht - HMinus = t • (HPlus - HMinus) := by
      dsimp only [Ht]; ext i j; simp; ring
    rw [h1, hdiff]; ext i j; simp [Matrix.vecMulVec_apply]; ring
  have hW_Ht : W Ht = W HMinus + Matrix.frobInner (gradMatrix W HMinus) (Ht - HMinus) := by
    rw [Matrix.frobInner_sub_left] at hphii
    rw [Matrix.frobInner_smul_left, Matrix.frobInner_add_left] at hMaxw
    have hrk_Ht : (Ht - HMinus).rank = 1 := by
      rw [hHt_sub]
      exact rank_vecMulVec_eq_one (smul_ne_zero ht0.ne' ha0) hn0
    have h1 := hsupp_minus Ht hrk_Ht
    linarith
  have hpert_u : ∀ u : Fin m → ℝ,
      Matrix.frobInner (gradMatrix W Ht - gradMatrix W HMinus) (Matrix.vecMulVec u n) = 0 := by
    intro u
    let g : ℝ → ℝ := fun s ↦
      W (Ht + s • Matrix.vecMulVec u n) - W HMinus -
        Matrix.frobInner (gradMatrix W HMinus) ((Ht - HMinus) + s • Matrix.vecMulVec u n)
    have hg0 : g 0 = 0 := by simp [g, hW_Ht]
    have hmin_loc : IsLocalMin g 0 := by
      by_cases hu0 : u = 0
      · subst hu0; exact Filter.Eventually.of_forall fun s ↦ by simp [g]
      · obtain ⟨i₀, hi₀⟩ : ∃ i, a i ≠ 0 := by by_contra h; push Not at h; exact ha0 (funext h)
        let r : ℝ := t * |a i₀| / (|u i₀| + 1)
        have hr_pos : 0 < r := div_pos (mul_pos ht0 (abs_pos.mpr hi₀)) (by positivity)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with s hs
        by_cases hs0 : s = 0
        · subst hs0; exact le_rfl
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
          have hvec_ne : t • a + s • u ≠ 0 := by
            intro h0
            have hi := congr_fun h0 i₀
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
            have hbound : |s * u i₀| < t * |a i₀| := by
              rw [abs_mul]
              have hlt : |s| * (|u i₀| + 1) < t * |a i₀| := (lt_div_iff₀ (by positivity)).mp hs
              nlinarith [abs_nonneg s, abs_nonneg (u i₀)]
            have heq_abs : |t * a i₀| = |s * u i₀| := by
              rw [show t * a i₀ = -(s * u i₀) by linarith, abs_neg]
            rw [abs_mul, abs_of_pos ht0] at heq_abs
            linarith
          have hrk : ((Ht + s • Matrix.vecMulVec u n) - HMinus).rank = 1 := by
            have heqM : (Ht + s • Matrix.vecMulVec u n) - HMinus =
                Matrix.vecMulVec (t • a + s • u) n := by
              rw [add_sub_right_comm, hHt_sub]
              ext i j; simp [Matrix.vecMulVec_apply]; ring
            rw [heqM]; exact rank_vecMulVec_eq_one hvec_ne hn0
          have hsupp_s := hsupp_t (Ht + s • Matrix.vecMulVec u n) (by
            rw [add_sub_cancel_left, show s • Matrix.vecMulVec u n = Matrix.vecMulVec (s • u) n by
              ext i j; simp [Matrix.vecMulVec_apply]; ring]
            exact rank_vecMulVec_eq_one (smul_ne_zero hs0 hu0) hn0)
          have hsupp_m := hsupp_minus (Ht + s • Matrix.vecMulVec u n) hrk
          rw [add_sub_cancel_left, Matrix.frobInner_smul_right, hW_Ht] at hsupp_s
          rw [add_sub_right_comm, Matrix.frobInner_add_right,
            Matrix.frobInner_smul_right] at hsupp_m
          have hg0' : W (Ht + (0 : ℝ) • Matrix.vecMulVec u n) - W HMinus -
              Matrix.frobInner (gradMatrix W HMinus)
                ((Ht - HMinus) + (0 : ℝ) • Matrix.vecMulVec u n) = 0 := hg0
          dsimp only [g]
          rw [hg0', Matrix.frobInner_add_right, Matrix.frobInner_smul_right]
          linarith
    have hg_deriv : HasDerivAt g
        (Matrix.frobInner (gradMatrix W Ht - gradMatrix W HMinus) (Matrix.vecMulVec u n)) 0 := by
      have h1 := hasDerivAt_add_smul_frobInner_gradMatrix (hW_diff Ht) (Matrix.vecMulVec u n)
      have h2 : HasDerivAt (fun s : ℝ ↦
          Matrix.frobInner (gradMatrix W HMinus) ((Ht - HMinus) + s • Matrix.vecMulVec u n))
          (Matrix.frobInner (gradMatrix W HMinus) (Matrix.vecMulVec u n)) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦
            Matrix.frobInner (gradMatrix W HMinus) (Ht - HMinus) +
              s * Matrix.frobInner (gradMatrix W HMinus) (Matrix.vecMulVec u n))
            (Matrix.frobInner (gradMatrix W HMinus) (Matrix.vecMulVec u n)) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
            (Matrix.frobInner (gradMatrix W HMinus) (Matrix.vecMulVec u n))).const_add
            (Matrix.frobInner (gradMatrix W HMinus) (Ht - HMinus))
        convert hlin using 1; ext s
        rw [Matrix.frobInner_add_right, Matrix.frobInner_smul_right]
      convert (h1.sub_const (W HMinus)).sub h2 using 1
      rw [Matrix.frobInner_sub_left]
    exact hmin_loc.hasDerivAt_eq_zero hg_deriv
  have hpert_v : ∀ v : Fin d → ℝ,
      Matrix.frobInner (gradMatrix W Ht
        - gradMatrix W HMinus) (Matrix.vecMulVec (t • a) v) = 0 := by
    intro v
    let g : ℝ → ℝ := fun s ↦
      W (Ht + s • Matrix.vecMulVec (t • a) v) - W HMinus -
        Matrix.frobInner (gradMatrix W HMinus) ((Ht - HMinus) + s • Matrix.vecMulVec (t • a) v)
    have hg0 : g 0 = 0 := by simp [g, hW_Ht]
    have hmin_loc : IsLocalMin g 0 := by
      by_cases hv0 : v = 0
      · subst hv0
        have hzero : Matrix.vecMulVec (t • a) (0 : Fin d → ℝ) = 0 := by
          ext i j; simp [Matrix.vecMulVec_apply]
        exact Filter.Eventually.of_forall fun s ↦ by simp [g, hzero, hW_Ht]
      · obtain ⟨j₀, hj₀⟩ : ∃ j, n j ≠ 0 := by by_contra h; push Not at h; exact hn0 (funext h)
        let r : ℝ := |n j₀| / (|v j₀| + 1)
        have hr_pos : 0 < r := div_pos (abs_pos.mpr hj₀) (by positivity)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with s hs
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
        have hvec_ne : n + s • v ≠ 0 := by
          intro h0
          have hj := congr_fun h0 j₀
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
          have hbound : |s * v j₀| < |n j₀| := by
            rw [abs_mul]
            have hlt : |s| * (|v j₀| + 1) < |n j₀| := (lt_div_iff₀ (by positivity)).mp hs
            nlinarith [abs_nonneg s, abs_nonneg (v j₀)]
          have heq_abs : |n j₀| = |s * v j₀| := by
            rw [show n j₀ = -(s * v j₀) by linarith, abs_neg]
          linarith
        have hrk : ((Ht + s • Matrix.vecMulVec (t • a) v) - HMinus).rank = 1 := by
          have heqM : (Ht + s • Matrix.vecMulVec (t • a) v) - HMinus =
              Matrix.vecMulVec (t • a) (n + s • v) := by
            rw [add_sub_right_comm, hHt_sub]
            ext i j; simp [Matrix.vecMulVec_apply]; ring
          rw [heqM]; exact rank_vecMulVec_eq_one (smul_ne_zero ht0.ne' ha0) hvec_ne
        have hsupp_m := hsupp_minus (Ht + s • Matrix.vecMulVec (t • a) v) hrk
        rw [add_sub_right_comm, Matrix.frobInner_add_right, Matrix.frobInner_smul_right] at hsupp_m
        have hg0' : W (Ht + (0 : ℝ) • Matrix.vecMulVec (t • a) v) - W HMinus -
            Matrix.frobInner (gradMatrix W HMinus)
              ((Ht - HMinus) + (0 : ℝ) • Matrix.vecMulVec (t • a) v) = 0 := hg0
        dsimp only [g]
        rw [hg0', Matrix.frobInner_add_right, Matrix.frobInner_smul_right]
        linarith
    have hg_deriv : HasDerivAt g
        (Matrix.frobInner (gradMatrix W Ht
          - gradMatrix W HMinus) (Matrix.vecMulVec (t • a) v)) 0 := by
      have h1 := hasDerivAt_add_smul_frobInner_gradMatrix (hW_diff Ht) (Matrix.vecMulVec (t • a) v)
      have h2 : HasDerivAt (fun s : ℝ ↦
          Matrix.frobInner (gradMatrix W HMinus) ((Ht - HMinus) + s • Matrix.vecMulVec (t • a) v))
          (Matrix.frobInner (gradMatrix W HMinus) (Matrix.vecMulVec (t • a) v)) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦
            Matrix.frobInner (gradMatrix W HMinus) (Ht - HMinus) +
              s * Matrix.frobInner (gradMatrix W HMinus) (Matrix.vecMulVec (t • a) v))
            (Matrix.frobInner (gradMatrix W HMinus) (Matrix.vecMulVec (t • a) v)) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
            (Matrix.frobInner (gradMatrix W HMinus) (Matrix.vecMulVec (t • a) v))).const_add
            (Matrix.frobInner (gradMatrix W HMinus) (Ht - HMinus))
        convert hlin using 1; ext s
        rw [Matrix.frobInner_add_right, Matrix.frobInner_smul_right]
      convert (h1.sub_const (W HMinus)).sub h2 using 1
      rw [Matrix.frobInner_sub_left]
    exact hmin_loc.hasDerivAt_eq_zero hg_deriv
  have hPn : (gradMatrix W Ht - gradMatrix W HMinus) *ᵥ n = 0 := by
    have hdot := hpert_u ((gradMatrix W Ht - gradMatrix W HMinus) *ᵥ n)
    change Matrix.frobInner (piolaKirchhoff W Ht - piolaKirchhoff W HMinus)
      (Matrix.vecMulVec ((gradMatrix W Ht - gradMatrix W HMinus) *ᵥ n) n) = 0 at hdot
    rw [Matrix.frobInner_sub_left, frobInner_piolaKirchhoff_vecMulVec,
      frobInner_piolaKirchhoff_vecMulVec, ← sub_dotProduct, ← Matrix.sub_mulVec] at hdot
    ext i
    have hle_sum := Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (((gradMatrix W Ht
      - gradMatrix W HMinus) *ᵥ n) k))
      (Finset.mem_univ i)
    have hsum0 : ∑ k : Fin m, ((gradMatrix W Ht - gradMatrix W HMinus) *ᵥ n) k *
        ((gradMatrix W Ht - gradMatrix W HMinus) *ᵥ n) k = 0 := hdot
    have hi0 : ((gradMatrix W Ht - gradMatrix W HMinus) *ᵥ n) i = 0 := by
      nlinarith [mul_self_nonneg (((gradMatrix W Ht - gradMatrix W HMinus) *ᵥ n) i)]
    exact hi0
  have hPa : (gradMatrix W Ht - gradMatrix W HMinus)ᵀ *ᵥ (t • a) = 0 := by
    have hdot := hpert_v ((gradMatrix W Ht - gradMatrix W HMinus)ᵀ *ᵥ (t • a))
    rw [Matrix.frobInner_eq_sum] at hdot
    have hdot' : dotProduct ((gradMatrix W Ht - gradMatrix W HMinus)ᵀ *ᵥ (t • a))
        ((gradMatrix W Ht - gradMatrix W HMinus)ᵀ *ᵥ (t • a)) = 0 := by
      rw [← hdot]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.vecMulVec_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    ext j
    have hle_sum := Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (((gradMatrix W Ht
      - gradMatrix W HMinus)ᵀ *ᵥ (t • a)) k))
      (Finset.mem_univ j)
    have hsum0 : ∑ k : Fin d, ((gradMatrix W Ht - gradMatrix W HMinus)ᵀ *ᵥ (t • a)) k *
        ((gradMatrix W Ht - gradMatrix W HMinus)ᵀ *ᵥ (t • a)) k = 0 := hdot'
    have hj0 : ((gradMatrix W Ht - gradMatrix W HMinus)ᵀ *ᵥ (t • a)) j = 0 := by
      nlinarith [mul_self_nonneg (((gradMatrix W Ht - gradMatrix W HMinus)ᵀ *ᵥ (t • a)) j)]
    exact hj0
  exact hno_js t ht0 ht1 ⟨t • a, n, hHt_sub, hPn, hPa, hMaxw⟩

end JumpSet

/-! ### 2. Absence of Metastable Strong Local Minimizers (Theorem 2.4 & Remark 2.5) -/

section NoMetastability

/-- **Stress equality on the admissible gradient set (Theorem 2.4 proof, line 967)**:
if $W_2 \le W_1$ everywhere and both $W_1, W_2$ are Fréchet differentiable at $\mathbf{H}$ with
$W_1(\mathbf{H}) = W_2(\mathbf{H})$, then $W_{1,\mathbf{F}}(\mathbf{H}) =
W_{2,\mathbf{F}}(\mathbf{H})$. -/
theorem eq_gradMatrix_of_sub_nonneg_eq_zero {m d : ℕ}
    {W₁ W₂ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {H : Matrix (Fin m) (Fin d) ℝ}
    (hW₁ : DifferentiableAt ℝ W₁ H) (hW₂ : DifferentiableAt ℝ W₂ H)
    (hle : ∀ G, W₂ G ≤ W₁ G) (heq : W₁ H = W₂ H) :
    gradMatrix W₁ H = gradMatrix W₂ H := by
  have hmin : IsLocalMin (fun G ↦ W₁ G - W₂ G) H :=
    Filter.Eventually.of_forall fun G ↦ by linarith [hle G]
  have hfd : HasFDerivAt (fun G ↦ W₁ G - W₂ G) (fderiv ℝ W₁ H - fderiv ℝ W₂ H) H :=
    hW₁.hasFDerivAt.sub hW₂.hasFDerivAt
  have h0 := hmin.hasFDerivAt_eq_zero hfd
  have h12 : fderiv ℝ W₁ H = fderiv ℝ W₂ H := sub_eq_zero.mp h0
  ext i j
  exact DFunLike.congr_fun h12 (Matrix.single i j 1)

/-- Dirichlet null-Lagrangian property on $\Omega \subset \mathbb{R}^d$:
$\int_\Omega N(\nabla v)\, dx = \int_\Omega N(\nabla u)\, dx$ whenever $u, v$ are Lipschitz and
agree on $\partial\Omega$. -/
def IsNullLagrangianOn {m d : ℕ} (Ω : Set (Fin d → ℝ))
    (N : Matrix (Fin m) (Fin d) ℝ → ℝ) : Prop :=
  ∀ u v : (Fin d → ℝ) → (Fin m → ℝ),
    (∃ L : NNReal, LipschitzWith L u) →
    (∃ L : NNReal, LipschitzWith L v) →
    (∀ x ∈ frontier Ω, v x = u x) →
    ∫ x in Ω, N (jacobianMatrix v x) = ∫ x in Ω, N (jacobianMatrix u x)

/-- Weak Euler–Lagrange equilibrium condition tested against Lipschitz variations $\eta$ vanishing
on $\partial\Omega$. -/
def SatisfiesZeroBoundaryEulerLagrange {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (Ω : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ η : (Fin d → ℝ) → (Fin m → ℝ),
    (∃ L : NNReal, LipschitzWith L η) →
    (∀ x ∈ frontier Ω, η x = 0) →
    ∫ x in Ω, Matrix.frobInner (gradMatrix W (jacobianMatrix u x)) (jacobianMatrix η x) = 0

/-- **Theorem 2.4 and Remark 2.5 (Sivaloganathan–Spector extension)**:
Suppose $QW(\mathbf{H}) = N(\mathbf{H}) + C(\mathbf{H})$ (`\eqref{translcalss}`) where $N$ is a
null-Lagrangian and $C$ satisfies the supporting hyperplane inequality
$C(\mathbf{G}) \ge C(\mathbf{H}) + \langle C_{\mathbf{F}}(\mathbf{H}), \mathbf{G} - \mathbf{H}
\rangle_{\mathrm{F}}$ at $\mathbf{H} = \nabla u(x)$ for a.e. $x \in \Omega$ (in particular when
$C$ is convex and $C^1$ smooth). If $u$ is a Lipschitz equilibrium with $\nabla u(x) \in
\mathcal{A}$ a.e., then $u$ is a global minimizer among all Lipschitz competitors $v$ agreeing with
$u$ on $\partial\Omega$:
$$\int_{\Omega} W(\nabla u)\, dx \le \int_{\Omega} W(\nabla v)\, dx.$$ -/
theorem globalMinimizer_of_nullLagrangian_plus_supported {m d : ℕ}
    {W QW N C : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {Ω : Set (Fin d → ℝ)}
    (hQW_le : ∀ G, QW G ≤ W G)
    (hQW_decomp : ∀ G, QW G = N G + C G)
    (hN_null : IsNullLagrangianOn Ω N)
    {u : (Fin d → ℝ) → (Fin m → ℝ)}
    (hu_lip : ∃ L : NNReal, LipschitzWith L u)
    (hW_el : SatisfiesZeroBoundaryEulerLagrange W Ω u)
    (hN_el : SatisfiesZeroBoundaryEulerLagrange N Ω u)
    (hW_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ W (jacobianMatrix u x))
    (hQW_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ QW (jacobianMatrix u x))
    (hN_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ N (jacobianMatrix u x))
    (hadm : ∀ᵐ x ∂volume.restrict Ω, W (jacobianMatrix u x) = QW (jacobianMatrix u x))
    (hC_supp : ∀ᵐ x ∂volume.restrict Ω, ∀ G : Matrix (Fin m) (Fin d) ℝ,
      C G ≥ C (jacobianMatrix u x) +
        Matrix.frobInner (gradMatrix C (jacobianMatrix u x)) (G - jacobianMatrix u x))
    {v : (Fin d → ℝ) → (Fin m → ℝ)}
    (hv_lip : ∃ L : NNReal, LipschitzWith L v)
    (hv_bc : ∀ x ∈ frontier Ω, v x = u x)
    (hWu_int : IntegrableOn (fun x ↦ W (jacobianMatrix u x)) Ω)
    (hWv_int : IntegrableOn (fun x ↦ W (jacobianMatrix v x)) Ω)
    (hQWu_int : IntegrableOn (fun x ↦ QW (jacobianMatrix u x)) Ω)
    (hQWv_int : IntegrableOn (fun x ↦ QW (jacobianMatrix v x)) Ω)
    (hNu_int : IntegrableOn (fun x ↦ N (jacobianMatrix u x)) Ω)
    (hNv_int : IntegrableOn (fun x ↦ N (jacobianMatrix v x)) Ω)
    (hCu_int : IntegrableOn (fun x ↦ C (jacobianMatrix u x)) Ω)
    (hCv_int : IntegrableOn (fun x ↦ C (jacobianMatrix v x)) Ω)
    (hWpair_int : IntegrableOn
      (fun x ↦ Matrix.frobInner (gradMatrix W (jacobianMatrix u x))
        (jacobianMatrix (fun z ↦ v z - u z) x)) Ω)
    (hNpair_int : IntegrableOn
      (fun x ↦ Matrix.frobInner (gradMatrix N (jacobianMatrix u x))
        (jacobianMatrix (fun z ↦ v z - u z) x)) Ω) :
    ∫ x in Ω, W (jacobianMatrix u x) ≤ ∫ x in Ω, W (jacobianMatrix v x) := by
  let η : (Fin d → ℝ) → (Fin m → ℝ) := fun z ↦ v z - u z
  obtain ⟨Lu, hLu⟩ := hu_lip
  obtain ⟨Lv, hLv⟩ := hv_lip
  have hη_lip : ∃ L : NNReal, LipschitzWith L η := by
    refine ⟨Lv + Lu, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖(v x - u x) - (v y - u y)‖ = ‖(v x - v y) - (u x - u y)‖ := by congr 1; abel
      _ ≤ ‖v x - v y‖ + ‖u x - u y‖ := norm_sub_le _ _
      _ ≤ Lv * dist x y + Lu * dist x y :=
          add_le_add (by simpa [dist_eq_norm] using hLv.dist_le_mul x y)
            (by simpa [dist_eq_norm] using hLu.dist_le_mul x y)
      _ = ↑(Lv + Lu) * dist x y := by push_cast; ring
  have hη_bc : ∀ x ∈ frontier Ω, η x = 0 := fun x hx ↦ sub_eq_zero.mpr (hv_bc x hx)
  have hae_pair : ∀ᵐ x ∂volume.restrict Ω,
      Matrix.frobInner (gradMatrix C (jacobianMatrix u x)) (jacobianMatrix η x) =
        Matrix.frobInner (gradMatrix W (jacobianMatrix u x)) (jacobianMatrix η x) -
          Matrix.frobInner (gradMatrix N (jacobianMatrix u x)) (jacobianMatrix η x) := by
    filter_upwards [hW_diff, hQW_diff, hN_diff, hadm] with x hWx hQWx hNx hadmx
    have hgradW : gradMatrix W (jacobianMatrix u x) = gradMatrix QW (jacobianMatrix u x) :=
      eq_gradMatrix_of_sub_nonneg_eq_zero hWx hQWx hQW_le hadmx
    have hgradC : gradMatrix C (jacobianMatrix u x) =
        gradMatrix QW (jacobianMatrix u x) - gradMatrix N (jacobianMatrix u x) := by
      ext i j
      have hC_eq : C = QW - N := funext fun G ↦ by simp only [Pi.sub_apply]; linarith [hQW_decomp G]
      have hfd : fderiv ℝ (QW - N) (jacobianMatrix u x) =
          fderiv ℝ QW (jacobianMatrix u x) - fderiv ℝ N (jacobianMatrix u x) :=
        (hQWx.hasFDerivAt.sub hNx.hasFDerivAt).fderiv
      rw [hC_eq, Matrix.sub_apply, gradMatrix_apply, gradMatrix_apply, gradMatrix_apply, hfd]
      simp
    rw [hgradC, hgradW, Matrix.frobInner_sub_left]
  have hCpair_int : IntegrableOn
      (fun x ↦ Matrix.frobInner (gradMatrix C (jacobianMatrix u x)) (jacobianMatrix η x)) Ω :=
    (hWpair_int.sub hNpair_int).congr_fun_ae (hae_pair.mono fun _ hx ↦ hx.symm)
  have hC_el : ∫ x in Ω,
      Matrix.frobInner (gradMatrix C (jacobianMatrix u x)) (jacobianMatrix η x) = 0 := by
    rw [integral_congr_ae hae_pair, integral_sub hWpair_int hNpair_int,
      hW_el η hη_lip hη_bc, hN_el η hη_lip hη_bc, sub_self]
  have hae_jac : ∀ᵐ x ∂volume.restrict Ω,
      jacobianMatrix η x = jacobianMatrix v x - jacobianMatrix u x := by
    filter_upwards [ae_restrict_of_ae hLu.ae_differentiableAt,
      ae_restrict_of_ae hLv.ae_differentiableAt] with x hux hvx
    ext i j
    have hη_eq : η = v - u := rfl
    simp only [hη_eq, jacobianMatrix_apply, Matrix.sub_apply]
    rw [(hvx.hasFDerivAt.sub hux.hasFDerivAt).fderiv, sub_apply, Pi.sub_apply]
  have hae_C_ineq : ∀ᵐ x ∂volume.restrict Ω,
      C (jacobianMatrix u x) +
        Matrix.frobInner (gradMatrix C (jacobianMatrix u x)) (jacobianMatrix η x) ≤
          C (jacobianMatrix v x) := by
    filter_upwards [hC_supp, hae_jac] with x hx hjac
    rw [hjac]; exact hx (jacobianMatrix v x)
  have hC_int_le : ∫ x in Ω, C (jacobianMatrix u x) ≤ ∫ x in Ω, C (jacobianMatrix v x) := by
    have h1 : ∫ x in Ω, (C (jacobianMatrix u x) +
        Matrix.frobInner (gradMatrix C (jacobianMatrix u x)) (jacobianMatrix η x)) ≤
        ∫ x in Ω, C (jacobianMatrix v x) :=
      integral_mono_ae (hCu_int.add hCpair_int) hCv_int hae_C_ineq
    rw [integral_add hCu_int hCpair_int, hC_el, add_zero] at h1
    exact h1
  have hQW_u_eq : ∫ x in Ω, QW (jacobianMatrix u x) =
      (∫ x in Ω, N (jacobianMatrix u x)) + ∫ x in Ω, C (jacobianMatrix u x) := by
    simp_rw [hQW_decomp]; exact integral_add hNu_int hCu_int
  have hQW_v_eq : ∫ x in Ω, QW (jacobianMatrix v x) =
      (∫ x in Ω, N (jacobianMatrix v x)) + ∫ x in Ω, C (jacobianMatrix v x) := by
    simp_rw [hQW_decomp]; exact integral_add hNv_int hCv_int
  have hW_u_eq : ∫ x in Ω, W (jacobianMatrix u x) = ∫ x in Ω, QW (jacobianMatrix u x) := by
    refine sub_eq_zero.mp ?_
    rw [← integral_sub hWu_int hQWu_int]
    exact integral_eq_zero_of_ae (hadm.mono fun _ hx ↦ sub_eq_zero.mpr hx)
  have hQW_v_le : ∫ x in Ω, QW (jacobianMatrix v x) ≤ ∫ x in Ω, W (jacobianMatrix v x) :=
    integral_mono_ae hQWv_int hWv_int (Eventually.of_forall fun x ↦ hQW_le (jacobianMatrix v x))
  have hN_eq : ∫ x in Ω, N (jacobianMatrix v x) = ∫ x in Ω, N (jacobianMatrix u x) :=
    hN_null u v ⟨Lu, hLu⟩ ⟨Lv, hLv⟩ hv_bc
  linarith

/-- Supporting hyperplane inequality for a globally convex, Fréchet differentiable matrix function
$C : \mathbb{M}^{m \times d} \to \mathbb{R}$:
$$C(\mathbf{G}) \ge C(\mathbf{H}) + \langle C_{\mathbf{F}}(\mathbf{H}),
\mathbf{G} - \mathbf{H} \rangle_{\mathrm{F}}.$$ -/
theorem convex_frobInner_gradMatrix_le {m d : ℕ}
    {C : Matrix (Fin m) (Fin d) ℝ → ℝ}
    (hC_conv : ConvexOn ℝ Set.univ C)
    (hC_diff : Differentiable ℝ C)
    (H G : Matrix (Fin m) (Fin d) ℝ) :
    C G ≥ C H + Matrix.frobInner (gradMatrix C H) (G - H) := by
  let g : ℝ → ℝ := fun t ↦ C (H + t • (G - H))
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcomb : H + (a * x + b * y) • (G - H) =
        a • (H + x • (G - H)) + b • (H + y • (G - H)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      calc H i j + (a * x + b * y) * (G i j - H i j)
          = (a + b) * H i j + (a * x + b * y) * (G i j - H i j) := by rw [hab, one_mul]
        _ = a * (H i j + x * (G i j - H i j)) + b * (H i j + y * (G i j - H i j)) := by ring
    simp only [g, smul_eq_mul, hcomb]
    exact hC_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hg_deriv : HasDerivAt g (Matrix.frobInner (gradMatrix C H) (G - H)) 0 :=
    hasDerivAt_add_smul_frobInner_gradMatrix (hC_diff H) (G - H)
  have hlim : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (Matrix.frobInner (gradMatrix C H) (G - H))) :=
    (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hle : Matrix.frobInner (gradMatrix C H) (G - H) ≤ g 1 - g 0 := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope g 0 t ≤ g 1 - g 0 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht ht1
      have ht_mem : t = (1 - t) * 0 + t * 1 := by ring
      have hconv_t : g ((1 - t) • (0 : ℝ) + t • (1 : ℝ)) ≤
          (1 - t) • g 0 + t • g 1 :=
        hg_conv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
          (sub_nonneg.mpr ht1.le) ht.le (by ring)
      simp only [smul_eq_mul] at hconv_t
      rw [← ht_mem] at hconv_t
      rw [slope_def_field, sub_zero, div_le_iff₀ ht]
      nlinarith
    exact le_of_tendsto hlim hev
  have hg1 : g 1 = C G := by dsimp only [g]; simp
  have hg0 : g 0 = C H := by dsimp only [g]; simp
  linarith

/-- **Theorem 2.4**: if $QW(\mathbf{H}) = N(\mathbf{H}) + C(\mathbf{H})$
(`\eqref{translcalss}`) where $N$ is a null-Lagrangian and $C$ is globally convex and
differentiable, then any Lipschitz equilibrium configuration $u$ with $\nabla u(x) \in \mathcal{A}$
a.e. is a global energy minimizer for prescribed Dirichlet boundary conditions. -/
theorem globalMinimizer_of_nullLagrangian_plus_convex {m d : ℕ}
    {W QW N C : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {Ω : Set (Fin d → ℝ)}
    (hQW_le : ∀ G, QW G ≤ W G)
    (hQW_decomp : ∀ G, QW G = N G + C G)
    (hN_null : IsNullLagrangianOn Ω N)
    (hC_conv : ConvexOn ℝ Set.univ C)
    (hC_diff : Differentiable ℝ C)
    {u : (Fin d → ℝ) → (Fin m → ℝ)}
    (hu_lip : ∃ L : NNReal, LipschitzWith L u)
    (hW_el : SatisfiesZeroBoundaryEulerLagrange W Ω u)
    (hN_el : SatisfiesZeroBoundaryEulerLagrange N Ω u)
    (hW_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ W (jacobianMatrix u x))
    (hQW_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ QW (jacobianMatrix u x))
    (hN_diff : ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ N (jacobianMatrix u x))
    (hadm : ∀ᵐ x ∂volume.restrict Ω, W (jacobianMatrix u x) = QW (jacobianMatrix u x))
    {v : (Fin d → ℝ) → (Fin m → ℝ)}
    (hv_lip : ∃ L : NNReal, LipschitzWith L v)
    (hv_bc : ∀ x ∈ frontier Ω, v x = u x)
    (hWu_int : IntegrableOn (fun x ↦ W (jacobianMatrix u x)) Ω)
    (hWv_int : IntegrableOn (fun x ↦ W (jacobianMatrix v x)) Ω)
    (hQWu_int : IntegrableOn (fun x ↦ QW (jacobianMatrix u x)) Ω)
    (hQWv_int : IntegrableOn (fun x ↦ QW (jacobianMatrix v x)) Ω)
    (hNu_int : IntegrableOn (fun x ↦ N (jacobianMatrix u x)) Ω)
    (hNv_int : IntegrableOn (fun x ↦ N (jacobianMatrix v x)) Ω)
    (hCu_int : IntegrableOn (fun x ↦ C (jacobianMatrix u x)) Ω)
    (hCv_int : IntegrableOn (fun x ↦ C (jacobianMatrix v x)) Ω)
    (hWpair_int : IntegrableOn
      (fun x ↦ Matrix.frobInner (gradMatrix W (jacobianMatrix u x))
        (jacobianMatrix (fun z ↦ v z - u z) x)) Ω)
    (hNpair_int : IntegrableOn
      (fun x ↦ Matrix.frobInner (gradMatrix N (jacobianMatrix u x))
        (jacobianMatrix (fun z ↦ v z - u z) x)) Ω) :
    ∫ x in Ω, W (jacobianMatrix u x) ≤ ∫ x in Ω, W (jacobianMatrix v x) :=
  globalMinimizer_of_nullLagrangian_plus_supported hQW_le hQW_decomp hN_null hu_lip hW_el hN_el
    hW_diff hQW_diff hN_diff hadm
    (Eventually.of_forall fun _ G ↦ convex_frobInner_gradMatrix_le hC_conv hC_diff _ G)
    hv_lip hv_bc hWu_int hWv_int hQWu_int hQWv_int hNu_int hNv_int hCu_int hCv_int
    hWpair_int hNpair_int

private lemma hasDerivAt_sq_max_zero (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      simp [max_eq_left ht.le]
    rw [max_eq_left hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_).mono_left nhdsWithin_le_nhds
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [slope_def_field, Real.dist_eq, sub_zero, sub_zero, max_self, zero_pow two_ne_zero,
      sub_zero]
    by_cases ht0 : t = 0
    · subst ht0; simpa using hε
    · rcases le_total t 0 with hle | hge
      · rw [max_eq_left hle, zero_pow two_ne_zero, zero_div, abs_zero]; exact hε
      · rw [max_eq_right hge, sq, mul_div_cancel_right₀ t ht0, abs_of_nonneg hge]
        rwa [abs_of_nonneg hge] at ht
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ 2) =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      simp [max_eq_right ht.le]
    rw [max_eq_right hx.le]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).mul (hasDerivAt_id' x) using 1
      · ext t; exact sq t
      · ring
    exact hsq.congr_of_eventuallyEq hev

/-- Global $C^1$ differentiability of the bi-quadratic convex envelope `biQuadraticPhiEnv` on
$\mathbb{R}$. -/
theorem differentiable_biQuadraticPhiEnv (d : ℕ) (κ₀ θ_p f₀ μ : ℝ) :
    Differentiable ℝ (biQuadraticPhiEnv d κ₀ θ_p f₀ μ) := by
  intro θ
  let A : ℝ := κ₀ + ((d - 1 : ℝ) / d) * μ
  let θ₁ : ℝ := binodalLeft d κ₀ θ_p f₀ μ
  let θ₂ : ℝ := binodalRight d κ₀ θ_p f₀ μ
  have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ 2 * A * θ₁ * t - A * θ₁ ^ 2) θ := by fun_prop
  have h2 : DifferentiableAt ℝ (fun t : ℝ ↦ (max 0 (θ₁ - t)) ^ 2) θ := by
    simpa [Function.comp_def] using
      ((hasDerivAt_sq_max_zero (θ₁ - θ)).comp θ
        ((hasDerivAt_id' θ).const_sub θ₁)).differentiableAt
  have h3 : DifferentiableAt ℝ (fun t : ℝ ↦ (max 0 (t - θ₂)) ^ 2) θ := by
    simpa [Function.comp_def] using
      ((hasDerivAt_sq_max_zero (θ - θ₂)).comp θ
        ((hasDerivAt_id' θ).sub_const θ₂)).differentiableAt
  exact (h1.add (h2.const_mul A)).add (h3.const_mul A)

/-- Convex $C^1$ regular part $C(\mathbf{H})$ in the decomposition `\eqref{translcalss}` of the
bi-quadratic Hadamard quasiconvexification $QW_0(\mathbf{H}) = -2\mu J_2(\mathbf{H}) +
C(\mathbf{H})$:
$$C(\mathbf{H}) = \Phi^{**}(\mathrm{Tr}\,\mathbf{H}) +
\frac{\mu}{4}|\mathbf{H} - \mathbf{H}^{\mathsf{T}}|^2.$$ -/
noncomputable def biQuadraticQuasiconvexRegularPart {d : ℕ}
    (κ₀ θ_p f₀ μ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  biQuadraticPhiEnv d κ₀ θ_p f₀ μ H.trace + (μ / 4) * Matrix.frobInner (H - Hᵀ) (H - Hᵀ)

/-- Global convexity of `biQuadraticQuasiconvexRegularPart` on $\mathbb{M}^{d \times d}$ for
$d > 0$, $\kappa_0 > 0$, $\theta_p > 0$, and $\mu \ge 0$. -/
theorem convexOn_biQuadraticQuasiconvexRegularPart {d : ℕ} (hd : 0 < d)
    {κ₀ θ_p f₀ μ : ℝ} (hκ : 0 < κ₀) (hθp : 0 < θ_p) (hμ : 0 ≤ μ) :
    ConvexOn ℝ Set.univ (biQuadraticQuasiconvexRegularPart (d := d) κ₀ θ_p f₀ μ) := by
  have hΦ_conv : ConvexOn ℝ Set.univ (biQuadraticPhiEnv d κ₀ θ_p f₀ μ) := by
    simpa only [convexHull_univ] using
      (isConvexEnvelopeOf_biQuadraticPhiEnv (f₀ := f₀) hd hκ hθp hμ).1.1.1
  refine ⟨convex_univ, fun H _ G _ a b ha hb hab ↦ ?_⟩
  dsimp only [biQuadraticQuasiconvexRegularPart]
  have htr : (a • H + b • G).trace = a * H.trace + b * G.trace := by
    simp [Matrix.trace_add, Matrix.trace_smul]
  have h1 : biQuadraticPhiEnv d κ₀ θ_p f₀ μ (a • H + b • G).trace ≤
      a * biQuadraticPhiEnv d κ₀ θ_p f₀ μ H.trace +
        b * biQuadraticPhiEnv d κ₀ θ_p f₀ μ G.trace := by
    rw [htr]
    simpa only [smul_eq_mul] using hΦ_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  let S : Matrix (Fin d) (Fin d) ℝ := H - Hᵀ
  let T : Matrix (Fin d) (Fin d) ℝ := G - Gᵀ
  have hskew : (a • H + b • G) - (a • H + b • G)ᵀ = a • S + b • T := by
    ext i j; simp [S, T]; ring
  rw [hskew]
  change biQuadraticPhiEnv d κ₀ θ_p f₀ μ (a • H + b • G).trace +
      (μ / 4) * Matrix.frobInner (a • S + b • T) (a • S + b • T) ≤
    a • (biQuadraticPhiEnv d κ₀ θ_p f₀ μ H.trace + (μ / 4) * Matrix.frobInner S S) +
      b • (biQuadraticPhiEnv d κ₀ θ_p f₀ μ G.trace + (μ / 4) * Matrix.frobInner T T)
  clear_value S T
  have h2 : Matrix.frobInner (a • S + b • T) (a • S + b • T) ≤
      a * Matrix.frobInner S S + b * Matrix.frobInner T T := by
    have hnonneg := Matrix.frobInner_self_nonneg (S - T)
    rw [Matrix.frobInner_sub_left, Matrix.frobInner_sub_right, Matrix.frobInner_sub_right,
      Matrix.frobInner_comm T S] at hnonneg
    rw [Matrix.frobInner_add_left, Matrix.frobInner_add_right, Matrix.frobInner_add_right,
      Matrix.frobInner_smul_left, Matrix.frobInner_smul_right,
      Matrix.frobInner_smul_left, Matrix.frobInner_smul_right,
      Matrix.frobInner_smul_left, Matrix.frobInner_smul_right,
      Matrix.frobInner_smul_left, Matrix.frobInner_smul_right,
      Matrix.frobInner_comm T S]
    have h_ab : a * b ≥ 0 := mul_nonneg ha hb
    have hdiff : (a * Matrix.frobInner S S + b * Matrix.frobInner T T) -
        (a * (a * Matrix.frobInner S S) + a * (b * Matrix.frobInner S T) +
          (b * (a * Matrix.frobInner S T) + b * (b * Matrix.frobInner T T))) =
        a * b * (Matrix.frobInner S S - 2 * Matrix.frobInner S T + Matrix.frobInner T T) := by
      calc (a * Matrix.frobInner S S + b * Matrix.frobInner T T) -
            (a * (a * Matrix.frobInner S S) + a * (b * Matrix.frobInner S T) +
              (b * (a * Matrix.frobInner S T) + b * (b * Matrix.frobInner T T)))
          = a * (1 - a) * Matrix.frobInner S S - 2 * a * b * Matrix.frobInner S T +
              b * (1 - b) * Matrix.frobInner T T := by ring
        _ = a * b * (Matrix.frobInner S S - 2 * Matrix.frobInner S T + Matrix.frobInner T T) := by
            rw [show 1 - a = b by linarith, show 1 - b = a by linarith]; ring
    nlinarith
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ μ / 4 by positivity) (sub_nonneg.mpr h2)]

/-- Global Fréchet differentiability of `biQuadraticQuasiconvexRegularPart`. -/
theorem differentiable_biQuadraticQuasiconvexRegularPart {d : ℕ}
    (κ₀ θ_p f₀ μ : ℝ) :
    Differentiable ℝ (biQuadraticQuasiconvexRegularPart (d := d) κ₀ θ_p f₀ μ) := by
  intro H
  have hent : ∀ i j : Fin d,
      DifferentiableAt ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) H := fun i j ↦
    (((LinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      (LinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d ↦ Fin d → ℝ) i)).toContinuousLinearMap).differentiableAt
  have htr : DifferentiableAt ℝ (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.trace) H := by
    simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
  have h1 : DifferentiableAt ℝ
      (fun M : Matrix (Fin d) (Fin d) ℝ ↦ biQuadraticPhiEnv d κ₀ θ_p f₀ μ M.trace) H :=
    (differentiable_biQuadraticPhiEnv d κ₀ θ_p f₀ μ H.trace).comp H htr
  have h2 : DifferentiableAt ℝ
      (fun M : Matrix (Fin d) (Fin d) ℝ ↦ (μ / 4) * Matrix.frobInner (M - Mᵀ) (M - Mᵀ)) H := by
    simp only [Matrix.frobInner_eq_sum, Matrix.sub_apply, Matrix.transpose_apply]; fun_prop
  exact h1.add h2

/-- Decomposition `\eqref{translcalss}` of the bi-quadratic Hadamard quasiconvexification into
the null-Lagrangian $-2\mu J_2(\mathbf{H})$ plus the convex $C^1$ function
`biQuadraticQuasiconvexRegularPart`:
$$QW_0(\mathbf{H}) = -2\mu J_2(\mathbf{H}) + C(\mathbf{H}).$$ -/
theorem hadamardLinearizedEnergy_quasiconvex_decomp {d : ℕ} (hd : 0 < d)
    {κ₀ θ_p f₀ μ : ℝ} (hκ : 0 < κ₀) (hθp : 0 < θ_p) (hμ : 0 ≤ μ)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    periodicQuasiconvexEnv (hadamardLinearizedEnergy d (biQuadraticPotential κ₀ θ_p f₀) μ) H =
      (-2 * μ * j2Invariant H) + biQuadraticQuasiconvexRegularPart κ₀ θ_p f₀ μ H := by
  have hf_cont : Continuous (biQuadraticPotential κ₀ θ_p f₀) := by
    rw [show biQuadraticPotential κ₀ θ_p f₀ =
      fun θ ↦ min (κ₀ * θ ^ 2) (κ₀ * (θ - θ_p) ^ 2 + f₀) from
      funext fun θ ↦ biQuadraticPotential_def κ₀ θ_p f₀ θ]
    fun_prop
  have hf_bdd : BddBelow (Set.range (biQuadraticPotential κ₀ θ_p f₀)) := by
    refine ⟨min 0 f₀, ?_⟩
    rintro _ ⟨θ, rfl⟩
    rw [biQuadraticPotential_def]
    exact min_le_min (mul_nonneg hκ.le (sq_nonneg θ))
      (by linarith [mul_nonneg hκ.le (sq_nonneg (θ - θ_p))])
  rw [periodicQuasiconvexEnv_hadamardLinearizedEnergy hd hf_cont hf_bdd hμ
    (isConvexEnvelopeOf_biQuadraticPhiEnv (f₀ := f₀) hd hκ hθp hμ).1 H]
  dsimp only [biQuadraticQuasiconvexRegularPart]
  ring

end NoMetastability

end Papers.arxiv_2301_01870
