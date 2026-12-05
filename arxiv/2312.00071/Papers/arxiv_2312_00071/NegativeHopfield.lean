module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.BinaryOverlapBounds
public import Papers.arxiv_2312_00071.DualDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Negative Square-Root Hopfield Model via sfl RDT (Section 3.2)

Under standard Lean axioms, this module formalizes the complete-frame and explicit-level parts of
Section 3.2 (`\label{sec:neg}`) of Stojnic (*Studying Hopfield models via fully lifted random
duality theory*, `arXiv:2312.00071v1`):

- unconditional `Θ_k` negativity (`thetaSeq_neg_le`, `thetaSeq_neg_lt_zero`) and the `r = 1`
  (`d = 0`) base case (`barPsiRd_neg_d_zero_eq`, `r1_neg_stationary_gammaSq`);
- finite-`d` lower bounds, full-lifting convergence, and `(p, q, c)` stationarity under
  `CompleteSflRdtFrame` (`neg_thm_prac1_finite_d`, `neg_thm_prac1`, `neg_thm_prac1_eq`,
  `neg_thm_prac1_p_stationary`, `neg_thm_prac1_q_stationary`, `neg_thm_prac1_c_stationary`,
  `neg_thm_prac1_d_zero`, `cor1_neg_singleton_nonvacuity`);
- `r = 1..4` and general-`r` analytical/numerical evaluations, partial-vs-full boundary collapse
  (`barPsiRd_partial_eq_full_at_zero`, `tendsto_barPsiRd_neg_r3_partial_c3_zero`,
  `barPsiRdPDeriv_neg_boundary_zero`, `hasDerivWithinAt_barPsiRd_neg_boundary`), and the `s = -1`
  derivative symmetry `barPsiRdPDeriv_neg_eq_pos_negGamma`.

Modulo-`m` upper bounds, the `d = 0` refutation, the `d = 1` multi-point IVT non-vacuity witness,
and Errata #3–#5 counterexamples live in `NegativeHopfieldModulo.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Negative-regime `Θ_k` bounds, Hopfield shell helpers, and `r = 1` (`d = 0`) base -/

private lemma sflBk_eq {d : ℕ} (p : Fin (d + 2) → ℝ) (k : Fin (d + 1)) :
    sflBk p k = √(p k.castSucc - p k.succ) := ProbabilityTheory.sflRdtB_def p k

private lemma sflCk_eq {d : ℕ} (q : Fin (d + 2) → ℝ) (k : Fin (d + 1)) :
    sflCk q k = √(q k.castSucc - q k.succ) := ProbabilityTheory.sflRdtC_def q k

private lemma integrable_exp_mul_abs_std' (t : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (t * |u|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal t).add
    (integrable_exp_mul_gaussianReal (-t))).mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-t * u)]
  · rw [abs_of_nonpos hu, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * u)]

/-- For antitone `p` and nonnegative inner weights `c`, `thetaSeq θ₁ p c k ≤ θ₁`. -/
theorem thetaSeq_neg_le {d : ℕ} {θ₁ : ℝ} {p c : Fin (d + 2) → ℝ}
    (hp : Antitone p) (hc : ∀ k : Fin d, 0 ≤ c k.castSucc.succ) (k : Fin (d + 1)) :
    thetaSeq θ₁ p c k ≤ θ₁ := by
  induction k using Fin.induction with
  | zero => rw [thetaSeq_zero]
  | succ m ih =>
      rw [thetaSeq_step]
      linarith [ih, mul_nonneg (hc m) (sub_nonneg.mpr (hp (Fin.castSucc_le_succ m.castSucc)))]

/-- Unconditional strict negativity of `thetaSeq (-2 * γSq) p c k` for admissible `(p, q, c)` and
`γSq > 0`. -/
theorem thetaSeq_neg_lt_zero {d : ℕ} {γSq : ℝ} (hγ : 0 < γSq)
    {p q c : Fin (d + 2) → ℝ} (h : HasSflRdtAdmissibleParams d p q c) (k : Fin (d + 1)) :
    thetaSeq ((-1 : ℝ) * (2 * γSq)) p c k < 0 := by
  linarith [thetaSeq_neg_le (θ₁ := (-1 : ℝ) * (2 * γSq)) h.2.2.1
    (fun j ↦ (h.c_inner_pos j).le) k]

private lemma hopfield_shells_eventually {m : ℕ → ℕ} (hm_pos : ∀ᶠ n in atTop, 0 < m n) :
    ∀ᶠ n in atTop, (hopfieldHypercubeSet n).Nonempty ∧ IsCompact (hopfieldHypercubeSet n) ∧
      (∀ x ∈ hopfieldHypercubeSet n, ‖x‖ = 1) ∧ (hopfieldSphere (m n)).Nonempty ∧
      IsCompact (hopfieldSphere (m n)) ∧ (∀ y ∈ hopfieldSphere (m n), ‖y‖ = 1) := by
  filter_upwards [eventually_gt_atTop 0, hm_pos] with n hn hmn
  exact ⟨hopfieldHypercubeSet_nonempty n, hopfieldHypercubeSet_isCompact n,
    fun _ hx ↦ hopfieldHypercubeSet_norm_eq_one hn hx, hopfieldSphere_nonempty hmn,
    hopfieldSphere_isCompact (m n), fun _ hy ↦ hopfieldSphere_norm_eq_one hy⟩

private lemma phiBin_d_zero_eq : phiBin 0 ![1, 0] ![1, 0] = √(2 / π) := by
  rw [phiBin_def]
  have hc0 : sflCk (![1, 0] : Fin 2 → ℝ) (Fin.last 0) = 1 := by rw [sflCk_eq]; simp
  have hfn : (fun z_out : ℝ ↦ parisiCascadeSeq (fun _ : Fin 0 ↦ gaussianReal 0 1)
      (sflRdtInnerExp ![1, 0]) (fun v ↦ |sflCk (![1, 0] : Fin 2 → ℝ) (Fin.last 0) * z_out +
        ∑ l : Fin 0, sflCk (![1, 0] : Fin 2 → ℝ) (Fin.rev l).castSucc * v l|)) =
      fun z_out : ℝ ↦ |z_out| := by
    ext z_out; simp only [parisiCascadeSeq_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      hc0, one_mul]
  rw [hfn]; simpa using TauCeti.Probability.integral_abs_gaussianReal 1

/-- Closed-form evaluation of `barPsiRd` at `r = 1` (`d = 0`), `s = -1`. -/
theorem barPsiRd_neg_d_zero_eq (α γSq : ℝ) :
    barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] γSq (-1) = -√(2 / π) + γSq + α / (4 * γSq) := by
  rw [barPsiRd_def, Fin.sum_univ_one, phiBin_d_zero_eq,
    ProbabilityTheory.sflRdtSphQuad_d_zero α ![1, 0] ![1, 0] rfl γSq (Or.inr rfl)]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Stationarity of `barPsiRd` with respect to `γSq` at `d = 0`, `s = -1` (`eq:negprac20`). -/
theorem r1_neg_stationary_gammaSq {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun γ ↦ barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] γ (-1)) 0 (√α / 2) ∧
      barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] (√α / 2) (-1) = -√(2 / π) + √α := by
  have hstat := ProbabilityTheory.sflRdtSphQuad_d_zero_stationary (p := ![1, 0]) (c := ![1, 0])
    hα rfl (Or.inr rfl)
  refine ⟨(hasDerivAt_barPsiRd_gammaSq_iff α 0 ![1, 0] ![1, 0] ![1, 0] (√α / 2) (-1)).mpr hstat.1,
    ?_⟩
  rw [barPsiRd_neg_d_zero_eq]
  field_simp [(Real.sqrt_pos.mpr hα).ne']; nlinarith [Real.sq_sqrt hα.le]

/-! ### 2. Complete-frame negative Hopfield theorems (`thme:negthmprac1`) -/

/-- `p`-stationarity of `barPsiRd ... (-1)` on the admissible monotone interval
`[p j.succ.succ, p j.castSucc.castSucc]` forces `barPsiRdPDeriv α p q c γSq (-1) j = 0` whenever
the interval is non-degenerate (`p j.succ.succ < p j.castSucc.castSucc`), using
`thetaSeq_neg_lt_zero` unconditionally. -/
theorem neg_thm_prac1_p_stationary {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) {γSq : ℝ} (hγ : 0 < γSq)
    (hstat : HasSflRdtStationarityPQ (fun p' q' c' ↦ barPsiRd α d p' q' c' γSq (-1)) p q c)
    (j : Fin d) (hlt : p j.succ.succ < p j.castSucc.castSucc) :
    barPsiRdPDeriv α p q c γSq (-1) j = 0 := by
  have hd := hasDerivWithinAt_barPsiRd_p α h γSq (-1) j
    (fun k ↦ (thetaSeq_neg_lt_zero hγ h k).ne)
  have hmem : p j.castSucc.succ ∈ Icc (p j.succ.succ) (p j.castSucc.castSucc) :=
    ⟨h.2.2.1 (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_succ j)),
      h.2.2.1 (Fin.castSucc_le_succ j.castSucc)⟩
  exact (uniqueDiffOn_Icc hlt _ hmem).eq_deriv _ hd (hstat j).1

/-- `q`-stationarity of `barPsiRd ... (-1)` on the admissible monotone interval
`[q j.succ.succ, q j.castSucc.castSucc]` forces `barPsiRdQDeriv p q c j = 0` whenever the
interval is non-degenerate (`q j.succ.succ < q j.castSucc.castSucc`). -/
theorem neg_thm_prac1_q_stationary {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq : ℝ)
    (hstat : HasSflRdtStationarityPQ (fun p' q' c' ↦ barPsiRd α d p' q' c' γSq (-1)) p q c)
    (j : Fin d) (hlt : q j.succ.succ < q j.castSucc.castSucc) :
    barPsiRdQDeriv p q c j = 0 := by
  have hd := hasDerivWithinAt_barPsiRd_q α h γSq (-1) j
  have hmem : q j.castSucc.succ ∈ Icc (q j.succ.succ) (q j.castSucc.castSucc) :=
    ⟨h.2.2.2.2.2.1 (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_succ j)),
      h.2.2.2.2.2.1 (Fin.castSucc_le_succ j.castSucc)⟩
  exact (uniqueDiffOn_Icc hlt _ hmem).eq_deriv _ hd (hstat j).2

/-- `c`-stationarity of `barPsiRd ... (-1)` forces `barPsiRdCDeriv α p q c γSq (-1) j = 0`, using
`thetaSeq_neg_lt_zero` unconditionally. -/
theorem neg_thm_prac1_c_stationary {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) {γSq : ℝ} (hγ : 0 < γSq)
    (hstat : HasSflRdtStationarity (fun p' q' c' ↦ barPsiRd α d p' q' c' γSq (-1)) p q c)
    (j : Fin d) :
    barPsiRdCDeriv α p q c γSq (-1) j = 0 :=
  (hasDerivAt_barPsiRd_c α h γSq (-1) j
    (fun k ↦ (thetaSeq_neg_lt_zero hγ h k).ne)).unique (hstat.2 j)

/-- **Finite-`d` negative Hopfield lower bound (`thme:negthmprac1`)**: under `CompleteSflRdtFrame`,
for any lifting depth `d : ℕ`, any primal limit `negL` of `-hopfieldSqGroundEnergyN ... (-1)`
is lower-bounded by `barPsiRd α d pHat qHat cHat γSq (-1)`, and stationarity of `barPsiRd` yields
the explicit `(p, q, c)` stationarity equations. -/
theorem neg_thm_prac1_finite_d (d : ℕ) {m : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hsfl : CompleteSflRdtFrame m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) {1} {1} (-1) α)
    (pHat qHat cHat : Fin (d + 2) → ℝ) (hHat : HasSflRdtAdmissibleParams d pHat qHat cHat)
    {γSq : ℝ} (hγ : 0 < γSq)
    (hderiv : HasDerivAt (fun γ ↦ barPsiRd α d pHat qHat cHat γ (-1)) 0 γSq)
    (hstat : HasSflRdtStationarity
      (fun p q c ↦ barPsiRd α d p q c γSq (-1)) pHat qHat cHat)
    (p_n q_n c_n : ℕ → Fin (d + 2) → ℝ)
    (h_n : ∀ᶠ n in atTop, HasSflRdtAdmissibleParams d (p_n n) (q_n n) (c_n n) ∧
      HasSflRdtStationarity (fun p q c ↦ sflPsiRd d (m n) n (fun _ ↦ 0)
        (hopfieldHypercubeSet n) (hopfieldSphere (m n)) p q c 1 1 (-1)) (p_n n) (q_n n) (c_n n))
    (hp : Tendsto p_n atTop (𝓝 pHat)) (hq : Tendsto q_n atTop (𝓝 qHat))
    (hc : Tendsto c_n atTop (𝓝 cHat))
    {negL : ℝ}
    (hnegL : Tendsto (fun n : ℕ ↦ -hopfieldSqGroundEnergyN (m := m n) (hopfieldHypercube n)
      (hopfieldHypercube_nonempty n) (-1)) atTop (𝓝 negL)) :
    barPsiRd α d pHat qHat cHat γSq (-1) ≤ negL ∧
      (∀ j : Fin d, pHat j.succ.succ < pHat j.castSucc.castSucc →
        barPsiRdPDeriv α pHat qHat cHat γSq (-1) j = 0) ∧
      (∀ j : Fin d, qHat j.succ.succ < qHat j.castSucc.castSucc →
        barPsiRdQDeriv pHat qHat cHat j = 0) ∧
      (∀ j : Fin d, barPsiRdCDeriv α pHat qHat cHat γSq (-1) j = 0) := by
  have hadm := (parisiThetaSeq_neg_of_neg (sflRdtInnerB pHat) (sflRdtInnerExp cHat)
    (show (-1 : ℝ) * (2 * γSq) < 0 by linarith)
    (fun i ↦ (ProbabilityTheory.sflRdtInnerExp_pos hHat i).le)).1
  have hLrd := tendsto_sflRdtDual_hopfield_of_tendsto hα hm hm_pos d hHat hγ (Or.inr rfl) hadm
    ((hasDerivAt_barPsiRd_gammaSq_iff α d pHat qHat cHat γSq (-1)).mp hderiv)
    (h_n.mono fun _ hn ↦ hn.1) hp hq hc
  have hdual : IsSflRdtDualLimit d m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) 1 1 (-1)
      (barPsiRd α d pHat qHat cHat γSq (-1)) :=
    ⟨p_n, q_n, c_n, by simpa only [mul_zero] using h_n, by simpa only [mul_zero] using hLrd⟩
  have hprimal : Tendsto (fun n ↦ (∫ G, sflPsiRp (m n) n (fun _ ↦ 0)
        (hopfieldHypercubeSet n) (hopfieldSphere (m n)) (-1) G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ))
      atTop (𝓝 negL) := by
    refine hnegL.congr' ?_
    filter_upwards [hm_pos] with n hmn
    rw [hopfieldSqGroundEnergyN_eq_neg_primal hmn (hopfieldHypercube n)
      (hopfieldHypercube_nonempty n) (-1)]
    simp_rw [hopfieldHypercubeSet_def, hopfieldSphere_def]
    ring
  refine ⟨cor1_unit_norm_finite_d (Or.inr rfl) hα hm (hopfield_shells_eventually hm_pos) hsfl
    d negL hprimal _ hdual,
    fun j hlt ↦ neg_thm_prac1_p_stationary α hHat hγ hstat.1 j hlt,
    fun j hlt ↦ neg_thm_prac1_q_stationary α hHat γSq hstat.1 j hlt,
    fun j ↦ neg_thm_prac1_c_stationary α hHat hγ hstat j⟩

/-- **Theorem (`thme:negthmprac1`, `eq:negprac11`–`eq:negprac18`, `eq:negthmprac1eq2`)**:
under the complete sfl RDT frame quantified across all lifting depths `d : ℕ`,
`-f_{sq}^-(∞)` converges to `sSup_d barψ_{rd}(pHat d, qHat d, cHat d, γSq d, 1, 1, -1)`, and
every level `d` satisfies the explicit `(p, q, c)` stationarity equations. -/
theorem neg_thm_prac1 {m : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hsfl : CompleteSflRdtFrame m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) {1} {1} (-1) α)
    (pHat qHat cHat : (d : ℕ) → Fin (d + 2) → ℝ)
    (hHat : ∀ d : ℕ, HasSflRdtAdmissibleParams d (pHat d) (qHat d) (cHat d))
    (γSq : ℕ → ℝ) (hγ : ∀ d : ℕ, 0 < γSq d)
    (hderiv : ∀ d : ℕ,
      HasDerivAt (fun γ ↦ barPsiRd α d (pHat d) (qHat d) (cHat d) γ (-1)) 0 (γSq d))
    (hstat : ∀ d : ℕ,
      HasSflRdtStationarity (fun p q c ↦ barPsiRd α d p q c (γSq d) (-1))
        (pHat d) (qHat d) (cHat d))
    (p_n q_n c_n : (d : ℕ) → ℕ → Fin (d + 2) → ℝ)
    (h_n : ∀ d : ℕ, ∀ᶠ n in atTop,
      HasSflRdtAdmissibleParams d (p_n d n) (q_n d n) (c_n d n) ∧
      HasSflRdtStationarity (fun p q c ↦ sflPsiRd d (m n) n (fun _ ↦ 0)
        (hopfieldHypercubeSet n) (hopfieldSphere (m n)) p q c 1 1 (-1))
        (p_n d n) (q_n d n) (c_n d n))
    (hp : ∀ d : ℕ, Tendsto (p_n d) atTop (𝓝 (pHat d)))
    (hq : ∀ d : ℕ, Tendsto (q_n d) atTop (𝓝 (qHat d)))
    (hc : ∀ d : ℕ, Tendsto (c_n d) atTop (𝓝 (cHat d)))
    (hBdd : BddAbove (Set.range fun d ↦
      barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) (-1))) :
    Tendsto (fun n : ℕ ↦ -hopfieldSqGroundEnergyN (m := m n) (hopfieldHypercube n)
        (hopfieldHypercube_nonempty n) (-1))
      atTop
      (𝓝 (sSup (Set.range fun d ↦ barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) (-1)))) ∧
    ∀ d : ℕ,
      (∀ j : Fin d, (pHat d) j.succ.succ < (pHat d) j.castSucc.castSucc →
        barPsiRdPDeriv α (pHat d) (qHat d) (cHat d) (γSq d) (-1) j = 0) ∧
      (∀ j : Fin d, (qHat d) j.succ.succ < (qHat d) j.castSucc.castSucc →
        barPsiRdQDeriv (pHat d) (qHat d) (cHat d) j = 0) ∧
      (∀ j : Fin d, barPsiRdCDeriv α (pHat d) (qHat d) (cHat d) (γSq d) (-1) j = 0) := by
  have hLrd : ∀ d : ℕ, IsSflRdtDualLimit d m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) 1 1 (-1)
      (barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) (-1)) := fun d ↦ by
    have hadm := (parisiThetaSeq_neg_of_neg (sflRdtInnerB (pHat d)) (sflRdtInnerExp (cHat d))
      (show (-1 : ℝ) * (2 * γSq d) < 0 by linarith [hγ d])
      (fun i ↦ (ProbabilityTheory.sflRdtInnerExp_pos (hHat d) i).le)).1
    have htend := tendsto_sflRdtDual_hopfield_of_tendsto hα hm hm_pos d (hHat d) (hγ d)
      (Or.inr rfl) hadm
      ((hasDerivAt_barPsiRd_gammaSq_iff α d (pHat d) (qHat d) (cHat d) (γSq d) (-1)).mp
        (hderiv d))
      ((h_n d).mono fun _ hn ↦ hn.1) (hp d) (hq d) (hc d)
    exact ⟨p_n d, q_n d, c_n d, by simpa only [mul_zero] using h_n d,
      by simpa only [mul_zero] using htend⟩
  refine ⟨?_, fun d ↦ ⟨fun j hlt ↦ neg_thm_prac1_p_stationary α (hHat d) (hγ d) (hstat d).1 j hlt,
    fun j hlt ↦ neg_thm_prac1_q_stationary α (hHat d) (γSq d) (hstat d).1 j hlt,
    fun j ↦ neg_thm_prac1_c_stationary α (hHat d) (hγ d) (hstat d) j⟩⟩
  refine (cor1_unit_norm (Or.inr rfl) hα hm (hopfield_shells_eventually hm_pos) hsfl
    _ hLrd hBdd).congr' ?_
  filter_upwards [hm_pos] with n hmn
  rw [hopfieldSqGroundEnergyN_eq_neg_primal hmn (hopfieldHypercube n)
    (hopfieldHypercube_nonempty n) (-1)]
  simp_rw [hopfieldHypercubeSet_def, hopfieldSphere_def]
  ring

/-- Expanded `barPsiRd_neg_eq` form of `neg_thm_prac1` matching `eq:negthmprac1eq2`. -/
theorem neg_thm_prac1_eq {m : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hsfl : CompleteSflRdtFrame m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) {1} {1} (-1) α)
    (pHat qHat cHat : (d : ℕ) → Fin (d + 2) → ℝ)
    (hHat : ∀ d : ℕ, HasSflRdtAdmissibleParams d (pHat d) (qHat d) (cHat d))
    (γSq : ℕ → ℝ) (hγ : ∀ d : ℕ, 0 < γSq d)
    (hderiv : ∀ d : ℕ,
      HasDerivAt (fun γ ↦ barPsiRd α d (pHat d) (qHat d) (cHat d) γ (-1)) 0 (γSq d))
    (hstat : ∀ d : ℕ,
      HasSflRdtStationarity (fun p q c ↦ barPsiRd α d p q c (γSq d) (-1))
        (pHat d) (qHat d) (cHat d))
    (p_n q_n c_n : (d : ℕ) → ℕ → Fin (d + 2) → ℝ)
    (h_n : ∀ d : ℕ, ∀ᶠ n in atTop,
      HasSflRdtAdmissibleParams d (p_n d n) (q_n d n) (c_n d n) ∧
      HasSflRdtStationarity (fun p q c ↦ sflPsiRd d (m n) n (fun _ ↦ 0)
        (hopfieldHypercubeSet n) (hopfieldSphere (m n)) p q c 1 1 (-1))
        (p_n d n) (q_n d n) (c_n d n))
    (hp : ∀ d : ℕ, Tendsto (p_n d) atTop (𝓝 (pHat d)))
    (hq : ∀ d : ℕ, Tendsto (q_n d) atTop (𝓝 (qHat d)))
    (hc : ∀ d : ℕ, Tendsto (c_n d) atTop (𝓝 (cHat d)))
    (hBdd : BddAbove (Set.range fun d ↦
      barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) (-1))) :
    Tendsto (fun n : ℕ ↦ -hopfieldSqGroundEnergyN (m := m n) (hopfieldHypercube n)
        (hopfieldHypercube_nonempty n) (-1))
      atTop
      (𝓝 (sSup (Set.range fun d ↦
        (1 / 2 : ℝ) * (∑ k : Fin (d + 1),
          ((pHat d) k.castSucc * (qHat d) k.castSucc -
            (pHat d) k.succ * (qHat d) k.succ) * (cHat d) k.succ) -
        phiBin d (qHat d) (cHat d) + γSq d -
        α * (parisiThetaLogSum (-2 * γSq d) (sflRdtInnerB (pHat d))
            (sflRdtInnerExp (cHat d)) +
          (pHat d) (Fin.castSucc (Fin.last d)) /
            (2 * parisiThetaSeq (-2 * γSq d) (sflRdtInnerB (pHat d))
              (sflRdtInnerExp (cHat d))))))) ∧
    ∀ d : ℕ,
      (∀ j : Fin d, (pHat d) j.succ.succ < (pHat d) j.castSucc.castSucc →
        barPsiRdPDeriv α (pHat d) (qHat d) (cHat d) (γSq d) (-1) j = 0) ∧
      (∀ j : Fin d, (qHat d) j.succ.succ < (qHat d) j.castSucc.castSucc →
        barPsiRdQDeriv (pHat d) (qHat d) (cHat d) j = 0) ∧
      (∀ j : Fin d, barPsiRdCDeriv α (pHat d) (qHat d) (cHat d) (γSq d) (-1) j = 0) := by
  have heq : (fun d : ℕ ↦
      (1 / 2 : ℝ) * (∑ k : Fin (d + 1),
        ((pHat d) k.castSucc * (qHat d) k.castSucc -
          (pHat d) k.succ * (qHat d) k.succ) * (cHat d) k.succ) -
      phiBin d (qHat d) (cHat d) + γSq d -
      α * (parisiThetaLogSum (-2 * γSq d) (sflRdtInnerB (pHat d))
          (sflRdtInnerExp (cHat d)) +
        (pHat d) (Fin.castSucc (Fin.last d)) /
          (2 * parisiThetaSeq (-2 * γSq d) (sflRdtInnerB (pHat d))
            (sflRdtInnerExp (cHat d))))) =
      fun d ↦ barPsiRd α d (pHat d) (qHat d) (cHat d) (γSq d) (-1) :=
    funext fun d ↦ (barPsiRd_neg_eq α d (pHat d) (qHat d) (cHat d) (γSq d)).symm
  rw [heq]
  exact neg_thm_prac1 hα hm hm_pos hsfl pHat qHat cHat hHat γSq hγ hderiv hstat p_n q_n c_n h_n
    hp hq hc hBdd

/-- Unconditional `r = 1` (`d = 0`) lower bound from `neg_thm_prac1_finite_d`:
`-√(2 / π) + √α ≤ negL`. -/
theorem neg_thm_prac1_d_zero {m : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hsfl : CompleteSflRdtFrame m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) {1} {1} (-1) α)
    {negL : ℝ}
    (hnegL : Tendsto (fun n : ℕ ↦ -hopfieldSqGroundEnergyN (m := m n) (hopfieldHypercube n)
      (hopfieldHypercube_nonempty n) (-1)) atTop (𝓝 negL)) :
    -√(2 / π) + √α ≤ negL := by
  obtain ⟨hderiv, hval⟩ := r1_neg_stationary_gammaSq hα
  have hle := (neg_thm_prac1_finite_d 0 hα hm hm_pos hsfl ![1, 0] ![1, 0] ![1, 0]
    ProbabilityTheory.isSflRdtParams_zero (div_pos (Real.sqrt_pos.mpr hα) two_pos) hderiv
    ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
    (fun _ ↦ ![1, 0]) (fun _ ↦ ![1, 0]) (fun _ ↦ ![1, 0])
    (Eventually.of_forall fun _ ↦
      ⟨ProbabilityTheory.isSflRdtParams_zero, ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩⟩)
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hnegL).1
  rwa [hval] at hle

/-- Non-vacuity witness for `CompleteSflRdtFrame` at `s = -1` on singleton unit vectors. -/
theorem cor1_neg_singleton_nonvacuity :
    CompleteSflRdtFrame (fun n ↦ n)
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun _ _ ↦ 0) {1} {1} (-1) 1 :=
  (cor1_singleton_nonvacuity (Or.inr rfl)).1

/-! ### 3. Analytical & numerical evaluations (`r = 1, 2, 3, 4`, general `r`) -/

private lemma antitone_vec3 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Antitone (![1, a, 0] : Fin 3 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma antitone_vec4 {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) :
    Antitone (![1, a, b, 0] : Fin 4 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> linarith

private lemma antitone_vec5 {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1) :
    Antitone (![1, a, b, 0, 0] : Fin 5 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> linarith

private lemma vec3_eval (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a ∧
    (![a, b, c] : Fin 3 → ℝ) 1 = b ∧ (![a, b, c] : Fin 3 → ℝ) 2 = c := ⟨rfl, rfl, rfl⟩

private lemma vec4_eval (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 0 = a ∧
    (![a, b, c, d] : Fin 4 → ℝ) 1 = b ∧ (![a, b, c, d] : Fin 4 → ℝ) 2 = c ∧
    (![a, b, c, d] : Fin 4 → ℝ) 3 = d := ⟨rfl, rfl, rfl, rfl⟩

private lemma vec5_eval (a b c d e : ℝ) : (![a, b, c, d, e] : Fin 5 → ℝ) 0 = a ∧
    (![a, b, c, d, e] : Fin 5 → ℝ) 1 = b ∧ (![a, b, c, d, e] : Fin 5 → ℝ) 2 = c ∧
    (![a, b, c, d, e] : Fin 5 → ℝ) 3 = d ∧ (![a, b, c, d, e] : Fin 5 → ℝ) 4 = e :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma thetaSeq_one {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 3) → ℝ) :
    thetaSeq θ₁ p c 1 = θ₁ - c 1 * (p 0 - p 1) := by
  rw [show (1 : Fin (d + 2)) = (0 : Fin (d + 1)).succ from rfl, thetaSeq_step,
    show (0 : Fin (d + 1)).castSucc = (0 : Fin (d + 2)) from rfl, thetaSeq_zero]; rfl

private lemma thetaSeq_two {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 4) → ℝ) :
    thetaSeq θ₁ p c 2 = thetaSeq θ₁ p c 1 - c 2 * (p 1 - p 2) := by
  rw [show (2 : Fin (d + 3)) = (1 : Fin (d + 2)).succ from rfl, thetaSeq_step]; rfl

private lemma thetaSeq_three {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 5) → ℝ) :
    thetaSeq θ₁ p c 3 = thetaSeq θ₁ p c 2 - c 3 * (p 2 - p 3) := by
  rw [show (3 : Fin (d + 4)) = (2 : Fin (d + 3)).succ from rfl, thetaSeq_step]; rfl

/-- Explicit `r = 1` (`d = 1` with `p₂ = q₂ = 0`) closed-form `eq:negprac19`. -/
theorem barPsiRd_neg_r1_eq (α : ℝ) {γSq c₂ : ℝ} (hγ : 0 < γSq) (hc₂ : 0 < c₂) :
    barPsiRd α 1 ![1, 0, 0] ![1, 0, 0] ![1, c₂, 0] γSq (-1) =
      (1 / 2 : ℝ) * c₂ - phiBin 1 ![1, 0, 0] ![1, c₂, 0] + γSq +
        α * (2 * c₂)⁻¹ * Real.log ((2 * γSq + c₂) / (2 * γSq)) := by
  rw [barPsiRd_eq_thetaSeq α (antitone_vec3 le_rfl zero_le_one), barPsiRdTheta_def,
    Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.last 1 : Fin 2) = 1 from rfl, show (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 from rfl,
    thetaSeq_one, thetaSeq_zero]
  obtain ⟨hp0, hp1, hp2⟩ := vec3_eval 1 0 0; obtain ⟨_, hc1, hc2⟩ := vec3_eval 1 c₂ 0
  rw [hp0, hp1, hp2, hc1, hc2, show ((-1 : ℝ) * (2 * γSq) - c₂ * (1 - 0)) / ((-1 : ℝ) * (2 * γSq)) =
      (2 * γSq + c₂) / (2 * γSq) from by field_simp [hγ.ne']; ring]
  field_simp [hc₂.ne']; ring

/-- Small-`c₂` convergence (`eq:negprac19`, `c₂ → 0⁺`). -/
theorem tendsto_barPsiRd_neg_r1_nhdsGT_zero (α : ℝ) {γSq : ℝ} (hγ : 0 < γSq) :
    Tendsto (fun c₂ : ℝ ↦ barPsiRd α 1 ![1, 0, 0] ![1, 0, 0] ![1, c₂, 0] γSq (-1))
      (𝓝[>] 0) (𝓝 (-√(2 / π) + γSq + α / (4 * γSq))) := by
  have hbin := tendsto_phiBin_r1_nhdsGT_zero (q₂ := 0) le_rfl zero_le_one
  have hslope : Tendsto (fun c₂ : ℝ ↦ c₂⁻¹ * Real.log (1 + c₂ / (2 * γSq)))
      (𝓝[>] 0) (𝓝 (1 / (2 * γSq))) := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x / (2 * γSq))) (1 / (2 * γSq)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).div_const (2 * γSq)).const_add 1).log (by norm_num)).congr_deriv
        (by norm_num)
    have h1 := hd.tendsto_slope_zero
    simp only [smul_eq_mul, zero_add, zero_div, add_zero, Real.log_one, sub_zero] at h1
    exact h1.mono_left (nhdsWithin_mono _ fun _ hx ↦ (mem_Ioi.mp hx).ne')
  have hlog_lim : Tendsto (fun c₂ : ℝ ↦ α * (2 * c₂)⁻¹ * Real.log ((2 * γSq + c₂) / (2 * γSq)))
      (𝓝[>] 0) (𝓝 (α / (4 * γSq))) := by
    rw [show (fun c₂ : ℝ ↦ α * (2 * c₂)⁻¹ * Real.log ((2 * γSq + c₂) / (2 * γSq))) =
        fun c₂ ↦ (α / 2) * (c₂⁻¹ * Real.log (1 + c₂ / (2 * γSq))) from funext fun c₂ ↦ by
      rw [show (2 * γSq + c₂) / (2 * γSq) = 1 + c₂ / (2 * γSq) by field_simp [hγ.ne']]; ring,
      show α / (4 * γSq) = (α / 2) * (1 / (2 * γSq)) by ring]
    exact tendsto_const_nhds.mul hslope
  have hc_zero : Tendsto (fun c₂ : ℝ ↦ (1 / 2 : ℝ) * c₂) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    simpa only [id_eq, mul_zero] using h
  have hcomb := ((hc_zero.sub hbin).add (tendsto_const_nhds (x := γSq))).add hlog_lim
  rw [zero_sub] at hcomb
  exact hcomb.congr' (by
    filter_upwards [self_mem_nhdsWithin] with c₂ hc₂; exact (barPsiRd_neg_r1_eq α hγ hc₂).symm)

private lemma sqrt_two_div_pi_bounds : (0.79785 : ℝ) < √(2 / π) ∧ √(2 / π) < 0.79795 := by
  have hpi_gt := Real.pi_gt_d4; have hpi_lt := Real.pi_lt_d4
  exact ⟨Real.lt_sqrt_of_sq_lt (by rw [lt_div_iff₀ Real.pi_pos]; nlinarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by rw [div_lt_iff₀ Real.pi_pos]; nlinarith)⟩

/-- Numerical evaluation for `r = 1`, `α = 1` (`eq:negprac21`, Table 2). -/
theorem r1_neg_square_numeric_bounds :
    (0.20205 : ℝ) < -√(2 / π) + 1 ∧ -√(2 / π) + 1 < 0.20215 ∧
      (0.2020 : ℝ) < -√(2 / π) + 1 ∧ -√(2 / π) + 1 < 0.2022 := by
  obtain ⟨_, _⟩ := sqrt_two_div_pi_bounds
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Numerical evaluation for `r = 1`, `α = 7 / 2` (`α = 3.5`, Table 2). -/
theorem r1_neg_alpha35_numeric_bounds :
    (0.9354 : ℝ) < √(7 / 2 : ℝ) / 2 ∧ √(7 / 2 : ℝ) / 2 < 0.9355 ∧
      (1.0728 : ℝ) < -√(2 / π) + √(7 / 2 : ℝ) ∧ -√(2 / π) + √(7 / 2 : ℝ) < 1.0731 := by
  obtain ⟨_, _⟩ := sqrt_two_div_pi_bounds
  have _ : (1.8708 : ℝ) < √(7 / 2 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have _ : √(7 / 2 : ℝ) < 1.87085 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma phiBin_partial_drop_z_out {d : ℕ} (q c : Fin (d + 2) → ℝ)
    (hq_cast : q (Fin.last d).castSucc = 0) (hq_last : q (Fin.last (d + 1)) = 0) :
    phiBin d q c = parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
        (fun v ↦ |∑ l : Fin d, sflCk q (Fin.rev l).castSucc * v l|) := by
  have hck_last : sflCk q (Fin.last d) = 0 := by
    rw [sflCk_eq, Fin.succ_last, hq_cast, hq_last, sub_self, Real.sqrt_zero]
  rw [phiBin_def, show (fun z_out : ℝ ↦ parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1)
      (sflRdtInnerExp c) (fun v ↦ |sflCk q (Fin.last d) * z_out +
        ∑ l : Fin d, sflCk q (Fin.rev l).castSucc * v l|)) =
      fun _ ↦ parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
        (fun v ↦ |∑ l : Fin d, sflCk q (Fin.rev l).castSucc * v l|) from funext fun z ↦ by
      simp only [hck_last, zero_mul, zero_add],
    integral_const, probReal_univ, one_smul]

private lemma phiBin_r1_eq (q₂ c₂ : ℝ) :
    phiBin 1 ![1, q₂, 0] ![1, c₂, 0] = ∫ z_out : ℝ, parisiLogMoment (gaussianReal 0 1) c₂
        (fun v₁ ↦ |√q₂ * z_out + √(1 - q₂) * v₁|) ∂(gaussianReal 0 1) := by
  rw [phiBin_def]; refine integral_congr_ae (ae_of_all _ fun z_out ↦ ?_)
  dsimp only; rw [parisiCascadeSeq_succ]
  have hck0 : sflCk (![1, q₂, 0] : Fin 3 → ℝ) 0 = √(1 - q₂) := by rw [sflCk_eq]; simp
  have hck1 : sflCk (![1, q₂, 0] : Fin 3 → ℝ) 1 = √q₂ := by rw [sflCk_eq]; simp
  simp only [parisiCascadeSeq_zero, Fin.sum_univ_one, Fin.rev_zero, Fin.cons_zero]
  change parisiLogMoment (gaussianReal 0 1) (sflRdtInnerExp ![1, c₂, 0] 0)
      (fun u ↦ |sflCk (![1, q₂, 0] : Fin 3 → ℝ) 1 * z_out +
        sflCk (![1, q₂, 0] : Fin 3 → ℝ) 0 * u|) = _
  rw [show sflRdtInnerExp (![1, c₂, 0] : Fin 3 → ℝ) 0 = c₂ from rfl, hck0, hck1]

/-- Explicit `r = 2` partial lifting formula (`eq:negprac22`). -/
theorem barPsiRd_neg_r2_partial_eq (α : ℝ) {γSq c₂ : ℝ} (hγ : 0 < γSq) (hc₂ : 0 < c₂) :
    barPsiRd α 1 ![1, 0, 0] ![1, 0, 0] ![1, c₂, 0] γSq (-1) =
      (1 / 2 : ℝ) * c₂ - parisiLogMoment (gaussianReal 0 1) c₂ (fun u ↦ |u|) + γSq -
        α * parisiLogMoment (gaussianReal 0 1) c₂ (fun u ↦ -(u ^ 2 / (4 * γSq))) := by
  have hbin : phiBin 1 ![1, 0, 0] ![1, c₂, 0] =
      parisiLogMoment (gaussianReal 0 1) c₂ (fun u ↦ |u|) := by
    rw [phiBin_r1_eq]; simp [integral_const, probReal_univ]
  have hlog_eq : (-2 * γSq - c₂ * (1 : ℝ) ^ 2) / (-2 * γSq) = (2 * γSq + c₂) / (2 * γSq) := by
    field_simp [hγ.ne']; ring
  have hsph := ProbabilityTheory.parisiLogMoment_gaussianReal_add_mul_sq_div
    0 1 (-2 * γSq) c₂ (by linarith) hc₂.ne' (by rw [hlog_eq]; positivity)
  rw [show (fun z : ℝ ↦ (0 + 1 * z) ^ 2 / (2 * (-2 * γSq))) = fun z ↦ -(z ^ 2 / (4 * γSq)) from
    funext fun z ↦ by ring, hlog_eq] at hsph
  rw [barPsiRd_neg_r1_eq α hγ hc₂, hbin, hsph]; ring

/-- True `r = 2` full lifting formula (`eq:negprac24` without the extra outer minus sign). -/
theorem barPsiRd_neg_r2_full_eq (α : ℝ) {p₂ q₂ c₂ γSq : ℝ} (hp0 : 0 ≤ p₂) (hp1 : p₂ ≤ 1) :
    barPsiRd α 1 ![1, p₂, 0] ![1, q₂, 0] ![1, c₂, 0] γSq (-1) =
      (1 / 2 : ℝ) * (1 - p₂ * q₂) * c₂ - phiBin 1 ![1, q₂, 0] ![1, c₂, 0] + γSq -
        α * (-(2 * c₂)⁻¹ * Real.log ((-2 * γSq - c₂ * (1 - p₂)) / (-2 * γSq)) +
          p₂ / (2 * (-2 * γSq - c₂ * (1 - p₂)))) ∧
    barPsiRd α 1 ![1, p₂, 0] ![1, q₂, 0] ![1, c₂, 0] γSq (-1) =
      barPsiRd α 1 ![1, p₂, 0] ![1, q₂, 0] ![1, c₂, 0] (-γSq) 1 := by
  refine ⟨?_, barPsiRd_sign_reflection α 1 ![1, p₂, 0] ![1, q₂, 0] ![1, c₂, 0] γSq⟩
  rw [barPsiRd_eq_thetaSeq α (antitone_vec3 hp0 hp1), barPsiRdTheta_def,
    Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.last 1 : Fin 2) = 1 from rfl, show (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 from rfl,
    thetaSeq_one, thetaSeq_zero]
  obtain ⟨hp0', hp1', hp2'⟩ := vec3_eval 1 p₂ 0
  obtain ⟨hq0', hq1', hq2'⟩ := vec3_eval 1 q₂ 0; obtain ⟨_, hc1', hc2'⟩ := vec3_eval 1 c₂ 0
  rw [hp0', hp1', hp2', hq0', hq1', hq2', hc1', hc2', show (-1 : ℝ) * (2 * γSq) = -2 * γSq by ring]
  ring

/-- True `r = 3` full lifting formula (`eq:negprac26` without the extra outer minus sign). -/
theorem barPsiRd_neg_r3_full_eq (α : ℝ) {p₂ p₃ q₂ q₃ c₂ c₃ γSq : ℝ}
    (hp0 : 0 ≤ p₃) (hp1 : p₃ ≤ p₂) (hp2 : p₂ ≤ 1) :
    barPsiRd α 2 ![1, p₂, p₃, 0] ![1, q₂, q₃, 0] ![1, c₂, c₃, 0] γSq (-1) =
      (1 / 2 : ℝ) * ((1 - p₂ * q₂) * c₂ + (p₂ * q₂ - p₃ * q₃) * c₃) -
        phiBin 2 ![1, q₂, q₃, 0] ![1, c₂, c₃, 0] + γSq -
        α * (-(2 * c₂)⁻¹ * Real.log ((-2 * γSq - c₂ * (1 - p₂)) / (-2 * γSq)) -
          (2 * c₃)⁻¹ * Real.log
            ((-2 * γSq - c₂ * (1 - p₂) - c₃ * (p₂ - p₃)) / (-2 * γSq - c₂ * (1 - p₂))) +
          p₃ / (2 * (-2 * γSq - c₂ * (1 - p₂) - c₃ * (p₂ - p₃)))) ∧
    barPsiRd α 2 ![1, p₂, p₃, 0] ![1, q₂, q₃, 0] ![1, c₂, c₃, 0] γSq (-1) =
      barPsiRd α 2 ![1, p₂, p₃, 0] ![1, q₂, q₃, 0] ![1, c₂, c₃, 0] (-γSq) 1 := by
  refine ⟨?_, barPsiRd_sign_reflection α 2 ![1, p₂, p₃, 0] ![1, q₂, q₃, 0] ![1, c₂, c₃, 0] γSq⟩
  rw [barPsiRd_eq_thetaSeq α (antitone_vec4 hp0 hp1 hp2), barPsiRdTheta_def,
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.last 2 : Fin 3) = 2 from rfl, show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl,
    show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl, thetaSeq_two, thetaSeq_one, thetaSeq_zero]
  obtain ⟨hp0', hp1', hp2', hp3'⟩ := vec4_eval 1 p₂ p₃ 0
  obtain ⟨hq0', hq1', hq2', hq3'⟩ := vec4_eval 1 q₂ q₃ 0
  obtain ⟨_, hc1', hc2', hc3'⟩ := vec4_eval 1 c₂ c₃ 0
  rw [hp0', hp1', hp2', hp3', hq0', hq1', hq2', hq3', hc1', hc2', hc3',
    show (-1 : ℝ) * (2 * γSq) = -2 * γSq by ring]
  ring

/-- Explicit `r = 4` partial lifting formula (`p₄ = q₄ = 0`, Table 2 `r = 4 (partial)`). -/
theorem barPsiRd_neg_r4_partial_eq (α : ℝ) {p₂ p₃ q₂ q₃ c₂ c₃ c₄ γSq : ℝ}
    (hp0 : 0 ≤ p₃) (hp1 : p₃ ≤ p₂) (hp2 : p₂ ≤ 1) :
    let θ₀ := -2 * γSq; let θ₁ := θ₀ - c₂ * (1 - p₂)
    let θ₂ := θ₁ - c₃ * (p₂ - p₃); let θ₃ := θ₂ - c₄ * p₃
    barPsiRd α 3 ![1, p₂, p₃, 0, 0] ![1, q₂, q₃, 0, 0] ![1, c₂, c₃, c₄, 0] γSq (-1) =
      (1 / 2 : ℝ) * ((1 - p₂ * q₂) * c₂ + (p₂ * q₂ - p₃ * q₃) * c₃ + p₃ * q₃ * c₄) -
        phiBin 3 ![1, q₂, q₃, 0, 0] ![1, c₂, c₃, c₄, 0] + γSq -
        α * (-(2 * c₂)⁻¹ * Real.log (θ₁ / θ₀) - (2 * c₃)⁻¹ * Real.log (θ₂ / θ₁) -
          (2 * c₄)⁻¹ * Real.log (θ₃ / θ₂)) := by
  dsimp only
  rw [barPsiRd_eq_thetaSeq α (antitone_vec5 hp0 hp1 hp2), barPsiRdTheta_def,
    Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl,
    show (Fin.succ (2 : Fin 4) : Fin 5) = 3 from rfl, show (Fin.last 3 : Fin 4) = 3 from rfl,
    show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl,
    show (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 from rfl,
    show (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 from rfl,
    show (Fin.succ (3 : Fin 4) : Fin 5) = 4 from rfl,
    thetaSeq_three, thetaSeq_two, thetaSeq_one, thetaSeq_zero]
  obtain ⟨hp0', hp1', hp2', hp3', hp4'⟩ := vec5_eval 1 p₂ p₃ 0 0
  obtain ⟨hq0', hq1', hq2', hq3', hq4'⟩ := vec5_eval 1 q₂ q₃ 0 0
  obtain ⟨_, hc1', hc2', hc3', hc4'⟩ := vec5_eval 1 c₂ c₃ c₄ 0
  rw [hp0', hp1', hp2', hp3', hp4', hq0', hq1', hq2', hq3', hq4', hc1', hc2', hc3', hc4',
    show (-1 : ℝ) * (2 * γSq) = -2 * γSq by ring, sub_zero]
  ring

/-- General `r`-level `Θ_k` closed-form identity (`eq:negprac29` without the extra outer `-`). -/
theorem barPsiRd_neg_eq_negprac29 {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (hp : Antitone p) (γSq : ℝ) :
    barPsiRd α d p q c γSq (-1) = barPsiRdTheta α d p q c γSq (-1) ∧
      barPsiRd α d p q c γSq (-1) = barPsiRdTheta α d p q c (-γSq) 1 :=
  ⟨barPsiRd_eq_thetaSeq α hp γSq (-1),
    (barPsiRd_sign_reflection α d p q c γSq).trans (barPsiRd_eq_thetaSeq α hp (-γSq) 1)⟩

/-- **Partial-vs-full indistinguishability at `p_r = q_r = 0`**. -/
theorem barPsiRd_partial_eq_full_at_zero {d : ℕ} (α : ℝ) {p q c : Fin (d + 3) → ℝ}
    (h : HasSflRdtAdmissibleParams (d + 1) p q c)
    (hp_last : p (Fin.last (d + 1)).castSucc = 0)
    (hq_last : q (Fin.last (d + 1)).castSucc = 0) (γSq : ℝ) :
    sflBk p (Fin.last (d + 1)) = 0 ∧ sflCk q (Fin.last (d + 1)) = 0 ∧
      barPsiRd α (d + 1) p q c γSq (-1) =
        (1 / 2 : ℝ) * (∑ k : Fin (d + 1), (p k.castSucc.castSucc * q k.castSucc.castSucc -
            p k.castSucc.succ * q k.castSucc.succ) * c k.castSucc.succ) -
          parisiCascadeSeq (fun _ : Fin (d + 1) ↦ gaussianReal 0 1) (sflRdtInnerExp c)
            (fun v ↦ |∑ l : Fin (d + 1), sflCk q (Fin.rev l).castSucc * v l|) + γSq -
          α * (∑ k : Fin (d + 1), -(2 * c k.castSucc.succ)⁻¹ *
            Real.log (thetaSeq (-2 * γSq) p c k.succ / thetaSeq (-2 * γSq) p c k.castSucc)) := by
  refine ⟨by rw [sflBk_eq, Fin.succ_last, hp_last, h.2.1, sub_self, Real.sqrt_zero],
    by rw [sflCk_eq, Fin.succ_last, hq_last, h.2.2.2.2.1, sub_self, Real.sqrt_zero], ?_⟩
  rw [barPsiRd_eq_thetaSeq α h.2.2.1 γSq (-1), barPsiRdTheta_def,
    phiBin_partial_drop_z_out q c hq_last h.2.2.2.2.1, Fin.sum_univ_castSucc,
    show (p (Fin.last (d + 1)).castSucc * q (Fin.last (d + 1)).castSucc -
        p (Fin.last (d + 1)).succ * q (Fin.last (d + 1)).succ) * c (Fin.last (d + 1)).succ = 0
      from by rw [Fin.succ_last, hp_last, hq_last, h.2.1, h.2.2.2.2.1]; ring,
    add_zero, hp_last, zero_div, add_zero, show (-1 : ℝ) * (2 * γSq) = -2 * γSq by ring]
  ring

private lemma parisiCascadeSeq_fin1_eq (q₂ c₂ z_out : ℝ) :
    parisiCascadeSeq (fun _ : Fin 1 ↦ gaussianReal 0 1) ![c₂]
        (fun v ↦ |√q₂ * z_out + √(1 - q₂) * v 0|) =
      parisiLogMoment (gaussianReal 0 1) c₂ (fun v₁ ↦ |√(1 - q₂) * v₁ + √q₂ * z_out|) := by
  rw [parisiCascadeSeq_succ]; simp only [parisiCascadeSeq_zero, Matrix.cons_val_zero, Fin.cons_zero]
  congr 1; ext v₁; congr 1; ring

private lemma measurable_parisiLogMoment_bin (q₂ c₂ : ℝ) :
    Measurable (fun v₀ : ℝ ↦ parisiLogMoment (gaussianReal 0 1) c₂
      (fun v₁ ↦ |√(1 - q₂) * v₁ + √q₂ * v₀|)) := by
  rw [show (fun v₀ : ℝ ↦ parisiLogMoment (gaussianReal 0 1) c₂
        (fun v₁ ↦ |√(1 - q₂) * v₁ + √q₂ * v₀|)) =
      fun z_out : ℝ ↦ parisiCascadeSeq (fun _ : Fin 1 ↦ gaussianReal 0 1) ![c₂]
        (fun v ↦ |√q₂ * z_out + √(1 - q₂) * v 0|) from
    funext fun z ↦ (parisiCascadeSeq_fin1_eq q₂ c₂ z).symm]
  exact measurable_parisiCascadeSeq (fun _ : Fin 1 ↦ gaussianReal 0 1) ![c₂]
    (F := fun q : ℝ × (Fin 1 → ℝ) ↦ |√q₂ * q.1 + √(1 - q₂) * q.2 0|) (by fun_prop)

private lemma integrable_exp_abs_parisiLogMoment_bin {q₂ c₂ : ℝ} (hc₂ : 0 < c₂) :
    Integrable (fun v₀ : ℝ ↦ Real.exp (1 * |parisiLogMoment (gaussianReal 0 1) c₂
      (fun v₁ ↦ |√(1 - q₂) * v₁ + √q₂ * v₀|)|)) (gaussianReal 0 1) := by
  let g (v₀ : ℝ) : ℝ :=
    parisiLogMoment (gaussianReal 0 1) c₂ (fun v₁ ↦ |√(1 - q₂) * v₁ + √q₂ * v₀|)
  have hexp_int (v₀ : ℝ) : Integrable (fun v₁ : ℝ ↦
      Real.exp (c₂ * |√(1 - q₂) * v₁ + √q₂ * v₀|)) (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_abs_std' (c₂ * |√(1 - q₂)|)).const_mul
      (Real.exp (c₂ * |√q₂ * v₀|))).mono' (by fun_prop) (ae_of_all _ fun v₁ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (calc c₂ * |√(1 - q₂) * v₁ + √q₂ * v₀|
        ≤ c₂ * (|√(1 - q₂) * v₁| + |√q₂ * v₀|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hc₂.le
      _ = c₂ * |√q₂ * v₀| + c₂ * |√(1 - q₂)| * |v₁| := by rw [abs_mul, abs_mul]; ring)
  have hC_int : Integrable (fun v₁ : ℝ ↦ Real.exp (c₂ * |√(1 - q₂) * v₁|))
      (gaussianReal 0 1) := by simpa using hexp_int 0
  let C : ℝ := parisiLogMoment (gaussianReal 0 1) c₂ (fun v₁ ↦ |√(1 - q₂) * v₁|)
  have hg_nonneg (v₀ : ℝ) : 0 ≤ g v₀ := by
    dsimp only [g]; conv_lhs => rw [← parisiLogMoment_const (μ := gaussianReal 0 1) hc₂.ne' 0]
    exact parisiLogMoment_mono_ae hc₂ (ae_of_all _ fun _ ↦ abs_nonneg _) (by simp) (hexp_int v₀)
  have hg_le (v₀ : ℝ) : g v₀ ≤ |√q₂| * |v₀| + C := by
    have hadd_int : Integrable (fun v₁ : ℝ ↦
        Real.exp (c₂ * (|√(1 - q₂) * v₁| + |√q₂ * v₀|))) (gaussianReal 0 1) := by
      simpa [mul_add, Real.exp_add] using hC_int.mul_const (Real.exp (c₂ * |√q₂ * v₀|))
    calc g v₀ ≤ parisiLogMoment (gaussianReal 0 1) c₂ (fun v₁ ↦ |√(1 - q₂) * v₁| + |√q₂ * v₀|) :=
          parisiLogMoment_mono_ae hc₂ (ae_of_all _ fun _ ↦ abs_add_le _ _) (hexp_int v₀) hadd_int
      _ = |√q₂| * |v₀| + C := by
          rw [parisiLogMoment_add_const hc₂.ne' hC_int, abs_mul]; dsimp only [C]; ring
  refine ((integrable_exp_mul_abs_std' |√q₂|).const_mul (Real.exp C)).mono'
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (continuous_abs.measurable.comp (measurable_parisiLogMoment_bin q₂ c₂)))).aestronglyMeasurable
    (ae_of_all _ fun v₀ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, one_mul,
    abs_of_nonneg (hg_nonneg v₀)]
  exact Real.exp_le_exp.mpr (by linarith [hg_le v₀])

/-- **Partial `r = 3` (`p₃ = q₃ = 0`) collapse to full `r = 2` as `c₃ → 0⁺`**. -/
theorem tendsto_barPsiRd_neg_r3_partial_c3_zero (α : ℝ) {p₂ q₂ c₂ γSq : ℝ}
    (hp0 : 0 ≤ p₂) (hp1 : p₂ ≤ 1) (hc₂ : 0 < c₂) (hγ : 0 < γSq) :
    Tendsto (fun c₃ : ℝ ↦
        barPsiRd α 2 ![1, p₂, 0, 0] ![1, q₂, 0, 0] ![1, c₂, c₃, 0] γSq (-1))
      (𝓝[>] 0) (𝓝 (barPsiRd α 1 ![1, p₂, 0] ![1, q₂, 0] ![1, c₂, 0] γSq (-1))) := by
  let θ₁ : ℝ := -2 * γSq - c₂ * (1 - p₂)
  have hθ₁_neg : θ₁ < 0 := by
    have : 0 ≤ c₂ * (1 - p₂) := mul_nonneg hc₂.le (sub_nonneg.mpr hp1)
    dsimp only [θ₁]; linarith
  have hslope : Tendsto (fun c₃ : ℝ ↦ c₃⁻¹ * Real.log (1 - c₃ * (p₂ / θ₁)))
      (𝓝[>] 0) (𝓝 (-(p₂ / θ₁))) := by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x * (p₂ / θ₁))) (-(p₂ / θ₁)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).mul_const (p₂ / θ₁)).const_sub 1).log (by norm_num)).congr_deriv
        (by norm_num)
    have h1 := hd.tendsto_slope_zero
    simp only [smul_eq_mul, zero_add, zero_mul, sub_zero, Real.log_one] at h1
    exact h1.mono_left (nhdsWithin_mono _ fun _ hx ↦ (mem_Ioi.mp hx).ne')
  have hsph_c3 : Tendsto (fun c₃ : ℝ ↦ -(2 * c₃)⁻¹ *
      Real.log ((-2 * γSq - c₂ * (1 - p₂) - c₃ * (p₂ - 0)) / (-2 * γSq - c₂ * (1 - p₂))))
      (𝓝[>] 0) (𝓝 (p₂ / (2 * θ₁))) := by
    rw [show (fun c₃ : ℝ ↦ -(2 * c₃)⁻¹ * Real.log ((-2 * γSq - c₂ * (1 - p₂) - c₃ * (p₂ - 0)) /
          (-2 * γSq - c₂ * (1 - p₂)))) =
        fun c₃ ↦ (-1 / 2 : ℝ) * (c₃⁻¹ * Real.log (1 - c₃ * (p₂ / θ₁))) from funext fun c₃ ↦ by
      rw [show (-2 * γSq - c₂ * (1 - p₂) - c₃ * (p₂ - 0)) / (-2 * γSq - c₂ * (1 - p₂)) =
          1 - c₃ * (p₂ / θ₁) by
        dsimp only [θ₁]; rw [sub_zero, sub_div, div_self hθ₁_neg.ne, mul_div_assoc]]; ring,
      show p₂ / (2 * θ₁) = (-1 / 2 : ℝ) * -(p₂ / θ₁) by field_simp [hθ₁_neg.ne]]
    exact tendsto_const_nhds.mul hslope
  let X : ℝ → ℝ := fun v₀ ↦
    parisiLogMoment (gaussianReal 0 1) c₂ (fun v₁ ↦ |√(1 - q₂) * v₁ + √q₂ * v₀|)
  have hbin_lim : Tendsto (fun c₃ : ℝ ↦ phiBin 2 ![1, q₂, 0, 0] ![1, c₂, c₃, 0])
      (𝓝[>] 0) (𝓝 (phiBin 1 ![1, q₂, 0] ![1, c₂, 0])) := by
    have hpm := tendsto_parisiLogMoment_nhdsGT_zero
      (measurable_parisiLogMoment_bin q₂ c₂).aemeasurable one_pos
      (integrable_exp_abs_parisiLogMoment_bin hc₂)
    rw [show ∫ v₀ : ℝ, X v₀ ∂(gaussianReal 0 1) = phiBin 1 ![1, q₂, 0] ![1, c₂, 0] from by
      rw [phiBin_r1_eq]; exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only [X]; congr 1; ext v₁; congr 1; ring)] at hpm
    refine hpm.congr' (by
      filter_upwards [self_mem_nhdsWithin] with c₃ _
      rw [phiBin_partial_drop_z_out ![1, q₂, 0, 0] ![1, c₂, c₃, 0] rfl rfl, parisiCascadeSeq_succ]
      have hck0 : sflCk (![1, q₂, 0, 0] : Fin 4 → ℝ) 0 = √(1 - q₂) := by rw [sflCk_eq]; simp
      have hck1 : sflCk (![1, q₂, 0, 0] : Fin 4 → ℝ) 1 = √q₂ := by rw [sflCk_eq]; simp
      rw [show sflRdtInnerExp (![1, c₂, c₃, 0] : Fin 4 → ℝ) 0 = c₃ from rfl]
      congr 1; ext v₀; rw [parisiCascadeSeq_succ]
      simp only [parisiCascadeSeq_zero, Fin.sum_univ_two, Fin.rev_zero, Fin.cons_zero]
      change X v₀ = parisiLogMoment (gaussianReal 0 1) (sflRdtInnerExp ![1, c₂, c₃, 0] 1)
        (fun u ↦ |sflCk (![1, q₂, 0, 0] : Fin 4 → ℝ) (Fin.rev (0 : Fin 2)).castSucc * v₀ +
          sflCk (![1, q₂, 0, 0] : Fin 4 → ℝ) (Fin.rev (1 : Fin 2)).castSucc * u|)
      rw [show ((Fin.rev (0 : Fin 2)).castSucc : Fin 3) = 1 from rfl,
        show ((Fin.rev (1 : Fin 2)).castSucc : Fin 3) = 0 from rfl, hck0, hck1,
        show sflRdtInnerExp (![1, c₂, c₃, 0] : Fin 4 → ℝ) 1 = c₂ from rfl]
      dsimp only [X]; congr 1; ext v₁; congr 1; ring)
  have hbilin : Tendsto (fun c₃ : ℝ ↦
      (1 / 2 : ℝ) * ((1 - p₂ * q₂) * c₂ + (p₂ * q₂ - 0 * 0) * c₃))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * (1 - p₂ * q₂) * c₂)) := by
    have h1 : Tendsto (fun c₃ : ℝ ↦ (1 / 2 : ℝ) * ((1 - p₂ * q₂) * c₂ + (p₂ * q₂ - 0 * 0) * c₃))
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * ((1 - p₂ * q₂) * c₂ + (p₂ * q₂ - 0 * 0) * 0))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_id.mono_left nhdsWithin_le_nhds))).const_mul (1 / 2 : ℝ)
    simpa [mul_zero, add_zero, mul_assoc] using h1
  rw [(barPsiRd_neg_r2_full_eq α hp0 hp1).1]
  have h0 : Tendsto (fun c₃ : ℝ ↦ (0 : ℝ) / (2 * (-2 * γSq - c₂ * (1 - p₂) - c₃ * (p₂ - 0))))
      (𝓝[>] 0) (𝓝 0) := by simp only [zero_div]; exact tendsto_const_nhds
  have hsph1 := ((tendsto_const_nhds (x := -(2 * c₂)⁻¹ *
      Real.log ((-2 * γSq - c₂ * (1 - p₂)) / (-2 * γSq)))).add hsph_c3).add h0
  have hcomb := ((hbilin.sub hbin_lim).add (tendsto_const_nhds (x := γSq))).sub (hsph1.const_mul α)
  simp only [add_zero] at hcomb
  exact hcomb.congr' (Eventually.of_forall fun c₃ ↦ by
    dsimp only; rw [(barPsiRd_neg_r3_full_eq α le_rfl hp0 hp1).1]; ring)

/-- **Boundary critical point at `p_r = q_r = 0`**: `barPsiRdPDeriv` vanishes at `Fin.last d`. -/
theorem barPsiRdPDeriv_neg_boundary_zero {d : ℕ} (α : ℝ) {p q c : Fin (d + 3) → ℝ}
    (hp : p (Fin.last (d + 1)).castSucc = 0)
    (hq : q (Fin.last (d + 1)).castSucc = 0) (γSq : ℝ) :
    barPsiRdPDeriv α p q c γSq (-1) (Fin.last d) = 0 := by
  rw [barPsiRdPDeriv_def]
  have hp' : p (Fin.castSucc (Fin.last (d + 1))) = 0 := hp
  have hq' : q (Fin.last d).castSucc.succ = 0 := hq
  have hfilt : (Finset.univ.filter (fun m : Fin (d + 1) ↦ Fin.last d < m)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro m _ hlt; exact not_lt.mpr (Fin.le_last m) hlt
  rw [hp', hq', hfilt, Finset.sum_empty, zero_div, add_zero, mul_zero, sub_zero, mul_zero]

/-- One-sided boundary stationarity on `[0, p_{r-1}]` at `p_r = q_r = 0`. -/
theorem hasDerivWithinAt_barPsiRd_neg_boundary {d : ℕ} (α : ℝ) {p q c : Fin (d + 3) → ℝ}
    (h : HasSflRdtAdmissibleParams (d + 1) p q c)
    (hp : p (Fin.last (d + 1)).castSucc = 0)
    (hq : q (Fin.last (d + 1)).castSucc = 0) {γSq : ℝ} (hγ : 0 < γSq) :
    HasDerivWithinAt
      (fun t ↦ barPsiRd α (d + 1)
        (Function.update p (Fin.last d).castSucc.succ t) q c γSq (-1))
      0 (Icc 0 (p (Fin.last d).castSucc.castSucc)) 0 := by
  have hdw := hasDerivWithinAt_barPsiRd_p α h γSq (-1) (Fin.last d)
    (fun k ↦ (thetaSeq_neg_lt_zero hγ h k).ne)
  have hlast_p : p (Fin.last d).succ.succ = 0 := h.2.1
  have hidx_p : p (Fin.last d).castSucc.succ = 0 := hp
  rwa [hlast_p, hidx_p, barPsiRdPDeriv_neg_boundary_zero α hp hq γSq] at hdw

/-- Overlap-derivative sign symmetry (`hopflrdt.tex:2048`). -/
theorem barPsiRdPDeriv_neg_eq_pos_negGamma {d : ℕ} (α : ℝ) (p q c : Fin (d + 2) → ℝ)
    (γSq : ℝ) (j : Fin d) :
    barPsiRdPDeriv α p q c γSq (-1) j = barPsiRdPDeriv α p q c (-γSq) 1 j := by
  rw [barPsiRdPDeriv_def, barPsiRdPDeriv_def, show (-1 : ℝ) * (2 * γSq) = 1 * (2 * (-γSq)) by ring]

end Papers.arxiv_2312_00071
