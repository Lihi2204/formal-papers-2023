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

public import Papers.arxiv_2312_00071.NegativeHopfield

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Modulo-`m` Negative Square-Root Hopfield Bounds, `d = 0` Refutation, and Errata #3–#5

Under standard Lean axioms, this module completes the formalization of Section 3.2 of Stojnic
(*Studying Hopfield models via fully lifted random duality theory*, `arXiv:2312.00071v1`) on
top of `NegativeHopfield.lean`:

- **Modulo-`m` negative Hopfield theorem (`thme:negthmprac2`)**:
  `neg_thm_prac2` establishes the `(d, c)`-supremum upper bound on `-f_{sq,m}^-(∞)`, its exact
  `sSup = -sInf` sign-reflection counterpart, and the `(p, q)` stationarity equations across all
  lifting depths `d` and admissible `c` (`HasSflRdtAdmissibleCParams d c`).
- **Fixed-`d = 0` behavior and concrete refutations**:
  `neg_thm_prac2_d_zero` evaluates the `(0, ![1, 0])` candidate inside the `(d, c)`-supremum,
  while `hopfieldSqGroundEnergyN_neg_refutes_fixed_d0_moduloC` refutes any fixed-`d = 0` upper
  bound `-f_{sq,m}^-(∞) ≤ -√(2/π) + √α` unconditionally at `α = 1/4` (for all `m, n ≥ 1`) and
  asymptotically at `α = 1, m = n` via the `1`-RSB bound `hopfieldSqGroundEnergyN_neg_ge_rsb1`.
- **Two-point `d = 1` IVT non-vacuity witness**:
  `neg_thm_prac2_multipoint_nonvacuity` constructs genuine interior `(pHat, qHat, γSq)` stationary
  solutions at `d = 1, α = 7/2` over `C = {![1, 4, 0], ![1, (10 : ℝ) ^ 10, 0]}` separated across
  `q = 1 - 10⁻⁸`.
- **Source Discrepancies #3–#5 counterexamples**:
  `erratum_eq_negprac24_counterexample`, `erratum_eq_negprac24_r2_counterexample`,
  `erratum_eq_negthmprac2eq2_counterexample`, and `erratum_eq_negthmprac2eq3_counterexample`.

## Main declarations

- `Papers.«arxiv-2312.00071».neg_thm_prac2`,
  `Papers.«arxiv-2312.00071».neg_thm_prac2_d_zero`,
  `Papers.«arxiv-2312.00071».hopfieldSqGroundEnergyN_neg_refutes_fixed_d0_moduloC`,
  `Papers.«arxiv-2312.00071».neg_thm_prac2_multipoint_nonvacuity`.
- `Papers.«arxiv-2312.00071».erratum_eq_negprac24_counterexample`,
  `Papers.«arxiv-2312.00071».erratum_eq_negprac24_r2_counterexample`,
  `Papers.«arxiv-2312.00071».erratum_eq_negthmprac2eq2_counterexample`,
  `Papers.«arxiv-2312.00071».erratum_eq_negthmprac2eq3_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Local shell, supremum, and `r = 1..2` helpers -/

private lemma hopfield_shells_eventually {m : ℕ → ℕ} (hm_pos : ∀ᶠ n in atTop, 0 < m n) :
    ∀ᶠ n in atTop, (hopfieldHypercubeSet n).Nonempty ∧ IsCompact (hopfieldHypercubeSet n) ∧
      (∀ x ∈ hopfieldHypercubeSet n, ‖x‖ = 1) ∧ (hopfieldSphere (m n)).Nonempty ∧
      IsCompact (hopfieldSphere (m n)) ∧ (∀ y ∈ hopfieldSphere (m n), ‖y‖ = 1) := by
  filter_upwards [eventually_gt_atTop 0, hm_pos] with n hn hmn
  exact ⟨hopfieldHypercubeSet_nonempty n, hopfieldHypercubeSet_isCompact n,
    fun _ hx ↦ hopfieldHypercubeSet_norm_eq_one hn hx, hopfieldSphere_nonempty hmn,
    hopfieldSphere_isCompact (m n), fun _ hy ↦ hopfieldSphere_norm_eq_one hy⟩

private lemma csSup_set_eq_neg_csInf_neg (S : Set ℝ) (hS : S.Nonempty) (hBdd : BddAbove S) :
    sSup S = -sInf ((fun x : ℝ ↦ -x) '' S) := by
  have hbdd_neg : BddBelow ((fun x : ℝ ↦ -x) '' S) :=
    let ⟨B, hB⟩ := hBdd; ⟨-B, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hB hx)⟩
  refine le_antisymm (csSup_le hS ?_) (neg_le.mp (le_csInf (hS.image _) ?_))
  · intro x hx; linarith [csInf_le hbdd_neg ⟨x, hx, rfl⟩]
  · rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (le_csSup hBdd hx)

private lemma csSup_image_eq_neg_csInf_neg {α : Type*} (S : Set α) (hS : S.Nonempty)
    (f : α → ℝ) (hf : BddAbove (f '' S)) :
    sSup (f '' S) = -sInf ((fun x ↦ -f x) '' S) := by
  rw [csSup_set_eq_neg_csInf_neg (f '' S) (hS.image _) hf, Set.image_image]

private lemma antitone_vec3 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Antitone (![1, a, 0] : Fin 3 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma sqrt_two_div_pi_bounds : (0.79785 : ℝ) < √(2 / π) ∧ √(2 / π) < 0.79795 := by
  have hpi_gt := Real.pi_gt_d4; have hpi_lt := Real.pi_lt_d4
  exact ⟨Real.lt_sqrt_of_sq_lt (by rw [lt_div_iff₀ Real.pi_pos]; nlinarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by rw [div_lt_iff₀ Real.pi_pos]; nlinarith)⟩

private lemma thetaSeq_one {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 3) → ℝ) :
    thetaSeq θ₁ p c 1 = θ₁ - c 1 * (p 0 - p 1) := by
  rw [show (1 : Fin (d + 2)) = (0 : Fin (d + 1)).succ from rfl, thetaSeq_step,
    show (0 : Fin (d + 1)).castSucc = (0 : Fin (d + 2)) from rfl, thetaSeq_zero]; rfl

private lemma sflCk_eq' {d : ℕ} (q : Fin (d + 2) → ℝ) (k : Fin (d + 1)) :
    sflCk q k = √(q k.castSucc - q k.succ) := ProbabilityTheory.sflRdtC_def q k

private lemma phiBin_r1_eq (q₂ c₂ : ℝ) :
    phiBin 1 ![1, q₂, 0] ![1, c₂, 0] = ∫ z_out : ℝ, parisiLogMoment (gaussianReal 0 1) c₂
        (fun v₁ ↦ |√q₂ * z_out + √(1 - q₂) * v₁|) ∂(gaussianReal 0 1) := by
  rw [phiBin_def]; refine integral_congr_ae (ae_of_all _ fun z_out ↦ ?_)
  dsimp only; rw [parisiCascadeSeq_succ]
  have hck0 : sflCk (![1, q₂, 0] : Fin 3 → ℝ) 0 = √(1 - q₂) := by rw [sflCk_eq']; simp
  have hck1 : sflCk (![1, q₂, 0] : Fin 3 → ℝ) 1 = √q₂ := by rw [sflCk_eq']; simp
  simp only [parisiCascadeSeq_zero, Fin.sum_univ_one, Fin.rev_zero, Fin.cons_zero]
  change parisiLogMoment (gaussianReal 0 1) (sflRdtInnerExp ![1, c₂, 0] 0)
      (fun u ↦ |sflCk (![1, q₂, 0] : Fin 3 → ℝ) 1 * z_out +
        sflCk (![1, q₂, 0] : Fin 3 → ℝ) 0 * u|) = _
  rw [show sflRdtInnerExp (![1, c₂, 0] : Fin 3 → ℝ) 0 = c₂ from rfl, hck0, hck1]

/-! ### 2. Modulo-`m` negative Hopfield theorem (`thme:negthmprac2`) and `d = 0` refutation -/

/-- **Theorem (`thme:negthmprac2`, `eq:negthmprac2eq1`–`eq:negthmprac2eq3`)**:
under `ModuloMSflRdtFrame`, any asymptotic normalized negative Hopfield primal limit `negFMod`
is upper-bounded by the `(d, c)`-supremum of `(p, q)`- and `γSq`-stationary `barPsiRd` values
over all `d : ℕ` and admissible `c` (`HasSflRdtAdmissibleCParams d c`), agrees with `-sInf` under
the repaired `barPsiRd_sign_reflection`, and satisfies the `(p, q)` stationarity equations. -/
theorem neg_thm_prac2 {m : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hsflMod : ModuloMSflRdtFrame m (fun n ↦ hopfieldHypercubeSet n)
      (fun n ↦ hopfieldSphere (m n)) (fun _ _ ↦ 0) {1} {1} (-1) α)
    {negFMod : ℝ}
    (hf : Tendsto (fun n : ℕ ↦ -hopfieldSqGroundEnergyN (m := m n) (hopfieldHypercube n)
      (hopfieldHypercube_nonempty n) (-1)) atTop (𝓝 negFMod))
    (pHat qHat : (d : ℕ) → (Fin (d + 2) → ℝ) → ℕ → Fin (d + 2) → ℝ)
    (pHatLim qHatLim : (d : ℕ) → (Fin (d + 2) → ℝ) → Fin (d + 2) → ℝ)
    (γSq : (d : ℕ) → (Fin (d + 2) → ℝ) → ℝ)
    (hBdd : BddAbove {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧
        v = barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) (-1)})
    (hC : ∀ (d : ℕ) (c : Fin (d + 2) → ℝ), HasSflRdtAdmissibleCParams d c →
      HasSflRdtAdmissibleParams d (pHatLim d c) (qHatLim d c) c ∧
      0 < γSq d c ∧
      HasDerivAt (fun γ ↦ barPsiRd α d (pHatLim d c) (qHatLim d c) c γ (-1)) 0 (γSq d c) ∧
      HasSflRdtStationarityPQ (fun p q c' ↦ barPsiRd α d p q c' (γSq d c) (-1))
        (pHatLim d c) (qHatLim d c) c ∧
      Tendsto (pHat d c) atTop (𝓝 (pHatLim d c)) ∧
      Tendsto (qHat d c) atTop (𝓝 (qHatLim d c)) ∧
      ∀ᶠ n in atTop, HasSflRdtAdmissibleParams d (pHat d c n) (qHat d c n) c ∧
        HasSflRdtStationarityPQ (fun p q c' ↦ sflPsiRd d (m n) n (fun _ ↦ 0)
            (hopfieldHypercubeSet n) (hopfieldSphere (m n)) p q c' 1 1 (-1))
          (pHat d c n) (qHat d c n) c) :
    negFMod ≤ sSup {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧
        v = barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) (-1)} ∧
    negFMod ≤ -sInf {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧
        v = -barPsiRd α d (pHatLim d c) (qHatLim d c) c (-γSq d c) 1} ∧
    ∀ (d : ℕ) (c : Fin (d + 2) → ℝ), HasSflRdtAdmissibleCParams d c →
      ∀ j : Fin d,
        ((pHatLim d c) j.succ.succ < (pHatLim d c) j.castSucc.castSucc →
          barPsiRdPDeriv α (pHatLim d c) (qHatLim d c) c (γSq d c) (-1) j = 0) ∧
        ((qHatLim d c) j.succ.succ < (qHatLim d c) j.castSucc.castSucc →
          barPsiRdQDeriv (pHatLim d c) (qHatLim d c) c j = 0) := by
  let Lrd : (d : ℕ) → (Fin (d + 2) → ℝ) → ℝ :=
    fun d c ↦ barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) (-1)
  have hLrd : ∀ d c, HasSflRdtAdmissibleCParams d c →
      IsSflRdtPQDualLimit d m (fun n ↦ hopfieldHypercubeSet n) (fun n ↦ hopfieldSphere (m n))
        (fun _ _ ↦ 0) 1 1 (-1) c (Lrd d c) := by
    intro d c hc
    obtain ⟨hAdm, hγ, hderiv, _, hp, hq, hstat⟩ := hC d c hc
    have hadm := (parisiThetaSeq_neg_of_neg (sflRdtInnerB (pHatLim d c)) (sflRdtInnerExp c)
      (by linarith : (-1 : ℝ) * (2 * γSq d c) < 0)
      (fun i ↦ (ProbabilityTheory.sflRdtInnerExp_pos hAdm i).le)).1
    have htend := tendsto_sflRdtDual_hopfield_of_tendsto hα hm hm_pos d hAdm hγ (Or.inr rfl) hadm
      ((hasDerivAt_barPsiRd_gammaSq_iff α d (pHatLim d c) (qHatLim d c) c (γSq d c) (-1)).mp
        hderiv)
      (hstat.mono fun _ hn ↦ hn.1) hp hq tendsto_const_nhds
    exact ⟨pHat d c, qHat d c, by simpa only [mul_zero] using hstat,
      by simpa only [mul_zero] using htend⟩
  have hprimal : Tendsto (fun n ↦ (∫ G, sflPsiRp (m n) n (fun _ ↦ 0)
        (hopfieldHypercubeSet n) (hopfieldSphere (m n)) (-1) G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ))
      atTop (𝓝 negFMod) := by
    refine hf.congr' ?_
    filter_upwards [hm_pos] with n hmn
    rw [hopfieldSqGroundEnergyN_eq_neg_primal hmn (hopfieldHypercube n)
      (hopfieldHypercube_nonempty n) (-1)]
    simp_rw [hopfieldHypercubeSet_def, hopfieldSphere_def]
    ring
  have hsup : negFMod ≤ sSup {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧ v = Lrd d c} :=
    moduloM_unit_norm (Or.inr rfl) hα hm (hopfield_shells_eventually hm_pos) hsflMod negFMod
      hprimal Lrd hLrd hBdd
  let S : Set ℝ := {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
    HasSflRdtAdmissibleCParams d c ∧ v = Lrd d c}
  have hS_ne : S.Nonempty := ⟨Lrd 0 ![1, 0], 0, ![1, 0],
    ProbabilityTheory.isSflRdtParams_zero.cParams, rfl⟩
  have hS_img : ((fun x : ℝ ↦ -x) '' S) = {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧
        v = -barPsiRd α d (pHatLim d c) (qHatLim d c) c (-γSq d c) 1} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, S, Lrd]
    constructor
    · rintro ⟨v, ⟨d, c, hc, rfl⟩, rfl⟩
      exact ⟨d, c, hc, by rw [barPsiRd_sign_reflection]⟩
    · rintro ⟨d, c, hc, rfl⟩
      exact ⟨barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) (-1), ⟨d, c, hc, rfl⟩,
        by rw [barPsiRd_sign_reflection]⟩
  have hsup_eq : sSup S = -sInf {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧
        v = -barPsiRd α d (pHatLim d c) (qHatLim d c) c (-γSq d c) 1} := by
    rw [← hS_img]; exact csSup_set_eq_neg_csInf_neg S hS_ne hBdd
  refine ⟨hsup, by rw [← hsup_eq]; exact hsup, fun d c hc j ↦ ?_⟩
  obtain ⟨hAdm, hγ, _, hstat, _, _, _⟩ := hC d c hc
  exact ⟨fun hlt ↦ neg_thm_prac1_p_stationary α hAdm hγ hstat j hlt,
    fun hlt ↦ neg_thm_prac1_q_stationary α hAdm (γSq d c) hstat j hlt⟩

/-- Role of the `r = 1` (`d = 0`) base point inside the `(d, c)`-supremum of `neg_thm_prac2`:
`(0, ![1, 0])` is admissible and `γSq`-stationary with value `-√(2/π) + √α`, hence lower-bounds
`sSup_{(d, c)} barPsiRd` (without upper-bounding `negFMod`). -/
theorem neg_thm_prac2_d_zero (α : ℝ) (hα : 0 < α)
    (pHatLim qHatLim : (d : ℕ) → (Fin (d + 2) → ℝ) → Fin (d + 2) → ℝ)
    (γSq : (d : ℕ) → (Fin (d + 2) → ℝ) → ℝ)
    (hp0 : pHatLim 0 ![1, 0] = ![1, 0])
    (hq0 : qHatLim 0 ![1, 0] = ![1, 0])
    (hγ0 : γSq 0 ![1, 0] = √α / 2)
    (hBdd : BddAbove {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧
        v = barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) (-1)}) :
    HasSflRdtAdmissibleCParams 0 ![1, 0] ∧
      barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] (γSq 0 ![1, 0]) (-1) = -√(2 / π) + √α ∧
      -√(2 / π) + √α ≤ sSup {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
        HasSflRdtAdmissibleCParams d c ∧
          v = barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) (-1)} ∧
      HasDerivAt (fun γ ↦ barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] γ (-1)) 0 (γSq 0 ![1, 0]) := by
  have hc0 : HasSflRdtAdmissibleCParams 0 ![1, 0] := ProbabilityTheory.isSflRdtParams_zero.cParams
  obtain ⟨hderiv, hval⟩ := r1_neg_stationary_gammaSq hα
  have hval' : barPsiRd α 0 ![1, 0] ![1, 0] ![1, 0] (γSq 0 ![1, 0]) (-1) = -√(2 / π) + √α := by
    rw [hγ0, hval]
  have hmem : -√(2 / π) + √α ∈ {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧
        v = barPsiRd α d (pHatLim d c) (qHatLim d c) c (γSq d c) (-1)} :=
    ⟨0, ![1, 0], hc0, by rw [hp0, hq0, hval']⟩
  exact ⟨hc0, hval', le_csSup hBdd hmem, by rw [hγ0]; exact hderiv⟩

private lemma two_mul_sub_div_add_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let f : ℝ → ℝ := fun t ↦ Real.log t - 2 * (t - 1) / (t + 1)
  have hcont : ContinuousOn f (Ici (1 : ℝ)) := by
    refine (Real.continuousOn_log.mono fun t ht ↦ ?_).sub
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
        (continuousOn_id.add continuousOn_const) fun t ht ↦ ?_)
    · exact ne_of_gt (lt_of_lt_of_le zero_lt_one (mem_Ici.mp ht))
    · linarith [mem_Ici.mp ht]
  have hd_gt1 : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt f (t⁻¹ - 4 / (t + 1) ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_trans zero_lt_one (mem_Ioi.mp ht)).ne'
    have ht1 : t + 1 ≠ 0 := by linarith [mem_Ioi.mp ht]
    have hd1 : HasDerivAt (fun u ↦ Real.log u) t⁻¹ t := Real.hasDerivAt_log ht0
    have hd2 : HasDerivAt (fun u ↦ 2 * (u - 1) / (u + 1)) (4 / (t + 1) ^ 2) t := by
      have h := (((hasDerivAt_id t).sub_const 1).const_mul 2).div
        ((hasDerivAt_id t).add_const 1) ht1
      exact h.congr_deriv (by simp only [id_eq]; ring)
    exact hd1.sub hd2
  have hdiff : DifferentiableOn ℝ f (interior (Ici (1 : ℝ))) := by
    rw [interior_Ici]
    intro t ht
    exact (hd_gt1 t ht).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ t ∈ interior (Ici (1 : ℝ)), 0 ≤ deriv f t := by
    rw [interior_Ici]
    intro t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one (mem_Ioi.mp ht)
    have ht1 : t + 1 ≠ 0 := by linarith [mem_Ioi.mp ht]
    rw [(hd_gt1 t ht).deriv]
    have hid : t⁻¹ - 4 / (t + 1) ^ 2 = (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
      field_simp [ht_pos.ne', ht1]
      ring
    rw [hid]
    positivity
  have hmono : MonotoneOn f (Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ)) hcont hdiff hderiv_nn
  have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1] at hle
  dsimp only [f] at hle
  linarith

/-- **Concrete refutation of fixed-`d = 0` modulo-`m` upper bounds**:
(1) at `α = 1/4`, `-√(2/π) + √(1/4) < 0 ≤ -f_{sq,n}^-(∞)` for every `m, n ≥ 1`;
(2) at `α = 1, m = n`, `-√(2/π) + √1 < 0.2022 < 0.2034 ≤ -f_{sq,n}^-(∞)` eventually in `n`. -/
theorem hopfieldSqGroundEnergyN_neg_refutes_fixed_d0_moduloC :
    (-√(2 / π) + √(1 / 4 : ℝ) < 0 ∧
      ∀ m n : ℕ, 0 < m → 0 < n →
        0 ≤ -hopfieldSqGroundEnergyN (m := m) (hopfieldHypercube n)
          (hopfieldHypercube_nonempty n) (-1)) ∧
    (-√(2 / π) + √(1 : ℝ) < 0.2022 ∧
      ∀ᶠ n in atTop,
        0.2034 ≤ -hopfieldSqGroundEnergyN (m := n) (hopfieldHypercube n)
          (hopfieldHypercube_nonempty n) (-1) ∧
        -√(2 / π) + √(1 : ℝ) < -hopfieldSqGroundEnergyN (m := n) (hopfieldHypercube n)
          (hopfieldHypercube_nonempty n) (-1)) := by
  obtain ⟨hpi_lo, _⟩ := sqrt_two_div_pi_bounds
  have hq_eq : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1_eq : √(1 : ℝ) = 1 := Real.sqrt_one
  refine ⟨⟨by linarith, fun m n _ _ ↦ ?_⟩, ⟨by linarith, ?_⟩⟩
  · rw [hopfieldSqGroundEnergyN_neg_eq]
    exact div_nonneg (integral_nonneg fun G ↦ Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _)
      (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (20000 : ℕ)] with n hn_ge
    have hn_pos : 0 < n := by omega
    have hn_real : (20000 : ℝ) ≤ n := by exact_mod_cast hn_ge
    have hrsb := hopfieldSqGroundEnergyN_neg_ge_rsb1 (m := n) (n := n) hn_pos hn_pos
      (u := (11 / 5 : ℝ)) (by norm_num)
    rw [div_self (Nat.cast_pos.mpr hn_pos).ne', Real.sqrt_one, one_mul] at hrsb
    have hlog1 : (18 / 89 : ℝ) ≤ Real.log (49 / 40) := by
      simpa [show 2 * ((49 / 40 : ℝ) - 1) / ((49 / 40 : ℝ) + 1) = 18 / 89 by norm_num] using
        two_mul_sub_div_add_le_log (by norm_num : (1 : ℝ) ≤ 49 / 40)
    have hlog49 : Real.log (49 / 5 : ℝ) = 3 * Real.log 2 + Real.log (49 / 40) := by
      rw [show (49 / 5 : ℝ) = 2 ^ 3 * (49 / 40) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have hterm1 : (0.51856 : ℝ) ≤ Real.log (1 + 4 * (11 / 5 : ℝ)) / (2 * (11 / 5 : ℝ)) := by
      rw [show 1 + 4 * (11 / 5 : ℝ) = 49 / 5 by norm_num,
        show (2 * (11 / 5 : ℝ)) = 22 / 5 by norm_num, hlog49]
      linarith [Real.log_two_gt_d9]
    have hlog2 : (58 / 89 : ℝ) ≤ Real.log (59 / 30) := by
      simpa [show 2 * ((59 / 30 : ℝ) - 1) / ((59 / 30 : ℝ) + 1) = 58 / 89 by norm_num] using
        two_mul_sub_div_add_le_log (by norm_num : (1 : ℝ) ≤ 59 / 30)
    have hlog59 : Real.log (59 / 15 : ℝ) = Real.log 2 + Real.log (59 / 30) := by
      rw [show (59 / 15 : ℝ) = 2 * (59 / 30) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    have hterm2 : (0.51856 : ℝ) ≤
        1 / 3 + Real.log (1 + 4 * (11 / 5 : ℝ) / 3) / (2 * (11 / 5 : ℝ)) := by
      rw [show 1 + 4 * (11 / 5 : ℝ) / 3 = 59 / 15 by norm_num,
        show (2 * (11 / 5 : ℝ)) = 22 / 5 by norm_num, hlog59]
      linarith [Real.log_two_gt_d9]
    have hmin : (0.51856 : ℝ) ≤ min (Real.log (1 + 4 * (11 / 5 : ℝ)) / (2 * (11 / 5 : ℝ)))
        (min (1 / 3 + Real.log (1 + 4 * (11 / 5 : ℝ) / 3) / (2 * (11 / 5 : ℝ))) 1) :=
      le_min hterm1 (le_min hterm2 (by norm_num))
    have hlog32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlog3 : Real.log 3 ≤ 1.1932 := by
      rw [show (3 : ℝ) = (3 / 2) * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9]
    have hpen1 : Real.log 3 / ((11 / 5 : ℝ) * n) ≤ 0.00003 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hpen2 : (n : ℝ) * Real.log 2 / ((11 / 5 : ℝ) * n) ≤ 0.31507 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.log_two_lt_d9]
    have hpen : (Real.log 3 + (n : ℝ) * Real.log 2) / ((11 / 5 : ℝ) * n) ≤ 0.3151 := by
      rw [add_div]
      linarith
    have hres : (0.2034 : ℝ) ≤ -hopfieldSqGroundEnergyN (m := n) (hopfieldHypercube n)
        (hopfieldHypercube_nonempty n) (-1) := by
      linarith
    exact ⟨hres, by linarith⟩

/-! ### 3. Two-point `d = 1` IVT non-vacuity witness for `neg_thm_prac2` -/

private def tNeg (q y : ℝ) : ℝ := √((7 / 2 : ℝ) * y / q)

private def DNeg (c₂ q y : ℝ) : ℝ := tNeg q y * (tNeg q y / (1 - y) - c₂)

private def sZeroNeg (c₂ q : ℝ) : ℝ :=
  (-√((7 / 2 : ℝ) / q) + √((7 / 2 : ℝ) / q + 4 * c₂ ^ 2)) / (2 * c₂)

private def yZeroNeg (c₂ q : ℝ) : ℝ := (sZeroNeg c₂ q) ^ 2

private lemma sZeroNeg_mem_Ioo {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq : 0 < q) :
    sZeroNeg c₂ q ∈ Ioo 0 1 := by
  have h1 : √((7 / 2 : ℝ) / q) < √((7 / 2 : ℝ) / q + 4 * c₂ ^ 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [Real.sq_sqrt (by positivity)]
    linarith [sq_pos_of_pos hc₂]
  have h2 : √((7 / 2 : ℝ) / q + 4 * c₂ ^ 2) < √((7 / 2 : ℝ) / q) + 2 * c₂ := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    have hk_sq : √((7 / 2 : ℝ) / q) ^ 2 = (7 / 2 : ℝ) / q := Real.sq_sqrt (by positivity)
    have hk_pos : 0 < √((7 / 2 : ℝ) / q) := Real.sqrt_pos.mpr (by positivity)
    nlinarith [mul_pos hk_pos hc₂]
  dsimp only [sZeroNeg]
  exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

private lemma yZeroNeg_mem_Ioo {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq : 0 < q) :
    yZeroNeg c₂ q ∈ Ioo 0 1 := by
  have hs := sZeroNeg_mem_Ioo hc₂ hq
  dsimp only [yZeroNeg]
  exact ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩

private lemma tNeg_yZeroNeg_eq {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq : 0 < q) :
    tNeg q (yZeroNeg c₂ q) = c₂ * (1 - yZeroNeg c₂ q) := by
  have hs := sZeroNeg_mem_Ioo hc₂ hq
  have ht : tNeg q (yZeroNeg c₂ q) = √((7 / 2 : ℝ) / q) * sZeroNeg c₂ q := by
    rw [tNeg, yZeroNeg, show (7 / 2 : ℝ) * sZeroNeg c₂ q ^ 2 / q =
        ((7 / 2 : ℝ) / q) * sZeroNeg c₂ q ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hs.1.le]
  rw [ht, yZeroNeg]
  dsimp only [sZeroNeg]
  set k : ℝ := √((7 / 2 : ℝ) / q)
  set r : ℝ := √((7 / 2 : ℝ) / q + 4 * c₂ ^ 2)
  have hk_sq : k ^ 2 = (7 / 2 : ℝ) / q := Real.sq_sqrt (by positivity)
  have hr_sq : r ^ 2 = (7 / 2 : ℝ) / q + 4 * c₂ ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hc₂.ne']
  nlinarith [hk_sq, hr_sq]

private lemma DNeg_yZeroNeg_eq {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq : 0 < q) :
    DNeg c₂ q (yZeroNeg c₂ q) = 0 := by
  have hy := yZeroNeg_mem_Ioo hc₂ hq
  have hne : 1 - yZeroNeg c₂ q ≠ 0 := by linarith [hy.2]
  rw [DNeg, tNeg_yZeroNeg_eq hc₂ hq, mul_div_cancel_right₀ _ hne, sub_self, mul_zero]

private lemma yZeroNeg_lt_iff {c₂ q y : ℝ} (hc₂ : 0 < c₂) (hq : 0 < q) (hy0 : 0 ≤ y) :
    yZeroNeg c₂ q < y ↔ c₂ * (1 - y) < tNeg q y := by
  have hyz := yZeroNeg_mem_Ioo hc₂ hq
  let f : ℝ → ℝ := fun u ↦ tNeg q u - c₂ * (1 - u)
  have hf_mono : StrictMonoOn f (Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have ht : tNeg q a < tNeg q b := Real.sqrt_lt_sqrt (by positivity) (by
      rw [div_lt_div_iff_of_pos_right hq]; nlinarith)
    dsimp only [f]
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_left hab 1) hc₂]
  have hf0 : f (yZeroNeg c₂ q) = 0 := by
    dsimp only [f]; rw [tNeg_yZeroNeg_eq hc₂ hq, sub_self]
  constructor
  · intro hlt
    have hf_lt := hf_mono hyz.1.le hy0 hlt
    dsimp only [f] at hf_lt
    linarith [hf0]
  · intro hlt
    rcases lt_or_ge (yZeroNeg c₂ q) y with h | h
    · exact h
    · exfalso
      rcases eq_or_lt_of_le h with heq | hgt
      · rw [heq, tNeg_yZeroNeg_eq hc₂ hq] at hlt; exact lt_irrefl _ hlt
      · have hf_lt := hf_mono hy0 hyz.1.le hgt
        dsimp only [f] at hf_lt
        linarith [hf0]

private lemma DNeg_strictMonoOn {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq : 0 < q) :
    StrictMonoOn (DNeg c₂ q) (Ico (yZeroNeg c₂ q) 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hyz := yZeroNeg_mem_Ioo hc₂ hq
  have hy1_pos : 0 < y₁ := lt_of_lt_of_le hyz.1 hy₁.1
  have hy2_pos : 0 < y₂ := hy1_pos.trans hlt
  have ht_lt : tNeg q y₁ < tNeg q y₂ :=
    Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (by norm_num) hy1_pos.le) hq.le)
      (by rw [div_lt_div_iff_of_pos_right hq]; nlinarith)
  have ht1_pos : 0 < tNeg q y₁ := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hy1_pos) hq)
  have ht2_pos : 0 < tNeg q y₂ := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hy2_pos) hq)
  have h1my2 : 0 < 1 - y₂ := sub_pos.mpr hy₂.2
  have h1my1 : 0 < 1 - y₁ := sub_pos.mpr hy₁.2
  have hq_lt : tNeg q y₁ / (1 - y₁) < tNeg q y₂ / (1 - y₂) := by
    rw [div_lt_div_iff₀ h1my1 h1my2]
    nlinarith
  have hdiff1_nn : 0 ≤ tNeg q y₁ / (1 - y₁) - c₂ := by
    rcases eq_or_lt_of_le hy₁.1 with rfl | hgt
    · rw [tNeg_yZeroNeg_eq hc₂ hq, mul_div_cancel_right₀ _ h1my1.ne', sub_self]
    · have h := (yZeroNeg_lt_iff hc₂ hq hy1_pos.le).mp hgt
      rw [sub_nonneg, le_div_iff₀ h1my1]; exact h.le
  have hdiff2_pos : 0 < tNeg q y₂ / (1 - y₂) - c₂ := by linarith
  dsimp only [DNeg]
  calc tNeg q y₁ * (tNeg q y₁ / (1 - y₁) - c₂)
      ≤ tNeg q y₂ * (tNeg q y₁ / (1 - y₁) - c₂) := mul_le_mul_of_nonneg_right ht_lt.le hdiff1_nn
    _ < tNeg q y₂ * (tNeg q y₂ / (1 - y₂) - c₂) :=
        mul_lt_mul_of_pos_left (by linarith) ht2_pos

private lemma continuousOn_DNeg_y {c₂ q : ℝ} : ContinuousOn (DNeg c₂ q) (Iio 1) := by
  have ht : Continuous (fun y : ℝ ↦ tNeg q y) := by
    dsimp only [tNeg]; fun_prop
  refine ht.continuousOn.mul ((ht.continuousOn.div
    (continuous_const.sub continuous_id).continuousOn
    fun y hy ↦ by change 1 - y ≠ 0; linarith [mem_Iio.mp hy]).sub continuousOn_const)

private lemma continuousAt_yZeroNeg {c₂ q₀ : ℝ} (hq₀ : 0 < q₀) :
    ContinuousAt (yZeroNeg c₂) q₀ := by
  unfold yZeroNeg sZeroNeg
  have hq_ne : q₀ ≠ 0 := hq₀.ne'
  fun_prop (disch := assumption)

private lemma continuousAt_DNeg_q {c₂ y : ℝ} (hy1 : y ≠ 1) {q₀ : ℝ} (hq₀ : 0 < q₀) :
    ContinuousAt (fun q ↦ DNeg c₂ q y) q₀ := by
  dsimp only [DNeg, tNeg]
  have hq_ne : q₀ ≠ 0 := hq₀.ne'
  have h1y_ne : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  fun_prop (disch := assumption)

private lemma exists_pStarNeg {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ y ∈ Ioo (yZeroNeg c₂ q) 1, DNeg c₂ q y = (7 / 2 : ℝ) / (1 - q) := by
  let y₀ := yZeroNeg c₂ q
  have hy₀ := yZeroNeg_mem_Ioo hc₂ hq0
  let R : ℝ := (7 / 2 : ℝ) / (1 - q)
  have hR_pos : 0 < R := div_pos (by norm_num) (sub_pos.mpr hq1)
  let t₀ : ℝ := tNeg q y₀
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hy₀.1) hq0)
  let δ : ℝ := min ((1 - y₀) / 2) (t₀ / ((R + 1) / t₀ + c₂ + 1))
  have hδ_pos : 0 < δ := lt_min (by linarith [hy₀.2]) (div_pos ht₀_pos (by positivity))
  let y₁ : ℝ := 1 - δ
  have hy₀_lt_y₁ : y₀ < y₁ := by
    have hδ_le : δ ≤ (1 - y₀) / 2 := min_le_left _ _
    dsimp only [y₁]; linarith [hy₀.2]
  have hy₁_lt1 : y₁ < 1 := by dsimp only [y₁]; linarith
  have ht₁_gt : t₀ < tNeg q y₁ :=
    Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg (by norm_num) hy₀.1.le) hq0.le)
      (by rw [div_lt_div_iff_of_pos_right hq0]; nlinarith [hy₀.1])
  have hD₁_gt : R < DNeg c₂ q y₁ := by
    have hδ_le : δ ≤ t₀ / ((R + 1) / t₀ + c₂ + 1) := min_le_right _ _
    have h1y₁ : 1 - y₁ = δ := by dsimp only [y₁]; ring
    have hdiv : (R + 1) / t₀ + c₂ + 1 ≤ t₀ / δ := by
      rw [le_div_iff₀ hδ_pos]
      have hmul := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ (R + 1) / t₀ + c₂ + 1)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    have hdiv1 : (R + 1) / t₀ < tNeg q y₁ / (1 - y₁) - c₂ := by
      rw [h1y₁]
      have h1 : t₀ / δ < tNeg q y₁ / δ := div_lt_div_of_pos_right ht₁_gt hδ_pos
      linarith
    have hprod : R + 1 < t₀ * (tNeg q y₁ / (1 - y₁) - c₂) := by
      have hmul := mul_lt_mul_of_pos_left hdiv1 ht₀_pos
      rwa [mul_div_cancel₀ _ ht₀_pos.ne'] at hmul
    have hprod2 : t₀ * (tNeg q y₁ / (1 - y₁) - c₂) ≤ DNeg c₂ q y₁ := by
      dsimp only [DNeg]
      have hpos_rhs : 0 ≤ tNeg q y₁ / (1 - y₁) - c₂ := by
        linarith [div_pos (by positivity : 0 < R + 1) ht₀_pos]
      exact mul_le_mul_of_nonneg_right ht₁_gt.le hpos_rhs
    linarith
  have hcont : ContinuousOn (DNeg c₂ q) (Icc y₀ y₁) :=
    continuousOn_DNeg_y.mono fun y hy ↦ lt_of_le_of_lt hy.2 hy₁_lt1
  have hmem : R ∈ Icc (DNeg c₂ q y₀) (DNeg c₂ q y₁) := by
    rw [DNeg_yZeroNeg_eq hc₂ hq0]
    exact ⟨hR_pos.le, hD₁_gt.le⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hy₀_lt_y₁.le hcont hmem
  have hy_ne : y ≠ y₀ := fun h ↦ by
    rw [h, DNeg_yZeroNeg_eq hc₂ hq0] at hy_eq; linarith
  exact ⟨y, ⟨lt_of_le_of_ne hy_mem.1 (Ne.symm hy_ne), lt_of_le_of_lt hy_mem.2 hy₁_lt1⟩, hy_eq⟩

private def pStarNeg (c₂ q : ℝ) : ℝ :=
  if h : 0 < c₂ ∧ 0 < q ∧ q < 1 then
    Classical.choose (exists_pStarNeg h.1 h.2.1 h.2.2)
  else 0

private lemma pStarNeg_spec {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq0 : 0 < q) (hq1 : q < 1) :
    pStarNeg c₂ q ∈ Ioo (yZeroNeg c₂ q) 1 ∧
      DNeg c₂ q (pStarNeg c₂ q) = (7 / 2 : ℝ) / (1 - q) := by
  dsimp only [pStarNeg]
  split_ifs with h
  · exact Classical.choose_spec (exists_pStarNeg h.1 h.2.1 h.2.2)
  · exact absurd ⟨hc₂, hq0, hq1⟩ h

private lemma pStarNeg_lt_of_gt (c₂ q u : ℝ) (hc₂ : 0 < c₂) (hq0 : 0 < q) (hq1 : q < 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (ht : c₂ * (1 - u) < tNeg q u)
    (hD : (7 / 2 : ℝ) / (1 - q) < DNeg c₂ q u) : pStarNeg c₂ q < u := by
  obtain ⟨hp_mem, hp_eq⟩ := pStarNeg_spec hc₂ hq0 hq1
  have hu_mem : u ∈ Ico (yZeroNeg c₂ q) 1 := ⟨((yZeroNeg_lt_iff hc₂ hq0 hu0).mpr ht).le, hu1⟩
  have hp_mem' : pStarNeg c₂ q ∈ Ico (yZeroNeg c₂ q) 1 := ⟨hp_mem.1.le, hp_mem.2⟩
  exact (DNeg_strictMonoOn hc₂ hq0).lt_iff_lt hp_mem' hu_mem |>.mp (by rw [hp_eq]; exact hD)

private lemma lt_pStarNeg_of_lt (c₂ q u : ℝ) (hc₂ : 0 < c₂) (hq0 : 0 < q) (hq1 : q < 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (ht : c₂ * (1 - u) < tNeg q u)
    (hD : DNeg c₂ q u < (7 / 2 : ℝ) / (1 - q)) : u < pStarNeg c₂ q := by
  obtain ⟨hp_mem, hp_eq⟩ := pStarNeg_spec hc₂ hq0 hq1
  have hu_mem : u ∈ Ico (yZeroNeg c₂ q) 1 := ⟨((yZeroNeg_lt_iff hc₂ hq0 hu0).mpr ht).le, hu1⟩
  have hp_mem' : pStarNeg c₂ q ∈ Ico (yZeroNeg c₂ q) 1 := ⟨hp_mem.1.le, hp_mem.2⟩
  exact (DNeg_strictMonoOn hc₂ hq0).lt_iff_lt hu_mem hp_mem' |>.mp (by rw [hp_eq]; exact hD)

private lemma continuousOn_pStarNeg {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ContinuousOn (pStarNeg c₂) (Ioo 0 1) := by
  rw [Metric.continuousOn_iff]
  intro q₀ hq₀ ε hε
  obtain ⟨hp₀_mem, hp₀_eq⟩ := pStarNeg_spec hc₂ hq₀.1 hq₀.2
  let p₀ := pStarNeg c₂ q₀
  let a := max ((yZeroNeg c₂ q₀ + p₀) / 2) (p₀ - ε / 2)
  let b := min ((p₀ + 1) / 2) (p₀ + ε / 2)
  have ha_lo : yZeroNeg c₂ q₀ < a := lt_of_lt_of_le (by linarith [hp₀_mem.1]) (le_max_left _ _)
  have ha_hi : a < p₀ := max_lt (by linarith [hp₀_mem.1]) (by linarith)
  have hb_lo : p₀ < b := lt_min (by linarith [hp₀_mem.2]) (by linarith)
  have hb_hi : b < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hp₀_mem.2])
  have ha_eps : p₀ - ε < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hb_eps : b < p₀ + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hDa_lt : DNeg c₂ q₀ a < (7 / 2 : ℝ) / (1 - q₀) := by
    rw [← hp₀_eq]
    exact DNeg_strictMonoOn hc₂ hq₀.1 ⟨ha_lo.le, ha_hi.trans hp₀_mem.2⟩ ⟨hp₀_mem.1.le, hp₀_mem.2⟩
      ha_hi
  have hDb_gt : (7 / 2 : ℝ) / (1 - q₀) < DNeg c₂ q₀ b := by
    rw [← hp₀_eq]
    exact DNeg_strictMonoOn hc₂ hq₀.1 ⟨hp₀_mem.1.le, hp₀_mem.2⟩
      ⟨(hp₀_mem.1.trans hb_lo).le, hb_hi⟩ hb_lo
  have hev_y : ∀ᶠ q in 𝓝 q₀, yZeroNeg c₂ q < a :=
    (continuousAt_yZeroNeg hq₀.1).eventually (gt_mem_nhds ha_lo)
  have hR_cont : ContinuousAt (fun q : ℝ ↦ (7 / 2 : ℝ) / (1 - q)) q₀ := by
    have h1q : 1 - q₀ ≠ 0 := by linarith [hq₀.2]
    fun_prop (disch := assumption)
  have hev_a : ∀ᶠ q in 𝓝 q₀, DNeg c₂ q a < (7 / 2 : ℝ) / (1 - q) :=
    ContinuousAt.eventually_lt (continuousAt_DNeg_q (ha_hi.trans hp₀_mem.2).ne hq₀.1)
      hR_cont hDa_lt
  have hev_b : ∀ᶠ q in 𝓝 q₀, (7 / 2 : ℝ) / (1 - q) < DNeg c₂ q b :=
    ContinuousAt.eventually_lt hR_cont (continuousAt_DNeg_q hb_hi.ne hq₀.1) hDb_gt
  have hev_ioo : ∀ᶠ q in 𝓝 q₀, q ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hq₀
  have hev_all := hev_ioo.and (hev_y.and (hev_a.and hev_b))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hev_all
  refine ⟨δ, hδ_pos, fun q _ hdist ↦ ?_⟩
  obtain ⟨hq_mem, hyq, haq, hbq⟩ := hδ (Metric.mem_ball.mpr hdist)
  obtain ⟨hpq_mem, hpq_eq⟩ := pStarNeg_spec hc₂ hq_mem.1 hq_mem.2
  have ha_mem : a ∈ Ico (yZeroNeg c₂ q) 1 := ⟨hyq.le, ha_hi.trans hp₀_mem.2⟩
  have hb_mem : b ∈ Ico (yZeroNeg c₂ q) 1 := ⟨(hyq.trans (ha_hi.trans hb_lo)).le, hb_hi⟩
  have hpq_mem' : pStarNeg c₂ q ∈ Ico (yZeroNeg c₂ q) 1 := ⟨hpq_mem.1.le, hpq_mem.2⟩
  have ha_lt_pq : a < pStarNeg c₂ q :=
    (DNeg_strictMonoOn hc₂ hq_mem.1).lt_iff_lt ha_mem hpq_mem' |>.mp (by rw [hpq_eq]; exact haq)
  have hpq_lt_b : pStarNeg c₂ q < b :=
    (DNeg_strictMonoOn hc₂ hq_mem.1).lt_iff_lt hpq_mem' hb_mem |>.mp (by rw [hpq_eq]; exact hbq)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma exists_ovlp_pStarNeg_root (c₂ q_lo q_hi : ℝ) (hc₂ : 0 < c₂) (hq_lo : 0 < q_lo)
    (hq_le : q_lo ≤ q_hi) (hq_hi : q_hi < 1)
    (hpos : pStarNeg c₂ q_lo < ovlpPFormula 1 ![1, q_lo, 0] ![1, c₂, 0] 0)
    (hneg : ovlpPFormula 1 ![1, q_hi, 0] ![1, c₂, 0] 0 < pStarNeg c₂ q_hi) :
    ∃ q ∈ Ioo q_lo q_hi, ovlpPFormula 1 ![1, q, 0] ![1, c₂, 0] 0 = pStarNeg c₂ q := by
  let p0 : Fin 3 → ℝ := ![1, 0, 0]
  let q0 : Fin 3 → ℝ := ![1, 1 / 2, 0]
  let c0 : Fin 3 → ℝ := ![1, c₂, 0]
  have hAdm0 : HasSflRdtAdmissibleParams 1 p0 q0 c0 :=
    ⟨rfl, rfl, antitone_vec3 le_rfl zero_le_one, rfl, rfl,
      antitone_vec3 (by norm_num) (by norm_num), rfl, rfl, fun k ↦ by fin_cases k; exact hc₂⟩
  have hov_cont : ContinuousOn (fun q : ℝ ↦ ovlpPFormula 1 ![1, q, 0] ![1, c₂, 0] 0)
      (Icc 0 1) := by
    have h1 := continuousOn_ovlpPFormula_update_q hAdm0 0
    have hupd : (fun q : ℝ ↦ Function.update q0 (0 : Fin 1).castSucc.succ q) =
        fun q ↦ ![1, q, 0] := by
      ext q i; fin_cases i <;> simp [q0]
    have hov_eq : (fun q ↦
        ovlpPFormula 1 (Function.update q0 (0 : Fin 1).castSucc.succ q) c0 0) =
        fun q ↦ ovlpPFormula 1 ![1, q, 0] ![1, c₂, 0] 0 := by
      ext q; rw [congrFun hupd q]
    rw [hov_eq] at h1
    exact h1
  let F : ℝ → ℝ := fun q ↦ ovlpPFormula 1 ![1, q, 0] ![1, c₂, 0] 0 - pStarNeg c₂ q
  have hsub_01 : Icc q_lo q_hi ⊆ Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc hq_lo.le hq_hi.le
  have hsub_01' : Icc q_lo q_hi ⊆ Ioo (0 : ℝ) 1 :=
    fun q hq ↦ ⟨lt_of_lt_of_le hq_lo hq.1, lt_of_le_of_lt hq.2 hq_hi⟩
  have hF_cont : ContinuousOn F (Icc q_lo q_hi) :=
    (hov_cont.mono hsub_01).sub ((continuousOn_pStarNeg hc₂).mono hsub_01')
  have h0_mem : (0 : ℝ) ∈ Icc (F q_hi) (F q_lo) :=
    ⟨by dsimp [F]; linarith, by dsimp [F]; linarith⟩
  obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc' hq_le hF_cont h0_mem
  have hne_lo : q ≠ q_lo := fun h ↦ by
    have : F q_lo = 0 := h ▸ hq_eq; dsimp [F] at this; linarith
  have hne_hi : q ≠ q_hi := fun h ↦ by
    have : F q_hi = 0 := h ▸ hq_eq; dsimp [F] at this; linarith
  refine ⟨q, ⟨lt_of_le_of_ne hq_mem.1 (Ne.symm hne_lo), lt_of_le_of_ne hq_mem.2 hne_hi⟩, ?_⟩
  dsimp only [F] at hq_eq; linarith

private lemma neg_stationary_of_pStarNeg {c₂ q : ℝ} (hc₂ : 0 < c₂) (hq0 : 0 < q) (hq1 : q < 1)
    (hovlp : ovlpPFormula 1 ![1, q, 0] ![1, c₂, 0] 0 = pStarNeg c₂ q) :
    let p : ℝ := pStarNeg c₂ q
    let pVec : Fin 3 → ℝ := ![1, p, 0]
    let qVec : Fin 3 → ℝ := ![1, q, 0]
    let cVec : Fin 3 → ℝ := ![1, c₂, 0]
    let γ : ℝ := (tNeg q p - c₂ * (1 - p)) / 2
    HasSflRdtAdmissibleParams 1 pVec qVec cVec ∧
      0 < p ∧ p < 1 ∧ 0 < γ ∧
      ParisiThetaAdmissible ((-1 : ℝ) * (2 * γ)) (sflRdtInnerB pVec) (sflRdtInnerExp cVec) ∧
      HasDerivAt (fun γ' ↦ barPsiRd (7 / 2) 1 pVec qVec cVec γ' (-1)) 0 γ ∧
      HasSflRdtStationarityPQ (fun p' q' c' ↦ barPsiRd (7 / 2) 1 p' q' c' γ (-1))
        pVec qVec cVec ∧
      barPsiRdPDeriv (7 / 2) pVec qVec cVec γ (-1) 0 = 0 ∧
      barPsiRdQDeriv pVec qVec cVec 0 = 0 := by
  intro p pVec qVec cVec γ
  obtain ⟨hp_mem, hD_eq⟩ := pStarNeg_spec hc₂ hq0 hq1
  have hyz := yZeroNeg_mem_Ioo hc₂ hq0
  have hp0 : 0 < p := lt_trans hyz.1 hp_mem.1
  have hp1 : p < 1 := hp_mem.2
  have ht_gt : c₂ * (1 - p) < tNeg q p := (yZeroNeg_lt_iff hc₂ hq0 hp0.le).mp hp_mem.1
  have ht_pos : 0 < tNeg q p := lt_of_le_of_lt (by positivity) ht_gt
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hAdm : HasSflRdtAdmissibleParams 1 pVec qVec cVec :=
    ⟨rfl, rfl, antitone_vec3 hp0.le hp1.le, rfl, rfl, antitone_vec3 hq0.le hq1.le, rfl, rfl,
      fun k ↦ by fin_cases k; exact hc₂⟩
  have hadm_th := (parisiThetaSeq_neg_of_neg (sflRdtInnerB pVec) (sflRdtInnerExp cVec)
    (by linarith : (-1 : ℝ) * (2 * γ) < 0)
    (fun i ↦ (ProbabilityTheory.sflRdtInnerExp_pos hAdm i).le)).1
  have ht_sq : tNeg q p ^ 2 = (7 / 2 : ℝ) * p / q := Real.sq_sqrt (by positivity)
  have hth_eq : thetaSeq ((-1 : ℝ) * (2 * γ)) pVec cVec 1 = -tNeg q p := by
    rw [thetaSeq_one]; dsimp only [pVec, cVec, γ]; simp; ring
  have hp_deriv : barPsiRdPDeriv (7 / 2) pVec qVec cVec γ (-1) 0 = 0 := by
    have hfilt : (Finset.univ.filter (fun m : Fin 1 ↦ (0 : Fin 1) < m)) = ∅ := by
      ext m; simp [Fin.eq_zero m]
    rw [barPsiRdPDeriv_def, hfilt, Finset.sum_empty, add_zero,
      show (Fin.last 1 : Fin 2) = 1 from rfl, hth_eq, neg_sq, ht_sq]
    have hpVec1 : pVec (Fin.castSucc 1) = p := rfl
    have hqVec1 : qVec (0 : Fin 1).castSucc.succ = q := rfl
    have hc1 : cVec (0 : Fin 1).castSucc.succ = c₂ := rfl
    have hc2 : cVec (0 : Fin 1).succ.succ = 0 := rfl
    rw [hpVec1, hqVec1, hc1, hc2]
    field_simp [hq0.ne', hp0.ne']
    ring
  have hq_deriv : barPsiRdQDeriv pVec qVec cVec 0 = 0 := by
    rw [barPsiRdQDeriv_def]
    change ((c₂ - 0) / 2) * (ovlpPFormula 1 ![1, q, 0] ![1, c₂, 0] 0 - p) = 0
    rw [hovlp, sub_self, mul_zero]
  have hstat : HasSflRdtStationarityPQ (fun p' q' c' ↦ barPsiRd (7 / 2) 1 p' q' c' γ (-1))
      pVec qVec cVec := by
    intro k
    rw [Fin.eq_zero k]
    have hdp := hasDerivWithinAt_barPsiRd_p (7 / 2) hAdm γ (-1) 0
      (fun m ↦ (thetaSeq_neg_lt_zero hγ_pos hAdm m).ne)
    have hdq := hasDerivWithinAt_barPsiRd_q (7 / 2) hAdm γ (-1) 0
    rw [hp_deriv] at hdp
    rw [hq_deriv] at hdq
    exact ⟨hdp, hdq⟩
  have hderiv : HasDerivAt (fun γ' ↦ barPsiRd (7 / 2) 1 pVec qVec cVec γ' (-1)) 0 γ := by
    let a : ℝ := c₂ * (1 - p)
    have ha_nn : 0 ≤ a := mul_nonneg hc₂.le (sub_nonneg.mpr hp1.le)
    let C₀ : ℝ := (1 / 2 : ℝ) * (1 - p * q) * c₂ - phiBin 1 qVec cVec
    have hev : (fun γ' ↦ barPsiRd (7 / 2) 1 pVec qVec cVec γ' (-1)) =ᶠ[𝓝 γ]
        fun γ' ↦ C₀ + γ' - (7 / 2 : ℝ) * (-(2 * c₂)⁻¹ * Real.log ((2 * γ' + a) / (2 * γ')) -
          p / (2 * (2 * γ' + a))) := by
      filter_upwards [Ioi_mem_nhds hγ_pos] with γ' hγ'
      have hγ'_pos : 0 < γ' := mem_Ioi.mp hγ'
      have hsum_pos : 0 < 2 * γ' + a := by linarith
      rw [(barPsiRd_neg_r2_full_eq (7 / 2) hp0.le hp1.le).1]
      have hr : (-2 * γ' - c₂ * (1 - p)) / (-2 * γ') = (2 * γ' + a) / (2 * γ') := by
        dsimp only [a]; field_simp [hγ'_pos.ne']; ring
      have hd : p / (2 * (-2 * γ' - c₂ * (1 - p))) = -(p / (2 * (2 * γ' + a))) := by
        rw [show 2 * (-2 * γ' - c₂ * (1 - p)) = -(2 * (2 * γ' + a)) by dsimp only [a]; ring,
          div_neg]
      rw [hr, hd]
      dsimp only [C₀, qVec, cVec]
      ring
    have h2γ_pos : 0 < 2 * γ := by positivity
    have h2γa_eq : 2 * γ + a = tNeg q p := by dsimp only [γ, a]; ring
    have h2γa_pos : 0 < 2 * γ + a := by rw [h2γa_eq]; exact ht_pos
    have hlin2 : HasDerivAt (fun γ' : ℝ ↦ 2 * γ') 2 γ := by
      simpa using (hasDerivAt_id γ).const_mul (2 : ℝ)
    have hlin2a : HasDerivAt (fun γ' : ℝ ↦ 2 * γ' + a) 2 γ := hlin2.add_const a
    have hrat : HasDerivAt (fun γ' : ℝ ↦ (2 * γ' + a) / (2 * γ'))
        (-(2 * a) / (2 * γ) ^ 2) γ := by
      refine (hlin2a.div hlin2 h2γ_pos.ne').congr_deriv ?_
      ring
    have hlog : HasDerivAt (fun γ' : ℝ ↦ Real.log ((2 * γ' + a) / (2 * γ')))
        (-(2 * a) / (2 * γ * (2 * γ + a))) γ := by
      refine (hrat.log (div_pos h2γa_pos h2γ_pos).ne').congr_deriv ?_
      field_simp [h2γ_pos.ne', h2γa_pos.ne']
    have hinv : HasDerivAt (fun γ' : ℝ ↦ p / (2 * (2 * γ' + a)))
        (-(p / (2 * γ + a) ^ 2)) γ := by
      refine ((hasDerivAt_const γ p).div (hlin2a.const_mul 2)
        (by positivity : 2 * (2 * γ + a) ≠ 0)).congr_deriv ?_
      ring
    have hfull := ((hasDerivAt_const γ C₀).add (hasDerivAt_id γ)).sub
      (((hlog.const_mul (-(2 * c₂)⁻¹)).sub hinv).const_mul (7 / 2 : ℝ))
    refine (hfull.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [h2γa_eq]
    have h2γ_eq : 2 * γ = tNeg q p - c₂ * (1 - p) := by dsimp only [γ]; ring
    have h1mp_ne : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
    have h1mq_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    have hD_prod :
        tNeg q p * (tNeg q p - c₂ * (1 - p)) = (7 / 2 : ℝ) * (1 - p) / (1 - q) := by
      have hD' : tNeg q p * (tNeg q p / (1 - p) - c₂) = (7 / 2 : ℝ) / (1 - q) := hD_eq
      calc tNeg q p * (tNeg q p - c₂ * (1 - p))
          = (tNeg q p * (tNeg q p / (1 - p) - c₂)) * (1 - p) := by
            field_simp [h1mp_ne]
        _ = ((7 / 2 : ℝ) / (1 - q)) * (1 - p) := by rw [hD']
        _ = (7 / 2 : ℝ) * (1 - p) / (1 - q) := by ring
    have halg1 : (7 / 2 : ℝ) * p / tNeg q p ^ 2 = q := by
      rw [ht_sq]; field_simp [hq0.ne', hp0.ne']
    have halg2 : (7 / 2 : ℝ) * a / (2 * c₂ * γ * tNeg q p) = 1 - q := by
      calc (7 / 2 : ℝ) * a / (2 * c₂ * γ * tNeg q p)
          = (7 / 2 : ℝ) * (1 - p) / (tNeg q p * (2 * γ)) := by
            dsimp only [a]; field_simp [hc₂.ne', h2γ_pos.ne', ht_pos.ne']
        _ = (7 / 2 : ℝ) * (1 - p) / (tNeg q p * (tNeg q p - c₂ * (1 - p))) := by rw [h2γ_eq]
        _ = 1 - q := by rw [hD_prod]; field_simp [h1mp_ne, h1mq_ne]
    calc 0 + 1 - (7 / 2 : ℝ) *
          (-(2 * c₂)⁻¹ * (-(2 * a) / (2 * γ * tNeg q p)) - -(p / tNeg q p ^ 2))
        = 1 - (7 / 2 : ℝ) * a / (2 * c₂ * γ * tNeg q p) - (7 / 2 : ℝ) * p / tNeg q p ^ 2 := by
          field_simp [hc₂.ne', hγ_pos.ne', ht_pos.ne']; ring
      _ = 1 - (1 - q) - q := by rw [halg2, halg1]
      _ = 0 := by ring
  exact ⟨hAdm, hp0, hp1, hγ_pos, hadm_th, hderiv, hstat, hp_deriv, hq_deriv⟩

/-- **Unconditional 2-point `d = 1` (`r = 2`) non-vacuity witness for `neg_thm_prac2`**:
at `d = 1`, `α = 7/2`, `s = -1`, on `C = {![1, 4, 0], ![1, (10 : ℝ) ^ 10, 0]}`, there exist
interior stationary `(pHat, qHat, γSq)` parameters (`0 < pHat c 1 < 1`, `0 < qHat c 1 < 1`)
satisfying every hypothesis of `neg_thm_prac2`, separated by `qHat ![1, 4, 0] 1 < 1 - 10⁻⁸ <
qHat ![1, (10 : ℝ) ^ 10, 0] 1`, together with `sSup = -sInf`. -/
theorem neg_thm_prac2_multipoint_nonvacuity :
    let C : Set (Fin 3 → ℝ) := {![1, 4, 0], ![1, (10 : ℝ) ^ 10, 0]}
    ∃ (pHat qHat : (Fin 3 → ℝ) → Fin 3 → ℝ) (γSq : (Fin 3 → ℝ) → ℝ),
      C.Nonempty ∧
      BddAbove ((fun c ↦ barPsiRd (7 / 2) 1 (pHat c) (qHat c) c (γSq c) (-1)) '' C) ∧
      (∀ c ∈ C,
        HasSflRdtAdmissibleParams 1 (pHat c) (qHat c) c ∧
        0 < pHat c 1 ∧ pHat c 1 < 1 ∧
        0 < qHat c 1 ∧ qHat c 1 < 1 ∧
        0 < γSq c ∧
        ParisiThetaAdmissible ((-1 : ℝ) * (2 * γSq c))
          (sflRdtInnerB (pHat c)) (sflRdtInnerExp c) ∧
        HasDerivAt (fun γ ↦ barPsiRd (7 / 2) 1 (pHat c) (qHat c) c γ (-1)) 0 (γSq c) ∧
        HasSflRdtStationarityPQ
          (fun p q c' ↦ barPsiRd (7 / 2) 1 p q c' (γSq c) (-1)) (pHat c) (qHat c) c ∧
        barPsiRdPDeriv (7 / 2) (pHat c) (qHat c) c (γSq c) (-1) 0 = 0 ∧
        barPsiRdQDeriv (pHat c) (qHat c) c 0 = 0) ∧
      qHat ![1, 4, 0] 1 < 1 - 1 / (10 : ℝ) ^ 8 ∧
      1 - 1 / (10 : ℝ) ^ 8 < qHat ![1, (10 : ℝ) ^ 10, 0] 1 ∧
      sSup ((fun c ↦ barPsiRd (7 / 2) 1 (pHat c) (qHat c) c (γSq c) (-1)) '' C) =
        -sInf ((fun c ↦ -barPsiRd (7 / 2) 1 (pHat c) (qHat c) c (-γSq c) 1) '' C) := by
  classical
  intro C
  -- Case 1: `c₂ = 4` on `[3/10, 1 - 10⁻⁸]`
  let q_hi1 : ℝ := 1 - 1 / (10 : ℝ) ^ 8
  have hlo1_ov : (0.634 : ℝ) < ovlpPFormula 1 ![1, 3 / 10, 0] ![1, 4, 0] 0 := by
    have hle := (one_sub_ovlpPFormula_r2_le (q₂ := (3 / 10 : ℝ)) (c₂ := 4)
      (by norm_num) (by norm_num)).2
    have hsqrt : (0.547 : ℝ) < √(3 / 10 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hdiv : 4 / (5 * 4 * √(3 / 10 : ℝ)) < (0.366 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hlo1_p : pStarNeg 4 (3 / 10) < (3 / 5 : ℝ) := by
    have ht_gt : (2.64 : ℝ) < tNeg (3 / 10) (3 / 5) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hD_gt : (7 / 2 : ℝ) / (1 - (3 / 10 : ℝ)) < DNeg 4 (3 / 10) (3 / 5) := by
      have h1 : (2.6 : ℝ) < tNeg (3 / 10) (3 / 5) / (1 - (3 / 5 : ℝ)) - 4 := by
        rw [show tNeg (3 / 10) (3 / 5) / (1 - (3 / 5 : ℝ)) =
            (5 / 2 : ℝ) * tNeg (3 / 10) (3 / 5) by ring]
        linarith
      have h2 : (6.864 : ℝ) < tNeg (3 / 10) (3 / 5) *
          (tNeg (3 / 10) (3 / 5) / (1 - (3 / 5 : ℝ)) - 4) := by nlinarith
      dsimp only [DNeg]; linarith
    exact pStarNeg_lt_of_gt 4 (3 / 10) (3 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) hD_gt
  have hhi1_ov : ovlpPFormula 1 ![1, q_hi1, 0] ![1, 4, 0] 0 ≤ 1 - 1 / (10 : ℝ) ^ 7 := by
    have hge := (one_sub_ovlpPFormula_r2_ge (q₂ := q_hi1) (c₂ := 4)
      (by norm_num [q_hi1]) (by norm_num [q_hi1]) (by norm_num)).2
    have h1mq : √(1 - q_hi1) = 1 / (10 : ℝ) ^ 4 := by
      rw [show 1 - q_hi1 = (1 / (10 : ℝ) ^ 4) ^ 2 by dsimp only [q_hi1]; norm_num,
        Real.sqrt_sq (by norm_num)]
    have hq_lt1 : √q_hi1 < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num [q_hi1])
    have hmin_ge : 1 / (10 : ℝ) ^ 4 ≤ min 1 (√(1 - q_hi1) / √q_hi1) := by
      refine le_min (by norm_num) ?_
      rw [h1mq, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num [q_hi1]))]
      exact mul_le_of_le_one_right (by positivity) hq_lt1.le
    have hbound := hge (by rw [h1mq]; norm_num)
    linarith
  have hhi1_p : 1 - 1 / (10 : ℝ) ^ 7 < pStarNeg 4 q_hi1 := by
    let u : ℝ := 1 - 1 / (10 : ℝ) ^ 7
    have huq : (7 / 2 : ℝ) * u / q_hi1 < (2 : ℝ) ^ 2 := by dsimp only [u, q_hi1]; norm_num
    have huq_lo : (1.7 : ℝ) ^ 2 < (7 / 2 : ℝ) * u / q_hi1 := by dsimp only [u, q_hi1]; norm_num
    have ht_lt : tNeg q_hi1 u < 2 := (Real.sqrt_lt' (by norm_num)).mpr huq
    have ht_gt : (1.7 : ℝ) < tNeg q_hi1 u := Real.lt_sqrt_of_sq_lt huq_lo
    have ht_nn : 0 ≤ tNeg q_hi1 u := Real.sqrt_nonneg _
    have hD_lt : DNeg 4 q_hi1 u < (7 / 2 : ℝ) / (1 - q_hi1) := by
      have hsub_lt : tNeg q_hi1 u / (1 - u) - 4 < 2 / (1 / (10 : ℝ) ^ 7) := by
        rw [show 1 - u = 1 / (10 : ℝ) ^ 7 by dsimp only [u]; ring]
        linarith [div_lt_div_of_pos_right ht_lt (by positivity : (0 : ℝ) < 1 / (10 : ℝ) ^ 7)]
      have hmul : DNeg 4 q_hi1 u < 2 * (2 / (1 / (10 : ℝ) ^ 7)) := by
        dsimp only [DNeg]
        rcases le_or_gt (tNeg q_hi1 u / (1 - u) - 4) 0 with hle | hpos
        · exact (mul_nonpos_of_nonneg_of_nonpos ht_nn hle).trans_lt (by norm_num)
        · exact mul_lt_mul' ht_lt.le hsub_lt hpos.le (by norm_num)
      have hnum : (2 : ℝ) * (2 / (1 / (10 : ℝ) ^ 7)) < (7 / 2 : ℝ) / (1 - q_hi1) := by
        dsimp only [q_hi1]; norm_num
      exact hmul.trans hnum
    exact lt_pStarNeg_of_lt 4 q_hi1 u (by norm_num) (by norm_num [q_hi1]) (by norm_num [q_hi1])
      (by dsimp only [u]; norm_num) (by dsimp only [u]; norm_num)
      (by dsimp only [u]; exact lt_trans (by norm_num) ht_gt) hD_lt
  obtain ⟨q₁, hq₁_mem, hq₁_eq⟩ := exists_ovlp_pStarNeg_root 4 (3 / 10) q_hi1
    (by norm_num) (by norm_num) (by norm_num [q_hi1]) (by norm_num [q_hi1])
    (hlo1_p.trans (lt_trans (by norm_num) hlo1_ov)) (hhi1_ov.trans_lt hhi1_p)
  have hq₁_01 : 0 < q₁ ∧ q₁ < 1 :=
    ⟨lt_trans (by norm_num) hq₁_mem.1, hq₁_mem.2.trans (by dsimp only [q_hi1]; norm_num)⟩
  -- Case 2: `c₂ = 10^10` on `[1 - 10⁻⁸, 1 - 10⁻²²]`
  let c₂_hi : ℝ := (10 : ℝ) ^ 10
  let q_hi2 : ℝ := 1 - 1 / (10 : ℝ) ^ 22
  have hlo2_ov : 1 - 1 / (10 : ℝ) ^ 10 < ovlpPFormula 1 ![1, q_hi1, 0] ![1, c₂_hi, 0] 0 := by
    have hle := (one_sub_ovlpPFormula_r2_le (q₂ := q_hi1) (c₂ := c₂_hi)
      (by norm_num [q_hi1]) (by positivity)).2
    have hsqrt : (9 / 10 : ℝ) < √q_hi1 := Real.lt_sqrt_of_sq_lt (by norm_num [q_hi1])
    have hdiv : 4 / (5 * c₂_hi * √q_hi1) < 1 / (10 : ℝ) ^ 10 := by
      rw [div_lt_iff₀ (by positivity)]
      dsimp only [c₂_hi]; nlinarith
    linarith
  have hlo2_p : pStarNeg c₂_hi q_hi1 < 1 - 3 / (2 * (10 : ℝ) ^ 10) := by
    let u : ℝ := 1 - 3 / (2 * (10 : ℝ) ^ 10)
    have huq : (1.87 : ℝ) ^ 2 < (7 / 2 : ℝ) * u / q_hi1 := by dsimp only [u, q_hi1]; norm_num
    have ht_gt : (1.87 : ℝ) < tNeg q_hi1 u := Real.lt_sqrt_of_sq_lt huq
    have hc_eq : c₂_hi * (1 - u) = 3 / 2 := by dsimp only [c₂_hi, u]; ring
    have hD_gt : (7 / 2 : ℝ) / (1 - q_hi1) < DNeg c₂_hi q_hi1 u := by
      have hsub_gt : 0.24 * (10 : ℝ) ^ 10 < tNeg q_hi1 u / (1 - u) - c₂_hi := by
        rw [show 1 - u = 3 / (2 * (10 : ℝ) ^ 10) by dsimp only [u]; ring]
        dsimp only [c₂_hi]
        linarith
      have hmul : 1.87 * (0.24 * (10 : ℝ) ^ 10) < DNeg c₂_hi q_hi1 u := by
        dsimp only [DNeg]
        exact mul_lt_mul' ht_gt.le hsub_gt (by positivity) (lt_trans (by norm_num) ht_gt)
      have hnum : (7 / 2 : ℝ) / (1 - q_hi1) < 1.87 * (0.24 * (10 : ℝ) ^ 10) := by
        dsimp only [q_hi1]; norm_num
      exact hnum.trans hmul
    exact pStarNeg_lt_of_gt c₂_hi q_hi1 u
      (by positivity) (by norm_num [q_hi1]) (by norm_num [q_hi1])
      (by dsimp only [u]; norm_num) (by dsimp only [u]; norm_num)
      (lt_trans (by rw [hc_eq]; norm_num) ht_gt) hD_gt
  have hhi2_ov : ovlpPFormula 1 ![1, q_hi2, 0] ![1, c₂_hi, 0] 0 ≤ 1 - 1 / (10 : ℝ) ^ 14 := by
    have hge := (one_sub_ovlpPFormula_r2_ge (q₂ := q_hi2) (c₂ := c₂_hi)
      (by norm_num [q_hi2]) (by norm_num [q_hi2]) (by positivity)).2
    have h1mq : √(1 - q_hi2) = 1 / (10 : ℝ) ^ 11 := by
      rw [show 1 - q_hi2 = (1 / (10 : ℝ) ^ 11) ^ 2 by dsimp only [q_hi2]; norm_num,
        Real.sqrt_sq (by norm_num)]
    have hq_lt1 : √q_hi2 < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num [q_hi2])
    have hmin_ge : 1 / (10 : ℝ) ^ 11 ≤ min 1 (√(1 - q_hi2) / √q_hi2) := by
      refine le_min (by norm_num) ?_
      rw [h1mq, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num [q_hi2]))]
      exact mul_le_of_le_one_right (by positivity) hq_lt1.le
    have hbound := hge (by rw [h1mq]; dsimp only [c₂_hi]; norm_num)
    linarith
  have hhi2_p : 1 - 1 / (10 : ℝ) ^ 14 < pStarNeg c₂_hi q_hi2 := by
    let u : ℝ := 1 - 1 / (10 : ℝ) ^ 14
    have huq : (7 / 2 : ℝ) * u / q_hi2 < (1.9 : ℝ) ^ 2 := by dsimp only [u, q_hi2]; norm_num
    have huq_lo : (1.7 : ℝ) ^ 2 < (7 / 2 : ℝ) * u / q_hi2 := by dsimp only [u, q_hi2]; norm_num
    have ht_lt : tNeg q_hi2 u < 1.9 := (Real.sqrt_lt' (by norm_num)).mpr huq
    have ht_gt : (1.7 : ℝ) < tNeg q_hi2 u := Real.lt_sqrt_of_sq_lt huq_lo
    have ht_nn : 0 ≤ tNeg q_hi2 u := Real.sqrt_nonneg _
    have hD_lt : DNeg c₂_hi q_hi2 u < (7 / 2 : ℝ) / (1 - q_hi2) := by
      have hsub_lt : tNeg q_hi2 u / (1 - u) - c₂_hi < 1.9 * (10 : ℝ) ^ 14 := by
        rw [show 1 - u = 1 / (10 : ℝ) ^ 14 by dsimp only [u]; ring]
        dsimp only [c₂_hi]
        linarith [div_lt_div_of_pos_right ht_lt (by positivity : (0 : ℝ) < 1 / (10 : ℝ) ^ 14)]
      have hmul : DNeg c₂_hi q_hi2 u < 1.9 * (1.9 * (10 : ℝ) ^ 14) := by
        dsimp only [DNeg]
        rcases le_or_gt (tNeg q_hi2 u / (1 - u) - c₂_hi) 0 with hle | hpos
        · exact (mul_nonpos_of_nonneg_of_nonpos ht_nn hle).trans_lt (by positivity)
        · exact mul_lt_mul' ht_lt.le hsub_lt hpos.le (by norm_num)
      have hnum : 1.9 * (1.9 * (10 : ℝ) ^ 14) < (7 / 2 : ℝ) / (1 - q_hi2) := by
        dsimp only [q_hi2]; norm_num
      exact hmul.trans hnum
    exact lt_pStarNeg_of_lt c₂_hi q_hi2 u
      (by positivity) (by norm_num [q_hi2]) (by norm_num [q_hi2])
      (by dsimp only [u]; norm_num) (by dsimp only [u]; norm_num)
      (lt_trans (by dsimp only [u, c₂_hi]; norm_num) ht_gt) hD_lt
  obtain ⟨q₂, hq₂_mem, hq₂_eq⟩ := exists_ovlp_pStarNeg_root c₂_hi q_hi1 q_hi2
    (by positivity) (by norm_num [q_hi1]) (by norm_num [q_hi1, q_hi2]) (by norm_num [q_hi2])
    (hlo2_p.trans (lt_trans (by norm_num) hlo2_ov)) (hhi2_ov.trans_lt hhi2_p)
  have hq₂_01 : 0 < q₂ ∧ q₂ < 1 :=
    ⟨lt_trans (by dsimp only [q_hi1]; norm_num) hq₂_mem.1,
      hq₂_mem.2.trans (by dsimp only [q_hi2]; norm_num)⟩
  let p₁ := pStarNeg 4 q₁
  let p₂ := pStarNeg c₂_hi q₂
  let γ₁ := (tNeg q₁ p₁ - 4 * (1 - p₁)) / 2
  let γ₂ := (tNeg q₂ p₂ - c₂_hi * (1 - p₂)) / 2
  let pHat : (Fin 3 → ℝ) → Fin 3 → ℝ := fun c ↦
    if c = ![1, 4, 0] then ![1, p₁, 0] else ![1, p₂, 0]
  let qHat : (Fin 3 → ℝ) → Fin 3 → ℝ := fun c ↦
    if c = ![1, 4, 0] then ![1, q₁, 0] else ![1, q₂, 0]
  let γSq : (Fin 3 → ℝ) → ℝ := fun c ↦
    if c = ![1, 4, 0] then γ₁ else γ₂
  have hne : (![1, 4, 0] : Fin 3 → ℝ) ≠ ![1, (10 : ℝ) ^ 10, 0] := fun h ↦ by
    have h1 := congrFun h 1
    norm_num at h1
  have hC_ne : C.Nonempty := ⟨![1, 4, 0], Set.mem_insert _ _⟩
  have hBdd : BddAbove ((fun c ↦ barPsiRd (7 / 2) 1 (pHat c) (qHat c) c (γSq c) (-1)) '' C) :=
    (((Set.finite_singleton _).insert _).image _).bddAbove
  refine ⟨pHat, qHat, γSq, hC_ne, hBdd, fun c hc ↦ ?_, ?_, ?_, ?_⟩
  · rcases Set.mem_insert_iff.mp hc with rfl | hc'
    · have hs1 := neg_stationary_of_pStarNeg (by norm_num : (0 : ℝ) < 4) hq₁_01.1 hq₁_01.2 hq₁_eq
      simp only [pHat, qHat, γSq, ↓reduceIte]
      exact ⟨hs1.1, hs1.2.1, hs1.2.2.1, hq₁_01.1, hq₁_01.2, hs1.2.2.2.1, hs1.2.2.2.2.1,
        hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2⟩
    · rw [Set.mem_singleton_iff.mp hc']
      have hs2 := neg_stationary_of_pStarNeg (by positivity : 0 < c₂_hi) hq₂_01.1 hq₂_01.2 hq₂_eq
      simp only [pHat, qHat, γSq, hne.symm, ↓reduceIte]
      exact ⟨hs2.1, hs2.2.1, hs2.2.2.1, hq₂_01.1, hq₂_01.2, hs2.2.2.2.1, hs2.2.2.2.2.1,
        hs2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2⟩
  · simp only [qHat, ↓reduceIte]; exact hq₁_mem.2
  · simp only [qHat, hne.symm, ↓reduceIte]; exact hq₂_mem.1
  · rw [show (fun c ↦ -barPsiRd (7 / 2) 1 (pHat c) (qHat c) c (-γSq c) 1) =
        fun c ↦ -(barPsiRd (7 / 2) 1 (pHat c) (qHat c) c (γSq c) (-1)) from
      funext fun c ↦ by rw [barPsiRd_sign_reflection]]
    exact csSup_image_eq_neg_csInf_neg C hC_ne _ hBdd

/-! ### 4. Source discrepancy counterexamples (Errata #3–#5) -/

private lemma phiBin_r1_zero_le {c₂ : ℝ} (hc₂ : 0 < c₂) :
    phiBin 1 ![1, 0, 0] ![1, c₂, 0] ≤ Real.log 2 / c₂ + c₂ / 2 := by
  rw [phiBin_r1_eq]
  simp only [Real.sqrt_zero, zero_mul, sub_zero, Real.sqrt_one, zero_add,
    integral_const, probReal_univ, one_smul,
    ProbabilityTheory.parisiLogMoment_gaussianReal_abs hc₂.ne' 1, one_pow, abs_one, mul_one]
  have hcdf_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero c₂
  have hlog_le := Real.log_le_log (by positivity : 0 < 2 * cdf (gaussianReal 0 1) c₂)
    (by linarith [ProbabilityTheory.cdf_le_one (μ := gaussianReal 0 1) c₂] :
      2 * cdf (gaussianReal 0 1) c₂ ≤ 2)
  linarith [mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hc₂.le),
    show c₂⁻¹ * Real.log 2 = Real.log 2 / c₂ by ring]

private lemma barPsiRd_neg_r1_gamma3_pos {c₂ : ℝ} (hc₂_lo : 1 ≤ c₂) :
    0 < barPsiRd 1 1 ![1, 0, 0] ![1, 0, 0] ![1, c₂, 0] 3 (-1) := by
  have hc₂ : 0 < c₂ := by linarith
  rw [barPsiRd_neg_r1_eq 1 (by norm_num : (0 : ℝ) < 3) hc₂]
  have hbin := phiBin_r1_zero_le hc₂
  have hlog2 : Real.log 2 / c₂ < 1 :=
    (div_lt_one hc₂).mpr (lt_of_lt_of_le (lt_trans Real.log_two_lt_d9 (by norm_num)) hc₂_lo)
  have hlog_sph : 0 ≤ (2 * c₂)⁻¹ * Real.log ((2 * 3 + c₂) / (2 * 3)) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith))
  linarith

/-- **Erratum #3 (`eq:negprac24`, `eq:negprac26`, `eq:negprac29`, `eq:negthmprac2eq1`)**:
`barψ_{rd}(p, q, c, γSq, 1, 1, -1) = +barψ_{rd}(p, q, c, -γSq, 1, 1, 1)` (not `-`), witnessed at
`d = 0, α = 1, γSq = 1`. -/
theorem erratum_eq_negprac24_counterexample :
    HasSflRdtAdmissibleParams 0 ![1, 0] ![1, 0] ![1, 0] ∧
      0 < barPsiRd 1 0 ![1, 0] ![1, 0] ![1, 0] 1 (-1) ∧
      -barPsiRd 1 0 ![1, 0] ![1, 0] ![1, 0] (-1) 1 < 0 ∧
      barPsiRd 1 0 ![1, 0] ![1, 0] ![1, 0] 1 (-1) ≠
        -barPsiRd 1 0 ![1, 0] ![1, 0] ![1, 0] (-1) 1 := by
  obtain ⟨_, _⟩ := sqrt_two_div_pi_bounds
  have hval : barPsiRd 1 0 ![1, 0] ![1, 0] ![1, 0] 1 (-1) = -√(2 / π) + 5 / 4 := by
    rw [barPsiRd_neg_d_zero_eq]; ring
  have hpos : 0 < barPsiRd 1 0 ![1, 0] ![1, 0] ![1, 0] 1 (-1) := by linarith
  have hrefl := barPsiRd_sign_reflection 1 0 ![1, 0] ![1, 0] ![1, 0] 1
  have hneg : -barPsiRd 1 0 ![1, 0] ![1, 0] ![1, 0] (-1) 1 < 0 := by linarith
  exact ⟨ProbabilityTheory.isSflRdtParams_zero, hpos, hneg, ne_of_gt (lt_trans hneg hpos)⟩

/-- Genuine `r = 2` (`d = 1`) witness for Erratum #3 (`eq:negprac24` specifically). -/
theorem erratum_eq_negprac24_r2_counterexample :
    HasSflRdtAdmissibleParams 1 ![1, 0, 0] ![1, 0, 0] ![1, 1, 0] ∧
      barPsiRd 1 1 ![1, 0, 0] ![1, 0, 0] ![1, 1, 0] 3 (-1) ≠
        -barPsiRd 1 1 ![1, 0, 0] ![1, 0, 0] ![1, 1, 0] (-3) 1 :=
  ⟨⟨rfl, rfl, antitone_vec3 le_rfl zero_le_one, rfl, rfl, antitone_vec3 le_rfl zero_le_one,
      rfl, rfl, fun k ↦ by fin_cases k; norm_num⟩,
    by linarith [barPsiRd_neg_r1_gamma3_pos (c₂ := 1) le_rfl,
      barPsiRd_sign_reflection 1 1 ![1, 0, 0] ![1, 0, 0] ![1, 1, 0] 3]⟩

/-- **Erratum #4 (`eq:negthmprac2eq2`)**: at `d = 1, α = 1, γSq = 1, p = ![1, 1/2, 0]`,
`q = ![1, 0, 0]`, `c = ![1, 1, 0]`, `d/dp₂ barψ_{rd}(..., 1, -1) = 1 / 25` equals
`+d/dp₂ barψ_{rd}(..., -1, 1)` (not `-1 / 25`) and differs from
`d/dp₂ barψ_{rd}(..., 1, 1) = 1 / 9`. -/
theorem erratum_eq_negthmprac2eq2_counterexample :
    let p : Fin 3 → ℝ := ![1, 1 / 2, 0]
    let q : Fin 3 → ℝ := ![1, 0, 0]
    let c : Fin 3 → ℝ := ![1, 1, 0]
    HasSflRdtAdmissibleParams 1 p q c ∧
      HasDerivAt (fun t ↦ barPsiRd 1 1 (Function.update p 1 t) q c 1 (-1)) (1 / 25) (1 / 2) ∧
      HasDerivAt (fun t ↦ barPsiRd 1 1 (Function.update p 1 t) q c (-1) 1) (1 / 25) (1 / 2) ∧
      HasDerivAt (fun t ↦ barPsiRd 1 1 (Function.update p 1 t) q c 1 1) (1 / 9) (1 / 2) ∧
      barPsiRdPDeriv 1 p q c 1 (-1) 0 = 1 / 25 ∧
      -barPsiRdPDeriv 1 p q c (-1) 1 0 = -(1 / 25) ∧
      barPsiRdPDeriv 1 p q c 1 1 0 = 1 / 9 ∧
      barPsiRdPDeriv 1 p q c 1 (-1) 0 ≠ -barPsiRdPDeriv 1 p q c (-1) 1 0 ∧
      barPsiRdPDeriv 1 p q c 1 (-1) 0 ≠ barPsiRdPDeriv 1 p q c 1 1 0 := by
  intro p q c
  have hAdm : HasSflRdtAdmissibleParams 1 p q c :=
    ⟨rfl, rfl, antitone_vec3 (by norm_num) (by norm_num), rfl, rfl,
      antitone_vec3 le_rfl zero_le_one, rfl, rfl, fun k ↦ by fin_cases k; norm_num [c]⟩
  have hth_neg : ∀ k : Fin 2, thetaSeq ((-1 : ℝ) * (2 * 1)) p c k ≠ 0 :=
    fun k ↦ (thetaSeq_neg_lt_zero (by norm_num : (0 : ℝ) < 1) hAdm k).ne
  have hth2_val : thetaSeq ((1 : ℝ) * (2 * 1)) p c 1 = 3 / 2 := by
    rw [thetaSeq_one]; norm_num [p, c]
  have hth_pos : ∀ k : Fin 2, thetaSeq ((1 : ℝ) * (2 * 1)) p c k ≠ 0 :=
    Fin.cases (by rw [thetaSeq_zero]; norm_num) fun j ↦ by
      rw [Fin.fin_one_eq_zero j]; change thetaSeq ((1 : ℝ) * (2 * 1)) p c 1 ≠ 0
      rw [hth2_val]; norm_num
  have hth_m2_val : thetaSeq ((-1 : ℝ) * (2 * 1)) p c (Fin.last 1) = -5 / 2 := by
    change thetaSeq ((-1 : ℝ) * (2 * 1)) p c 1 = -5 / 2; rw [thetaSeq_one]; norm_num [p, c]
  have hfilt : (Finset.univ.filter (fun m : Fin 1 ↦ (0 : Fin 1) < m)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro m _ hlt; fin_cases m; exact lt_irrefl 0 hlt
  have hv1 : barPsiRdPDeriv 1 p q c 1 (-1) 0 = 1 / 25 := by
    rw [barPsiRdPDeriv_def, hfilt, Finset.sum_empty, hth_m2_val]; norm_num [p, q, c]
  have hv2 : -barPsiRdPDeriv 1 p q c (-1) 1 0 = -(1 / 25) := by
    rw [← barPsiRdPDeriv_neg_eq_pos_negGamma, hv1]
  have hv3 : barPsiRdPDeriv 1 p q c 1 1 0 = 1 / 9 := by
    rw [barPsiRdPDeriv_def, hfilt, Finset.sum_empty, show (Fin.last 1 : Fin 2) = 1 from rfl,
      hth2_val]; norm_num [p, q, c]
  have hd1 := hasDerivAt_barPsiRd_p 1 hAdm 1 (-1) 0 (by norm_num [p]) (by norm_num [p]) hth_neg
  have hd2 := hasDerivAt_barPsiRd_p 1 hAdm (-1) 1 0 (by norm_num [p]) (by norm_num [p])
    fun k ↦ by simpa [show (1 : ℝ) * (2 * (-1)) = (-1 : ℝ) * (2 * 1) by ring] using hth_neg k
  have hd3 := hasDerivAt_barPsiRd_p 1 hAdm 1 1 0 (by norm_num [p]) (by norm_num [p]) hth_pos
  have hp1 : p 1 = 1 / 2 := rfl; have hidx : (0 : Fin 1).castSucc.succ = 1 := rfl
  rw [hidx, hp1, hv1] at hd1
  rw [hidx, hp1, ← barPsiRdPDeriv_neg_eq_pos_negGamma, hv1] at hd2
  rw [hidx, hp1, hv3] at hd3
  exact ⟨hAdm, hd1, hd2, hd3, hv1, hv2, hv3,
    by rw [hv1, hv2]; norm_num, by rw [hv1, hv3]; norm_num⟩

/-- **Erratum #5 (`eq:negthmprac2eq3`)**: on `C = {![1, 1, 0], ![1, 2, 0]}` at `d = 1, α = 1`,
`γSq = 3, p = q = ![1, 0, 0]`, `0 < sSup` while `sInf (-barψ_{rd}(..., -3, 1)) < 0`, refuting
`max = min (-...)` while confirming the repaired identity `sSup = -sInf`. -/
theorem erratum_eq_negthmprac2eq3_counterexample :
    let p : Fin 3 → ℝ := ![1, 0, 0]
    let q : Fin 3 → ℝ := ![1, 0, 0]
    let C : Set (Fin 3 → ℝ) := {![1, 1, 0], ![1, 2, 0]}
    C.Nonempty ∧
      (∀ c ∈ C, HasSflRdtAdmissibleParams 1 p q c) ∧
      0 < sSup ((fun c ↦ barPsiRd 1 1 p q c 3 (-1)) '' C) ∧
      sInf ((fun c ↦ -barPsiRd 1 1 p q c (-3) 1) '' C) < 0 ∧
      sSup ((fun c ↦ barPsiRd 1 1 p q c 3 (-1)) '' C) ≠
        sInf ((fun c ↦ -barPsiRd 1 1 p q c (-3) 1) '' C) ∧
      sSup ((fun c ↦ barPsiRd 1 1 p q c 3 (-1)) '' C) =
        -sInf ((fun c ↦ -barPsiRd 1 1 p q c (-3) 1) '' C) := by
  intro p q C
  have hC_ne : C.Nonempty := ⟨![1, 1, 0], Set.mem_insert _ _⟩
  have hAdm : ∀ c ∈ C, HasSflRdtAdmissibleParams 1 p q c := fun c hc ↦ by
    have hc_cases : c = ![1, 1, 0] ∨ c = ![1, 2, 0] := by simpa [C] using hc
    refine ⟨rfl, rfl, antitone_vec3 le_rfl zero_le_one,
      rfl, rfl, antitone_vec3 le_rfl zero_le_one,
      by rcases hc_cases with rfl | rfl <;> rfl, by rcases hc_cases with rfl | rfl <;> rfl,
      fun k ↦ by fin_cases k; rcases hc_cases with rfl | rfl <;> norm_num⟩
  have hBdd : BddAbove ((fun c ↦ barPsiRd 1 1 p q c 3 (-1)) '' C) :=
    (((Set.finite_singleton _).insert _).image _).bddAbove
  have hsup_pos : 0 < sSup ((fun c ↦ barPsiRd 1 1 p q c 3 (-1)) '' C) :=
    lt_of_lt_of_le (barPsiRd_neg_r1_gamma3_pos (c₂ := 1) le_rfl)
      (le_csSup hBdd ⟨![1, 1, 0], Set.mem_insert _ _, rfl⟩)
  have hsup_eq : sSup ((fun c ↦ barPsiRd 1 1 p q c 3 (-1)) '' C) =
      -sInf ((fun c ↦ -barPsiRd 1 1 p q c (-3) 1) '' C) := by
    rw [show (fun c ↦ -barPsiRd 1 1 p q c (-3) 1) = fun c ↦ -(barPsiRd 1 1 p q c 3 (-1)) from
      funext fun c ↦ by rw [barPsiRd_sign_reflection]]
    exact csSup_image_eq_neg_csInf_neg C hC_ne _ hBdd
  have hinf_neg : sInf ((fun c ↦ -barPsiRd 1 1 p q c (-3) 1) '' C) < 0 := by linarith
  exact ⟨hC_ne, hAdm, hsup_pos, hinf_neg, ne_of_gt (lt_trans hinf_neg hsup_pos), hsup_eq⟩

end Papers.arxiv_2312_00071
