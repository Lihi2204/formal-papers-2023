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

public import Papers.arxiv_2312_00071.DiscreteCascadeProduct

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Spherical Lagrange Gibbs Overlap Bridge (`eq:thm3eq7a1`–`eq:ovlpeq2`)

Under standard Lean axioms, this module formalizes the 1D quadratic spherical Lagrange Gibbs
overlap bridge (`eq:thm3eq7a1`–`eq:ovlpeq2`, `hopflrdt.tex:1555–1601`) of Stojnic (*Studying
Hopfield models via fully lifted random duality theory*, `arXiv:2312.00071v1`):

- `sphQuadOverlapY`: finite-dimension `m` 1D quadratic spherical Lagrange two-replica overlap;
- `sphQuadOverlapY_eq_ovlpQFormula`: exact finite-dimension identity
  `sphQuadOverlapY m n d p c γSq j = ((m : ℝ) / n) * ovlpQFormula 1 d p c γSq j`;
- `tendsto_sphQuadOverlapY_ovlpQFormula`: `n → ∞` convergence when `(m n : ℝ) / n → α`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 4. 1D quadratic spherical Lagrange Gibbs overlap bridge (`eq:thm3eq7a1`–`eq:ovlpeq2`) -/

/-- Finite-dimension `m` 1D quadratic spherical Lagrange two-replica Gibbs overlap
(`eq:thm3eq7a1`–`eq:ovlpeq2`) for `m`-coordinate Gaussian fields and
`Z_sph(u) = ∏ i, exp(c 0 * ((∑ k, sflBk p k * u k i)^2 / (4 γSq) + γSq))`. -/
@[expose] def sphQuadOverlapY (m n d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq : ℝ) (j : Fin d) : ℝ :=
  let k₁ : ℕ := j.1 + 1
  let r_out : ℕ := d - 1 - j.1
  let m_in : Fin (k₁ + 1) → ℝ := fun k ↦ c ⟨k.1, by omega⟩
  let m_out : Fin (r_out + 1) → ℝ := fun i ↦ c ⟨k₁ + i.1, by omega⟩
  let b_seq : Fin (k₁ + r_out + 1) → ℝ := fun k ↦ sflBk p (Fin.cast (by omega) k)
  let μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let pack (u_out : Fin m → ℝ) (v_out : Fin r_out → Fin m → ℝ) (v_in : Fin k₁ → Fin m → ℝ) :=
    Fin.snoc (α := fun _ ↦ Fin m → ℝ) (Fin.append v_in v_out) u_out
  let Z_sph (u : Fin (k₁ + r_out + 1) → Fin m → ℝ) : ℝ := ∏ i : Fin m,
    Real.exp (c 0 * ((∑ k : Fin (k₁ + r_out + 1), b_seq k * u k i) ^ 2 / (4 * γSq) + γSq))
  (n : ℝ)⁻¹ * ∫ u_out : Fin m → ℝ,
    discretePhiOpIter (fun _ : Fin r_out ↦ μm) m_out
      (fun v_out ↦ discreteZetaSeq (fun _ : Fin k₁ ↦ μm) m_in
        (fun v_in ↦ Z_sph (pack u_out v_out v_in)))
      (fun v_out ↦ ∑ i : Fin m,
        (discretePhiOpIter (fun _ : Fin k₁ ↦ μm) m_in
          (fun v_in ↦ Z_sph (pack u_out v_out v_in))
          (fun v_in ↦ barYOpt γSq
            (∑ k : Fin (k₁ + r_out + 1), b_seq k * pack u_out v_out v_in k i))) ^ 2)
    ∂μm

private lemma integrable_exp_mul_add_sq_div_1d (u a θ c : ℝ) (hθ : θ ≠ 0)
    (hpos : 0 < (θ - c * a ^ 2) / θ) :
    Integrable (fun z : ℝ ↦ Real.exp (c * (u + a * z) ^ 2 / (2 * θ))) (gaussianReal 0 1) := by
  by_cases hc : c = 0
  · simp only [hc, zero_mul, zero_div, Real.exp_zero]; exact integrable_const 1
  have hadm : ParisiThetaAdmissible θ ![a] ![c] := by
    rw [parisiThetaAdmissible_succ, parisiThetaAdmissible_zero]
    exact ⟨hθ, by simpa [parisiThetaSeq_succ, parisiThetaSeq_zero] using hpos⟩
  have hi := parisiCascadeIntegrable_sq_div_two θ u ![a] ![c]
    (fun i ↦ by fin_cases i; exact hc) hadm
  rw [parisiCascadeIntegrable_succ] at hi
  refine hi.2.congr (ae_of_all _ fun z ↦ ?_)
  simp [parisiCascadeSeq_zero, mul_div_assoc']

private lemma integrable_exp_mul_add_sq_mul_quad (u a θ c C : ℝ) (hθ : θ ≠ 0)
    (hpos : 0 < (θ - c * a ^ 2) / θ) (hC : 0 ≤ C) {F : ℝ → ℝ} (hFm : Measurable F)
    (hFbd : ∀ w, |F w| ≤ C * (1 + w ^ 2)) :
    Integrable (fun z : ℝ ↦ Real.exp (c * (u + a * z) ^ 2 / (2 * θ)) * F (u + a * z))
      (gaussianReal 0 1) := by
  by_cases ha : a = 0
  · simp only [ha, zero_mul, add_zero]; exact integrable_const _
  set r : ℝ := (θ - c * a ^ 2) / θ
  set ε : ℝ := r / (4 * a ^ 2)
  have hε : 0 < ε := div_pos hpos (mul_pos (by norm_num) (sq_pos_of_ne_zero ha))
  set c' : ℝ := c + 2 * θ * ε
  have hratio' : 0 < (θ - c' * a ^ 2) / θ := by
    have heq : (θ - c' * a ^ 2) / θ = r / 2 := by
      dsimp only [c', ε, r]; field_simp [hθ, ha]; ring
    rw [heq]; positivity
  refine ((integrable_exp_mul_add_sq_div_1d u a θ c' hθ hratio').const_mul
      (C * (1 + ε⁻¹))).mono'
    (((Real.measurable_exp.comp (by fun_prop)).mul (hFm.comp (by fun_prop))).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  set w : ℝ := u + a * z
  have h1e : 1 + w ^ 2 ≤ (1 + ε⁻¹) * Real.exp (ε * w ^ 2) := by
    have h1 : 1 ≤ Real.exp (ε * w ^ 2) := Real.one_le_exp (mul_nonneg hε.le (sq_nonneg w))
    have h2 : ε * w ^ 2 ≤ Real.exp (ε * w ^ 2) := by linarith [Real.add_one_le_exp (ε * w ^ 2)]
    calc 1 + w ^ 2 = 1 + ε⁻¹ * (ε * w ^ 2) := by field_simp [hε.ne']
      _ ≤ Real.exp (ε * w ^ 2) + ε⁻¹ * Real.exp (ε * w ^ 2) := by gcongr
      _ = (1 + ε⁻¹) * Real.exp (ε * w ^ 2) := by ring
  have hexp : c * w ^ 2 / (2 * θ) + ε * w ^ 2 = c' * w ^ 2 / (2 * θ) := by
    dsimp only [c']; field_simp [hθ]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (c * w ^ 2 / (2 * θ)) * |F w|
      ≤ Real.exp (c * w ^ 2 / (2 * θ)) * (C * (1 + w ^ 2)) := by gcongr; exact hFbd w
    _ ≤ Real.exp (c * w ^ 2 / (2 * θ)) * (C * ((1 + ε⁻¹) * Real.exp (ε * w ^ 2))) := by gcongr
    _ = C * (1 + ε⁻¹) * Real.exp (c' * w ^ 2 / (2 * θ)) := by
        rw [← hexp, Real.exp_add]; ring

private lemma antitone_castSucc {d : ℕ} {p : Fin (d + 3) → ℝ} (hp : Antitone p) :
    Antitone (fun i : Fin (d + 2) ↦ p i.castSucc) :=
  fun _ _ hij ↦ hp (Fin.castSucc_le_castSucc_iff.mpr hij)

private lemma sflRdtInnerB_shift {d : ℕ} (p : Fin (d + 3) → ℝ) :
    (fun i : Fin d ↦ sflRdtInnerB p i.succ) =
      sflRdtInnerB (fun i : Fin (d + 2) ↦ p i.castSucc) := by
  ext i; change ProbabilityTheory.sflRdtB p (Fin.rev i.succ).castSucc =
    ProbabilityTheory.sflRdtB (fun i ↦ p i.castSucc) (Fin.rev i).castSucc
  rw [Fin.rev_succ, ProbabilityTheory.sflRdtB_def, ProbabilityTheory.sflRdtB_def]; rfl

private lemma sflRdtInnerExp_shift {d : ℕ} (c : Fin (d + 3) → ℝ) :
    (fun i : Fin d ↦ sflRdtInnerExp c i.succ) =
      sflRdtInnerExp (fun i : Fin (d + 2) ↦ c i.castSucc) := by
  ext i; change c (Fin.rev i.succ).castSucc.succ = c ((Fin.rev i).castSucc.succ).castSucc
  rw [Fin.rev_succ]; rfl

private lemma thetaSeq_step_last {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 3) → ℝ) (hp : Antitone p) :
    thetaSeq θ₁ p c (Fin.last (d + 1)) =
      thetaSeq θ₁ p c (Fin.last d).castSucc -
        c (Fin.last d).succ.castSucc * sflBk p (Fin.last d).castSucc ^ 2 := by
  have hs := thetaSeq_step θ₁ p c (Fin.last d); rw [Fin.succ_last] at hs
  have hsq : sflBk p (Fin.last d).castSucc ^ 2 =
      p (Fin.last d).castSucc.castSucc - p (Fin.last d).castSucc.succ := by
    rw [show sflBk p (Fin.last d).castSucc = ProbabilityTheory.sflRdtB p _ from rfl,
      ProbabilityTheory.sflRdtB_def]
    exact Real.sq_sqrt (sub_nonneg.mpr (hp (Fin.castSucc_le_succ _)))
  rw [hsq, show c (Fin.last d).succ.castSucc = c (Fin.last d).castSucc.succ from rfl, hs]

private lemma thetaSeq_eq_parisi_antitone :
    ∀ {d : ℕ} (θ₁ : ℝ) {p c : Fin (d + 2) → ℝ}, Antitone p →
      thetaSeq θ₁ p c (Fin.last d) = parisiThetaSeq θ₁ (sflRdtInnerB p) (sflRdtInnerExp c)
  | 0, θ₁, _, _, _ => by simp [parisiThetaSeq_zero]
  | d + 1, θ₁, p, c, hp => by
      have hb0_sq : sflRdtInnerB p 0 ^ 2 =
          p (Fin.last d).castSucc.castSucc - p (Fin.last d).castSucc.succ := by
        change ProbabilityTheory.sflRdtB p (Fin.rev (0 : Fin (d + 1))).castSucc ^ 2 = _
        rw [Fin.rev_zero, ProbabilityTheory.sflRdtB_def]
        exact Real.sq_sqrt (sub_nonneg.mpr (hp (Fin.castSucc_le_succ _)))
      have hc0 : sflRdtInnerExp c 0 = c (Fin.last d).castSucc.succ := by
        change c (Fin.rev (0 : Fin (d + 1))).castSucc.succ = _; rw [Fin.rev_zero]
      have ih := thetaSeq_eq_parisi_antitone θ₁ (p := fun i : Fin (d + 2) ↦ p i.castSucc)
        (c := fun i : Fin (d + 2) ↦ c i.castSucc) (antitone_castSucc hp)
      rw [parisiThetaSeq_succ, sflRdtInnerB_shift, sflRdtInnerExp_shift, ← ih, hc0, hb0_sq,
        ← thetaSeq_succ θ₁ p c (Fin.last d), ← Fin.succ_last d, thetaSeq_step]

private lemma parisiThetaAdmissible_shift {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 3) → ℝ)
    (hp : Antitone p) (hadm : ParisiThetaAdmissible θ₁ (sflRdtInnerB p) (sflRdtInnerExp c)) :
    ParisiThetaAdmissible θ₁ (sflRdtInnerB fun i ↦ p i.castSucc)
        (sflRdtInnerExp fun i ↦ c i.castSucc) ∧
      0 < thetaSeq θ₁ p c (Fin.last (d + 1)) / thetaSeq θ₁ p c (Fin.last d).castSucc ∧
      thetaSeq θ₁ p c (Fin.last d).castSucc ≠ 0 ∧ thetaSeq θ₁ p c (Fin.last (d + 1)) ≠ 0 := by
  have hadm_full := hadm
  rw [parisiThetaAdmissible_succ, sflRdtInnerB_shift, sflRdtInnerExp_shift] at hadm
  have h1 := thetaSeq_eq_parisi_antitone θ₁ (c := c) hp
  have h2 := thetaSeq_eq_parisi_antitone θ₁ (c := fun i : Fin (d + 2) ↦ c i.castSucc)
    (antitone_castSucc hp)
  rw [← thetaSeq_succ θ₁ p c (Fin.last d)] at h2
  exact ⟨hadm.1, by rw [h1, h2]; exact hadm.2,
    by rw [h2]; exact parisiThetaSeq_ne_zero_of_admissible hadm.1,
    by rw [h1]; exact parisiThetaSeq_ne_zero_of_admissible hadm_full⟩

private lemma theta_zero_ne_of_admissible :
    ∀ {d : ℕ} {θ₁ : ℝ} {p c : Fin (d + 2) → ℝ},
      Antitone p → ParisiThetaAdmissible θ₁ (sflRdtInnerB p) (sflRdtInnerExp c) → θ₁ ≠ 0
  | 0, _, _, _, _, hadm => by simpa [parisiThetaAdmissible_zero] using hadm
  | _ + 1, _, p, _, hp, hadm =>
      theta_zero_ne_of_admissible (antitone_castSucc hp)
        (parisiThetaAdmissible_shift _ p _ hp hadm).1

private lemma zetaSphSeq_eq_mul_exp :
    ∀ (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq : ℝ) (_ : Antitone p) (_ : c 0 ≠ 0)
      (_ : ∀ k : Fin d, c k.castSucc.succ ≠ 0)
      (_ : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)),
      ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, zetaSphSeq d p c γSq u =
        K * Real.exp (c (Fin.last d).castSucc * u ^ 2 / (2 * thetaSeq (2 * γSq) p c (Fin.last d)))
  | 0, p, c, γSq, _, _, _, _ => by
      refine ⟨Real.exp (c 0 * γSq), Real.exp_pos _, fun u ↦ ?_⟩
      rw [zetaSphSeq_zero, show (Fin.last 0 : Fin 1) = 0 from rfl, thetaSeq_zero,
        show (0 : Fin 1).castSucc = 0 from rfl, ← Real.exp_add]
      congr 1; ring
  | d + 1, p, c, γSq, hp, hc0, hc_in, hadm => by
      obtain ⟨hadm', hratio, hθ_in_ne, _⟩ := parisiThetaAdmissible_shift (2 * γSq) p c hp hadm
      obtain ⟨K', hK'_pos, ih⟩ := zetaSphSeq_eq_mul_exp d (fun i ↦ p i.castSucc)
        (fun i ↦ c i.castSucc) γSq (antitone_castSucc hp) hc0 (fun k ↦ hc_in k.castSucc) hadm'
      set θ_in := thetaSeq (2 * γSq) p c (Fin.last d).castSucc
      set c_in := c (Fin.last d).castSucc.castSucc
      set c_out := c (Fin.last d).succ.castSucc
      set a := sflBk p (Fin.last d).castSucc
      have hc_in_ne : c_in ≠ 0 := by
        cases d with
        | zero => simpa [c_in] using hc0
        | succ d' => exact hc_in (Fin.last d').castSucc
      have hstep := thetaSeq_step_last (2 * γSq) p c hp
      have hratio' : 0 < (θ_in - c_out * a ^ 2) / θ_in := by rw [← hstep]; exact hratio
      have hsqrt_pos : 0 < √(θ_in / (θ_in - c_out * a ^ 2)) :=
        Real.sqrt_pos.mpr (by rw [← inv_div (θ_in - c_out * a ^ 2) θ_in]; exact inv_pos.mpr hratio')
      refine ⟨K' ^ (c_out / c_in) * √(θ_in / (θ_in - c_out * a ^ 2)),
        mul_pos (Real.rpow_pos_of_pos hK'_pos _) hsqrt_pos, fun u ↦ ?_⟩
      rw [zetaSphSeq_succ]
      have hrew (z : ℝ) : (zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (u + a * z)) ^ (c_out / c_in) =
          K' ^ (c_out / c_in) * Real.exp (c_out * (u + a * z) ^ 2 / (2 * θ_in)) := by
        rw [ih (u + a * z), show thetaSeq (2 * γSq) (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc)
            (Fin.last d) = θ_in from (thetaSeq_succ _ _ _ _).symm,
          Real.mul_rpow hK'_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; field_simp [hc_in_ne]
      rw [integral_congr_ae (ae_of_all _ hrew), integral_const_mul,
        integral_gaussianTilt_one u a θ_in c_out hθ_in_ne hratio',
        show c (Fin.last (d + 1)).castSucc = c_out from rfl, hstep]
      ring

private lemma zetaSphSeq_pos_meas (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq : ℝ) (hp : Antitone p)
    (hc0 : c 0 ≠ 0) (hc_in : ∀ k : Fin d, c k.castSucc.succ ≠ 0)
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) :
    Measurable (zetaSphSeq d p c γSq) ∧ ∀ u : ℝ, 0 < zetaSphSeq d p c γSq u := by
  obtain ⟨K, hK, hZ⟩ := zetaSphSeq_eq_mul_exp d p c γSq hp hc0 hc_in hadm
  refine ⟨?_, fun u ↦ by rw [hZ u]; exact mul_pos hK (Real.exp_pos _)⟩
  rw [funext hZ]; exact Continuous.measurable (by fun_prop)

private lemma zetaSphSeq_step_rpow {d : ℕ} (p c : Fin (d + 3) → ℝ) (γSq : ℝ) (hp : Antitone p)
    (hc0 : c 0 ≠ 0) (hc_in : ∀ k : Fin (d + 1), c k.castSucc.succ ≠ 0)
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB fun i ↦ p i.castSucc)
      (sflRdtInnerExp fun i ↦ c i.castSucc)) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ w : ℝ,
      (zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq w) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) =
      K' ^ (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) *
        Real.exp (c (Fin.last d).succ.castSucc * w ^ 2 /
          (2 * thetaSeq (2 * γSq) p c (Fin.last d).castSucc)) := by
  obtain ⟨K', hK'_pos, hzeta'⟩ := zetaSphSeq_eq_mul_exp d (fun i ↦ p i.castSucc)
    (fun i ↦ c i.castSucc) γSq (antitone_castSucc hp) hc0 (fun k ↦ hc_in k.castSucc) hadm
  have hc_in_ne : c (Fin.last d).castSucc.castSucc ≠ 0 := by
    cases d with | zero => simpa using hc0 | succ d' => exact hc_in (Fin.last d').castSucc
  refine ⟨K', hK'_pos, fun w ↦ ?_⟩
  rw [hzeta' w, ← thetaSeq_succ (2 * γSq) p c (Fin.last d),
    Real.mul_rpow hK'_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2; field_simp [hc_in_ne]

private lemma zetaSphSeq_step_integrable {d : ℕ} (p c : Fin (d + 3) → ℝ) (γSq : ℝ)
    (hp : Antitone p) (hc0 : c 0 ≠ 0) (hc_in : ∀ k : Fin (d + 1), c k.castSucc.succ ≠ 0)
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) (u : ℝ) :
    Integrable (fun z : ℝ ↦ (zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
      (u + sflBk p (Fin.last d).castSucc * z)) ^
      (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc)) (gaussianReal 0 1) := by
  obtain ⟨hadm', hratio, hθ_in_ne, _⟩ := parisiThetaAdmissible_shift (2 * γSq) p c hp hadm
  obtain ⟨K', _, hrpow⟩ := zetaSphSeq_step_rpow p c γSq hp hc0 hc_in hadm'
  have hratio' : 0 < (thetaSeq (2 * γSq) p c (Fin.last d).castSucc -
      c (Fin.last d).succ.castSucc * sflBk p (Fin.last d).castSucc ^ 2) /
      thetaSeq (2 * γSq) p c (Fin.last d).castSucc := by
    rw [← thetaSeq_step_last (2 * γSq) p c hp]; exact hratio
  simp_rw [hrpow]
  exact (integrable_exp_mul_add_sq_div_1d u (sflBk p (Fin.last d).castSucc)
    (thetaSeq (2 * γSq) p c (Fin.last d).castSucc) (c (Fin.last d).succ.castSucc) hθ_in_ne
    hratio').const_mul _

private lemma phiOpSph_step_int_quad_bound {d : ℕ} (p c : Fin (d + 3) → ℝ) (γSq : ℝ)
    (hp : Antitone p) (hc0 : c 0 ≠ 0) (hc_in : ∀ k : Fin (d + 1), c k.castSucc.succ ≠ 0)
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c))
    {G : ℝ → ℝ} (hGm : Measurable G) {C : ℝ} (hC : 0 ≤ C)
    (hGbd : ∀ x, |G x| ≤ C * (1 + x ^ 2)) :
    let step : ℝ → ℝ := fun u ↦ ∫ z : ℝ,
      ((zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (u + sflBk p (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaSphSeq (d + 1) p c γSq u) * G (u + sflBk p (Fin.last d).castSucc * z)
      ∂(gaussianReal 0 1)
    Measurable step ∧
    (∀ u, Integrable (fun z : ℝ ↦
      ((zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (u + sflBk p (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaSphSeq (d + 1) p c γSq u) * G (u + sflBk p (Fin.last d).castSucc * z))
      (gaussianReal 0 1)) ∧
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u, |step u| ≤ C' * (1 + u ^ 2) := by
  obtain ⟨hadm', hratio, hθ_in_ne, _⟩ := parisiThetaAdmissible_shift (2 * γSq) p c hp hadm
  obtain ⟨K', hK'_pos, hrpow⟩ := zetaSphSeq_step_rpow p c γSq hp hc0 hc_in hadm'
  obtain ⟨hm', hp'⟩ := zetaSphSeq_pos_meas d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
    (antitone_castSucc hp) hc0 (fun k ↦ hc_in k.castSucc) hadm'
  obtain ⟨hm_out, hp_out⟩ := zetaSphSeq_pos_meas (d + 1) p c γSq hp hc0 hc_in hadm
  set θ_in := thetaSeq (2 * γSq) p c (Fin.last d).castSucc
  set c_in := c (Fin.last d).castSucc.castSucc
  set c_out := c (Fin.last d).succ.castSucc
  set a := sflBk p (Fin.last d).castSucc
  set θ_out := θ_in - c_out * a ^ 2
  have hratio' : 0 < θ_out / θ_in := by
    rw [show θ_out = thetaSeq (2 * γSq) p c (Fin.last (d + 1)) from
      (thetaSeq_step_last (2 * γSq) p c hp).symm]
    exact hratio
  have hθ_ratio_pos : 0 < θ_in / θ_out := by
    rw [← inv_div θ_out θ_in]; exact inv_pos.mpr hratio'
  have haff : Measurable (fun q : ℝ × ℝ ↦ q.1 + a * q.2) :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  have hm_step : Measurable (fun u ↦ ∫ z : ℝ, ((zetaSphSeq d (fun i ↦ p i.castSucc)
      (fun i ↦ c i.castSucc) γSq (u + a * z)) ^ (c_out / c_in) /
      zetaSphSeq (d + 1) p c γSq u) * G (u + a * z) ∂(gaussianReal 0 1)) :=
    (((((hm'.comp haff).pow_const _).div (hm_out.comp measurable_fst)).mul
      (hGm.comp haff)).stronglyMeasurable.integral_prod_right.measurable)
  have hint_fn (u : ℝ) {H : ℝ → ℝ} (hHm : Measurable H) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
      (hHbd : ∀ x, |H x| ≤ C₀ * (1 + x ^ 2)) :
      Integrable (fun z : ℝ ↦ ((zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (u + a * z)) ^ (c_out / c_in) / zetaSphSeq (d + 1) p c γSq u) * H (u + a * z))
        (gaussianReal 0 1) := by
    have hrew (z : ℝ) : ((zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
        (u + a * z)) ^ (c_out / c_in) / zetaSphSeq (d + 1) p c γSq u) * H (u + a * z) =
        (K' ^ (c_out / c_in) / zetaSphSeq (d + 1) p c γSq u) *
          (Real.exp (c_out * (u + a * z) ^ 2 / (2 * θ_in)) * H (u + a * z)) := by
      rw [hrpow (u + a * z)]; ring
    simp_rw [hrew]
    exact (integrable_exp_mul_add_sq_mul_quad u a θ_in c_out C₀ hθ_in_ne hratio' hC₀ hHm
      hHbd).const_mul _
  set M := max (1 + a ^ 2 * (θ_in / θ_out)) ((θ_in / θ_out) ^ 2)
  refine ⟨hm_step, fun u ↦ hint_fn u hGm hC hGbd, C * M,
    mul_nonneg hC (le_trans (by positivity) (le_max_right _ _)), fun u ↦ ?_⟩
  let w (z : ℝ) : ℝ := (zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
    (u + a * z)) ^ (c_out / c_in) / zetaSphSeq (d + 1) p c γSq u
  have hw_nn (z : ℝ) : 0 ≤ w z := div_nonneg (Real.rpow_nonneg (hp' _).le _) (hp_out u).le
  have hw_int : Integrable w (gaussianReal 0 1) :=
    (zetaSphSeq_step_integrable p c γSq hp hc0 hc_in hadm u).div_const _
  have hw_sum : ∫ z : ℝ, w z ∂(gaussianReal 0 1) = 1 := by
    simp only [w, integral_div]; rw [← zetaSphSeq_succ, div_self (hp_out u).ne']
  have hw_sq_int : Integrable (fun z : ℝ ↦ w z * (u + a * z) ^ 2) (gaussianReal 0 1) :=
    hint_fn u (H := fun x ↦ x ^ 2) (measurable_id.pow_const 2) zero_le_one fun x ↦ by
      rw [one_mul, abs_of_nonneg (sq_nonneg x)]; linarith
  have hw_sq_sum : ∫ z : ℝ, w z * (u + a * z) ^ 2 ∂(gaussianReal 0 1) =
      (u * (θ_in / θ_out)) ^ 2 + a ^ 2 * (θ_in / θ_out) := by
    have hden : zetaSphSeq (d + 1) p c γSq u = K' ^ (c_out / c_in) *
        ∫ z : ℝ, Real.exp (c_out * (u + a * z) ^ 2 / (2 * θ_in)) ∂(gaussianReal 0 1) := by
      rw [zetaSphSeq_succ, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ hrpow _)
    have hK_ne : K' ^ (c_out / c_in) ≠ 0 := (Real.rpow_pos_of_pos hK'_pos _).ne'
    have hpt (z : ℝ) : w z * (u + a * z) ^ 2 =
        (∫ z' : ℝ, Real.exp (c_out * (u + a * z') ^ 2 / (2 * θ_in)) ∂(gaussianReal 0 1))⁻¹ *
          (Real.exp (c_out * (u + a * z) ^ 2 / (2 * θ_in)) * (u + a * z) ^ 2) := by
      dsimp only [w]; rw [hrpow (u + a * z), hden]; field_simp [hK_ne]
    simp_rw [hpt, integral_const_mul, ← div_eq_inv_mul]
    exact div_integral_gaussianTilt_sq u a θ_in c_out hθ_in_ne hratio'
  calc |∫ z : ℝ, w z * G (u + a * z) ∂(gaussianReal 0 1)|
      ≤ ∫ z : ℝ, ‖w z * G (u + a * z)‖ ∂(gaussianReal 0 1) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ z : ℝ, C * (w z + w z * (u + a * z) ^ 2) ∂(gaussianReal 0 1) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          ((hw_int.add hw_sq_int).const_mul C) (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn z)]
        calc w z * |G (u + a * z)| ≤ w z * (C * (1 + (u + a * z) ^ 2)) :=
              mul_le_mul_of_nonneg_left (hGbd _) (hw_nn z)
          _ = C * (w z + w z * (u + a * z) ^ 2) := by ring
    _ = C * ((1 + a ^ 2 * (θ_in / θ_out)) + (θ_in / θ_out) ^ 2 * u ^ 2) := by
        rw [integral_const_mul, integral_add hw_int hw_sq_int, hw_sum, hw_sq_sum]; ring
    _ ≤ C * (M + M * u ^ 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) ?_) hC
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg u)
    _ = C * M * (1 + u ^ 2) := by ring

private lemma phiOpSph_barYOpt_eq :
    ∀ (d : ℕ) (p c : Fin (d + 2) → ℝ) (γSq u : ℝ) (_ : Antitone p) (_ : c 0 ≠ 0)
      (_ : ∀ k : Fin d, c k.castSucc.succ ≠ 0)
      (_ : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)),
      phiOpSph d p c γSq u (barYOpt γSq) = u / thetaSeq (2 * γSq) p c (Fin.last d)
  | 0, p, c, γSq, u, _, _, _, _ => by
      rw [phiOpSph_zero, barYOpt_def, show (Fin.last 0 : Fin 1) = 0 from rfl, thetaSeq_zero]
  | d + 1, p, c, γSq, u, hp, hc0, hc_in, hadm => by
      obtain ⟨hadm', hratio, hθ_in_ne, _⟩ := parisiThetaAdmissible_shift (2 * γSq) p c hp hadm
      obtain ⟨K', hK'_pos, hrpow⟩ := zetaSphSeq_step_rpow p c γSq hp hc0 hc_in hadm'
      set θ_in := thetaSeq (2 * γSq) p c (Fin.last d).castSucc
      set c_in := c (Fin.last d).castSucc.castSucc
      set c_out := c (Fin.last d).succ.castSucc
      set a := sflBk p (Fin.last d).castSucc
      set θ_out := θ_in - c_out * a ^ 2
      have hstep : θ_out = thetaSeq (2 * γSq) p c (Fin.last (d + 1)) :=
        (thetaSeq_step_last (2 * γSq) p c hp).symm
      have hratio' : 0 < θ_out / θ_in := by rw [hstep]; exact hratio
      have hθ_out_ne : θ_out ≠ 0 := by
        intro h0; rw [h0, zero_div] at hratio'; exact lt_irrefl 0 hratio'
      have ih (w : ℝ) := phiOpSph_barYOpt_eq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc)
        γSq w (antitone_castSucc hp) hc0 (fun k ↦ hc_in k.castSucc) hadm'
      have hden : zetaSphSeq (d + 1) p c γSq u = K' ^ (c_out / c_in) *
          ∫ z : ℝ, Real.exp (c_out * (u + a * z) ^ 2 / (2 * θ_in)) ∂(gaussianReal 0 1) := by
        rw [zetaSphSeq_succ, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun z ↦ hrpow _)
      have hK_ne : K' ^ (c_out / c_in) ≠ 0 := (Real.rpow_pos_of_pos hK'_pos _).ne'
      have hpt (z : ℝ) : ((zetaSphSeq d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq
          (u + a * z)) ^ (c_out / c_in) / zetaSphSeq (d + 1) p c γSq u) *
          phiOpSph d (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq (u + a * z)
            (barYOpt γSq) =
          (θ_in * ∫ w : ℝ, Real.exp (c_out * (u + a * w) ^ 2 / (2 * θ_in)) ∂(gaussianReal 0 1))⁻¹ *
            (Real.exp (c_out * (u + a * z) ^ 2 / (2 * θ_in)) * (u + a * z)) := by
        rw [ih (u + a * z), ← thetaSeq_succ (2 * γSq) p c (Fin.last d), hrpow (u + a * z), hden]
        change _ = (thetaSeq (2 * γSq) p c (Fin.last d).castSucc * _)⁻¹ * _
        field_simp [hK_ne, hθ_in_ne]
      rw [phiOpSph_succ, integral_congr_ae (ae_of_all _ hpt), integral_const_mul, mul_inv,
        mul_assoc, ← div_eq_inv_mul _ θ_in, ← div_eq_inv_mul,
        div_integral_gaussianTilt_linear u a θ_in c_out hθ_in_ne hratio', ← hstep]
      change (u * (θ_in / θ_out)) / θ_in = u / θ_out
      field_simp [hθ_in_ne, hθ_out_ne]

private lemma ovlpQKernel_meas_quad_bound :
    ∀ {d : ℕ} (p c : Fin (d + 2) → ℝ) (γSq : ℝ) (_ : Antitone p) (_ : c 0 ≠ 0)
      (_ : ∀ k : Fin d, c k.castSucc.succ ≠ 0)
      (_ : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) (j : Fin d),
      Measurable (ovlpQKernel p c γSq j) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |ovlpQKernel p c γSq j u| ≤ C * (1 + u ^ 2)
  | 0, _, _, _, _, _, _, _, j => Fin.elim0 j
  | d + 1, p, c, γSq, hp, hc0, hc_in, hadm, j => by
      refine Fin.lastCases ?_ (fun i : Fin d ↦ ?_) j
      · have hfn : ovlpQKernel p c γSq (Fin.last d) =
            fun u ↦ (u / thetaSeq (2 * γSq) p c (Fin.last (d + 1))) ^ 2 := funext fun u ↦ by
          rw [ovlpQKernel_last, phiOpSph_barYOpt_eq (d + 1) p c γSq u hp hc0
            hc_in hadm]
        rw [hfn]
        refine ⟨Continuous.measurable (by fun_prop),
          (thetaSeq (2 * γSq) p c (Fin.last (d + 1)) ^ 2)⁻¹, by positivity, fun u ↦ ?_⟩
        dsimp only; rw [abs_of_nonneg (sq_nonneg _), div_pow]
        have hle : u ^ 2 ≤ 1 + u ^ 2 := by linarith
        calc u ^ 2 / thetaSeq (2 * γSq) p c (Fin.last (d + 1)) ^ 2
            = (thetaSeq (2 * γSq) p c (Fin.last (d + 1)) ^ 2)⁻¹ * u ^ 2 := by ring
          _ ≤ (thetaSeq (2 * γSq) p c (Fin.last (d + 1)) ^ 2)⁻¹ * (1 + u ^ 2) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
      · obtain ⟨hadm', _, _, _⟩ := parisiThetaAdmissible_shift (2 * γSq) p c hp hadm
        obtain ⟨hm_i, C_i, hC_i, hbd_i⟩ := ovlpQKernel_meas_quad_bound
          (fun k ↦ p k.castSucc) (fun k ↦ c k.castSucc) γSq (antitone_castSucc hp) hc0
          (fun k ↦ hc_in k.castSucc) hadm' i
        obtain ⟨hm, _, C', hC', hbd'⟩ := phiOpSph_step_int_quad_bound p c γSq hp hc0 hc_in hadm
          hm_i hC_i hbd_i
        have hfn : ovlpQKernel p c γSq i.castSucc = fun u ↦ ∫ z : ℝ,
            ((zetaSphSeq d (fun k ↦ p k.castSucc) (fun k ↦ c k.castSucc) γSq
                (u + sflBk p (Fin.last d).castSucc * z)) ^
              (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
              zetaSphSeq (d + 1) p c γSq u) *
              ovlpQKernel (fun k ↦ p k.castSucc) (fun k ↦ c k.castSucc) γSq i
                (u + sflBk p (Fin.last d).castSucc * z) ∂(gaussianReal 0 1) :=
          funext fun u ↦ ovlpQKernel_castSucc d p c γSq i u
        rw [hfn]; exact ⟨hm, C', hC', hbd'⟩

private lemma parisiThetaAdmissible_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂) (θ : ℝ)
    (p₁ : Fin (d₁ + 2) → ℝ) (p₂ : Fin (d₂ + 2) → ℝ)
    (c₁ : Fin (d₁ + 2) → ℝ) (c₂ : Fin (d₂ + 2) → ℝ)
    (hp : ∀ i, p₁ i = p₂ (Fin.cast (by omega) i))
    (hc : ∀ i, c₁ i = c₂ (Fin.cast (by omega) i))
    (hadm : ParisiThetaAdmissible θ (sflRdtInnerB p₁) (sflRdtInnerExp c₁)) :
    ParisiThetaAdmissible θ (sflRdtInnerB p₂) (sflRdtInnerExp c₂) := by
  subst hd
  have hp' : p₁ = p₂ := funext fun i ↦ by simpa using hp i
  have hc' : c₁ = c₂ := funext fun i ↦ by simpa using hc i
  subst hp' hc'; exact hadm

private lemma ovlpQFormula_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂) (α : ℝ)
    (p₁ : Fin (d₁ + 2) → ℝ) (p₂ : Fin (d₂ + 2) → ℝ)
    (c₁ : Fin (d₁ + 2) → ℝ) (c₂ : Fin (d₂ + 2) → ℝ) (γSq : ℝ) (j₁ : Fin d₁) (j₂ : Fin d₂)
    (hp : ∀ i, p₁ i = p₂ (Fin.cast (by omega) i))
    (hc : ∀ i, c₁ i = c₂ (Fin.cast (by omega) i)) (hj : j₁.1 = j₂.1) :
    ovlpQFormula α d₁ p₁ c₁ γSq j₁ = ovlpQFormula α d₂ p₂ c₂ γSq j₂ := by
  subst hd
  have hp' : p₁ = p₂ := funext fun i ↦ by simpa using hp i
  have hc' : c₁ = c₂ := funext fun i ↦ by simpa using hc i
  have hj' : j₁ = j₂ := Fin.ext hj
  subst hp' hc' hj'; rfl

private lemma zetaSphSeq_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (p₁ : Fin (d₁ + 2) → ℝ) (p₂ : Fin (d₂ + 2) → ℝ)
    (c₁ : Fin (d₁ + 2) → ℝ) (c₂ : Fin (d₂ + 2) → ℝ) (γSq u : ℝ)
    (hp : ∀ i, p₁ i = p₂ (Fin.cast (by omega) i))
    (hc : ∀ i, c₁ i = c₂ (Fin.cast (by omega) i)) :
    zetaSphSeq d₁ p₁ c₁ γSq u = zetaSphSeq d₂ p₂ c₂ γSq u := by
  subst hd
  have hp' : p₁ = p₂ := funext fun i ↦ by simpa using hp i
  have hc' : c₁ = c₂ := funext fun i ↦ by simpa using hc i
  subst hp' hc'; rfl

private lemma ovlpQKernel_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (p₁ : Fin (d₁ + 2) → ℝ) (p₂ : Fin (d₂ + 2) → ℝ)
    (c₁ : Fin (d₁ + 2) → ℝ) (c₂ : Fin (d₂ + 2) → ℝ) (γSq : ℝ) (j₁ : Fin d₁) (j₂ : Fin d₂) (u : ℝ)
    (hp : ∀ i, p₁ i = p₂ (Fin.cast (by omega) i))
    (hc : ∀ i, c₁ i = c₂ (Fin.cast (by omega) i)) (hj : j₁.1 = j₂.1) :
    ovlpQKernel p₁ c₁ γSq j₁ u = ovlpQKernel p₂ c₂ γSq j₂ u := by
  subst hd
  have hp' : p₁ = p₂ := funext fun i ↦ by simpa using hp i
  have hc' : c₁ = c₂ := funext fun i ↦ by simpa using hc i
  have hj' : j₁ = j₂ := Fin.ext hj
  subst hp' hc' hj'; rfl

private lemma discreteZetaIntegrable_congr {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {k : ℕ} (μ : Fin k → Measure Ω) (m_seq : Fin (k + 1) → ℝ)
      {Z₁ Z₂ : (Fin k → Ω) → ℝ}, (∀ w, Z₁ w = Z₂ w) →
      DiscreteZetaIntegrable μ m_seq Z₁ → DiscreteZetaIntegrable μ m_seq Z₂
  | 0, _, _, _, _, _, h => h
  | _ + 1, μ, m_seq, Z₁, Z₂, hZ, h => by
      refine ⟨fun v ↦ discreteZetaIntegrable_congr _ _ (fun w ↦ hZ (Fin.snoc w v)) (h.1 v), ?_⟩
      refine h.2.congr (ae_of_all _ fun v ↦ ?_)
      have hseq : discreteZetaSeq (fun i ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
          (fun w ↦ Z₁ (Fin.snoc w v)) =
          discreteZetaSeq (fun i ↦ μ i.castSucc) (fun i ↦ m_seq i.castSucc)
            (fun w ↦ Z₂ (Fin.snoc w v)) :=
        congrArg _ (funext fun w ↦ hZ (Fin.snoc w v))
      dsimp only
      rw [hseq]

private lemma parisiThetaAdmissible_take :
    ∀ (r_out k : ℕ) {θ : ℝ} {p c : Fin (k + 1 + r_out + 2) → ℝ},
      Antitone p → ParisiThetaAdmissible θ (sflRdtInnerB p) (sflRdtInnerExp c) →
      ParisiThetaAdmissible θ (sflRdtInnerB fun i : Fin (k + 3) ↦ p ⟨i.1, by omega⟩)
        (sflRdtInnerExp fun i : Fin (k + 3) ↦ c ⟨i.1, by omega⟩)
  | 0, _, _, _, _, _, hadm => hadm
  | r + 1, k, θ, p, c, hp, hadm => by
      let p' : Fin (k + 1 + r + 2) → ℝ := fun i ↦ p i.castSucc
      let c' : Fin (k + 1 + r + 2) → ℝ := fun i ↦ c i.castSucc
      exact parisiThetaAdmissible_take r k (p := p') (c := c') (antitone_castSucc hp)
        (parisiThetaAdmissible_shift θ p c hp hadm).1

private lemma discrete_sph_in_eq :
    ∀ (k : ℕ) (p c : Fin (k + 3) → ℝ) (γSq : ℝ) (_ : Antitone p) (_ : c 0 ≠ 0)
      (_ : ∀ l : Fin (k + 1), c l.castSucc.succ ≠ 0)
      (_ : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) (u : ℝ),
      let m_in : Fin (k + 2) → ℝ := fun l ↦ c l.castSucc
      let Z : (Fin (k + 1) → ℝ) → ℝ := fun v ↦
        Real.exp (c 0 * ((u + ∑ l : Fin (k + 1), sflBk p l.castSucc * v l) ^ 2 /
          (4 * γSq) + γSq))
      DiscreteZetaIntegrable (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) m_in Z ∧
      discreteZetaSeq (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) m_in Z =
        zetaSphSeq (k + 1) p c γSq u ∧
      ∀ F : ℝ → ℝ, discretePhiOpIter (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) m_in Z
          (fun v ↦ F (u + ∑ l : Fin (k + 1), sflBk p l.castSucc * v l)) =
        phiOpSph (k + 1) p c γSq u F
  | 0, p, c, γSq, hp, hc0, hc_in, hadm, u => by
      dsimp only
      have harg0 (v : ℝ) : u + ∑ l : Fin 1,
          sflBk p l.castSucc * Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 v l =
          u + sflBk p (Fin.last 0).castSucc * v := by
        rw [Fin.sum_univ_one, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
      have hZ0 (x : ℝ) : Real.exp (c 0 * (x ^ 2 / (4 * γSq) + γSq)) =
          zetaSphSeq 0 (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq x :=
        (zetaSphSeq_zero (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) γSq x).symm
      have hint : Integrable (fun v : ℝ ↦ (Real.exp (c 0 * ((u + ∑ l : Fin 1,
          sflBk p l.castSucc * Fin.snoc (α := fun _ ↦ ℝ) Fin.elim0 v l) ^ 2 /
          (4 * γSq) + γSq))) ^ (c (Fin.last 1).castSucc / c (Fin.last 0).castSucc.castSucc))
          (gaussianReal 0 1) := by
        simp_rw [harg0, hZ0]
        exact zetaSphSeq_step_integrable p c γSq hp hc0 hc_in hadm u
      have hZeq : discreteZetaSeq (fun _ : Fin 1 ↦ gaussianReal 0 1) (fun l ↦ c l.castSucc)
          (fun v ↦ Real.exp (c 0 * ((u + ∑ l : Fin 1, sflBk p l.castSucc * v l) ^ 2 /
            (4 * γSq) + γSq))) = zetaSphSeq 1 p c γSq u := by
        rw [discreteZetaSeq_succ, zetaSphSeq_succ]
        simp_rw [discreteZetaSeq_zero, harg0, hZ0]; rfl
      refine ⟨⟨fun _ ↦ trivial, hint⟩, hZeq, fun F ↦ ?_⟩
      rw [discretePhiOpIter_succ, discretePhiOp_def, phiOpSph_succ, hZeq]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      simp only [discreteZetaSeq_zero, discretePhiOpIter_zero, phiOpSph_zero, harg0, hZ0]; rfl
  | k + 1, p, c, γSq, hp, hc0, hc_in, hadm, u => by
      dsimp only
      let p' : Fin (k + 3) → ℝ := fun i ↦ p i.castSucc
      let c' : Fin (k + 3) → ℝ := fun i ↦ c i.castSucc
      have hadm' := (parisiThetaAdmissible_shift (2 * γSq) p c hp hadm).1
      have harg (v : ℝ) (w : Fin (k + 1) → ℝ) :
          u + ∑ l : Fin (k + 2), sflBk p l.castSucc * Fin.snoc (α := fun _ ↦ ℝ) w v l =
            (u + sflBk p (Fin.last (k + 1)).castSucc * v) +
              ∑ l : Fin (k + 1), sflBk p' l.castSucc * w l := by
        rw [Fin.sum_univ_castSucc]; simp [p', ProbabilityTheory.sflRdtB_def]; ring
      have ih (v : ℝ) := discrete_sph_in_eq k p' c' γSq (antitone_castSucc hp) hc0
        (fun l ↦ hc_in l.castSucc) hadm' (u + sflBk p (Fin.last (k + 1)).castSucc * v)
      have hc'cast : (fun i : Fin (k + 2) ↦ c i.castSucc.castSucc) = fun i ↦ c' i.castSucc := rfl
      have hinner_Z (v : ℝ) :
          discreteZetaSeq (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) (fun l ↦ c' l.castSucc)
            (fun w ↦ Real.exp (c 0 * ((u + ∑ l : Fin (k + 2), sflBk p l.castSucc *
              Fin.snoc (α := fun _ ↦ ℝ) w v l) ^ 2 / (4 * γSq) + γSq))) =
          zetaSphSeq (k + 1) p' c' γSq (u + sflBk p (Fin.last (k + 1)).castSucc * v) := by
        simp_rw [harg v]; exact (ih v).2.1
      have hZeq : discreteZetaSeq (fun _ : Fin (k + 2) ↦ gaussianReal 0 1) (fun l ↦ c l.castSucc)
          (fun v ↦ Real.exp (c 0 * ((u + ∑ l : Fin (k + 2), sflBk p l.castSucc * v l) ^ 2 /
            (4 * γSq) + γSq))) = zetaSphSeq (k + 2) p c γSq u := by
        rw [discreteZetaSeq_succ, zetaSphSeq_succ]
        simp_rw [hc'cast, hinner_Z]; rfl
      refine ⟨⟨fun v ↦ ?_, ?_⟩, hZeq, fun F ↦ ?_⟩
      · have h1 := (ih v).1
        exact discreteZetaIntegrable_congr (fun _ ↦ gaussianReal 0 1) (fun l ↦ c' l.castSucc)
          (fun w ↦ by dsimp only; exact harg v w ▸ rfl) h1
      · simp_rw [hc'cast, hinner_Z]
        exact zetaSphSeq_step_integrable p c γSq hp hc0 hc_in hadm u
      · rw [discretePhiOpIter_succ, discretePhiOp_def, phiOpSph_succ, hZeq]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        dsimp only
        have hP : discretePhiOpIter (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) (fun i ↦ c' i.castSucc)
            (fun w ↦ Real.exp (c 0 * ((u + ∑ l : Fin (k + 2), sflBk p l.castSucc *
              Fin.snoc (α := fun _ ↦ ℝ) w v l) ^ 2 / (4 * γSq) + γSq)))
            (fun w ↦ F (u + ∑ l : Fin (k + 2), sflBk p l.castSucc *
              Fin.snoc (α := fun _ ↦ ℝ) w v l)) =
            phiOpSph (k + 1) p' c' γSq (u + sflBk p (Fin.last (k + 1)).castSucc * v) F := by
          simp_rw [harg v]; exact (ih v).2.2 F
        have hZ1 := hinner_Z v
        rw [← hc'cast,
          show c (Fin.last (k + 1 + 1)).castSucc / c (Fin.last (k + 1)).castSucc.castSucc =
          c (Fin.last (k + 1)).succ.castSucc / c (Fin.last (k + 1)).castSucc.castSucc from rfl]
        change (discreteZetaSeq (fun i ↦ gaussianReal 0 1) (fun i ↦ c' i.castSucc) _) ^ _ / _ * _ =
          _
        rw [hZ1, hP]

private lemma discrete_sph_out_eq :
    ∀ (r_out k : ℕ) (p c : Fin (k + 1 + r_out + 2) → ℝ) (γSq : ℝ) (_ : Antitone p)
      (_ : c 0 ≠ 0) (_ : ∀ l : Fin (k + 1 + r_out), c l.castSucc.succ ≠ 0)
      (_ : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) (u : ℝ),
      let p_in : Fin (k + 3) → ℝ := fun i ↦ p ⟨i.1, by omega⟩
      let c_in : Fin (k + 3) → ℝ := fun i ↦ c ⟨i.1, by omega⟩
      let m_out : Fin (r_out + 1) → ℝ := fun i ↦ c ⟨k + 1 + i.1, by omega⟩
      let Z_out : (Fin r_out → ℝ) → ℝ := fun v_out ↦
        zetaSphSeq (k + 1) p_in c_in γSq
          (u + ∑ l : Fin r_out, sflBk p ⟨k + 1 + l.1, by omega⟩ * v_out l)
      let G_out : (Fin r_out → ℝ) → ℝ := fun v_out ↦
        (phiOpSph (k + 1) p_in c_in γSq
          (u + ∑ l : Fin r_out, sflBk p ⟨k + 1 + l.1, by omega⟩ * v_out l) (barYOpt γSq)) ^ 2
      DiscreteZetaIntegrable (fun _ : Fin r_out ↦ gaussianReal 0 1) m_out Z_out ∧
      discreteZetaSeq (fun _ : Fin r_out ↦ gaussianReal 0 1) m_out Z_out =
        zetaSphSeq (k + 1 + r_out) p c γSq u ∧
      DiscretePhiIntegrable (fun _ : Fin r_out ↦ gaussianReal 0 1) m_out Z_out G_out ∧
      discretePhiOpIter (fun _ : Fin r_out ↦ gaussianReal 0 1) m_out Z_out G_out =
        ovlpQKernel p c γSq ⟨k, by omega⟩ u
  | 0, k, p, c, γSq, _, _, _, _, u => by
      dsimp only
      refine ⟨trivial, ?_, trivial, ?_⟩
      · rw [discreteZetaSeq_zero, Fin.sum_univ_zero, add_zero u]
      · rw [discretePhiOpIter_zero, Fin.sum_univ_zero, add_zero u,
          show (⟨k, by omega⟩ : Fin (k + 1 + 0)) = Fin.last k from Fin.ext rfl,
          ovlpQKernel_last]
  | r + 1, k, p, c, γSq, hp, hc0, hc_in, hadm, u => by
      dsimp only
      let p_step : Fin (k + 1 + r + 3) → ℝ := fun i ↦ p (Fin.cast (by omega) i)
      let c_step : Fin (k + 1 + r + 3) → ℝ := fun i ↦ c (Fin.cast (by omega) i)
      let p' : Fin (k + 1 + r + 2) → ℝ := fun i ↦ p_step i.castSucc
      let c' : Fin (k + 1 + r + 2) → ℝ := fun i ↦ c_step i.castSucc
      have hp_step : Antitone p_step := fun _ _ hij ↦ hp hij
      have hc0_step : c_step 0 ≠ 0 := hc0
      have hc_step_in : ∀ l : Fin (k + 1 + r + 1), c_step l.castSucc.succ ≠ 0 :=
        fun l ↦ hc_in (Fin.cast (by omega) l)
      have hadm_step : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p_step)
          (sflRdtInnerExp c_step) :=
        parisiThetaAdmissible_congr (by omega) (2 * γSq) p p_step c c_step
          (fun _ ↦ rfl) (fun _ ↦ rfl) hadm
      have hadm' := (parisiThetaAdmissible_shift (2 * γSq) p_step c_step hp_step hadm_step).1
      have hci : (⟨k + 1 + (Fin.last (r + 1)).1, by omega⟩ : Fin (k + 1 + (r + 1) + 2)) =
          Fin.cast (by omega) (Fin.last (k + 1 + r)).succ.castSucc := Fin.ext (by simp; omega)
      have hci' : (⟨k + 1 + (Fin.last r).castSucc.1, by omega⟩ : Fin (k + 1 + (r + 1) + 2)) =
          Fin.cast (by omega) (Fin.last (k + 1 + r)).castSucc.castSucc := Fin.ext (by simp)
      have hc_ratio : c ⟨k + 1 + (Fin.last (r + 1)).1, by omega⟩ /
          c ⟨k + 1 + (Fin.last r).castSucc.1, by omega⟩ =
          c_step (Fin.last (k + 1 + r)).succ.castSucc /
            c_step (Fin.last (k + 1 + r)).castSucc.castSucc := by
        rw [hci, hci']
      have harg (v : ℝ) (w : Fin r → ℝ) :
          u + ∑ l : Fin (r + 1), sflBk p ⟨k + 1 + l.1, by omega⟩ *
            Fin.snoc (α := fun _ ↦ ℝ) w v l =
            (u + sflBk p_step (Fin.last (k + 1 + r)).castSucc * v) +
              ∑ l : Fin r, sflBk p' ⟨k + 1 + l.1, by omega⟩ * w l := by
        rw [Fin.sum_univ_castSucc, ← add_assoc, add_right_comm u _ _]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have h1 : sflBk p ⟨k + 1 + (Fin.last r).1, by omega⟩ =
            sflBk p_step (Fin.last (k + 1 + r)).castSucc := by
          simp only [ProbabilityTheory.sflRdtB_def, p_step]; rfl
        rw [h1]; congr 2
      have hp_in_eq : (fun i : Fin (k + 3) ↦ p' ⟨i.1, by omega⟩) =
          fun i ↦ p ⟨i.1, by omega⟩ := rfl
      have hc_in_eq : (fun i : Fin (k + 3) ↦ c' ⟨i.1, by omega⟩) =
          fun i ↦ c ⟨i.1, by omega⟩ := rfl
      have hm_shift : (fun i : Fin (r + 1) ↦ c ⟨k + 1 + i.castSucc.1, by omega⟩) =
          fun i ↦ c' ⟨k + 1 + i.1, by omega⟩ := rfl
      have ih (v : ℝ) := discrete_sph_out_eq r k p' c' γSq (antitone_castSucc hp_step) hc0_step
        (fun l ↦ hc_step_in l.castSucc) hadm' (u + sflBk p_step (Fin.last (k + 1 + r)).castSucc * v)
      have hinner_Z (v : ℝ) :
          discreteZetaSeq (fun _ : Fin r ↦ gaussianReal 0 1)
            (fun i ↦ c' ⟨k + 1 + i.1, by omega⟩)
            (fun w ↦ zetaSphSeq (k + 1) (fun i ↦ p ⟨i.1, by omega⟩) (fun i ↦ c ⟨i.1, by omega⟩)
              γSq (u + ∑ l : Fin (r + 1), sflBk p ⟨k + 1 + l.1, by omega⟩ *
                Fin.snoc (α := fun _ ↦ ℝ) w v l)) =
          zetaSphSeq (k + 1 + r) p' c' γSq
            (u + sflBk p_step (Fin.last (k + 1 + r)).castSucc * v) := by
        simp_rw [harg v]; exact (ih v).2.1
      have hZ_rhs : zetaSphSeq (k + 1 + (r + 1)) p c γSq u =
          zetaSphSeq (k + 1 + r + 1) p_step c_step γSq u :=
        zetaSphSeq_congr (by omega) p p_step c c_step γSq u (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hZeq : discreteZetaSeq (fun _ : Fin (r + 1) ↦ gaussianReal 0 1)
          (fun i ↦ c ⟨k + 1 + i.1, by omega⟩)
          (fun v_out ↦ zetaSphSeq (k + 1) (fun i ↦ p ⟨i.1, by omega⟩)
            (fun i ↦ c ⟨i.1, by omega⟩) γSq
            (u + ∑ l : Fin (r + 1), sflBk p ⟨k + 1 + l.1, by omega⟩ * v_out l)) =
          zetaSphSeq (k + 1 + (r + 1)) p c γSq u := by
        rw [discreteZetaSeq_succ, hZ_rhs, zetaSphSeq_succ]
        simp_rw [hc_ratio, hm_shift, hinner_Z]; rfl
      have hinner_P (v : ℝ) :
          discretePhiOpIter (fun _ : Fin r ↦ gaussianReal 0 1)
            (fun i ↦ c' ⟨k + 1 + i.1, by omega⟩)
            (fun w ↦ zetaSphSeq (k + 1) (fun i ↦ p ⟨i.1, by omega⟩)
              (fun i ↦ c ⟨i.1, by omega⟩) γSq
              (u + ∑ l : Fin (r + 1), sflBk p ⟨k + 1 + l.1, by omega⟩ *
                Fin.snoc (α := fun _ ↦ ℝ) w v l))
            (fun w ↦ (phiOpSph (k + 1) (fun i ↦ p ⟨i.1, by omega⟩)
              (fun i ↦ c ⟨i.1, by omega⟩) γSq
              (u + ∑ l : Fin (r + 1), sflBk p ⟨k + 1 + l.1, by omega⟩ *
                Fin.snoc (α := fun _ ↦ ℝ) w v l) (barYOpt γSq)) ^ 2) =
          ovlpQKernel p' c' γSq ⟨k, by omega⟩
            (u + sflBk p_step (Fin.last (k + 1 + r)).castSucc * v) := by
        simp_rw [harg v, ← hp_in_eq, ← hc_in_eq]; exact (ih v).2.2.2
      obtain ⟨hm_k, C_k, hC_k, hbd_k⟩ := ovlpQKernel_meas_quad_bound p' c' γSq
        (antitone_castSucc hp_step) hc0_step (fun l ↦ hc_step_in l.castSucc) hadm' ⟨k, by omega⟩
      have hstep_int := (phiOpSph_step_int_quad_bound p_step c_step γSq hp_step hc0_step
        hc_step_in hadm_step hm_k hC_k hbd_k).2.1 u
      refine ⟨⟨fun v ↦ ?_, ?_⟩, hZeq, ⟨fun v ↦ ?_, ?_⟩, ?_⟩
      · rw [hm_shift, ← hp_in_eq, ← hc_in_eq]; simpa only [harg v] using (ih v).1
      · simp_rw [hc_ratio, hm_shift, hinner_Z]
        exact zetaSphSeq_step_integrable p_step c_step γSq hp_step hc0_step hc_step_in hadm_step u
      · rw [hm_shift, ← hp_in_eq, ← hc_in_eq]; simpa only [harg v] using (ih v).2.2.1
      · simp_rw [hc_ratio, hm_shift, hinner_Z, hZeq, hZ_rhs, hinner_P]
        exact hstep_int
      · have hker_cast : ovlpQKernel p c γSq ⟨k, by omega⟩ u =
            ovlpQKernel p_step c_step γSq ⟨k, by omega⟩ u :=
          ovlpQKernel_congr (by omega) p p_step c c_step γSq ⟨k, by omega⟩ ⟨k, by omega⟩ u
            (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
        rw [discretePhiOpIter_succ, discretePhiOp_def, hZeq, hZ_rhs, hker_cast,
          show (⟨k, by omega⟩ : Fin (k + 1 + r + 1)) = (⟨k, by omega⟩ : Fin (k + 1 + r)).castSucc
            from rfl,
          ovlpQKernel_castSucc]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        simp_rw [hc_ratio, hm_shift, hinner_Z, hinner_P]; rfl

/-- Exact finite-dimension spherical Gibbs overlap identity (`eq:thm3eq7a1`–`eq:ovlpeq2`):
for all `m, n : ℕ`, admissible `(p, q, c)`, and admissible `γSq`, the `m`-dimensional quadratic
spherical overlap `sphQuadOverlapY m n d p c γSq j` equals
`((m : ℝ) / n) * ovlpQFormula 1 d p c γSq j`. -/
theorem sphQuadOverlapY_eq_ovlpQFormula (m n : ℕ) {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) {γSq : ℝ}
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) (j : Fin d) :
    sphQuadOverlapY m n d p c γSq j = ((m : ℝ) / n) * ovlpQFormula 1 d p c γSq j := by
  let k : ℕ := j.1; let r_out : ℕ := d - 1 - j.1
  have hd : k + 1 + r_out = d := by omega
  let p_d : Fin (k + 1 + r_out + 2) → ℝ := fun i ↦ p (Fin.cast (by omega) i)
  let c_d : Fin (k + 1 + r_out + 2) → ℝ := fun i ↦ c (Fin.cast (by omega) i)
  have hp_d : Antitone p_d := fun a b hab ↦ h.2.2.1 hab
  have hc0 : c_d 0 ≠ 0 := by rw [show c_d 0 = c 0 from rfl, h.2.2.2.2.2.2.1]; exact one_ne_zero
  have hc_d_in : ∀ l : Fin (k + 1 + r_out), c_d l.castSucc.succ ≠ 0 :=
    fun l ↦ (h.c_inner_pos ⟨l.1, by omega⟩).ne'
  have hadm_d : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p_d) (sflRdtInnerExp c_d) :=
    parisiThetaAdmissible_congr hd.symm (2 * γSq) p p_d c c_d (fun _ ↦ rfl) (fun _ ↦ rfl) hadm
  rw [ovlpQFormula_congr hd.symm 1 p p_d c c_d γSq j ⟨k, by omega⟩ (fun _ ↦ rfl) (fun _ ↦ rfl) rfl]
  let μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let μ1 : Measure ℝ := gaussianReal 0 1
  let p_in : Fin (k + 3) → ℝ := fun i ↦ p_d ⟨i.1, by omega⟩
  let c_in : Fin (k + 3) → ℝ := fun i ↦ c_d ⟨i.1, by omega⟩
  have hadm_in := parisiThetaAdmissible_take r_out k hp_d hadm_d
  have hp_in : Antitone p_in := fun a b hab ↦ hp_d hab
  have hc_in_nz : ∀ l : Fin (k + 1), c_in l.castSucc.succ ≠ 0 :=
    fun l ↦ hc_d_in ⟨l.1, by omega⟩
  let m_in : Fin (k + 2) → ℝ := fun l ↦ c ⟨l.1, by omega⟩
  let m_out : Fin (r_out + 1) → ℝ := fun i ↦ c ⟨j.1 + 1 + i.1, by omega⟩
  let b_seq : Fin (j.1 + 1 + r_out + 1) → ℝ := fun l ↦ sflBk p (Fin.cast (by omega) l)
  have hb_last : b_seq (Fin.last (j.1 + 1 + r_out)) = sflBk p_d (Fin.last (k + 1 + r_out)) := by
    simp only [b_seq, p_d, ProbabilityTheory.sflRdtB_def]; rfl
  have hb_in (l : Fin (k + 1)) : b_seq (Fin.castAdd r_out l).castSucc = sflBk p_in l.castSucc := by
    simp only [b_seq, p_in, p_d, ProbabilityTheory.sflRdtB_def]; rfl
  have hb_out (l : Fin r_out) :
      b_seq (Fin.natAdd (j.1 + 1) l).castSucc = sflBk p_d ⟨k + 1 + l.1, by omega⟩ := by
    simp only [b_seq, p_d, ProbabilityTheory.sflRdtB_def]; rfl
  have hpt (u_out : Fin m → ℝ) :
      let pack (v_out : Fin r_out → Fin m → ℝ) (v_in : Fin (j.1 + 1) → Fin m → ℝ) :=
        Fin.snoc (α := fun _ ↦ Fin m → ℝ) (Fin.append v_in v_out) u_out
      let Z_sph (u : Fin (j.1 + 1 + r_out + 1) → Fin m → ℝ) : ℝ := ∏ i : Fin m,
        Real.exp (c 0 * ((∑ l : Fin (j.1 + 1 + r_out + 1), b_seq l * u l i) ^ 2 /
          (4 * γSq) + γSq))
      discretePhiOpIter (fun _ : Fin r_out ↦ μm) m_out
        (fun v_out ↦ discreteZetaSeq (fun _ : Fin (j.1 + 1) ↦ μm) m_in
          (fun v_in ↦ Z_sph (pack v_out v_in)))
        (fun v_out ↦ ∑ i : Fin m,
          (discretePhiOpIter (fun _ : Fin (j.1 + 1) ↦ μm) m_in
            (fun v_in ↦ Z_sph (pack v_out v_in))
            (fun v_in ↦ barYOpt γSq (∑ l, b_seq l * pack v_out v_in l i))) ^ 2) =
      ∑ i : Fin m, ovlpQKernel p_d c_d γSq ⟨k, by omega⟩
        (sflBk p_d (Fin.last (k + 1 + r_out)) * u_out i) := by
    intro pack Z_sph
    let u_base (v_out : Fin r_out → Fin m → ℝ) (i : Fin m) : ℝ :=
      sflBk p_d (Fin.last (k + 1 + r_out)) * u_out i +
        ∑ l : Fin r_out, sflBk p_d ⟨k + 1 + l.1, by omega⟩ * v_out l i
    let Z_j (v_out : Fin r_out → Fin m → ℝ) (i : Fin m) (w : Fin (k + 1) → ℝ) : ℝ :=
      Real.exp (c 0 * ((u_base v_out i + ∑ l : Fin (k + 1), sflBk p_in l.castSucc * w l) ^ 2 /
        (4 * γSq) + γSq))
    have harg_all v_out v_in i :
        ∑ l : Fin (j.1 + 1 + r_out + 1), b_seq l * pack v_out v_in l i =
          u_base v_out i + ∑ l : Fin (k + 1), sflBk p_in l.castSucc * v_in l i := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
      simp only [pack, Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left, Fin.append_right]
      dsimp only [u_base]; simp_rw [hb_last, hb_in, hb_out]; ring
    have hZ_split v_out : (fun v_in ↦ Z_sph (pack v_out v_in)) =
        fun v_in ↦ ∏ i : Fin m, Z_j v_out i (fun l ↦ v_in l i) :=
      funext fun v_in ↦ Finset.prod_congr rfl fun i _ ↦ by dsimp only [Z_j]; rw [harg_all]
    have hint_in_1d v_out i := discrete_sph_in_eq k p_in c_in γSq hp_in hc0 hc_in_nz hadm_in
      (u_base v_out i)
    have hint_out_1d i := discrete_sph_out_eq r_out k p_d c_d γSq hp_d hc0 hc_d_in hadm_d
      (sflBk p_d (Fin.last (k + 1 + r_out)) * u_out i)
    have hZ_out_prod : (fun v_out ↦ discreteZetaSeq (fun _ : Fin (k + 1) ↦ μm) m_in
        (fun v_in ↦ Z_sph (pack v_out v_in))) =
        fun v_out ↦ ∏ i : Fin m, zetaSphSeq (k + 1) p_in c_in γSq (u_base v_out i) :=
      funext fun v_out ↦ by
        rw [hZ_split v_out, discreteZetaSeq_pi_prod (fun _ ↦ μ1) m_in (Z_j v_out)
          (fun _ _ ↦ (Real.exp_pos _).le)]
        exact Finset.prod_congr rfl fun i _ ↦ (hint_in_1d v_out i).2.1
    have hphi_in_eq v_out i : discretePhiOpIter (fun _ : Fin (k + 1) ↦ μm) m_in
        (fun v_in ↦ Z_sph (pack v_out v_in))
        (fun v_in ↦ barYOpt γSq (∑ l, b_seq l * pack v_out v_in l i)) =
        phiOpSph (k + 1) p_in c_in γSq (u_base v_out i) (barYOpt γSq) := by
      rw [hZ_split v_out]; simp_rw [harg_all v_out]
      exact (discretePhiOpIter_pi_single (fun _ ↦ μ1) m_in (Z_j v_out) i _
        (fun _ _ ↦ Real.exp_pos _) (fun j' ↦ (hint_in_1d v_out j').1)).trans
        ((hint_in_1d v_out i).2.2 (barYOpt γSq))
    have hZ_sph_pos := (zetaSphSeq_pos_meas (k + 1) p_in c_in γSq hp_in hc0 hc_in_nz hadm_in).2
    let Z_out_j (i : Fin m) (w : Fin r_out → ℝ) := zetaSphSeq (k + 1) p_in c_in γSq
      (sflBk p_d (Fin.last (k + 1 + r_out)) * u_out i +
        ∑ l : Fin r_out, sflBk p_d ⟨k + 1 + l.1, by omega⟩ * w l)
    have hphi_out_int (i : Fin m) : DiscretePhiIntegrable (fun _ : Fin r_out ↦ μm) m_out
        (fun v_out ↦ discreteZetaSeq (fun _ : Fin (k + 1) ↦ μm) m_in
          (fun v_in ↦ Z_sph (pack v_out v_in)))
        (fun v_out ↦ (discretePhiOpIter (fun _ : Fin (k + 1) ↦ μm) m_in
          (fun v_in ↦ Z_sph (pack v_out v_in))
          (fun v_in ↦ barYOpt γSq (∑ l, b_seq l * pack v_out v_in l i))) ^ 2) := by
      simp_rw [hZ_out_prod, hphi_in_eq]
      exact discretePhiIntegrable_pi_single (fun _ ↦ μ1) m_out Z_out_j i
        (fun w ↦ (phiOpSph (k + 1) p_in c_in γSq
          (sflBk p_d (Fin.last (k + 1 + r_out)) * u_out i +
            ∑ l : Fin r_out, sflBk p_d ⟨k + 1 + l.1, by omega⟩ * w l) (barYOpt γSq)) ^ 2)
        (fun _ _ ↦ hZ_sph_pos _) (fun j' ↦ (hint_out_1d j').1) (hint_out_1d i).2.2.1
    rw [discretePhiOpIter_sum (fun _ ↦ μm) m_out Finset.univ _ fun i _ ↦ hphi_out_int i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hZ_out_prod, hphi_in_eq]
    exact (discretePhiOpIter_pi_single (fun _ ↦ μ1) m_out Z_out_j i _
      (fun _ _ ↦ hZ_sph_pos _) (fun j' ↦ (hint_out_1d j').1)).trans (hint_out_1d i).2.2.2
  rw [sphQuadOverlapY]
  have hint_eq : (∫ u_out : Fin m → ℝ,
      discretePhiOpIter (fun _ : Fin r_out ↦ μm) m_out
        (fun v_out ↦ discreteZetaSeq (fun _ : Fin (j.1 + 1) ↦ μm) m_in
          (fun v_in ↦ ∏ i : Fin m, Real.exp (c 0 *
            ((∑ l, b_seq l * Fin.snoc (α := fun _ ↦ Fin m → ℝ)
              (Fin.append v_in v_out) u_out l i) ^ 2 / (4 * γSq) + γSq))))
        (fun v_out ↦ ∑ i : Fin m,
          (discretePhiOpIter (fun _ : Fin (j.1 + 1) ↦ μm) m_in
            (fun v_in ↦ ∏ i' : Fin m, Real.exp (c 0 *
              ((∑ l, b_seq l * Fin.snoc (α := fun _ ↦ Fin m → ℝ)
                (Fin.append v_in v_out) u_out l i') ^ 2 / (4 * γSq) + γSq)))
            (fun v_in ↦ barYOpt γSq (∑ l, b_seq l * Fin.snoc (α := fun _ ↦ Fin m → ℝ)
              (Fin.append v_in v_out) u_out l i))) ^ 2) ∂μm) =
      ∫ u_out : Fin m → ℝ, ∑ i : Fin m, ovlpQKernel p_d c_d γSq ⟨k, by omega⟩
        (sflBk p_d (Fin.last (k + 1 + r_out)) * u_out i) ∂μm :=
    integral_congr_ae (ae_of_all _ hpt)
  change (n : ℝ)⁻¹ * _ = _
  rw [show (∫ u_out : Fin m → ℝ, _ ∂μm) = ∫ u_out : Fin m → ℝ, ∑ i : Fin m,
      ovlpQKernel p_d c_d γSq ⟨k, by omega⟩ (sflBk p_d (Fin.last (k + 1 + r_out)) * u_out i) ∂μm
    from hint_eq]
  obtain ⟨hkm, C_ker, hC_ker, hkbd⟩ := ovlpQKernel_meas_quad_bound p_d c_d γSq hp_d hc0 hc_d_in
    hadm_d ⟨k, by omega⟩
  have hsq_gauss : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hint_ker : Integrable (fun z : ℝ ↦ ovlpQKernel p_d c_d γSq ⟨k, by omega⟩
      (sflBk p_d (Fin.last (k + 1 + r_out)) * z)) (gaussianReal 0 1) := by
    refine (((integrable_const (1 : ℝ)).add
        (hsq_gauss.const_mul (sflBk p_d (Fin.last (k + 1 + r_out)) ^ 2))).const_mul C_ker).mono'
      ((hkm.comp (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hkbd _).trans (le_of_eq (by simp only [Pi.add_apply]; ring))
  rw [integral_finsetSum Finset.univ fun i _ ↦ (integral_eval_pi hint_ker i).1]
  simp_rw [(integral_eval_pi hint_ker _).2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ovlpQFormula_def, one_mul]
  rw [show Fin.last (k + 1 + r_out) = Fin.last _ from rfl]; ring

/-- Asymptotic spherical overlap convergence (`eq:ovlpeq2`): whenever `(m n : ℝ) / n → α`, the
finite-dimension quadratic spherical overlap `sphQuadOverlapY (m n) n d p c γSq j` converges to
`ovlpQFormula α d p c γSq j`. -/
theorem tendsto_sphQuadOverlapY_ovlpQFormula {d : ℕ} (m : ℕ → ℕ) {α : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 α))
    {p q c : Fin (d + 2) → ℝ} (h : HasSflRdtAdmissibleParams d p q c) {γSq : ℝ}
    (hadm : ParisiThetaAdmissible (2 * γSq) (sflRdtInnerB p) (sflRdtInnerExp c)) (j : Fin d) :
    Tendsto (fun n : ℕ ↦ sphQuadOverlapY (m n) n d p c γSq j) atTop
      (𝓝 (ovlpQFormula α d p c γSq j)) := by
  simp_rw [sphQuadOverlapY_eq_ovlpQFormula _ _ h hadm j]
  rw [show ovlpQFormula α d p c γSq j = α * ovlpQFormula 1 d p c γSq j by
    rw [ovlpQFormula_def, ovlpQFormula_def, one_mul]]
  exact hm.mul_const _

end Papers.arxiv_2312_00071
