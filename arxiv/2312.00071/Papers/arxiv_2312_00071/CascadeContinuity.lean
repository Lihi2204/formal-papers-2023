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

public import Papers.arxiv_2312_00071.AlgebraicDecoupling

import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Binary Cascade Scaling, Small-Exponent Collapse, and Dual Convergence

Under standard Lean axioms, this module formalizes the analytic scaling and convergence bridges
of Section 3 of Stojnic (*Studying Hopfield models via fully lifted random duality theory*,
`arXiv:2312.00071v1`):
- `parisiCascadeIntegrable_binCoordInner` and `integrable_parisiCascadeSeq_binCoordInner`:
  recursive Parisi exponential integrability and outer Gaussian integrability of the binary
  coordinate observable `|c_{r+1} z_{out} + ∑_{l=1}^{r-1} c_{r+1-l} v_l|`;
- `inv_nat_mul_sflRdtPhi_bin_eq`: exact `n` cancellation
  `n⁻¹ * sflRdtPhi d m n c (∑_{i=1}^n D_i^{(bin)}) = phiBin d q c`;
- `sflRdtDual_hopfield_eq`, `tendsto_barPsiRd_alpha`, and `tendsto_sflRdtDual_hopfield`: exact
  binary-spherical splitting of `sflRdtDual` and `n → ∞` convergence (`m / n → α`) to `barPsiRd`.
- `tendsto_phiBin_r1_nhdsGT_zero`: small-`c₂` convergence
  `phiBin 1 ![1, q₂, 0] ![1, c₂, 0] → √(2 / π)` as `c₂ → 0⁺` for every `q₂ ∈ [0, 1]`.

## Main declarations

- `Papers.«arxiv-2312.00071».binCoordInner`,
  `Papers.«arxiv-2312.00071».parisiCascadeIntegrable_binCoordInner`,
  `Papers.«arxiv-2312.00071».integrable_parisiCascadeSeq_binCoordInner`,
  `Papers.«arxiv-2312.00071».inv_nat_mul_sflRdtPhi_bin_eq`.
- `Papers.«arxiv-2312.00071».sflRdtDual_hopfield_eq`,
  `Papers.«arxiv-2312.00071».tendsto_barPsiRd_alpha`,
  `Papers.«arxiv-2312.00071».tendsto_sflRdtDual_hopfield`.
- `Papers.«arxiv-2312.00071».integral_gaussianReal_abs_linear_comb`,
  `Papers.«arxiv-2312.00071».tendsto_phiBin_r1_nhdsGT_zero`.

## Source correspondence

- `hopflrdt.tex` (`arXiv:2312.00071v1`, `\label{sec:prac}`):
  `\label{eq:prac6}`, `\label{eq:prac12a}`, `\label{eq:prac13}`, `\label{eq:prac19}`,
  `\label{eq:prac20}`, `\label{eq:negprac12a}`, `\label{eq:negprac13}`, `\label{eq:negprac19}`,
  `\label{eq:negprac20}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Binary coordinate cascade integrability and exact `n`-scaling (`eq:prac6`) -/

/-- Single-coordinate binary cascade integrand as a function of outer Gaussian `z_out` and inner
Gaussian vector `v : Fin d → ℝ`. -/
@[expose] def binCoordInner (d : ℕ) (q : Fin (d + 2) → ℝ) (z_out : ℝ) (v : Fin d → ℝ) : ℝ :=
  |sflCk q (Fin.last d) * z_out + ∑ l : Fin d, sflCk q (Fin.rev l).castSucc * v l|

lemma binCoordInner_def (d : ℕ) (q : Fin (d + 2) → ℝ) (z_out : ℝ) (v : Fin d → ℝ) :
    binCoordInner d q z_out v =
      |sflCk q (Fin.last d) * z_out + ∑ l : Fin d, sflCk q (Fin.rev l).castSucc * v l| := rfl

lemma continuous_binCoordInner (d : ℕ) (q : Fin (d + 2) → ℝ) (z_out : ℝ) :
    Continuous (binCoordInner d q z_out) := by
  unfold binCoordInner
  fun_prop

lemma binCoordInner_nonneg (d : ℕ) (q : Fin (d + 2) → ℝ) (z_out : ℝ) (v : Fin d → ℝ) :
    0 ≤ binCoordInner d q z_out v :=
  abs_nonneg _

lemma binCoordInner_le_abs_sum (d : ℕ) (q : Fin (d + 2) → ℝ) (z_out : ℝ) (v : Fin d → ℝ) :
    binCoordInner d q z_out v ≤
      |sflCk q (Fin.last d)| * |z_out| +
        ∑ l : Fin d, |sflCk q (Fin.rev l).castSucc| * |v l| := by
  rw [binCoordInner_def]
  calc |sflCk q (Fin.last d) * z_out + ∑ l : Fin d, sflCk q (Fin.rev l).castSucc * v l|
      ≤ |sflCk q (Fin.last d) * z_out| +
          |∑ l : Fin d, sflCk q (Fin.rev l).castSucc * v l| := abs_add_le _ _
    _ ≤ |sflCk q (Fin.last d)| * |z_out| +
          ∑ l : Fin d, |sflCk q (Fin.rev l).castSucc * v l| := by
        rw [abs_mul]
        exact add_le_add_right
          (Finset.abs_sum_le_sum_abs (fun l : Fin d ↦ sflCk q (Fin.rev l).castSucc * v l)
            Finset.univ) _
    _ = |sflCk q (Fin.last d)| * |z_out| +
          ∑ l : Fin d, |sflCk q (Fin.rev l).castSucc| * |v l| := by
        simp only [abs_mul]

private lemma integrable_exp_mul_abs_gaussianReal_std (t : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (t * |u|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t))).mono'
    (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [Real.exp_pos (-t * u)]
  · rw [abs_of_nonpos hu, mul_neg, ← neg_mul]
    linarith [Real.exp_pos (t * u)]

private lemma parisiCascadeSeq_coord_sum_aux :
    ∀ {d : ℕ} (m : Fin d → ℝ) (_ : ∀ l, m l ≠ 0) (g : Fin d → ℝ → ℝ)
      (_ : ∀ l, Integrable (fun x : ℝ ↦ Real.exp (m l * g l x)) (gaussianReal 0 1)),
      ParisiCascadeIntegrable (fun _ : Fin d ↦ gaussianReal 0 1) m
          (fun v : Fin d → ℝ ↦ ∑ l : Fin d, g l (v l)) ∧
        parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m
            (fun v : Fin d → ℝ ↦ ∑ l : Fin d, g l (v l)) =
          ∑ l : Fin d, parisiLogMoment (gaussianReal 0 1) (m l) (g l)
  | 0, _, _, _, _ => ⟨trivial, by simp⟩
  | d + 1, m, hm, g, hg => by
      let m' := fun i : Fin d ↦ m i.succ
      let g' := fun i : Fin d ↦ g i.succ
      have ih := parisiCascadeSeq_coord_sum_aux m' (fun i ↦ hm i.succ) g' (fun i ↦ hg i.succ)
      have hsplit (u : ℝ) :
          (fun w : Fin d → ℝ ↦
            ∑ l : Fin (d + 1), g l (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) u w l)) =
            fun w : Fin d → ℝ ↦ (∑ i : Fin d, g' i (w i)) + g 0 u := by
        ext w
        rw [Fin.sum_univ_succ, Fin.cons_zero, add_comm]
        rfl
      have hadd (u : ℝ) := parisiCascadeSeq_add_const
        (fun _ : Fin d ↦ gaussianReal 0 1) m' (fun i ↦ hm i.succ) ih.1 (g 0 u)
      have hadd_int (u : ℝ) := parisiCascadeIntegrable_add_const
        (fun _ : Fin d ↦ gaussianReal 0 1) m' (fun i ↦ hm i.succ) ih.1 (g 0 u)
      have hint_u : Integrable (fun u : ℝ ↦ Real.exp (m 0 *
          parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m'
            (fun w ↦ ∑ l : Fin (d + 1),
              g l (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) u w l)))) (gaussianReal 0 1) := by
        rw [show (fun u : ℝ ↦ Real.exp (m 0 *
            parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m'
              (fun w ↦ ∑ l : Fin (d + 1),
                g l (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) u w l)))) =
            fun u : ℝ ↦ Real.exp (m 0 * g 0 u) *
              Real.exp (m 0 * parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m'
                (fun w ↦ ∑ i : Fin d, g' i (w i))) by
          ext u; rw [hsplit u, hadd u, mul_add, add_comm, Real.exp_add]]
        exact (hg 0).mul_const _
      refine ⟨⟨fun u ↦ by dsimp only; rw [hsplit u]; exact hadd_int u, hint_u⟩, ?_⟩
      rw [parisiCascadeSeq_succ, Fin.sum_univ_succ]
      simp_rw [hsplit]
      rw [show (fun u : ℝ ↦ parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m'
          (fun w ↦ (∑ i : Fin d, g' i (w i)) + g 0 u)) =
        fun u ↦ g 0 u + parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m'
          (fun w ↦ ∑ i : Fin d, g' i (w i)) from funext fun u ↦ by rw [hadd u, add_comm]]
      rw [parisiLogMoment_add_const (hm 0) (hg 0), ih.2, add_comm]

/-- Recursive Parisi exponential integrability of `binCoordInner d q z_out` for any `m > 0`. -/
theorem parisiCascadeIntegrable_binCoordInner (d : ℕ) (q : Fin (d + 2) → ℝ)
    {m : Fin d → ℝ} (hm : ∀ l, 0 < m l) (z_out : ℝ) :
    ParisiCascadeIntegrable (fun _ : Fin d ↦ gaussianReal 0 1) m (binCoordInner d q z_out) := by
  have hm_ne : ∀ l, m l ≠ 0 := fun l ↦ (hm l).ne'
  let g : Fin d → ℝ → ℝ := fun l x ↦ |sflCk q (Fin.rev l).castSucc| * |x|
  have hg (l : Fin d) : Integrable (fun x : ℝ ↦ Real.exp (m l * g l x)) (gaussianReal 0 1) := by
    have hrew : (fun x : ℝ ↦ Real.exp (m l * g l x)) =
        fun x ↦ Real.exp ((m l * |sflCk q (Fin.rev l).castSucc|) * |x|) := by
      ext x; dsimp only [g]; ring_nf
    rw [hrew]
    exact integrable_exp_mul_abs_gaussianReal_std _
  have hsum_int : ParisiCascadeIntegrable (fun _ : Fin d ↦ gaussianReal 0 1) m
      (fun v : Fin d → ℝ ↦ ∑ l : Fin d, g l (v l)) :=
    (parisiCascadeSeq_coord_sum_aux m hm_ne g hg).1
  have hub_int := parisiCascadeIntegrable_add_const
    (fun _ : Fin d ↦ gaussianReal 0 1) m hm_ne hsum_int (|sflCk q (Fin.last d)| * |z_out|)
  refine parisiCascadeIntegrable_of_le (fun _ : Fin d ↦ gaussianReal 0 1) m hm
    (continuous_binCoordInner d q z_out).measurable (fun v ↦ ?_) hub_int
  linarith [binCoordInner_le_abs_sum d q z_out v]

/-- Outer Gaussian integrability of `z_out ↦ parisiCascadeSeq ... (binCoordInner d q z_out)`. -/
theorem integrable_parisiCascadeSeq_binCoordInner (d : ℕ) (q : Fin (d + 2) → ℝ)
    {m : Fin d → ℝ} (hm : ∀ l, 0 < m l) :
    Integrable (fun z_out : ℝ ↦
      parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m (binCoordInner d q z_out))
      (gaussianReal 0 1) := by
  have hm_ne : ∀ l, m l ≠ 0 := fun l ↦ (hm l).ne'
  let g : Fin d → ℝ → ℝ := fun l x ↦ |sflCk q (Fin.rev l).castSucc| * |x|
  have hg (l : Fin d) : Integrable (fun x : ℝ ↦ Real.exp (m l * g l x)) (gaussianReal 0 1) := by
    have hrew : (fun x : ℝ ↦ Real.exp (m l * g l x)) =
        fun x ↦ Real.exp ((m l * |sflCk q (Fin.rev l).castSucc|) * |x|) := by
      ext x; dsimp only [g]; ring_nf
    rw [hrew]
    exact integrable_exp_mul_abs_gaussianReal_std _
  let C : ℝ := ∑ l : Fin d, parisiLogMoment (gaussianReal 0 1) (m l) (g l)
  have hsum_aux := parisiCascadeSeq_coord_sum_aux m hm_ne g hg
  have hdom : Integrable (fun z_out : ℝ ↦ |sflCk q (Fin.last d)| * |z_out| + C)
      (gaussianReal 0 1) :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _).add (integrable_const C)
  have hm_meas : Measurable (fun z_out : ℝ ↦
      parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m (binCoordInner d q z_out)) := by
    refine measurable_parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m
      (F := fun p : ℝ × (Fin d → ℝ) ↦ binCoordInner d q p.1 p.2) ?_
    unfold binCoordInner
    fun_prop
  refine hdom.mono' hm_meas.aestronglyMeasurable (ae_of_all _ fun z_out ↦ ?_)
  have hnonneg : 0 ≤ parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m
      (binCoordInner d q z_out) := by
    refine le_trans (le_of_eq (parisiCascadeSeq_const
      (fun _ : Fin d ↦ gaussianReal 0 1) m hm_ne 0).symm) ?_
    exact parisiCascadeSeq_mono (fun _ : Fin d ↦ gaussianReal 0 1) m hm
      (binCoordInner_nonneg d q z_out)
      (parisiCascadeIntegrable_const _ m hm_ne 0)
      (parisiCascadeIntegrable_binCoordInner d q hm z_out)
  have hub_z := parisiCascadeIntegrable_add_const
    (fun _ : Fin d ↦ gaussianReal 0 1) m hm_ne hsum_aux.1 (|sflCk q (Fin.last d)| * |z_out|)
  have hle : parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m (binCoordInner d q z_out) ≤
      |sflCk q (Fin.last d)| * |z_out| + C := by
    calc parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m (binCoordInner d q z_out)
        ≤ parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) m
            (fun v ↦ (∑ l : Fin d, g l (v l)) + |sflCk q (Fin.last d)| * |z_out|) :=
          parisiCascadeSeq_mono (fun _ : Fin d ↦ gaussianReal 0 1) m hm
            (fun v ↦ by linarith [binCoordInner_le_abs_sum d q z_out v])
            (parisiCascadeIntegrable_binCoordInner d q hm z_out) hub_z
      _ = |sflCk q (Fin.last d)| * |z_out| + C := by
          rw [parisiCascadeSeq_add_const _ m hm_ne hsum_aux.1, hsum_aux.2]
          dsimp only [C]
          ring
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hle

/-- Exact `n` cancellation in the binary Parisi cascade functional: for `n ≥ 1` and admissible
`(p, q, c)`, `n⁻¹ * sflRdtPhi d m n c (∑_{i=1}^n D_i^{(bin)}) = phiBin d q c`. -/
theorem inv_nat_mul_sflRdtPhi_bin_eq {d m n : ℕ} (hn : 0 < n)
    {p q c : Fin (d + 2) → ℝ} (h : HasSflRdtAdmissibleParams d p q c) :
    (n : ℝ)⁻¹ * sflRdtPhi d m n c
        (fun u ↦ ∑ i : Fin n, sflD0BinCoord d q (fun k ↦ (u k).2 i)) =
      phiBin d q c := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := inferInstance
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hslice (h_out : Fin n → ℝ) :
      parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (sflRdtInnerExp c)
        (fun v ↦ ∑ i : Fin n, sflD0BinCoord d q
          (fun k ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) h_out k i)) =
      ∑ i : Fin n, parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1)
        (sflRdtInnerExp c) (binCoordInner d q (h_out i)) := by
    have hfun : (fun v : Fin d → Fin n → ℝ ↦ ∑ i : Fin n, sflD0BinCoord d q
          (fun k ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) h_out k i)) =
        fun v ↦ ∑ i : Fin n, binCoordInner d q (h_out i) (fun l ↦ v l i) := by
      ext v
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sflD0BinCoord_def, binCoordInner_def, Fin.sum_univ_castSucc, Fin.snoc_last]
      congr 1
      rw [add_comm]
      congr 1
      refine Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
      simp [Fin.snoc_castSucc]
    rw [hfun]
    exact parisiCascadeSeq_pi_sum (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
      (ProbabilityTheory.sflRdtInnerExp_ne_zero h)
      (fun i (v : Fin d → ℝ) ↦ binCoordInner d q (h_out i) v)
      (fun i ↦ parisiCascadeIntegrable_binCoordInner d q
        (ProbabilityTheory.sflRdtInnerExp_pos h) (h_out i))
  have hm_meas : Measurable (fun z_out : ℝ ↦
      parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
        (binCoordInner d q z_out)) := by
    refine measurable_parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
      (F := fun p : ℝ × (Fin d → ℝ) ↦ binCoordInner d q p.1 p.2) ?_
    unfold binCoordInner
    fun_prop
  have hint_i (i : Fin n) : Integrable (fun u_out : Fin n → ℝ ↦
      parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1)
        (sflRdtInnerExp c) (binCoordInner d q (u_out i)))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    ((measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp
      hm_meas.aestronglyMeasurable).mpr
      (integrable_parisiCascadeSeq_binCoordInner d q (ProbabilityTheory.sflRdtInnerExp_pos h))
  rw [sflRdtPhi_snd_eq h (fun w ↦ ∑ i : Fin n, sflD0BinCoord d q (fun k ↦ w k i))]
  simp_rw [hslice]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hterm (i : Fin n) :
      (∫ h_out : Fin n → ℝ, parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1)
          (sflRdtInnerExp c) (binCoordInner d q (h_out i))
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) = phiBin d q c := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    calc (∫ h_out : Fin n → ℝ, parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1)
            (sflRdtInnerExp c) (binCoordInner d q (h_out i))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
        = ∫ y : ℝ, parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1)
            (sflRdtInnerExp c) (binCoordInner d q y)
          ∂(Measure.map (Function.eval i) (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) :=
          (integral_map hmp.measurable.aemeasurable hm_meas.aestronglyMeasurable).symm
      _ = phiBin d q c := by
          rw [hmp.map_eq]
          rfl
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_pos.ne']

/-! ### 2. `n → ∞` convergence of `sflRdtDual` to `barPsiRd` (`eq:prac13`, `eq:negprac13`) -/

/-- Continuity of `α ↦ barPsiRd α d p q c γSq s` for fixed `(d, p, q, c, γSq, s)`. -/
lemma continuous_barPsiRd_alpha (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ) :
    Continuous (fun α : ℝ ↦ barPsiRd α d p q c γSq s) := by
  have hq (β : ℝ) : sflRdtSphQuad β d p c γSq s =
      s * γSq + β * (parisiThetaLogSum (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c) +
        p (Fin.castSucc (Fin.last d)) /
          (2 * parisiThetaSeq (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c))) := rfl
  have heq : (fun α : ℝ ↦ barPsiRd α d p q c γSq s) = fun α : ℝ ↦
      (1 / 2 : ℝ) *
          (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
        phiBin d q c - s * γSq - α * (sflRdtSphQuad 1 d p c γSq s - s * γSq) := by
    ext α
    rw [barPsiRd_def, hq α, hq 1]
    ring
  rw [heq]
  fun_prop

/-- Convergence of `barPsiRd (m n / n) d p q c γSq s` to `barPsiRd α d p q c γSq s` whenever
`(m n : ℝ) / n → α`. -/
theorem tendsto_barPsiRd_alpha {m : ℕ → ℕ} {α : ℝ}
    (hα : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ) :
    Tendsto (fun n : ℕ ↦ barPsiRd ((m n : ℝ) / (n : ℝ)) d p q c γSq s) atTop
      (𝓝 (barPsiRd α d p q c γSq s)) :=
  (continuous_barPsiRd_alpha d p q c γSq s).continuousAt.tendsto.comp hα

/-- Exact finite-`n` binary/spherical splitting of `sflRdtDual` on the Hopfield shells:
for `m₀ ≥ 1`, `n ≥ 1`, admissible `(p, q, c)`, and `s ∈ {1, -1}`,
`ψ_{rd} = (1 / 2) ∑ (p_{k-1} q_{k-1} - p_k q_k) c_k - phiBin d q c - sflRdtSphPhi d m₀ n p c s`. -/
theorem sflRdtDual_hopfield_eq {d m₀ n : ℕ} (hm₀ : 0 < m₀) (hn : 0 < n)
    {p q c : Fin (d + 2) → ℝ} (h : HasSflRdtAdmissibleParams d p q c)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    sflRdtDual d m₀ n (fun _ ↦ 0) (hopfieldHypercubeSet n) (hopfieldSphere m₀) p q c 1 1 s =
      (1 / 2 : ℝ) *
          (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
        phiBin d q c - sflRdtSphPhi d m₀ n p c s := by
  let m : ℕ → ℕ := fun _ ↦ m₀
  have hmn : 0 < m n := hm₀
  change sflRdtDual d (m n) n (fun _ ↦ 0) (hopfieldHypercubeSet n) (hopfieldSphere (m n))
      p q c 1 1 s =
    (1 / 2 : ℝ) *
        (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
      phiBin d q c - sflRdtSphPhi d (m n) n p c s
  have hres : sflRdtDual d (m n) n (fun _ ↦ 0) (hopfieldHypercubeSet n) (hopfieldSphere (m n))
      p q c 1 1 s =
    (1 / 2 : ℝ) *
        (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
      phiBin d q c - sflRdtSphPhi d (m n) n p c s := by
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1) := inferInstance
    have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := inferInstance
    let θ₀ : ℝ := 1 + ∑ l : Fin d, sflRdtInnerExp c l * sflRdtInnerB p l ^ 2
    have hθ₀_pos : 0 < θ₀ := by
      have hsum_nonneg : 0 ≤ ∑ l : Fin d, sflRdtInnerExp c l * sflRdtInnerB p l ^ 2 :=
        Finset.sum_nonneg fun l _ ↦
          mul_nonneg (ProbabilityTheory.sflRdtInnerExp_pos h l).le (sq_nonneg _)
      dsimp only [θ₀]
      linarith
    have hadm₀ : ParisiThetaAdmissible θ₀ (sflRdtInnerB p) (sflRdtInnerExp c) :=
      (parisiThetaSeq_pos_of_sum_lt (sflRdtInnerB p) (sflRdtInnerExp c) hθ₀_pos
        (fun l ↦ (ProbabilityTheory.sflRdtInnerExp_pos h l).le) (by dsimp only [θ₀]; linarith)).1
    have hquad_eval (u_out : Fin (m n) → ℝ) :
        ParisiCascadeIntegrable (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
          (sflRdtInnerExp c)
          (fun v : Fin d → Fin (m n) → ℝ ↦
            ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
              (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (2 * θ₀) + (θ₀ / 2) * (n : ℝ)) ∧
        parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
          (sflRdtInnerExp c)
          (fun v : Fin d → Fin (m n) → ℝ ↦
            ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
              (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (2 * θ₀) + (θ₀ / 2) * (n : ℝ)) =
          (θ₀ / 2) * (n : ℝ) + ∑ i : Fin (m n),
            (parisiThetaLogSum θ₀ (sflRdtInnerB p) (sflRdtInnerExp c) +
              (sflRdtB p (Fin.last d) * u_out i) ^ 2 /
                (2 * parisiThetaSeq θ₀ (sflRdtInnerB p) (sflRdtInnerExp c))) := by
      let f_i (i : Fin (m n)) (w : Fin d → ℝ) : ℝ :=
        (sflRdtB p (Fin.last d) * u_out i + ∑ l : Fin d, sflRdtInnerB p l * w l) ^ 2 / (2 * θ₀)
      have hcoord_eq (i : Fin (m n)) (v : Fin d → Fin (m n) → ℝ) :
          ((sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
              (fun j ↦ v (Fin.rev j)) u_out)).ofLp i) ^ 2 / (2 * θ₀) =
            f_i i (fun l ↦ v l i) := by
        dsimp only [f_i]
        congr 2
        have hval : (sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
              (fun j ↦ v (Fin.rev j)) u_out)).ofLp i =
            ∑ k : Fin (d + 1), sflBk p k *
              Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i := rfl
        rw [hval, Fin.sum_univ_castSucc, Fin.snoc_last, add_comm]
        congr 1
        refine Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
        have hb : sflRdtInnerB p l.rev = sflBk p l.castSucc := by
          change sflBk p l.rev.rev.castSucc = sflBk p l.castSucc
          rw [Fin.rev_rev]
        simp [Fin.snoc_castSucc, hb]
      have hfun_eq : (fun v : Fin d → Fin (m n) → ℝ ↦
            ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
              (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (2 * θ₀) + (θ₀ / 2) * (n : ℝ)) =
          fun v ↦ (∑ i : Fin (m n), f_i i (fun l ↦ v l i)) + (θ₀ / 2) * (n : ℝ) := by
        ext v
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Real.norm_eq_abs, sq_abs]
        exact hcoord_eq i v
      have hfi_int (i : Fin (m n)) :
          ParisiCascadeIntegrable (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c) (f_i i) :=
        parisiCascadeIntegrable_sq_div_two θ₀ (sflRdtB p (Fin.last d) * u_out i)
          (sflRdtInnerB p) (sflRdtInnerExp c) (ProbabilityTheory.sflRdtInnerExp_ne_zero h) hadm₀
      have hsum_int := parisiCascadeIntegrable_pi_sum (fun _ : Fin d ↦ gaussianReal 0 1)
        (sflRdtInnerExp c) (ProbabilityTheory.sflRdtInnerExp_ne_zero h) f_i hfi_int
      rw [hfun_eq]
      refine ⟨parisiCascadeIntegrable_add_const _ (sflRdtInnerExp c)
        (ProbabilityTheory.sflRdtInnerExp_ne_zero h) hsum_int _, ?_⟩
      rw [parisiCascadeSeq_add_const _ (sflRdtInnerExp c)
        (ProbabilityTheory.sflRdtInnerExp_ne_zero h) hsum_int,
        parisiCascadeSeq_pi_sum _ (sflRdtInnerExp c)
          (ProbabilityTheory.sflRdtInnerExp_ne_zero h) f_i hfi_int, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact parisiCascadeSeq_sq_div_two_eq θ₀ (sflRdtB p (Fin.last d) * u_out i)
        (sflRdtInnerB p) (sflRdtInnerExp c) (ProbabilityTheory.sflRdtInnerExp_ne_zero h) hadm₀
    have hF₁_int (u_out : Fin (m n) → ℝ) :
        ParisiCascadeIntegrable (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
          (sflRdtInnerExp c)
          (fun v ↦ s * √(n : ℝ) * ‖sflRdtUVec p
            (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖) := by
      have hm_meas : Measurable (fun v : Fin d → Fin (m n) → ℝ ↦
          s * √(n : ℝ) * ‖sflRdtUVec p
            (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖) := by
        refine measurable_const.mul (continuous_norm.measurable.comp
          ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)))
        refine Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul ?_
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp only [Fin.snoc_last]; exact measurable_const
        · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp (measurable_pi_apply _)
      refine parisiCascadeIntegrable_of_le
        (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
        (sflRdtInnerExp c) (ProbabilityTheory.sflRdtInnerExp_pos h) hm_meas (fun v ↦ ?_)
        (hquad_eval u_out).1
      have hquad := sflD0Sph_le_quad (d := d) (m := m n) (n := n) hn p (half_pos hθ₀_pos)
        (fun k ↦ (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k, 0))
      rw [sflD0Sph_def, one_mul] at hquad
      have hsum_sq : (∑ i : Fin (m n), sflD0SphCoord d p (θ₀ / 2)
            (fun k ↦ Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i)) +
          (θ₀ / 2) * (n : ℝ) =
          ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
            (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (2 * θ₀) + (θ₀ / 2) * (n : ℝ) := by
        have hnorm : ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
              (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 =
            ∑ i : Fin (m n), (∑ k : Fin (d + 1), sflBk p k *
              Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hcoord : (sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                (fun j ↦ v (Fin.rev j)) u_out)).ofLp i =
              ∑ k : Fin (d + 1), sflBk p k *
                Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i := rfl
          simp only [Real.norm_eq_abs, sq_abs]
          rw [hcoord]
        simp only [sflD0SphCoord_def, ← Finset.sum_div, ← hnorm]
        ring
      rw [← hsum_sq]
      rcases hs with rfl | rfl
      · simpa only [one_mul] using hquad
      · have hnonneg : 0 ≤ √(n : ℝ) * ‖sflRdtUVec p
            (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖ := by
          positivity
        linarith
    have hint₁ : Integrable (fun u_out : Fin (m n) → ℝ ↦
        parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
          (sflRdtInnerExp c)
          (fun v ↦ s * √(n : ℝ) * ‖sflRdtUVec p
            (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖))
        (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1) := by
      have hquad_int : Integrable (fun u_out : Fin (m n) → ℝ ↦
          (θ₀ / 2) * (n : ℝ) + ∑ i : Fin (m n),
            (parisiThetaLogSum θ₀ (sflRdtInnerB p) (sflRdtInnerExp c) +
              (sflRdtB p (Fin.last d) * u_out i) ^ 2 /
                (2 * parisiThetaSeq θ₀ (sflRdtInnerB p) (sflRdtInnerExp c))))
          (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1) := by
        refine (integrable_const _).add (integrable_finsetSum Finset.univ fun i _ ↦ ?_)
        have hmp := measurePreserving_eval (fun _ : Fin (m n) ↦ gaussianReal 0 1) i
        have h1 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
          (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
            (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
        have hsq_coord : Integrable (fun u_out : Fin (m n) → ℝ ↦ u_out i ^ 2)
            (Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1) :=
          (hmp.integrable_comp h1.aestronglyMeasurable).mpr h1
        have hterm : (fun u_out : Fin (m n) → ℝ ↦
            parisiThetaLogSum θ₀ (sflRdtInnerB p) (sflRdtInnerExp c) +
              (sflRdtB p (Fin.last d) * u_out i) ^ 2 /
                (2 * parisiThetaSeq θ₀ (sflRdtInnerB p) (sflRdtInnerExp c))) =
            fun u_out ↦ parisiThetaLogSum θ₀ (sflRdtInnerB p) (sflRdtInnerExp c) +
              (sflRdtB p (Fin.last d) ^ 2 /
                (2 * parisiThetaSeq θ₀ (sflRdtInnerB p) (sflRdtInnerExp c))) * u_out i ^ 2 := by
          ext u_out; ring
        rw [hterm]
        exact (integrable_const _).add (hsq_coord.const_mul _)
      have hm_out : Measurable (fun u_out : Fin (m n) → ℝ ↦
          parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
            (sflRdtInnerExp c)
            (fun v ↦ s * √(n : ℝ) * ‖sflRdtUVec p
              (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖)) := by
        refine measurable_parisiCascadeSeq
          (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
          (sflRdtInnerExp c)
          (F := fun q : (Fin (m n) → ℝ) × (Fin d → Fin (m n) → ℝ) ↦
            s * √(n : ℝ) * ‖sflRdtUVec p
              (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ q.2 (Fin.rev j)) q.1)‖) ?_
        refine measurable_const.mul (continuous_norm.measurable.comp
          ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)))
        refine Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul ?_
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp only [Fin.snoc_last]; exact (measurable_pi_apply i).comp measurable_fst
        · simp only [Fin.snoc_castSucc]
          exact (measurable_pi_apply i).comp ((measurable_pi_apply _).comp measurable_snd)
      refine hquad_int.mono' hm_out.aestronglyMeasurable (ae_of_all _ fun u_out ↦ ?_)
      rw [← (hquad_eval u_out).2, Real.norm_eq_abs, abs_le]
      have hup : parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
            (sflRdtInnerExp c)
            (fun v ↦ s * √(n : ℝ) * ‖sflRdtUVec p
              (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖) ≤
          parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
            (sflRdtInnerExp c)
            (fun v ↦ ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
              (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (2 * θ₀) + (θ₀ / 2) * (n : ℝ)) := by
        refine parisiCascadeSeq_mono
          (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
          (sflRdtInnerExp c) (ProbabilityTheory.sflRdtInnerExp_pos h) (fun v ↦ ?_)
          (hF₁_int u_out) (hquad_eval u_out).1
        have hquad := sflD0Sph_le_quad (d := d) (m := m n) (n := n) hn p (half_pos hθ₀_pos)
          (fun k ↦ (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k, 0))
        rw [sflD0Sph_def, one_mul] at hquad
        have hsum_sq : (∑ i : Fin (m n), sflD0SphCoord d p (θ₀ / 2)
              (fun k ↦ Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i)) +
            (θ₀ / 2) * (n : ℝ) =
            ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
              (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (2 * θ₀) + (θ₀ / 2) * (n : ℝ) := by
          have hnorm : ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 =
              ∑ i : Fin (m n), (∑ k : Fin (d + 1), sflBk p k *
                Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcoord : (sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                  (fun j ↦ v (Fin.rev j)) u_out)).ofLp i =
                ∑ k : Fin (d + 1), sflBk p k *
                  Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i := rfl
            simp only [Real.norm_eq_abs, sq_abs]
            rw [hcoord]
          simp only [sflD0SphCoord_def, ← Finset.sum_div, ← hnorm]
          ring
        rw [← hsum_sq]
        rcases hs with rfl | rfl
        · simpa only [one_mul] using hquad
        · have hnonneg : 0 ≤ √(n : ℝ) * ‖sflRdtUVec p
              (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖ := by
            positivity
          linarith
      have hquad_nonneg : 0 ≤
          parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
            (sflRdtInnerExp c)
            (fun v ↦ ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
              (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (2 * θ₀) + (θ₀ / 2) * (n : ℝ)) := by
        refine le_trans (le_of_eq (parisiCascadeSeq_const
          (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
          (sflRdtInnerExp c) (ProbabilityTheory.sflRdtInnerExp_ne_zero h) 0).symm) ?_
        refine parisiCascadeSeq_mono
          (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
          (sflRdtInnerExp c) (ProbabilityTheory.sflRdtInnerExp_pos h) (fun v ↦ by positivity)
          (parisiCascadeIntegrable_const _ _ (ProbabilityTheory.sflRdtInnerExp_ne_zero h) 0)
          (hquad_eval u_out).1
      have hlow : -(parisiCascadeSeq
            (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
            (sflRdtInnerExp c)
            (fun v ↦ ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
              (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (2 * θ₀) + (θ₀ / 2) * (n : ℝ))) ≤
          parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1)
            (sflRdtInnerExp c)
            (fun v ↦ s * √(n : ℝ) * ‖sflRdtUVec p
              (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖) := by
        let μd : Fin d → Measure (Fin (m n) → ℝ) :=
          fun _ ↦ Measure.pi fun _ : Fin (m n) ↦ gaussianReal 0 1
        let Q : (Fin d → Fin (m n) → ℝ) → ℝ := fun v ↦
          ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
            (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (2 * θ₀) + (θ₀ / 2) * (n : ℝ)
        let F : (Fin d → Fin (m n) → ℝ) → ℝ := fun v ↦
          s * √(n : ℝ) * ‖sflRdtUVec p
            (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖
        have hQm : Measurable Q := by
          refine ((continuous_norm.measurable.comp
            ((PiLp.continuous_toLp 2 (fun _ : Fin (m n) ↦ ℝ)).measurable.comp
              (measurable_pi_iff.mpr fun i ↦ ?_))).pow_const 2 |>.div_const _).add
            measurable_const
          refine Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul ?_
          refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · simp only [Fin.snoc_last]; exact measurable_const
          · simp only [Fin.snoc_castSucc]
            exact (measurable_pi_apply i).comp (measurable_pi_apply _)
        have hFm : Measurable F := by
          refine measurable_const.mul (continuous_norm.measurable.comp
            ((PiLp.continuous_toLp 2 (fun _ : Fin (m n) ↦ ℝ)).measurable.comp
              (measurable_pi_iff.mpr fun i ↦ ?_)))
          refine Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul ?_
          refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · simp only [Fin.snoc_last]; exact measurable_const
          · simp only [Fin.snoc_castSucc]
            exact (measurable_pi_apply i).comp (measurable_pi_apply _)
        have hQ_int : Integrable Q (Measure.pi μd) := by
          have hexp_pos : ∀ i : Fin d, 0 < sflRdtInnerExp c i :=
            ProbabilityTheory.sflRdtInnerExp_pos h
          have he := (hquad_eval u_out).1
          -- Bound `Q v` by a finite sum of squares `(v l i)^2`.
          have hlin : ∀ v : Fin d → Fin (m n) → ℝ,
              ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 ≤
              ((d : ℝ) + 1) * ∑ i : Fin (m n),
                ((sflRdtB p (Fin.last d) * u_out i) ^ 2 +
                  ∑ l : Fin d, (sflRdtInnerB p l * v l i) ^ 2) := by
            intro v
            rw [PiLp.norm_sq_eq_of_L2]
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hcoord : (sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                  (fun j ↦ v (Fin.rev j)) u_out)).ofLp i =
                sflRdtB p (Fin.last d) * u_out i + ∑ l : Fin d, sflRdtInnerB p l * v l i := by
              have hval : (sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                    (fun j ↦ v (Fin.rev j)) u_out)).ofLp i =
                  ∑ k : Fin (d + 1), sflBk p k *
                    Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i := rfl
              rw [hval, Fin.sum_univ_castSucc, Fin.snoc_last, add_comm]
              congr 1
              refine Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
              have hb : sflRdtInnerB p l.rev = sflBk p l.castSucc := by
                change sflBk p l.rev.rev.castSucc = sflBk p l.castSucc
                rw [Fin.rev_rev]
              simp [Fin.snoc_castSucc, hb]
            simp only [Real.norm_eq_abs, sq_abs]
            rw [hcoord]
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d + 1)))
              (fun _ : Fin (d + 1) ↦ (1 : ℝ))
              (fun k : Fin (d + 1) ↦ Fin.cases (sflRdtB p (Fin.last d) * u_out i)
                (fun l ↦ sflRdtInnerB p l * v l i) k)
            simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one,
              Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ] at hcs
            exact hcs
          have h1 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
            (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
              (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top)
          have hsq_vi (l : Fin d) (i : Fin (m n)) :
              Integrable (fun v : Fin d → Fin (m n) → ℝ ↦ v l i ^ 2) (Measure.pi μd) := by
            have hmp1 := measurePreserving_eval μd l
            have hmp2 := measurePreserving_eval (fun _ : Fin (m n) ↦ gaussianReal 0 1) i
            exact (hmp1.integrable_comp
              (((hmp2.integrable_comp h1.aestronglyMeasurable).mpr h1).1)).mpr
              ((hmp2.integrable_comp h1.aestronglyMeasurable).mpr h1)
          have hdom_int : Integrable (fun v : Fin d → Fin (m n) → ℝ ↦
              (((d : ℝ) + 1) * ∑ i : Fin (m n),
                ((sflRdtB p (Fin.last d) * u_out i) ^ 2 +
                  ∑ l : Fin d, (sflRdtInnerB p l * v l i) ^ 2)) / (2 * θ₀) +
                (θ₀ / 2) * (n : ℝ)) (Measure.pi μd) := by
            refine ((integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _ |>.div_const _).add
              (integrable_const _)
            refine (integrable_const _).add (integrable_finsetSum Finset.univ fun l _ ↦ ?_)
            have hrew : (fun v : Fin d → Fin (m n) → ℝ ↦ (sflRdtInnerB p l * v l i) ^ 2) =
                fun v ↦ (sflRdtInnerB p l ^ 2) * v l i ^ 2 := by ext v; ring
            rw [hrew]
            exact (hsq_vi l i).const_mul _
          refine hdom_int.mono' hQm.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [Q]; positivity)]
          dsimp only [Q]
          exact add_le_add_left (div_le_div_of_nonneg_right (hlin v) (by positivity)) _
        have hF_int : Integrable F (Measure.pi μd) := by
          refine hQ_int.mono' hFm.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
          dsimp only [F, Q]
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
          rw [hs_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_norm]
          have hquad := sflD0Sph_le_quad (d := d) (m := m n) (n := n) hn p (half_pos hθ₀_pos)
            (fun k ↦ (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k, 0))
          rw [sflD0Sph_def, one_mul] at hquad
          have hsum_sq : (∑ i : Fin (m n), sflD0SphCoord d p (θ₀ / 2)
                (fun k ↦ Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i)) +
              (θ₀ / 2) * (n : ℝ) =
              ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (2 * θ₀) + (θ₀ / 2) * (n : ℝ) := by
            have hnorm : ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                  (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 =
                ∑ i : Fin (m n), (∑ k : Fin (d + 1), sflBk p k *
                  Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i) ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hcoord : (sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                    (fun j ↦ v (Fin.rev j)) u_out)).ofLp i =
                  ∑ k : Fin (d + 1), sflBk p k *
                    Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i := rfl
              simp only [Real.norm_eq_abs, sq_abs]
              rw [hcoord]
            simp only [sflD0SphCoord_def, ← Finset.sum_div, ← hnorm]
            ring
          linarith [hquad, hsum_sq]
        have hstep1 : -(parisiCascadeSeq μd (sflRdtInnerExp c) Q) ≤ ∫ v, -Q v ∂Measure.pi μd := by
          rw [integral_neg]
          exact neg_le_neg (integral_le_parisiCascadeSeq μd (sflRdtInnerExp c)
            (ProbabilityTheory.sflRdtInnerExp_pos h) hQ_int (hquad_eval u_out).1)
        have hstep2 : ∫ v, -Q v ∂Measure.pi μd ≤ ∫ v, F v ∂Measure.pi μd := by
          refine integral_mono hQ_int.neg hF_int fun v ↦ ?_
          dsimp only [F, Q]
          have hquad := sflD0Sph_le_quad (d := d) (m := m n) (n := n) hn p (half_pos hθ₀_pos)
            (fun k ↦ (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k, 0))
          rw [sflD0Sph_def, one_mul] at hquad
          have hsum_sq : (∑ i : Fin (m n), sflD0SphCoord d p (θ₀ / 2)
                (fun k ↦ Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i)) +
              (θ₀ / 2) * (n : ℝ) =
              ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 / (2 * θ₀) + (θ₀ / 2) * (n : ℝ) := by
            have hnorm : ‖sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                  (fun j ↦ v (Fin.rev j)) u_out)‖ ^ 2 =
                ∑ i : Fin (m n), (∑ k : Fin (d + 1), sflBk p k *
                  Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i) ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hcoord : (sflRdtUVec p (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ)
                    (fun j ↦ v (Fin.rev j)) u_out)).ofLp i =
                  ∑ k : Fin (d + 1), sflBk p k *
                    Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out k i := rfl
              simp only [Real.norm_eq_abs, sq_abs]
              rw [hcoord]
            simp only [sflD0SphCoord_def, ← Finset.sum_div, ← hnorm]
            ring
          rcases hs with rfl | rfl
          · have hnonneg : 0 ≤ √(n : ℝ) * ‖sflRdtUVec p
                (Fin.snoc (α := fun _ ↦ Fin (m n) → ℝ) (fun j ↦ v (Fin.rev j)) u_out)‖ := by
              positivity
            linarith [hquad, hsum_sq]
          · linarith [hquad, hsum_sq]
        have hstep3 : ∫ v, F v ∂Measure.pi μd ≤ parisiCascadeSeq μd (sflRdtInnerExp c) F :=
          integral_le_parisiCascadeSeq μd (sflRdtInnerExp c)
            (ProbabilityTheory.sflRdtInnerExp_pos h) hF_int (hF₁_int u_out)
        exact hstep1.trans (hstep2.trans hstep3)
      exact ⟨hlow, hup⟩
    have hD0_eq : sflRdtD0 d (m n) n (fun _ ↦ 0) (hopfieldHypercubeSet n)
        (hopfieldSphere (m n)) p q 1 1 s =
        fun u ↦ sflD0Bin d (m n) n q s u + sflD0Sph d (m n) n p s u :=
      funext fun u ↦ sflRdtD0_hopfield_eq_add hmn hn p q s u
    have hD0Bin_eq : sflD0Bin d (m n) n q s =
        fun u ↦ ∑ i : Fin n, sflD0BinCoord d q (fun k ↦ (u k).2 i) :=
      funext fun u ↦ sflD0Bin_eq_sum hn q hs u
    have hF₂_int (h_out : Fin n → ℝ) :
        ParisiCascadeIntegrable (fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
          (sflRdtInnerExp c)
          (fun v ↦ ∑ i : Fin n, sflD0BinCoord d q
            (fun k ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) h_out k i)) := by
      have hfun : (fun v : Fin d → Fin n → ℝ ↦ ∑ i : Fin n, sflD0BinCoord d q
            (fun k ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) h_out k i)) =
          fun v ↦ ∑ i : Fin n, binCoordInner d q (h_out i) (fun l ↦ v l i) := by
        ext v
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sflD0BinCoord_def, binCoordInner_def, Fin.sum_univ_castSucc, Fin.snoc_last]
        congr 1; rw [add_comm]; congr 1
        refine Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
        simp [Fin.snoc_castSucc]
      rw [hfun]
      exact parisiCascadeIntegrable_pi_sum (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
        (ProbabilityTheory.sflRdtInnerExp_ne_zero h)
        (fun i (v : Fin d → ℝ) ↦ binCoordInner d q (h_out i) v)
        (fun i ↦ parisiCascadeIntegrable_binCoordInner d q
          (ProbabilityTheory.sflRdtInnerExp_pos h) (h_out i))
    have hint₂ : Integrable (fun h_out : Fin n → ℝ ↦
        parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
          (sflRdtInnerExp c)
          (fun v ↦ ∑ i : Fin n, sflD0BinCoord d q
            (fun k ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) h_out k i)))
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
      have hslice (h_out : Fin n → ℝ) :
          parisiCascadeSeq (fun _ : Fin d ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
            (sflRdtInnerExp c)
            (fun v ↦ ∑ i : Fin n, sflD0BinCoord d q
              (fun k ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) h_out k i)) =
          ∑ i : Fin n, parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1)
            (sflRdtInnerExp c) (binCoordInner d q (h_out i)) := by
        have hfun : (fun v : Fin d → Fin n → ℝ ↦ ∑ i : Fin n, sflD0BinCoord d q
              (fun k ↦ Fin.snoc (α := fun _ ↦ Fin n → ℝ) (fun j ↦ v (Fin.rev j)) h_out k i)) =
            fun v ↦ ∑ i : Fin n, binCoordInner d q (h_out i) (fun l ↦ v l i) := by
          ext v
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sflD0BinCoord_def, binCoordInner_def, Fin.sum_univ_castSucc, Fin.snoc_last]
          congr 1; rw [add_comm]; congr 1
          refine Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
          simp [Fin.snoc_castSucc]
        rw [hfun]
        exact parisiCascadeSeq_pi_sum (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
          (ProbabilityTheory.sflRdtInnerExp_ne_zero h)
          (fun i (v : Fin d → ℝ) ↦ binCoordInner d q (h_out i) v)
          (fun i ↦ parisiCascadeIntegrable_binCoordInner d q
            (ProbabilityTheory.sflRdtInnerExp_pos h) (h_out i))
      have hm_meas : Measurable (fun z_out : ℝ ↦
          parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
            (binCoordInner d q z_out)) := by
        refine measurable_parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
          (F := fun p : ℝ × (Fin d → ℝ) ↦ binCoordInner d q p.1 p.2) ?_
        unfold binCoordInner
        fun_prop
      simp_rw [hslice]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        ((measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp
          hm_meas.aestronglyMeasurable).mpr
          (integrable_parisiCascadeSeq_binCoordInner d q (ProbabilityTheory.sflRdtInnerExp_pos h))
    have hphi_split : sflRdtPhi d (m n) n c
        (sflRdtD0 d (m n) n (fun _ ↦ 0) (hopfieldHypercubeSet n) (hopfieldSphere (m n))
          p q 1 1 s) =
        sflRdtPhi d (m n) n c
          (fun u ↦ ∑ i : Fin n, sflD0BinCoord d q (fun k ↦ (u k).2 i)) +
          sflRdtPhi d (m n) n c
            (fun u ↦ s * √(n : ℝ) * ‖sflRdtUVec p (fun k ↦ (u k).1)‖) := by
      rw [hD0_eq, hD0Bin_eq]
      have hcomm : (fun u : Fin (d + 1) → (Fin (m n) → ℝ) × (Fin n → ℝ) ↦
            (∑ i : Fin n, sflD0BinCoord d q (fun k ↦ (u k).2 i)) +
              sflD0Sph d (m n) n p s u) =
          fun u ↦ (s * √(n : ℝ) * ‖sflRdtUVec p (fun k ↦ (u k).1)‖) +
            (∑ i : Fin n, sflD0BinCoord d q (fun k ↦ (u k).2 i)) := by
        ext u; rw [sflD0Sph_def, add_comm]
      rw [hcomm, sflRdtPhi_prod_add h
        (F₁ := fun w : Fin (d + 1) → Fin (m n) → ℝ ↦ s * √(n : ℝ) * ‖sflRdtUVec p w‖)
        (F₂ := fun w : Fin (d + 1) → Fin n → ℝ ↦ ∑ i : Fin n, sflD0BinCoord d q (fun k ↦ w k i))
        hF₁_int hF₂_int hint₁ hint₂, add_comm]
    change (1 / 2 : ℝ) * 1 ^ 2 * 1 ^ 2 *
        (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
      (n : ℝ)⁻¹ * sflRdtPhi d (m n) n c
        (sflRdtD0 d (m n) n (fun _ ↦ 0) (hopfieldHypercubeSet n) (hopfieldSphere (m n))
          p q 1 1 s) =
      (1 / 2 : ℝ) *
          (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
        phiBin d q c - sflRdtSphPhi d (m n) n p c s
    rw [hphi_split, mul_add, inv_nat_mul_sflRdtPhi_bin_eq hn h,
      show (n : ℝ)⁻¹ * sflRdtPhi d (m n) n c
          (fun u ↦ s * √(n : ℝ) * ‖sflRdtUVec p (fun k ↦ (u k).1)‖) =
        sflRdtSphPhi d (m n) n p c s from rfl]
    ring
  exact hres

/-- Unconditional `n → ∞` convergence of `sflRdtDual` to `barPsiRd` at stationary `γSq > 0`. -/
theorem tendsto_sflRdtDual_hopfield {m : ℕ → ℕ} {α : ℝ}
    (hα_pos : 0 < α)
    (hα : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (d : ℕ) {p q c : Fin (d + 2) → ℝ} (h : HasSflRdtAdmissibleParams d p q c)
    {γSq : ℝ} (hγ : 0 < γSq) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hadm : ParisiThetaAdmissible (s * (2 * γSq)) (sflRdtInnerB p) (sflRdtInnerExp c))
    (hderiv : HasDerivAt (fun γ : ℝ ↦ sflRdtSphQuad α d p c γ s) 0 γSq) :
    Tendsto (fun n : ℕ ↦
      sflRdtDual d (m n) n (fun _ ↦ 0) (hopfieldHypercubeSet n) (hopfieldSphere (m n))
        p q c 1 1 s) atTop (𝓝 (barPsiRd α d p q c γSq s)) := by
  have hsad_sph : Tendsto (fun n ↦ sflRdtSphPhi d (m n) n p c s) atTop
      (𝓝 (sflRdtSphQuad α d p c γSq s)) :=
    ProbabilityTheory.tendsto_sflRdtSphPhi_const hα_pos hα ⟨h.1, h.2.1, h.2.2.1⟩
      h.cParams hγ hs hadm hderiv
  have hlim : Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) *
          (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
        phiBin d q c - sflRdtSphPhi d (m n) n p c s) atTop
      (𝓝 (barPsiRd α d p q c γSq s)) := by
    rw [barPsiRd_def]
    exact (tendsto_const_nhds.sub tendsto_const_nhds).sub hsad_sph
  have heq : ∀ᶠ n : ℕ in atTop,
      sflRdtDual d (m n) n (fun _ ↦ 0) (hopfieldHypercubeSet n) (hopfieldSphere (m n))
        p q c 1 1 s =
      (1 / 2 : ℝ) *
          (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
        phiBin d q c - sflRdtSphPhi d (m n) n p c s := by
    filter_upwards [hm_pos, eventually_gt_atTop (0 : ℕ)] with n hmn hn
    exact sflRdtDual_hopfield_eq hmn hn h hs
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-! ### 3. `r = 1` (`d = 1`) small-`c₂` collapse of `phiBin` to `√(2 / π)` (`eq:prac20`) -/

/-- Exact evaluation of the bivariate standard Gaussian `L¹` norm of `a * z + b * v`
when `a ^ 2 + b ^ 2 = 1`: `∫ z, (∫ v, |a * z + b * v| ∂N(0,1)) ∂N(0,1) = √(2 / π)`. -/
theorem integral_gaussianReal_abs_linear_comb {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    (∫ z : ℝ, (∫ v : ℝ, |a * z + b * v| ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1)) =
      √(2 / π) := by
  let μa : Measure ℝ := (gaussianReal 0 1).map (a * ·)
  let μb : Measure ℝ := (gaussianReal 0 1).map (b * ·)
  have hconv : μa.conv μb = gaussianReal 0 1 := by
    dsimp only [μa, μb]
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
    congr 1
    · ring
    · ext; simp [hab]
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |p.1 + p.2|) (μa.prod μb) := by
    have h1 : Integrable (fun x : ℝ ↦ |x|) μa := by
      dsimp only [μa]; rw [gaussianReal_map_const_mul]
      exact TauCeti.Probability.integrable_abs_gaussianReal _ _
    have h2 : Integrable (fun x : ℝ ↦ |x|) μb := by
      dsimp only [μb]; rw [gaussianReal_map_const_mul]
      exact TauCeti.Probability.integrable_abs_gaussianReal _ _
    refine ((h1.comp_fst (ν := μb)).add (h2.comp_snd (μ := μa))).mono' (by fun_prop)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_add_le p.1 p.2
  have hinner (z : ℝ) :
      (∫ v : ℝ, |a * z + b * v| ∂(gaussianReal 0 1)) = ∫ y₂ : ℝ, |a * z + y₂| ∂μb := by
    dsimp only [μb]
    rw [integral_map (by fun_prop) (by fun_prop)]
  calc (∫ z : ℝ, (∫ v : ℝ, |a * z + b * v| ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1))
      = ∫ z : ℝ, (∫ y₂ : ℝ, |a * z + y₂| ∂μb) ∂(gaussianReal 0 1) := by
        simp_rw [hinner]
    _ = ∫ y₁ : ℝ, (∫ y₂ : ℝ, |y₁ + y₂| ∂μb) ∂μa := by
        dsimp only [μa]
        rw [integral_map (by fun_prop) hint_prod.integral_prod_left.aestronglyMeasurable]
    _ = ∫ p : ℝ × ℝ, |p.1 + p.2| ∂(μa.prod μb) := (integral_prod _ hint_prod).symm
    _ = ∫ x : ℝ, |x| ∂((μa.prod μb).map (fun p : ℝ × ℝ ↦ p.1 + p.2)) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ x : ℝ, |x| ∂(μa.conv μb) := rfl
    _ = √(2 / π) := by
        rw [hconv]
        simpa using TauCeti.Probability.integral_abs_gaussianReal 1

/-- Small-`c₂` collapse of `phiBin` at `r = 1` (`d = 1`): for any `q₂ ∈ [0, 1]`, as `c₂ → 0⁺`,
`phiBin 1 ![1, q₂, 0] ![1, c₂, 0] → √(2 / π)`. -/
theorem tendsto_phiBin_r1_nhdsGT_zero {q₂ : ℝ} (hq0 : 0 ≤ q₂) (hq1 : q₂ ≤ 1) :
    Tendsto (fun c₂ : ℝ ↦ phiBin 1 ![1, q₂, 0] ![1, c₂, 0]) (𝓝[>] 0) (𝓝 (√(2 / π))) := by
  let q : Fin 3 → ℝ := ![1, q₂, 0]
  have hck0 : sflCk q (0 : Fin 2) = √(1 - q₂) := by
    change √(q 0 - q 1) = √(1 - q₂)
    simp [q]
  have hck1 : sflCk q (1 : Fin 2) = √q₂ := by
    change √(q 1 - q 2) = √q₂
    simp [q]
  have hphi_eq (c₂ : ℝ) :
      phiBin 1 q ![1, c₂, 0] =
        ∫ z_out : ℝ, parisiLogMoment (gaussianReal 0 1) c₂
          (fun v₀ : ℝ ↦ |√q₂ * z_out + √(1 - q₂) * v₀|) ∂(gaussianReal 0 1) := by
    rw [phiBin_def]
    refine integral_congr_ae (ae_of_all _ fun z_out ↦ ?_)
    dsimp only
    rw [parisiCascadeSeq_succ]
    simp only [parisiCascadeSeq_zero, Fin.sum_univ_one, Fin.rev_zero, Fin.last_zero]
    congr 1
    ext v₀
    simp [hck0, hck1, Fin.cons_zero]
  have haesm (c₂ : ℝ) : AEStronglyMeasurable (fun z_out : ℝ ↦
      parisiLogMoment (gaussianReal 0 1) c₂ (fun v₀ : ℝ ↦ |√q₂ * z_out + √(1 - q₂) * v₀|))
      (gaussianReal 0 1) := by
    have heq : (fun z_out : ℝ ↦
          parisiLogMoment (gaussianReal 0 1) c₂ (fun v₀ : ℝ ↦ |√q₂ * z_out + √(1 - q₂) * v₀|)) =
        fun z_out : ℝ ↦ parisiCascadeSeq (fun _ : Fin 1 ↦ gaussianReal 0 1) ![c₂]
          (fun v : Fin 1 → ℝ ↦ |√q₂ * z_out + √(1 - q₂) * v 0|) := by
      ext z_out; rw [parisiCascadeSeq_succ]; rfl
    rw [heq]
    refine (measurable_parisiCascadeSeq (fun _ : Fin 1 ↦ gaussianReal 0 1) ![c₂]
      (F := fun p : ℝ × (Fin 1 → ℝ) ↦ |√q₂ * p.1 + √(1 - q₂) * p.2 0|)
      (by fun_prop)).aestronglyMeasurable
  have hint_exp (z_out : ℝ) {t : ℝ} (ht : 0 ≤ t) :
      Integrable (fun v₀ : ℝ ↦ Real.exp (t * |√q₂ * z_out + √(1 - q₂) * v₀|))
        (gaussianReal 0 1) := by
    have hdom : Integrable (fun v₀ : ℝ ↦
        Real.exp (t * |√q₂ * z_out|) * Real.exp ((t * |√(1 - q₂)|) * |v₀|))
        (gaussianReal 0 1) :=
      (integrable_exp_mul_abs_gaussianReal_std (t * |√(1 - q₂)|)).const_mul _
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun v₀ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    calc t * |√q₂ * z_out + √(1 - q₂) * v₀|
        ≤ t * (|√q₂ * z_out| + |√(1 - q₂) * v₀|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) ht
      _ = t * |√q₂ * z_out| + (t * |√(1 - q₂)|) * |v₀| := by rw [abs_mul, abs_mul]; ring
  have hpoint (z_out : ℝ) :
      Tendsto (fun c₂ : ℝ ↦ parisiLogMoment (gaussianReal 0 1) c₂
          (fun v₀ : ℝ ↦ |√q₂ * z_out + √(1 - q₂) * v₀|))
        (𝓝[>] 0)
        (𝓝 (∫ v₀ : ℝ, |√q₂ * z_out + √(1 - q₂) * v₀| ∂(gaussianReal 0 1))) := by
    refine tendsto_parisiLogMoment_nhdsGT_zero (by fun_prop) zero_lt_one ?_
    simpa [one_mul, abs_abs] using hint_exp z_out zero_le_one
  let bound : ℝ → ℝ := fun z_out ↦
    |√q₂ * z_out| + parisiLogMoment (gaussianReal 0 1) 1 (fun v₀ : ℝ ↦ |√(1 - q₂) * v₀|)
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |√q₂|).congr
      (ae_of_all _ fun z ↦ by simp [abs_mul])).add (integrable_const _)
  have hlim_int :
      (∫ z_out : ℝ, (∫ v₀ : ℝ, |√q₂ * z_out + √(1 - q₂) * v₀| ∂(gaussianReal 0 1))
        ∂(gaussianReal 0 1)) = √(2 / π) := by
    refine integral_gaussianReal_abs_linear_comb ?_
    rw [Real.sq_sqrt hq0, Real.sq_sqrt (sub_nonneg.mpr hq1)]
    ring
  rw [← hlim_int]
  refine (tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall haesm) ?_ hbound_int (ae_of_all _ hpoint)).congr' ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with c₂ hc₂
    refine ae_of_all _ fun z_out ↦ ?_
    have hc₂_pos : 0 < c₂ := hc₂.1
    have hc₂_le : c₂ ≤ 1 := hc₂.2.le
    have hnonneg : 0 ≤ parisiLogMoment (gaussianReal 0 1) c₂
        (fun v₀ : ℝ ↦ |√q₂ * z_out + √(1 - q₂) * v₀|) := by
      conv_lhs => rw [← parisiLogMoment_const (μ := gaussianReal 0 1) hc₂_pos.ne' 0]
      exact parisiLogMoment_mono_ae hc₂_pos (ae_of_all _ fun _ ↦ abs_nonneg _)
        (by simp) (hint_exp z_out hc₂_pos.le)
    have hint_up : Integrable (fun v₀ : ℝ ↦
        Real.exp ((1 : ℝ) * (|√q₂ * z_out| + |√(1 - q₂) * v₀|))) (gaussianReal 0 1) := by
      have hrew : (fun v₀ : ℝ ↦ Real.exp ((1 : ℝ) * (|√q₂ * z_out| + |√(1 - q₂) * v₀|))) =
          fun v₀ ↦ Real.exp (|√q₂ * z_out|) * Real.exp (|√(1 - q₂)| * |v₀|) := by
        ext v₀; rw [one_mul, Real.exp_add, abs_mul, abs_mul]
      rw [hrew]
      exact (integrable_exp_mul_abs_gaussianReal_std |√(1 - q₂)|).const_mul _
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc parisiLogMoment (gaussianReal 0 1) c₂
            (fun v₀ : ℝ ↦ |√q₂ * z_out + √(1 - q₂) * v₀|)
        ≤ parisiLogMoment (gaussianReal 0 1) 1
            (fun v₀ : ℝ ↦ |√q₂ * z_out + √(1 - q₂) * v₀|) :=
          parisiLogMoment_mono_exponent hc₂_pos hc₂_le
            (hint_exp z_out hc₂_pos.le) (hint_exp z_out zero_le_one)
      _ ≤ parisiLogMoment (gaussianReal 0 1) 1
            (fun v₀ : ℝ ↦ |√q₂ * z_out| + |√(1 - q₂) * v₀|) :=
          parisiLogMoment_mono_ae zero_lt_one (ae_of_all _ fun _ ↦ abs_add_le _ _)
            (hint_exp z_out zero_le_one) hint_up
      _ = bound z_out := by
          have hcomm : (fun v₀ : ℝ ↦ |√q₂ * z_out| + |√(1 - q₂) * v₀|) =
              fun v₀ ↦ |√(1 - q₂) * v₀| + |√q₂ * z_out| := funext fun _ ↦ add_comm _ _
          rw [hcomm, parisiLogMoment_add_const one_ne_zero
            (by simpa [one_mul, abs_mul] using
              integrable_exp_mul_abs_gaussianReal_std |√(1 - q₂)|)]
          dsimp only [bound]
          ring
  · exact Eventually.of_forall fun c₂ ↦ (hphi_eq c₂).symm

end Papers.arxiv_2312_00071
