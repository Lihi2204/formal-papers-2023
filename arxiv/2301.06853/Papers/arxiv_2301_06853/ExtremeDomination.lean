module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "The
   BMO-discrepancy suffers from the curse of dimensionality", arXiv:2301.06853,
   https://arxiv.org/abs/2301.06853v1, DOI: https://doi.org/10.1016/j.jco.2023.101739. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06853.InitialBMO
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Extreme $L_2$-Discrepancy Haar Expansion and BMO Domination

The Haar series expansion of normalized extreme $L_2$-discrepancy (Lemma 2) and the domination
inequalities $L_{2, N}^{\mathrm{extr}}(\mathcal{P}) \le L_{2, N}(\mathcal{P})$ and
$L_{2, N}^{\mathrm{extr}}(\mathcal{P}) \le \|\Delta_{\mathcal{P}}\|_{\mathrm{BMO}}$ (Lemma 3),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06853.normL2StarDiscrepancySq_eq_tsum_haar`,
  `Papers.arxiv_2301_06853.summable_haarExtremeDiscrepancyTerm`,
  `Papers.arxiv_2301_06853.normL2ExtremeDiscrepancySq_eq_tsum_haar`,
  `Papers.arxiv_2301_06853.normL2ExtremeDiscrepancy_le_normL2StarDiscrepancy`,
  `Papers.arxiv_2301_06853.normL2ExtremeDiscrepancy_le_bmoDiscrepancy`:
  Haar series expansions of star and extreme $L_2$-discrepancy and the inequalities
  $L_{2, N}^{\mathrm{extr}}(\mathcal{P}) \le L_{2, N}(\mathcal{P})$ and
  $L_{2, N}^{\mathrm{extr}}(\mathcal{P}) \le \|\Delta_{\mathcal{P}}\|_{\mathrm{BMO}}$.

## Source correspondence

* `main.tex` (`arXiv:2301.06853v1`), lines 199–213:
  - Lemma 2 (, , lines 199–207) and Lemma 3 (,
    lines 210–212):
    `normL2StarDiscrepancySq_eq_tsum_haar`, `summable_haarExtremeDiscrepancyTerm`,
    `normL2ExtremeDiscrepancySq_eq_tsum_haar`,
    `normL2ExtremeDiscrepancy_le_normL2StarDiscrepancy`,
    `normL2ExtremeDiscrepancy_le_bmoDiscrepancy`.

## Formalization notes

None in this module; see `Papers/arxiv_2301_06853/InitialBMO.lean` and
`Papers/arxiv_2301_06853/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_06853

open MeasureTheory PaperLib.MeasureTheory Set NumberTheory.Discrepancy
open scoped BigOperators ENNReal

/-! ### Haar Series of Extreme $L_2$-Discrepancy and BMO Domination -/

private lemma memLp_anchoredDiscrepancyFun {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    MemLp (anchoredDiscrepancyFun P) 2 (volume.restrict (unitCube d)) := by
  have hfin : IsFiniteMeasure (volume.restrict (unitCube d)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  refine MemLp.of_bound (aestronglyMeasurable_anchoredDiscrepancyFun P) 1 ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with t ht
  rw [Real.norm_eq_abs]
  exact abs_anchoredDiscrepancyFun_le_one P
    ⟨fun i ↦ (mem_unitCube.mp ht i).1, fun i ↦ (mem_unitCube.mp ht i).2.le⟩

/-- Haar series expansion of the squared normalized star $L_2$-discrepancy:
$(L_{2, N}(\mathcal{P}))^2 = \sum_{\mathbf{j} \in \mathbb{N}_{-1}^d} 2^{|\mathbf{j}|}
\sum_{\mathbf{m} \in \mathbb{D}_{\mathbf{j}}} |\langle \Delta_{\mathcal{P}}([0, \cdot)),
h_{\mathbf{j}, \mathbf{m}} \rangle|^2$. -/
theorem normL2StarDiscrepancySq_eq_tsum_haar {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    normL2StarDiscrepancySq P =
      ∑' j : Fin d → {k : ℤ // -1 ≤ k},
        (2 : ℝ) ^ haarLevelOrder (fun i ↦ (j i : ℤ)) *
          ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            |haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m| ^ 2 := by
  rw [normL2StarDiscrepancySq_def]
  exact parseval_dyadicHaar (memLp_anchoredDiscrepancyFun P)

/-- Summability over $\mathbf{j} \in \mathbb{N}_0^d$ of the Haar level terms of the anchored
discrepancy function. -/
theorem summable_haarExtremeDiscrepancyTerm {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    Summable (fun j : Fin d → ℕ ↦
      (2 : ℝ) ^ (∑ i : Fin d, j i) *
        ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
          |haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m| ^ 2) := by
  let emb : (Fin d → ℕ) → (Fin d → {k : ℤ // -1 ≤ k}) := fun j i ↦ ⟨(j i : ℤ), by omega⟩
  have hinj : Function.Injective emb := fun j₁ j₂ h ↦
    funext fun i ↦ Int.ofNat.inj (congrArg Subtype.val (congrFun h i))
  have hs := (summable_haarParsevalLevel (memLp_anchoredDiscrepancyFun P)).comp_injective hinj
  exact hs.congr fun j ↦ by simp [Function.comp_apply, emb]

private lemma polarized_parseval_dyadicHaar1D {u v : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (hv : MemLp v 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    let term (j : ℕ) : ℝ := (2 : ℝ) ^ j * ∑ m ∈ Finset.range (2 ^ j),
      (∫ t in Set.Ico (0 : ℝ) 1, u t * dyadicHaar1D (j : ℤ) m t) *
        (∫ t in Set.Ico (0 : ℝ) 1, v t * dyadicHaar1D (j : ℤ) m t)
    (Summable fun j ↦ ‖term j‖) ∧
      HasSum term
        ((∫ t in Set.Ico (0 : ℝ) 1, u t * v t) -
          (∫ t in Set.Ico (0 : ℝ) 1, u t) * (∫ t in Set.Ico (0 : ℝ) 1, v t)) := by
  intro term
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  have hmean_eq (w : ℝ → ℝ) :
      ∫ t in Set.Ico (0 : ℝ) 1, w t * dyadicHaar1D (-1) 0 t = ∫ t in Set.Ico (0 : ℝ) 1, w t :=
    setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by
      rw [dyadicHaar1D_neg_one, Set.indicator_of_mem ht, Pi.one_apply, mul_one]
  have hlin (w₁ w₂ : ℝ → ℝ) (hw₁ : MemLp w₁ 2 (volume.restrict (Set.Ico (0 : ℝ) 1)))
      (hw₂ : MemLp w₂ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) (j m : ℕ) :
      (∫ t in Set.Ico (0 : ℝ) 1, (w₁ t + w₂ t) * dyadicHaar1D (j : ℤ) m t) =
        (∫ t in Set.Ico (0 : ℝ) 1, w₁ t * dyadicHaar1D (j : ℤ) m t) +
          ∫ t in Set.Ico (0 : ℝ) 1, w₂ t * dyadicHaar1D (j : ℤ) m t := by
    have hint (w : ℝ → ℝ) (hw : MemLp w 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
        IntegrableOn (fun t ↦ w t * dyadicHaar1D (j : ℤ) m t) (Set.Ico (0 : ℝ) 1) volume := by
      refine (hw.integrable one_le_two).norm.mono'
        (hw.aestronglyMeasurable.mul
          (by rw [dyadicHaar1D_def]; exact (measurable_haar1D _ _).aestronglyMeasurable)) ?_
      filter_upwards with t
      change ‖w t * dyadicHaar1D (j : ℤ) m t‖ ≤ ‖w t‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, dyadicHaar1D_def]
      exact (mul_le_mul_of_nonneg_left (abs_haar1D_le_one (levelToShape (j : ℤ)) m t)
        (abs_nonneg (w t))).trans_eq (mul_one |w t|)
    simp_rw [add_mul]; exact integral_add (hint w₁ hw₁) (hint w₂ hw₂)
  have hneg (w : ℝ → ℝ) (j m : ℕ) :
      ∫ t in Set.Ico (0 : ℝ) 1, (-w t) * dyadicHaar1D (j : ℤ) m t =
        -(∫ t in Set.Ico (0 : ℝ) 1, w t * dyadicHaar1D (j : ℤ) m t) := by
    simp_rw [neg_mul]; exact integral_neg _
  have hp_add := parseval_dyadicHaar1D (hu.add hv)
  have hp_sub := parseval_dyadicHaar1D (hu.sub hv)
  have hp_u := parseval_dyadicHaar1D hu
  have hp_v := parseval_dyadicHaar1D hv
  have hnorm_sum : Summable fun j ↦ ‖term j‖ := by
    refine ((hp_u.summable.add hp_v.summable).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)]
    have hcs :
        |∑ m ∈ Finset.range (2 ^ j),
            (∫ t in Set.Ico (0 : ℝ) 1, u t * dyadicHaar1D (j : ℤ) m t) *
              (∫ t in Set.Ico (0 : ℝ) 1, v t * dyadicHaar1D (j : ℤ) m t)| ≤
          (1 / 2 : ℝ) * (∑ m ∈ Finset.range (2 ^ j),
            |∫ t in Set.Ico (0 : ℝ) 1, u t * dyadicHaar1D (j : ℤ) m t| ^ 2 +
            ∑ m ∈ Finset.range (2 ^ j),
              |∫ t in Set.Ico (0 : ℝ) 1, v t * dyadicHaar1D (j : ℤ) m t| ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [abs_mul]
      nlinarith [sq_nonneg (|∫ t in Set.Ico (0 : ℝ) 1, u t * dyadicHaar1D (j : ℤ) m t| -
        |∫ t in Set.Ico (0 : ℝ) 1, v t * dyadicHaar1D (j : ℤ) m t|)]
    calc (2 : ℝ) ^ j * |∑ m ∈ Finset.range (2 ^ j), _|
        ≤ (2 : ℝ) ^ j * ((1 / 2 : ℝ) * _) := mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = _ := by ring
  refine ⟨hnorm_sum, ?_⟩
  have hpol := (hp_add.sub hp_sub).mul_left (1 / 4 : ℝ)
  have hterm_eq (j : ℕ) :
      term j =
        (1 / 4 : ℝ) *
          ((2 : ℝ) ^ j * ∑ m ∈ Finset.range (2 ^ j),
            |∫ x in Set.Ico (0 : ℝ) 1, (u + v) x * dyadicHaar1D (j : ℤ) m x| ^ 2 -
           (2 : ℝ) ^ j * ∑ m ∈ Finset.range (2 ^ j),
            |∫ x in Set.Ico (0 : ℝ) 1, (u - v) x * dyadicHaar1D (j : ℤ) m x| ^ 2) := by
    symm; dsimp only [term]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hcomm : (1 / 4 : ℝ) * ((2 : ℝ) ^ j * ∑ x ∈ Finset.range (2 ^ j),
        (|∫ x_1 in Set.Ico (0 : ℝ) 1, (u + v) x_1 * dyadicHaar1D (j : ℤ) x x_1| ^ 2 -
          |∫ x_1 in Set.Ico (0 : ℝ) 1, (u - v) x_1 * dyadicHaar1D (j : ℤ) x x_1| ^ 2)) =
        (2 : ℝ) ^ j * ∑ m ∈ Finset.range (2 ^ j),
          ((1 / 4 : ℝ) *
            (|∫ x in Set.Ico (0 : ℝ) 1, (u + v) x * dyadicHaar1D (j : ℤ) m x| ^ 2 -
              |∫ x in Set.Ico (0 : ℝ) 1, (u - v) x * dyadicHaar1D (j : ℤ) m x| ^ 2)) := by
      rw [← Finset.mul_sum]; ring
    rw [hcomm]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 := hlin u v hu hv j m
    have h2 := hlin u (-v) hu hv.neg j m
    change ∫ t in Set.Ico (0 : ℝ) 1, (u t + (-v t)) * dyadicHaar1D (j : ℤ) m t =
        (∫ t in Set.Ico (0 : ℝ) 1, u t * dyadicHaar1D (j : ℤ) m t) +
          ∫ t in Set.Ico (0 : ℝ) 1, (-v t) * dyadicHaar1D (j : ℤ) m t at h2
    rw [hneg] at h2
    change (1 / 4 : ℝ) * (|∫ x in Set.Ico (0 : ℝ) 1, (u x + v x) * _| ^ 2 -
      |∫ x in Set.Ico (0 : ℝ) 1, (u x + -v x) * _| ^ 2) = _
    rw [sq_abs, sq_abs, h1, h2]; ring
  have hlim_eq :
      (1 / 4 : ℝ) *
        (((∫ x in Set.Ico (0 : ℝ) 1, ((u + v) x) ^ 2) -
            (∫ x in Set.Ico (0 : ℝ) 1, (u + v) x * dyadicHaar1D (-1) 0 x) ^ 2) -
         ((∫ x in Set.Ico (0 : ℝ) 1, ((u - v) x) ^ 2) -
            (∫ x in Set.Ico (0 : ℝ) 1, (u - v) x * dyadicHaar1D (-1) 0 x) ^ 2)) =
        (∫ t in Set.Ico (0 : ℝ) 1, u t * v t) -
          (∫ t in Set.Ico (0 : ℝ) 1, u t) * (∫ t in Set.Ico (0 : ℝ) 1, v t) := by
    rw [hmean_eq (u + v), hmean_eq (u - v)]
    have hu_int : IntegrableOn u (Set.Ico (0 : ℝ) 1) volume := hu.integrable one_le_two
    have hv_int : IntegrableOn v (Set.Ico (0 : ℝ) 1) volume := hv.integrable one_le_two
    have huv_add : MemLp (u + v) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := hu.add hv
    have huv_sub : MemLp (u - v) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := hu.sub hv
    have hsq_diff :
        (∫ x in Set.Ico (0 : ℝ) 1, ((u + v) x) ^ 2) -
          (∫ x in Set.Ico (0 : ℝ) 1, ((u - v) x) ^ 2) =
          4 * ∫ x in Set.Ico (0 : ℝ) 1, u x * v x := by
      rw [← integral_sub huv_add.integrable_sq huv_sub.integrable_sq,
        show (fun x ↦ ((u + v) x) ^ 2 - ((u - v) x) ^ 2) = fun x ↦ 4 * (u x * v x) by
          ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring,
        integral_const_mul]
    have h_add_i : ∫ x in Set.Ico (0 : ℝ) 1, (u + v) x =
        (∫ x in Set.Ico (0 : ℝ) 1, u x) + ∫ x in Set.Ico (0 : ℝ) 1, v x :=
      integral_add hu_int hv_int
    have h_sub_i : ∫ x in Set.Ico (0 : ℝ) 1, (u - v) x =
        (∫ x in Set.Ico (0 : ℝ) 1, u x) - ∫ x in Set.Ico (0 : ℝ) 1, v x :=
      integral_sub hu_int hv_int
    change (1 / 4 : ℝ) * (((∫ x in Set.Ico (0 : ℝ) 1, ((u + v) x) ^ 2) -
        (∫ x in Set.Ico (0 : ℝ) 1, (u + v) x) ^ 2) -
      ((∫ x in Set.Ico (0 : ℝ) 1, ((u - v) x) ^ 2) -
        (∫ x in Set.Ico (0 : ℝ) 1, (u - v) x) ^ 2)) = _
    rw [h_add_i, h_sub_i]
    linarith [hsq_diff]
  rw [hlim_eq] at hpol
  exact hpol.congr_fun hterm_eq

private lemma hasSum_fin_d_haar_inner {d : ℕ} (u v : Fin d → ℝ → ℝ)
    (hu : ∀ i, MemLp (u i) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (hv : ∀ i, MemLp (v i) 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    HasSum (fun j : Fin d → ℕ ↦
      (2 : ℝ) ^ (∑ i : Fin d, j i) * ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
        (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, u i t * dyadicHaar1D (j i : ℤ) (m i) t) *
          (∏ i : Fin d, ∫ t in Set.Ico (0 : ℝ) 1, v i t * dyadicHaar1D (j i : ℤ) (m i) t))
      (∏ i : Fin d,
        ((∫ t in Set.Ico (0 : ℝ) 1, u i t * v i t) -
          (∫ t in Set.Ico (0 : ℝ) 1, u i t) * (∫ t in Set.Ico (0 : ℝ) 1, v i t))) := by
  have h1d := fun i ↦ polarized_parseval_dyadicHaar1D (hu i) (hv i)
  have hpi := (hasSum_fin_pi_prod
    (fun i j ↦ (2 : ℝ) ^ j * ∑ m ∈ Finset.range (2 ^ j),
      (∫ t in Set.Ico (0 : ℝ) 1, u i t * dyadicHaar1D (j : ℤ) m t) *
        (∫ t in Set.Ico (0 : ℝ) 1, v i t * dyadicHaar1D (j : ℤ) m t))
    (fun i ↦ (∫ t in Set.Ico (0 : ℝ) 1, u i t * v i t) -
      (∫ t in Set.Ico (0 : ℝ) 1, u i t) * (∫ t in Set.Ico (0 : ℝ) 1, v i t))
    (fun i ↦ (h1d i).2) (fun i ↦ (h1d i).1)).2
  refine hpi.congr_fun fun j ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [dyadicPosFinset_def]
  have hrange (i : Fin d) : dyadicLevelBound (j i : ℤ) = 2 ^ (j i) := dyadicLevelBound_natCast _
  simp_rw [hrange]
  exact (Finset.prod_univ_sum (t := fun i ↦ Finset.range (2 ^ (j i)))
    (f := fun i m ↦
      (∫ t in Set.Ico (0 : ℝ) 1, u i t * dyadicHaar1D (j i : ℤ) m t) *
        (∫ t in Set.Ico (0 : ℝ) 1, v i t * dyadicHaar1D (j i : ℤ) m t))).symm

private lemma memLp_id_Ico : MemLp (fun t : ℝ ↦ t) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2.le

private lemma memLp_ind_Ioo (p : ℝ) :
    MemLp ((Set.Ioo p 1).indicator (1 : ℝ → ℝ)) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  refine MemLp.of_bound (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable 1 ?_
  filter_upwards with t; by_cases ht : t ∈ Set.Ioo p 1 <;> simp [ht]

private lemma cov_id_id_Ico :
    (∫ t in Set.Ico (0 : ℝ) 1, t * t) -
      (∫ t in Set.Ico (0 : ℝ) 1, t) * (∫ t in Set.Ico (0 : ℝ) 1, t) = 1 / 12 := by
  have h2 : ∫ t in Set.Ico (0 : ℝ) 1, t * t = 1 / 3 := by
    rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      show (fun t : ℝ ↦ t * t) = fun t ↦ t ^ 2 by ext; ring, integral_pow]; norm_num
  have h1 : ∫ t in Set.Ico (0 : ℝ) 1, t = 1 / 2 := by
    rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]; norm_num
  rw [h2, h1]; norm_num

private lemma cov_id_ind_Ico {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    (∫ t in Set.Ico (0 : ℝ) 1, t * (Set.Ioo p 1).indicator (1 : ℝ → ℝ) t) -
      (∫ t in Set.Ico (0 : ℝ) 1, t) *
        (∫ t in Set.Ico (0 : ℝ) 1, (Set.Ioo p 1).indicator (1 : ℝ → ℝ) t) =
      p * (1 - p) / 2 := by
  have hsub : Set.Ioo p 1 ⊆ Set.Ico (0 : ℝ) 1 := fun _ ht ↦ ⟨hp.1.trans ht.1.le, ht.2⟩
  have hcross : ∫ t in Set.Ico (0 : ℝ) 1, t * (Set.Ioo p 1).indicator (1 : ℝ → ℝ) t =
      (1 - p ^ 2) / 2 := by
    have hEq : (fun t : ℝ ↦ t * (Set.Ioo p 1).indicator (1 : ℝ → ℝ) t) =
        (Set.Ioo p 1).indicator fun t ↦ t := by
      ext t; by_cases ht : t ∈ Set.Ioo p 1 <;> simp [ht]
    rw [hEq, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hp.2.le,
      integral_id]; ring
  have h1 : ∫ t in Set.Ico (0 : ℝ) 1, t = 1 / 2 := by
    rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]; norm_num
  have hind : ∫ t in Set.Ico (0 : ℝ) 1, (Set.Ioo p 1).indicator (1 : ℝ → ℝ) t = 1 - p := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
      show (1 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from rfl, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2.le)]
  rw [hcross, h1, hind]; ring

private lemma cov_ind_ind_Ico {p q : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    (∫ t in Set.Ico (0 : ℝ) 1,
        (Set.Ioo p 1).indicator (1 : ℝ → ℝ) t * (Set.Ioo q 1).indicator (1 : ℝ → ℝ) t) -
      (∫ t in Set.Ico (0 : ℝ) 1, (Set.Ioo p 1).indicator (1 : ℝ → ℝ) t) *
        (∫ t in Set.Ico (0 : ℝ) 1, (Set.Ioo q 1).indicator (1 : ℝ → ℝ) t) =
      min p q - p * q := by
  have hind (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
      ∫ t in Set.Ico (0 : ℝ) 1, (Set.Ioo r 1).indicator (1 : ℝ → ℝ) t = 1 - r := by
    have hsub : Set.Ioo r 1 ⊆ Set.Ico (0 : ℝ) 1 := fun _ ht ↦ ⟨hr.1.trans ht.1.le, ht.2⟩
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
      show (1 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from rfl, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hr.2.le)]
  have hprod : (fun t : ℝ ↦ (Set.Ioo p 1).indicator (1 : ℝ → ℝ) t *
      (Set.Ioo q 1).indicator (1 : ℝ → ℝ) t) =
      (Set.Ioo (max p q) 1).indicator (1 : ℝ → ℝ) := by
    ext t
    by_cases hmv : max p q < t ∧ t < 1
    · rcases hmv with ⟨hm, ht1⟩
      simp [Set.mem_Ioo, hm, ht1, (le_max_left p q).trans_lt hm, (le_max_right p q).trans_lt hm]
    · have hnotm : t ∉ Set.Ioo (max p q) 1 := hmv
      rw [Set.indicator_of_notMem hnotm]
      by_cases ht1 : t < 1
      · have hnot : ¬ max p q < t := fun h ↦ hmv ⟨h, ht1⟩
        rcases not_and_or.mp (max_lt_iff.not.mp hnot) with hp' | hq'
        · have hnotp : t ∉ Set.Ioo p 1 := fun h ↦ hp' h.1
          rw [Set.indicator_of_notMem hnotp, zero_mul]
        · have hnotq : t ∉ Set.Ioo q 1 := fun h ↦ hq' h.1
          rw [Set.indicator_of_notMem hnotq, mul_zero]
      · simp [Set.mem_Ioo, ht1]
  have hmax : max p q ∈ Set.Ico (0 : ℝ) 1 := ⟨hp.1.trans (le_max_left p q), max_lt hp.2 hq.2⟩
  rw [hprod, hind _ hmax, hind p hp, hind q hq]
  have hsum : max p q + min p q = p + q := max_add_min p q
  linarith

/-- Haar-series expansion of the squared normalized extreme $L_2$-discrepancy: for every
configuration $\mathcal{P} \subset [0, 1)^d$,
$(L_{2, N}^{\mathrm{extr}}(\mathcal{P}))^2 = \sum_{\mathbf{j} \in \mathbb{N}_0^d} 2^{|\mathbf{j}|}
\sum_{\mathbf{m} \in \mathbb{D}_{\mathbf{j}}} |\langle \Delta_{\mathcal{P}}([0, \cdot)),
h_{\mathbf{j}, \mathbf{m}} \rangle|^2$. -/
theorem normL2ExtremeDiscrepancySq_eq_tsum_haar {d N : ℕ} {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ unitCube d) :
    normL2ExtremeDiscrepancySq P =
      ∑' j : Fin d → ℕ,
        (2 : ℝ) ^ (∑ i : Fin d, j i) *
          ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            |haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m| ^ 2 := by
  let cid (j m : ℕ) : ℝ := ∫ t in Set.Ico (0 : ℝ) 1, t * dyadicHaar1D (j : ℤ) m t
  let cind (p : ℝ) (j m : ℕ) : ℝ :=
    ∫ t in Set.Ico (0 : ℝ) 1, (Set.Ioo p 1).indicator (1 : ℝ → ℝ) t * dyadicHaar1D (j : ℤ) m t
  have hS_id := hasSum_fin_d_haar_inner (fun _ : Fin d ↦ fun t ↦ t)
    (fun _ : Fin d ↦ fun t ↦ t) (fun _ ↦ memLp_id_Ico) (fun _ ↦ memLp_id_Ico)
  simp_rw [cov_id_id_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
    at hS_id
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hLHS : normL2ExtremeDiscrepancySq P = ((12 : ℝ) ^ d)⁻¹ := by
      rw [normL2ExtremeDiscrepancySq_eq_unitCube]
      have hinner : Set.EqOn
          (fun x ↦ ∫ y in Set.pi Set.univ (fun i ↦ Set.Ioo (x i) 1),
            (normalizedLocalDiscrepancy P (axisBox x y)) ^ 2)
          (fun x ↦ ∏ i : Fin d, (1 - x i) ^ 3 / 3) (unitCube d) := fun x hx ↦ by
        dsimp only
        have hy_congr : Set.EqOn
            (fun y ↦ (normalizedLocalDiscrepancy P (axisBox x y)) ^ 2)
            (fun y ↦ ∏ i : Fin d, (y i - x i) ^ 2)
            (Set.pi Set.univ fun i ↦ Set.Ioo (x i) 1) := fun y hy ↦ by
          dsimp only
          rw [normalizedLocalDiscrepancy_zero_pts, neg_sq,
            volume_real_axisBox fun i ↦ (hy i (Set.mem_univ i)).1.le, Finset.prod_pow]
        rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hy_congr,
          volume_pi, Measure.restrict_pi_pi,
          integral_fintype_prod_eq_prod (f := fun i u ↦ (u - x i) ^ 2)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hxi := mem_unitCube.mp hx i
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hxi.2.le,
          intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (x i),
          sub_self, integral_pow]; ring
      rw [setIntegral_congr_fun (measurableSet_unitCube d) hinner,
        setIntegral_unitCube_prod_eq fun _ u ↦ (1 - u) ^ 3 / 3]
      have h1d_cube : ∫ u in Set.Ico (0 : ℝ) 1, (1 - u) ^ 3 / 3 = (12 : ℝ)⁻¹ := by
        rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_left (fun w : ℝ ↦ w ^ 3) 1,
          sub_self, sub_zero, integral_pow]; norm_num
      simp_rw [h1d_cube, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    have hcoeff0 (j m : Fin d → ℕ) :
        haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m =
          -(∏ i : Fin d, cid (j i) (m i)) := by
      rw [haarCoeffPair_def]
      have hcongr : Set.EqOn
          (fun x ↦ anchoredDiscrepancyFun P x * dyadicHaarFun (fun i ↦ (j i : ℤ)) m x)
          (fun x ↦ -(∏ i : Fin d, x i * dyadicHaar1D (j i : ℤ) (m i) (x i)))
          (unitCube d) := fun x hx ↦ by
        dsimp only
        rw [anchoredDiscrepancyFun_zero_pts P fun i ↦ (mem_unitCube.mp hx i).1,
          dyadicHaarFun_def, neg_mul, Finset.prod_mul_distrib]
      rw [setIntegral_congr_fun (measurableSet_unitCube d) hcongr, integral_neg,
        setIntegral_unitCube_prod_eq fun i t ↦ t * dyadicHaar1D (j i : ℤ) (m i) t]
    rw [hLHS, ← hS_id.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sq_abs, hcoeff0]; ring
  · have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcoeff_pos (j m : Fin d → ℕ) :
        haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m =
          ((N : ℝ)⁻¹ * ∑ k : Fin N, ∏ i : Fin d, cind (P k i) (j i) (m i)) -
            ∏ i : Fin d, cid (j i) (m i) := by
      rw [haarCoeffPair_def]
      have hpt_int (k : Fin N) :
          IntegrableOn
            (fun t : Fin d → ℝ ↦
              ∏ i : Fin d, (Set.Ioo (P k i) 1).indicator (1 : ℝ → ℝ) (t i) *
                dyadicHaar1D (j i : ℤ) (m i) (t i)) (unitCube d) volume := by
        have hmp : Measurable (fun t : Fin d → ℝ ↦
            ∏ i : Fin d, (Set.Ioo (P k i) 1).indicator (1 : ℝ → ℝ) (t i) *
              dyadicHaar1D (j i : ℤ) (m i) (t i)) :=
          Finset.measurable_prod _ fun i _ ↦ by
            have hm1 : Measurable (dyadicHaar1D (j i : ℤ) (m i)) := by
              rw [dyadicHaar1D_def]; exact measurable_haar1D _ _
            exact ((measurable_const.indicator measurableSet_Ioo).comp
              (measurable_pi_apply i)).mul (hm1.comp (measurable_pi_apply i))
        refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
          hmp.aestronglyMeasurable 1 ?_
        filter_upwards with t; rw [Real.norm_eq_abs, Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        rw [abs_mul, dyadicHaar1D_def]
        have h1 : |(Set.Ioo (P k i) 1).indicator (1 : ℝ → ℝ) (t i)| ≤ 1 := by
          by_cases ht : t i ∈ Set.Ioo (P k i) 1 <;> simp [ht]
        exact (mul_le_mul h1 (abs_haar1D_le_one _ _ _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      have hid_int :
          IntegrableOn
            (fun t : Fin d → ℝ ↦ ∏ i : Fin d, t i * dyadicHaar1D (j i : ℤ) (m i) (t i))
            (unitCube d) volume := by
        have hmid : Measurable (fun t : Fin d → ℝ ↦
            ∏ i : Fin d, t i * dyadicHaar1D (j i : ℤ) (m i) (t i)) :=
          Finset.measurable_prod _ fun i _ ↦ by
            have hm1 : Measurable (dyadicHaar1D (j i : ℤ) (m i)) := by
              rw [dyadicHaar1D_def]; exact measurable_haar1D _ _
            exact (measurable_pi_apply i).mul (hm1.comp (measurable_pi_apply i))
        refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
          hmid.aestronglyMeasurable 1 ?_
        filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with t ht
        rw [Real.norm_eq_abs, Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (mem_unitCube.mp ht i).1, dyadicHaar1D_def]
        exact (mul_le_mul (mem_unitCube.mp ht i).2.le (abs_haar1D_le_one _ _ _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have hcongr : Set.EqOn
          (fun t ↦ anchoredDiscrepancyFun P t * dyadicHaarFun (fun i ↦ (j i : ℤ)) m t)
          (fun t ↦ (N : ℝ)⁻¹ * (∑ k : Fin N,
              ∏ i : Fin d, (Set.Ioo (P k i) 1).indicator (1 : ℝ → ℝ) (t i) *
                dyadicHaar1D (j i : ℤ) (m i) (t i)) -
            ∏ i : Fin d, t i * dyadicHaar1D (j i : ℤ) (m i) (t i))
          (unitCube d) := fun t ht ↦ by
        dsimp only
        rw [anchoredDiscrepancyFun_apply, normalizedLocalDiscrepancy_eq_div_sub hN,
          volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp ht i).1,
          cast_pointCount_eq_sum_indicator, dyadicHaarFun_def, sub_mul, div_eq_mul_inv,
          mul_comm _ (N : ℝ)⁻¹, mul_assoc, Finset.sum_mul, Finset.prod_mul_distrib]
        congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hind_eq : (axisBox 0 t).indicator (1 : (Fin d → ℝ) → ℝ) (P k) =
            ∏ i : Fin d, (Set.Ioo (P k i) 1).indicator (1 : ℝ → ℝ) (t i) := by
          have hiff : P k ∈ axisBox 0 t ↔ ∀ i, t i ∈ Set.Ioo (P k i) 1 := by
            rw [mem_axisBox]
            refine forall_congr' fun i ↦ ?_
            have hpi := mem_unitCube.mp (hP k) i; have hti := mem_unitCube.mp ht i
            simp [Set.mem_Ico, Set.mem_Ioo, hpi.1, hti.2]
          by_cases hk : P k ∈ axisBox 0 t
          · rw [Set.indicator_of_mem hk, Pi.one_apply]
            exact (Finset.prod_eq_one fun i _ ↦ by
              rw [Set.indicator_of_mem (hiff.mp hk i), Pi.one_apply]).symm
          · rw [Set.indicator_of_notMem hk]
            have hnot := hiff.not.mp hk; push Not at hnot; rcases hnot with ⟨i, hi⟩
            exact (Finset.prod_eq_zero (Finset.mem_univ i)
              (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm
        rw [hind_eq, ← Finset.prod_mul_distrib]
      rw [setIntegral_congr_fun (measurableSet_unitCube d) hcongr,
        integral_sub ((integrable_finsetSum _ fun k _ ↦ hpt_int k).const_mul _) hid_int,
        integral_const_mul, integral_finsetSum _ fun k _ ↦ hpt_int k,
        setIntegral_unitCube_prod_eq fun i t ↦ t * dyadicHaar1D (j i : ℤ) (m i) t]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦
        setIntegral_unitCube_prod_eq fun i t ↦
          (Set.Ioo (P k i) 1).indicator (1 : ℝ → ℝ) t * dyadicHaar1D (j i : ℤ) (m i) t
    have hS_cross (k : Fin N) :
        HasSum (fun j : Fin d → ℕ ↦ (2 : ℝ) ^ (∑ i : Fin d, j i) *
          ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            (∏ i : Fin d, cid (j i) (m i)) * (∏ i : Fin d, cind (P k i) (j i) (m i)))
          (((2 : ℝ) ^ d)⁻¹ * ∏ i : Fin d, P k i * (1 - P k i)) := by
      have hs := hasSum_fin_d_haar_inner (fun _ : Fin d ↦ fun t ↦ t)
        (fun i ↦ (Set.Ioo (P k i) 1).indicator 1) (fun _ ↦ memLp_id_Ico)
        (fun i ↦ memLp_ind_Ioo (P k i))
      have hval : (∏ i : Fin d,
          ((∫ t in Set.Ico (0 : ℝ) 1, t * (Set.Ioo (P k i) 1).indicator (1 : ℝ → ℝ) t) -
            (∫ t in Set.Ico (0 : ℝ) 1, t) *
              (∫ t in Set.Ico (0 : ℝ) 1, (Set.Ioo (P k i) 1).indicator (1 : ℝ → ℝ) t))) =
          ((2 : ℝ) ^ d)⁻¹ * ∏ i : Fin d, P k i * (1 - P k i) := by
        calc _ = ∏ i : Fin d, (P k i * (1 - P k i) / 2) :=
              Finset.prod_congr rfl fun i _ ↦ cov_id_ind_Ico (mem_unitCube.mp (hP k) i)
          _ = _ := by
              rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                div_eq_inv_mul]
      rwa [hval] at hs
    have hS_pair (k l : Fin N) :
        HasSum (fun j : Fin d → ℕ ↦ (2 : ℝ) ^ (∑ i : Fin d, j i) *
          ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            (∏ i : Fin d, cind (P k i) (j i) (m i)) *
              (∏ i : Fin d, cind (P l i) (j i) (m i)))
          (∏ i : Fin d, (min (P k i) (P l i) - P k i * P l i)) := by
      have hs := hasSum_fin_d_haar_inner (fun i ↦ (Set.Ioo (P k i) 1).indicator 1)
        (fun i ↦ (Set.Ioo (P l i) 1).indicator 1) (fun i ↦ memLp_ind_Ioo (P k i))
        (fun i ↦ memLp_ind_Ioo (P l i))
      have hval : (∏ i : Fin d, _) = ∏ i : Fin d, (min (P k i) (P l i) - P k i * P l i) :=
        Finset.prod_congr rfl fun i _ ↦
          cov_ind_ind_Ico (mem_unitCube.mp (hP k) i) (mem_unitCube.mp (hP l) i)
      rwa [hval] at hs
    have hS_cross_sum :
        HasSum (fun j : Fin d → ℕ ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)),
          (2 : ℝ) ^ (∑ i : Fin d, j i) * ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            (∏ i : Fin d, cid (j i) (m i)) * (∏ i : Fin d, cind (P k i) (j i) (m i)))
          (∑ k : Fin N, ((2 : ℝ) ^ d)⁻¹ * ∏ i : Fin d, P k i * (1 - P k i)) :=
      hasSum_sum fun k _ ↦ hS_cross k
    have hS_pair_inner (k : Fin N) :
        HasSum (fun j : Fin d → ℕ ↦ ∑ l ∈ (Finset.univ : Finset (Fin N)),
          (2 : ℝ) ^ (∑ i : Fin d, j i) * ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            (∏ i : Fin d, cind (P k i) (j i) (m i)) * (∏ i : Fin d, cind (P l i) (j i) (m i)))
          (∑ l : Fin N, ∏ i : Fin d, (min (P k i) (P l i) - P k i * P l i)) :=
      hasSum_sum fun l _ ↦ hS_pair k l
    have hS_pair_sum :
        HasSum (fun j : Fin d → ℕ ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)),
          ∑ l ∈ (Finset.univ : Finset (Fin N)),
            (2 : ℝ) ^ (∑ i : Fin d, j i) * ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
              (∏ i : Fin d, cind (P k i) (j i) (m i)) * (∏ i : Fin d, cind (P l i) (j i) (m i)))
          (∑ k : Fin N, ∑ l : Fin N, ∏ i : Fin d, (min (P k i) (P l i) - P k i * P l i)) :=
      hasSum_sum fun k _ ↦ hS_pair_inner k
    have hS_tot :=
      (hS_id.sub (hS_cross_sum.mul_left (2 * (N : ℝ)⁻¹))).add
        (hS_pair_sum.mul_left (((N : ℝ) ^ 2)⁻¹))
    have htot_congr : HasSum
        (fun j : Fin d → ℕ ↦ (2 : ℝ) ^ (∑ i : Fin d, j i) *
          ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            |haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m| ^ 2)
        (((12 : ℝ) ^ d)⁻¹ -
          2 * (N : ℝ)⁻¹ * ∑ k : Fin N, ((2 : ℝ) ^ d)⁻¹ * ∏ i : Fin d, P k i * (1 - P k i) +
          ((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin N, ∑ l : Fin N,
            ∏ i : Fin d, (min (P k i) (P l i) - P k i * P l i)) := by
      refine hS_tot.congr_fun fun j ↦ ?_
      symm
      set w : ℝ := (2 : ℝ) ^ (∑ i : Fin d, j i)
      set D : Finset (Fin d → ℕ) := dyadicPosFinset (fun i ↦ (j i : ℤ))
      have hcross_eq :
          2 * (N : ℝ)⁻¹ * ∑ k : Fin N, w * ∑ m ∈ D,
              (∏ i : Fin d, cid (j i) (m i)) * (∏ i : Fin d, cind (P k i) (j i) (m i)) =
            w * ∑ m ∈ D, (2 * (N : ℝ)⁻¹ * (∏ i : Fin d, cid (j i) (m i)) *
              ∑ k : Fin N, ∏ i : Fin d, cind (P k i) (j i) (m i)) := by
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (2 * (N : ℝ)⁻¹) w, mul_assoc]
        congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hpair_eq :
          ((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin N, ∑ l : Fin N, w * ∑ m ∈ D,
              (∏ i : Fin d, cind (P k i) (j i) (m i)) * (∏ i : Fin d, cind (P l i) (j i) (m i)) =
            w * ∑ m ∈ D, ((N : ℝ) ^ 2)⁻¹ *
              (∑ k : Fin N, ∏ i : Fin d, cind (P k i) (j i) (m i)) ^ 2 := by
        have hpull :
            (∑ k : Fin N, ∑ l : Fin N, w * ∑ m ∈ D,
                (∏ i : Fin d, cind (P k i) (j i) (m i)) *
                  (∏ i : Fin d, cind (P l i) (j i) (m i))) =
              w * ∑ k : Fin N, ∑ l : Fin N, ∑ m ∈ D,
                (∏ i : Fin d, cind (P k i) (j i) (m i)) *
                  (∏ i : Fin d, cind (P l i) (j i) (m i)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hpull, ← mul_assoc, mul_comm ((N : ℝ) ^ 2)⁻¹ w, mul_assoc]
        congr 1
        have hswap :
            (∑ k : Fin N, ∑ l : Fin N, ∑ m ∈ D,
                (∏ i : Fin d, cind (P k i) (j i) (m i)) *
                  (∏ i : Fin d, cind (P l i) (j i) (m i))) =
              ∑ m ∈ D, (∑ k : Fin N, ∏ i : Fin d, cind (P k i) (j i) (m i)) ^ 2 := by
          trans ∑ k : Fin N, ∑ m ∈ D, ∑ l : Fin N,
              (∏ i : Fin d, cind (P k i) (j i) (m i)) *
                (∏ i : Fin d, cind (P l i) (j i) (m i))
          · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hswap, Finset.mul_sum]
      rw [hcross_eq, hpair_eq]
      change w * ∑ m ∈ D, (∏ i : Fin d, cid (j i) (m i)) * (∏ i : Fin d, cid (j i) (m i)) -
          w * ∑ m ∈ D, _ + w * ∑ m ∈ D, _ =
        w * ∑ m ∈ D, |haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m| ^ 2
      rw [← mul_sub, ← mul_add]
      congr 1
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sq_abs, hcoeff_pos]
      set A : ℝ := ∑ k : Fin N, ∏ i : Fin d, cind (P k i) (j i) (m i)
      set B : ℝ := ∏ i : Fin d, cid (j i) (m i)
      field_simp [hNr]; ring
    rw [normL2ExtremeDiscrepancySq_of_pos hN, l2ExtremeDiscrepancySq_eq_warnock hP,
      htot_congr.tsum_eq, ← Finset.mul_sum]
    field_simp [hNr]

/-- The normalized extreme $L_2$-discrepancy is dominated by the normalized star
$L_2$-discrepancy for every configuration $\mathcal{P} \subset [0, 1)^d$. -/
theorem normL2ExtremeDiscrepancy_le_normL2StarDiscrepancy {d N : ℕ}
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) :
    normL2ExtremeDiscrepancy P ≤ normL2StarDiscrepancy P := by
  rw [normL2ExtremeDiscrepancy_def, normL2StarDiscrepancy_def]
  refine Real.sqrt_le_sqrt ?_
  rw [normL2ExtremeDiscrepancySq_eq_tsum_haar hP, normL2StarDiscrepancySq_eq_tsum_haar P]
  let emb : (Fin d → ℕ) ↪ (Fin d → {k : ℤ // -1 ≤ k}) :=
    ⟨fun j i ↦ ⟨(j i : ℤ), by omega⟩, fun j₁ j₂ h ↦
      funext fun i ↦ Int.ofNat.inj (congrArg Subtype.val (congrFun h i))⟩
  have hsum : Summable (haarParsevalLevelTerm (anchoredDiscrepancyFun P)) :=
    (summable_haarParsevalLevel (memLp_anchoredDiscrepancyFun P)).congr fun j ↦
      (haarParsevalLevelTerm_def (anchoredDiscrepancyFun P) j).symm
  refine Real.tsum_le_of_sum_le
    (fun j ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) fun S ↦ ?_
  calc ∑ j ∈ S, (2 : ℝ) ^ (∑ i : Fin d, j i) *
          ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            |haarCoeffPair (anchoredDiscrepancyFun P) (fun i ↦ (j i : ℤ)) m| ^ 2
      = ∑ k ∈ S.map emb, haarParsevalLevelTerm (anchoredDiscrepancyFun P) k := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [haarParsevalLevelTerm_def]
          have hemb : (fun i ↦ (emb j i : ℤ)) = fun i ↦ (j i : ℤ) := rfl
          rw [hemb, haarLevelOrder_natCast]
    _ ≤ ∑' j : Fin d → {k : ℤ // -1 ≤ k}, haarParsevalLevelTerm (anchoredDiscrepancyFun P) j :=
        hsum.sum_le_tsum (S.map emb) fun k _ ↦
          haarParsevalLevelTerm_nonneg (anchoredDiscrepancyFun P) k
    _ = _ := tsum_congr fun j ↦ haarParsevalLevelTerm_def _ j

/-- Domination of the normalized extreme $L_2$-discrepancy by the $\mathrm{BMO}$-discrepancy:
for every $\mathcal{P} \subset [0, 1)^d$,
$L_{2, N}^{\mathrm{extr}}(\mathcal{P}) \le \|\Delta_{\mathcal{P}}\|_{\mathrm{BMO}}$. -/
theorem normL2ExtremeDiscrepancy_le_bmoDiscrepancy {d N : ℕ}
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d) :
    normL2ExtremeDiscrepancy P ≤ bmoDiscrepancy P := by
  have hle_enn :
      ENNReal.ofReal (normL2ExtremeDiscrepancySq P) ≤
        eBMOSeminormSq (anchoredDiscrepancyFun P) := by
    have hU0 : volume (unitCube d) ≠ 0 := by rw [volume_unitCube]; exact one_ne_zero
    rw [eBMOSeminormSq_def]
    refine le_iSup_of_le (unitCube d) (le_iSup_of_le (measurableSet_unitCube d)
      (le_iSup_of_le Subset.rfl (le_iSup_of_le hU0 ?_)))
    rw [volume_unitCube, inv_one, one_mul, normL2ExtremeDiscrepancySq_eq_tsum_haar hP,
      ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (summable_haarExtremeDiscrepancyTerm P)]
    refine le_of_eq (tsum_congr fun j ↦ ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsub : dyadicIntervalBox (fun i ↦ (j i : ℤ)) m ⊆ unitCube d := by
      rw [dyadicIntervalBox_natCast]
      exact DyadicBox.toSet_subset_unitCube fun i ↦
        ⟨Int.natCast_nonneg _, by
          have hmi : m i < 2 ^ (j i) := by simpa using mem_dyadicPosFinset.mp hm i
          change (m i : ℤ) < (2 : ℤ) ^ (j i)
          exact_mod_cast hmi⟩
    rw [iSup_pos hsub, sq_abs]
  have htop : eBMOSeminormSq (anchoredDiscrepancyFun P) ≠ ⊤ :=
    ((eBMOSeminormSq_anchoredDiscrepancyFun_le_one P).trans_lt ENNReal.one_lt_top).ne
  have hsq_le : normL2ExtremeDiscrepancySq P ≤ bmoDiscrepancy P ^ 2 := by
    rw [bmoDiscrepancy_def, bmoSeminorm_sq]
    exact (ENNReal.toReal_ofReal (normL2ExtremeDiscrepancySq_nonneg P)) ▸
      ENNReal.toReal_mono htop hle_enn
  rw [normL2ExtremeDiscrepancy_def, ← Real.sqrt_sq (bmoDiscrepancy_nonneg P)]
  exact Real.sqrt_le_sqrt hsq_le

end Papers.arxiv_2301_06853
