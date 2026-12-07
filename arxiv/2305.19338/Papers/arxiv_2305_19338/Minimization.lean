module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2305_19338.Functionals
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_19338.ApproxMeasure
import Papers.arxiv_2305_19338.ConcavityKernel

/-!
# Concavity of `F_{k,m}` on `M_φ`

This module formalizes Proposition `\ref{concavity}` of `arXiv:2305.19338v2` (Section 3,
lines 438–548): concavity of `F_{k,m}` on `M_φ` for every integer `k ≥ 3` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2305_19338.concavity`: Proposition `\ref{concavity}`, concavity of `F_{k,m}` on
  `M_φ` for `k ≥ 3`.
* `Papers.arxiv_2305_19338.concavity_real`: real-weight form of `concavity` for `t ∈ [0, 1]`.

## Source correspondence

* Section 3 (`arXiv:2305.19338v2`, lines 438–548): `concavity`, `concavity_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

open MeasureTheory Filter Function
open scoped ENNReal NNReal Topology

section Concavity

private lemma concavity_finComb {k m : ℕ} (hk : 3 ≤ k) {φ : ℝ} {a b : ℝ≥0∞} (hab : a + b = 1)
    {s₁ s₂ : Finset (Set.Icc (0 : ℝ) 1)} {w₁ w₂ : Set.Icc (0 : ℝ) 1 → ℝ}
    (hw10 : ∀ x ∈ s₁, 0 ≤ w₁ x) (hw11 : ∑ x ∈ s₁, w₁ x = 1)
    (hw20 : ∀ x ∈ s₂, 0 ≤ w₂ x) (hw21 : ∑ x ∈ s₂, w₂ x = 1)
    (hmean1 : ∑ x ∈ s₁, w₁ x * (x : ℝ) = φ)
    (hmean2 : ∑ x ∈ s₂, w₂ x * (x : ℝ) = φ) :
    a.toReal * F_km k m (finCombProb s₁ w₁ hw10 hw11) +
        b.toReal * F_km k m (finCombProb s₂ w₂ hw20 hw21) ≤
      F_km k m (ProbabilityMeasure.convexComb hab
        (finCombProb s₁ w₁ hw10 hw11) (finCombProb s₂ w₂ hw20 hw21)) := by
  classical
  have ha_top : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb_top : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have ha_real : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one]
  let pt0 : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let pt1 : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  let S : Finset (Set.Icc (0 : ℝ) 1) := s₁ ∪ s₂ ∪ {pt0, pt1}
  let p : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ if x ∈ s₁ then w₁ x else 0
  let q : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ if x ∈ s₂ then w₂ x else 0
  let w : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ a.toReal * p x + b.toReal * q x
  have hp0 : ∀ x ∈ S, 0 ≤ p x := fun x _ ↦ by
    dsimp only [p]
    split_ifs with hx
    · exact hw10 x hx
    · exact le_rfl
  have hq0 : ∀ x ∈ S, 0 ≤ q x := fun x _ ↦ by
    dsimp only [q]
    split_ifs with hx
    · exact hw20 x hx
    · exact le_rfl
  have hw0 : ∀ x ∈ S, 0 ≤ w x := fun x hx ↦
    add_nonneg (mul_nonneg ENNReal.toReal_nonneg (hp0 x hx))
      (mul_nonneg ENNReal.toReal_nonneg (hq0 x hx))
  have hs1S : s₁ ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hs2S : s₂ ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hp1 : ∑ x ∈ S, p x = 1 := by
    rw [← Finset.sum_subset hs1S fun x _ hx ↦ show p x = 0 from ite_eq_right hx]
    exact (Finset.sum_congr rfl fun x hx ↦ show p x = w₁ x from ite_eq_left hx).trans hw11
  have hq1 : ∑ x ∈ S, q x = 1 := by
    rw [← Finset.sum_subset hs2S fun x _ hx ↦ show q x = 0 from ite_eq_right hx]
    exact (Finset.sum_congr rfl fun x hx ↦ show q x = w₂ x from ite_eq_left hx).trans hw21
  have hw1 : ∑ x ∈ S, w x = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1, mul_one, ha_real]
  have hmean_p : ∑ x ∈ S, p x * (x : ℝ) = φ := by
    rw [← Finset.sum_subset hs1S fun x _ hx ↦ by rw [show p x = 0 from ite_eq_right hx, zero_mul]]
    exact (Finset.sum_congr rfl fun x hx ↦ by rw [show p x = w₁ x from ite_eq_left hx]).trans
      hmean1
  have hmean_q : ∑ x ∈ S, q x * (x : ℝ) = φ := by
    rw [← Finset.sum_subset hs2S fun x _ hx ↦ by rw [show q x = 0 from ite_eq_right hx, zero_mul]]
    exact (Finset.sum_congr rfl fun x hx ↦ by rw [show q x = w₂ x from ite_eq_left hx]).trans
      hmean2
  have hμ_eq : finCombProb s₁ w₁ hw10 hw11 = finCombProb S p hp0 hp1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_finCombProb, toMeasure_finCombProb, finCombMeasure_def, finCombMeasure_def]
    calc (∑ x ∈ s₁, ENNReal.ofReal (w₁ x) • Measure.dirac x)
        = ∑ x ∈ s₁, ENNReal.ofReal (p x) • Measure.dirac x :=
          Finset.sum_congr rfl fun x hx ↦ by rw [show p x = w₁ x from ite_eq_left hx]
      _ = ∑ x ∈ S, ENNReal.ofReal (p x) • Measure.dirac x :=
          Finset.sum_subset hs1S fun x _ hx ↦ by
            rw [show p x = 0 from ite_eq_right hx, ENNReal.ofReal_zero, zero_smul]
  have hν_eq : finCombProb s₂ w₂ hw20 hw21 = finCombProb S q hq0 hq1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_finCombProb, toMeasure_finCombProb, finCombMeasure_def, finCombMeasure_def]
    calc (∑ x ∈ s₂, ENNReal.ofReal (w₂ x) • Measure.dirac x)
        = ∑ x ∈ s₂, ENNReal.ofReal (q x) • Measure.dirac x :=
          Finset.sum_congr rfl fun x hx ↦ by rw [show q x = w₂ x from ite_eq_left hx]
      _ = ∑ x ∈ S, ENNReal.ofReal (q x) • Measure.dirac x :=
          Finset.sum_subset hs2S fun x _ hx ↦ by
            rw [show q x = 0 from ite_eq_right hx, ENNReal.ofReal_zero, zero_smul]
  have hcomb_eq : ProbabilityMeasure.convexComb hab
      (finCombProb s₁ w₁ hw10 hw11) (finCombProb s₂ w₂ hw20 hw21) = finCombProb S w hw0 hw1 := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_convexComb, hμ_eq, hν_eq, toMeasure_finCombProb,
      toMeasure_finCombProb, toMeasure_finCombProb, finCombMeasure_def, finCombMeasure_def,
      finCombMeasure_def, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [smul_smul, smul_smul, ← ENNReal.ofReal_toReal ha_top, ← ENNReal.ofReal_toReal hb_top,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← add_smul, ← ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (hp0 x hx))
        (mul_nonneg ENNReal.toReal_nonneg (hq0 x hx))]
  rw [hcomb_eq, hμ_eq, hν_eq]
  have hpt0 : pt0 ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hpt1 : pt1 ∈ S :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have h01 : pt0 ≠ pt1 := fun h ↦ by
    have hval : (0 : ℝ) = 1 := congrArg Subtype.val h
    norm_num at hval
  have hcard2 : 2 ≤ S.card := by
    rw [← Finset.card_pair h01]
    exact Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨hpt0, Finset.singleton_subset_iff.mpr hpt1⟩)
  set L := S.card - 1
  have hL : 1 ≤ L := by omega
  have hcard : S.card = L + 1 := by omega
  let e := S.orderEmbOfFin hcard
  let xs : Fin (L + 1) → ℝ := fun i ↦ (e i : ℝ)
  let pi : Fin (L + 1) → ℝ := fun i ↦ p (e i)
  let qi : Fin (L + 1) → ℝ := fun i ↦ q (e i)
  let r : Fin (L + 1) → ℝ := fun i ↦ pi i - qi i
  have hmono : StrictMono xs := fun _ _ hij ↦ Subtype.coe_lt_coe.mpr (e.strictMono hij)
  have h_img : Finset.univ.image e = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.mem_range.symm.trans (by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe)
  have hxs0 : xs 0 = 0 := by
    have hpt0_mem : pt0 ∈ Finset.univ.image e := h_img.symm ▸ hpt0
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hpt0_mem
    have hle : xs 0 ≤ 0 := by
      simpa [xs, hj, pt0] using Subtype.coe_le_coe.mpr (e.monotone (Fin.zero_le j))
    linarith [(e 0).2.1]
  have hxsL : xs ⟨L, Nat.lt_succ_self L⟩ = 1 := by
    have hpt1_mem : pt1 ∈ Finset.univ.image e := h_img.symm ▸ hpt1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hpt1_mem
    have hjle : j ≤ ⟨L, Nat.lt_succ_self L⟩ := Fin.mk_le_mk.mpr (by omega)
    have h1le : 1 ≤ xs ⟨L, Nat.lt_succ_self L⟩ := by
      simpa [xs, hj, pt1] using Subtype.coe_le_coe.mpr (e.monotone hjle)
    linarith [(e ⟨L, Nat.lt_succ_self L⟩).2.2]
  have hsum_e : ∀ f : Set.Icc (0 : ℝ) 1 → ℝ, ∑ i : Fin (L + 1), f (e i) = ∑ x ∈ S, f x :=
    fun f ↦ by
      rw [← h_img]
      exact (Finset.sum_image (fun _ _ _ _ hab ↦ e.injective hab)).symm
  have hr0 : ∑ i : Fin (L + 1), r i = 0 := by
    simp only [r, Finset.sum_sub_distrib]
    rw [show (∑ i : Fin (L + 1), pi i) = ∑ x ∈ S, p x from hsum_e p,
      show (∑ i : Fin (L + 1), qi i) = ∑ x ∈ S, q x from hsum_e q, hp1, hq1, sub_self]
  have hr1 : ∑ i : Fin (L + 1), r i * xs i = 0 := by
    rw [show (∑ i : Fin (L + 1), r i * xs i) = (∑ i, pi i * xs i) - ∑ i, qi i * xs i by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [r]; ring,
      show (∑ i : Fin (L + 1), pi i * xs i) = ∑ x ∈ S, p x * (x : ℝ) from
        hsum_e (fun x ↦ p x * (x : ℝ)),
      show (∑ i : Fin (L + 1), qi i * xs i) = ∑ x ∈ S, q x * (x : ℝ) from
        hsum_e (fun x ↦ q x * (x : ℝ)),
      hmean_p, hmean_q, sub_self]
  have hcont_g : Continuous fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      g_km k m ((z.1 : ℝ) / k) ((z.2 : ℝ) / k) :=
    (continuous_g_km k m).comp
      (((continuous_subtype_val.comp continuous_fst).div_const _).prodMk
        ((continuous_subtype_val.comp continuous_snd).div_const _))
  have hF_eval : ∀ (u : Set.Icc (0 : ℝ) 1 → ℝ) (hu0 : ∀ x ∈ S, 0 ≤ u x) (hu1 : ∑ x ∈ S, u x = 1),
      F_km k m (finCombProb S u hu0 hu1) =
        (∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
            u (e i) * u (e j) * g_km k m (xs i / k) (xs j / k)) -
          ∑ i : Fin (L + 1), u (e i) * h_km k m (xs i / k) := by
    intro u hu0 hu1
    rw [F_km_apply,
      integral_prod_finCombProb (G := fun x y ↦ g_km k m ((x : ℝ) / k) ((y : ℝ) / k))
        hu0 hu1 hu0 hu1 hcont_g,
      integral_finCombProb hu0 hu1 (f := fun x : Set.Icc (0 : ℝ) 1 ↦ h_km k m ((x : ℝ) / k))
        ((continuous_h_km k m).comp (continuous_subtype_val.div_const _)),
      ← hsum_e (fun x ↦ u x * h_km k m ((x : ℝ) / k))]
    congr 1
    rw [← hsum_e (fun x ↦ ∑ y ∈ S, u x * u y * g_km k m ((x : ℝ) / k) ((y : ℝ) / k))]
    exact Finset.sum_congr rfl fun i _ ↦
      (hsum_e (fun y ↦ u (e i) * u y * g_km k m (xs i / k) ((y : ℝ) / k))).symm
  have hdiff : F_km k m (finCombProb S w hw0 hw1) -
      (a.toReal * F_km k m (finCombProb S p hp0 hp1) +
        b.toReal * F_km k m (finCombProb S q hq0 hq1)) =
      -(a.toReal * b.toReal) * ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        r i * r j * g_km k m (xs i / k) (xs j / k) := by
    rw [hF_eval w hw0 hw1, hF_eval p hp0 hp1, hF_eval q hq0 hq1]
    have hlin : (∑ i : Fin (L + 1), w (e i) * h_km k m (xs i / k)) -
        (a.toReal * ∑ i, pi i * h_km k m (xs i / k) +
          b.toReal * ∑ i, qi i * h_km k m (xs i / k)) = 0 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by dsimp only [w, pi, qi]; ring
    have hquad : (∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
          w (e i) * w (e j) * g_km k m (xs i / k) (xs j / k)) -
        (a.toReal * ∑ i, ∑ j, pi i * pi j * g_km k m (xs i / k) (xs j / k) +
          b.toReal * ∑ i, ∑ j, qi i * qi j * g_km k m (xs i / k) (xs j / k)) =
        -(a.toReal * b.toReal) * ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
          r i * r j * g_km k m (xs i / k) (xs j / k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoef : w (e i) * w (e j) - (a.toReal * (pi i * pi j) + b.toReal * (qi i * qi j)) =
          -(a.toReal * b.toReal) * (r i * r j) := by
        have ha1 : a.toReal - 1 = -b.toReal := by linarith
        have hb1 : b.toReal - 1 = -a.toReal := by linarith
        dsimp only [w, pi, qi, r]
        calc (a.toReal * p (e i) + b.toReal * q (e i)) *
              (a.toReal * p (e j) + b.toReal * q (e j)) -
              (a.toReal * (p (e i) * p (e j)) + b.toReal * (q (e i) * q (e j)))
            = a.toReal * (a.toReal - 1) * (p (e i) * p (e j)) +
                b.toReal * (b.toReal - 1) * (q (e i) * q (e j)) +
                a.toReal * b.toReal * (p (e i) * q (e j) + q (e i) * p (e j)) := by ring
          _ = -(a.toReal * b.toReal) * ((p (e i) - q (e i)) * (p (e j) - q (e j))) := by
              rw [ha1, hb1]; ring
      calc w (e i) * w (e j) * g_km k m (xs i / k) (xs j / k) -
            (a.toReal * (pi i * pi j * g_km k m (xs i / k) (xs j / k)) +
              b.toReal * (qi i * qi j * g_km k m (xs i / k) (xs j / k)))
          = (w (e i) * w (e j) - (a.toReal * (pi i * pi j) + b.toReal * (qi i * qi j))) *
              g_km k m (xs i / k) (xs j / k) := by ring
        _ = -(a.toReal * b.toReal) * (r i * r j * g_km k m (xs i / k) (xs j / k)) := by
            rw [hcoef]; ring
    linarith [hlin, hquad]
  have hg_nonpos : ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
      r i * r j * g_km k m (xs i / k) (xs j / k) ≤ 0 := by
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hr_one_sub : ∑ i : Fin (L + 1), r i * (1 - xs i) = 0 := by
      rw [show (∑ i : Fin (L + 1), r i * (1 - xs i)) = (∑ i, r i) - ∑ i, r i * xs i by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hr0, hr1, sub_zero]
    have hg_split : ∀ i j : Fin (L + 1), g_km k m (xs i / k) (xs j / k) =
        ((1 - xs j) * Real.negMulLog (1 - xs i) + (1 - xs i) * Real.negMulLog (1 - xs j)) +
          Real.negMulLog (xs i / k + xs j / k +
            ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * xs i * xs j / (k : ℝ) ^ 2) +
          (∑ j_idx ∈ Finset.Ico 1 k, Real.negMulLog (xs i / k + xs j / k -
            (2 * (k : ℝ) - (j_idx : ℝ) + 1) * xs i * xs j / (k : ℝ) ^ 2)) +
          (1 - xs i) * (1 - xs j) * Real.log m := fun i j ↦ by
      have hC_sum : (∑ j_idx ∈ Finset.Ico 1 k, Real.negMulLog (xs i / k + xs j / k -
          (2 * (k : ℝ) - (j_idx : ℝ) + 1) * (xs i / k) * (xs j / k))) =
          ∑ j_idx ∈ Finset.Ico 1 k, Real.negMulLog (xs i / k + xs j / k -
            (2 * (k : ℝ) - (j_idx : ℝ) + 1) * xs i * xs j / (k : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun j_idx _ ↦ congrArg Real.negMulLog (by ring)
      rw [g_km_apply, show (1 - (k : ℝ) * (xs i / k)) * (1 - (k : ℝ) * (xs j / k)) =
          (1 - xs i) * (1 - xs j) by field_simp [hk_ne],
        Real.negMulLog_mul (1 - xs i) (1 - xs j),
        show xs i / k + xs j / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * (xs i / k) * (xs j / k) =
          xs i / k + xs j / k + ((k : ℝ) * ((k : ℝ) - 1) / 2 - 1) * xs i * xs j / (k : ℝ) ^ 2 by
            ring,
        hC_sum]
    simp_rw [hg_split, mul_add, Finset.sum_add_distrib]
    have h_van1a : (∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        r i * r j * ((1 - xs j) * Real.negMulLog (1 - xs i))) = 0 := by
      rw [show (∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
            r i * r j * ((1 - xs j) * Real.negMulLog (1 - xs i))) =
          (∑ i, r i * Real.negMulLog (1 - xs i)) * (∑ j, r j * (1 - xs j)) by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
        hr_one_sub, mul_zero]
    have h_van1b : (∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        r i * r j * ((1 - xs i) * Real.negMulLog (1 - xs j))) = 0 := by
      rw [show (∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
            r i * r j * ((1 - xs i) * Real.negMulLog (1 - xs j))) =
          (∑ i, r i * (1 - xs i)) * (∑ j, r j * Real.negMulLog (1 - xs j)) by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
        hr_one_sub, zero_mul]
    have h_van2 : (∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
        r i * r j * ((1 - xs i) * (1 - xs j) * Real.log m)) = 0 := by
      rw [show (∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
            r i * r j * ((1 - xs i) * (1 - xs j) * Real.log m)) =
          (∑ i, r i * (1 - xs i)) * (∑ j, r j * (1 - xs j)) * Real.log m by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
        hr_one_sub, zero_mul, zero_mul]
    have h_sumC : (∑ i : Fin (L + 1), ∑ j : Fin (L + 1), r i * r j *
        ∑ j_idx ∈ Finset.Ico 1 k, Real.negMulLog (xs i / k + xs j / k -
          (2 * (k : ℝ) - (j_idx : ℝ) + 1) * xs i * xs j / (k : ℝ) ^ 2)) ≤ 0 := by
      rw [show (∑ i : Fin (L + 1), ∑ j : Fin (L + 1), r i * r j *
            ∑ j_idx ∈ Finset.Ico 1 k, Real.negMulLog (xs i / k + xs j / k -
              (2 * (k : ℝ) - (j_idx : ℝ) + 1) * xs i * xs j / (k : ℝ) ^ 2)) =
          ∑ j_idx ∈ Finset.Ico 1 k, ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
            r i * r j * Real.negMulLog (xs i / k + xs j / k -
              (2 * (k : ℝ) - (j_idx : ℝ) + 1) * xs i * xs j / (k : ℝ) ^ 2) by
        simp_rw [Finset.mul_sum]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (L + 1))))
          (t := Finset.Ico 1 k)]]
      refine Finset.sum_nonpos fun j_idx hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      exact termC_kernel_nonpos hk hj.1 hj.2 hL hmono hxs0 hxsL hr0 hr1
    rw [h_van1a, h_van1b, h_van2, zero_add, zero_add, add_zero]
    linarith [termB_kernel_nonpos hk hL hmono hxs0 hxsL hr0 hr1, h_sumC]
  have hdiff_nonneg : 0 ≤ -(a.toReal * b.toReal) * ∑ i : Fin (L + 1), ∑ j : Fin (L + 1),
      r i * r j * g_km k m (xs i / k) (xs j / k) :=
    mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) hg_nonpos
  linarith [hdiff, hdiff_nonneg]

/-- Proposition `\ref{concavity}` (`arXiv:2305.19338v2`, Section 3): for every integer `k ≥ 3`,
the functional `F_{k,m}` is concave on the moment space `M_φ`. -/
theorem concavity (k m : ℕ) (hk : 3 ≤ k) {φ : ℝ} {a b : ℝ≥0∞} (hab : a + b = 1)
    {μ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)} (hμ : μ ∈ M_phi φ) (hν : ν ∈ M_phi φ) :
    a.toReal * F_km k m μ + b.toReal * F_km k m ν ≤
      F_km k m (ProbabilityMeasure.convexComb hab μ ν) := by
  have happrox : ∀ n : ℕ,
      a.toReal * F_km k m (approxProb μ n) + b.toReal * F_km k m (approxProb ν n) ≤
        F_km k m (ProbabilityMeasure.convexComb hab (approxProb μ n) (approxProb ν n)) := by
    intro n
    have hμn := approxProb_mem_M_phi hμ n
    have hνn := approxProb_mem_M_phi hν n
    rw [mem_M_phi_iff, approxProb_def, integral_finCombProb _ _ continuous_subtype_val] at hμn hνn
    simp_rw [approxProb_def]
    exact concavity_finComb hk hab (fun x _ ↦ approxWeight_nonneg μ n x) (approxWeight_sum μ n)
      (fun x _ ↦ approxWeight_nonneg ν n x) (approxWeight_sum ν n) hμn hνn
  have hlhs : Tendsto (fun n ↦ a.toReal * F_km k m (approxProb μ n) +
      b.toReal * F_km k m (approxProb ν n)) atTop
      (𝓝 (a.toReal * F_km k m μ + b.toReal * F_km k m ν)) :=
    (((continuous_F_km k m).continuousAt.tendsto.comp (tendsto_approxProb μ)).const_mul _).add
      (((continuous_F_km k m).continuousAt.tendsto.comp (tendsto_approxProb ν)).const_mul _)
  have hrhs : Tendsto (fun n ↦
      F_km k m (ProbabilityMeasure.convexComb hab (approxProb μ n) (approxProb ν n))) atTop
      (𝓝 (F_km k m (ProbabilityMeasure.convexComb hab μ ν))) :=
    (continuous_F_km k m).continuousAt.tendsto.comp
      ((continuous_convexComb hab).continuousAt.tendsto.comp
        ((tendsto_approxProb μ).prodMk_nhds (tendsto_approxProb ν)))
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall happrox)

/-- Real-weight form of `concavity` for `t ∈ [0, 1]`. -/
theorem concavity_real (k m : ℕ) (hk : 3 ≤ k) {φ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {μ ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)} (hμ : μ ∈ M_phi φ) (hν : ν ∈ M_phi φ) :
    t * F_km k m μ + (1 - t) * F_km k m ν ≤
      F_km k m (ProbabilityMeasure.convexComb (a := ENNReal.ofReal t)
        (b := ENNReal.ofReal (1 - t))
        (by rw [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1)]; simp) μ ν) := by
  have h := concavity k m hk (a := ENNReal.ofReal t) (b := ENNReal.ofReal (1 - t))
    (by rw [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1)]; simp) hμ hν
  rwa [ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)] at h

end Concavity

end Papers.arxiv_2305_19338
