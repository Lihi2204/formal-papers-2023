module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe, Dan Lascu, "Hausdorff
   dimension of exceptional sets arising in $\theta$-expansions", arXiv:2309.12662 (v1),
   https://arxiv.org/abs/2309.12662v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12662.Cylinders

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Mass-Distribution Lower Bound Criterion for Bounded-Digit Cylinders

This module formalizes endpoint separation for infinite $\theta$-expansions, the telescoping
continuant sum identity, and  of Sebe and Lascu (`arXiv:2309.12662v1`).

## Main declarations

- `Papers.arxiv_2309_12662.infThetaEval_ne_finThetaEvalReal_zero`,
  `Papers.arxiv_2309_12662.mem_cylinderClosed_infThetaEval_iff`: irrationality separation of
  infinite $\theta$-expansions from finite cylinder endpoints.
- `Papers.arxiv_2309_12662.dimH_bounded_ge_of_cylinder_sum_le`: mass-distribution lower bound
  criterion.
- `Papers.arxiv_2309_12662.cylinder_sum_identity`: telescoping continuant denominator identity.

## Source correspondence

- `main.tex` (`arXiv:2309.12662v1`):
  - : `dimH_bounded_ge_of_cylinder_sum_le`
  - Equation `(3.9)`: `cylinder_sum_identity`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_12662

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal

/-! ### Separation of Infinite $\theta$-Expansions from Finite Cylinder Endpoints -/

/-- No infinite $\theta$-expansion `infThetaEval m α` with `∀ i, m ≤ α i` equals a finite
rational evaluation `finThetaEvalReal m l 0` with `∀ a ∈ l, m ≤ a`. -/
theorem infThetaEval_ne_finThetaEvalReal_zero {m : ℕ} (hm : 1 ≤ m) {α : ℕ → ℕ}
    (hα : ∀ i, m ≤ α i) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    infThetaEval m α ≠ finThetaEvalReal m l 0 := by
  induction l generalizing α with
  | nil =>
    rw [finThetaEvalReal_nil]
    exact (infThetaEval_mem_Ioo hm hα).1.ne'
  | cons a rest ih =>
    have ha : m ≤ a := hl a List.mem_cons_self
    have hrest : ∀ b ∈ rest, m ≤ b := fun b hb ↦ hl b (List.mem_cons_of_mem a hb)
    have hα_shift : ∀ i, m ≤ α (1 + i) := fun i ↦ hα (1 + i)
    have hsplit : infThetaEval m α =
        ((α 0 : ℝ) * theta m + infThetaEval m fun i ↦ α (1 + i))⁻¹ := by
      have h1 := infThetaEval_eq_finThetaEvalReal hm hα 1
      simpa using h1
    rw [finThetaEvalReal_cons, hsplit]
    intro heq
    have hθ := theta_pos hm
    have hinf_mem := infThetaEval_mem_Ioo hm hα_shift
    have hfin_nn : 0 ≤ finThetaEvalReal m rest 0 := by
      rcases eq_or_ne rest [] with rfl | hne
      · simp
      · exact (finThetaEvalReal_zero_mem_Ioc hm hne hrest).1.le
    have hfin_le : finThetaEvalReal m rest 0 ≤ theta m := by
      rcases eq_or_ne rest [] with rfl | hne
      · simp [hθ.le]
      · exact (finThetaEvalReal_zero_mem_Ioc hm hne hrest).2
    have hsum : (α 0 : ℝ) * theta m + infThetaEval m (fun i ↦ α (1 + i)) =
        (a : ℝ) * theta m + finThetaEvalReal m rest 0 :=
      inv_inj.mp heq
    have hdigit_eq : α 0 = a := by
      by_contra hne
      have hdiff_tail : |(infThetaEval m (fun i ↦ α (1 + i))) - finThetaEvalReal m rest 0| <
          theta m := by
        rw [abs_lt]
        constructor <;> linarith [hinf_mem.1, hinf_mem.2, hfin_nn, hfin_le]
      have hdiff_lead : theta m ≤ |((a : ℝ) - (α 0 : ℝ)) * theta m| := by
        rw [abs_mul, abs_of_pos hθ]
        refine le_mul_of_one_le_left hθ.le ?_
        have hsub : ((a : ℤ) - (α 0 : ℤ)) ≠ 0 := by omega
        have habs : (1 : ℤ) ≤ |(a : ℤ) - (α 0 : ℤ)| := Int.one_le_abs hsub
        exact_mod_cast habs
      have heq_diff : (infThetaEval m (fun i ↦ α (1 + i))) - finThetaEvalReal m rest 0 =
          ((a : ℝ) - (α 0 : ℝ)) * theta m := by linarith
      have habs_eq : |(infThetaEval m (fun i ↦ α (1 + i))) - finThetaEvalReal m rest 0| =
          |((a : ℝ) - (α 0 : ℝ)) * theta m| := congrArg abs heq_diff
      linarith
    have htail_eq : infThetaEval m (fun i ↦ α (1 + i)) = finThetaEvalReal m rest 0 := by
      rw [hdigit_eq] at hsum
      linarith
    exact ih hα_shift hrest htail_eq

/-- Closed-cylinder membership for an infinite $\theta$-expansion `infThetaEval m α` coincides
with prefix matching: `infThetaEval m α ∈ cylinderClosed m l ↔ (List.range l.length).map α = l`. -/
theorem mem_cylinderClosed_infThetaEval_iff {m : ℕ} (hm : 1 ≤ m) {α : ℕ → ℕ}
    (hα : ∀ i, m ≤ α i) {l : List ℕ} (hl : ∀ a ∈ l, m ≤ a) :
    infThetaEval m α ∈ cylinderClosed m l ↔ (List.range l.length).map α = l := by
  constructor
  · intro hclosed
    by_contra hne
    set u := (List.range l.length).map α
    have hu : ∀ a ∈ u, m ≤ a := fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      exact hα i
    have hlen : u.length = l.length := by simp [u]
    have h1 : ¬ u <+: l := fun hp ↦ hne (hp.eq_of_length hlen)
    have h2 : ¬ l <+: u := fun hp ↦ hne (hp.eq_of_length hlen.symm).symm
    have hdisj := disjoint_cylinderOpen_of_not_prefix hm hu hl h1 h2
    have hopen_u := infThetaEval_mem_cylinderOpen hm hα l.length
    have hnot_open : infThetaEval m α ∉ cylinderOpen m l :=
      Set.disjoint_left.mp hdisj hopen_u
    have hθ := theta_pos hm
    have he0 : finThetaEvalReal m l 0 = convNum m l / convDen m l := by
      rw [finThetaEvalReal_eq_div hm hl le_rfl]
      simp
    have heθ : finThetaEvalReal m l (theta m) =
        (convNum m l + theta m * convNumPrev m l) /
          (convDen m l + theta m * convDenPrev m l) :=
      finThetaEvalReal_eq_div hm hl hθ.le
    have hne0 : infThetaEval m α ≠ convNum m l / convDen m l := by
      rw [← he0]
      exact infThetaEval_ne_finThetaEvalReal_zero hm hα hl
    have hneθ : infThetaEval m α ≠
        (convNum m l + theta m * convNumPrev m l) /
          (convDen m l + theta m * convDenPrev m l) := by
      rw [← heθ]
      rcases l.eq_nil_or_concat with rfl | ⟨v, a, rfl⟩
      · rw [finThetaEvalReal_nil]
        exact (infThetaEval_mem_Ioo hm hα).2.ne
      · rw [List.concat_eq_append] at hl ⊢
        rw [finThetaEvalReal_append_singleton_theta]
        refine infThetaEval_ne_finThetaEvalReal_zero hm hα fun b hb ↦ ?_
        rcases List.mem_append.mp hb with hb | hb
        · exact hl b (List.mem_append_left [a] hb)
        · rw [List.mem_singleton.mp hb]
          exact Nat.le_succ_of_le (hl a (by simp))
    rw [cylinderClosed_def] at hclosed
    rw [cylinderOpen_def] at hnot_open
    rcases Nat.even_or_odd l.length with he | ho
    · simp only [he, ↓reduceIte, Set.mem_Icc] at hclosed
      simp only [he, ↓reduceIte, Set.mem_Ioo, not_and_or, not_lt] at hnot_open
      rcases hnot_open with hle | hle
      · exact hne0 (le_antisymm hle hclosed.1)
      · exact hneθ (le_antisymm hclosed.2 hle)
    · have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
      simp only [hne_ev, ↓reduceIte, Set.mem_Icc] at hclosed
      simp only [hne_ev, ↓reduceIte, Set.mem_Ioo, not_and_or, not_lt] at hnot_open
      rcases hnot_open with hle | hle
      · exact hneθ (le_antisymm hle hclosed.1)
      · exact hne0 (le_antisymm hclosed.2 hle)
  · intro heq
    rw [← heq]
    exact infThetaEval_mem_cylinderClosed hm hα l.length

/-! ### Mass-Distribution Lower Bound Criterion -/

private def prefixList {m M : ℕ} (n : ℕ)
    (x : Finset.Iic n → Fin (M - m + 1)) : List ℕ :=
  (List.range (n + 1)).map fun i ↦
    if h : i ≤ n then m + (x ⟨i, Finset.mem_Iic.mpr h⟩).1 else m

private lemma prefixList_length {m M : ℕ} (n : ℕ)
    (x : Finset.Iic n → Fin (M - m + 1)) :
    (prefixList n x).length = n + 1 := by
  simp [prefixList]

private lemma prefixList_mem {m M : ℕ} (hM : m ≤ M) (n : ℕ)
    (x : Finset.Iic n → Fin (M - m + 1)) :
    ∀ a ∈ prefixList n x, m ≤ a ∧ a ≤ M := by
  intro a ha
  rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
  split_ifs with h
  · have hlt : (x ⟨i, Finset.mem_Iic.mpr h⟩).1 < M - m + 1 :=
      (x ⟨i, Finset.mem_Iic.mpr h⟩).isLt
    omega
  · omega

private lemma prefixList_zero {m M : ℕ}
    (x : Finset.Iic 0 → Fin (M - m + 1)) :
    prefixList 0 x = [m + (x ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1] := by
  simp [prefixList]

private lemma prefixList_succ {m M : ℕ} (n : ℕ)
    (y : Finset.Iic (n + 1) → Fin (M - m + 1)) :
    prefixList (n + 1) y =
      prefixList n
          (fun i : Finset.Iic n ↦
            y ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans n.le_succ)⟩) ++
        [m + (y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1] := by
  rw [prefixList, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · refine List.map_congr_left fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    have hin1 : i ≤ n + 1 := hin.trans n.le_succ
    rw [dite_eq_left hin, dite_eq_left hin1]
  · simp

private lemma prefixList_frestrictLe_eq {m M : ℕ} (n : ℕ)
    (α : ℕ → Fin (M - m + 1)) :
    prefixList n (Preorder.frestrictLe n α) =
      (List.range (n + 1)).map fun i ↦ m + (α i).1 := by
  rw [prefixList]
  refine List.map_congr_left fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  rw [dite_eq_left hin]
  rfl

private lemma frestrictLe_eq_iff_prefixList {m M : ℕ} (n : ℕ)
    (α : ℕ → Fin (M - m + 1)) (y : Finset.Iic n → Fin (M - m + 1)) :
    Preorder.frestrictLe n α = y ↔
      ((List.range (n + 1)).map fun i ↦ m + (α i).1) = prefixList n y := by
  rw [← prefixList_frestrictLe_eq n α]
  constructor
  · rintro rfl
    rfl
  · intro heq
    ext ⟨i, hi⟩
    have hin : i ≤ n := Finset.mem_Iic.mp hi
    have hi_lt : i < n + 1 := Nat.lt_succ_of_le hin
    have hget := congrArg (fun l : List ℕ ↦ l[i]?) heq
    simp only [prefixList, List.getElem?_map, List.getElem?_range hi_lt, Option.map_some,
      Option.some.injEq] at hget
    rw [dite_eq_left hin, dite_eq_left hin] at hget
    exact Nat.add_left_cancel hget

private noncomputable def stepPMF {m M : ℕ} (hm : 1 ≤ m) (s : ℝ)
    (l : List ℕ) (hl : ∀ a ∈ l, m ≤ a ∧ a ≤ M) : PMF (Fin (M - m + 1)) :=
  let w : Fin (M - m + 1) → ℝ≥0∞ :=
    fun a ↦ ENNReal.ofReal (Metric.diam (cylinder m (l ++ [m + a.1])) ^ s)
  let W : ℝ≥0∞ := ∑ a : Fin (M - m + 1), w a
  have ha₀ : Fin (M - m + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have hmem₀ : ∀ b ∈ l ++ [m + ha₀.1], m ≤ b := fun b hb ↦
    (List.mem_append.mp hb).elim (fun h ↦ (hl b h).1) fun h ↦ by
      rw [List.mem_singleton.mp h]
      exact Nat.le_add_right m ha₀.1
  have hpos₀ : 0 < Metric.diam (cylinder m (l ++ [m + ha₀.1])) ^ s :=
    Real.rpow_pos_of_pos (diam_cylinder_pos hm hmem₀) s
  have hW0 : W ≠ 0 := by
    intro h0
    have hle : w ha₀ ≤ W :=
      Finset.single_le_sum (f := w) (fun _ _ ↦ zero_le) (Finset.mem_univ ha₀)
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  have hWtop : W ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  PMF.ofFintype (fun a ↦ w a / W)
    (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, ENNReal.div_self hW0 hWtop])

private lemma stepPMF_apply_le {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M) {s : ℝ}
    (hsum : ∀ u : List ℕ, (∀ b ∈ u, m ≤ b ∧ b ≤ M) →
      Metric.diam (cylinder m u) ^ s ≤
        ∑ k ∈ Finset.Icc m M, Metric.diam (cylinder m (u ++ [k])) ^ s)
    (l : List ℕ) (hl : ∀ b ∈ l, m ≤ b ∧ b ≤ M) (a : Fin (M - m + 1)) :
    (stepPMF hm s l hl).toMeasure {a} ≤
      ENNReal.ofReal
        (Metric.diam (cylinder m (l ++ [m + a.1])) ^ s / Metric.diam (cylinder m l) ^ s) := by
  have hm_l : ∀ b ∈ l, m ≤ b := fun b hb ↦ (hl b hb).1
  have hdiam_l : 0 < Metric.diam (cylinder m l) := diam_cylinder_pos hm hm_l
  have hpow_l : 0 < Metric.diam (cylinder m l) ^ s := Real.rpow_pos_of_pos hdiam_l s
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), stepPMF, PMF.ofFintype_apply]
  dsimp only
  set w : Fin (M - m + 1) → ℝ≥0∞ :=
    fun b ↦ ENNReal.ofReal (Metric.diam (cylinder m (l ++ [m + b.1])) ^ s)
  set W : ℝ≥0∞ := ∑ b : Fin (M - m + 1), w b
  have hsum_sub : ∑ b : Fin (M - m + 1), Metric.diam (cylinder m (l ++ [m + b.1])) ^ s =
      ∑ k ∈ Finset.Icc m M, Metric.diam (cylinder m (l ++ [k])) ^ s := by
    refine Finset.sum_bij (fun b _ ↦ m + b.1)
      (fun b _ ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right m b.1, by omega⟩)
      (fun b₁ _ b₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - m, by have := Finset.mem_Icc.mp hk; omega⟩,
        Finset.mem_univ _, by have := Finset.mem_Icc.mp hk; dsimp; omega⟩)
      (fun _ _ ↦ rfl)
  have hW_ge : ENNReal.ofReal (Metric.diam (cylinder m l) ^ s) ≤ W := by
    have hle : Metric.diam (cylinder m l) ^ s ≤
        ∑ b : Fin (M - m + 1), Metric.diam (cylinder m (l ++ [m + b.1])) ^ s :=
      (hsum l hl).trans_eq hsum_sub.symm
    calc
      ENNReal.ofReal (Metric.diam (cylinder m l) ^ s)
        ≤ ENNReal.ofReal
            (∑ b : Fin (M - m + 1), Metric.diam (cylinder m (l ++ [m + b.1])) ^ s) :=
          ENNReal.ofReal_le_ofReal hle
      _ = ∑ b : Fin (M - m + 1), w b :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg s
  have hle_div : w a / W ≤ w a / ENNReal.ofReal (Metric.diam (cylinder m l) ^ s) :=
    ENNReal.div_le_div_left hW_ge (w a)
  rw [ENNReal.ofReal_div_of_pos hpow_l]
  exact hle_div

private lemma continuous_infThetaEval_fin {m M : ℕ} (hm : 1 ≤ m) :
    Continuous (fun α : ℕ → Fin (M - m + 1) ↦ infThetaEval m fun i ↦ m + (α i).1) := by
  rw [continuous_iff_continuousAt]
  intro α
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hm1_gt : (1 : ℝ) < (m : ℝ) + 1 := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  obtain ⟨N, hN⟩ :=
    exists_pow_lt_of_lt_one (div_pos hε (theta_pos hm)) (inv_lt_one_of_one_lt₀ hm1_gt)
  set U : Set (ℕ → Fin (M - m + 1)) := {β | ∀ i ∈ Finset.range (N + 1), β i = α i}
  have hU_open : IsOpen U := by
    rw [isOpen_pi_iff]
    intro β hβ
    refine ⟨Finset.range (N + 1), fun i ↦ ({β i} : Set (Fin (M - m + 1))),
      fun i _ ↦ ⟨isOpen_discrete _, Set.mem_singleton _⟩, ?_⟩
    intro γ hγ i hi
    have hγi : γ i = β i := hγ i hi
    exact hγi.trans (hβ i hi)
  have hαU : α ∈ U := fun _ _ ↦ rfl
  refine eventually_nhds_iff.mpr ⟨U, fun β hβ ↦ ?_, hU_open, hαU⟩
  set l := (List.range (N + 1)).map fun i ↦ m + (α i).1
  have hl : ∀ a ∈ l, m ≤ a := fun a ha ↦ by
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    exact Nat.le_add_right m _
  have hα_closed : infThetaEval m (fun i ↦ m + (α i).1) ∈ cylinderClosed m l :=
    infThetaEval_mem_cylinderClosed hm (fun i ↦ Nat.le_add_right m _) (N + 1)
  have hl_β : (List.range (N + 1)).map (fun i ↦ m + (β i).1) = l := by
    refine List.map_congr_left fun i hi ↦ ?_
    have hbi := hβ i (Finset.mem_range.mpr (List.mem_range.mp hi))
    rw [hbi]
  have hβ_closed : infThetaEval m (fun i ↦ m + (β i).1) ∈ cylinderClosed m l := by
    rw [← hl_β]
    exact infThetaEval_mem_cylinderClosed hm (fun i ↦ Nat.le_add_right m _) (N + 1)
  have hne_top : Metric.ediam (cylinderClosed m l) ≠ ⊤ := by
    rw [ediam_cylinderClosed hm hl]
    exact ENNReal.ofReal_ne_top
  have hdist : dist (infThetaEval m fun i ↦ m + (β i).1)
      (infThetaEval m fun i ↦ m + (α i).1) ≤ Metric.diam (cylinderClosed m l) :=
    Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr hne_top) hβ_closed hα_closed
  have hdiam_eq : Metric.diam (cylinderClosed m l) = Metric.diam (cylinder m l) := by
    have hθ := theta_pos hm
    have hq := convDen_pos hm hl
    have hqp := convDenPrev_nonneg hm hl
    have hnn : 0 ≤ theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
      positivity
    rw [Metric.diam, ediam_cylinderClosed hm hl, ENNReal.toReal_ofReal hnn, diam_cylinder hm hl]
  have hl_ne : l ≠ [] := by simp [l]
  have hpow := diam_cylinder_le_pow hm hl_ne hl
  have hlen_l : l.length = N + 1 := by simp [l]
  rw [hlen_l, Nat.add_sub_cancel] at hpow
  have hθ := theta_pos hm
  have hdiv_lt : theta m / ((m : ℝ) + 1) ^ N < ε := by
    calc
      theta m / ((m : ℝ) + 1) ^ N = theta m * (((m : ℝ) + 1)⁻¹ ^ N) := by
        rw [inv_pow, div_eq_mul_inv]
      _ < theta m * (ε / theta m) := mul_lt_mul_of_pos_left hN hθ
      _ = ε := mul_div_cancel₀ ε hθ.ne'
  exact hdist.trans_lt ((hdiam_eq ▸ hpow).trans_lt hdiv_lt)

private lemma diam_cylinder_append_ge_mul {m M : ℕ} (hm : 1 ≤ m) {u : List ℕ}
    (hu : ∀ b ∈ u, m ≤ b ∧ b ≤ M) {a : ℕ} (ha : m ≤ a ∧ a ≤ M) :
    (m : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) * Metric.diam (cylinder m u) ≤
      Metric.diam (cylinder m (u ++ [a])) := by
  have hm_u : ∀ b ∈ u, m ≤ b := fun b hb ↦ (hu b hb).1
  rw [diam_cylinder_append_singleton hm hm_u ha.1, diam_cylinder hm hm_u]
  have hθ := theta_pos hm
  have hq := convDen_pos hm hm_u
  have hqp := convDenPrev_nonneg hm hm_u
  have hqp_le := convDenPrev_le_theta_mul_convDen hm hm_u
  have haM : (a : ℝ) ≤ M := Nat.cast_le.mpr ha.2
  have hf1 : (a : ℝ) * theta m * convDen m u + convDenPrev m u ≤
      ((M : ℝ) + 1) * theta m * convDen m u := by
    have h1 : (a : ℝ) * theta m * convDen m u ≤ (M : ℝ) * theta m * convDen m u := by gcongr
    linarith
  have hf2 : ((a + 1 : ℕ) : ℝ) * theta m * convDen m u + convDenPrev m u ≤
      ((M : ℝ) + 2) * theta m * convDen m u := by
    push_cast
    have h1 : ((a : ℝ) + 1) * theta m * convDen m u ≤
        ((M : ℝ) + 1) * theta m * convDen m u := by gcongr
    linarith
  have hf1_pos : 0 < (a : ℝ) * theta m * convDen m u + convDenPrev m u := by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (lt_of_lt_of_le hm ha.1)
    positivity
  have hf2_pos : 0 < ((a + 1 : ℕ) : ℝ) * theta m * convDen m u + convDenPrev m u := by
    push_cast
    positivity
  have hprod_le :
      ((a : ℝ) * theta m * convDen m u + convDenPrev m u) *
        (((a + 1 : ℕ) : ℝ) * theta m * convDen m u + convDenPrev m u) ≤
      ((M : ℝ) + 1) * ((M : ℝ) + 2) * theta m ^ 2 *
        (convDen m u * (convDen m u + theta m * convDenPrev m u)) := by
    calc
      ((a : ℝ) * theta m * convDen m u + convDenPrev m u) *
          (((a + 1 : ℕ) : ℝ) * theta m * convDen m u + convDenPrev m u)
        ≤ (((M : ℝ) + 1) * theta m * convDen m u) * (((M : ℝ) + 2) * theta m * convDen m u) :=
          mul_le_mul hf1 hf2 hf2_pos.le (by positivity)
      _ = ((M : ℝ) + 1) * ((M : ℝ) + 2) * theta m ^ 2 * (convDen m u * (convDen m u + 0)) := by
          ring
      _ ≤ ((M : ℝ) + 1) * ((M : ℝ) + 2) * theta m ^ 2 *
            (convDen m u * (convDen m u + theta m * convDenPrev m u)) := by
          gcongr
          positivity
  have hdiv1 :
      theta m / (((M : ℝ) + 1) * ((M : ℝ) + 2) * theta m ^ 2 *
        (convDen m u * (convDen m u + theta m * convDenPrev m u))) ≤
      theta m / (((a : ℝ) * theta m * convDen m u + convDenPrev m u) *
        (((a + 1 : ℕ) : ℝ) * theta m * convDen m u + convDenPrev m u)) :=
    div_le_div_of_nonneg_left hθ.le (mul_pos hf1_pos hf2_pos) hprod_le
  have hsq : (m : ℝ) * theta m ^ 2 = 1 := mul_theta_sq hm
  have heq :
      (m : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) *
        (theta m / (convDen m u * (convDen m u + theta m * convDenPrev m u))) =
      theta m / (((M : ℝ) + 1) * ((M : ℝ) + 2) * theta m ^ 2 *
        (convDen m u * (convDen m u + theta m * convDenPrev m u))) := by
    have hM1 : ((M : ℝ) + 1) ≠ 0 := by positivity
    have hM2 : ((M : ℝ) + 2) ≠ 0 := by positivity
    have hq_ne : convDen m u ≠ 0 := hq.ne'
    have hqq_ne : convDen m u + theta m * convDenPrev m u ≠ 0 := by positivity
    have hθ_ne : theta m ≠ 0 := hθ.ne'
    calc
      (m : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) *
          (theta m / (convDen m u * (convDen m u + theta m * convDenPrev m u)))
        = ((m : ℝ) * theta m ^ 2 * theta m) /
            (((M : ℝ) + 1) * ((M : ℝ) + 2) * theta m ^ 2 *
              (convDen m u * (convDen m u + theta m * convDenPrev m u))) := by
          field_simp [hM1, hM2, hq_ne, hqq_ne, hθ_ne]
      _ = theta m / (((M : ℝ) + 1) * ((M : ℝ) + 2) * theta m ^ 2 *
            (convDen m u * (convDen m u + theta m * convDenPrev m u))) := by
          rw [hsq, one_mul]
  rw [heq]
  exact hdiv1

private lemma measure_range_compl_eq_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) {f : α → β} (hf : Measurable f) (hset : MeasurableSet (Set.range f)) :
    P.map f (Set.range f)ᶜ = 0 := by
  rw [Measure.map_apply hf hset.compl, Set.preimage_compl, Set.preimage_range, Set.compl_univ,
    measure_empty]

private lemma finset_sum_diam_measure_le {m M : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (ν : Measure ℝ)
    (hν : ∀ l : List ℕ, (∀ a ∈ l, m ≤ a ∧ a ≤ M) →
      ν (cylinderClosed m l) ≤ ENNReal.ofReal (Metric.diam (cylinder m l) ^ s / theta m ^ s))
    (ℱ : Finset (List ℕ)) (hℱ_mem : ∀ l ∈ ℱ, ∀ a ∈ l, m ≤ a ∧ a ≤ M) :
    ν (⋃ l ∈ ℱ, cylinderClosed m l) ≤
      (∑ l ∈ ℱ, ENNReal.ofReal (Metric.diam (cylinder m l) ^ s)) /
        ENNReal.ofReal (theta m ^ s) := by
  have hθ_pow : 0 < theta m ^ s := Real.rpow_pos_of_pos (theta_pos hm) s
  calc
    ν (⋃ l ∈ ℱ, cylinderClosed m l)
      ≤ ∑ l ∈ ℱ, ν (cylinderClosed m l) := measure_biUnion_finset_le ℱ (cylinderClosed m)
    _ ≤ ∑ l ∈ ℱ, ENNReal.ofReal (Metric.diam (cylinder m l) ^ s / theta m ^ s) :=
        Finset.sum_le_sum fun l hl ↦ hν l (hℱ_mem l hl)
    _ = ∑ l ∈ ℱ, ENNReal.ofReal (Metric.diam (cylinder m l) ^ s) *
          (ENNReal.ofReal (theta m ^ s))⁻¹ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [ENNReal.ofReal_div_of_pos hθ_pow, div_eq_mul_inv]
    _ = (∑ l ∈ ℱ, ENNReal.ofReal (Metric.diam (cylinder m l) ^ s)) /
          ENNReal.ofReal (theta m ^ s) := by
        rw [← Finset.sum_mul, div_eq_mul_inv]

/-- **Mass-distribution lower bound**: if $s \in (0, 1)$, $M \ge m \ge 1$,
and $|I_{n-1}(a_1, \dots, a_{n-1})|^s \le \sum_{k=m}^M |I_n(a_1, \dots, a_{n-1}, k)|^s$ for
all finite digit tuples in $\{m, \dots, M\}$, then $\dim_H(E_M) \ge s$. -/
theorem dimH_bounded_ge_of_cylinder_sum_le {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hsum : ∀ l : List ℕ, (∀ a ∈ l, m ≤ a ∧ a ≤ M) →
      Metric.diam (cylinder m l) ^ s ≤
        ∑ k ∈ Finset.Icc m M, Metric.diam (cylinder m (l ++ [k])) ^ s) :
    ENNReal.ofReal s ≤ dimH (exceptionalBounded m M) := by
  classical
  have hθ := theta_pos hm
  have hθ_pow : 0 < theta m ^ s := Real.rpow_pos_of_pos hθ s
  let D := Fin (M - m + 1)
  let μ₀ : Measure D := (stepPMF hm s [] (by simp)).toMeasure
  have : IsProbabilityMeasure μ₀ := PMF.toMeasure.isProbabilityMeasure _
  let κ : (n : ℕ) → Kernel (Finset.Iic n → D) D := fun n ↦
    { toFun := fun x ↦ (stepPMF hm s (prefixList n x) (prefixList_mem hM n x)).toMeasure
      measurable' := Measure.measurable_of_measurable_coe _ fun U _ _ _ ↦
        (Set.toFinite _).measurableSet }
  have : ∀ n, IsMarkovKernel (κ n) := fun n ↦
    ⟨fun x ↦ PMF.toMeasure.isProbabilityMeasure _⟩
  let P : Measure (ℕ → D) := ProbabilityTheory.Kernel.trajMeasure μ₀ κ
  have : IsProbabilityMeasure P := inferInstance
  have hP_cyl : ∀ (n : ℕ) (y : Finset.Iic n → D),
      P (Preorder.frestrictLe n ⁻¹' ({y} : Set (Finset.Iic n → D))) ≤
        ENNReal.ofReal (Metric.diam (cylinder m (prefixList n y)) ^ s / theta m ^ s) := by
    intro n
    induction n with
    | zero =>
      intro y
      let a₀ : D := y ⟨0, Finset.mem_Iic.mpr le_rfl⟩
      let e₀ := (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ D)
      have hy_eq : e₀.symm a₀ = y := by
        ext i
        have hi : i = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ := Subsingleton.elim i _
        rw [hi]
        rfl
      have hmap0 : P.map (Preorder.frestrictLe 0) = μ₀.map e₀.symm := by
        simp only [P, ProbabilityTheory.Kernel.trajMeasure,
          Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
          ProbabilityTheory.Kernel.traj_map_frestrictLe 0 0,
          ProbabilityTheory.Kernel.partialTraj_self, Measure.id_comp]
        rfl
      rw [← Measure.map_apply (Preorder.measurable_frestrictLe 0) (measurableSet_singleton y),
        hmap0, Measure.map_apply e₀.symm.measurable (measurableSet_singleton y)]
      have hpre : e₀.symm ⁻¹' ({y} : Set (Finset.Iic 0 → D)) = {a₀} := by
        ext a
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro h
          rw [← hy_eq] at h
          exact e₀.symm.injective h
        · rintro rfl
          exact hy_eq
      rw [hpre, prefixList_zero]
      have hdiam_nil : Metric.diam (cylinder m []) = theta m := by
        rw [diam_cylinder hm (by simp)]
        simp
      have hstep := stepPMF_apply_le hm hM hsum [] (by simp) a₀
      rw [hdiam_nil] at hstep
      exact hstep
    | succ n ih =>
      intro y
      let y' : Finset.Iic n → D := fun i ↦
        y ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans n.le_succ)⟩
      let a : D := y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
      let stepK : Kernel (Finset.Iic n → D) (Finset.Iic (n + 1) → D) :=
        @ProbabilityTheory.Kernel.partialTraj (fun _ ↦ D) _ κ n (n + 1)
      have hmap_succ : P.map (Preorder.frestrictLe (n + 1)) =
          stepK ∘ₘ (P.map (Preorder.frestrictLe n)) := by
        have hcomp_eq :
            stepK ∘ₖ (@ProbabilityTheory.Kernel.partialTraj (fun _ ↦ D) _ κ 0 n) =
              @ProbabilityTheory.Kernel.partialTraj (fun _ ↦ D) _ κ 0 (n + 1) :=
          (@ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (fun _ ↦ D) _ 0 n κ
            (Nat.zero_le n)).symm
        simp only [P, ProbabilityTheory.Kernel.trajMeasure,
          Measure.map_comp _ _ (Preorder.measurable_frestrictLe (n + 1)),
          Measure.map_comp _ _ (Preorder.measurable_frestrictLe n),
          ProbabilityTheory.Kernel.traj_map_frestrictLe 0 (n + 1),
          ProbabilityTheory.Kernel.traj_map_frestrictLe 0 n]
        rw [← hcomp_eq, Measure.comp_assoc]
      rw [← Measure.map_apply (Preorder.measurable_frestrictLe (n + 1)) (measurableSet_singleton y),
        hmap_succ, Measure.bind_apply (measurableSet_singleton y) stepK.measurable.aemeasurable]
      have hkern : ∀ x : Finset.Iic n → D,
          stepK x {y} =
            ({y'} : Set (Finset.Iic n → D)).indicator (fun z ↦ κ n z {a}) x := by
        intro x
        dsimp only [stepK]
        rw [ProbabilityTheory.Kernel.partialTraj_succ_self,
          ProbabilityTheory.Kernel.map_apply _ (measurable_IicProdIoc (X := fun _ : ℕ ↦ D)),
          Measure.map_apply (measurable_IicProdIoc (X := fun _ : ℕ ↦ D))
            (measurableSet_singleton y)]
        have hpre : (IicProdIoc (X := fun _ : ℕ ↦ D) n (n + 1)) ⁻¹'
            ({y} : Set (Finset.Iic (n + 1) → D)) =
            ({y'} : Set (Finset.Iic n → D)) ×ˢ
              ({fun _ : {i : ℕ // i ∈ Finset.Ioc n (n + 1)} ↦ a} :
                Set (Π _ : Finset.Ioc n (n + 1), D)) := by
          ext ⟨u, v⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
          constructor
          · intro huv
            refine ⟨?_, ?_⟩
            · funext ⟨i, hi⟩
              have hi_le : i ≤ n := Finset.mem_Iic.mp hi
              have hval := congrArg
                (fun f ↦ f ⟨i, Finset.mem_Iic.mpr (hi_le.trans n.le_succ)⟩) huv
              rw [IicProdIoc, dite_eq_left hi_le] at hval
              simpa [y'] using hval
            · funext ⟨i, hi⟩
              have hi_eq : i = n + 1 := by
                have := Finset.mem_Ioc.mp hi
                omega
              subst hi_eq
              have hnot : ¬ (n + 1 ≤ n) := by omega
              have hval := congrArg (fun f ↦ f ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) huv
              rw [IicProdIoc, dite_eq_right hnot] at hval
              simpa [a] using hval
          · rintro ⟨rfl, rfl⟩
            funext i
            by_cases hin : (i : ℕ) ≤ n
            · rw [IicProdIoc, dite_eq_left hin]
            · have hi_eq : (i : ℕ) = n + 1 := by
                have := Finset.mem_Iic.mp i.2
                omega
              rw [IicProdIoc, dite_eq_right hin]
              dsimp only [a]
              congr 1
              exact Subtype.ext hi_eq.symm
        rw [hpre, ProbabilityTheory.Kernel.prod_apply, Measure.prod_prod,
          ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y'),
          ProbabilityTheory.Kernel.map_apply (κ n)
            (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ D) n).measurable x,
          Measure.map_apply (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ D) n).measurable
            (measurableSet_singleton _)]
        have hpre2 : (MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ D) n) ⁻¹'
            ({fun _ : {i : ℕ // i ∈ Finset.Ioc n (n + 1)} ↦ a} :
              Set (Π _ : Finset.Ioc n (n + 1), D)) = {a} := by
          ext b
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · intro hb
            simpa [MeasurableEquiv.piSingleton] using
              congrArg (fun f ↦ f ⟨n + 1, Finset.mem_Ioc.mpr ⟨n.lt_succ_self, le_rfl⟩⟩) hb
          · rintro rfl
            funext i
            simp [MeasurableEquiv.piSingleton]
        rw [hpre2]
        by_cases hxy' : x = y'
        · subst hxy'
          simp
        · simp [hxy']
      simp_rw [hkern]
      rw [lintegral_indicator (measurableSet_singleton y'), lintegral_singleton, mul_comm,
        Measure.map_apply (Preorder.measurable_frestrictLe n) (measurableSet_singleton y')]
      have h_ih := ih y'
      have h_step := stepPMF_apply_le hm hM hsum (prefixList n y') (prefixList_mem hM n y') a
      have hdiam_y' : 0 < Metric.diam (cylinder m (prefixList n y')) ^ s :=
        Real.rpow_pos_of_pos
          (diam_cylinder_pos hm fun b hb ↦ (prefixList_mem hM n y' b hb).1) s
      calc
        P (Preorder.frestrictLe n ⁻¹' ({y'} : Set (Finset.Iic n → D))) * κ n y' {a}
          ≤ ENNReal.ofReal (Metric.diam (cylinder m (prefixList n y')) ^ s / theta m ^ s) *
              ENNReal.ofReal
                (Metric.diam (cylinder m (prefixList n y' ++ [m + a.1])) ^ s /
                  Metric.diam (cylinder m (prefixList n y')) ^ s) :=
            mul_le_mul' h_ih h_step
        _ = ENNReal.ofReal
              ((Metric.diam (cylinder m (prefixList n y')) ^ s / theta m ^ s) *
                (Metric.diam (cylinder m (prefixList n y' ++ [m + a.1])) ^ s /
                  Metric.diam (cylinder m (prefixList n y')) ^ s)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (Metric.diam (cylinder m (prefixList (n + 1) y)) ^ s / theta m ^ s) := by
            rw [prefixList_succ n y]
            dsimp only [y', a] at hdiam_y' ⊢
            congr 1
            field_simp [hdiam_y'.ne', hθ_pow.ne']
  let Φ : (ℕ → D) → ℝ := fun α ↦ infThetaEval m fun i ↦ m + (α i).1
  have hΦ_cont : Continuous Φ := continuous_infThetaEval_fin hm
  let ν : Measure ℝ := P.map Φ
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hΦ_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hν_closed : ∀ l : List ℕ, (∀ a ∈ l, m ≤ a ∧ a ≤ M) →
      ν (cylinderClosed m l) ≤
        ENNReal.ofReal (Metric.diam (cylinder m l) ^ s / theta m ^ s) := by
    intro l hl
    rcases eq_or_ne l [] with rfl | hl_ne
    · have hdiam_nil : Metric.diam (cylinder m []) = theta m := by
        rw [diam_cylinder hm (by simp)]
        simp
      rw [hdiam_nil, div_self hθ_pow.ne', ENNReal.ofReal_one]
      exact prob_le_one
    · obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 :=
        Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hl_ne).ne'
      let y : Finset.Iic n → D := fun i ↦
        ⟨l[i.1]'(by have := Finset.mem_Iic.mp i.2; omega) - m,
          by
            have hi_lt : i.1 < l.length := by
              have := Finset.mem_Iic.mp i.2
              omega
            have hle_M := (hl _ (List.getElem_mem hi_lt)).2
            omega⟩
      have hy_list : prefixList n y = l := by
        refine List.ext_getElem (by rw [prefixList_length, hn]) fun i hi1 hi2 ↦ ?_
        have hin : i ≤ n := by
          rw [prefixList_length] at hi1
          omega
        have hle_m := (hl _ (List.getElem_mem hi2)).1
        simp [prefixList, hin, y]
        omega
      have hpre : Φ ⁻¹' cylinderClosed m l =
          Preorder.frestrictLe n ⁻¹' ({y} : Set (Finset.Iic n → D)) := by
        ext α
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Φ]
        rw [mem_cylinderClosed_infThetaEval_iff hm (fun i ↦ Nat.le_add_right m _)
            fun a ha ↦ (hl a ha).1,
          hn, ← hy_list, frestrictLe_eq_iff_prefixList n α y]
      have hmeas_cl : MeasurableSet (cylinderClosed m l) := by
        rw [cylinderClosed_def]
        split_ifs <;> exact measurableSet_Icc
      dsimp only [ν]
      rw [Measure.map_apply hΦ_cont.measurable hmeas_cl, hpre, ← hy_list]
      exact hP_cyl n y
  let C₀ : ℝ := 4 * ((M : ℝ) + 1) * ((M : ℝ) + 2) / ((m : ℝ) * theta m ^ s)
  have hC₀_pos : 0 < C₀ := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    positivity
  have hν_bound : ∀ S : Set ℝ, Metric.ediam S ≤ ENNReal.ofReal (theta m) →
      ν S ≤ ENNReal.ofReal C₀ * Metric.ediam S ^ s := by
    intro S hS_ediam
    by_cases hdisj : Disjoint S (Set.range Φ)
    · have hsub : S ⊆ (Set.range Φ)ᶜ := Set.subset_compl_iff_disjoint_right.mpr hdisj
      have hK_meas : MeasurableSet (Set.range Φ) :=
        (isCompact_range hΦ_cont).measurableSet
      have hzero : ν S = 0 :=
        measure_mono_null hsub (measure_range_compl_eq_zero P hΦ_cont.measurable hK_meas)
      rw [hzero]
      exact zero_le
    · rw [Set.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨x₀, hx₀S, α₀, rfl⟩
      rcases eq_or_ne (Metric.ediam S) 0 with h0 | hne0
      · have hsub_sing : S ⊆ {Φ α₀} := by
          intro z hz
          rw [Set.mem_singleton_iff, ← edist_eq_zero]
          exact le_antisymm (h0 ▸ Metric.edist_le_ediam_of_mem hz hx₀S) zero_le
        have hsing_zero : ν {Φ α₀} = 0 := by
          rw [← nonpos_iff_eq_zero]
          refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
          rw [zero_add]
          obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.mpr hε.ne')
          have hk_pos : 0 < k := by
            by_contra hk0
            obtain rfl : k = 0 := Nat.eq_zero_of_not_pos hk0
            simp at hk
          have hm1_gt : (1 : ℝ) < (m : ℝ) + 1 := by
            have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
            linarith
          have hbase_lt : ((m : ℝ) + 1)⁻¹ ^ s < 1 :=
            Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hm1_gt) hs0
          obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < (k : ℝ)⁻¹) hbase_lt
          set l := (List.range (N + 1)).map fun i ↦ m + (α₀ i).1
          have hl : ∀ a ∈ l, m ≤ a ∧ a ≤ M := fun a ha ↦ by
            rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
            exact ⟨Nat.le_add_right m _, by have := (α₀ i).isLt; omega⟩
          have hmem_closed : Φ α₀ ∈ cylinderClosed m l :=
            infThetaEval_mem_cylinderClosed hm (fun i ↦ Nat.le_add_right m _) (N + 1)
          have hl_ne : l ≠ [] := by simp [l]
          have hdiam_le := diam_cylinder_le_pow hm hl_ne fun a ha ↦ (hl a ha).1
          have hlen_l : l.length = N + 1 := by simp [l]
          rw [hlen_l, Nat.add_sub_cancel] at hdiam_le
          have hpow_le : Metric.diam (cylinder m l) ^ s / theta m ^ s ≤
              (((m : ℝ) + 1)⁻¹ ^ s) ^ N := by
            have hdiv : Metric.diam (cylinder m l) / theta m ≤ ((m : ℝ) + 1)⁻¹ ^ N := by
              rw [div_le_iff₀ hθ, inv_pow, ← div_eq_inv_mul]
              exact hdiam_le
            calc
              Metric.diam (cylinder m l) ^ s / theta m ^ s
                = (Metric.diam (cylinder m l) / theta m) ^ s :=
                  (Real.div_rpow Metric.diam_nonneg hθ.le s).symm
              _ ≤ (((m : ℝ) + 1)⁻¹ ^ N) ^ s :=
                  Real.rpow_le_rpow (div_nonneg Metric.diam_nonneg hθ.le) hdiv hs0.le
              _ = (((m : ℝ) + 1)⁻¹ ^ s) ^ N := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
                    Real.rpow_mul (by positivity), Real.rpow_natCast]
          have hk_coe : ENNReal.ofReal ((k : ℝ)⁻¹) = (k : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hk_pos), ENNReal.ofReal_natCast]
          calc
            ν {Φ α₀} ≤ ν (cylinderClosed m l) :=
              measure_mono (Set.singleton_subset_iff.mpr hmem_closed)
            _ ≤ ENNReal.ofReal (Metric.diam (cylinder m l) ^ s / theta m ^ s) := hν_closed l hl
            _ ≤ ENNReal.ofReal ((((m : ℝ) + 1)⁻¹ ^ s) ^ N) := ENNReal.ofReal_le_ofReal hpow_le
            _ ≤ ENNReal.ofReal ((k : ℝ)⁻¹) := ENNReal.ofReal_le_ofReal hN.le
            _ = (k : ℝ≥0∞)⁻¹ := hk_coe
            _ ≤ ε := hk.le
        have hzero : ν S = 0 := measure_mono_null hsub_sing hsing_zero
        rw [hzero]
        exact zero_le
      · have hne_top : Metric.ediam S ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS_ediam
        set r : ℝ := Metric.diam S
        have hr_pos : 0 < r := ENNReal.toReal_pos hne0 hne_top
        have hr_le_θ : r ≤ theta m := by
          have h1 : (Metric.ediam S).toReal ≤ (ENNReal.ofReal (theta m)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_ediam
          rwa [ENNReal.toReal_ofReal hθ.le] at h1
        have hediam_eq : Metric.ediam S = ENNReal.ofReal r :=
          (ENNReal.ofReal_toReal hne_top).symm
        have hm1_gt : (1 : ℝ) < (m : ℝ) + 1 := by
          have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
          linarith
        obtain ⟨N, hN⟩ :=
          exists_pow_lt_of_lt_one (div_pos hr_pos hθ) (inv_lt_one_of_one_lt₀ hm1_gt)
        have hN_diam : ∀ u : List ℕ, u.length = N + 1 → (∀ a ∈ u, m ≤ a) →
            Metric.diam (cylinder m u) < r := by
          intro u hu_len hu_m
          have hu_ne : u ≠ [] := List.ne_nil_of_length_eq_add_one hu_len
          have hpow := diam_cylinder_le_pow hm hu_ne hu_m
          rw [hu_len, Nat.add_sub_cancel] at hpow
          refine hpow.trans_lt ?_
          calc
            theta m / ((m : ℝ) + 1) ^ N = theta m * (((m : ℝ) + 1)⁻¹ ^ N) := by
              rw [inv_pow, div_eq_mul_inv]
            _ < theta m * (r / theta m) := mul_lt_mul_of_pos_left hN hθ
            _ = r := mul_div_cancel₀ r hθ.ne'
        let allLists : Finset (List ℕ) :=
          (Finset.range (N + 2)).biUnion fun k ↦
            (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc m M).image
              fun f ↦ List.ofFn f
        have hall_mem : ∀ l : List ℕ, l.length ≤ N + 1 → (∀ a ∈ l, m ≤ a ∧ a ≤ M) →
            l ∈ allLists := by
          intro l hl_len hl_bd
          rw [Finset.mem_biUnion]
          refine ⟨l.length, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ?_⟩
          refine ⟨fun i ↦ l[i], Fintype.mem_piFinset.mpr fun i ↦
            Finset.mem_Icc.mpr (hl_bd _ (List.getElem_mem i.2)), ?_⟩
          exact List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
        let isMin (l : List ℕ) : Prop :=
          (∀ a ∈ l, m ≤ a ∧ a ≤ M) ∧
          Metric.diam (cylinder m l) < r ∧
          (∀ u : List ℕ, u <+: l → u ≠ l → r ≤ Metric.diam (cylinder m u)) ∧
          (cylinderClosed m l ∩ S).Nonempty
        let ℱ : Finset (List ℕ) := allLists.filter isMin
        have hℱ_mem : ∀ l ∈ ℱ, ∀ a ∈ l, m ≤ a ∧ a ≤ M := fun l hl ↦
          (Finset.mem_filter.mp hl).2.1
        have hℱ_lt : ∀ l ∈ ℱ, Metric.diam (cylinder m l) < r := fun l hl ↦
          (Finset.mem_filter.mp hl).2.2.1
        have hℱ_min : ∀ l ∈ ℱ, ∀ u : List ℕ, u <+: l → u ≠ l → r ≤ Metric.diam (cylinder m u) :=
          fun l hl ↦ (Finset.mem_filter.mp hl).2.2.2.1
        have hℱ_ne : ∀ l ∈ ℱ, (cylinderClosed m l ∩ S).Nonempty := fun l hl ↦
          (Finset.mem_filter.mp hl).2.2.2.2
        have hℱ_cover : S ∩ Set.range Φ ⊆ ⋃ l ∈ ℱ, cylinderClosed m l := by
          rintro x ⟨hxS, α, rfl⟩
          have hex : ∃ n : ℕ,
              Metric.diam (cylinder m ((List.range n).map fun i ↦ m + (α i).1)) < r := by
            refine ⟨N + 1, hN_diam _ (by simp) fun a ha ↦ ?_⟩
            rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
            exact Nat.le_add_right m _
          let n₀ := Nat.find hex
          have hn₀_lt : Metric.diam (cylinder m ((List.range n₀).map fun i ↦ m + (α i).1)) < r :=
            Nat.find_spec hex
          have hn₀_le : n₀ ≤ N + 1 := Nat.find_min' hex (hN_diam _ (by simp) fun a ha ↦ by
            rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
            exact Nat.le_add_right m _)
          set l := (List.range n₀).map fun i ↦ m + (α i).1
          have hl_bd : ∀ a ∈ l, m ≤ a ∧ a ≤ M := fun a ha ↦ by
            rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
            exact ⟨Nat.le_add_right m _, by have := (α i).isLt; omega⟩
          have hl_len : l.length ≤ N + 1 := by simpa [l] using hn₀_le
          have hl_min : ∀ u : List ℕ, u <+: l → u ≠ l → r ≤ Metric.diam (cylinder m u) := by
            intro u hpref hne_u
            obtain ⟨v, huv⟩ := hpref
            have hu_len : u.length < l.length := by
              have h1 := congrArg List.length huv
              rw [List.length_append] at h1
              have hv_ne : v ≠ [] := by
                rintro rfl
                exact hne_u (by simpa using huv)
              have hv_pos := List.length_pos_of_ne_nil hv_ne
              omega
            have hu_lt_n₀ : u.length < n₀ := by simpa [l] using hu_len
            have hu_eq : u = (List.range u.length).map fun i ↦ m + (α i).1 := by
              refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
              have hi_u : i < u.length := hi1
              have hi_n₀ : i < n₀ := hi_u.trans hu_lt_n₀
              have hget := congrArg (fun w : List ℕ ↦ w[i]?) huv
              rw [List.getElem?_append_left hi_u, List.getElem?_eq_getElem hi_u] at hget
              simp only [l, List.getElem?_map, List.getElem?_range hi_n₀, Option.map_some] at hget
              simpa using Option.some.inj hget
            rw [hu_eq]
            exact not_lt.mp (Nat.find_min hex hu_lt_n₀)
          have hx_closed : Φ α ∈ cylinderClosed m l :=
            infThetaEval_mem_cylinderClosed hm (fun i ↦ Nat.le_add_right m _) n₀
          have hl_in : l ∈ ℱ :=
            Finset.mem_filter.mpr
              ⟨hall_mem l hl_len hl_bd, hl_bd, hn₀_lt, hl_min, ⟨Φ α, hx_closed, hxS⟩⟩
          exact Set.mem_biUnion hl_in hx_closed
        have hℱ_disj : (ℱ : Set (List ℕ)).PairwiseDisjoint (cylinderOpen m) := by
          intro l₁ hl₁ l₂ hl₂ hne
          have hnp₁ : ¬ l₁ <+: l₂ := fun hp ↦
            absurd (hℱ_lt l₁ hl₁) (not_lt.mpr (hℱ_min l₂ hl₂ l₁ hp hne))
          have hnp₂ : ¬ l₂ <+: l₁ := fun hp ↦
            absurd (hℱ_lt l₂ hl₂) (not_lt.mpr (hℱ_min l₁ hl₁ l₂ hp hne.symm))
          exact disjoint_cylinderOpen_of_not_prefix hm
            (fun a ha ↦ (hℱ_mem l₁ hl₁ a ha).1) (fun a ha ↦ (hℱ_mem l₂ hl₂ a ha).1) hnp₁ hnp₂
        have hℱ_diam_ge : ∀ l ∈ ℱ,
            (m : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) * r ≤ Metric.diam (cylinder m l) := by
          intro l hl
          have hl_ne : l ≠ [] := by
            rintro rfl
            have hdiam_nil : Metric.diam (cylinder m []) = theta m := by
              rw [diam_cylinder hm (by simp)]
              simp
            have hlt := hℱ_lt [] hl
            linarith
          rcases l.eq_nil_or_concat with rfl | ⟨u, a, rfl⟩
          · exact absurd rfl hl_ne
          · rw [List.concat_eq_append] at hl ⊢
            have hu_pref : u <+: u ++ [a] := ⟨[a], rfl⟩
            have hu_ne : u ≠ u ++ [a] := by simp
            have hu_ge : r ≤ Metric.diam (cylinder m u) := hℱ_min (u ++ [a]) hl u hu_pref hu_ne
            have hu_bd : ∀ b ∈ u, m ≤ b ∧ b ≤ M := fun b hb ↦
              hℱ_mem (u ++ [a]) hl b (List.mem_append_left [a] hb)
            have ha_bd : m ≤ a ∧ a ≤ M := hℱ_mem (u ++ [a]) hl a (by simp)
            have hstep := diam_cylinder_append_ge_mul hm hu_bd ha_bd
            have hcoef : (0 : ℝ) ≤ (m : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by positivity
            exact (mul_le_mul_of_nonneg_left hu_ge hcoef).trans hstep
        have hℱ_sub_Ioo : ∀ l ∈ ℱ, cylinderOpen m l ⊆ Set.Ioo (Φ α₀ - 2 * r) (Φ α₀ + 2 * r) := by
          intro l hl y hy
          obtain ⟨z, hz_closed, hzS⟩ := hℱ_ne l hl
          have hm_l : ∀ a ∈ l, m ≤ a := fun a ha ↦ (hℱ_mem l hl a ha).1
          have hy_closed : y ∈ cylinderClosed m l := by
            rcases (mem_cylinderOpen_iff hm hm_l).mp hy with ⟨t, ht, rfl⟩
            exact (mem_cylinderClosed_iff hm hm_l).mpr ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
          have hne_top_closed : Metric.ediam (cylinderClosed m l) ≠ ⊤ := by
            rw [ediam_cylinderClosed hm hm_l]
            exact ENNReal.ofReal_ne_top
          have hyz : dist y z ≤ Metric.diam (cylinderClosed m l) :=
            Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr hne_top_closed)
              hy_closed hz_closed
          have hdiam_eq : Metric.diam (cylinderClosed m l) = Metric.diam (cylinder m l) := by
            have hq := convDen_pos hm hm_l
            have hqp := convDenPrev_nonneg hm hm_l
            have hnn : 0 ≤ theta m / (convDen m l * (convDen m l + theta m * convDenPrev m l)) := by
              positivity
            rw [Metric.diam, ediam_cylinderClosed hm hm_l, ENNReal.toReal_ofReal hnn,
              diam_cylinder hm hm_l]
          have hyz_lt : |y - z| < r := by
            rw [← Real.dist_eq]
            exact hyz.trans_lt (hdiam_eq ▸ hℱ_lt l hl)
          have hzx : |z - Φ α₀| ≤ r := by
            rw [← Real.dist_eq]
            exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff_ediam_ne_top.mpr hne_top)
              hzS hx₀S
          rw [abs_lt] at hyz_lt
          rw [abs_le] at hzx
          exact ⟨by linarith, by linarith⟩
        have hvol_sum :
            (∑ l ∈ ℱ, ENNReal.ofReal (Metric.diam (cylinder m l))) ≤
              ENNReal.ofReal (4 * r) := by
          have hvol_eq : ∀ l ∈ ℱ, volume (cylinderOpen m l) =
              ENNReal.ofReal (Metric.diam (cylinder m l)) := by
            intro l hl
            have hm_l : ∀ a ∈ l, m ≤ a := fun a ha ↦ (hℱ_mem l hl a ha).1
            have hq := convDen_pos hm hm_l
            have hqp := convDenPrev_nonneg hm hm_l
            have hdiff := convNum_div_convDen_sub_shift hm hm_l
            rw [diam_cylinder hm hm_l, cylinderOpen_def]
            rcases Nat.even_or_odd l.length with he | ho
            · simp only [he, ↓reduceIte, Real.volume_Ioo]
              congr 1
              rw [← neg_sub, hdiff, pow_succ, he.neg_one_pow, one_mul, neg_mul, neg_div,
                neg_neg, one_mul]
            · have hne_ev : ¬ Even l.length := Nat.not_even_iff_odd.mpr ho
              simp only [hne_ev, ↓reduceIte, Real.volume_Ioo]
              congr 1
              rw [hdiff, pow_succ, ho.neg_one_pow, neg_one_mul, neg_neg, one_mul]
          have hmeas_open : ∀ l ∈ ℱ, MeasurableSet (cylinderOpen m l) := by
            intro l _
            rw [cylinderOpen_def]
            rcases Nat.even_or_odd l.length with he | ho
            · simp [he, measurableSet_Ioo]
            · simp [Nat.not_even_iff_odd.mpr ho, measurableSet_Ioo]
          calc
            (∑ l ∈ ℱ, ENNReal.ofReal (Metric.diam (cylinder m l)))
              = ∑ l ∈ ℱ, volume (cylinderOpen m l) :=
                Finset.sum_congr rfl fun l hl ↦ (hvol_eq l hl).symm
            _ = volume (⋃ l ∈ ℱ, cylinderOpen m l) :=
                (measure_biUnion_finset hℱ_disj hmeas_open).symm
            _ ≤ volume (Set.Ioo (Φ α₀ - 2 * r) (Φ α₀ + 2 * r)) :=
                measure_mono (Set.iUnion₂_subset hℱ_sub_Ioo)
            _ = ENNReal.ofReal (4 * r) := by
                rw [Real.volume_Ioo]
                congr 1
                ring
        have hcard_le : (ℱ.card : ℝ) ≤ 4 * ((M : ℝ) + 1) * ((M : ℝ) + 2) / (m : ℝ) := by
          have hsum_real : (∑ l ∈ ℱ, Metric.diam (cylinder m l)) ≤ 4 * r := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_sum
            rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
              ENNReal.toReal_ofReal (by positivity)] at h1
            simpa [ENNReal.toReal_ofReal Metric.diam_nonneg] using h1
          have hcard_mul : (ℱ.card : ℝ) * ((m : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) * r) ≤
              4 * r := by
            have h2 : (ℱ.card : ℝ) * ((m : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) * r) ≤
                ∑ l ∈ ℱ, Metric.diam (cylinder m l) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using
                (Finset.card_nsmul_le_sum ℱ (fun l ↦ Metric.diam (cylinder m l))
                  ((m : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) * r) hℱ_diam_ge)
            exact h2.trans hsum_real
          have h1 : (ℱ.card : ℝ) * ((m : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 2))) ≤ 4 := by
            refine le_of_mul_le_mul_right ?_ hr_pos
            simpa [mul_assoc] using hcard_mul
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          have hM12 : (0 : ℝ) < ((M : ℝ) + 1) * ((M : ℝ) + 2) := by positivity
          rw [mul_div_assoc', div_le_iff₀ hM12] at h1
          rw [le_div_iff₀ hm_pos]
          linarith
        have hsum_s : (∑ l ∈ ℱ, ENNReal.ofReal (Metric.diam (cylinder m l) ^ s)) ≤
            ENNReal.ofReal (4 * ((M : ℝ) + 1) * ((M : ℝ) + 2) / (m : ℝ) * r ^ s) := by
          calc
            (∑ l ∈ ℱ, ENNReal.ofReal (Metric.diam (cylinder m l) ^ s))
              ≤ ∑ _l ∈ ℱ, ENNReal.ofReal (r ^ s) := by
                refine Finset.sum_le_sum fun l hl ↦ ENNReal.ofReal_le_ofReal ?_
                exact Real.rpow_le_rpow Metric.diam_nonneg (hℱ_lt l hl).le hs0.le
            _ = (ℱ.card : ℝ≥0∞) * ENNReal.ofReal (r ^ s) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ENNReal.ofReal ((ℱ.card : ℝ) * r ^ s) := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal (4 * ((M : ℝ) + 1) * ((M : ℝ) + 2) / (m : ℝ) * r ^ s) := by
                refine ENNReal.ofReal_le_ofReal ?_
                exact mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg hr_pos.le s)
        have hK_meas : MeasurableSet (Set.range Φ) :=
          (isCompact_range hΦ_cont).measurableSet
        have hS_split : ν S ≤ ν (S ∩ Set.range Φ) + ν (Set.range Φ)ᶜ := by
          calc
            ν S ≤ ν ((S ∩ Set.range Φ) ∪ (Set.range Φ)ᶜ) :=
              measure_mono fun x hx ↦ by
                by_cases hxK : x ∈ Set.range Φ
                · exact Or.inl ⟨hx, hxK⟩
                · exact Or.inr hxK
            _ ≤ ν (S ∩ Set.range Φ) + ν (Set.range Φ)ᶜ := measure_union_le _ _
        rw [measure_range_compl_eq_zero P hΦ_cont.measurable hK_meas, add_zero] at hS_split
        have hν_cov := (measure_mono hℱ_cover).trans
          (finset_sum_diam_measure_le hm ν hν_closed ℱ hℱ_mem)
        have hdiv_real :
            4 * ((M : ℝ) + 1) * ((M : ℝ) + 2) / (m : ℝ) * r ^ s / theta m ^ s = C₀ * r ^ s := by
          simp only [C₀]
          ring
        have hdiv_le :
            ENNReal.ofReal (4 * ((M : ℝ) + 1) * ((M : ℝ) + 2) / (m : ℝ) * r ^ s) /
              ENNReal.ofReal (theta m ^ s) =
            ENNReal.ofReal C₀ * Metric.ediam S ^ s := by
          rw [hediam_eq, ENNReal.ofReal_rpow_of_pos hr_pos,
            ← ENNReal.ofReal_mul hC₀_pos.le, ← hdiv_real, ENNReal.ofReal_div_of_pos hθ_pow]
        exact hS_split.trans (hν_cov.trans ((ENNReal.div_le_div_right hsum_s _).trans_eq hdiv_le))
  let μ : Measure ℝ := (ENNReal.ofReal C₀)⁻¹ • ν
  have hμ_le : μ ≤ μH[s] := by
    refine Measure.le_hausdorffMeasure s μ (ENNReal.ofReal (theta m))
      (ENNReal.ofReal_pos.mpr hθ) fun S hS ↦ ?_
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h1 := hν_bound S hS
    have hC_ne0 : ENNReal.ofReal C₀ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hC₀_pos
    have hC_top : ENNReal.ofReal C₀ ≠ ⊤ := ENNReal.ofReal_ne_top
    calc
      (ENNReal.ofReal C₀)⁻¹ * ν S
        ≤ (ENNReal.ofReal C₀)⁻¹ * (ENNReal.ofReal C₀ * Metric.ediam S ^ s) :=
          mul_le_mul_of_nonneg_left h1 zero_le
      _ = ((ENNReal.ofReal C₀)⁻¹ * ENNReal.ofReal C₀) * Metric.ediam S ^ s := by
          rw [mul_assoc]
      _ = Metric.ediam S ^ s := by
          rw [ENNReal.inv_mul_cancel hC_ne0 hC_top, one_mul]
  have hμ_pos : 0 < μ (Set.range Φ) := by
    simp only [μ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hνK : ν (Set.range Φ) = 1 := by
      rw [Measure.map_apply hΦ_cont.measurable (isCompact_range hΦ_cont).measurableSet,
        Set.preimage_range, measure_univ]
    rw [hνK, mul_one, ENNReal.inv_pos]
    exact ENNReal.ofReal_ne_top
  let d : ℝ≥0 := ⟨s, hs0.le⟩
  have hd_eq : (d : ℝ) = s := rfl
  have hH_ne0 : μH[(d : ℝ)] (Set.range Φ) ≠ 0 := by
    rw [hd_eq]
    exact (hμ_pos.trans_le (hμ_le (Set.range Φ))).ne'
  have hdim_range : ENNReal.ofReal s ≤ dimH (Set.range Φ) := by
    have h1 : (d : ℝ≥0∞) ≤ dimH (Set.range Φ) :=
      le_dimH_of_hausdorffMeasure_ne_zero hH_ne0
    rwa [← ENNReal.ofReal_coe_nnreal] at h1
  have hdiff_sub : Set.range Φ \ exceptionalBounded m M ⊆ Set.range ((↑) : ℚ → ℝ) := by
    rintro x ⟨⟨α, rfl⟩, hxnot⟩
    by_contra hnotq
    apply hxnot
    have hIoo := infThetaEval_mem_Ioo hm fun i ↦ Nat.le_add_right m (α i).1
    refine ⟨mem_omegaSet_iff.mpr ⟨hIoo.1.le, hIoo.2, hnotq⟩, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [digit_infThetaEval hm (fun i ↦ Nat.le_add_right m (α i).1) k]
    exact ⟨Nat.cast_le.mpr (Nat.le_add_right m _),
      Nat.cast_le.mpr (by have := (α k).isLt; omega)⟩
  have hdiff_count : (Set.range Φ \ exceptionalBounded m M).Countable :=
    (Set.countable_range ((↑) : ℚ → ℝ)).mono hdiff_sub
  have hsub : exceptionalBounded m M ⊆ Set.range Φ := by
    intro x hx
    rcases mem_exceptionalBounded_iff.mp hx with ⟨hxΩ, hbd⟩
    have hxIco := mem_omegaSet_iff.mp hxΩ
    have hfin : ∀ n, 1 ≤ n → digit m n x ≠ ⊤ := fun n hn ↦
      lt_top_iff_ne_top.mp ((hbd n hn).2.trans_lt (ENat.natCast_lt_top M))
    obtain ⟨hα_m, hx_eq⟩ := eq_infThetaEval_of_digit_ne_top hm hxIco.1 hxIco.2.1 hfin
    have hα_M : ∀ i, (digit m (i + 1) x).toNat ≤ M := by
      intro i
      have hle := (hbd (i + 1) (by omega)).2
      rw [← ENat.natCast_toNat (hfin (i + 1) (by omega)), Nat.cast_le] at hle
      exact hle
    refine ⟨fun i ↦ ⟨(digit m (i + 1) x).toNat - m, by have := hα_m i; have := hα_M i; omega⟩, ?_⟩
    dsimp only [Φ]
    have hfun : (fun i ↦ m + ((digit m (i + 1) x).toNat - m)) =
        fun i ↦ (digit m (i + 1) x).toNat := by
      ext i
      have := hα_m i
      omega
    rw [hfun, ← hx_eq]
  have hsdiff_eq : Set.range Φ \ (Set.range Φ \ exceptionalBounded m M) =
      exceptionalBounded m M := by
    ext x
    simp only [Set.mem_sdiff]
    exact ⟨fun ⟨hx1, hx2⟩ ↦ by by_contra h; exact hx2 ⟨hx1, h⟩, fun hx ↦ ⟨hsub hx, fun h ↦ h.2 hx⟩⟩
  have hdim_eq : dimH (Set.range Φ) = dimH (exceptionalBounded m M) := by
    calc
      dimH (Set.range Φ)
        = dimH (Set.range Φ \ (Set.range Φ \ exceptionalBounded m M)) :=
          (dimH_sdiff_countable (Set.range Φ) _ hdiff_count).symm
      _ = dimH (exceptionalBounded m M) := by rw [hsdiff_eq]
  exact hdim_range.trans_eq hdim_eq

private lemma sum_telescoping_inv_mul (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (m M : ℕ)
    (hm : 1 ≤ m) (hM : m ≤ M) :
    (∑ k ∈ Finset.Icc m M, 1 / (((k : ℝ) * A + B) * (((k + 1 : ℕ) : ℝ) * A + B))) =
      1 / A * (1 / ((m : ℝ) * A + B) - 1 / (((M + 1 : ℕ) : ℝ) * A + B)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h1 : (m : ℝ) * A + B ≠ 0 := by positivity
    have h2 : ((m + 1 : ℕ) : ℝ) * A + B ≠ 0 := by
      push_cast
      positivity
    push_cast
    field_simp [hA.ne', h1, h2]
    ring
  | succ M hM ih =>
    have hsplit : Finset.Icc m (M + 1) = insert (M + 1) (Finset.Icc m M) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (M + 1) ∉ Finset.Icc m M := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    have hM_pos : (0 : ℝ) < (M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    have h1 : ((M + 1 : ℕ) : ℝ) * A + B ≠ 0 := by positivity
    have h2 : (((M + 1) + 1 : ℕ) : ℝ) * A + B ≠ 0 := by
      push_cast
      positivity
    push_cast
    field_simp [hA.ne', h1, h2]
    ring

/-- **Telescoping continuant denominator sum identity**: for $1 \le m \le M$ and any finite digit
list $l$ with $m \le a$ for all $a \in l$,
$$\sum_{k=m}^M \frac{1}{(k\theta q_{n-1} + q_{n-2})((k+1)\theta q_{n-1} + q_{n-2})} =
\frac{1}{q_{n-1}(q_{n-1} + \theta q_{n-2})}
\left(1 - \frac{q_{n-1} + \theta q_{n-2}}{(M+1)\theta^2 q_{n-1} + \theta q_{n-2}}\right).$$ -/
theorem cylinder_sum_identity {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M) {l : List ℕ}
    (hl : ∀ a ∈ l, m ≤ a) :
    (∑ k ∈ Finset.Icc m M,
      1 / (((k : ℝ) * theta m * convDen m l + convDenPrev m l) *
        (((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l))) =
      1 / (convDen m l * (convDen m l + theta m * convDenPrev m l)) *
        (1 - (convDen m l + theta m * convDenPrev m l) /
          (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l)) := by
  have hθ := theta_pos hm
  have hq := convDen_pos hm hl
  have hqp := convDenPrev_nonneg hm hl
  have htel := sum_telescoping_inv_mul (theta m * convDen m l) (convDenPrev m l)
    (mul_pos hθ hq) hqp m M hm hM
  have hcongr :
      (∑ k ∈ Finset.Icc m M,
        1 / (((k : ℝ) * theta m * convDen m l + convDenPrev m l) *
          (((k + 1 : ℕ) : ℝ) * theta m * convDen m l + convDenPrev m l))) =
      (∑ k ∈ Finset.Icc m M,
        1 / (((k : ℝ) * (theta m * convDen m l) + convDenPrev m l) *
          (((k + 1 : ℕ) : ℝ) * (theta m * convDen m l) + convDenPrev m l))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hcongr, htel]
  have hm_eq : (m : ℝ) * (theta m * convDen m l) + convDenPrev m l =
      (theta m)⁻¹ * (convDen m l + theta m * convDenPrev m l) := by
    calc
      (m : ℝ) * (theta m * convDen m l) + convDenPrev m l
        = ((m : ℝ) * theta m) * convDen m l + (theta m)⁻¹ * (theta m * convDenPrev m l) := by
          rw [inv_mul_cancel_left₀ hθ.ne']
          ring
      _ = (theta m)⁻¹ * (convDen m l + theta m * convDenPrev m l) := by
          rw [mul_theta_eq_inv hm]
          ring
  have hM_eq : ((M + 1 : ℕ) : ℝ) * (theta m * convDen m l) + convDenPrev m l =
      (theta m)⁻¹ * (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l) := by
    push_cast
    calc
      ((M : ℝ) + 1) * (theta m * convDen m l) + convDenPrev m l
        = (theta m)⁻¹ *
            (theta m * (((M : ℝ) + 1) * (theta m * convDen m l) + convDenPrev m l)) := by
          rw [inv_mul_cancel_left₀ hθ.ne']
      _ = (theta m)⁻¹ *
            (((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l) := by
          ring
  rw [hm_eq, hM_eq]
  have h1 : convDen m l + theta m * convDenPrev m l ≠ 0 := by positivity
  have h2 : ((M : ℝ) + 1) * theta m ^ 2 * convDen m l + theta m * convDenPrev m l ≠ 0 := by
    positivity
  field_simp [hθ.ne', hq.ne', h1, h2]

end Papers.arxiv_2309_12662
