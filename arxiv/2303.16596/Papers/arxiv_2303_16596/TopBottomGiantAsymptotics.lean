module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16596.AlphaCriticality
public import Papers.arxiv_2303_16596.GiantRemovedAsymptotics

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Top and Bottom $\alpha$-Removal Giant Asymptotics and Empirical Quantiles

End-to-end configuration-model phase transition for highest- and lowest-degree $\alpha$-proportion
vertex removal (Corollary 1.14 / `\label{alpha critical and size of giant k alpha}`), empirical
degree-quantile removal sequences $\bar{\boldsymbol{r}}^{(n)}(\alpha)$ and
$\underline{\boldsymbol{r}}^{(n)}(\alpha)$ (Section 3.1 proof of Corollary 1.14), and the clamped
$\lfloor n r_i p_i \rfloor$ bridge and asymptotic $\alpha$-removal fraction (Definition 1.8 and
Remark 1.9) from Remco van der Hofstad and Manish Pandey, *Connectivity of random graphs after
centrality-based vertex removal* (`arXiv:2303.16596v1`), proved under standard Lean axioms (and
`janson_luczak_giant_component` for configuration-model giant-component asymptotics).

## Main declarations

- `tendsto_card_degRemovalSet_div`, `clampedTargetRemovalSeq`, `floor_mul_clampedTargetRemovalSeq`,
  `clampedTargetRemovalSeq_mem_rSetWeak`: asymptotic $\alpha$-proportion of removed vertices
  (Remark 1.9) and reconciliation between $\min(n_i, \lfloor n r_i p_i \rfloor)$ (`new.tex` line
  213) and $\lfloor n_i r_i^{(n)} \rfloor$ (`new.tex` line 692).
- `empTailGt`, `empTailGe`, `empHeadLt`, `empHeadLe`, `empiricalTopQuantile`,
  `empiricalBottomQuantile`, `empiricalTopRemovalSeq`, `empiricalBottomRemovalSeq`,
  `empiricalTopRemovalSeq_mem_rSetWeak`, `empiricalBottomRemovalSeq_mem_rSetWeak`,
  `empiricalTopRemovalSeq_mem_rSet_of_pos`, `empiricalBottomRemovalSeq_mem_rSet_of_pos`,
  `erratum_empiricalTopRemovalSeq_not_mem_rSet`: empirical degree-quantile removal sequences and
  weak vs. strong $\boldsymbol{r}$-set convergence (`new.tex` lines 788–795).
- `top_alpha_removal_giant_supercritical`, `top_alpha_removal_giant_subcritical`,
  `empirical_top_alpha_removal_giant_supercritical`,
  `empirical_top_alpha_removal_giant_subcritical`,
  `bottom_alpha_removal_giant_supercritical`, `bottom_alpha_removal_giant_subcritical`,
  `empirical_bottom_alpha_removal_giant_supercritical`,
  `empirical_bottom_alpha_removal_giant_subcritical`: Corollary 1.14(1)–(2) end-to-end giant
  vertex and edge asymptotics above and below `barAlphaCrit` and `underAlphaCrit`.

## Source correspondence

- `new.tex` (`arXiv:2303.16596v1`): Definition 1.8 and Remark 1.9
  (lines 212–221), Corollary `\label{alpha critical and size of giant k alpha}` (lines 327–396),
  and its proof (lines 788–795).
-/

public section

namespace Papers.arxiv_2303_16596

open Filter Finset ProbabilityTheory ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal Topology

universe u

/-! ### 1. Asymptotic Removed Fraction and Clamped $\lfloor n r_i p_i \rfloor$ Bridge -/

/-- **Remark 1.9** (`new.tex` lines 216–221): for any $\alpha$-sequence `r` and any sequence
`rn ∈ rSetWeak p r`, the removed vertex fraction `#(S n) / |V n|` converges to `α`. -/
theorem tendsto_card_degRemovalSet_div {V : ℕ → Type u} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {r : ℕ → ℝ} {rn : ℕ → ℕ → ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (hr : IsAlphaSeq p α r) (hrn : rn ∈ rSetWeak p r) (S : ∀ n, Finset (V n))
    (hS : ∀ᶠ n in atTop, IsDegRemovalSet (d n) (rn n) (S n)) :
    Tendsto (fun n ↦ (#(S n) : ℝ) / (Fintype.card (V n) : ℝ)) atTop (𝓝 α) := by
  classical
  have hcard_exp := tendsto_card_explodedVert_div hc hcard hrn S hS
  have hred := tendsto_redCount_div hc hcard hrn S hS
  have hcomb := ((tendsto_const_nhds (x := (1 : ℝ))).add hred).sub hcard_exp
  have hlim : 1 + expectedDegRemoval p r - betaParam p r = α := by
    rw [betaParam_eq_of_isAlphaSeq hr]; ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hS, hc.eventually_card_pos] with n hn hpos
  have hV : (Fintype.card (V n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [(card_explodedVert_isDegRemovalSet hn).1, Nat.cast_add,
    Nat.cast_sub (Finset.card_le_univ _), add_div, sub_div, div_self hV]
  ring

/-- Removal sequence realizing the clamped Definition 1.8 count
$\min(n_j, \lfloor n r_j p_j \rfloor)$ via $\lfloor n_j r_j^{(n)} \rfloor$. -/
noncomputable def clampedTargetRemovalSeq {W : Type*} [Fintype W] (p : PMF ℕ) (r : ℕ → ℝ)
    (d : W → ℕ) (j : ℕ) : ℝ :=
  if 1 ≤ j ∧ 0 < degreeCount d j then
    min 1 ((Nat.floor ((Fintype.card W : ℝ) * r j * (p j).toReal) : ℝ) / (degreeCount d j : ℝ))
  else 0

/-- Unfolding formula for `clampedTargetRemovalSeq`. -/
theorem clampedTargetRemovalSeq_def {W : Type*} [Fintype W] (p : PMF ℕ) (r : ℕ → ℝ)
    (d : W → ℕ) (j : ℕ) :
    clampedTargetRemovalSeq p r d j =
      if 1 ≤ j ∧ 0 < degreeCount d j then
        min 1 ((Nat.floor ((Fintype.card W : ℝ) * r j * (p j).toReal) : ℝ) / (degreeCount d j : ℝ))
      else 0 := by
  unfold clampedTargetRemovalSeq; rfl

/-- `clampedTargetRemovalSeq p r d` is always a valid removal sequence in `[0, 1]`. -/
theorem isRemovalSeq_clampedTargetRemovalSeq {W : Type*} [Fintype W] (p : PMF ℕ) (r : ℕ → ℝ)
    (d : W → ℕ) : IsRemovalSeq (clampedTargetRemovalSeq p r d) := by
  rw [isRemovalSeq_iff]; intro j _
  rw [clampedTargetRemovalSeq_def]; split_ifs
  · exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Exact finite-$n$ bridge between Definition 1.8 (`new.tex` line 213) and Section 3.1 (`new.tex`
line 692): `⌊n_j * clampedTargetRemovalSeq p r d j⌋ = min n_j ⌊n * r_j * p_j⌋` for all `j ≥ 1`. -/
theorem floor_mul_clampedTargetRemovalSeq {W : Type*} [Fintype W] (p : PMF ℕ) (r : ℕ → ℝ)
    (d : W → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    Nat.floor ((degreeCount d j : ℝ) * clampedTargetRemovalSeq p r d j) =
      min (degreeCount d j) (Nat.floor ((Fintype.card W : ℝ) * r j * (p j).toReal)) := by
  rw [clampedTargetRemovalSeq_def]
  rcases Nat.eq_zero_or_pos (degreeCount d j) with h0 | hpos
  · simp [hj, h0]
  · simp only [hj, hpos, and_self, ↓reduceIte]
    have hposR : (0 : ℝ) < degreeCount d j := Nat.cast_pos.mpr hpos
    have hmul : (degreeCount d j : ℝ) *
        min 1 ((Nat.floor ((Fintype.card W : ℝ) * r j * (p j).toReal) : ℝ) /
          (degreeCount d j : ℝ)) =
        ((min (degreeCount d j)
          (Nat.floor ((Fintype.card W : ℝ) * r j * (p j).toReal)) : ℕ) : ℝ) := by
      rw [mul_min_of_nonneg _ _ hposR.le, mul_one, mul_div_cancel₀ _ hposR.ne', Nat.cast_min]
    rw [hmul, Nat.floor_natCast]

/-- Under `DegreeConditions d p` and `|V n| → ∞`, `clampedTargetRemovalSeq p r (d n)` belongs to
`rSetWeak p r`, so Theorem 1.11 applies directly to $\min(n_j, \lfloor n r_j p_j \rfloor)$. -/
theorem clampedTargetRemovalSeq_mem_rSetWeak {V : ℕ → Type u} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} {r : ℕ → ℝ} (hc : DegreeConditions d p)
    (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop) (hr : IsRemovalSeq r) :
    (fun n ↦ clampedTargetRemovalSeq p r (d n)) ∈ rSetWeak p r := by
  rw [mem_rSetWeak_iff]
  refine ⟨fun n ↦ isRemovalSeq_clampedTargetRemovalSeq p r (d n), fun j hj hpj ↦ ?_⟩
  have hinv0 : Tendsto (fun n ↦ (1 : ℝ) / (Fintype.card (V n) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hcard)
  have hnum : Tendsto (fun n ↦
      (Nat.floor ((Fintype.card (V n) : ℝ) * r j * (p j).toReal) : ℝ) / (Fintype.card (V n) : ℝ))
      atTop (𝓝 (r j * (p j).toReal)) := by
    have hlow : Tendsto (fun n ↦ r j * (p j).toReal - 1 / (Fintype.card (V n) : ℝ))
        atTop (𝓝 (r j * (p j).toReal)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := r j * (p j).toReal)).sub hinv0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hc.eventually_card_pos] with n hn
      have hV : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr hn
      have hlt := Nat.lt_floor_add_one ((Fintype.card (V n) : ℝ) * r j * (p j).toReal)
      have hsub : r j * (p j).toReal - 1 / (Fintype.card (V n) : ℝ) =
          ((Fintype.card (V n) : ℝ) * r j * (p j).toReal - 1) / (Fintype.card (V n) : ℝ) := by
        field_simp [hV.ne']
      rw [hsub]; exact div_le_div_of_nonneg_right (by linarith) hV.le
    · filter_upwards [hc.eventually_card_pos] with n hn
      have hV : (0 : ℝ) < Fintype.card (V n) := Nat.cast_pos.mpr hn
      have hnn : 0 ≤ (Fintype.card (V n) : ℝ) * r j * (p j).toReal :=
        mul_nonneg (mul_nonneg hV.le (hr.nonneg hj)) ENNReal.toReal_nonneg
      exact (div_le_iff₀ hV).mpr (by
        calc (Nat.floor ((Fintype.card (V n) : ℝ) * r j * (p j).toReal) : ℝ)
            ≤ (Fintype.card (V n) : ℝ) * r j * (p j).toReal := Nat.floor_le hnn
          _ = r j * (p j).toReal * (Fintype.card (V n) : ℝ) := by ring)
  have hquot : Tendsto (fun n ↦
      (Nat.floor ((Fintype.card (V n) : ℝ) * r j * (p j).toReal) : ℝ) /
        (degreeCount (d n) j : ℝ)) atTop (𝓝 (r j)) := by
    have hdiv := hnum.div (hc.tendsto_prop j hj) hpj.ne'
    rw [mul_div_cancel_right₀ (r j) hpj.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hc.eventually_card_pos] with n hn
    dsimp only [Pi.div_apply]; rw [empiricalDegreeProp_def]
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn.ne') _ _
  have hmin : Tendsto (fun n ↦ min (1 : ℝ)
      ((Nat.floor ((Fintype.card (V n) : ℝ) * r j * (p j).toReal) : ℝ) /
        (degreeCount (d n) j : ℝ))) atTop (𝓝 (r j)) := by
    simpa [min_eq_right (hr.le_one hj)] using (tendsto_const_nhds (x := (1 : ℝ))).min hquot
  refine hmin.congr' ?_
  filter_upwards [(hc.tendsto_prop j hj).eventually (lt_mem_nhds hpj)] with n hprop
  have hdc_pos : 0 < degreeCount (d n) j := by
    by_contra! hz
    have h0 : degreeCount (d n) j = 0 := Nat.eq_zero_of_le_zero hz
    simp [empiricalDegreeProp_def, h0] at hprop
  simp [clampedTargetRemovalSeq_def, hj, hdc_pos]

/-! ### 2. Empirical Degree-Quantile Removal Sequences (`new.tex` lines 788–795) -/

/-- Empirical upper tail $\mathbb{P}(D_n > k) = |\{v : k < d(v)\}| / |W|$. -/
noncomputable def empTailGt {W : Type*} [Fintype W] (d : W → ℕ) (k : ℕ) : ℝ :=
  (#(Finset.univ.filter (k < d ·)) : ℝ) / (Fintype.card W : ℝ)

/-- Unfolding formula for `empTailGt`. -/
theorem empTailGt_def {W : Type*} [Fintype W] (d : W → ℕ) (k : ℕ) :
    empTailGt d k = (#(Finset.univ.filter (k < d ·)) : ℝ) / (Fintype.card W : ℝ) := by
  unfold empTailGt; rfl

/-- Empirical inclusive upper tail $\mathbb{P}(D_n \ge k) = |\{v : k \le d(v)\}| / |W|$. -/
noncomputable def empTailGe {W : Type*} [Fintype W] (d : W → ℕ) (k : ℕ) : ℝ :=
  (#(Finset.univ.filter (k ≤ d ·)) : ℝ) / (Fintype.card W : ℝ)

/-- Unfolding formula for `empTailGe`. -/
theorem empTailGe_def {W : Type*} [Fintype W] (d : W → ℕ) (k : ℕ) :
    empTailGe d k = (#(Finset.univ.filter (k ≤ d ·)) : ℝ) / (Fintype.card W : ℝ) := by
  unfold empTailGe; rfl

/-- Empirical strict lower tail $\mathbb{P}(D_n < l) = |\{v : d(v) < l\}| / |W|$. -/
noncomputable def empHeadLt {W : Type*} [Fintype W] (d : W → ℕ) (l : ℕ) : ℝ :=
  (#(Finset.univ.filter (d · < l)) : ℝ) / (Fintype.card W : ℝ)

/-- Unfolding formula for `empHeadLt`. -/
theorem empHeadLt_def {W : Type*} [Fintype W] (d : W → ℕ) (l : ℕ) :
    empHeadLt d l = (#(Finset.univ.filter (d · < l)) : ℝ) / (Fintype.card W : ℝ) := by
  unfold empHeadLt; rfl

/-- Empirical inclusive lower tail $\mathbb{P}(D_n \le l) = |\{v : d(v) \le l\}| / |W|$. -/
noncomputable def empHeadLe {W : Type*} [Fintype W] (d : W → ℕ) (l : ℕ) : ℝ :=
  (#(Finset.univ.filter (d · ≤ l)) : ℝ) / (Fintype.card W : ℝ)

/-- Unfolding formula for `empHeadLe`. -/
theorem empHeadLe_def {W : Type*} [Fintype W] (d : W → ℕ) (l : ℕ) :
    empHeadLe d l = (#(Finset.univ.filter (d · ≤ l)) : ℝ) / (Fintype.card W : ℝ) := by
  unfold empHeadLe; rfl

private lemma empTailGe_succ {W : Type*} [Fintype W] (d : W → ℕ) (k : ℕ) :
    empTailGe d (k + 1) = empTailGt d k := by
  rw [empTailGe_def, empTailGt_def]; congr 2

private lemma empTailGe_eq_add {W : Type*} [Fintype W] (d : W → ℕ) (k : ℕ) :
    empTailGe d k = empTailGt d k + empiricalDegreeProp d k := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (k < d ·)) (Finset.univ.filter (d · = k)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hu : Finset.univ.filter (k ≤ d ·) =
      Finset.univ.filter (k < d ·) ∪ Finset.univ.filter (d · = k) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hcard : #(Finset.univ.filter (k ≤ d ·)) =
      #(Finset.univ.filter (k < d ·)) + #(Finset.univ.filter (d · = k)) := by
    rw [hu, Finset.card_union_of_disjoint hdisj]
  rw [empTailGe_def, empTailGt_def, empiricalDegreeProp_def, ← add_div, degreeCount_def, hcard,
    Nat.cast_add]

private lemma empHeadLe_eq_lt_succ {W : Type*} [Fintype W] (d : W → ℕ) (l : ℕ) :
    empHeadLe d l = empHeadLt d (l + 1) := by
  rw [empHeadLe_def, empHeadLt_def]; congr 2

private lemma empHeadLe_eq_add {W : Type*} [Fintype W] (d : W → ℕ) (l : ℕ) :
    empHeadLe d l = empHeadLt d l + empiricalDegreeProp d l := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (d · < l)) (Finset.univ.filter (d · = l)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hu : Finset.univ.filter (d · ≤ l) =
      Finset.univ.filter (d · < l) ∪ Finset.univ.filter (d · = l) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hcard : #(Finset.univ.filter (d · ≤ l)) =
      #(Finset.univ.filter (d · < l)) + #(Finset.univ.filter (d · = l)) := by
    rw [hu, Finset.card_union_of_disjoint hdisj]
  rw [empHeadLe_def, empHeadLt_def, empiricalDegreeProp_def, ← add_div, degreeCount_def, hcard,
    Nat.cast_add]

private lemma empHeadLt_mono {W : Type*} [Fintype W] (d : W → ℕ) : Monotone (empHeadLt d) :=
  fun _ _ hmn ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ by
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, hv.2.trans_le hmn⟩))
    (Nat.cast_nonneg _)

private lemma empHeadLt_eq_sum_range {W : Type*} [Fintype W] (d : W → ℕ) (l : ℕ) :
    empHeadLt d l = ∑ j ∈ Finset.range l, empiricalDegreeProp d j := by
  induction l with
  | zero => simp [empHeadLt_def]
  | succ l ih =>
    rw [Finset.sum_range_succ, ← ih, ← empHeadLe_eq_add, empHeadLe_eq_lt_succ]

private lemma empHeadLe_eq_sum_range {W : Type*} [Fintype W] (d : W → ℕ) (l : ℕ) :
    empHeadLe d l = ∑ j ∈ Finset.range (l + 1), empiricalDegreeProp d j := by
  rw [empHeadLe_eq_lt_succ, empHeadLt_eq_sum_range]

private lemma empTailGt_add_empHeadLe {W : Type*} [Fintype W] [Nonempty W] (d : W → ℕ) (k : ℕ) :
    empTailGt d k + empHeadLe d k = 1 := by
  rw [empTailGt_def, empHeadLe_def, ← add_div]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (k < d ·)
  have hnot : (Finset.univ : Finset W).filter (fun v ↦ ¬ k < d v) =
      Finset.univ.filter (d · ≤ k) := by ext v; simp
  rw [hnot, Finset.card_univ] at hpart
  have hcast : ((#(Finset.univ.filter (k < d ·)) : ℝ) + #(Finset.univ.filter (d · ≤ k))) =
      Fintype.card W := by exact_mod_cast hpart
  rw [hcast, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Empirical top $\alpha$-quantile $k^{(n)} = \inf\{k \in \mathbb{N} : \mathbb{P}(D_n > k) <
\alpha\}$ (`new.tex` line 791). -/
noncomputable def empiricalTopQuantile {W : Type*} [Fintype W] (d : W → ℕ) (α : ℝ) : ℕ :=
  sInf {k : ℕ | empTailGt d k < α}

/-- Unfolding formula for `empiricalTopQuantile`. -/
theorem empiricalTopQuantile_def {W : Type*} [Fintype W] (d : W → ℕ) (α : ℝ) :
    empiricalTopQuantile d α = sInf {k : ℕ | empTailGt d k < α} := by
  unfold empiricalTopQuantile; rfl

/-- Empirical bottom $\alpha$-quantile $l^{(n)} = \inf\{l \in \mathbb{N} : \alpha \le
\mathbb{P}(D_n \le l)\}$ (`new.tex` line 794). -/
noncomputable def empiricalBottomQuantile {W : Type*} [Fintype W] (d : W → ℕ) (α : ℝ) : ℕ :=
  sInf {l : ℕ | α ≤ empHeadLe d l}

/-- Unfolding formula for `empiricalBottomQuantile`. -/
theorem empiricalBottomQuantile_def {W : Type*} [Fintype W] (d : W → ℕ) (α : ℝ) :
    empiricalBottomQuantile d α = sInf {l : ℕ | α ≤ empHeadLe d l} := by
  unfold empiricalBottomQuantile; rfl

/-- Characterizing bounds for `empiricalTopQuantile d α` when `0 < α ≤ empTailGe d 1`. -/
theorem empiricalTopQuantile_spec {W : Type*} [Fintype W] (d : W → ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ empTailGe d 1) :
    let k := empiricalTopQuantile d α
    1 ≤ k ∧ empTailGt d k < α ∧ α ≤ empTailGe d k ∧ 0 < degreeCount d k ∧ 0 < Fintype.card W := by
  dsimp only
  let K := Finset.univ.sup d
  have hK_zero : empTailGt d K = 0 := by
    rw [empTailGt_def]
    have hem : Finset.univ.filter (K < d ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun v hv ↦
      not_lt_of_ge (Finset.le_sup (f := d) hv)
    simp [hem]
  have hne : ({k : ℕ | empTailGt d k < α}).Nonempty :=
    ⟨K, by rw [Set.mem_ofPred_eq, hK_zero]; exact hα0⟩
  have hk_lt : empTailGt d (empiricalTopQuantile d α) < α := by
    rw [empiricalTopQuantile_def]; exact Nat.sInf_mem hne
  have hk1 : 1 ≤ empiricalTopQuantile d α := by
    by_contra hlt; have hk0 : empiricalTopQuantile d α = 0 := by omega
    rw [hk0, ← empTailGe_succ] at hk_lt; linarith
  have hk_ge : α ≤ empTailGe d (empiricalTopQuantile d α) := by
    have hnot : empiricalTopQuantile d α - 1 ∉ {k : ℕ | empTailGt d k < α} := fun hmem ↦ by
      have hle := Nat.sInf_le hmem
      rw [← empiricalTopQuantile_def] at hle; omega
    rw [Set.mem_ofPred_eq, not_lt] at hnot
    rwa [← empTailGe_succ, Nat.sub_add_cancel hk1] at hnot
  have hprop_pos : 0 < empiricalDegreeProp d (empiricalTopQuantile d α) := by
    linarith [empTailGe_eq_add d (empiricalTopQuantile d α)]
  rw [empiricalDegreeProp_def] at hprop_pos
  have hdc_pos : 0 < degreeCount d (empiricalTopQuantile d α) := by
    by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hprop_pos
  have hW_pos : 0 < Fintype.card W := by
    by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hprop_pos
  exact ⟨hk1, hk_lt, hk_ge, hdc_pos, hW_pos⟩

/-- Characterizing bounds for `empiricalBottomQuantile d α` when `empHeadLt d 1 < α` and
`α ≤ empHeadLe d (Finset.univ.sup d)`. -/
theorem empiricalBottomQuantile_spec {W : Type*} [Fintype W] (d : W → ℕ) {α : ℝ}
    (hα0 : empHeadLt d 1 < α) (hα1 : α ≤ empHeadLe d (Finset.univ.sup d)) :
    let l := empiricalBottomQuantile d α
    1 ≤ l ∧ empHeadLt d l < α ∧ α ≤ empHeadLe d l ∧ 0 < degreeCount d l ∧ 0 < Fintype.card W := by
  dsimp only
  have hne : ({l : ℕ | α ≤ empHeadLe d l}).Nonempty := ⟨Finset.univ.sup d, hα1⟩
  have hl_le : α ≤ empHeadLe d (empiricalBottomQuantile d α) := by
    rw [empiricalBottomQuantile_def]; exact Nat.sInf_mem hne
  have hl1 : 1 ≤ empiricalBottomQuantile d α := by
    by_contra hlt; have hl0 : empiricalBottomQuantile d α = 0 := by omega
    rw [hl0, empHeadLe_eq_lt_succ] at hl_le; linarith
  have hl_lt : empHeadLt d (empiricalBottomQuantile d α) < α := by
    have hnot : empiricalBottomQuantile d α - 1 ∉ {l : ℕ | α ≤ empHeadLe d l} := fun hmem ↦ by
      have hle := Nat.sInf_le hmem
      rw [← empiricalBottomQuantile_def] at hle; omega
    rw [Set.mem_ofPred_eq, not_le, empHeadLe_eq_lt_succ, Nat.sub_add_cancel hl1] at hnot
    exact hnot
  have hprop_pos : 0 < empiricalDegreeProp d (empiricalBottomQuantile d α) := by
    linarith [empHeadLe_eq_add d (empiricalBottomQuantile d α)]
  rw [empiricalDegreeProp_def] at hprop_pos
  have hdc_pos : 0 < degreeCount d (empiricalBottomQuantile d α) := by
    by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hprop_pos
  have hW_pos : 0 < Fintype.card W := by
    by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hprop_pos
  exact ⟨hl1, hl_lt, hl_le, hdc_pos, hW_pos⟩

/-- Empirical top $\alpha$-removal sequence $\bar{\boldsymbol{r}}^{(n)}(\alpha)$ (`new.tex` line
792): zeroes below $k^{(n)}$, $n(\alpha - \mathbb{P}(D_n > k^{(n)})) / n_{k^{(n)}}$ at $k^{(n)}$,
and ones above $k^{(n)}$ whenever $0 < \alpha \le \mathbb{P}(D_n \ge 1)$ (and `0` otherwise). -/
noncomputable def empiricalTopRemovalSeq {W : Type*} [Fintype W] (d : W → ℕ) (α : ℝ)
    (j : ℕ) : ℝ :=
  if 0 < α ∧ α ≤ empTailGe d 1 then
    let k := empiricalTopQuantile d α
    if j < k then 0
    else if j = k then (Fintype.card W : ℝ) * (α - empTailGt d k) / (degreeCount d k : ℝ)
    else 1
  else 0

/-- Unfolding formula for `empiricalTopRemovalSeq`. -/
theorem empiricalTopRemovalSeq_def {W : Type*} [Fintype W] (d : W → ℕ) (α : ℝ) (j : ℕ) :
    empiricalTopRemovalSeq d α j =
      if 0 < α ∧ α ≤ empTailGe d 1 then
        let k := empiricalTopQuantile d α
        if j < k then 0
        else if j = k then (Fintype.card W : ℝ) * (α - empTailGt d k) / (degreeCount d k : ℝ)
        else 1
      else 0 := by
  unfold empiricalTopRemovalSeq; rfl

/-- Empirical bottom $\alpha$-removal sequence $\underline{\boldsymbol{r}}^{(n)}(\alpha)$
(`new.tex` line 794): ones below $l^{(n)}$, $n(\alpha - \mathbb{P}(D_n < l^{(n)})) / n_{l^{(n)}}$
at $l^{(n)}$, and zeroes above $l^{(n)}$ whenever $\mathbb{P}(D_n < 1) < \alpha \le
\mathbb{P}(D_n \le \max d)$ (and `0` otherwise). -/
noncomputable def empiricalBottomRemovalSeq {W : Type*} [Fintype W] (d : W → ℕ) (α : ℝ)
    (j : ℕ) : ℝ :=
  if empHeadLt d 1 < α ∧ α ≤ empHeadLe d (Finset.univ.sup d) then
    let l := empiricalBottomQuantile d α
    if j < l then 1
    else if j = l then (Fintype.card W : ℝ) * (α - empHeadLt d l) / (degreeCount d l : ℝ)
    else 0
  else 0

/-- Unfolding formula for `empiricalBottomRemovalSeq`. -/
theorem empiricalBottomRemovalSeq_def {W : Type*} [Fintype W] (d : W → ℕ) (α : ℝ) (j : ℕ) :
    empiricalBottomRemovalSeq d α j =
      if empHeadLt d 1 < α ∧ α ≤ empHeadLe d (Finset.univ.sup d) then
        let l := empiricalBottomQuantile d α
        if j < l then 1
        else if j = l then (Fintype.card W : ℝ) * (α - empHeadLt d l) / (degreeCount d l : ℝ)
        else 0
      else 0 := by
  unfold empiricalBottomRemovalSeq; rfl

/-- `empiricalTopRemovalSeq d α` is a valid removal sequence in `[0, 1]` for all `d` and `α`. -/
theorem isRemovalSeq_empiricalTopRemovalSeq {W : Type*} [Fintype W] (d : W → ℕ) (α : ℝ) :
    IsRemovalSeq (empiricalTopRemovalSeq d α) := by
  rw [isRemovalSeq_iff]; intro j _
  rw [empiricalTopRemovalSeq_def]; dsimp only
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨_, hk_lt, hk_ge, hdc, hW⟩ := empiricalTopQuantile_spec d h.1 h.2
    have hdcR : (0 : ℝ) < degreeCount d (empiricalTopQuantile d α) := Nat.cast_pos.mpr hdc
    have hWR : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr hW
    refine ⟨div_nonneg (mul_nonneg hWR.le (by linarith)) hdcR.le, (div_le_one hdcR).mpr ?_⟩
    have hadd := empTailGe_eq_add d (empiricalTopQuantile d α)
    rw [empiricalDegreeProp_def] at hadd
    have hle : α - empTailGt d (empiricalTopQuantile d α) ≤
        (degreeCount d (empiricalTopQuantile d α) : ℝ) / (Fintype.card W : ℝ) := by linarith
    exact (le_div_iff₀' hWR).mp hle
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- `empiricalBottomRemovalSeq d α` is a valid removal sequence in `[0, 1]` for all `d` and `α`. -/
theorem isRemovalSeq_empiricalBottomRemovalSeq {W : Type*} [Fintype W] (d : W → ℕ) (α : ℝ) :
    IsRemovalSeq (empiricalBottomRemovalSeq d α) := by
  rw [isRemovalSeq_iff]; intro j _
  rw [empiricalBottomRemovalSeq_def]; dsimp only
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · obtain ⟨_, hl_lt, hl_le, hdc, hW⟩ := empiricalBottomQuantile_spec d h.1 h.2
    have hdcR : (0 : ℝ) < degreeCount d (empiricalBottomQuantile d α) := Nat.cast_pos.mpr hdc
    have hWR : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr hW
    refine ⟨div_nonneg (mul_nonneg hWR.le (by linarith)) hdcR.le, (div_le_one hdcR).mpr ?_⟩
    have hadd := empHeadLe_eq_add d (empiricalBottomQuantile d α)
    rw [empiricalDegreeProp_def] at hadd
    have hle : α - empHeadLt d (empiricalBottomQuantile d α) ≤
        (degreeCount d (empiricalBottomQuantile d α) : ℝ) / (Fintype.card W : ℝ) := by linarith
    exact (le_div_iff₀' hWR).mp hle
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Exact piecewise-linear identity
`(n_j / n) * empiricalTopRemovalSeq d α j = max 0 (min (n_j / n) (α - empTailGt d j))`
whenever `0 < α ≤ empTailGe d 1`. -/
theorem empiricalDegreeProp_mul_empiricalTopRemovalSeq {W : Type*} [Fintype W] (d : W → ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ empTailGe d 1) (j : ℕ) :
    empiricalDegreeProp d j * empiricalTopRemovalSeq d α j =
      max 0 (min (empiricalDegreeProp d j) (α - empTailGt d j)) := by
  obtain ⟨_, hk_lt, hk_ge, hdc, hW⟩ := empiricalTopQuantile_spec d hα0 hα1
  set k := empiricalTopQuantile d α
  rw [empiricalTopRemovalSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα0, hα1⟩ h]
  dsimp only
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h, mul_zero]
    have hge : empTailGe d k ≤ empTailGt d j := by
      have hle : j + 1 ≤ k := hjk
      rw [← empTailGe_succ, empTailGe_def, empTailGe_def]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ by
          simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hle.trans hv.2⟩))
        (Nat.cast_nonneg _)
    have hnp : α - empTailGt d j ≤ 0 := by linarith
    rw [min_eq_right (hnp.trans (empiricalDegreeProp_nonneg d j)), max_eq_left hnp]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl k),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hdcR : (degreeCount d k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdc.ne'
    have hWR : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
    have hlhs : empiricalDegreeProp d k *
        ((Fintype.card W : ℝ) * (α - empTailGt d k) / (degreeCount d k : ℝ)) =
        α - empTailGt d k := by rw [empiricalDegreeProp_def]; field_simp [hdcR, hWR]
    have hadd := empTailGe_eq_add d k
    rw [hlhs, min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hjk),
      ite_eq_right_iff.mpr fun h ↦ absurd h hjk.ne', mul_one]
    have hle : empTailGe d j ≤ empTailGt d k := by
      rw [← empTailGe_succ, empTailGe_def, empTailGe_def]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card fun v hv ↦ by
          simp only [Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, (Nat.succ_le_of_lt hjk).trans hv.2⟩))
        (Nat.cast_nonneg _)
    have hadd := empTailGe_eq_add d j
    rw [min_eq_left (by linarith), max_eq_right (empiricalDegreeProp_nonneg d j)]

/-- Exact piecewise-linear identity
`(n_j / n) * empiricalBottomRemovalSeq d α j = max 0 (min (n_j / n) (α - empHeadLt d j))`
whenever `empHeadLt d 1 < α ≤ empHeadLe d (Finset.univ.sup d)`. -/
theorem empiricalDegreeProp_mul_empiricalBottomRemovalSeq {W : Type*} [Fintype W] (d : W → ℕ)
    {α : ℝ} (hα0 : empHeadLt d 1 < α) (hα1 : α ≤ empHeadLe d (Finset.univ.sup d)) (j : ℕ) :
    empiricalDegreeProp d j * empiricalBottomRemovalSeq d α j =
      max 0 (min (empiricalDegreeProp d j) (α - empHeadLt d j)) := by
  obtain ⟨_, hl_lt, hl_le, hdc, hW⟩ := empiricalBottomQuantile_spec d hα0 hα1
  set l := empiricalBottomQuantile d α
  rw [empiricalBottomRemovalSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα0, hα1⟩ h]
  dsimp only
  rcases lt_trichotomy j l with hjl | rfl | hjl
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjl h, mul_one]
    have hle : empHeadLe d j ≤ empHeadLt d l := by
      rw [empHeadLe_eq_lt_succ]; exact empHeadLt_mono d (Nat.succ_le_of_lt hjl)
    have hadd := empHeadLe_eq_add d j
    rw [min_eq_left (by linarith), max_eq_right (empiricalDegreeProp_nonneg d j)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl l),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hdcR : (degreeCount d l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdc.ne'
    have hWR : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
    have hlhs : empiricalDegreeProp d l *
        ((Fintype.card W : ℝ) * (α - empHeadLt d l) / (degreeCount d l : ℝ)) =
        α - empHeadLt d l := by rw [empiricalDegreeProp_def]; field_simp [hdcR, hWR]
    have hadd := empHeadLe_eq_add d l
    rw [hlhs, min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hjl),
      ite_eq_right_iff.mpr fun h ↦ absurd h hjl.ne', mul_zero]
    have hle : empHeadLe d l ≤ empHeadLt d j := by
      rw [empHeadLe_eq_lt_succ]; exact empHeadLt_mono d (Nat.succ_le_of_lt hjl)
    have hnp : α - empHeadLt d j ≤ 0 := by linarith
    rw [min_eq_right (hnp.trans (empiricalDegreeProp_nonneg d j)), max_eq_left hnp]

/-- **Proof of Corollary 1.14 (`new.tex` lines 791–793, top quantile)**: under
`DegreeConditions d p` and `α ∈ (0, 1)`, the empirical top $\alpha$-quantile removal sequence
belongs to `rSetWeak p (topRemovalSeq p α)`. -/
theorem empiricalTopRemovalSeq_mem_rSetWeak {V : ℕ → Type u} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} (hc : DegreeConditions d p)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (fun n ↦ empiricalTopRemovalSeq (d n) α) ∈ rSetWeak p (topRemovalSeq p α) := by
  rw [mem_rSetWeak_iff]
  refine ⟨fun n ↦ isRemovalSeq_empiricalTopRemovalSeq (d n) α, fun j hj hpj ↦ ?_⟩
  have hge1 : Tendsto (fun n ↦ empTailGe (d n) 1) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ 1 - empiricalDegreeProp (d n) 0) atTop (𝓝 (1 - 0)) := by
      simpa [hc.p_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hc.tendsto_prop_all 0)
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hc.eventually_card_pos] with n hn
    have : Nonempty (V n) := Fintype.card_pos_iff.mp hn
    have h1 := empTailGt_add_empHeadLe (d n) 0
    rw [← empTailGe_succ, empHeadLe_eq_sum_range, Finset.range_one, Finset.sum_singleton] at h1
    linarith
  have hgt_j : Tendsto (fun n ↦ empTailGt (d n) j) atTop (𝓝 (probGt p j)) := by
    have hsum : Tendsto (fun n ↦ 1 - ∑ i ∈ Finset.range (j + 1), empiricalDegreeProp (d n) i)
        atTop (𝓝 (1 - ∑ i ∈ Finset.range (j + 1), (p i).toReal)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_finsetSum _ fun i _ ↦ hc.tendsto_prop_all i)
    rw [← probLe_def, ← probGt_def] at hsum
    refine hsum.congr' ?_
    filter_upwards [hc.eventually_card_pos] with n hn
    have : Nonempty (V n) := Fintype.card_pos_iff.mp hn
    have h1 := empTailGt_add_empHeadLe (d n) j
    rw [empHeadLe_eq_sum_range] at h1; linarith
  have hprod : Tendsto (fun n ↦ empiricalDegreeProp (d n) j * empiricalTopRemovalSeq (d n) α j)
      atTop (𝓝 ((p j).toReal * topRemovalSeq p α j)) := by
    have hmax : Tendsto
        (fun n ↦ max (0 : ℝ) (min (empiricalDegreeProp (d n) j) (α - empTailGt (d n) j)))
        atTop (𝓝 (max (0 : ℝ) (min (p j).toReal (α - probGt p j)))) :=
      (tendsto_const_nhds (x := (0 : ℝ))).max
        ((hc.tendsto_prop j hj).min ((tendsto_const_nhds (x := α)).sub hgt_j))
    rw [← pmf_mul_topRemovalSeq_eq hc.p_zero hα j] at hmax
    refine hmax.congr' ?_
    filter_upwards [hge1.eventually (lt_mem_nhds hα.2)] with n hn
    exact (empiricalDegreeProp_mul_empiricalTopRemovalSeq (d n) hα.1 hn.le j).symm
  have hdiv := hprod.div (hc.tendsto_prop j hj) hpj.ne'
  rw [mul_div_cancel_left₀ _ hpj.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [(hc.tendsto_prop j hj).eventually (lt_mem_nhds hpj)] with n hn
  exact mul_div_cancel_left₀ _ hn.ne'

/-- **Proof of Corollary 1.14 (`new.tex` line 794, bottom quantile)**: under
`DegreeConditions d p` and `α ∈ (0, 1)`, the empirical bottom $\alpha$-quantile removal sequence
belongs to `rSetWeak p (bottomRemovalSeq p α)`. -/
theorem empiricalBottomRemovalSeq_mem_rSetWeak {V : ℕ → Type u} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} (hc : DegreeConditions d p)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (fun n ↦ empiricalBottomRemovalSeq (d n) α) ∈ rSetWeak p (bottomRemovalSeq p α) := by
  rw [mem_rSetWeak_iff]
  refine ⟨fun n ↦ isRemovalSeq_empiricalBottomRemovalSeq (d n) α, fun j hj hpj ↦ ?_⟩
  have hlt1 : Tendsto (fun n ↦ empHeadLt (d n) 1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ empiricalDegreeProp (d n) 0) atTop (𝓝 0) := by
      simpa [hc.p_zero] using hc.tendsto_prop_all 0
    refine h0.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [empHeadLt_eq_sum_range, Finset.range_one, Finset.sum_singleton]
  have hlt_j : Tendsto (fun n ↦ empHeadLt (d n) j) atTop (𝓝 (probLt p j)) := by
    simp_rw [empHeadLt_eq_sum_range, probLt_def]
    exact tendsto_finsetSum _ fun i _ ↦ hc.tendsto_prop_all i
  have hprod : Tendsto (fun n ↦ empiricalDegreeProp (d n) j * empiricalBottomRemovalSeq (d n) α j)
      atTop (𝓝 ((p j).toReal * bottomRemovalSeq p α j)) := by
    have hmax : Tendsto
        (fun n ↦ max (0 : ℝ) (min (empiricalDegreeProp (d n) j) (α - empHeadLt (d n) j)))
        atTop (𝓝 (max (0 : ℝ) (min (p j).toReal (α - probLt p j)))) :=
      (tendsto_const_nhds (x := (0 : ℝ))).max
        ((hc.tendsto_prop j hj).min ((tendsto_const_nhds (x := α)).sub hlt_j))
    rw [← pmf_mul_bottomRemovalSeq_eq hc.p_zero hα j] at hmax
    refine hmax.congr' ?_
    filter_upwards [hlt1.eventually (gt_mem_nhds hα.1), hc.eventually_card_pos] with n hn0 hn_card
    have hsup1 : empHeadLe (d n) (Finset.univ.sup (d n)) = 1 := by
      rw [empHeadLe_def]
      have hall : Finset.univ.filter (fun v ↦ d n v ≤ Finset.univ.sup (d n)) = Finset.univ :=
        Finset.filter_eq_self.mpr fun v hv ↦ Finset.le_sup (f := d n) hv
      rw [hall, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr hn_card.ne')]
    exact (empiricalDegreeProp_mul_empiricalBottomRemovalSeq (d n) hn0
      (hsup1 ▸ hα.2.le) j).symm
  have hdiv := hprod.div (hc.tendsto_prop j hj) hpj.ne'
  rw [mul_div_cancel_left₀ _ hpj.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [(hc.tendsto_prop j hj).eventually (lt_mem_nhds hpj)] with n hn
  exact mul_div_cancel_left₀ _ hn.ne'

/-- When every positive degree has positive limiting probability (`∀ j ≥ 1, 0 < (p j).toReal`),
`empiricalTopRemovalSeq` belongs to the strong `rSet (topRemovalSeq p α)`. -/
theorem empiricalTopRemovalSeq_mem_rSet_of_pos {V : ℕ → Type u} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} (hc : DegreeConditions d p)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hpos : ∀ j : ℕ, 1 ≤ j → 0 < (p j).toReal) :
    (fun n ↦ empiricalTopRemovalSeq (d n) α) ∈ rSet (topRemovalSeq p α) := by
  have hw := mem_rSetWeak_iff.mp (empiricalTopRemovalSeq_mem_rSetWeak hc hα)
  exact mem_rSet_iff.mpr ⟨hw.1, fun j hj ↦ hw.2 j hj (hpos j hj)⟩

/-- When every positive degree has positive limiting probability (`∀ j ≥ 1, 0 < (p j).toReal`),
`empiricalBottomRemovalSeq` belongs to the strong `rSet (bottomRemovalSeq p α)`. -/
theorem empiricalBottomRemovalSeq_mem_rSet_of_pos {V : ℕ → Type u} [∀ n, Fintype (V n)]
    {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} (hc : DegreeConditions d p)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hpos : ∀ j : ℕ, 1 ≤ j → 0 < (p j).toReal) :
    (fun n ↦ empiricalBottomRemovalSeq (d n) α) ∈ rSet (bottomRemovalSeq p α) := by
  have hw := mem_rSetWeak_iff.mp (empiricalBottomRemovalSeq_mem_rSetWeak hc hα)
  exact mem_rSet_iff.mpr ⟨hw.1, fun j hj ↦ hw.2 j hj (hpos j hj)⟩

private noncomputable def halfOneThreePMF : PMF ℕ :=
  PMF.ofFinset (fun j : ℕ ↦ ENNReal.ofReal (if j = 1 then 1 / 2 else if j = 3 then 1 / 2 else 0))
    {1, 3}
    (by
      rw [Finset.sum_pair (by decide), ite_eq_left_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide : (3 : ℕ) = 1 → _),
        ite_eq_left_iff.mpr (by decide), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2])

private lemma halfOneThreePMF_toReal (j : ℕ) :
    (halfOneThreePMF j).toReal = if j = 1 then 1 / 2 else if j = 3 then 1 / 2 else 0 := by
  change (PMF.ofFinset _ _ _ _ j).toReal = _
  rw [PMF.ofFinset_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

/-- Sharpness witness for `new.tex` line 793 (`rSet` vs. `rSetWeak`): on $V_n = \mathrm{Fin}(2n+4)$
with $n+3$ degree-$1$ vertices and $n+1$ degree-$3$ vertices ($p = \frac{1}{2}\delta_1 +
\frac{1}{2}\delta_3$, $\alpha = \frac{1}{2}$), `DegreeConditions d p` and even degree sum hold and
`empiricalTopRemovalSeq (d ·) (1/2) ∈ rSetWeak p (topRemovalSeq p (1/2))`, yet at the zero-mass
degree $j = 2$ we have $\bar{r}^{(n)}_2(1/2) = 1$ for all $n$ while $\bar{r}_2(1/2) = 0$, so
`empiricalTopRemovalSeq (d ·) (1/2) ∉ rSet (topRemovalSeq p (1/2))`. -/
theorem erratum_empiricalTopRemovalSeq_not_mem_rSet :
    ∃ (d : ∀ n : ℕ, Fin (2 * n + 4) → ℕ) (p : PMF ℕ),
      DegreeConditions d p ∧
      (∀ n, Even (degreeSequenceSum (d n))) ∧
      (1 : ℝ≥0∞) < nuOrigENNReal p ∧
      (fun n ↦ empiricalTopRemovalSeq (d n) (1 / 2)) ∈
        rSetWeak p (topRemovalSeq p (1 / 2)) ∧
      (∀ n, empiricalTopRemovalSeq (d n) (1 / 2) 2 = 1) ∧
      topRemovalSeq p (1 / 2) 2 = 0 ∧
      (fun n ↦ empiricalTopRemovalSeq (d n) (1 / 2)) ∉
        rSet (topRemovalSeq p (1 / 2)) := by
  let d : ∀ n : ℕ, Fin (2 * n + 4) → ℕ := fun n v ↦ if v.1 < n + 3 then 1 else 3
  let p := halfOneThreePMF
  have hp0 : p 0 = 0 := by
    change PMF.ofFinset _ _ _ _ 0 = 0; rw [PMF.ofFinset_apply]; simp
  have hsum_f : ∀ f : ℕ → ℝ, Summable (fun j : ℕ ↦ f j * (p j).toReal) := fun f ↦
    summable_of_ne_finset_zero (s := {1, 3}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [p, halfOneThreePMF_toReal, hj.1, hj.2]
  have htsum_f : ∀ f : ℕ → ℝ,
      (∑' j : ℕ, f j * (p j).toReal) = f 1 * (1 / 2) + f 3 * (1 / 2) := fun f ↦ by
    rw [tsum_eq_sum (s := {1, 3}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [p, halfOneThreePMF_toReal, hj.1, hj.2], Finset.sum_pair (by decide)]
    simp [p, halfOneThreePMF_toReal]
  have hdc1 : ∀ n, degreeCount (d n) 1 = n + 3 := fun n ↦ by
    rw [degreeCount_def, ← Finset.card_range (n + 3)]
    exact Finset.card_bij (fun (v : Fin (2 * n + 4)) _ ↦ v.1)
      (fun v hv ↦ by
        simp only [d, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        split_ifs at hv with hlt <;> [exact Finset.mem_range.mpr hlt; omega])
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
        by simp [d, Finset.mem_range.mp hk], rfl⟩)
  have hdc3 : ∀ n, degreeCount (d n) 3 = n + 1 := fun n ↦ by
    have htot := sum_degreeCount (d n)
    have hsub : Finset.univ.image (d n) ⊆ {1, 3} := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨v, _, rfl⟩
      dsimp [d]; split_ifs <;> simp
    have hsum13 : degreeCount (d n) 1 + degreeCount (d n) 3 = 2 * n + 4 := by
      have hs := Finset.sum_subset (f := degreeCount (d n)) hsub fun j _ hj ↦
        degreeCount_eq_zero_of_notMem (d n) hj
      rw [Finset.sum_pair (by decide), htot, Fintype.card_fin] at hs
      exact hs.symm
    have h1 := hdc1 n; omega
  have hdc_other : ∀ n j, j ≠ 1 → j ≠ 3 → degreeCount (d n) j = 0 := fun n j hj1 hj3 ↦ by
    refine degreeCount_eq_zero_of_notMem (d n) fun hm ↦ ?_
    rcases Finset.mem_image.mp hm with ⟨v, _, hv⟩
    dsimp [d] at hv; split_ifs at hv <;> omega
  have hdeg_sum : ∀ n, degreeSequenceSum (d n) = 4 * n + 6 := fun n ↦ by
    have h1 := sum_mul_degreeCount (d n)
    have hsub : Finset.univ.image (d n) ⊆ {1, 3} := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨v, _, rfl⟩; dsimp [d]; split_ifs <;> simp
    have hs := Finset.sum_subset (f := fun j ↦ j * degreeCount (d n) j) hsub fun j _ hj ↦ by
      rw [degreeCount_eq_zero_of_notMem (d n) hj, mul_zero]
    rw [Finset.sum_pair (by decide), h1, hdc1 n, hdc3 n] at hs
    omega
  have heven : ∀ n, Even (degreeSequenceSum (d n)) := fun n ↦ by
    rw [hdeg_sum n]; exact ⟨2 * n + 3, by omega⟩
  have ht_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).atTop_add
        tendsto_const_nhds)
  have ht_prop1 : Tendsto (fun n ↦ empiricalDegreeProp (d n) 1) atTop (𝓝 (1 / 2)) := by
    have heq : (fun n ↦ empiricalDegreeProp (d n) 1) =
        fun n : ℕ ↦ (1 + ((n : ℝ) + 2)⁻¹) / 2 := by
      ext n; rw [empiricalDegreeProp_def, hdc1 n, Fintype.card_fin]; push_cast
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn]; ring
    rw [heq]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add ht_inv).div_const 2
  have ht_prop3 : Tendsto (fun n ↦ empiricalDegreeProp (d n) 3) atTop (𝓝 (1 / 2)) := by
    have heq : (fun n ↦ empiricalDegreeProp (d n) 3) =
        fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) / 2 := by
      ext n; rw [empiricalDegreeProp_def, hdc3 n, Fintype.card_fin]; push_cast
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn]; ring
    rw [heq]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_inv).div_const 2
  have hc : DegreeConditions d p :=
    { p_zero := hp0
      summable_mean := hsum_f (fun j ↦ (j : ℝ))
      tendsto_prop := fun j _ ↦ by
        by_cases hj1 : j = 1
        · subst hj1; simpa [p, halfOneThreePMF_toReal] using ht_prop1
        · by_cases hj3 : j = 3
          · subst hj3; simpa [p, halfOneThreePMF_toReal] using ht_prop3
          · simp [p, halfOneThreePMF_toReal, hj1, hj3, empiricalDegreeProp_def,
              hdc_other _ j hj1 hj3]
      tendsto_mean := by
        have hm : pmfMean p = 2 := by rw [pmfMean_def, htsum_f (fun j ↦ (j : ℝ))]; norm_num
        have heq : (fun n ↦ ∑' j : ℕ, (j : ℝ) * empiricalDegreeProp (d n) j) =
            fun n : ℕ ↦ 2 - ((n : ℝ) + 2)⁻¹ := by
          ext n; rw [tsum_mul_empiricalDegreeProp (d n), hdeg_sum n, Fintype.card_fin]; push_cast
          have hn : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hn]; ring
        rw [hm, heq]; simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub ht_inv }
  have hnu : (1 : ℝ≥0∞) < nuOrigENNReal p := by
    rw [nuOrigENNReal_def, one_lt_nuENNReal_iff hp0 hc.summable_mean isRemovalSeq_zero
      (summable_nu_term_of_secondMoment isRemovalSeq_zero (hsum_f (fun j ↦ (j : ℝ) ^ 2))),
      nuReal_def, show pmfMean p = 2 by rw [pmfMean_def, htsum_f (fun j ↦ (j : ℝ))]; norm_num,
      htsum_f (fun j ↦ (j : ℝ) * ((j : ℝ) - 1) * (1 - 0))]
    norm_num
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hw := empiricalTopRemovalSeq_mem_rSetWeak hc hα
  have hemp2 : ∀ n, empiricalTopRemovalSeq (d n) (1 / 2) 2 = 1 := fun n ↦ by
    have hge1 : empTailGe (d n) 1 = 1 := by
      have : Nonempty (Fin (2 * n + 4)) := ⟨⟨0, by omega⟩⟩
      have h1 := empTailGt_add_empHeadLe (d n) 0
      rw [← empTailGe_succ, empHeadLe_eq_sum_range, Finset.range_one, Finset.sum_singleton,
        empiricalDegreeProp_def, hdc_other n 0 (by decide) (by decide)] at h1
      norm_num at h1; linarith
    have hgt1 : empTailGt (d n) 1 < 1 / 2 := by
      have : Nonempty (Fin (2 * n + 4)) := ⟨⟨0, by omega⟩⟩
      have h1 := empTailGt_add_empHeadLe (d n) 1
      rw [empHeadLe_eq_sum_range, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        empiricalDegreeProp_def, hdc_other n 0 (by decide) (by decide), empiricalDegreeProp_def,
        hdc1 n, Fintype.card_fin] at h1
      have hgt_half : (1 / 2 : ℝ) < ((n + 3 : ℕ) : ℝ) / ((2 * n + 4 : ℕ) : ℝ) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; push_cast; linarith
      push_cast at h1 hgt_half
      rw [zero_div, zero_add] at h1
      linarith
    have hk_le1 : empiricalTopQuantile (d n) (1 / 2) ≤ 1 := by
      rw [empiricalTopQuantile_def]; exact Nat.sInf_le hgt1
    have hcond : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ empTailGe (d n) 1 :=
      ⟨by norm_num, by rw [hge1]; norm_num⟩
    rw [empiricalTopRemovalSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have htop2 : topRemovalSeq p (1 / 2) 2 = 0 := by
    have hle3 : probLe p 3 = 1 := by
      rw [probLe_def]; simp [Finset.sum_range_succ, p, halfOneThreePMF_toReal]; norm_num
    have hlt3 : probLt p 3 = 1 / 2 := by
      rw [probLt_def]; simp [Finset.sum_range_succ, p, halfOneThreePMF_toReal]
    have hk3 : topAlphaQuantile p (1 / 2) = 3 :=
      (topAlphaQuantile_unique hp0 hα (by rw [probGt_def, hle3]; norm_num)
        (by rw [probGe_def, hlt3]; norm_num)).symm
    exact topRemovalSeq_apply_lt (by omega)
  refine ⟨d, p, hc, heven, hnu, hw, hemp2, htop2, fun hmem ↦ ?_⟩
  have ht := (mem_rSet_iff.mp hmem).2 2 (by decide)
  simp only [hemp2, htop2] at ht
  exact absurd (tendsto_nhds_unique ht tendsto_const_nhds) one_ne_zero.symm

/-! ### 3. Corollary 1.14: Giant Phase Transition for Top and Bottom $\alpha$-Removal -/

/-- **Corollary 1.14(1), supercritical** (`\label{alpha critical and size of giant k alpha}`):
for `α ∈ (0, 1)` with `α < barAlphaCrit p` and any `rn ∈ rSetWeak p (topRemovalSeq p α)`, both
giant vertex and edge proportions converge uniformly to positive limits
`giantVertexProp p (topRemovalSeq p α) > 0` and `giantEdgeProp p (topRemovalSeq p α) > 0`. -/
theorem top_alpha_removal_giant_supercritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {rn : ℕ → ℕ → ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hrn : rn ∈ rSetWeak p (topRemovalSeq p α)) (hlt : α < barAlphaCrit p) :
    TendstoUnifDegRemoval d rn
        (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ))
        (giantVertexProp p (topRemovalSeq p α)) ∧
      0 < giantVertexProp p (topRemovalSeq p α) ∧
      TendstoUnifDegRemoval d rn
        (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ))
        (giantEdgeProp p (topRemovalSeq p α)) ∧
      0 < giantEdgeProp p (topRemovalSeq p α) := by
  have hr := isAlphaSeq_topRemovalSeq hc.p_zero hα
  have hnu := (alpha_lt_barAlphaCrit_iff hc.p_zero hc.summable_mean hα).mp hlt
  obtain ⟨hv1, hv2⟩ := giant_vertices_after_removal_supercritical hc hcard heven hr hrn hnu
  obtain ⟨he1, he2⟩ := giant_edges_after_removal_supercritical hc hcard heven hr hrn hnu
  exact ⟨hv1, hv2, he1, he2⟩

/-- **Corollary 1.14(1), subcritical/critical regime**: for `α ∈ (0, 1)` with
`barAlphaCrit p ≤ α` and any `rn ∈ rSetWeak p (topRemovalSeq p α)`, both giant vertex and edge
proportions converge uniformly to `0`. -/
theorem top_alpha_removal_giant_subcritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {rn : ℕ → ℕ → ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hrn : rn ∈ rSetWeak p (topRemovalSeq p α)) (hle : barAlphaCrit p ≤ α) :
    TendstoUnifDegRemoval d rn
        (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ)) 0 ∧
      TendstoUnifDegRemoval d rn
        (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ)) 0 := by
  have hr := isAlphaSeq_topRemovalSeq hc.p_zero hα
  have hnu := (barAlphaCrit_le_iff hc.p_zero hc.summable_mean hα).mp hle
  exact ⟨giant_vertices_after_removal_subcritical hc hcard heven hr hrn hnu,
    giant_edges_after_removal_subcritical hc hcard heven hr hrn hnu⟩

/-- **Corollary 1.14(1) for empirical quantiles $\bar{\boldsymbol{r}}^{(n)}(\alpha)$,
supercritical** (`α < barAlphaCrit p`). -/
theorem empirical_top_alpha_removal_giant_supercritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : α < barAlphaCrit p) :
    TendstoUnifDegRemoval d (fun n ↦ empiricalTopRemovalSeq (d n) α)
        (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ))
        (giantVertexProp p (topRemovalSeq p α)) ∧
      0 < giantVertexProp p (topRemovalSeq p α) ∧
      TendstoUnifDegRemoval d (fun n ↦ empiricalTopRemovalSeq (d n) α)
        (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ))
        (giantEdgeProp p (topRemovalSeq p α)) ∧
      0 < giantEdgeProp p (topRemovalSeq p α) :=
  top_alpha_removal_giant_supercritical hc hcard heven hα
    (empiricalTopRemovalSeq_mem_rSetWeak hc hα) hlt

/-- **Corollary 1.14(1) for empirical quantiles $\bar{\boldsymbol{r}}^{(n)}(\alpha)$,
subcritical/critical** (`barAlphaCrit p ≤ α`). -/
theorem empirical_top_alpha_removal_giant_subcritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hle : barAlphaCrit p ≤ α) :
    TendstoUnifDegRemoval d (fun n ↦ empiricalTopRemovalSeq (d n) α)
        (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ)) 0 ∧
      TendstoUnifDegRemoval d (fun n ↦ empiricalTopRemovalSeq (d n) α)
        (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ)) 0 :=
  top_alpha_removal_giant_subcritical hc hcard heven hα
    (empiricalTopRemovalSeq_mem_rSetWeak hc hα) hle

/-- **Corollary 1.14(2), supercritical** (`\label{alpha critical and size of giant k alpha}`):
for `α ∈ (0, 1)` with `α < underAlphaCrit p` and any `rn ∈ rSetWeak p (bottomRemovalSeq p α)`,
both giant vertex and edge proportions converge uniformly to positive limits
`giantVertexProp p (bottomRemovalSeq p α) > 0` and `giantEdgeProp p (bottomRemovalSeq p α) > 0`. -/
theorem bottom_alpha_removal_giant_supercritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {rn : ℕ → ℕ → ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hrn : rn ∈ rSetWeak p (bottomRemovalSeq p α)) (hlt : α < underAlphaCrit p) :
    TendstoUnifDegRemoval d rn
        (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ))
        (giantVertexProp p (bottomRemovalSeq p α)) ∧
      0 < giantVertexProp p (bottomRemovalSeq p α) ∧
      TendstoUnifDegRemoval d rn
        (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ))
        (giantEdgeProp p (bottomRemovalSeq p α)) ∧
      0 < giantEdgeProp p (bottomRemovalSeq p α) := by
  have hr := isAlphaSeq_bottomRemovalSeq hc.p_zero hα
  have hnu := (alpha_lt_underAlphaCrit_iff hc.p_zero hc.summable_mean hα).mp hlt
  obtain ⟨hv1, hv2⟩ := giant_vertices_after_removal_supercritical hc hcard heven hr hrn hnu
  obtain ⟨he1, he2⟩ := giant_edges_after_removal_supercritical hc hcard heven hr hrn hnu
  exact ⟨hv1, hv2, he1, he2⟩

/-- **Corollary 1.14(2), subcritical/critical regime**: for `α ∈ (0, 1)` with
`underAlphaCrit p ≤ α` and any `rn ∈ rSetWeak p (bottomRemovalSeq p α)`, both giant vertex and edge
proportions converge uniformly to `0`. -/
theorem bottom_alpha_removal_giant_subcritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ} {rn : ℕ → ℕ → ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hrn : rn ∈ rSetWeak p (bottomRemovalSeq p α)) (hle : underAlphaCrit p ≤ α) :
    TendstoUnifDegRemoval d rn
        (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ)) 0 ∧
      TendstoUnifDegRemoval d rn
        (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ)) 0 := by
  have hr := isAlphaSeq_bottomRemovalSeq hc.p_zero hα
  have hnu := (underAlphaCrit_le_iff hc.p_zero hc.summable_mean hα).mp hle
  exact ⟨giant_vertices_after_removal_subcritical hc hcard heven hr hrn hnu,
    giant_edges_after_removal_subcritical hc hcard heven hr hrn hnu⟩

/-- **Corollary 1.14(2) for empirical quantiles $\underline{\boldsymbol{r}}^{(n)}(\alpha)$,
supercritical** (`α < underAlphaCrit p`). -/
theorem empirical_bottom_alpha_removal_giant_supercritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlt : α < underAlphaCrit p) :
    TendstoUnifDegRemoval d (fun n ↦ empiricalBottomRemovalSeq (d n) α)
        (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ))
        (giantVertexProp p (bottomRemovalSeq p α)) ∧
      0 < giantVertexProp p (bottomRemovalSeq p α) ∧
      TendstoUnifDegRemoval d (fun n ↦ empiricalBottomRemovalSeq (d n) α)
        (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ))
        (giantEdgeProp p (bottomRemovalSeq p α)) ∧
      0 < giantEdgeProp p (bottomRemovalSeq p α) :=
  bottom_alpha_removal_giant_supercritical hc hcard heven hα
    (empiricalBottomRemovalSeq_mem_rSetWeak hc hα) hlt

/-- **Corollary 1.14(2) for empirical quantiles $\underline{\boldsymbol{r}}^{(n)}(\alpha)$,
subcritical/critical** (`underAlphaCrit p ≤ α`). -/
theorem empirical_bottom_alpha_removal_giant_subcritical {V : ℕ → Type u} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {d : ∀ n, V n → ℕ} {p : PMF ℕ} {α : ℝ}
    (hc : DegreeConditions d p) (hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop)
    (heven : ∀ᶠ n in atTop, Even (degreeSequenceSum (d n))) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hle : underAlphaCrit p ≤ α) :
    TendstoUnifDegRemoval d (fun n ↦ empiricalBottomRemovalSeq (d n) α)
        (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ)) 0 ∧
      TendstoUnifDegRemoval d (fun n ↦ empiricalBottomRemovalSeq (d n) α)
        (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ)) 0 :=
  bottom_alpha_removal_giant_subcritical hc hcard heven hα
    (empiricalBottomRemovalSeq_mem_rSetWeak hc hα) hle

end Papers.arxiv_2303_16596

end
