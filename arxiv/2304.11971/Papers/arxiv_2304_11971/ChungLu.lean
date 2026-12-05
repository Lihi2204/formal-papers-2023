module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dániel Keliger, László Lovász, Tamás Móri, and Gergely Ódor,
"Switchover phenomenon for general graphs", arXiv:2304.11971v1
(https://arxiv.org/abs/2304.11971; Journal of Graph Theory, 2024-10-08,
DOI 10.1002/jgt.23184). Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.Combinatorics.ChungLu
public import Papers.arxiv_2304_11971.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Chung–Lu Random Graph Model and Edge Expansion of the Core

Formalization of the power-law Chung–Lu random graph model $\mathcal{CL}(\tau)$ with exponent
$\tau \in (2, 3)$ on the canonical carrier `ProbabilityTheory.chungLuMeasure` from
`PaperLib.Probability.Combinatorics.ChungLu`, the linear asymptotic for its total expected
degree $D = \sum_{k=1}^n d_k$, asymptotically almost sure edge expansion of the induced subgraph on
the highest-weight core $C = \{i : i \le c n\}$, and an asymptotically almost sure constant upper
bound on the average degrees $\overline{\deg}(V)$ and $\overline{\deg}(C^c)$, from Section 4 of
`swtichover_2023_april.tex`.

## Main declarations

- **Chung–Lu model**: `chungLuWeight`, `chungLuWeight_def`, `chungLuWeight_nonneg`,
  `chungLuWeight_pos`, `chungLuWeight_anti`, `chungLuTotalWeight`, `chungLuTotalWeight_def`,
  `chungLuTotalWeight_nonneg`, `chungLuTotalWeight_pos`, `coe_chungLuClampedProb_chungLuWeight`,
  `powerLawChungLuMeasure`, `chungLuCentral`, `chungLuCentral_def`, `mem_chungLuCentral`,
  `card_chungLuCentral`.
- **Total weight asymptotic**: `tendsto_chungLuTotalWeight_div`.
- **Core edge expansion**: `chungLuExpansionParam`, `chungLuExpansionParam_def`,
  `chungLu_hasEdgeExpansion_aas`.
- **Average-degree concentration**: `chungLu_avgDeg_le_aas`.

## Source correspondence

- `swtichover_2023_april.tex`:
  - Definition `\label{def:CL}`: `chungLuWeight`, `chungLuTotalWeight`,
    `coe_chungLuClampedProb_chungLuWeight`, `powerLawChungLuMeasure` (specializing
    `ProbabilityTheory.chungLuMeasure`), `chungLuCentral`, `card_chungLuCentral`.
  - Equation `\label{eq:constant_deg}`: `tendsto_chungLuTotalWeight_div`.
  - Lemma `\label{lem:CL}`: `chungLuExpansionParam`, `chungLu_hasEdgeExpansion_aas`.
  - Degree-bound helper for Corollary `\label{corollary:CL}`: `chungLu_avgDeg_le_aas`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11971

open SimpleGraph MeasureTheory ProbabilityTheory

/-! ### Chung–Lu random graph model -/

section ChungLuModel

/-- Expected-degree weight $d_i = (n / i)^{1 / (\tau - 1)}$ of vertex `i` (with 1-based index
`i.1 + 1`) in the Chung–Lu model $\mathcal{CL}(\tau)$. -/
noncomputable def chungLuWeight (n : ℕ) (τ : ℝ) (i : Fin n) : ℝ :=
  ((n : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ (1 / (τ - 1))

/-- Definitional expansion of `chungLuWeight`. -/
theorem chungLuWeight_def (n : ℕ) (τ : ℝ) (i : Fin n) :
    chungLuWeight n τ i = ((n : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ (1 / (τ - 1)) := by rfl

/-- Chung–Lu weights are always nonnegative. -/
theorem chungLuWeight_nonneg (n : ℕ) (τ : ℝ) (i : Fin n) : 0 ≤ chungLuWeight n τ i := by
  rw [chungLuWeight_def]
  exact Real.rpow_nonneg (by positivity) _

/-- Chung–Lu weights are strictly positive for every vertex `i : Fin n`. -/
theorem chungLuWeight_pos {n : ℕ} (τ : ℝ) (i : Fin n) : 0 < chungLuWeight n τ i := by
  rw [chungLuWeight_def]
  exact Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr (Fin.pos i)) (by positivity)) _

/-- For `τ > 1`, `chungLuWeight n τ` is antitone in the vertex index. -/
theorem chungLuWeight_anti {n : ℕ} {τ : ℝ} (hτ : 1 < τ) {i j : Fin n} (hij : i ≤ j) :
    chungLuWeight n τ j ≤ chungLuWeight n τ i := by
  rw [chungLuWeight_def, chungLuWeight_def]
  refine Real.rpow_le_rpow (by positivity) ?_ (div_nonneg zero_le_one (sub_pos.mpr hτ).le)
  have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hij 1
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hle

/-- Total weight $D = \sum_{k=1}^n d_k$ in the Chung–Lu model $\mathcal{CL}(\tau)$. -/
noncomputable def chungLuTotalWeight (n : ℕ) (τ : ℝ) : ℝ :=
  ∑ i : Fin n, chungLuWeight n τ i

/-- Definitional expansion of `chungLuTotalWeight`. -/
theorem chungLuTotalWeight_def (n : ℕ) (τ : ℝ) :
    chungLuTotalWeight n τ = ∑ i : Fin n, chungLuWeight n τ i := by rfl

/-- The total Chung–Lu weight is nonnegative. -/
theorem chungLuTotalWeight_nonneg (n : ℕ) (τ : ℝ) : 0 ≤ chungLuTotalWeight n τ := by
  rw [chungLuTotalWeight_def]
  exact Finset.sum_nonneg fun i _ ↦ chungLuWeight_nonneg n τ i

/-- The total Chung–Lu weight is strictly positive when `n > 0`. -/
theorem chungLuTotalWeight_pos {n : ℕ} (hn : 0 < n) (τ : ℝ) : 0 < chungLuTotalWeight n τ := by
  rw [chungLuTotalWeight_def]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun i _ ↦ chungLuWeight_pos τ i) Finset.univ_nonempty

/-- For the power-law weight sequence `chungLuWeight n τ`, the canonical clamped Chung–Lu edge
probability `ProbabilityTheory.chungLuClampedProb` coincides with
$p_{ij} = \min\{d_i d_j / D, 1\}$. -/
theorem coe_chungLuClampedProb_chungLuWeight (n : ℕ) (τ : ℝ) (i j : Fin n) :
    (chungLuClampedProb (chungLuWeight n τ) i j : ℝ) =
      min (chungLuWeight n τ i * chungLuWeight n τ j / chungLuTotalWeight n τ) 1 := by
  have hsum : ∑ k : Fin n, chungLuWeight n τ k ≠ 0 := by
    rw [← chungLuTotalWeight_def]
    exact (chungLuTotalWeight_pos (Fin.pos i) τ).ne'
  rw [coe_chungLuClampedProb, chungLuEdgeProb_eq_div_of_sum_ne_zero hsum,
    ← chungLuTotalWeight_def, min_comm]
  exact max_eq_right
    (le_min
      (div_nonneg
        (mul_nonneg (chungLuWeight_nonneg n τ i) (chungLuWeight_nonneg n τ j))
        (chungLuTotalWeight_nonneg n τ))
      zero_le_one)

/-- Power-law Chung–Lu random graph measure $\mathcal{CL}(\tau)$ on `SimpleGraph (Fin n)`,
specializing the canonical `ProbabilityTheory.chungLuMeasure` carrier to `chungLuWeight n τ`. -/
noncomputable abbrev powerLawChungLuMeasure (n : ℕ) (τ : ℝ) : Measure (SimpleGraph (Fin n)) :=
  ProbabilityTheory.chungLuMeasure (chungLuWeight n τ)

private noncomputable def edgeInd {n : ℕ} (e : EdgeIdx n) : SimpleGraph (Fin n) → ℝ :=
  ({H : SimpleGraph (Fin n) | H.Adj e.1.1 e.1.2}).indicator (1 : SimpleGraph (Fin n) → ℝ)

private lemma edgeInd_eq_ite {n : ℕ} (e : EdgeIdx n) (G : SimpleGraph (Fin n))
    [Decidable (G.Adj e.1.1 e.1.2)] :
    edgeInd e G = if G.Adj e.1.1 e.1.2 then (1 : ℝ) else 0 := by
  simp [edgeInd, Set.indicator_apply]

private lemma edgeInd_mem_Icc {n : ℕ} (e : EdgeIdx n) (G : SimpleGraph (Fin n)) :
    edgeInd e G ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [edgeInd_eq_ite]
  split_ifs <;> norm_num

private lemma measurableSet_simpleGraph {n : ℕ} (S : Set (SimpleGraph (Fin n))) :
    MeasurableSet S := by
  have hsingle : ∀ G₀ : SimpleGraph (Fin n), MeasurableSet ({G₀} : Set (SimpleGraph (Fin n))) := by
    intro G₀
    have heq : ({G₀} : Set (SimpleGraph (Fin n))) =
        ⋂ u : Fin n, ⋂ v : Fin n,
          (fun G : SimpleGraph (Fin n) ↦ G.Adj u v) ⁻¹' {G₀.Adj u v} := by
      ext G
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro rfl _ _; rfl
      · intro h; ext u v; exact Eq.to_iff (h u v)
    rw [heq]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    exact ((SimpleGraph.measurable_iff_adj.mp measurable_id) u v)
      (show MeasurableSet ({G₀.Adj u v} : Set Prop) from trivial)
  rw [← Set.biUnion_of_singleton S]
  exact (Set.toFinite S).measurableSet_biUnion fun G₀ _ ↦ hsingle G₀

private lemma integral_edgeInd_powerLawChungLuMeasure (n : ℕ) (τ : ℝ) (e : EdgeIdx n) :
    ∫ G, edgeInd e G ∂powerLawChungLuMeasure n τ =
      (chungLuClampedProb (chungLuWeight n τ) e.1.1 e.1.2 : ℝ) := by
  rw [edgeInd, integral_indicator_one (measurableSet_simpleGraph _)]
  exact chungLuMeasure_real_adj_clamped (chungLuWeight n τ) e.2.ne

/-- Central core $C = \{i : 1 \le i \le c n\}$ of vertices with largest expected degrees. -/
noncomputable def chungLuCentral (n : ℕ) (c : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ ((i.1 + 1 : ℕ) : ℝ) ≤ c * (n : ℝ)

/-- Definitional expansion of `chungLuCentral`. -/
theorem chungLuCentral_def (n : ℕ) (c : ℝ) :
    chungLuCentral n c =
      Finset.univ.filter fun i : Fin n ↦ ((i.1 + 1 : ℕ) : ℝ) ≤ c * (n : ℝ) := by rfl

/-- Membership characterization for `chungLuCentral`. -/
@[simp, grind =]
theorem mem_chungLuCentral (n : ℕ) (c : ℝ) (i : Fin n) :
    i ∈ chungLuCentral n c ↔ ((i.1 + 1 : ℕ) : ℝ) ≤ c * (n : ℝ) := by
  simp [chungLuCentral_def]

/-- For `0 ≤ c ≤ 1`, the central core has cardinality `⌊c * n⌋₊`. -/
theorem card_chungLuCentral {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (chungLuCentral n c).card = Nat.floor (c * (n : ℝ)) := by
  set r : ℕ := Nat.floor (c * (n : ℝ))
  have hrn : r ≤ n := by
    have hle : (r : ℝ) ≤ (n : ℝ) :=
      (Nat.floor_le (mul_nonneg hc0 (Nat.cast_nonneg n))).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    exact_mod_cast hle
  rw [← Finset.card_range r]
  refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro i hi
    rw [mem_chungLuCentral] at hi
    rw [Finset.mem_range]
    have hle : i.1 + 1 ≤ r := (Nat.le_floor_iff (mul_nonneg hc0 (Nat.cast_nonneg n))).mpr hi
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨⟨k, lt_of_lt_of_le hk hrn⟩, ?_, rfl⟩
    rw [mem_chungLuCentral]
    exact (Nat.le_floor_iff (mul_nonneg hc0 (Nat.cast_nonneg n))).mp hk

end ChungLuModel

/-! ### Linear asymptotic for the total expected degree -/

section TotalWeightAsymptotic

private lemma chungLuTotalWeight_div_eq {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    chungLuTotalWeight n τ / (n : ℝ) =
      (n : ℝ) ^ (-(1 - 1 / (τ - 1))) *
        ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ)) ^ (-(1 / (τ - 1))) := by
  set α : ℝ := 1 / (τ - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [chungLuTotalWeight_def]
  simp_rw [chungLuWeight_def]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((n : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ α)]
  have hterm : ∀ k ∈ Finset.range n,
      ((n : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ α = (n : ℝ) ^ α * (((k + 1 : ℕ) : ℝ)) ^ (-α) := by
    intro k _
    rw [Real.div_rpow hn_pos.le (by positivity), div_eq_mul_inv, Real.rpow_neg (by positivity)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_div_right_comm]
  congr 1
  rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hn_pos, Real.rpow_one]

/-- Equation `(eq:constant_deg)`: for $\tau \in (2, 3)$, the normalized total weight
$D / n = \frac{1}{n} \sum_{k=1}^n (n / k)^{1 / (\tau - 1)}$ converges to
$(\tau - 1) / (\tau - 2)$. -/
theorem tendsto_chungLuTotalWeight_div {τ : ℝ} (hτ : τ ∈ Set.Ioo (2 : ℝ) 3) :
    Filter.Tendsto (fun n : ℕ ↦ chungLuTotalWeight n τ / (n : ℝ))
      Filter.atTop (nhds ((τ - 1) / (τ - 2))) := by
  set α : ℝ := 1 / (τ - 1)
  have hτ1 : 1 < τ - 1 := by linarith [hτ.1]
  have hτ2 : 0 < τ - 2 := by linarith [hτ.1]
  have hα_pos : 0 < α := div_pos zero_lt_one (by linarith)
  have hα_lt : α < 1 := (div_lt_one (by linarith)).mpr hτ1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have hlim : (1 : ℝ) / (1 - α) = (τ - 1) / (τ - 2) := by
    dsimp only [α]
    field_simp [show τ - 1 ≠ 0 by linarith, show τ - 2 ≠ 0 by linarith]
    ring
  have hpow0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - α))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop h1α_pos).comp tendsto_natCast_atTop_atTop
  have hlo_lim : Filter.Tendsto (fun n : ℕ ↦ (1 - (n : ℝ) ^ (-(1 - α))) / (1 - α))
      Filter.atTop (nhds ((τ - 1) / (τ - 2))) := by
    rw [← hlim]
    simpa [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).div_const (1 - α)
  have hhi_lim : Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - α)) + (1 - (n : ℝ) ^ (-(1 - α))) / (1 - α))
      Filter.atTop (nhds ((τ - 1) / (τ - 2))) := by
    simpa [zero_add] using hpow0.add hlo_lim
  have hsqueeze : ∀ n : ℕ, 1 ≤ n →
      (1 - (n : ℝ) ^ (-(1 - α))) / (1 - α) ≤ chungLuTotalWeight n τ / (n : ℝ) ∧
      chungLuTotalWeight n τ / (n : ℝ) ≤
        (n : ℝ) ^ (-(1 - α)) + (1 - (n : ℝ) ^ (-(1 - α))) / (1 - α) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-α))
        (Set.Icc (1 : ℝ) (1 + ((n - 1 : ℕ) : ℝ))) := fun x hx _ _ hxy ↦
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx.1) hxy (by linarith)
    have h1n : (1 : ℝ) + ((n - 1 : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    have hint : ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-α) = ((n : ℝ) ^ (1 - α) - 1) / (1 - α) := by
      rw [integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring, Real.one_rpow]
    have hmul : (n : ℝ) ^ (-(1 - α)) * (((n : ℝ) ^ (1 - α) - 1) / (1 - α)) =
        (1 - (n : ℝ) ^ (-(1 - α))) / (1 - α) := by
      rw [mul_div_assoc', mul_sub, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [chungLuTotalWeight_div_eq hn τ]
    constructor
    · have hle_sum : ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-α) ≤
          ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ)) ^ (-α) := by
        have h1 := hanti.integral_le_sum
        rw [h1n] at h1
        refine h1.trans ?_
        calc
          ∑ i ∈ Finset.range (n - 1), (1 + (i : ℝ)) ^ (-α)
              = ∑ i ∈ Finset.range (n - 1), (((i + 1 : ℕ) : ℝ)) ^ (-α) :=
                Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_add, Nat.cast_one, add_comm]
          _ ≤ ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ)) ^ (-α) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n 1))
                  fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
      rw [← hmul, ← hint]
      exact mul_le_mul_of_nonneg_left hle_sum (Real.rpow_nonneg hn_pos.le _)
    · have hsum_le : ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ)) ^ (-α) ≤
          1 + ∫ x in (1 : ℝ)..(n : ℝ), x ^ (-α) := by
        have h1 := hanti.sum_le_integral
        rw [h1n] at h1
        have hsplit : ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ)) ^ (-α) =
            1 + ∑ i ∈ Finset.range (n - 1), (1 + ((i + 1 : ℕ) : ℝ)) ^ (-α) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
          rw [Finset.sum_range_succ']
          simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, zero_add, Nat.cast_one, Real.one_rpow]
          rw [add_comm]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by congr 1; push_cast; ring
        linarith
      have hmul' : (n : ℝ) ^ (-(1 - α)) * (1 + (((n : ℝ) ^ (1 - α) - 1) / (1 - α))) =
          (n : ℝ) ^ (-(1 - α)) + (1 - (n : ℝ) ^ (-(1 - α))) / (1 - α) := by
        rw [mul_add, mul_one, hmul]
      rw [← hmul', ← hint]
      exact mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hn_pos.le _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ (hsqueeze n hn).1)
    (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ (hsqueeze n hn).2)

end TotalWeightAsymptotic

/-! ### Edge expansion of the Chung–Lu core (Lemma 4.2) -/

section CoreEdgeExpansion

/-- Edge-expansion parameter $\frac{n}{4D} c^{-(3-\tau)/(\tau-1)}$ for the induced subgraph on
the Chung–Lu central core. -/
noncomputable def chungLuExpansionParam (n : ℕ) (τ c : ℝ) : ℝ :=
  (n : ℝ) / (4 * chungLuTotalWeight n τ) * c ^ (-((3 - τ) / (τ - 1)))

/-- Definitional expansion of `chungLuExpansionParam`. -/
theorem chungLuExpansionParam_def (n : ℕ) (τ c : ℝ) :
    chungLuExpansionParam n τ c =
      (n : ℝ) / (4 * chungLuTotalWeight n τ) * c ^ (-((3 - τ) / (τ - 1))) := by rfl

private noncomputable def cutEdgeIdx {n : ℕ} (A B : Finset (Fin n)) : Finset (EdgeIdx n) := by
  classical
  exact Finset.univ.filter fun e : EdgeIdx n ↦
    (e.1.1 ∈ A ∧ e.1.2 ∈ B) ∨ (e.1.1 ∈ B ∧ e.1.2 ∈ A)

private lemma card_cutEdgeIdx {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B) :
    (cutEdgeIdx A B).card = A.card * B.card := by
  classical
  rw [← Finset.card_product]
  refine (Finset.card_bij
    (fun (p : Fin n × Fin n) (hp : p ∈ A ×ˢ B) ↦
      edgeIdxOfNe (i := p.1) (j := p.2) (by
        rw [Finset.mem_product] at hp
        exact fun h ↦ Finset.disjoint_left.mp hdisj hp.1 (h ▸ hp.2)))
    ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_product] at hp
    have hne : p.1 ≠ p.2 := fun h ↦ Finset.disjoint_left.mp hdisj hp.1 (h ▸ hp.2)
    simp only [cutEdgeIdx, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [edgeIdxOfNe_of_lt hlt]; exact Or.inl hp
    · rw [edgeIdxOfNe_of_gt hgt]; exact Or.inr ⟨hp.2, hp.1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_product] at hp₁ hp₂
    have hne₁ : p₁.1 ≠ p₁.2 := fun h ↦ Finset.disjoint_left.mp hdisj hp₁.1 (h ▸ hp₁.2)
    have hne₂ : p₂.1 ≠ p₂.2 := fun h ↦ Finset.disjoint_left.mp hdisj hp₂.1 (h ▸ hp₂.2)
    rcases lt_or_gt_of_ne hne₁ with h₁ | h₁ <;> rcases lt_or_gt_of_ne hne₂ with h₂ | h₂
    · rw [edgeIdxOfNe_of_lt h₁, edgeIdxOfNe_of_lt h₂] at heq
      exact congrArg Subtype.val heq
    · rw [edgeIdxOfNe_of_lt h₁, edgeIdxOfNe_of_gt h₂] at heq
      have h1 : p₁.1 = p₂.2 := congrArg (fun e : EdgeIdx n ↦ e.1.1) heq
      exact False.elim (Finset.disjoint_left.mp hdisj hp₁.1 (h1 ▸ hp₂.2))
    · rw [edgeIdxOfNe_of_gt h₁, edgeIdxOfNe_of_lt h₂] at heq
      have h1 : p₁.2 = p₂.1 := congrArg (fun e : EdgeIdx n ↦ e.1.1) heq
      exact False.elim (Finset.disjoint_left.mp hdisj hp₂.1 (h1.symm ▸ hp₁.2))
    · rw [edgeIdxOfNe_of_gt h₁, edgeIdxOfNe_of_gt h₂] at heq
      have h1 : p₁.2 = p₂.2 := congrArg (fun e : EdgeIdx n ↦ e.1.1) heq
      have h2 : p₁.1 = p₂.1 := congrArg (fun e : EdgeIdx n ↦ e.1.2) heq
      exact Prod.ext h2 h1
  · intro e he
    simp only [cutEdgeIdx, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(e.1.1, e.1.2), Finset.mem_product.mpr ⟨h1, h2⟩, edgeIdxOfNe_of_lt e.2⟩
    · exact ⟨(e.1.2, e.1.1), Finset.mem_product.mpr ⟨h2, h1⟩, edgeIdxOfNe_of_gt e.2⟩

private lemma ncard_edgeBoundarySet_induce_eq_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n)) (X : Finset (C : Set (Fin n))) :
    (((G.induce (C : Set (Fin n))).edgeBoundarySet (X : Set (C : Set (Fin n)))).ncard : ℝ) =
      ∑ e ∈ cutEdgeIdx (X.map (Function.Embedding.subtype _))
          (C \ X.map (Function.Embedding.subtype _)),
        edgeInd e G := by
  classical
  set A : Finset (Fin n) := X.map (Function.Embedding.subtype _)
  set B : Finset (Fin n) := C \ A
  have hAC : A ⊆ C := fun v hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩; exact w.2
  have hncard :
      ((G.induce (C : Set (Fin n))).edgeBoundarySet (X : Set (C : Set (Fin n)))).ncard =
        ((cutEdgeIdx A B).filter fun e ↦ G.Adj e.1.1 e.1.2).card := by
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_congr
      (fun (e : EdgeIdx n) (he : e ∈ ((cutEdgeIdx A B).filter fun e ↦ G.Adj e.1.1 e.1.2 :
          Set (EdgeIdx n))) ↦
        have hmem : (e.1.1 ∈ A ∧ e.1.2 ∈ B) ∨ (e.1.1 ∈ B ∧ e.1.2 ∈ A) := by
          simpa [cutEdgeIdx] using (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1
        have h1C : e.1.1 ∈ C := by
          rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hAC h1
          · exact (Finset.mem_sdiff.mp h1).1
        have h2C : e.1.2 ∈ C := by
          rcases hmem with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact (Finset.mem_sdiff.mp h2).1
          · exact hAC h2
        (s(⟨e.1.1, h1C⟩, ⟨e.1.2, h2C⟩) : Sym2 (C : Set (Fin n))))
      ?_ ?_ ?_).symm
    · intro e he
      have hfilt := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      have hcut : (e.1.1 ∈ A ∧ e.1.2 ∈ B) ∨ (e.1.1 ∈ B ∧ e.1.2 ∈ A) := by
        simpa [cutEdgeIdx] using hfilt.1
      rw [SimpleGraph.mem_edgeBoundarySet_mk]
      refine ⟨hfilt.2, ?_⟩
      rcases hcut with ⟨h1A, h2B⟩ | ⟨h1B, h2A⟩
      · rcases Finset.mem_map.mp h1A with ⟨u, huX, hu⟩
        refine Or.inl ⟨?_, fun h2X ↦ ?_⟩
        · have heq : ∀ h : e.1.1 ∈ (C : Set (Fin n)), (⟨e.1.1, h⟩ : (C : Set (Fin n))) = u :=
            fun _ ↦ Subtype.ext (by simpa using hu.symm)
          rw [heq]; exact huX
        · exact (Finset.mem_sdiff.mp h2B).2 (Finset.mem_map.mpr ⟨⟨e.1.2, _⟩, h2X, rfl⟩)
      · rcases Finset.mem_map.mp h2A with ⟨v, hvX, hv⟩
        refine Or.inr ⟨?_, fun h1X ↦ ?_⟩
        · have heq : ∀ h : e.1.2 ∈ (C : Set (Fin n)), (⟨e.1.2, h⟩ : (C : Set (Fin n))) = v :=
            fun _ ↦ Subtype.ext (by simpa using hv.symm)
          rw [heq]; exact hvX
        · exact (Finset.mem_sdiff.mp h1B).2 (Finset.mem_map.mpr ⟨⟨e.1.1, _⟩, h1X, rfl⟩)
    · intro e₁ e₂ _ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
      · have hlt1 : e₁.1.1 < e₁.1.2 := e₁.2
        have hlt2 : e₂.1.1 < e₂.1.2 := e₂.2
        have h1' : e₁.1.1 = e₂.1.2 := congrArg Subtype.val h1
        have h2' : e₁.1.2 = e₂.1.1 := congrArg Subtype.val h2
        exact False.elim (lt_asymm hlt1 (h1' ▸ h2' ▸ hlt2))
    · intro e' he'
      refine Sym2.ind (fun u v huv ↦ ?_) e' he'
      rw [SimpleGraph.mem_edgeBoundarySet_mk] at huv
      have hadj : G.Adj u.1 v.1 := huv.1
      have hne : u.1 ≠ v.1 := hadj.ne
      have huAB : (u.1 ∈ A ∧ v.1 ∈ B) ∨ (v.1 ∈ A ∧ u.1 ∈ B) := by
        rcases huv.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · refine Or.inl ⟨Finset.mem_map.mpr ⟨u, hu, rfl⟩, Finset.mem_sdiff.mpr ⟨v.2, fun hvA ↦ ?_⟩⟩
          rcases Finset.mem_map.mp hvA with ⟨w, hw, hwv⟩
          exact hv (Subtype.ext hwv ▸ hw)
        · refine Or.inr ⟨Finset.mem_map.mpr ⟨v, hv, rfl⟩, Finset.mem_sdiff.mpr ⟨u.2, fun huA ↦ ?_⟩⟩
          rcases Finset.mem_map.mp huA with ⟨w, hw, hwu⟩
          exact hu (Subtype.ext hwu ▸ hw)
      refine ⟨edgeIdxOfNe hne, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, cutEdgeIdx, Finset.mem_univ, true_and]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [edgeIdxOfNe_of_lt hlt]
          refine ⟨?_, hadj⟩
          rcases huAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
        · rw [edgeIdxOfNe_of_gt hgt]
          refine ⟨?_, hadj.symm⟩
          rcases huAB with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h1, h2⟩
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [edgeIdxOfNe_of_lt hlt]
        · simp [edgeIdxOfNe_of_gt hgt, Sym2.eq_swap]
  rw [hncard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeInd_eq_ite]
  split_ifs <;> simp

private lemma geom_sum_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, q ^ k ≤ 2 * q := by
  have h1q_pos : 0 < 1 - q := by linarith
  have hshift : ∑ k ∈ Finset.Icc 1 m, q ^ k = q * ∑ j ∈ Finset.range m, q ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [pow_succ']
  rw [hshift, geom_sum_eq (by linarith)]
  have hnum : (q ^ m - 1) / (q - 1) = (1 - q ^ m) / (1 - q) := by
    field_simp [show q - 1 ≠ 0 by linarith, show 1 - q ≠ 0 by linarith]; ring
  rw [hnum]
  have hle1 : (1 - q ^ m) / (1 - q) ≤ 2 := by
    rw [div_le_iff₀ h1q_pos]
    have hpow : 0 ≤ q ^ m := pow_nonneg hq0 m
    linarith
  nlinarith

/-- Lemma 4.2 (`lem:CL`): if $G \sim \mathcal{CL}(\tau)$ with $\tau \in (2, 3)$ and
$n^{-1/2} \ll c_n \ll (\log n)^{-(\tau-1)/(3-\tau)}$, then the induced subgraph $G[C_n]$ on the
central core $C_n = \{i : i \le c_n n\}$ has edge expansion
$(\frac{n}{4D} c_n^{-(3-\tau)/(\tau-1)}, 0)$ asymptotically almost surely. -/
theorem chungLu_hasEdgeExpansion_aas {τ : ℝ} (hτ : τ ∈ Set.Ioo (2 : ℝ) 3)
    {c : ℕ → ℝ} (hc_mem : ∀ᶠ n in Filter.atTop, c n ∈ Set.Ioc (0 : ℝ) 1)
    (hc_lo : Filter.Tendsto (fun n : ℕ ↦ c n * Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop)
    (hc_hi : Filter.Tendsto (fun n : ℕ ↦ c n * (Real.log (n : ℝ)) ^ ((τ - 1) / (3 - τ)))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (powerLawChungLuMeasure n τ).real
        {G : SimpleGraph (Fin n) |
          HasEdgeExpansion (G.induce (chungLuCentral n (c n) : Set (Fin n)))
            (chungLuExpansionParam n τ (c n)) 0})
      Filter.atTop (nhds 1) := by
  classical
  set L : ℝ := (τ - 1) / (τ - 2)
  set p : ℝ := (3 - τ) / (τ - 1)
  have hτ1 : 1 < τ - 1 := by linarith [hτ.1]
  have hτ2 : 0 < τ - 2 := by linarith [hτ.1]
  have h3τ : 0 < 3 - τ := by linarith [hτ.2]
  have hL_gt1 : 1 < L := (one_lt_div hτ2).mpr (by linarith)
  have hp_pos : 0 < p := div_pos h3τ (by linarith)
  have hD_lim := tendsto_chungLuTotalWeight_div hτ
  have hD_ge : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) * (n : ℝ) ≤ chungLuTotalWeight n τ := by
    filter_upwards [hD_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < L)),
      Filter.eventually_ge_atTop 1] with n hn h1
    exact (le_div_iff₀ (Nat.cast_pos.mpr h1)).mp hn.le
  have hcn_large : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ c n * (n : ℝ) := by
    have hprod : Filter.Tendsto (fun n : ℕ ↦ (c n * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ))
        Filter.atTop Filter.atTop :=
      hc_lo.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hprod.eventually (Filter.eventually_ge_atTop (4 : ℝ))] with n hn
    have hsq : c n * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = c n * (n : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    linarith
  have hdr_le1 : ∀ᶠ n : ℕ in Filter.atTop,
      (((n : ℝ) / ((chungLuCentral n (c n)).card : ℝ)) ^ (2 / (τ - 1))) /
        chungLuTotalWeight n τ ≤ 1 := by
    filter_upwards [hc_mem, hD_ge, hcn_large,
      hc_lo.eventually (Filter.eventually_ge_atTop (3 : ℝ)),
      Filter.eventually_ge_atTop 1] with n hcm hDg hcn4 hcs3 h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h1
    have hr_ge : (1 / 2 : ℝ) * (c n * (n : ℝ)) ≤ ((chungLuCentral n (c n)).card : ℝ) := by
      rw [card_chungLuCentral hcm.1.le hcm.2]
      linarith [Nat.sub_one_lt_floor (c n * (n : ℝ))]
    have hr_pos : (0 : ℝ) < ((chungLuCentral n (c n)).card : ℝ) := by linarith
    have hratio : (n : ℝ) / ((chungLuCentral n (c n)).card : ℝ) ≤ 2 / c n := by
      rw [div_le_div_iff₀ hr_pos hcm.1]; nlinarith
    have h2c_ge1 : (1 : ℝ) ≤ 2 / c n := (one_le_div hcm.1).mpr (by linarith [hcm.2])
    have hexp_le2 : 2 / (τ - 1) ≤ (2 : ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hpow_le : ((n : ℝ) / ((chungLuCentral n (c n)).card : ℝ)) ^ (2 / (τ - 1)) ≤
        4 / (c n) ^ 2 := by
      calc
        ((n : ℝ) / ((chungLuCentral n (c n)).card : ℝ)) ^ (2 / (τ - 1))
            ≤ (2 / c n) ^ (2 / (τ - 1)) :=
              Real.rpow_le_rpow (by positivity) hratio (by positivity)
        _ ≤ (2 / c n) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2c_ge1 hexp_le2
        _ = 4 / (c n) ^ 2 := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
              norm_num
    rw [div_le_one (by linarith : 0 < chungLuTotalWeight n τ)]
    have hsq_ge : (9 : ℝ) ≤ (c n) ^ 2 * (n : ℝ) := by
      have h := mul_self_le_mul_self (by norm_num) hcs3
      have heq : (c n * Real.sqrt (n : ℝ)) * (c n * Real.sqrt (n : ℝ)) = (c n) ^ 2 * (n : ℝ) := by
        ring_nf; rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith
    have h4c : 4 / (c n) ^ 2 ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hcm.1)]; nlinarith
    linarith
  have hη_log : ∀ᶠ n : ℕ in Filter.atTop,
      2 * Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * chungLuExpansionParam n τ (c n) := by
    have hinv_u : Filter.Tendsto
        (fun n : ℕ ↦ (c n) ^ (-p) / Real.log (n : ℝ)) Filter.atTop Filter.atTop := by
      have hup_tend : Filter.Tendsto
          (fun n : ℕ ↦ (c n * (Real.log (n : ℝ)) ^ ((τ - 1) / (3 - τ))) ^ p)
          Filter.atTop (nhds 0) := by
        simpa [Real.zero_rpow hp_pos.ne'] using hc_hi.rpow_const (Or.inr hp_pos.le)
      have hup_pos : ∀ᶠ n : ℕ in Filter.atTop,
          0 < (c n * (Real.log (n : ℝ)) ^ ((τ - 1) / (3 - τ))) ^ p := by
        filter_upwards [hc_mem, Filter.eventually_ge_atTop 2] with n hcm h2
        have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
        exact Real.rpow_pos_of_pos (mul_pos hcm.1 (Real.rpow_pos_of_pos hlog _)) _
      have hinv : Filter.Tendsto
          (fun n : ℕ ↦ ((c n * (Real.log (n : ℝ)) ^ ((τ - 1) / (3 - τ))) ^ p)⁻¹)
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.inv_tendsto_nhdsGT_zero
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hup_tend hup_pos)
      refine hinv.congr' ?_
      filter_upwards [hc_mem, Filter.eventually_ge_atTop 2] with n hcm h2
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
      have hexp1 : (τ - 1) / (3 - τ) * p = 1 := by
        dsimp only [p]; field_simp [h3τ.ne', show τ - 1 ≠ 0 by linarith]
      rw [Real.mul_rpow hcm.1.le (Real.rpow_nonneg hlog.le _), ← Real.rpow_mul hlog.le,
        hexp1, Real.rpow_one, mul_inv, Real.rpow_neg hcm.1.le, div_eq_mul_inv]
    have hcoeff : Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) / (16 * chungLuTotalWeight n τ))
        Filter.atTop (nhds (1 / (16 * L))) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (16 * (chungLuTotalWeight n τ / (n : ℝ)))⁻¹)
          Filter.atTop (nhds ((16 * L)⁻¹)) := (hD_lim.const_mul 16).inv₀ (by positivity)
      rw [one_div]
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n h1n
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp h1n)
      field_simp [hn0]
    have hprod : Filter.Tendsto
        (fun n : ℕ ↦ ((n : ℝ) / (16 * chungLuTotalWeight n τ)) *
          ((c n) ^ (-p) / Real.log (n : ℝ)))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.pos_mul_atTop (by positivity) hcoeff hinv_u
    filter_upwards [hprod.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
      Filter.eventually_ge_atTop 2] with n hn h2
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast h2)
    have hmul : 2 * Real.log (n : ℝ) ≤
        ((n : ℝ) / (16 * chungLuTotalWeight n τ)) * (c n) ^ (-p) := by
      have h := mul_le_mul_of_nonneg_right hn hlog.le
      rwa [mul_div_assoc', div_mul_cancel₀ _ hlog.ne'] at h
    rw [chungLuExpansionParam_def]
    linarith [show (1 / 4 : ℝ) * ((n : ℝ) / (4 * chungLuTotalWeight n τ) * (c n) ^ (-p)) =
      ((n : ℝ) / (16 * chungLuTotalWeight n τ)) * (c n) ^ (-p) by ring]
  have hlim_lo : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 / (n : ℝ)) Filter.atTop (nhds 1) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hc_mem, hcn_large, hdr_le1, hη_log, Filter.eventually_ge_atTop 2] with
    n hcm hcn4 hdr hη h2
  set C : Finset (Fin n) := chungLuCentral n (c n)
  set r : ℕ := C.card
  set a : ℝ := chungLuExpansionParam n τ (c n)
  set η : ℝ := (1 / 4 : ℝ) * a
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < chungLuTotalWeight n τ := chungLuTotalWeight_pos (by omega) τ
  have ha_pos : 0 < a := by
    rw [show a = (n : ℝ) / (4 * chungLuTotalWeight n τ) * (c n) ^ (-p) from
      chungLuExpansionParam_def n τ (c n)]
    exact mul_pos (div_pos hn_pos (by positivity)) (Real.rpow_pos_of_pos hcm.1 _)
  have hr_eq : r = Nat.floor (c n * (n : ℝ)) := card_chungLuCentral hcm.1.le hcm.2
  have hr_le_cn : (r : ℝ) ≤ c n * (n : ℝ) := by
    rw [hr_eq]; exact Nat.floor_le (mul_nonneg hcm.1.le hn_pos.le)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    rw [hr_eq]; linarith [Nat.sub_one_lt_floor (c n * (n : ℝ))]
  have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by nlinarith [hcm.2]
  have hcardC : Fintype.card (C : Set (Fin n)) = r := Fintype.card_coe C
  set good : Set (SimpleGraph (Fin n)) :=
    {G | HasEdgeExpansion (G.induce (C : Set (Fin n))) a 0}
  have hcompl :
      (powerLawChungLuMeasure n τ).real good = 1 - (powerLawChungLuMeasure n τ).real goodᶜ := by
    linarith [probReal_compl_eq_one_sub (μ := powerLawChungLuMeasure n τ)
      (measurableSet_simpleGraph good)]
  rw [hcompl]
  have hbad_le : (powerLawChungLuMeasure n τ).real goodᶜ ≤ 2 / (n : ℝ) := by
    let badX : Finset (C : Set (Fin n)) → Set (SimpleGraph (Fin n)) :=
      fun X ↦ {G | (((G.induce (C : Set (Fin n))).edgeBoundarySet
        (X : Set (C : Set (Fin n)))).ncard : ℝ) ≤ a * (X.card : ℝ)}
    have hsub : goodᶜ ⊆ ⋃ k ∈ Finset.Icc 1 (r / 2),
        ⋃ X ∈ (Finset.univ : Finset (C : Set (Fin n))).powersetCard k, badX X := by
      intro G hG
      simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, hasEdgeExpansion_iff,
        not_and, not_forall, not_le] at hG
      obtain ⟨X, hX0, hXhalf, hlt⟩ := hG ha_pos le_rfl (by norm_num)
      rw [hcardC, zero_mul] at hX0
      rw [hcardC] at hXhalf
      have hk1 : 1 ≤ X.card := by
        have : (0 : ℕ) < X.card := by exact_mod_cast hX0
        omega
      have hk2 : X.card ≤ r / 2 := by
        have hnat : 2 * X.card ≤ r := by
          exact_mod_cast (show (2 * X.card : ℝ) ≤ (r : ℝ) by linarith)
        omega
      exact Set.mem_iUnion₂.mpr ⟨X.card, Finset.mem_Icc.mpr ⟨hk1, hk2⟩,
        Set.mem_iUnion₂.mpr ⟨X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hlt.le⟩⟩
    have hboundX : ∀ k ∈ Finset.Icc 1 (r / 2),
        ∀ X ∈ (Finset.univ : Finset (C : Set (Fin n))).powersetCard k,
          (powerLawChungLuMeasure n τ).real (badX X) ≤ Real.exp (-η * (k : ℝ)) := by
      intro k hk X hX
      have hXk : X.card = k := (Finset.mem_powersetCard.mp hX).2
      have hk_le_half : (k : ℝ) ≤ (r : ℝ) / 2 := by
        have h1 : 2 * k ≤ r := by have := (Finset.mem_Icc.mp hk).2; omega
        have h2 : (2 * k : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
        linarith
      set A : Finset (Fin n) := X.map (Function.Embedding.subtype _)
      set B : Finset (Fin n) := C \ A
      set S : Finset (EdgeIdx n) := cutEdgeIdx A B
      have hAC : A ⊆ C := fun v hv ↦ by
        rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩; exact w.2
      have hcardS : S.card = k * (r - k) := by
        rw [card_cutEdgeIdx Finset.disjoint_sdiff, Finset.card_sdiff_of_subset hAC,
          Finset.card_map, hXk]
      set μX : ℝ := ∑ e ∈ S, ∫ G, edgeInd e G ∂powerLawChungLuMeasure n τ
      have hμX_ge : 2 * a * (k : ℝ) ≤ μX := by
        have hterm : ∀ e ∈ S,
            (((n : ℝ) / (r : ℝ)) ^ (2 / (τ - 1))) / chungLuTotalWeight n τ ≤
              ∫ G, edgeInd e G ∂powerLawChungLuMeasure n τ := by
          intro e he
          rw [integral_edgeInd_powerLawChungLuMeasure, coe_chungLuClampedProb_chungLuWeight]
          simp only [S, cutEdgeIdx, Finset.mem_filter, Finset.mem_univ, true_and] at he
          have h1C : e.1.1 ∈ C := by
            rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hAC h1
            · exact (Finset.mem_sdiff.mp h1).1
          have h2C : e.1.2 ∈ C := by
            rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact (Finset.mem_sdiff.mp h2).1
            · exact hAC h2
          have hur : ((e.1.1.1 + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
            rw [hr_eq]
            have huC := (mem_chungLuCentral n (c n) e.1.1).mp h1C
            exact_mod_cast (Nat.le_floor_iff (mul_nonneg hcm.1.le hn_pos.le)).mpr huC
          have hvr : ((e.1.2.1 + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by
            rw [hr_eq]
            have hvC := (mem_chungLuCentral n (c n) e.1.2).mp h2C
            exact_mod_cast (Nat.le_floor_iff (mul_nonneg hcm.1.le hn_pos.le)).mpr hvC
          have hdu : ((n : ℝ) / (r : ℝ)) ^ (1 / (τ - 1)) ≤ chungLuWeight n τ e.1.1 := by
            rw [chungLuWeight_def]
            exact Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_left hn_pos.le (by positivity) hur) (by positivity)
          have hdv : ((n : ℝ) / (r : ℝ)) ^ (1 / (τ - 1)) ≤ chungLuWeight n τ e.1.2 := by
            rw [chungLuWeight_def]
            exact Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_left hn_pos.le (by positivity) hvr) (by positivity)
          have hprod : ((n : ℝ) / (r : ℝ)) ^ (2 / (τ - 1)) ≤
              chungLuWeight n τ e.1.1 * chungLuWeight n τ e.1.2 := by
            calc
              ((n : ℝ) / (r : ℝ)) ^ (2 / (τ - 1))
                  = ((n : ℝ) / (r : ℝ)) ^ (1 / (τ - 1)) * ((n : ℝ) / (r : ℝ)) ^ (1 / (τ - 1)) := by
                    rw [← Real.rpow_add (div_pos hn_pos hr_pos)]; congr 1; ring
              _ ≤ chungLuWeight n τ e.1.1 * chungLuWeight n τ e.1.2 :=
                    mul_le_mul hdu hdv (by positivity) (chungLuWeight_nonneg n τ e.1.1)
          exact le_min (div_le_div_of_nonneg_right hprod hD_pos.le) hdr
        have hsum_ge : (S.card : ℝ) *
            ((((n : ℝ) / (r : ℝ)) ^ (2 / (τ - 1))) / chungLuTotalWeight n τ) ≤ μX := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
        have hmagic : (n : ℝ) * (c n) ^ (-p) ≤
            (r : ℝ) * ((n : ℝ) / (r : ℝ)) ^ (2 / (τ - 1)) := by
          have hrn_le : (r : ℝ) / (n : ℝ) ≤ c n := (div_le_iff₀ hn_pos).mpr hr_le_cn
          have hrn_pos : 0 < (r : ℝ) / (n : ℝ) := div_pos hr_pos hn_pos
          have hpow_ge : (c n) ^ (-p) ≤ ((r : ℝ) / (n : ℝ)) ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos hrn_pos hrn_le (by linarith)
          have hexp : 1 + -(2 / (τ - 1)) = -p := by
            dsimp only [p]; field_simp [show τ - 1 ≠ 0 by linarith]; ring
          have hident : (n : ℝ) * ((r : ℝ) / (n : ℝ)) ^ (-p) =
              (r : ℝ) * ((n : ℝ) / (r : ℝ)) ^ (2 / (τ - 1)) := by
            calc
              (n : ℝ) * ((r : ℝ) / (n : ℝ)) ^ (-p)
                  = (n : ℝ) * (((r : ℝ) / (n : ℝ)) *
                      ((r : ℝ) / (n : ℝ)) ^ (-(2 / (τ - 1)))) := by
                    rw [← Real.rpow_one_add' hrn_pos.le
                      (by linarith : 1 + -(2 / (τ - 1)) ≠ 0), hexp]
              _ = (r : ℝ) * ((r : ℝ) / (n : ℝ)) ^ (-(2 / (τ - 1))) := by
                    rw [← mul_assoc, mul_div_cancel₀ _ hn_pos.ne']
              _ = (r : ℝ) * ((n : ℝ) / (r : ℝ)) ^ (2 / (τ - 1)) := by
                    rw [Real.rpow_neg hrn_pos.le, ← Real.inv_rpow hrn_pos.le, inv_div]
          linarith [mul_le_mul_of_nonneg_left hpow_ge hn_pos.le]
        have hScard_ge : (k : ℝ) * ((r : ℝ) / 2) ≤ (S.card : ℝ) := by
          rw [hcardS, Nat.cast_mul, Nat.cast_sub (by have := (Finset.mem_Icc.mp hk).2; omega)]
          nlinarith
        calc
          2 * a * (k : ℝ)
              = (k : ℝ) / (2 * chungLuTotalWeight n τ) * ((n : ℝ) * (c n) ^ (-p)) := by
                rw [show a = (n : ℝ) / (4 * chungLuTotalWeight n τ) * (c n) ^ (-p) from
                  chungLuExpansionParam_def n τ (c n)]
                ring
          _ ≤ (k : ℝ) / (2 * chungLuTotalWeight n τ) *
                ((r : ℝ) * ((n : ℝ) / (r : ℝ)) ^ (2 / (τ - 1))) :=
                mul_le_mul_of_nonneg_left hmagic (by positivity)
          _ = ((k : ℝ) * ((r : ℝ) / 2)) *
                ((((n : ℝ) / (r : ℝ)) ^ (2 / (τ - 1))) / chungLuTotalWeight n τ) := by ring
          _ ≤ (S.card : ℝ) * ((((n : ℝ) / (r : ℝ)) ^ (2 / (τ - 1))) / chungLuTotalWeight n τ) :=
                mul_le_mul_of_nonneg_right hScard_ge (by positivity)
          _ ≤ μX := hsum_ge
      have hchernoff :=
        (iIndepFun_edgeIndicator_chungLuMeasure (chungLuWeight n τ))
          |>.measureReal_sum_le_one_sub_mul_le_exp
          (s := S) (δ := 1 / 2)
          (fun _ _ ↦ Measurable.aemeasurable fun _ _ ↦ measurableSet_simpleGraph _)
          (fun e _ ↦ Filter.Eventually.of_forall fun G ↦ edgeInd_mem_Icc e G)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hsubX : badX X ⊆ {G | ∑ e ∈ S, edgeInd e G ≤ (1 - 1 / 2) * μX} := by
        intro G hG
        simp only [badX, Set.mem_ofPred_eq] at hG ⊢
        rw [ncard_edgeBoundarySet_induce_eq_sum G C X, hXk] at hG
        linarith
      calc
        (powerLawChungLuMeasure n τ).real (badX X)
            ≤ (powerLawChungLuMeasure n τ).real
                {G | ∑ e ∈ S, edgeInd e G ≤ (1 - 1 / 2) * μX} :=
              measureReal_mono hsubX (measure_ne_top _ _)
        _ ≤ Real.exp (-μX * (1 / 2 : ℝ) ^ 2 / 2) := hchernoff
        _ ≤ Real.exp (-η * (k : ℝ)) := Real.exp_le_exp.mpr (by dsimp only [η]; linarith)
    have hq_le : (r : ℝ) * Real.exp (-η) ≤ (n : ℝ)⁻¹ := by
      have hexp : Real.exp (-η) ≤ ((n : ℝ) * (n : ℝ))⁻¹ := by
        have h1 : Real.exp (-η) ≤ Real.exp (-(2 * Real.log (n : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2' : Real.exp (-(2 * Real.log (n : ℝ))) = ((n : ℝ) * (n : ℝ))⁻¹ := by
          rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hn_pos]
        exact h1.trans_eq h2'
      calc
        (r : ℝ) * Real.exp (-η) ≤ (n : ℝ) * ((n : ℝ) * (n : ℝ))⁻¹ :=
          mul_le_mul hr_le_n hexp (Real.exp_pos _).le hn_pos.le
        _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
    calc
      (powerLawChungLuMeasure n τ).real goodᶜ
          ≤ (powerLawChungLuMeasure n τ).real (⋃ k ∈ Finset.Icc 1 (r / 2),
              ⋃ X ∈ (Finset.univ : Finset (C : Set (Fin n))).powersetCard k, badX X) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ k ∈ Finset.Icc 1 (r / 2), (powerLawChungLuMeasure n τ).real
            (⋃ X ∈ (Finset.univ : Finset (C : Set (Fin n))).powersetCard k, badX X) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (r / 2),
            ∑ X ∈ (Finset.univ : Finset (C : Set (Fin n))).powersetCard k,
              (powerLawChungLuMeasure n τ).real (badX X) :=
            Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (r / 2),
            ∑ _X ∈ (Finset.univ : Finset (C : Set (Fin n))).powersetCard k,
              Real.exp (-η * (k : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun X hX ↦ hboundX k hk X hX
      _ = ∑ k ∈ Finset.Icc 1 (r / 2), ((r.choose k : ℕ) : ℝ) * Real.exp (-η * (k : ℝ)) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, hcardC,
                nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 (r / 2), ((n : ℝ)⁻¹) ^ k :=
            Finset.sum_le_sum fun k _ ↦ by
              have hch : ((r.choose k : ℕ) : ℝ) ≤ (r : ℝ) ^ k := by
                exact_mod_cast Nat.choose_le_pow r k
              calc
                ((r.choose k : ℕ) : ℝ) * Real.exp (-η * (k : ℝ))
                    ≤ (r : ℝ) ^ k * (Real.exp (-η)) ^ k := by
                      rw [← Real.exp_nat_mul, mul_comm (k : ℝ) (-η)]
                      exact mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le
                _ = ((r : ℝ) * Real.exp (-η)) ^ k := (mul_pow _ _ _).symm
                _ ≤ ((n : ℝ)⁻¹) ^ k :=
                      pow_le_pow_left₀ (mul_nonneg hr_pos.le (Real.exp_pos _).le) hq_le k
      _ ≤ 2 * (n : ℝ)⁻¹ :=
            geom_sum_Icc_le (by positivity)
              ((inv_le_comm₀ hn_pos (by norm_num)).mpr (by norm_num; exact_mod_cast h2)) (r / 2)
      _ = 2 / (n : ℝ) := by rw [div_eq_mul_inv]
  linarith

end CoreEdgeExpansion

/-! ### Average-degree concentration helper for Corollary 4.3 -/

section AverageDegreeConcentration

private lemma ncard_edgeSet_eq_sum_indicator {n : ℕ} (G : SimpleGraph (Fin n)) :
    (G.edgeSet.ncard : ℝ) = ∑ e : EdgeIdx n, edgeInd e G := by
  classical
  have hncard : G.edgeSet.ncard =
      (Finset.univ.filter fun e : EdgeIdx n ↦ G.Adj e.1.1 e.1.2).card := by
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_congr (fun (e : EdgeIdx n) _ ↦ s(e.1.1, e.1.2))
      (fun e he ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at he
        exact G.mem_edgeSet.mpr he.2)
      (fun e₁ e₂ _ _ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext (Prod.ext h1 h2)
        · exact False.elim (lt_asymm e₁.2 (h1 ▸ h2 ▸ e₂.2)))
      ?_).symm
    intro e he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    rw [SimpleGraph.mem_edgeSet] at huv
    refine ⟨edgeIdxOfNe huv.ne, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_gt_of_ne huv.ne with hlt | hgt
      · rw [edgeIdxOfNe_of_lt hlt]; exact huv
      · rw [edgeIdxOfNe_of_gt hgt]; exact huv.symm
    · rcases lt_or_gt_of_ne huv.ne with hlt | hgt
      · simp [edgeIdxOfNe_of_lt hlt]
      · simp [edgeIdxOfNe_of_gt hgt, Sym2.eq_swap]
  rw [hncard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [edgeInd_eq_ite]
  split_ifs <;> simp

private lemma sum_chungLuClampedProb_le_half_totalWeight (n : ℕ) (τ : ℝ) :
    (∑ e : EdgeIdx n, (chungLuClampedProb (chungLuWeight n τ) e.1.1 e.1.2 : ℝ)) ≤
      chungLuTotalWeight n τ / 2 := by
  classical
  by_cases hn : n = 0
  · subst hn; simp [chungLuTotalWeight_def]
  have hD_pos : 0 < chungLuTotalWeight n τ := chungLuTotalWeight_pos (Nat.pos_of_ne_zero hn) τ
  let w : Fin n → Fin n → ℝ :=
    fun i j ↦ chungLuWeight n τ i * chungLuWeight n τ j / chungLuTotalWeight n τ
  have hle : ∑ e : EdgeIdx n, (chungLuClampedProb (chungLuWeight n τ) e.1.1 e.1.2 : ℝ) ≤
      ∑ e : EdgeIdx n, w e.1.1 e.1.2 := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [coe_chungLuClampedProb_chungLuWeight]
    exact min_le_left _ _
  let ltSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let gtSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hlt_eq : ∑ e : EdgeIdx n, w e.1.1 e.1.2 = ∑ p ∈ ltSet, w p.1 p.2 := by
    refine Finset.sum_bij (fun (e : EdgeIdx n) _ ↦ e.1) ?_ ?_ ?_ ?_
    · intro e _; simp [ltSet, e.2]
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro p hp
      simp only [ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hgt_eq : ∑ p ∈ gtSet, w p.1 p.2 = ∑ p ∈ ltSet, w p.1 p.2 := by
    refine Finset.sum_bij (fun (p : Fin n × Fin n) _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(p.2, p.1), hp, rfl⟩
    · intro p _; simp only [w, mul_comm]
  have hdisj : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have htot : 2 * ∑ e : EdgeIdx n, w e.1.1 e.1.2 ≤ chungLuTotalWeight n τ := by
    calc
      2 * ∑ e : EdgeIdx n, w e.1.1 e.1.2
          = ∑ p ∈ ltSet, w p.1 p.2 + ∑ p ∈ gtSet, w p.1 p.2 := by rw [hlt_eq, hgt_eq]; ring
      _ = ∑ p ∈ ltSet ∪ gtSet, w p.1 p.2 := (Finset.sum_union hdisj).symm
      _ ≤ ∑ p : Fin n × Fin n, w p.1 p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ by
              exact div_nonneg
                (mul_nonneg (chungLuWeight_nonneg n τ p.1) (chungLuWeight_nonneg n τ p.2))
                hD_pos.le
      _ = (∑ i : Fin n, chungLuWeight n τ i) * (∑ j : Fin n, chungLuWeight n τ j) /
            chungLuTotalWeight n τ := by
            rw [Fintype.sum_prod_type]
            simp only [w, ← Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = chungLuTotalWeight n τ := by
            rw [← chungLuTotalWeight_def, mul_div_cancel_right₀ _ hD_pos.ne']
  linarith

/-- Degree-bound concentration helper for Corollary 4.3 (`corollary:CL`): for $\tau \in (2, 3)$
and $0 \le c_n \to 0$, there exists a constant $B > 0$ such that both $\overline{\deg}(V) \le B$
and $\overline{\deg}(C_n^c) \le B$ hold asymptotically almost surely under $\mathcal{CL}(\tau)$. -/
theorem chungLu_avgDeg_le_aas {τ : ℝ} (hτ : τ ∈ Set.Ioo (2 : ℝ) 3)
    {c : ℕ → ℝ} (hc_nonneg : ∀ᶠ n in Filter.atTop, 0 ≤ c n)
    (hc_zero : Filter.Tendsto c Filter.atTop (nhds 0)) :
    ∃ B : ℝ, 0 < B ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (powerLawChungLuMeasure n τ).real
          {G : SimpleGraph (Fin n) |
            avgDeg G Finset.univ ≤ B ∧ avgDeg G (chungLuCentral n (c n))ᶜ ≤ B})
        Filter.atTop (nhds 1) := by
  classical
  set L : ℝ := (τ - 1) / (τ - 2)
  have hL_pos : 0 < L := div_pos (by linarith [hτ.1]) (by linarith [hτ.1])
  refine ⟨3 * L, by positivity, ?_⟩
  have hD_lim := tendsto_chungLuTotalWeight_div hτ
  have hD_atTop : Filter.Tendsto (fun n : ℕ ↦ chungLuTotalWeight n τ)
      Filter.atTop Filter.atTop := by
    refine (Filter.Tendsto.pos_mul_atTop hL_pos hD_lim tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n h1
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp h1))
  have hexp_lim : Filter.Tendsto
      (fun n : ℕ ↦ (1 : ℝ) - Real.exp (-(3 / 16 : ℝ) * chungLuTotalWeight n τ))
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(3 / 16 : ℝ) * chungLuTotalWeight n τ))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : -(3 / 16 : ℝ) < 0) hD_atTop)
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_lim tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hc_nonneg, hc_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)),
    hD_lim.eventually (Iio_mem_nhds (by linarith : L < (6 / 5 : ℝ) * L)),
    Filter.eventually_ge_atTop 1] with n hc0 hc15 hDhi h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h1
  have hD_pos : 0 < chungLuTotalWeight n τ := chungLuTotalWeight_pos h1 τ
  set good : Set (SimpleGraph (Fin n)) :=
    {G | avgDeg G Finset.univ ≤ 3 * L ∧ avgDeg G (chungLuCentral n (c n))ᶜ ≤ 3 * L}
  set edgeOk : Set (SimpleGraph (Fin n)) :=
    {G | (G.edgeSet.ncard : ℝ) < chungLuTotalWeight n τ}
  have hsub : edgeOk ⊆ good := by
    intro G hG
    simp only [edgeOk, Set.mem_ofPred_eq] at hG
    have hsum_all : ∑ v : Fin n, ((G.neighborSet v).ncard : ℝ) = 2 * (G.edgeSet.ncard : ℝ) := by
      have h1 := two_mul_ncard_edgeSet_eq_interedgesCount G
      rw [interedgesCount_univ_right G Finset.univ] at h1
      exact_mod_cast h1.symm
    have hD_le : chungLuTotalWeight n τ ≤ (6 / 5 : ℝ) * L * (n : ℝ) :=
      (div_le_iff₀ hn_pos).mp hDhi.le
    have havg_univ : avgDeg G Finset.univ ≤ 3 * L := by
      rw [avgDeg_def, Finset.card_univ, Fintype.card_fin, hsum_all, div_le_iff₀ hn_pos]
      nlinarith
    have havg_compl : avgDeg G (chungLuCentral n (c n))ᶜ ≤ 3 * L := by
      have hC_card : ((chungLuCentral n (c n)).card : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := by
        rw [card_chungLuCentral hc0 (by linarith)]
        have hfl : ((Nat.floor (c n * (n : ℝ)) : ℕ) : ℝ) ≤ c n * (n : ℝ) :=
          Nat.floor_le (mul_nonneg hc0 hn_pos.le)
        nlinarith
      have hCc_card : (4 / 5 : ℝ) * (n : ℝ) ≤ (((chungLuCentral n (c n))ᶜ).card : ℝ) := by
        have hadd : (chungLuCentral n (c n)).card + ((chungLuCentral n (c n))ᶜ).card = n := by
          simp
        have hadd' : ((chungLuCentral n (c n)).card : ℝ) +
            (((chungLuCentral n (c n))ᶜ).card : ℝ) = (n : ℝ) := by exact_mod_cast hadd
        linarith
      rw [avgDeg_def, div_le_iff₀ (by linarith : 0 < (((chungLuCentral n (c n))ᶜ).card : ℝ))]
      have hsum_le : ∑ v ∈ (chungLuCentral n (c n))ᶜ, ((G.neighborSet v).ncard : ℝ) ≤
          2 * (G.edgeSet.ncard : ℝ) := by
        rw [← hsum_all]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Nat.cast_nonneg _
      nlinarith
    exact ⟨havg_univ, havg_compl⟩
  have hedge_tail : (powerLawChungLuMeasure n τ).real edgeOkᶜ ≤
      Real.exp (-(3 / 16 : ℝ) * chungLuTotalWeight n τ) := by
    set μE : ℝ := ∑ e : EdgeIdx n, ∫ G, edgeInd e G ∂powerLawChungLuMeasure n τ
    have hμE_nonneg : 0 ≤ μE := Finset.sum_nonneg fun e _ ↦ by
      rw [integral_edgeInd_powerLawChungLuMeasure]; exact unitInterval.nonneg _
    have hμE_le : μE ≤ chungLuTotalWeight n τ / 2 := by
      simpa only [μE, integral_edgeInd_powerLawChungLuMeasure] using
        sum_chungLuClampedProb_le_half_totalWeight n τ
    have hset_eq : edgeOkᶜ = {G | chungLuTotalWeight n τ ≤ ∑ e : EdgeIdx n, edgeInd e G} := by
      ext G; simp [edgeOk, ncard_edgeSet_eq_sum_indicator]
    rw [hset_eq]
    rcases hμE_nonneg.eq_or_lt with hμE0 | hμE_pos
    · have hae : ∀ᵐ G ∂powerLawChungLuMeasure n τ, ∑ e : EdgeIdx n, edgeInd e G = 0 := by
        have hall : ∀ e : EdgeIdx n, ∀ᵐ G ∂powerLawChungLuMeasure n τ, edgeInd e G = 0 := by
          intro e
          have hprob0 :
              (powerLawChungLuMeasure n τ).real {G : SimpleGraph (Fin n) | G.Adj e.1.1 e.1.2} =
                0 := by
            have hle_sum : (chungLuClampedProb (chungLuWeight n τ) e.1.1 e.1.2 : ℝ) ≤ μE := by
              have := Finset.single_le_sum
                (f := fun e' : EdgeIdx n ↦ ∫ G, edgeInd e' G ∂powerLawChungLuMeasure n τ)
                (fun e' _ ↦ by
                  rw [integral_edgeInd_powerLawChungLuMeasure]; exact unitInterval.nonneg _)
                (Finset.mem_univ e)
              rwa [integral_edgeInd_powerLawChungLuMeasure] at this
            have hge0 : 0 ≤ (chungLuClampedProb (chungLuWeight n τ) e.1.1 e.1.2 : ℝ) :=
              unitInterval.nonneg _
            rw [chungLuMeasure_real_adj_clamped (chungLuWeight n τ) e.2.ne]
            linarith
          have hm0 : powerLawChungLuMeasure n τ {G : SimpleGraph (Fin n) | G.Adj e.1.1 e.1.2} =
              0 := by
            rw [measureReal_def] at hprob0
            exact (ENNReal.toReal_eq_zero_iff _).mp hprob0 |>.resolve_right (measure_ne_top _ _)
          rw [ae_iff]
          refine measure_mono_null (fun G hG ↦ ?_) hm0
          simp only [Set.mem_ofPred_eq] at hG ⊢
          by_contra hnot
          exact hG (by rw [edgeInd_eq_ite]; simp [hnot])
        filter_upwards [(Filter.eventually_all_finset Finset.univ).mpr fun e _ ↦ hall e] with G hG
        exact Finset.sum_eq_zero fun e _ ↦ hG e (Finset.mem_univ e)
      have hnull : powerLawChungLuMeasure n τ
          {G | chungLuTotalWeight n τ ≤ ∑ e : EdgeIdx n, edgeInd e G} = 0 := by
        refine measure_mono_null (fun G hG ↦ ?_) (ae_iff.mp hae)
        simp only [Set.mem_ofPred_eq] at hG ⊢
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
    · set δ : ℝ := chungLuTotalWeight n τ / μE - 1
      have hδ1 : 1 ≤ δ := by
        dsimp only [δ]
        have : 2 ≤ chungLuTotalWeight n τ / μE := (le_div_iff₀ hμE_pos).mpr (by linarith)
        linarith
      have h1δ : (1 + δ) * μE = chungLuTotalWeight n τ := by
        dsimp only [δ]; field_simp [hμE_pos.ne']; ring
      have hchernoff :=
        (iIndepFun_edgeIndicator_chungLuMeasure (chungLuWeight n τ))
          |>.measureReal_sum_ge_one_add_mul_le_exp
          (s := Finset.univ) (δ := δ)
          (fun _ _ ↦ Measurable.aemeasurable fun _ _ ↦ measurableSet_simpleGraph _)
          (fun e _ ↦ Filter.Eventually.of_forall fun G ↦ edgeInd_mem_Icc e G)
          (by linarith)
      change (powerLawChungLuMeasure n τ).real
          {G | (1 + δ) * μE ≤ ∑ e : EdgeIdx n, edgeInd e G} ≤
        Real.exp (-μE * δ ^ 2 / (2 + 2 * δ / 3)) at hchernoff
      rw [h1δ] at hchernoff
      refine hchernoff.trans (Real.exp_le_exp.mpr ?_)
      have hμδ : chungLuTotalWeight n τ / 2 ≤ μE * δ := by
        have : μE * δ = chungLuTotalWeight n τ - μE := by
          dsimp only [δ]; field_simp [hμE_pos.ne']
        linarith
      have hrate : (3 / 16 : ℝ) * chungLuTotalWeight n τ ≤ μE * δ ^ 2 / (2 + 2 * δ / 3) := by
        calc
          (3 / 16 : ℝ) * chungLuTotalWeight n τ
              ≤ (3 / 8 : ℝ) * (μE * δ) := by linarith
          _ = μE * δ ^ 2 / ((8 / 3 : ℝ) * δ) := by
                field_simp [show δ ≠ 0 by linarith]
          _ ≤ μE * δ ^ 2 / (2 + 2 * δ / 3) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hneg : -μE * δ ^ 2 / (2 + 2 * δ / 3) = -(μE * δ ^ 2 / (2 + 2 * δ / 3)) := by ring
      linarith
  have hcompl :
      (powerLawChungLuMeasure n τ).real edgeOk = 1 - (powerLawChungLuMeasure n τ).real edgeOkᶜ := by
    have h := probReal_compl_eq_one_sub (μ := powerLawChungLuMeasure n τ)
      (measurableSet_simpleGraph edgeOk)
    linarith
  linarith [measureReal_mono (μ := powerLawChungLuMeasure n τ) hsub (measure_ne_top _ _)]

end AverageDegreeConcentration

end Papers.arxiv_2304_11971
