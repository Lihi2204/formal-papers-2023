module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim,
   "Optimal exercise decision of American options under model uncertainty",
   arXiv:2310.14473 (v2), https://arxiv.org/abs/2310.14473. Original paper copyright (c) 2023
   the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2310_14473.DualLimit

import PaperLib.Analysis.Convex.ConvexSubdifferential1D
import PaperLib.MeasureTheory.Function.ForwardConvexCombination
import PaperLib.Probability.ConvexOrder.IrreducibleCompactness
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Data.Rat.Denumerable

/-!
# Forward-Convex Sequence Extraction and Measurable Subgradient Selection

Construction of `HasDualApproximantLimits` from a gauge-normalized minimizing dual sequence under
`IsIrreducibleConvexOrder μ ν` (Section 3, Steps 2–3, Eq. (3.11), `main.tex:656` of Tongseok Lim,
*Optimal exercise decision of American options under model uncertainty*, `arXiv:2310.14473v2`):

1. Rational diagonalization and convexity give pointwise convergence `χ₀ (r k) y → χ y` on
   `I = potentialStrictSet μ ν`.
2. Two-stage Delbaen–Schachermayer forward convex combinations yield `(φₙ, ψₙ, θₙ, χₙ)` converging
   pointwise on `I`, `μ`-a.e., and `ν`-a.e. to `(φ, ψ, χ, χ_ν)`.
3. Lower semicontinuous convex envelope `H_l(x, y) = \mathrm{conv}[\psi(\cdot) - c_l(x, \cdot)](y)`
   and right-slope selection `\theta_l(x) = -\partial_+ H_l(x, \cdot)(x)` produce Borel measurable
   multipliers satisfying `c_l(x, y) \le \phi(x) + \psi(y) + \theta_l(x)(y - x)` everywhere.

## Main declarations

* `Papers.arxiv_2310_14473.exists_hasDualApproximantLimits_of_isIrreducibleConvexOrder`:
  extracts `HasDualApproximantLimits c μ ν φ ψ θ` from a gauge-normalized minimizing dual sequence.

## Source correspondence

* Section 3 (`arXiv:2310.14473v2`, Proof of Proposition 2.2, Steps 2–3, Eq. (3.11), `main.tex:656`):
  `Papers.arxiv_2310_14473.exists_hasDualApproximantLimits_of_isIrreducibleConvexOrder`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2310_14473

/-! ### 1. Rational diagonalization and pointwise convergence on `potentialStrictSet μ ν` -/

private lemma exists_strictMono_rat_tendsto_of_bdd {χ₀ : ℕ → ℝ → ℝ}
    (hnn : ∀ (n : ℕ) (y : ℝ), 0 ≤ χ₀ n y)
    (hbdd_rat : ∀ q : ℚ, ∃ M : ℝ, ∀ n : ℕ, χ₀ n (q : ℝ) ≤ M) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ q : ℚ, ∃ L : ℝ, Tendsto (fun k : ℕ ↦ χ₀ (r k) (q : ℝ)) atTop (𝓝 L) := by
  have hstep : ∀ (m : ℕ) (g : ℕ → ℕ),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ L : ℝ, Tendsto (fun n : ℕ ↦ χ₀ (g (φ n)) (Denumerable.ofNat ℚ m : ℝ)) atTop (𝓝 L) := by
    intro m g
    let q : ℚ := Denumerable.ofNat ℚ m
    obtain ⟨M, hM⟩ := hbdd_rat q
    have hmem : ∀ n : ℕ, χ₀ (g n) (q : ℝ) ∈ Set.Icc (0 : ℝ) (max M 0) := fun n ↦
      ⟨hnn (g n) (q : ℝ), (hM (g n)).trans (le_max_left M 0)⟩
    obtain ⟨L, _, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨φ, hφ_mono, L, hφ_tend⟩
  let sub : ℕ → ℕ → ℕ := Nat.rec id fun m g ↦ g ∘ Classical.choose (hstep m g)
  have hsub_succ_eq : ∀ m : ℕ, sub (m + 1) = sub m ∘ Classical.choose (hstep m (sub m)) :=
    fun _ ↦ rfl
  have hsub_mono : ∀ m : ℕ, StrictMono (sub m) := by
    intro m
    induction m with
    | zero => exact strictMono_id
    | succ m ih =>
      rw [hsub_succ_eq m]
      exact ih.comp (Classical.choose_spec (hstep m (sub m))).1
  have hsub_factor : ∀ (d m : ℕ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ sub (m + d) = sub m ∘ ψ := by
    intro d
    induction d with
    | zero => intro m; exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      intro m
      obtain ⟨ψ, hψ_mono, hψ_eq⟩ := ih m
      let φ := Classical.choose (hstep (m + d) (sub (m + d)))
      have hφ_mono : StrictMono φ := (Classical.choose_spec (hstep (m + d) (sub (m + d)))).1
      refine ⟨ψ ∘ φ, hψ_mono.comp hφ_mono, ?_⟩
      have hidx_eq : m + (d + 1) = (m + d) + 1 := by omega
      calc sub (m + (d + 1)) = sub ((m + d) + 1) := by rw [hidx_eq]
        _ = sub (m + d) ∘ φ := hsub_succ_eq (m + d)
        _ = (sub m ∘ ψ) ∘ φ := by rw [hψ_eq]
        _ = sub m ∘ (ψ ∘ φ) := Function.comp_assoc _ _ _
  let r : ℕ → ℕ := fun k ↦ sub k k
  have hr_mono : StrictMono r := by
    intro a b hab
    obtain ⟨ψ, hψ_mono, hψ_eq⟩ := hsub_factor (b - a) a
    have hba : a + (b - a) = b := Nat.add_sub_of_le hab.le
    rw [hba] at hψ_eq
    have ha_lt : a < ψ b := lt_of_le_of_lt (hψ_mono.id_le a) (hψ_mono hab)
    change sub a a < sub b b
    rw [hψ_eq, Function.comp_apply]
    exact hsub_mono a ha_lt
  refine ⟨r, hr_mono, fun q ↦ ?_⟩
  let m : ℕ := @Encodable.encode ℚ Denumerable.toEncodable q
  have hqm : Denumerable.ofNat ℚ m = q := @Denumerable.ofNat_encode ℚ _ q
  obtain ⟨L, hL⟩ := (Classical.choose_spec (hstep m (sub m))).2
  have hL' : Tendsto (fun n : ℕ ↦
      χ₀ (sub m (Classical.choose (hstep m (sub m)) n)) (q : ℝ)) atTop (𝓝 L) :=
    hqm ▸ hL
  refine ⟨L, ?_⟩
  have hev : ∀ᶠ k in atTop, k ≥ m + 1 := eventually_ge_atTop (m + 1)
  have hidx : ∀ k ≥ m + 1, ∃ j ≥ k, r k = sub (m + 1) j := by
    intro k hk
    obtain ⟨ψ, hψ_mono, hψ_eq⟩ := hsub_factor (k - (m + 1)) (m + 1)
    have hkeq : (m + 1) + (k - (m + 1)) = k := Nat.add_sub_of_le hk
    rw [hkeq] at hψ_eq
    refine ⟨ψ k, hψ_mono.id_le k, ?_⟩
    change sub k k = sub (m + 1) (ψ k)
    rw [hψ_eq, Function.comp_apply]
  choose j hj_ge hj_eq using hidx
  let j' : ℕ → ℕ := fun k ↦ if hk : k ≥ m + 1 then j k hk else k
  have hj'_tend : Tendsto j' atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
    dsimp only [j']
    split_ifs with hk
    · exact hj_ge k hk
    · exact le_rfl
  have hcomp : Tendsto (fun k : ℕ ↦ χ₀ (sub (m + 1) (j' k)) (q : ℝ)) atTop (𝓝 L) :=
    hL'.comp hj'_tend
  refine hcomp.congr' ?_
  filter_upwards [hev] with k hk
  dsimp only [j']
  simp only [hk, ↓reduceDIte]
  rw [← hj_eq k hk]

private lemma exists_tendsto_of_convexOn_of_locally_bdd_of_rat_tendsto {U : Set ℝ}
    (hopen : IsOpen U) {χ : ℕ → ℝ → ℝ}
    (hconv : ∀ n : ℕ, ConvexOn ℝ Set.univ (χ n)) (hnn : ∀ (n : ℕ) (y : ℝ), 0 ≤ χ n y)
    (hbdd : ∀ z ∈ U, ∃ M : ℝ, ∀ n : ℕ, χ n z ≤ M)
    (hq : ∀ q : ℚ, (q : ℝ) ∈ U → ∃ L : ℝ, Tendsto (fun n : ℕ ↦ χ n (q : ℝ)) atTop (𝓝 L)) :
    ∀ y ∈ U, ∃ L : ℝ, Tendsto (fun n : ℕ ↦ χ n y) atTop (𝓝 L) := by
  intro y hy
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen y hy
  have hsub : Set.Icc (y - (3 / 4) * δ) (y + (3 / 4) * δ) ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hmem_l : y - (3 / 4) * δ ∈ U := hsub ⟨by linarith, by linarith⟩
  have hmem_r : y + (3 / 4) * δ ∈ U := hsub ⟨by linarith, by linarith⟩
  obtain ⟨M₁, hM₁⟩ := hbdd (y - (3 / 4) * δ) hmem_l
  obtain ⟨M₂, hM₂⟩ := hbdd (y + (3 / 4) * δ) hmem_r
  let L : ℝ := max (max M₁ M₂) 0 / (δ / 4)
  have hL_nn : 0 ≤ L := div_nonneg (le_max_right _ _) (by positivity)
  have hlip : ∀ (n : ℕ) {u v : ℝ}, u ∈ Set.Icc (y - δ / 2) (y + δ / 2) →
      v ∈ Set.Icc (y - δ / 2) (y + δ / 2) → |χ n u - χ n v| ≤ L * |u - v| := by
    have hstep : ∀ (n : ℕ) {u v : ℝ}, u ∈ Set.Icc (y - δ / 2) (y + δ / 2) →
        v ∈ Set.Icc (y - δ / 2) (y + δ / 2) → u < v → χ n v - χ n u ≤ L * (v - u) := by
      intro n u v hu hv huv
      have hvr : v < y + (3 / 4) * δ := by linarith [hv.2]
      have hsl := (hconv n).slope_mono_adjacent (Set.mem_univ u)
        (Set.mem_univ (y + (3 / 4) * δ)) huv hvr
      have hdiff_r : δ / 4 ≤ y + (3 / 4) * δ - v := by linarith [hv.2]
      have h1 : (χ n (y + (3 / 4) * δ) - χ n v) / (y + (3 / 4) * δ - v) ≤ L := by
        rw [div_le_iff₀ (by linarith)]
        calc χ n (y + (3 / 4) * δ) - χ n v
            ≤ M₂ := by linarith [hM₂ n, hnn n v]
          _ ≤ max (max M₁ M₂) 0 := (le_max_right M₁ M₂).trans (le_max_left _ _)
          _ = L * (δ / 4) := by dsimp only [L]; field_simp [show δ / 4 ≠ 0 by positivity]
          _ ≤ L * (y + (3 / 4) * δ - v) := mul_le_mul_of_nonneg_left hdiff_r hL_nn
      have h2 := (div_le_iff₀ (sub_pos.mpr huv)).mp (hsl.trans h1)
      linarith
    have hstep_neg : ∀ (n : ℕ) {u v : ℝ}, u ∈ Set.Icc (y - δ / 2) (y + δ / 2) →
        v ∈ Set.Icc (y - δ / 2) (y + δ / 2) → u < v → χ n u - χ n v ≤ L * (v - u) := by
      intro n u v hu hv huv
      have hlu : y - (3 / 4) * δ < u := by linarith [hu.1]
      have hsl := (hconv n).slope_mono_adjacent (Set.mem_univ (y - (3 / 4) * δ))
        (Set.mem_univ v) hlu huv
      have hdiff_l : δ / 4 ≤ u - (y - (3 / 4) * δ) := by linarith [hu.1]
      have h1 : -L ≤ (χ n u - χ n (y - (3 / 4) * δ)) / (u - (y - (3 / 4) * δ)) := by
        rw [neg_le_iff_add_nonneg, div_add' _ _ _ (by linarith)]
        refine div_nonneg ?_ (by linarith)
        have hM₁_le : M₁ ≤ L * (u - (y - (3 / 4) * δ)) := by
          calc M₁ ≤ max (max M₁ M₂) 0 := (le_max_left M₁ M₂).trans (le_max_left _ _)
            _ = L * (δ / 4) := by dsimp only [L]; field_simp [show δ / 4 ≠ 0 by positivity]
            _ ≤ L * (u - (y - (3 / 4) * δ)) := mul_le_mul_of_nonneg_left hdiff_l hL_nn
        linarith [hM₁ n, hnn n u]
      have h2 := (le_div_iff₀ (sub_pos.mpr huv)).mp (h1.trans hsl)
      linarith
    intro n u v hu hv
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [abs_of_neg (sub_neg.mpr huv), neg_sub, abs_le]
      exact ⟨by linarith [hstep n hu hv huv], hstep_neg n hu hv huv⟩
    · simp
    · rw [abs_of_pos (sub_pos.mpr hvu), abs_le]
      exact ⟨by linarith [hstep_neg n hv hu hvu], hstep n hv hu hvu⟩
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  let η : ℝ := min (δ / 2) (ε / (3 * (L + 1)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show y < y + η by linarith)
  have hq_mem : (q : ℝ) ∈ Set.Icc (y - δ / 2) (y + δ / 2) :=
    ⟨by linarith, by linarith [min_le_left (δ / 2) (ε / (3 * (L + 1)))]⟩
  obtain ⟨rq, hrq⟩ := hq q (hsub ⟨by linarith [hq_mem.1], by linarith [hq_mem.2]⟩)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hrq.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hy_mem : y ∈ Set.Icc (y - δ / 2) (y + δ / 2) := ⟨by linarith, by linarith⟩
  have hm_close : |χ m y - χ m (q : ℝ)| < ε / 3 := by
    calc |χ m y - χ m (q : ℝ)|
        ≤ L * |y - (q : ℝ)| := hlip m hy_mem hq_mem
      _ = L * ((q : ℝ) - y) := by rw [abs_of_neg (sub_neg.mpr hq_lo), neg_sub]
      _ ≤ L * η := mul_le_mul_of_nonneg_left (by linarith) hL_nn
      _ < (L + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη_pos
      _ ≤ (L + 1) * (ε / (3 * (L + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 3 := by field_simp [show L + 1 ≠ 0 by positivity]
  have hn_close : |χ n y - χ n (q : ℝ)| < ε / 3 := by
    calc |χ n y - χ n (q : ℝ)|
        ≤ L * |y - (q : ℝ)| := hlip n hy_mem hq_mem
      _ = L * ((q : ℝ) - y) := by rw [abs_of_neg (sub_neg.mpr hq_lo), neg_sub]
      _ ≤ L * η := mul_le_mul_of_nonneg_left (by linarith) hL_nn
      _ < (L + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη_pos
      _ ≤ (L + 1) * (ε / (3 * (L + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 3 := by field_simp [show L + 1 ≠ 0 by positivity]
  have hq_close : |χ m (q : ℝ) - χ n (q : ℝ)| < ε / 3 := by
    simpa [Real.dist_eq] using hN m hm n hn
  rw [Real.dist_eq]
  have htri : |χ m y - χ n y| ≤
      |χ m y - χ m (q : ℝ)| + |χ m (q : ℝ) - χ n (q : ℝ)| + |χ n y - χ n (q : ℝ)| := by
    have h1 := abs_sub_le (χ m y) (χ m (q : ℝ)) (χ n (q : ℝ))
    have h2 := abs_sub_le (χ m y) (χ n (q : ℝ)) (χ n y)
    rw [abs_sub_comm (χ n (q : ℝ)) (χ n y)] at h2
    linarith
  linarith

/-! ### 2. Boundary of `potentialStrictSet` and forward convex feasibility -/

private lemma mem_closure_potentialStrictSet_sdiff_cases {μ ν : Measure ℝ}
    (h_irr : IsIrreducibleConvexOrder μ ν) {x₀ y : ℝ}
    (hx₀ : x₀ ∈ potentialStrictSet μ ν) (hy_cl : y ∈ closure (potentialStrictSet μ ν))
    (hy_not : y ∉ potentialStrictSet μ ν) :
    (x₀ < y ∧ Set.Ioo x₀ y ⊆ potentialStrictSet μ ν ∧
      ∀ z ∈ potentialStrictSet μ ν, z < y) ∨
    (y < x₀ ∧ Set.Ioo y x₀ ⊆ potentialStrictSet μ ν ∧
      ∀ z ∈ potentialStrictSet μ ν, y < z) := by
  have hne : y ≠ x₀ := fun h ↦ hy_not (h ▸ hx₀)
  rcases lt_or_gt_of_ne hne with hyx₀ | hx₀y
  · refine Or.inr ⟨hyx₀, fun t ht ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨z, hzI, hzy⟩ := Metric.mem_closure_iff.mp hy_cl ((t - y) / 2) (by linarith [ht.1])
      rw [Real.dist_eq, abs_lt] at hzy
      exact h_irr.ordConnected.out hzI hx₀ ⟨by linarith [ht.1], ht.2.le⟩
    · by_contra! hzy
      rcases eq_or_lt_of_le hzy with rfl | hzy_lt
      · exact hy_not hz
      · exact hy_not (h_irr.ordConnected.out hz hx₀ ⟨hzy_lt.le, hyx₀.le⟩)
  · refine Or.inl ⟨hx₀y, fun t ht ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨z, hzI, hzy⟩ := Metric.mem_closure_iff.mp hy_cl ((y - t) / 2) (by linarith [ht.2])
      rw [Real.dist_eq, abs_lt] at hzy
      exact h_irr.ordConnected.out hx₀ hzI ⟨ht.1.le, by linarith [ht.2]⟩
    · by_contra! hyz
      rcases eq_or_lt_of_le hyz with rfl | hyz_lt
      · exact hy_not hz
      · exact hy_not (h_irr.ordConnected.out hx₀ hz ⟨hx₀y.le, hyz_lt.le⟩)

private lemma isRelaxedDualFeasible_forwardConvexComb {L : ℕ} {c : Fin L → ℝ × ℝ → ℝ}
    {μ ν : Measure ℝ} {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}
    (hw : IsForwardConvexWeightSeq s w)
    {φ' ψ' : ℕ → ℝ → ℝ} {θ' : ℕ → Fin L → ℝ → ℝ}
    (hfeas : ∀ k : ℕ, IsRelaxedDualFeasible c μ ν (φ' k) (ψ' k) (θ' k)) (n : ℕ) :
    IsRelaxedDualFeasible c μ ν (forwardConvexComb s w φ' n) (forwardConvexComb s w ψ' n)
      (fun l x ↦ ∑ i ∈ s n, w n i * θ' (n + i) l x) := by
  have h_unfold : ∀ k : ℕ, Continuous (φ' k) ∧ Integrable (φ' k) μ ∧
      Continuous (ψ' k) ∧ Integrable (ψ' k) ν ∧
      (∀ l : Fin L, Continuous (θ' k l) ∧ Bornology.IsBounded (Set.range (θ' k l))) ∧
      (∀ (l : Fin L) (x y : ℝ), c l (x, y) ≤ φ' k x + ψ' k y + θ' k l x * (y - x)) := fun k ↦
    isRelaxedDualFeasible_iff.mp (hfeas k)
  rw [isRelaxedDualFeasible_iff]
  refine ⟨continuous_forwardConvexComb s w (fun k ↦ (h_unfold k).1) n,
    integrable_forwardConvexComb s w (fun k ↦ (h_unfold k).2.1) n,
    continuous_forwardConvexComb s w (fun k ↦ (h_unfold k).2.2.1) n,
    integrable_forwardConvexComb s w (fun k ↦ (h_unfold k).2.2.2.1) n,
    fun l ↦ ⟨by have := fun i ↦ ((h_unfold (n + i)).2.2.2.2.1 l).1; fun_prop, ?_⟩,
    fun l x y ↦ ?_⟩
  · have hB' : ∀ i : ℕ, ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ x : ℝ, |θ' (n + i) l x| ≤ B_i := by
      intro i
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp
        ((h_unfold (n + i)).2.2.2.2.1 l).2
      refine ⟨max R 0, le_max_right R 0, fun x ↦ ?_⟩
      have hx := hR (Set.mem_range_self x)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      exact hx.le.trans (le_max_left R 0)
    choose B' _ hB' using hB'
    refine (Metric.isBounded_iff_subset_ball (0 : ℝ)).mpr
      ⟨(∑ i ∈ s n, w n i * B' i) + 1, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have h1 : |∑ i ∈ s n, w n i * θ' (n + i) l x| ≤ ∑ i ∈ s n, |w n i * θ' (n + i) l x| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ s n, |w n i * θ' (n + i) l x| ≤ ∑ i ∈ s n, w n i * B' i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [abs_mul, abs_of_nonneg (hw.nonneg hi)]
      exact mul_le_mul_of_nonneg_left (hB' i x) (hw.nonneg hi)
    linarith
  · simp only [forwardConvexComb_apply, smul_eq_mul]
    have hsum_c : c l (x, y) = ∑ i ∈ s n, w n i * c l (x, y) := by
      rw [← Finset.sum_mul, hw.sum_eq_one n, one_mul]
    rw [hsum_c, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hle := (h_unfold (n + i)).2.2.2.2.2 l x y
    have hmul := mul_le_mul_of_nonneg_left hle (hw.nonneg hi)
    linarith

/-! ### 3. Measurability of the lower semicontinuous convex envelope `H l` and slope `θ l` -/

private lemma measurable_lscConvexEnvelope1D_sub_cost {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ)
    (hc_cont : ∀ l : Fin L, Continuous (c l)) {A_ψ : Set ℝ} (hA_nonempty : A_ψ.Nonempty)
    {ψ : ℝ → EReal} (hψ_out : ∀ y : ℝ, y ∉ A_ψ → ψ y = ⊤)
    (hψ_ne_top : ∀ y ∈ A_ψ, ψ y ≠ ⊤) (l : Fin L) :
    Measurable (fun p : ℝ × ℝ ↦ Convex.lscConvexEnvelope1D
      (fun y : ℝ ↦ if ψ y = ⊤ then ⊤ else (((ψ y).toReal - c l (p.1, y) : ℝ) : EReal)) p.2) := by
  classical
  let G : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ A_ψ ∧ q.2 = (ψ q.1).toReal}
  obtain ⟨t₀, ht₀⟩ := hA_nonempty
  have hG_nonempty : Nonempty G := ⟨⟨(t₀, (ψ t₀).toReal), ht₀, rfl⟩⟩
  obtain ⟨uD, huD⟩ := TopologicalSpace.exists_dense_seq G
  let tD : ℕ → ℝ := fun k ↦ (uD k).1.1
  let vD : ℕ → ℝ := fun k ↦ (uD k).1.2
  have hvD_eq : ∀ k : ℕ, vD k = (ψ (tD k)).toReal := fun k ↦ (uD k).2.2
  have hminor_iff : ∀ (x a b : ℝ),
      (∀ t : ℝ, ((a * t + b : ℝ) : EReal) ≤
        if ψ t = ⊤ then ⊤ else (((ψ t).toReal - c l (x, t) : ℝ) : EReal)) ↔
      (∀ k : ℕ, a * tD k + b ≤ vD k - c l (x, tD k)) := by
    intro x a b
    constructor
    · intro hmin k
      have hk := hmin (tD k)
      have hne_top : ψ (tD k) ≠ ⊤ := hψ_ne_top (tD k) (uD k).2.1
      simp only [hne_top, ↓reduceIte, EReal.coe_le_coe_iff] at hk
      rw [hvD_eq k]
      exact hk
    · intro hdense t
      by_cases ht_top : ψ t = ⊤
      · simp only [ht_top, ↓reduceIte, le_top]
      · simp only [ht_top, ↓reduceIte, EReal.coe_le_coe_iff]
        have htA : t ∈ A_ψ := by
          by_contra ht_not; exact ht_top (hψ_out t ht_not)
        let q : G := ⟨(t, (ψ t).toReal), htA, rfl⟩
        let Φ : G → ℝ := fun z ↦ (z.1.2 - c l (x, z.1.1)) - (a * z.1.1 + b)
        have hΦ_cont : Continuous Φ := by
          have hc_x : Continuous (fun s : ℝ ↦ c l (x, s)) :=
            (hc_cont l).comp (continuous_const.prodMk continuous_id)
          exact ((continuous_snd.comp continuous_subtype_val).sub
            (hc_x.comp (continuous_fst.comp continuous_subtype_val))).sub
            ((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).add
              continuous_const)
        have hΦ_closed : IsClosed {z : G | 0 ≤ Φ z} := isClosed_Ici.preimage hΦ_cont
        have hΦ_sub : Set.range uD ⊆ {z : G | 0 ≤ Φ z} := by
          rintro _ ⟨k, rfl⟩
          have hk := hdense k
          dsimp only [tD, vD] at hk
          change 0 ≤ ((uD k).1.2 - c l (x, (uD k).1.1)) - (a * (uD k).1.1 + b)
          linarith
        have hcl : q ∈ closure (Set.range uD) := huD.closure_range ▸ Set.mem_univ q
        have hΦq : 0 ≤ Φ q := hΦ_closed.closure_subset_iff.mpr hΦ_sub hcl
        dsimp only [Φ, q] at hΦq
        linarith
  let HN : ℕ → ℝ × ℝ → EReal := fun N p ↦
    sSup {z : EReal | ∃ (a b : ℝ),
      |a| ≤ (N : ℝ) + 1 ∧ |b| ≤ (N : ℝ) + 1 ∧
      (∀ k : ℕ, a * tD k + b ≤ vD k - c l (p.1, tD k)) ∧
      z = ((a * p.2 + b : ℝ) : EReal)}
  have hHN_meas : ∀ N : ℕ, Measurable (HN N) := by
    intro N
    refine measurable_of_Ici fun r ↦
      IsSeqClosed.isClosed (fun seq lim hseq_mem hlim ↦ ?_) |>.measurableSet
    change ∀ n : ℕ, r ≤ HN N (seq n) at hseq_mem
    change r ≤ HN N lim
    cases r using EReal.rec with
    | bot => exact bot_le
    | top =>
      exfalso
      have h0 := hseq_mem 0
      rw [top_le_iff] at h0
      have hub : HN N (seq 0) ≤
          ((((N : ℝ) + 1) * |(seq 0).2| + ((N : ℝ) + 1) : ℝ) : EReal) := by
        dsimp only [HN]
        refine sSup_le ?_
        rintro _ ⟨a, b, ha, hb, _, rfl⟩
        rw [EReal.coe_le_coe_iff]
        have h1 : a * (seq 0).2 ≤ |a| * |(seq 0).2| :=
          (le_abs_self _).trans_eq (abs_mul a (seq 0).2)
        have h2 : |a| * |(seq 0).2| ≤ ((N : ℝ) + 1) * |(seq 0).2| :=
          mul_le_mul_of_nonneg_right ha (abs_nonneg _)
        have h3 : b ≤ (N : ℝ) + 1 := (le_abs_self b).trans hb
        linarith
      rw [h0] at hub
      exact EReal.coe_ne_top _ (top_le_iff.mp hub)
    | coe w =>
      refine le_of_forall_lt_imp_ne_bot_or_le_helper w (HN N lim) fun ε hε ↦ ?_
      have hlt_m : ∀ m : ℕ, (((w - ε : ℝ) : EReal)) < HN N (seq m) := fun m ↦
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) (hseq_mem m)
      have hex_ab : ∀ m : ℕ, ∃ ab : ℝ × ℝ,
          ab ∈ Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) ×ˢ
            Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) ∧
          (∀ k : ℕ, ab.1 * tD k + ab.2 ≤ vD k - c l ((seq m).1, tD k)) ∧
          w - ε < ab.1 * (seq m).2 + ab.2 := by
        intro m
        have hm := hlt_m m
        dsimp only [HN] at hm
        rw [lt_sSup_iff] at hm
        obtain ⟨_, ⟨a, b, ha, hb, hk_le, rfl⟩, hza⟩ := hm
        exact ⟨(a, b), ⟨abs_le.mp ha, abs_le.mp hb⟩, hk_le, EReal.coe_lt_coe_iff.mp hza⟩
      choose ab hab_mem hab_k hab_val using hex_ab
      have hcomp : IsCompact (Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1) ×ˢ
          Set.Icc (-((N : ℝ) + 1)) ((N : ℝ) + 1)) :=
        isCompact_Icc.prod isCompact_Icc
      obtain ⟨ab₀, hab₀_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hab_mem
      have hab₀_a : |ab₀.1| ≤ (N : ℝ) + 1 := abs_le.mpr hab₀_mem.1
      have hab₀_b : |ab₀.2| ≤ (N : ℝ) + 1 := abs_le.mpr hab₀_mem.2
      have hab₀_k : ∀ k : ℕ, ab₀.1 * tD k + ab₀.2 ≤ vD k - c l (lim.1, tD k) := by
        intro k
        have hc_k : Continuous (fun x : ℝ ↦ c l (x, tD k)) :=
          (hc_cont l).comp (continuous_id.prodMk continuous_const)
        have hlhs : Tendsto (fun j : ℕ ↦ (ab (φ j)).1 * tD k + (ab (φ j)).2) atTop
            (𝓝 (ab₀.1 * tD k + ab₀.2)) :=
          ((continuous_fst.tendsto ab₀ |>.comp hφ_tend).mul tendsto_const_nhds).add
            (continuous_snd.tendsto ab₀ |>.comp hφ_tend)
        have hrhs : Tendsto (fun j : ℕ ↦ vD k - c l ((seq (φ j)).1, tD k)) atTop
            (𝓝 (vD k - c l (lim.1, tD k))) :=
          tendsto_const_nhds.sub
            ((hc_k.tendsto lim.1).comp ((continuous_fst.tendsto lim).comp
              (hlim.comp hφ_mono.tendsto_atTop)))
        exact le_of_tendsto_of_tendsto' hlhs hrhs fun j ↦ hab_k (φ j) k
      have hab₀_val : w - ε ≤ ab₀.1 * lim.2 + ab₀.2 := by
        have hrhs : Tendsto (fun j : ℕ ↦ (ab (φ j)).1 * (seq (φ j)).2 + (ab (φ j)).2) atTop
            (𝓝 (ab₀.1 * lim.2 + ab₀.2)) :=
          (((continuous_fst.tendsto ab₀).comp hφ_tend).mul
            ((continuous_snd.tendsto lim).comp (hlim.comp hφ_mono.tendsto_atTop))).add
            ((continuous_snd.tendsto ab₀).comp hφ_tend)
        exact ge_of_tendsto' hrhs fun j ↦ (hab_val (φ j)).le
      have hle_sup : ((ab₀.1 * lim.2 + ab₀.2 : ℝ) : EReal) ≤ HN N lim := by
        dsimp only [HN]
        exact le_sSup ⟨ab₀.1, ab₀.2, hab₀_a, hab₀_b, hab₀_k, rfl⟩
      exact (EReal.coe_le_coe_iff.mpr hab₀_val).trans hle_sup
  have hsup_eq : (fun p : ℝ × ℝ ↦ Convex.lscConvexEnvelope1D
      (fun y : ℝ ↦ if ψ y = ⊤ then ⊤ else (((ψ y).toReal - c l (p.1, y) : ℝ) : EReal)) p.2) =
      fun p : ℝ × ℝ ↦ ⨆ N : ℕ, HN N p := by
    ext p
    rw [Convex.lscConvexEnvelope1D_apply]
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨a, b, hmin, rfl⟩
      let N : ℕ := Nat.ceil (max |a| |b|)
      have haN : |a| ≤ (N : ℝ) + 1 := by
        have h1 : |a| ≤ max |a| |b| := le_max_left _ _
        have h2 : max |a| |b| ≤ (N : ℝ) := Nat.le_ceil _
        linarith
      have hbN : |b| ≤ (N : ℝ) + 1 := by
        have h1 : |b| ≤ max |a| |b| := le_max_right _ _
        have h2 : max |a| |b| ≤ (N : ℝ) := Nat.le_ceil _
        linarith
      have hle_N : ((a * p.2 + b : ℝ) : EReal) ≤ HN N p := by
        dsimp only [HN]
        exact le_sSup ⟨a, b, haN, hbN, (hminor_iff p.1 a b).mp hmin, rfl⟩
      exact hle_N.trans (le_iSup (fun n : ℕ ↦ HN n p) N)
    · refine iSup_le fun N ↦ sSup_le ?_
      rintro _ ⟨a, b, _, _, hdense, rfl⟩
      exact le_sSup ⟨a, b, (hminor_iff p.1 a b).mpr hdense, rfl⟩
  rw [hsup_eq]
  exact Measurable.iSup hHN_meas
where
  le_of_forall_lt_imp_ne_bot_or_le_helper (w : ℝ) (z : EReal)
      (h : ∀ ε : ℝ, 0 < ε → (((w - ε : ℝ) : EReal)) ≤ z) : (w : EReal) ≤ z := by
    cases z using EReal.rec with
    | bot =>
      exfalso
      exact EReal.coe_ne_bot _ (le_bot_iff.mp (h 1 zero_lt_one))
    | top => exact le_top
    | coe u =>
      rw [EReal.coe_le_coe_iff]
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have h1 := EReal.coe_le_coe_iff.mp (h (ε / 2) (by positivity))
      linarith

private lemma lscConvexEnvelope1D_subgradient_at_interior {g : ℝ → EReal} {t₁ x t₂ : ℝ}
    (ht₁ : t₁ < x) (ht₂ : x < t₂)
    (hminor : ∃ a₀ b₀ : ℝ, ∀ t : ℝ, ((a₀ * t + b₀ : ℝ) : EReal) ≤ g t)
    (htop_Ioo : ∀ y ∈ Set.Ioo t₁ t₂, Convex.lscConvexEnvelope1D g y ≠ ⊤) :
    ∃ m : ℝ,
      (∀ y : ℝ, (((Convex.lscConvexEnvelope1D g x).toReal + m * (y - x) : ℝ) : EReal) ≤ g y) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
        ((Convex.lscConvexEnvelope1D g (x + 1 / ((n : ℝ) + 1))).toReal -
          (Convex.lscConvexEnvelope1D g x).toReal)) atTop (𝓝 m) := by
  let H : ℝ → EReal := Convex.lscConvexEnvelope1D g
  let h : ℝ → ℝ := fun z ↦ (H z).toReal
  let S : Set ℝ := (fun w : ℝ ↦ (h w - h x) / (w - x)) '' Set.Ioo x t₂
  let m : ℝ := sInf S
  obtain ⟨a₀, b₀, hmin₀⟩ := hminor
  have hbot : ∀ z : ℝ, H z ≠ ⊥ := by
    intro z hbot_z
    have hle := Convex.affine_le_lscConvexEnvelope1D hmin₀ z
    dsimp only [H] at hbot_z
    rw [hbot_z] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
  have hconv_Ioo : ConvexOn ℝ (Set.Ioo t₁ t₂) h :=
    Convex.convexOn_toReal_lscConvexEnvelope1D (convex_Ioo t₁ t₂) ⟨a₀, b₀, hmin₀⟩ htop_Ioo
  have hx_mem : x ∈ Set.Ioo t₁ t₂ := ⟨ht₁, ht₂⟩
  have hcoe_Ioo : ∀ z ∈ Set.Ioo t₁ t₂, ((h z : ℝ) : EReal) = H z := fun z hz ↦
    EReal.coe_toReal (htop_Ioo z hz) (hbot z)
  have hS_ne : S.Nonempty :=
    ⟨(h ((x + t₂) / 2) - h x) / ((x + t₂) / 2 - x), (x + t₂) / 2,
      ⟨by linarith, by linarith⟩, rfl⟩
  have hS_bdd : BddBelow S := by
    let w₀ : ℝ := (t₁ + x) / 2
    have hw₀_lt_x : w₀ < x := by dsimp only [w₀]; linarith
    have hw₀_Ioo : w₀ ∈ Set.Ioo t₁ t₂ := by dsimp only [w₀]; exact ⟨by linarith, by linarith⟩
    refine ⟨(h x - h w₀) / (x - w₀), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hconv_Ioo.slope_mono_adjacent hw₀_Ioo ⟨ht₁.trans hw.1, hw.2⟩ hw₀_lt_x hw.1
  have hconv_comb : ∀ {u v w : ℝ} {Gu : ℝ},
      u < w → w < v → w ∈ Set.Ioo t₁ t₂ → v ∈ Set.Ioo t₁ t₂ →
      g u = (Gu : EReal) →
      (h w - Gu) / (w - u) ≤ (h v - h w) / (v - w) := by
    intro u v w Gu huw hwv hw_Ioo hv_Ioo hgu
    have huv : 0 < v - u := by linarith
    have huw_pos : 0 < w - u := sub_pos.mpr huw
    have hwv_pos : 0 < v - w := sub_pos.mpr hwv
    let α : ℝ := (v - w) / (v - u)
    have hα0 : 0 ≤ α := div_nonneg hwv_pos.le huv.le
    have h1α0 : 0 ≤ 1 - α := by
      have : α ≤ 1 := (div_le_one huv).mpr (by linarith); linarith
    have hw_eq : α * u + (1 - α) * v = w := by
      dsimp only [α]; field_simp [huv.ne']; ring
    have hle_sup : H w ≤ ((α * Gu + (1 - α) * h v : ℝ) : EReal) := by
      dsimp only [H]
      rw [Convex.lscConvexEnvelope1D_apply]
      refine sSup_le ?_
      rintro _ ⟨a, b, hmin, rfl⟩
      rw [EReal.coe_le_coe_iff]
      have ha_u : a * u + b ≤ Gu :=
        EReal.coe_le_coe_iff.mp ((hmin u).trans_eq hgu)
      have ha_v : a * v + b ≤ h v :=
        EReal.coe_le_coe_iff.mp ((Convex.affine_le_lscConvexEnvelope1D hmin v).trans_eq
          (hcoe_Ioo v hv_Ioo).symm)
      have hlin : a * w + b = α * (a * u + b) + (1 - α) * (a * v + b) := by
        calc a * w + b = a * (α * u + (1 - α) * v) + (α + (1 - α)) * b := by rw [hw_eq]; ring
          _ = α * (a * u + b) + (1 - α) * (a * v + b) := by ring
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left ha_u hα0) (mul_le_mul_of_nonneg_left ha_v h1α0)
    have hhw_le : h w ≤ α * Gu + (1 - α) * h v :=
      EReal.coe_le_coe_iff.mp ((hcoe_Ioo w hw_Ioo).symm ▸ hle_sup)
    rw [div_le_div_iff₀ huw_pos hwv_pos]
    have hmul := (mul_le_mul_of_nonneg_left hhw_le huv.le)
    have h1 : (v - u) * (α * Gu + (1 - α) * h v) = (v - w) * Gu + (w - u) * h v := by
      dsimp only [α]; field_simp [huv.ne']; ring
    linarith
  refine ⟨m, ?_, ?_⟩
  · intro y
    cases hgy : g y with
    | bot =>
      exfalso
      exact EReal.coe_ne_bot _ (le_bot_iff.mp ((hmin₀ y).trans_eq hgy))
    | top => exact le_top
    | coe Gy =>
      rw [EReal.coe_le_coe_iff]
      rcases lt_trichotomy y x with hyx | rfl | hxy
      · have hle_m : (h x - Gy) / (x - y) ≤ m := by
          refine le_csInf hS_ne ?_
          rintro _ ⟨w, hw, rfl⟩
          exact hconv_comb hyx hw.1 hx_mem ⟨ht₁.trans hw.1, hw.2⟩ hgy
        have h1 := (div_le_iff₀ (sub_pos.mpr hyx)).mp hle_m
        linarith
      · simp only [sub_self, mul_zero, add_zero]
        exact EReal.coe_le_coe_iff.mp
          ((hcoe_Ioo y hx_mem).symm ▸ (Convex.lscConvexEnvelope1D_le g y).trans_eq hgy)
      · let z : ℝ := (x + min y t₂) / 2
        have hz_gt : x < z := by dsimp only [z]; linarith [lt_min hxy ht₂]
        have hz_lt_y : z < y := by dsimp only [z]; linarith [min_le_left y t₂]
        have hz_lt_t₂ : z < t₂ := by dsimp only [z]; linarith [min_le_right y t₂]
        have hz_Ioo : z ∈ Set.Ioo t₁ t₂ := ⟨ht₁.trans hz_gt, hz_lt_t₂⟩
        have hm_le : m ≤ (h z - h x) / (z - x) :=
          csInf_le hS_bdd ⟨z, ⟨hz_gt, hz_lt_t₂⟩, rfl⟩
        have hsl_le : (h z - h x) / (z - x) ≤ (Gy - h x) / (y - x) := by
          have hyx_pos : 0 < y - x := sub_pos.mpr hxy
          have hzx_pos : 0 < z - x := sub_pos.mpr hz_gt
          have hyz_pos : 0 < y - z := sub_pos.mpr hz_lt_y
          let α : ℝ := (y - z) / (y - x)
          have hα0 : 0 ≤ α := div_nonneg hyz_pos.le hyx_pos.le
          have h1α0 : 0 ≤ 1 - α := by
            have : α ≤ 1 := (div_le_one hyx_pos).mpr (by linarith); linarith
          have hz_eq : α * x + (1 - α) * y = z := by
            dsimp only [α]; field_simp [hyx_pos.ne']; ring
          have hle_sup : H z ≤ ((α * h x + (1 - α) * Gy : ℝ) : EReal) := by
            dsimp only [H]
            rw [Convex.lscConvexEnvelope1D_apply]
            refine sSup_le ?_
            rintro _ ⟨a, b, hmin, rfl⟩
            rw [EReal.coe_le_coe_iff]
            have ha_x : a * x + b ≤ h x :=
              EReal.coe_le_coe_iff.mp ((Convex.affine_le_lscConvexEnvelope1D hmin x).trans_eq
                (hcoe_Ioo x hx_mem).symm)
            have ha_y : a * y + b ≤ Gy :=
              EReal.coe_le_coe_iff.mp ((hmin y).trans_eq hgy)
            have hlin : a * z + b = α * (a * x + b) + (1 - α) * (a * y + b) := by
              calc a * z + b = a * (α * x + (1 - α) * y) + (α + (1 - α)) * b := by rw [hz_eq]; ring
                _ = α * (a * x + b) + (1 - α) * (a * y + b) := by ring
            rw [hlin]
            exact add_le_add (mul_le_mul_of_nonneg_left ha_x hα0)
              (mul_le_mul_of_nonneg_left ha_y h1α0)
          have hhz_le : h z ≤ α * h x + (1 - α) * Gy :=
            EReal.coe_le_coe_iff.mp ((hcoe_Ioo z hz_Ioo).symm ▸ hle_sup)
          rw [div_le_div_iff₀ hzx_pos hyx_pos]
          have hmul := mul_le_mul_of_nonneg_left hhz_le hyx_pos.le
          have h1 : (y - x) * (α * h x + (1 - α) * Gy) = (y - z) * h x + (z - x) * Gy := by
            dsimp only [α]; field_simp [hyx_pos.ne']; ring
          linarith
        have h1 := (le_div_iff₀ (sub_pos.mpr hxy)).mp (hm_le.trans hsl_le)
        linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hlt : m < m + ε := by linarith
    rw [csInf_lt_iff hS_bdd hS_ne] at hlt
    obtain ⟨_, ⟨z₀, hz₀_mem, rfl⟩, hz₀_lt⟩ := hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (z₀ - x))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos_zx : 0 < z₀ - x := sub_pos.mpr hz₀_mem.1
    have hstep_lt : 1 / ((n : ℝ) + 1) < z₀ - x := by
      rw [div_lt_iff₀ hpos_n]
      have h1 : 1 < (N : ℝ) * (z₀ - x) := (div_lt_iff₀ hpos_zx).mp hN
      have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    let wn : ℝ := x + 1 / ((n : ℝ) + 1)
    have hwn_gt : x < wn := by
      dsimp only [wn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hwn_lt_z₀ : wn < z₀ := by dsimp only [wn]; linarith
    have hwn_Ioo : wn ∈ Set.Ioo t₁ t₂ := ⟨ht₁.trans hwn_gt, hwn_lt_z₀.trans hz₀_mem.2⟩
    have hz₀_Ioo : z₀ ∈ Set.Ioo t₁ t₂ := ⟨ht₁.trans hz₀_mem.1, hz₀_mem.2⟩
    have hm_le : m ≤ (h wn - h x) / (wn - x) :=
      csInf_le hS_bdd ⟨wn, ⟨hwn_gt, hwn_lt_z₀.trans hz₀_mem.2⟩, rfl⟩
    have hsl_mono : (h wn - h x) / (wn - x) ≤ (h z₀ - h x) / (z₀ - x) := by
      have hsl := hconv_Ioo.slope_mono_adjacent hx_mem hz₀_Ioo hwn_gt hwn_lt_z₀
      have h1 := (div_le_div_iff₀ (sub_pos.mpr hwn_gt) (sub_pos.mpr hwn_lt_z₀)).mp hsl
      rw [div_le_div_iff₀ (sub_pos.mpr hwn_gt) hpos_zx]
      have hid : z₀ - x = (wn - x) + (z₀ - wn) := by ring
      nlinarith [sub_pos.mpr hwn_gt]
    have hquot_eq : ((n : ℝ) + 1) * (h wn - h x) = (h wn - h x) / (wn - x) := by
      have hdiff : wn - x = 1 / ((n : ℝ) + 1) := by dsimp only [wn]; ring
      rw [hdiff]; field_simp [hpos_n.ne']
    rw [Real.dist_eq, abs_lt]
    dsimp only [h, H] at hm_le hsl_mono hz₀_lt hquot_eq ⊢
    rw [hquot_eq]
    exact ⟨by linarith, by linarith⟩

/-! ### 4. Main construction of `HasDualApproximantLimits` -/

/-- Under `IsIrreducibleConvexOrder μ ν` and continuous `L¹`-dominated payoffs `c`, any
gauge-normalized minimizing dual sequence `(φ₀, ψ₀, θ₀, χ₀)` yields a forward-convex approximating
sequence with pointwise limits `(φ, ψ)` and Borel measurable multipliers `θ l` satisfying the
dual inequality everywhere (Section 3, Steps 2–3, Eq. (3.11), `main.tex:656`). -/
theorem exists_hasDualApproximantLimits_of_isIrreducibleConvexOrder {L : ℕ}
    (c : Fin L → ℝ × ℝ → ℝ) {μ ν : Measure ℝ} (h_irr : IsIrreducibleConvexOrder μ ν)
    (hc_cont : ∀ l : Fin L, Continuous (c l))
    {x₀ : ℝ} (hx₀ : x₀ ∈ potentialStrictSet μ ν)
    {φ₀ ψ₀ : ℕ → ℝ → ℝ} {θ₀ : ℕ → Fin L → ℝ → ℝ} {χ₀ : ℕ → ℝ → ℝ} {C : ℝ}
    (hC_nn : 0 ≤ C)
    (hfeas₀ : ∀ n : ℕ, IsRelaxedDualFeasible c μ ν (φ₀ n) (ψ₀ n) (θ₀ n))
    (hmin₀ : ∀ n : ℕ, (∫ x, φ₀ n x ∂μ) + (∫ y, ψ₀ n y ∂ν) ≤
      relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1))
    (hχ₀_conv : ∀ n : ℕ, ConvexOn ℝ Set.univ (χ₀ n))
    (hχ₀_x₀ : ∀ n : ℕ, χ₀ n x₀ = 0)
    (hχ₀_nn : ∀ (n : ℕ) (y : ℝ), 0 ≤ χ₀ n y)
    (hφ₀_le : ∀ (n : ℕ) (y : ℝ), -φ₀ n y ≤ χ₀ n y)
    (hψ₀_ge : ∀ (n : ℕ) (y : ℝ), χ₀ n y ≤ ψ₀ n y)
    (hχ₀_intμ : ∀ n : ℕ, Integrable (χ₀ n) μ)
    (hχ₀_intν : ∀ n : ℕ, Integrable (χ₀ n) ν)
    (hχ₀_gap : ∀ n : ℕ, (∫ y, χ₀ n y ∂ν) - (∫ x, χ₀ n x ∂μ) ≤ C) :
    ∃ (φ ψ : ℝ → EReal) (θ : Fin L → ℝ → ℝ), HasDualApproximantLimits c μ ν φ ψ θ := by
  classical
  have : IsProbabilityMeasure μ := h_irr.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := h_irr.isProbabilityMeasure_right
  have hfeas₀_u : ∀ n : ℕ, Continuous (φ₀ n) ∧ Integrable (φ₀ n) μ ∧
      Continuous (ψ₀ n) ∧ Integrable (ψ₀ n) ν ∧
      (∀ l : Fin L, Continuous (θ₀ n l) ∧ Bornology.IsBounded (Set.range (θ₀ n l))) ∧
      (∀ (l : Fin L) (x y : ℝ), c l (x, y) ≤ φ₀ n x + ψ₀ n y + θ₀ n l x * (y - x)) := fun n ↦
    isRelaxedDualFeasible_iff.mp (hfeas₀ n)
  let I := potentialStrictSet μ ν
  obtain ⟨cI, dI, MI, hcd, hsub_I, hunion_I, hMI0, hMI⟩ :=
    exists_compact_exhaustion_and_bound_of_isIrreducibleConvexOrder h_irr hx₀
      hχ₀_conv hχ₀_x₀ hχ₀_nn hχ₀_intμ hχ₀_intν hχ₀_gap
  have hbdd_I : ∀ z ∈ I, ∃ M : ℝ, ∀ n : ℕ, χ₀ n z ≤ M := by
    intro z hz
    dsimp only [I] at hz
    rw [← hunion_I, Set.mem_iUnion] at hz
    obtain ⟨k, hk⟩ := hz
    exact ⟨MI k, fun n ↦ hMI k n z hk⟩
  let χ_trunc : ℕ → ℝ → ℝ := fun n y ↦ if y ∈ I then χ₀ n y else 0
  obtain ⟨r, hr_mono, hr_rat⟩ := exists_strictMono_rat_tendsto_of_bdd (χ₀ := χ_trunc)
    (fun n y ↦ by
      change (0 : ℝ) ≤ if y ∈ I then χ₀ n y else 0
      split_ifs with hyI
      · exact hχ₀_nn n y
      · exact le_rfl)
    (fun q ↦ by
      by_cases hqI : (q : ℝ) ∈ I
      · obtain ⟨M, hM⟩ := hbdd_I (q : ℝ) hqI
        exact ⟨M, fun n ↦ by
          change (if (q : ℝ) ∈ I then χ₀ n (q : ℝ) else 0) ≤ M
          simp only [hqI, ↓reduceIte]
          exact hM n⟩
      · exact ⟨0, fun n ↦ by
          change (if (q : ℝ) ∈ I then χ₀ n (q : ℝ) else 0) ≤ 0
          simp only [hqI, ↓reduceIte, le_rfl]⟩)
  let χ₁ : ℕ → ℝ → ℝ := fun k y ↦ χ₀ (r k) y
  let φ₁ : ℕ → ℝ → ℝ := fun k x ↦ φ₀ (r k) x
  let ψ₁ : ℕ → ℝ → ℝ := fun k y ↦ ψ₀ (r k) y
  let θ₁ : ℕ → Fin L → ℝ → ℝ := fun k l x ↦ θ₀ (r k) l x
  have hχ₁_conv : ∀ k : ℕ, ConvexOn ℝ Set.univ (χ₁ k) := fun k ↦ hχ₀_conv (r k)
  have hχ₁_nn : ∀ (k : ℕ) (y : ℝ), 0 ≤ χ₁ k y := fun k y ↦ hχ₀_nn (r k) y
  have hχ₁_cont : ∀ k : ℕ, Continuous (χ₁ k) := fun k ↦ by
    have h := (hχ₁_conv k).continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at h
  have hex_χI : ∀ y ∈ I, ∃ L : ℝ, Tendsto (fun k : ℕ ↦ χ₁ k y) atTop (𝓝 L) :=
    exists_tendsto_of_convexOn_of_locally_bdd_of_rat_tendsto h_irr.isOpen hχ₁_conv hχ₁_nn
      (fun z hz ↦ by obtain ⟨M, hM⟩ := hbdd_I z hz; exact ⟨M, fun k ↦ hM (r k)⟩)
      (fun q hqI ↦ by
        obtain ⟨L, hL⟩ := hr_rat q
        refine ⟨L, hL.congr fun k ↦ ?_⟩
        have hqI' : (q : ℝ) ∈ I := hqI
        change (if (q : ℝ) ∈ I then χ₀ (r k) (q : ℝ) else 0) = χ₀ (r k) (q : ℝ)
        simp only [hqI', ↓reduceIte])
  let χ : ℝ → ℝ := fun y ↦ limUnder atTop (fun k : ℕ ↦ χ₁ k y)
  have hχ_tend_I : ∀ y ∈ I, Tendsto (fun k : ℕ ↦ χ₁ k y) atTop (𝓝 (χ y)) := fun y hy ↦
    tendsto_nhds_limUnder (hex_χI y hy)
  obtain ⟨s₁, w₁, χLim, hw₁, hχLim_meas, hχLim_nn, hae_χLim⟩ :=
    exists_forwardConvexWeightSeq_ae_tendsto_ereal_of_nonneg
      (μ := ν) (fun k ↦ (hχ₁_cont k).aestronglyMeasurable) hχ₁_nn
  have hae_χLim_ne_top : ∀ᵐ y ∂ν, χLim y ≠ ⊤ := by
    have h_atom_bd : ∀ y ∈ closure I \ I, ν {y} ≠ 0 → ∃ M : ℝ, ∀ n : ℕ, χ₀ n y ≤ M := by
      intro y hy hy_nu
      rcases mem_closure_potentialStrictSet_sdiff_cases h_irr hx₀ hy.1 hy.2 with
        ⟨hx₀y, hsub_ioo, hI_lt⟩ | ⟨hyx₀, hsub_ioo, hI_gt⟩
      · obtain ⟨M, _, hM⟩ := exists_bound_at_right_endpoint h_irr hx₀ hx₀y hsub_ioo hI_lt hy_nu
          hχ₀_conv hχ₀_x₀ hχ₀_nn hχ₀_intμ hχ₀_intν hχ₀_gap
        exact ⟨M, hM⟩
      · obtain ⟨M, _, hM⟩ := exists_bound_at_left_endpoint h_irr hx₀ hyx₀ hsub_ioo hI_gt hy_nu
          hχ₀_conv hχ₀_x₀ hχ₀_nn hχ₀_intμ hχ₀_intν hχ₀_gap
        exact ⟨M, hM⟩
    let E_null : Set ℝ := {y ∈ closure I \ I | ν {y} = 0}
    have h_null_bd : ν E_null = 0 := by
      have hsub_two : E_null ⊆
          (if h : ∃ y₁ ∈ E_null, x₀ < y₁ then {Classical.choose h} else ∅) ∪
          (if h : ∃ y₂ ∈ E_null, y₂ < x₀ then {Classical.choose h} else ∅) := by
        intro y hy
        have hne : y ≠ x₀ := fun h ↦ hy.1.2 (h ▸ hx₀)
        rcases lt_or_gt_of_ne hne with hyx₀ | hx₀y
        · refine Or.inr ?_
          have hex : ∃ y₂ ∈ E_null, y₂ < x₀ := ⟨y, hy, hyx₀⟩
          simp only [hex, ↓reduceDIte, Set.mem_singleton_iff]
          obtain ⟨hy₂_mem, hy₂_lt⟩ := Classical.choose_spec hex
          rcases lt_trichotomy y (Classical.choose hex) with hlt | rfl | hgt
          · exfalso
            rcases mem_closure_potentialStrictSet_sdiff_cases h_irr hx₀ hy.1.1 hy.1.2 with
              ⟨h1, _, _⟩ | ⟨_, hsub_ioo, _⟩
            · linarith
            · exact hy₂_mem.1.2 (hsub_ioo ⟨hlt, hy₂_lt⟩)
          · rfl
          · exfalso
            rcases mem_closure_potentialStrictSet_sdiff_cases h_irr hx₀ hy₂_mem.1.1 hy₂_mem.1.2 with
              ⟨h1, _, _⟩ | ⟨_, hsub_ioo, _⟩
            · linarith
            · exact hy.1.2 (hsub_ioo ⟨hgt, hyx₀⟩)
        · refine Or.inl ?_
          have hex : ∃ y₁ ∈ E_null, x₀ < y₁ := ⟨y, hy, hx₀y⟩
          simp only [hex, ↓reduceDIte, Set.mem_singleton_iff]
          obtain ⟨hy₁_mem, hy₁_gt⟩ := Classical.choose_spec hex
          rcases lt_trichotomy y (Classical.choose hex) with hlt | rfl | hgt
          · exfalso
            rcases mem_closure_potentialStrictSet_sdiff_cases h_irr hx₀ hy₁_mem.1.1 hy₁_mem.1.2 with
              ⟨_, hsub_ioo, _⟩ | ⟨h1, _, _⟩
            · exact hy.1.2 (hsub_ioo ⟨hx₀y, hlt⟩)
            · linarith
          · rfl
          · exfalso
            rcases mem_closure_potentialStrictSet_sdiff_cases h_irr hx₀ hy.1.1 hy.1.2 with
              ⟨_, hsub_ioo, _⟩ | ⟨h1, _, _⟩
            · exact hy₁_mem.1.2 (hsub_ioo ⟨hy₁_gt, hgt⟩)
            · linarith
      refine measure_mono_null hsub_two (measure_union_null ?_ ?_)
      · by_cases hex : ∃ y₁ ∈ E_null, x₀ < y₁
        · simp only [hex, ↓reduceDIte]; exact (Classical.choose_spec hex).1.2
        · simp only [hex, ↓reduceDIte, measure_empty]
      · by_cases hex : ∃ y₂ ∈ E_null, y₂ < x₀
        · simp only [hex, ↓reduceDIte]; exact (Classical.choose_spec hex).1.2
        · simp only [hex, ↓reduceDIte, measure_empty]
    have hae_cl : ∀ᵐ y ∂ν, y ∈ closure I := by
      rw [ae_iff]; convert h_irr.measure_closure_compl_eq_zero
    have hae_nnull : ∀ᵐ y ∂ν, y ∉ E_null := by
      rw [ae_iff]; convert h_null_bd using 2; ext y; simp
    filter_upwards [hae_χLim, hae_cl, hae_nnull] with y hy_tend hy_cl hy_nnull
    by_cases hyI : y ∈ I
    · have h1 : Tendsto (fun n : ℕ ↦ ((forwardConvexComb s₁ w₁ χ₁ n y : ℝ) : EReal))
          atTop (𝓝 ((χ y : ℝ) : EReal)) :=
        (EReal.tendsto_coe.mpr (hw₁.tendsto (hχ_tend_I y hyI))).congr fun n ↦ by
          rw [forwardConvexComb_def, forwardConvexComb_apply]
      rw [tendsto_nhds_unique hy_tend h1]
      exact EReal.coe_ne_top _
    · have hy_nu : ν {y} ≠ 0 := fun h0 ↦ hy_nnull ⟨⟨hy_cl, hyI⟩, h0⟩
      obtain ⟨M, hM⟩ := h_atom_bd y ⟨hy_cl, hyI⟩ hy_nu
      have hle : χLim y ≤ (M : EReal) := by
        refine le_of_tendsto' hy_tend fun n ↦ EReal.coe_le_coe_iff.mpr ?_
        have h1 := hw₁.forwardConvexComb_le_apply (f₁ := χ₁) (f₂ := fun _ _ ↦ M)
          (fun k ↦ hM (r k)) n
        simpa only [congrFun (hw₁.forwardConvexComb_const (fun _ : ℝ ↦ M)) n] using h1
      exact fun htop ↦ EReal.coe_ne_top M (top_le_iff.mp (htop ▸ hle))
  let χ₂ : ℕ → ℝ → ℝ := forwardConvexComb s₁ w₁ χ₁
  let φ₂ : ℕ → ℝ → ℝ := forwardConvexComb s₁ w₁ φ₁
  let ψ₂ : ℕ → ℝ → ℝ := forwardConvexComb s₁ w₁ ψ₁
  let θ₂ : ℕ → Fin L → ℝ → ℝ := fun n l x ↦ ∑ i ∈ s₁ n, w₁ n i * θ₁ (n + i) l x
  have hfeas₂ : ∀ n : ℕ, IsRelaxedDualFeasible c μ ν (φ₂ n) (ψ₂ n) (θ₂ n) :=
    isRelaxedDualFeasible_forwardConvexComb hw₁ fun k ↦ hfeas₀ (r k)
  have hfeas₂_u : ∀ n : ℕ, Continuous (φ₂ n) ∧ Integrable (φ₂ n) μ ∧
      Continuous (ψ₂ n) ∧ Integrable (ψ₂ n) ν ∧
      (∀ l : Fin L, Continuous (θ₂ n l) ∧ Bornology.IsBounded (Set.range (θ₂ n l))) ∧
      (∀ (l : Fin L) (x y : ℝ), c l (x, y) ≤ φ₂ n x + ψ₂ n y + θ₂ n l x * (y - x)) := fun n ↦
    isRelaxedDualFeasible_iff.mp (hfeas₂ n)
  have hmin₂ : ∀ n : ℕ, (∫ x, φ₂ n x ∂μ) + (∫ y, ψ₂ n y ∂ν) ≤
      relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1) := by
    intro n
    rw [integral_forwardConvexComb s₁ w₁ (fun k ↦ (hfeas₀_u (r k)).2.1) n,
      integral_forwardConvexComb s₁ w₁ (fun k ↦ (hfeas₀_u (r k)).2.2.2.1) n]
    simp only [forwardConvexComb_def, smul_eq_mul, ← Finset.sum_add_distrib]
    calc ∑ i ∈ s₁ n, (w₁ n i * ∫ x, φ₁ (n + i) x ∂μ + w₁ n i * ∫ y, ψ₁ (n + i) y ∂ν)
        = ∑ i ∈ s₁ n, w₁ n i * ((∫ x, φ₁ (n + i) x ∂μ) + (∫ y, ψ₁ (n + i) y ∂ν)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i ∈ s₁ n, w₁ n i * (relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw₁.nonneg hi)
          have h1 := hmin₀ (r (n + i))
          have hle_idx : (n : ℝ) + 1 ≤ (r (n + i) : ℝ) + 1 := by
            have : n ≤ r (n + i) := (Nat.le_add_right n i).trans (hr_mono.id_le (n + i))
            exact_mod_cast Nat.add_le_add_right this 1
          have hdiv : 1 / ((r (n + i) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) hle_idx
          linarith
      _ = relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1) := by
          rw [← Finset.sum_mul, hw₁.sum_eq_one n, one_mul]
  have hχ₂_conv : ∀ n : ℕ, ConvexOn ℝ Set.univ (χ₂ n) :=
    hw₁.convexOn_forwardConvexComb convex_univ hχ₁_conv
  have hχ₂_cont : ∀ n : ℕ, Continuous (χ₂ n) := fun n ↦ by
    have h := (hχ₂_conv n).continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at h
  have hχ₂_nn : ∀ (n : ℕ) (y : ℝ), 0 ≤ χ₂ n y := fun n y ↦ by
    simp only [χ₂, forwardConvexComb_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw₁.nonneg hi) (hχ₁_nn (n + i) y)
  have hφ₂_le : ∀ (n : ℕ) (y : ℝ), -φ₂ n y ≤ χ₂ n y := fun n y ↦ by
    simp only [φ₂, χ₂, forwardConvexComb_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have := mul_le_mul_of_nonneg_left (hφ₀_le (r (n + i)) y) (hw₁.nonneg hi)
    linarith
  have hψ₂_ge : ∀ (n : ℕ) (y : ℝ), χ₂ n y ≤ ψ₂ n y := fun n y ↦ by
    simp only [χ₂, ψ₂, forwardConvexComb_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hψ₀_ge (r (n + i)) y) (hw₁.nonneg hi)
  have hχ₂_intμ : ∀ n : ℕ, Integrable (χ₂ n) μ :=
    integrable_forwardConvexComb s₁ w₁ fun k ↦ hχ₀_intμ (r k)
  have hχ₂_intν : ∀ n : ℕ, Integrable (χ₂ n) ν :=
    integrable_forwardConvexComb s₁ w₁ fun k ↦ hχ₀_intν (r k)
  have hχ₂_gap : ∀ n : ℕ, (∫ y, χ₂ n y ∂ν) - (∫ x, χ₂ n x ∂μ) ≤ C := by
    intro n
    rw [integral_forwardConvexComb s₁ w₁ (fun k ↦ hχ₀_intν (r k)) n,
      integral_forwardConvexComb s₁ w₁ (fun k ↦ hχ₀_intμ (r k)) n]
    simp only [forwardConvexComb_def, smul_eq_mul, ← Finset.sum_sub_distrib]
    calc ∑ i ∈ s₁ n, (w₁ n i * ∫ y, χ₁ (n + i) y ∂ν - w₁ n i * ∫ x, χ₁ (n + i) x ∂μ)
        = ∑ i ∈ s₁ n, w₁ n i * ((∫ y, χ₁ (n + i) y ∂ν) - (∫ x, χ₁ (n + i) x ∂μ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i ∈ s₁ n, w₁ n i * C := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hχ₀_gap (r (n + i))) (hw₁.nonneg hi)
      _ = C := by rw [← Finset.sum_mul, hw₁.sum_eq_one n, one_mul]
  let f_μ : ℕ → ℝ → ℝ := fun n x ↦ χ₂ n x + φ₂ n x
  let g_ν : ℕ → ℝ → ℝ := fun n y ↦ ψ₂ n y - χ₂ n y
  let C₁ : ℝ := max (relaxedPrimalValue c μ ν + 1) 0
  have hf_μ_int : ∀ n : ℕ, Integrable (f_μ n) μ := fun n ↦ (hχ₂_intμ n).add (hfeas₂_u n).2.1
  have hg_ν_int : ∀ n : ℕ, Integrable (g_ν n) ν := fun n ↦ (hfeas₂_u n).2.2.2.1.sub (hχ₂_intν n)
  have hf_μ_bdd : ∀ n : ℕ, ∫ x, |f_μ n x| ∂μ ≤ C₁ := by
    intro n
    have hnn_f : ∀ x : ℝ, 0 ≤ f_μ n x := fun x ↦ by dsimp only [f_μ]; linarith [hφ₂_le n x]
    have hnn_g : ∀ y : ℝ, 0 ≤ g_ν n y := fun y ↦ by dsimp only [g_ν]; linarith [hψ₂_ge n y]
    have h1 : ∫ x, |f_μ n x| ∂μ = (∫ x, χ₂ n x ∂μ) + (∫ x, φ₂ n x ∂μ) := by
      simp_rw [abs_of_nonneg (hnn_f _)]
      exact integral_add (hχ₂_intμ n) (hfeas₂_u n).2.1
    have h2 : 0 ≤ (∫ y, ψ₂ n y ∂ν) - (∫ y, χ₂ n y ∂ν) := by
      have := integral_nonneg (μ := ν) (Pi.le_def.mpr hnn_g)
      rwa [integral_sub (hfeas₂_u n).2.2.2.1 (hχ₂_intν n)] at this
    have h3 : 0 ≤ (∫ y, χ₂ n y ∂ν) - (∫ x, χ₂ n x ∂μ) :=
      sub_nonneg.mpr (h_irr.convexOrder.integral_le (hχ₂_conv n) (hχ₂_cont n)
        (hχ₂_intμ n) (hχ₂_intν n))
    have h4 : (∫ x, φ₂ n x ∂μ) + (∫ y, ψ₂ n y ∂ν) ≤ relaxedPrimalValue c μ ν + 1 := by
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [hmin₂ n]
    dsimp only [C₁]
    linarith [le_max_left (relaxedPrimalValue c μ ν + 1) 0]
  have hg_ν_bdd : ∀ n : ℕ, ∫ y, |g_ν n y| ∂ν ≤ C₁ := by
    intro n
    have hnn_f : ∀ x : ℝ, 0 ≤ f_μ n x := fun x ↦ by dsimp only [f_μ]; linarith [hφ₂_le n x]
    have hnn_g : ∀ y : ℝ, 0 ≤ g_ν n y := fun y ↦ by dsimp only [g_ν]; linarith [hψ₂_ge n y]
    have h1 : 0 ≤ (∫ x, χ₂ n x ∂μ) + (∫ x, φ₂ n x ∂μ) := by
      have := integral_nonneg (μ := μ) (Pi.le_def.mpr hnn_f)
      rwa [integral_add (hχ₂_intμ n) (hfeas₂_u n).2.1] at this
    have h2 : ∫ y, |g_ν n y| ∂ν = (∫ y, ψ₂ n y ∂ν) - (∫ y, χ₂ n y ∂ν) := by
      simp_rw [abs_of_nonneg (hnn_g _)]
      exact integral_sub (hfeas₂_u n).2.2.2.1 (hχ₂_intν n)
    have h3 : 0 ≤ (∫ y, χ₂ n y ∂ν) - (∫ x, χ₂ n x ∂μ) :=
      sub_nonneg.mpr (h_irr.convexOrder.integral_le (hχ₂_conv n) (hχ₂_cont n)
        (hχ₂_intμ n) (hχ₂_intν n))
    have h4 : (∫ x, φ₂ n x ∂μ) + (∫ y, ψ₂ n y ∂ν) ≤ relaxedPrimalValue c μ ν + 1 := by
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [hmin₂ n]
    dsimp only [C₁]
    linarith [le_max_left (relaxedPrimalValue c μ ν + 1) 0]
  obtain ⟨s₂, w₂, fLim, gLim, hw₂, _, _, _, _, _, _, hae_fLim, hae_gLim⟩ :=
    exists_forwardConvexWeightSeq_ae_tendsto_pair_of_l1_bounded
      hf_μ_int hf_μ_bdd hg_ν_int hg_ν_bdd
  let χₙ : ℕ → ℝ → ℝ := forwardConvexComb s₂ w₂ χ₂
  let φₙ : ℕ → ℝ → ℝ := forwardConvexComb s₂ w₂ φ₂
  let ψₙ : ℕ → ℝ → ℝ := forwardConvexComb s₂ w₂ ψ₂
  let θₙ : ℕ → Fin L → ℝ → ℝ := fun n l x ↦ ∑ i ∈ s₂ n, w₂ n i * θ₂ (n + i) l x
  have hfeasₙ : ∀ n : ℕ, IsRelaxedDualFeasible c μ ν (φₙ n) (ψₙ n) (θₙ n) :=
    isRelaxedDualFeasible_forwardConvexComb hw₂ hfeas₂
  have hfeasₙ_u : ∀ n : ℕ, Continuous (φₙ n) ∧ Integrable (φₙ n) μ ∧
      Continuous (ψₙ n) ∧ Integrable (ψₙ n) ν ∧
      (∀ l : Fin L, Continuous (θₙ n l) ∧ Bornology.IsBounded (Set.range (θₙ n l))) ∧
      (∀ (l : Fin L) (x y : ℝ), c l (x, y) ≤ φₙ n x + ψₙ n y + θₙ n l x * (y - x)) := fun n ↦
    isRelaxedDualFeasible_iff.mp (hfeasₙ n)
  have hminₙ : ∀ n : ℕ, (∫ x, φₙ n x ∂μ) + (∫ y, ψₙ n y ∂ν) ≤
      relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1) := by
    intro n
    rw [integral_forwardConvexComb s₂ w₂ (fun k ↦ (hfeas₂_u k).2.1) n,
      integral_forwardConvexComb s₂ w₂ (fun k ↦ (hfeas₂_u k).2.2.2.1) n]
    simp only [forwardConvexComb_def, smul_eq_mul, ← Finset.sum_add_distrib]
    calc ∑ i ∈ s₂ n, (w₂ n i * ∫ x, φ₂ (n + i) x ∂μ + w₂ n i * ∫ y, ψ₂ (n + i) y ∂ν)
        = ∑ i ∈ s₂ n, w₂ n i * ((∫ x, φ₂ (n + i) x ∂μ) + (∫ y, ψ₂ (n + i) y ∂ν)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i ∈ s₂ n, w₂ n i * (relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw₂.nonneg hi)
          have h1 := hmin₂ (n + i)
          have hle_idx : (n : ℝ) + 1 ≤ (↑(n + i) : ℝ) + 1 := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
          have hdiv : 1 / ((↑(n + i) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) hle_idx
          linarith
      _ = relaxedPrimalValue c μ ν + 1 / ((n : ℝ) + 1) := by
          rw [← Finset.sum_mul, hw₂.sum_eq_one n, one_mul]
  have hχₙ_conv : ∀ n : ℕ, ConvexOn ℝ Set.univ (χₙ n) :=
    hw₂.convexOn_forwardConvexComb convex_univ hχ₂_conv
  have hχₙ_cont : ∀ n : ℕ, Continuous (χₙ n) :=
    continuous_forwardConvexComb s₂ w₂ hχ₂_cont
  have hχₙ_nn : ∀ (n : ℕ) (y : ℝ), 0 ≤ χₙ n y := fun n y ↦ by
    simp only [χₙ, forwardConvexComb_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw₂.nonneg hi) (hχ₂_nn (n + i) y)
  have hφₙ_le : ∀ (n : ℕ) (y : ℝ), -φₙ n y ≤ χₙ n y := fun n y ↦ by
    simp only [φₙ, χₙ, forwardConvexComb_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have := mul_le_mul_of_nonneg_left (hφ₂_le (n + i) y) (hw₂.nonneg hi)
    linarith
  have hψₙ_ge : ∀ (n : ℕ) (y : ℝ), χₙ n y ≤ ψₙ n y := fun n y ↦ by
    simp only [χₙ, ψₙ, forwardConvexComb_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hψ₂_ge (n + i) y) (hw₂.nonneg hi)
  have hχₙ_intμ : ∀ n : ℕ, Integrable (χₙ n) μ := integrable_forwardConvexComb s₂ w₂ hχ₂_intμ
  have hχₙ_intν : ∀ n : ℕ, Integrable (χₙ n) ν := integrable_forwardConvexComb s₂ w₂ hχ₂_intν
  have hχₙ_gap : ∀ n : ℕ, (∫ y, χₙ n y ∂ν) - (∫ x, χₙ n x ∂μ) ≤ C := by
    intro n
    rw [integral_forwardConvexComb s₂ w₂ hχ₂_intν n,
      integral_forwardConvexComb s₂ w₂ hχ₂_intμ n]
    simp only [forwardConvexComb_def, smul_eq_mul, ← Finset.sum_sub_distrib]
    calc ∑ i ∈ s₂ n, (w₂ n i * ∫ y, χ₂ (n + i) y ∂ν - w₂ n i * ∫ x, χ₂ (n + i) x ∂μ)
        = ∑ i ∈ s₂ n, w₂ n i * ((∫ y, χ₂ (n + i) y ∂ν) - (∫ x, χ₂ (n + i) x ∂μ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i ∈ s₂ n, w₂ n i * C := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hχ₂_gap (n + i)) (hw₂.nonneg hi)
      _ = C := by rw [← Finset.sum_mul, hw₂.sum_eq_one n, one_mul]
  have hχₙ_tend_I : ∀ y ∈ I, Tendsto (fun n : ℕ ↦ χₙ n y) atTop (𝓝 (χ y)) := fun y hy ↦
    (hw₂.tendsto (hw₁.tendsto (hχ_tend_I y hy))).congr fun n ↦ by
      simp only [χₙ, χ₂, forwardConvexComb_apply, forwardConvexComb_def]
  let χ_ν : ℝ → ℝ := fun y ↦ (χLim y).toReal
  have hae_χₙ_ν : ∀ᵐ y ∂ν, Tendsto (fun n : ℕ ↦ χₙ n y) atTop (𝓝 (χ_ν y)) := by
    filter_upwards [hae_χLim, hae_χLim_ne_top] with y hy_t hy_nt
    have hnbot : χLim y ≠ ⊥ := fun hbot ↦
      not_lt_of_ge (hbot ▸ hχLim_nn y) EReal.bot_lt_zero
    have hcoe : (((χLim y).toReal : ℝ) : EReal) = χLim y := EReal.coe_toReal hy_nt hnbot
    rw [← hcoe, EReal.tendsto_coe] at hy_t
    exact (hw₂.tendsto hy_t).congr fun n ↦ by
      simp only [χₙ, χ₂, forwardConvexComb_apply, forwardConvexComb_def]
  have hae_φₙ_μ : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ φₙ n x) atTop (𝓝 (fLim x - χ x)) := by
    filter_upwards [hae_fLim, h_irr.ae_mem_potentialStrictSet] with x hx_f hxI
    have hsub := hx_f.sub (hχₙ_tend_I x hxI)
    refine hsub.congr fun n ↦ ?_
    simp only [φₙ, χₙ, f_μ, forwardConvexComb_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hae_ψₙ_ν : ∀ᵐ y ∂ν, Tendsto (fun n : ℕ ↦ ψₙ n y) atTop (𝓝 (gLim y + χ_ν y)) := by
    filter_upwards [hae_gLim, hae_χₙ_ν] with y hy_g hy_χ
    have hadd := hy_g.add hy_χ
    refine hadd.congr fun n ↦ ?_
    simp only [ψₙ, χₙ, g_ν, forwardConvexComb_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  let φ_raw : ℝ → ℝ := fun x ↦ (limsup (fun n : ℕ ↦ (φₙ n x : EReal)) atTop).toReal
  let ψ_raw : ℝ → ℝ := fun y ↦ (limsup (fun n : ℕ ↦ (ψₙ n y : EReal)) atTop).toReal
  have hφ_raw_meas : Measurable φ_raw :=
    (Measurable.limsup fun n ↦ (hfeasₙ_u n).1.measurable.coe_real_ereal).ereal_toReal
  have hψ_raw_meas : Measurable ψ_raw :=
    (Measurable.limsup fun n ↦ (hfeasₙ_u n).2.2.1.measurable.coe_real_ereal).ereal_toReal
  let B_φ : Set ℝ := ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N,
    {x : ℝ | |φₙ n x - φ_raw x| < 1 / ((k : ℝ) + 1)}
  have hB_φ_meas : MeasurableSet B_φ :=
    MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt ((hfeasₙ_u n).1.measurable.sub hφ_raw_meas).norm measurable_const
  have hB_φ_iff : ∀ x : ℝ, x ∈ B_φ ↔ Tendsto (fun n : ℕ ↦ φₙ n x) atTop (𝓝 (φ_raw x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    simp only [B_φ, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Real.dist_eq]
    constructor
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
      linarith
    · intro h k
      obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun n hn ↦ hN n hn⟩
  let A_φ : Set ℝ := B_φ ∩ I
  have hA_φ_meas : MeasurableSet A_φ := hB_φ_meas.inter h_irr.isOpen.measurableSet
  have hA_φ_null : μ A_φᶜ = 0 := by
    rw [Set.compl_inter]
    refine measure_union_null ?_ h_irr.measure_compl_eq_zero
    have h_ae : ∀ᵐ x ∂μ, x ∈ B_φ := by
      filter_upwards [hae_φₙ_μ] with x hx
      rw [hB_φ_iff]
      have hlim_eq : φ_raw x = fLim x - χ x := by
        have h1 := (EReal.tendsto_coe.mpr hx).limsup_eq
        dsimp only [φ_raw]; rw [h1, EReal.toReal_coe]
      rwa [hlim_eq]
    rwa [ae_iff] at h_ae
  let B_ψ : Set ℝ := ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N,
    {y : ℝ | |ψₙ n y - ψ_raw y| < 1 / ((k : ℝ) + 1)}
  let B_χ : Set ℝ := ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N,
    {y : ℝ | |χₙ n y - χ_ν y| < 1 / ((k : ℝ) + 1)}
  have hB_ψ_meas : MeasurableSet B_ψ :=
    MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt ((hfeasₙ_u n).2.2.1.measurable.sub hψ_raw_meas).norm measurable_const
  have hB_χ_meas : MeasurableSet B_χ :=
    MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt
          ((continuous_forwardConvexComb s₂ w₂ hχ₂_cont n).measurable.sub
            hχLim_meas.ereal_toReal).norm measurable_const
  have hB_ψ_iff : ∀ y : ℝ, y ∈ B_ψ ↔ Tendsto (fun n : ℕ ↦ ψₙ n y) atTop (𝓝 (ψ_raw y)) := by
    intro y
    rw [Metric.tendsto_atTop]
    simp only [B_ψ, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Real.dist_eq]
    constructor
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
      linarith
    · intro h k
      obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun n hn ↦ hN n hn⟩
  have hB_χ_iff : ∀ y : ℝ, y ∈ B_χ ↔ Tendsto (fun n : ℕ ↦ χₙ n y) atTop (𝓝 (χ_ν y)) := by
    intro y
    rw [Metric.tendsto_atTop]
    simp only [B_χ, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Real.dist_eq]
    constructor
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
      linarith
    · intro h k
      obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun n hn ↦ hN n hn⟩
  let A_ψ : Set ℝ := B_ψ ∩ B_χ
  have hA_ψ_meas : MeasurableSet A_ψ := hB_ψ_meas.inter hB_χ_meas
  have hA_ψ_null : ν A_ψᶜ = 0 := by
    rw [Set.compl_inter]
    refine measure_union_null ?_ ?_
    · have h_ae : ∀ᵐ y ∂ν, y ∈ B_ψ := by
        filter_upwards [hae_ψₙ_ν] with y hy
        rw [hB_ψ_iff]
        have hlim_eq : ψ_raw y = gLim y + χ_ν y := by
          have h1 := (EReal.tendsto_coe.mpr hy).limsup_eq
          dsimp only [ψ_raw]; rw [h1, EReal.toReal_coe]
        rwa [hlim_eq]
      rwa [ae_iff] at h_ae
    · have h_ae : ∀ᵐ y ∂ν, y ∈ B_χ := by
        filter_upwards [hae_χₙ_ν] with y hy
        rwa [hB_χ_iff]
      rwa [ae_iff] at h_ae
  have hA_ψ_nonempty : A_ψ.Nonempty := by
    by_contra h_emp
    rw [Set.not_nonempty_iff_eq_empty] at h_emp
    have h1 : ν Set.univ = 0 := by rw [← Set.compl_empty, ← h_emp]; exact hA_ψ_null
    rw [measure_univ] at h1
    exact one_ne_zero h1
  let φ : ℝ → EReal := fun x ↦ if x ∈ A_φ then (φ_raw x : EReal) else ⊤
  let ψ : ℝ → EReal := fun y ↦ if y ∈ A_ψ then (ψ_raw y : EReal) else ⊤
  have hφ_meas : Measurable φ := (hφ_raw_meas.coe_real_ereal).ite hA_φ_meas measurable_const
  have hψ_meas : Measurable ψ := (hψ_raw_meas.coe_real_ereal).ite hA_ψ_meas measurable_const
  let g : Fin L → ℝ → ℝ → EReal := fun l x y ↦
    if ψ y = ⊤ then ⊤ else (((ψ y).toReal - c l (x, y) : ℝ) : EReal)
  let H : Fin L → ℝ → ℝ → EReal := fun l x y ↦ Convex.lscConvexEnvelope1D (g l x) y
  let θ : Fin L → ℝ → ℝ := fun l x ↦
    if x ∈ A_φ then
      -limUnder atTop (fun n : ℕ ↦ ((n : ℝ) + 1) *
        ((H l x (x + 1 / ((n : ℝ) + 1))).toReal - (H l x x).toReal))
    else 0
  have hH_meas : ∀ l : Fin L, Measurable (fun p : ℝ × ℝ ↦ H l p.1 p.2) := fun l ↦
    measurable_lscConvexEnvelope1D_sub_cost c hc_cont hA_ψ_nonempty
      (fun y hy ↦ by dsimp only [ψ]; simp only [hy, ↓reduceIte])
      (fun y hy ↦ by dsimp only [ψ]; simp only [hy, ↓reduceIte, ne_eq, EReal.coe_ne_top,
        not_false_eq_true]) l
  have hsubgrad : ∀ (l : Fin L) {x : ℝ}, x ∈ A_φ →
      (∀ y : ℝ, ((c l (x, y) : ℝ) : EReal) ≤
        φ x + ψ y + ((θ l x * (y - x) : ℝ) : EReal)) ∧
      Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1) *
        ((H l x (x + 1 / ((n : ℝ) + 1))).toReal - (H l x x).toReal))) atTop (𝓝 (θ l x)) := by
    intro l x hxA
    have hxI : x ∈ I := hxA.2
    have hφx_tend : Tendsto (fun n : ℕ ↦ φₙ n x) atTop (𝓝 (φ_raw x)) := (hB_φ_iff x).mp hxA.1
    have hlt_ex : (Set.Iio x ∩ A_ψ).Nonempty := by
      have hpos : 0 < ν (Set.Iio x ∩ A_ψ) := by
        have hpos₀ := h_irr.measure_Iio_pos_of_mem hxI
        have hdiff : ν (Set.Iio x \ A_ψ) = 0 :=
          measure_mono_null (Set.sdiff_subset_compl _ _) hA_ψ_null
        have heq : ν (Set.Iio x) = ν (Set.Iio x ∩ A_ψ) + ν (Set.Iio x \ A_ψ) :=
          (measure_inter_add_sdiff (Set.Iio x) hA_ψ_meas).symm
        rw [hdiff, add_zero] at heq
        rwa [← heq]
      by_contra h_emp
      rw [Set.not_nonempty_iff_eq_empty] at h_emp
      rw [h_emp, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    have hgt_ex : (Set.Ioi x ∩ A_ψ).Nonempty := by
      have hpos : 0 < ν (Set.Ioi x ∩ A_ψ) := by
        have hpos₀ := h_irr.measure_Ioi_pos_of_mem hxI
        have hdiff : ν (Set.Ioi x \ A_ψ) = 0 :=
          measure_mono_null (Set.sdiff_subset_compl _ _) hA_ψ_null
        have heq : ν (Set.Ioi x) = ν (Set.Ioi x ∩ A_ψ) + ν (Set.Ioi x \ A_ψ) :=
          (measure_inter_add_sdiff (Set.Ioi x) hA_ψ_meas).symm
        rw [hdiff, add_zero] at heq
        rwa [← heq]
      by_contra h_emp
      rw [Set.not_nonempty_iff_eq_empty] at h_emp
      rw [h_emp, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨t₁, ht₁_lt, ht₁_ψ⟩ := hlt_ex
    obtain ⟨t₂, ht₂_gt, ht₂_ψ⟩ := hgt_ex
    rw [Set.mem_Iio] at ht₁_lt
    rw [Set.mem_Ioi] at ht₂_gt
    have hψt₁_tend : Tendsto (fun n : ℕ ↦ ψₙ n t₁) atTop (𝓝 (ψ_raw t₁)) :=
      (hB_ψ_iff t₁).mp ht₁_ψ.1
    have hψt₂_tend : Tendsto (fun n : ℕ ↦ ψₙ n t₂) atTop (𝓝 (ψ_raw t₂)) :=
      (hB_ψ_iff t₂).mp ht₂_ψ.1
    have hθ_bdd : ∃ M_θ : ℝ, 0 ≤ M_θ ∧ ∀ n : ℕ, |θₙ n l x| ≤ M_θ := by
      obtain ⟨M₁, hM₁⟩ := ((hφx_tend.add hψt₁_tend).cauchySeq.isBounded_range).exists_norm_le
      obtain ⟨M₂, hM₂⟩ := ((hφx_tend.add hψt₂_tend).cauchySeq.isBounded_range).exists_norm_le
      let B_hi : ℝ := (M₁ - c l (x, t₁)) / (x - t₁)
      let B_lo : ℝ := (c l (x, t₂) - M₂) / (t₂ - x)
      refine ⟨max (|B_hi|) (|B_lo|), le_trans (abs_nonneg _) (le_max_left _ _), fun n ↦ ?_⟩
      rw [abs_le]
      have h1_le : φₙ n x + ψₙ n t₁ ≤ M₁ := by
        have h := hM₁ (φₙ n x + ψₙ n t₁) (Set.mem_range_self n)
        rw [Real.norm_eq_abs] at h; exact (le_abs_self _).trans h
      have h2_le : φₙ n x + ψₙ n t₂ ≤ M₂ := by
        have h := hM₂ (φₙ n x + ψₙ n t₂) (Set.mem_range_self n)
        rw [Real.norm_eq_abs] at h; exact (le_abs_self _).trans h
      have hfeas_t₁ := (hfeasₙ_u n).2.2.2.2.2 l x t₁
      have hfeas_t₂ := (hfeasₙ_u n).2.2.2.2.2 l x t₂
      have hupper : θₙ n l x ≤ B_hi := by
        dsimp only [B_hi]
        rw [le_div_iff₀ (sub_pos.mpr ht₁_lt)]
        have hid : θₙ n l x * (x - t₁) = -(θₙ n l x * (t₁ - x)) := by ring
        linarith
      have hlower : B_lo ≤ θₙ n l x := by
        dsimp only [B_lo]
        rw [div_le_iff₀ (sub_pos.mpr ht₂_gt)]
        linarith
      exact ⟨(le_trans (neg_le_neg (le_max_right _ _)) (neg_abs_le B_lo)).trans hlower,
        hupper.trans ((le_abs_self B_hi).trans (le_max_left _ _))⟩
    obtain ⟨M_θ, _, hM_θ⟩ := hθ_bdd
    obtain ⟨h₀, _, σ, hσ_mono, hσ_tend⟩ := isCompact_Icc.tendsto_subseq
      (fun n ↦ abs_le.mp (hM_θ n))
    have hminor₀ : ∀ t : ℝ, (((-h₀) * t + (h₀ * x - φ_raw x) : ℝ) : EReal) ≤ g l x t := by
      intro t
      dsimp only [g, ψ]
      by_cases htA : t ∈ A_ψ
      · simp only [htA, ↓reduceIte, EReal.coe_ne_top, EReal.toReal_coe, EReal.coe_le_coe_iff]
        have hψt_tend : Tendsto (fun n : ℕ ↦ ψₙ n t) atTop (𝓝 (ψ_raw t)) :=
          (hB_ψ_iff t).mp htA.1
        have hrhs : Tendsto (fun k : ℕ ↦
            φₙ (σ k) x + ψₙ (σ k) t + θₙ (σ k) l x * (t - x)) atTop
            (𝓝 (φ_raw x + ψ_raw t + h₀ * (t - x))) :=
          ((hφx_tend.comp hσ_mono.tendsto_atTop).add
            (hψt_tend.comp hσ_mono.tendsto_atTop)).add
            (hσ_tend.mul tendsto_const_nhds)
        have hle_lim : c l (x, t) ≤ φ_raw x + ψ_raw t + h₀ * (t - x) :=
          ge_of_tendsto' hrhs fun k ↦ (hfeasₙ_u (σ k)).2.2.2.2.2 l x t
        linarith
      · simp only [htA, ↓reduceIte, le_top]
    have htop_Ioo : ∀ y ∈ Set.Ioo t₁ t₂, H l x y ≠ ⊤ := by
      intro y hy
      have ht₁₂ : 0 < t₂ - t₁ := by linarith
      let α : ℝ := (t₂ - y) / (t₂ - t₁)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hy.2.le) ht₁₂.le
      have h1α0 : 0 ≤ 1 - α := by
        have : α ≤ 1 := (div_le_one ht₁₂).mpr (by linarith [hy.1]); linarith
      have hy_eq : α * t₁ + (1 - α) * t₂ = y := by
        dsimp only [α]; field_simp [ht₁₂.ne']; ring
      have hgt₁ : g l x t₁ = ((ψ_raw t₁ - c l (x, t₁) : ℝ) : EReal) := by
        dsimp only [g, ψ]; simp only [ht₁_ψ, ↓reduceIte, EReal.coe_ne_top, EReal.toReal_coe]
      have hgt₂ : g l x t₂ = ((ψ_raw t₂ - c l (x, t₂) : ℝ) : EReal) := by
        dsimp only [g, ψ]; simp only [ht₂_ψ, ↓reduceIte, EReal.coe_ne_top, EReal.toReal_coe]
      have hub : H l x y ≤
          ((α * (ψ_raw t₁ - c l (x, t₁)) + (1 - α) * (ψ_raw t₂ - c l (x, t₂)) : ℝ) : EReal) := by
        dsimp only [H]
        rw [Convex.lscConvexEnvelope1D_apply]
        refine sSup_le ?_
        rintro _ ⟨a, b, hmin, rfl⟩
        rw [EReal.coe_le_coe_iff]
        have ha₁ : a * t₁ + b ≤ ψ_raw t₁ - c l (x, t₁) :=
          EReal.coe_le_coe_iff.mp ((hmin t₁).trans_eq hgt₁)
        have ha₂ : a * t₂ + b ≤ ψ_raw t₂ - c l (x, t₂) :=
          EReal.coe_le_coe_iff.mp ((hmin t₂).trans_eq hgt₂)
        have hlin : a * y + b = α * (a * t₁ + b) + (1 - α) * (a * t₂ + b) := by
          calc a * y + b = a * (α * t₁ + (1 - α) * t₂) + (α + (1 - α)) * b := by rw [hy_eq]; ring
            _ = α * (a * t₁ + b) + (1 - α) * (a * t₂ + b) := by ring
        rw [hlin]
        exact add_le_add (mul_le_mul_of_nonneg_left ha₁ hα0) (mul_le_mul_of_nonneg_left ha₂ h1α0)
      exact fun htop ↦ EReal.coe_ne_top _ (top_le_iff.mp (htop ▸ hub))
    obtain ⟨m, hm_sub, hm_tend⟩ := lscConvexEnvelope1D_subgradient_at_interior ht₁_lt ht₂_gt
      ⟨-h₀, h₀ * x - φ_raw x, hminor₀⟩ htop_Ioo
    have hlim_eq : limUnder atTop (fun n : ℕ ↦ ((n : ℝ) + 1) *
        ((H l x (x + 1 / ((n : ℝ) + 1))).toReal - (H l x x).toReal)) = m :=
      hm_tend.limUnder_eq
    have hθ_eq : θ l x = -m := by
      dsimp only [θ]; simp only [hxA, ↓reduceIte, hlim_eq]
    refine ⟨fun y ↦ ?_, by rw [hθ_eq]; exact hm_tend.neg⟩
    have hle_g := hm_sub y
    have hbot_x : H l x x ≠ ⊥ := by
      intro hbot
      have h1 := (Convex.affine_le_lscConvexEnvelope1D hminor₀ x).trans_eq hbot
      exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
    have htop_x : H l x x ≠ ⊤ := htop_Ioo x ⟨ht₁_lt, ht₂_gt⟩
    have hcoe_x : (((H l x x).toReal : ℝ) : EReal) = H l x x := EReal.coe_toReal htop_x hbot_x
    have hφ_le_Hx : -φ_raw x ≤ (H l x x).toReal := by
      rw [← EReal.coe_le_coe_iff, hcoe_x]
      have h1 := Convex.affine_le_lscConvexEnvelope1D hminor₀ x
      have hid : (-h₀) * x + (h₀ * x - φ_raw x) = -φ_raw x := by ring
      rwa [hid] at h1
    dsimp only [φ, ψ, g] at hle_g ⊢
    simp only [hxA, ↓reduceIte]
    by_cases hyA : y ∈ A_ψ
    · simp only [hyA, ↓reduceIte, EReal.coe_ne_top, EReal.toReal_coe, ← EReal.coe_add,
        EReal.coe_le_coe_iff, hθ_eq] at hle_g ⊢
      linarith
    · simp only [hyA, ↓reduceIte, EReal.coe_add_top, EReal.top_add_coe, le_top]
  have hθ_meas : ∀ l : Fin L, Measurable (θ l) := by
    intro l
    let S : ℕ → ℝ → ℝ := fun n x ↦ if x ∈ A_φ then
      -(((n : ℝ) + 1) * ((H l x (x + 1 / ((n : ℝ) + 1))).toReal - (H l x x).toReal)) else 0
    have hS_meas : ∀ n : ℕ, Measurable (S n) := fun n ↦ by
      have h1 : Measurable (fun x : ℝ ↦ (H l x (x + 1 / ((n : ℝ) + 1))).toReal) :=
        ((hH_meas l).comp
          (measurable_id.prodMk (measurable_id.add measurable_const))).ereal_toReal
      have h2 : Measurable (fun x : ℝ ↦ (H l x x).toReal) :=
        ((hH_meas l).comp (measurable_id.prodMk measurable_id)).ereal_toReal
      dsimp only [S]
      exact (measurable_const.mul (h1.sub h2)).neg.ite hA_φ_meas measurable_const
    refine measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
    dsimp only [S]
    by_cases hxA : x ∈ A_φ
    · simp only [hxA, ↓reduceIte]
      exact (hsubgrad l hxA).2
    · simp only [hxA, ↓reduceIte]
      dsimp only [θ]; simp only [hxA, ↓reduceIte]
      exact tendsto_const_nhds
  refine ⟨φ, ψ, θ, ?_⟩
  rw [hasDualApproximantLimits_iff]
  refine ⟨φₙ, ψₙ, θₙ, χₙ, χ, χ_ν, A_φ, A_ψ, cI, dI, MI, C,
    hC_nn, hfeasₙ, hminₙ, hχₙ_conv, hχₙ_nn, hφₙ_le, hψₙ_ge, hχₙ_intμ, hχₙ_intν, hχₙ_gap,
    hA_φ_meas, fun _ hx ↦ hx.2, hA_φ_null, hA_ψ_meas, hA_ψ_null,
    hφ_meas, fun x ↦ by dsimp only [φ]; split_ifs <;> simp,
    fun x hx ↦ by dsimp only [φ]; simp only [hx, ↓reduceIte],
    fun x hx ↦ ⟨by dsimp only [φ]; simp only [hx, ↓reduceIte, ne_eq, EReal.coe_ne_top,
        not_false_eq_true],
      by dsimp only [φ]; simp only [hx, ↓reduceIte, EReal.toReal_coe]; exact (hB_φ_iff x).mp hx.1⟩,
    hψ_meas, fun y ↦ by dsimp only [ψ]; split_ifs <;> simp,
    fun y hy ↦ by dsimp only [ψ]; simp only [hy, ↓reduceIte],
    fun y hy ↦ ⟨by dsimp only [ψ]; simp only [hy, ↓reduceIte, ne_eq, EReal.coe_ne_top,
        not_false_eq_true],
      by dsimp only [ψ]; simp only [hy, ↓reduceIte, EReal.toReal_coe]; exact (hB_ψ_iff y).mp hy.1⟩,
    hχₙ_tend_I, fun y hy ↦ (hB_χ_iff y).mp hy.2,
    fun y hy ↦ ⟨ge_of_tendsto' ((hB_χ_iff y).mp hy.2) (fun n ↦ hχₙ_nn n y),
      by
        dsimp only [ψ]; simp only [hy, ↓reduceIte, EReal.toReal_coe]
        exact le_of_tendsto_of_tendsto' ((hB_χ_iff y).mp hy.2) ((hB_ψ_iff y).mp hy.1)
          (fun n ↦ hψₙ_ge n y)⟩,
    fun x hx ↦ ⟨ge_of_tendsto' (hχₙ_tend_I x hx.2) (fun n ↦ hχₙ_nn n x),
      by
        dsimp only [φ]; simp only [hx, ↓reduceIte, EReal.toReal_coe]
        exact le_of_tendsto_of_tendsto' (hχₙ_tend_I x hx.2).neg ((hB_φ_iff x).mp hx.1)
          (fun n ↦ by linarith [hφₙ_le n x])⟩,
    hcd, hsub_I, hunion_I, hMI0,
    fun k n y hy ↦ by
      simp only [χₙ, χ₂, forwardConvexComb_apply, smul_eq_mul]
      calc ∑ i ∈ s₂ n, w₂ n i * ∑ j ∈ s₁ (n + i), w₁ (n + i) j * χ₁ ((n + i) + j) y
          ≤ ∑ i ∈ s₂ n, w₂ n i * ∑ j ∈ s₁ (n + i), w₁ (n + i) j * MI k := by
            refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw₂.nonneg hi)
            exact Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_left (hMI k (r ((n + i) + j)) y hy) (hw₁.nonneg hj)
        _ = ∑ i ∈ s₂ n, w₂ n i * ((∑ j ∈ s₁ (n + i), w₁ (n + i) j) * MI k) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
        _ = ∑ i ∈ s₂ n, w₂ n i * MI k :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hw₁.sum_eq_one, one_mul]
        _ = (∑ i ∈ s₂ n, w₂ n i) * MI k := (Finset.sum_mul _ _ _).symm
        _ = MI k := by rw [hw₂.sum_eq_one, one_mul],
    hθ_meas,
    fun l x y ↦ by
      by_cases hxA : x ∈ A_φ
      · exact (hsubgrad l hxA).1 y
      · dsimp only [φ]
        simp only [hxA, ↓reduceIte]
        have hψ_bot : ψ y ≠ ⊥ := by dsimp only [ψ]; split_ifs <;> simp
        rw [EReal.top_add_of_ne_bot hψ_bot, EReal.top_add_coe]
        exact le_top⟩

end Papers.arxiv_2310_14473
