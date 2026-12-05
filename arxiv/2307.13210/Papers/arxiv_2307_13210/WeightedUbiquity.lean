module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain and Benjamin Ward,
   "Weighted Twisted Inhomogeneous Diophantine Approximation", arXiv:2307.13210,
   https://arxiv.org/abs/2307.13210 (published in Nonlinearity, 2024-10-28,
   DOI: https://doi.org/10.1088/1361-6544/ad871b). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (and formalization
   discrepancies documented in README.md#formalization-notes); no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13210.Transference
public import PaperLib.MeasureTheory.Covering.RectangleUbiquity
public import Mathlib.Data.Nat.Nth

/-!
# Weighted Local Ubiquity Along Return Levels and Dyadic Shells

Formalization of Section 3.1 (and the dyadic-separation ubiquity framework used in Sections 3.2
and 3.3) of Mumtaz Hussain and Benjamin Ward,
*Weighted Twisted Inhomogeneous Diophantine Approximation* (`arXiv:2307.13210`):

1. Boundary margin bounds for open balls inside `[0, 1]^n` (`ball_subset_Icc_coord_bounds`) and
   weighted product identities along return levels (`prod_two_rpow_neg_mul_weights`).
2. Section 3.1 weighted local ubiquity proposition
   (`localUbiquitous_twisted_returnLevels_half_of_eps`, `localUbiquitous_twisted_returnLevels_half`,
   `localUbiquitousRect_twisted_returnLevels`) along return levels `L_α(v, A, ε)`.
3. Dyadic-separation factor (`dyadicSeparationConst`, `dyadicSeparationConst_pos_le_quarter`)
   and dyadic-separation local ubiquity (`localUbiquitous_twisted_dyadic_separation`), packing
   pairwise disjoint rectangles centered at `{A q}` for
   `(c_α / 4) * 2^{ℓ_k} ≤ |q|_α ≤ c_α * 2^{ℓ_k}` with radii `(ε / 2) * 2^{-ℓ_k v_i m / n}`.

## Main declarations

All declarations live in `Papers.arxiv_2307_13210`:

- `localUbiquitous_twisted_returnLevels_half_of_eps`, `localUbiquitous_twisted_returnLevels_half`,
  `localUbiquitousRect_twisted_returnLevels`: Section 3.1 local ubiquity proposition along
  `L_α(v, A, ε)`.
- `dyadicSeparationConst`, `dyadicSeparationConst_def`, `dyadicSeparationConst_zero_dim`,
  `dyadicSeparationConst_pos_le_quarter`, `localUbiquitous_twisted_dyadic_separation`:
  dyadic-shell pairwise disjointness and local rectangle ubiquity at scale `2^{ℓ_k}`.

## Source correspondence

From `main.tex`:
- Section 3.1 Proposition (`main.tex:683-734`): `localUbiquitous_twisted_returnLevels_half`,
  `localUbiquitousRect_twisted_returnLevels`.

## Formalization notes

In Section 3.1 (`main.tex:709,725-733`), choosing an inner ball `B' = B(x₀, (3/4)^{1/n} r)`
avoids both `2B ⊆ [0, 1]^n` (using Weyl equidistribution directly on `B`) and torus-boundary
wrap-around (so `⌊(A q)_i⌋ = p_i`), and choosing `c₃` small enough accounts for the `2^m` factor
in `#(weightedIntBall α l_k) ~ (2 l_k)^m`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_13210

/-! ### Geometric Ball Margins and Product Helpers -/

section Helpers

private lemma ball_subset_Icc_coord_bounds {n : ℕ} {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hB : Metric.ball x₀ r ⊆ Set.Icc (0 : Fin n → ℝ) 1) (i : Fin n) :
    r ≤ x₀ i ∧ x₀ i ≤ 1 - r := by
  have hx₀ := hB (Metric.mem_ball_self hr)
  have hx0 : 0 ≤ x₀ i := hx₀.1 i
  have hx1 : x₀ i ≤ 1 := hx₀.2 i
  constructor
  · by_contra! hlt
    let y : Fin n → ℝ := Function.update x₀ i ((x₀ i - r) / 2)
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro j
      by_cases hij : j = i
      · subst hij
        simp only [y, Function.update_self, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · simp [y, hij, hr]
    have hy_nonneg : 0 ≤ y i := (hB hy_ball).1 i
    simp only [y, Function.update_self] at hy_nonneg
    linarith
  · by_contra! hlt
    let y : Fin n → ℝ := Function.update x₀ i ((x₀ i + 1 + r) / 2)
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro j
      by_cases hij : j = i
      · subst hij
        simp only [y, Function.update_self, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · simp [y, hij, hr]
    have hy_le : y i ≤ 1 := (hB hy_ball).2 i
    simp only [y, Function.update_self] at hy_le
    linarith

private lemma prod_two_rpow_neg_mul_weights {n m : ℕ} (hn : 1 ≤ n) {v : Fin n → ℝ}
    (hv : IsWeightVec v) (ℓ : ℕ) :
    ∏ i : Fin n, (2 : ℝ) ^ (-((ℓ : ℝ) * v i * ((m : ℝ) / n))) =
      (2 : ℝ) ^ (-((ℓ : ℝ) * m)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.rpow_sum_of_pos zero_lt_two]
  congr 1
  calc ∑ i : Fin n, -((ℓ : ℝ) * v i * ((m : ℝ) / n))
      = -((ℓ : ℝ) * ((m : ℝ) / n)) * ∑ i : Fin n, v i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = -((ℓ : ℝ) * ((m : ℝ) / n)) * n := by rw [hv.sum_eq]
    _ = -((ℓ : ℝ) * m) := by field_simp [hn0.ne']

end Helpers

/-! ### Section 3.1 Weighted Local Ubiquity Proposition -/

section Section31Proposition

/-- **Section 3.1 Weighted Local Ubiquity Proposition (explicit `ε` form)**: given
`0 < ε ≤ 1` with `(returnLevelSet v α A ε).Infinite` and `¬ IsWeightedSingular v α A`,
setting `u_k = c₂ * 2^{ℓ_k}`, `l_k = c₃ * u_k` (for a small `c₃ ∈ (0, 1)`), and
`ρ_i(r) = ε * c₂^(1 + v_i m / n) * r^(-v_i m / n)`, the annuli `J_k = {fractVec (A q) |
l_k ≤ |q|_α ≤ u_k}` cover at least half the volume of every open ball `B ⊆ [0, 1]^n` for all
sufficiently large `k`. -/
theorem localUbiquitous_twisted_returnLevels_half_of_eps {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hnsing : ¬IsWeightedSingular v α A)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε_inf : (returnLevelSet v α A ε).Infinite) :
    let c₂ : ℝ := dirichletTransferenceConst v α ε
    let ℓ : ℕ → ℕ := Nat.nth (· ∈ returnLevelSet v α A ε)
    let u : ℕ → ℝ := fun k ↦ c₂ * (2 : ℝ) ^ ℓ k
    ∃ c₃ : ℝ, 0 < c₃ ∧ c₃ < 1 ∧
      ∀ x₀ ∈ Set.Icc (0 : Fin n → ℝ) 1, ∀ r : ℝ, 0 < r →
        Metric.ball x₀ r ⊆ Set.Icc (0 : Fin n → ℝ) 1 →
        ∀ᶠ k in Filter.atTop,
          (1 / 2 : ℝ) * volume.real (Metric.ball x₀ r) ≤
            volume.real (Metric.ball x₀ r ∩
              ⋃ y ∈ {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
                c₃ * u k ≤ weightedIntSupNorm α q ∧ weightedIntSupNorm α q ≤ u k ∧
                  y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))},
                openAxisRect y (fun i ↦
                  ε * c₂ ^ (1 + v i * ((m : ℝ) / n)) * (u k) ^ (-(v i * ((m : ℝ) / n))))) := by
  classical
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let c₂ : ℝ := dirichletTransferenceConst v α ε
  have hc₂_ge : 1 ≤ c₂ := one_le_dirichletTransferenceConst hv.pos hα.pos hε0 hε1
  have hc₂_pos : 0 < c₂ := zero_lt_one.trans_le hc₂_ge
  let K_bd : ℝ := (2 : ℝ) ^ (-((n + m + 3 : ℕ) : ℝ)) * ε ^ (-(n : ℝ)) *
    c₂ ^ (-((n + m : ℕ) : ℝ))
  let c₃ : ℝ := min (1 / 2 : ℝ) (K_bd ^ ((m : ℝ)⁻¹))
  have hc₃_pos : 0 < c₃ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hc₃_lt_one : c₃ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hc₃_pow_bd : (2 : ℝ) ^ (n + m + 1) * ε ^ n * c₃ ^ m * c₂ ^ (n + m) ≤ (1 / 4 : ℝ) := by
    have hle : c₃ ≤ K_bd ^ ((m : ℝ)⁻¹) := min_le_right _ _
    have hpow := Real.rpow_le_rpow hc₃_pos.le hle hm0.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hm0.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
    calc (2 : ℝ) ^ (n + m + 1) * ε ^ n * c₃ ^ m * c₂ ^ (n + m)
        ≤ (2 : ℝ) ^ (n + m + 1) * ε ^ n * K_bd * c₂ ^ (n + m) := by gcongr
      _ = (1 / 4 : ℝ) := by
          dsimp only [K_bd]
          rw [Real.rpow_neg zero_le_two, Real.rpow_neg hε0.le, Real.rpow_neg hc₂_pos.le,
            Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
            show n + m + 3 = (n + m + 1) + 2 by omega, pow_add]
          have h2p : (2 : ℝ) ^ (n + m + 1) ≠ 0 := by positivity
          have hεp : ε ^ n ≠ 0 := by positivity
          have hc2p : c₂ ^ (n + m) ≠ 0 := by positivity
          field_simp [h2p, hεp, hc2p]
          ring_nf
  refine ⟨c₃, hc₃_pos, hc₃_lt_one, fun x₀ _ r hr hB_sub ↦ ?_⟩
  let ℓ : ℕ → ℕ := Nat.nth (· ∈ returnLevelSet v α A ε)
  let u : ℕ → ℝ := fun k ↦ c₂ * (2 : ℝ) ^ ℓ k
  let l : ℕ → ℝ := fun k ↦ c₃ * u k
  let ρ : ℝ → Fin n → ℝ := fun R i ↦
    ε * c₂ ^ (1 + v i * ((m : ℝ) / n)) * R ^ (-(v i * ((m : ℝ) / n)))
  have hρ_eq (k : ℕ) (i : Fin n) :
      ρ (u k) i = ε * c₂ * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n))) := by
    dsimp only [ρ, u]
    rw [Real.mul_rpow hc₂_pos.le (pow_nonneg zero_le_two (ℓ k))]
    have h1 : c₂ ^ (1 + v i * ((m : ℝ) / n)) * c₂ ^ (-(v i * ((m : ℝ) / n))) = c₂ := by
      rw [← Real.rpow_add hc₂_pos, add_neg_cancel_right, Real.rpow_one]
    have h2 : ((2 : ℝ) ^ ℓ k) ^ (-(v i * ((m : ℝ) / n))) =
        (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n))) := by
      rw [← Real.rpow_natCast (2 : ℝ) (ℓ k), ← Real.rpow_mul zero_le_two]
      congr 1; ring
    calc ε * c₂ ^ (1 + v i * ((m : ℝ) / n)) *
          (c₂ ^ (-(v i * ((m : ℝ) / n))) * ((2 : ℝ) ^ ℓ k) ^ (-(v i * ((m : ℝ) / n))))
        = ε * (c₂ ^ (1 + v i * ((m : ℝ) / n)) * c₂ ^ (-(v i * ((m : ℝ) / n)))) *
            ((2 : ℝ) ^ ℓ k) ^ (-(v i * ((m : ℝ) / n))) := by ring
      _ = ε * c₂ * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n))) := by rw [h1, h2]
  let r' : ℝ := (3 / 4 : ℝ) ^ ((n : ℝ)⁻¹) * r
  have hr'_pos : 0 < r' := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hr
  have hr'_lt : r' < r := by
    have hpow_lt : (3 / 4 : ℝ) ^ ((n : ℝ)⁻¹) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hn0)
    exact (mul_lt_mul_of_pos_right hpow_lt hr).trans_eq (one_mul r)
  let η : ℝ := r - r'
  have hη_pos : 0 < η := sub_pos.mpr hr'_lt
  let B : Set (Fin n → ℝ) := Metric.ball x₀ r
  let B' : Set (Fin n → ℝ) := Metric.ball x₀ r'
  have hB'_sub : B' ⊆ B := Metric.ball_subset_ball hr'_lt.le
  have hvol_B : volume.real B = (2 * r) ^ n := by
    rw [measureReal_def, Real.volume_pi_ball x₀ hr, Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) n)]
  have hvol_B_pos : 0 < volume.real B := by rw [hvol_B]; positivity
  have hvol_B' : volume.real B' = (3 / 4 : ℝ) * volume.real B := by
    rw [measureReal_def, Real.volume_pi_ball x₀ hr'_pos, Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) n), hvol_B]
    calc (2 * r') ^ n = ((3 / 4 : ℝ) ^ ((n : ℝ)⁻¹) * (2 * r)) ^ n := by dsimp [r']; ring_nf
      _ = ((3 / 4 : ℝ) ^ ((n : ℝ)⁻¹)) ^ n * (2 * r) ^ n := mul_pow _ _ _
      _ = (3 / 4 : ℝ) * (2 * r) ^ n := by
          congr 1
          rw [← Real.rpow_natCast ((3 / 4 : ℝ) ^ ((n : ℝ)⁻¹)) n,
            ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hn0.ne', Real.rpow_one]
  have hℓ_atTop : Filter.Tendsto ℓ Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono hε_inf).tendsto_atTop
  have hl_atTop : Filter.Tendsto l Filter.atTop Filter.atTop := by
    have h2 : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ ℓ k) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hℓ_atTop
    simpa [l, u] using (h2.const_mul_atTop hc₂_pos).const_mul_atTop hc₃_pos
  have hev_l_pos : ∀ᶠ k in Filter.atTop, 0 < l k :=
    hl_atTop.eventually_gt_atTop 0
  have hev_ρ : ∀ᶠ k in Filter.atTop, ∀ i : Fin n, ρ (u k) i < η := by
    rw [Filter.eventually_all]
    intro i
    have hexp : 0 < v i * ((m : ℝ) / n) := mul_pos (hv.pos i) (div_pos hm0 hn0)
    have htend : Filter.Tendsto (fun k ↦ ρ (u k) i) Filter.atTop (nhds 0) := by
      simp_rw [hρ_eq]
      have hpow : Filter.Tendsto (fun k ↦ ((2 : ℝ) ^ (-(v i * ((m : ℝ) / n)))) ^ ℓ k)
          Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hexp))).comp hℓ_atTop
      have hcongr : (fun k ↦ ε * c₂ * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n)))) =
          fun k ↦ ε * c₂ * ((2 : ℝ) ^ (-(v i * ((m : ℝ) / n)))) ^ ℓ k := by
        ext k
        congr 1
        rw [← Real.rpow_natCast _ (ℓ k), ← Real.rpow_mul zero_le_two]
        congr 1; ring
      rw [hcongr]
      simpa using hpow.const_mul (ε * c₂)
    exact htend.eventually (gt_mem_nhds hη_pos)
  have hweyl :=
    tendsto_card_fractVec_mulVec_mem_ball_div_two_pow_of_not_isWeightedSingular
      hn hm hv hα A hnsing hr hB_sub
  have hev_weyl : ∀ᶠ k in Filter.atTop,
      (((@Finset.filter _ (fun q : Fin m → ℤ ↦
        fractVec (A *ᵥ fun j ↦ (q j : ℝ)) ∈ B)
        (Classical.decPred _) (weightedIntBall α (l k))).card : ℝ) /
        ((2 : ℝ) ^ m * (l k) ^ m)) ≤ 2 * volume.real B :=
    (hl_atTop.eventually (hweyl.eventually (gt_mem_nhds (by linarith)))).mono fun _ hk ↦ hk.le
  filter_upwards [hev_l_pos, hev_ρ, hev_weyl] with k hl_pos hρ_lt hweyl_k
  let Jk : Set (Fin n → ℝ) :=
    {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
      l k ≤ weightedIntSupNorm α q ∧ weightedIntSupNorm α q ≤ u k ∧
        y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))}
  let F_sm : Finset (Fin m → ℤ) :=
    @Finset.filter _ (fun q : Fin m → ℤ ↦ fractVec (A *ᵥ fun j ↦ (q j : ℝ)) ∈ B)
      (Classical.decPred _) (weightedIntBall α (l k))
  have hB'_cov : B' ⊆
      (⋃ q ∈ F_sm, openAxisRect (fractVec (A *ᵥ fun j ↦ (q j : ℝ))) (ρ (u k))) ∪
      (B ∩ ⋃ y ∈ Jk, openAxisRect y (ρ (u k))) := by
    intro b hbB'
    obtain ⟨q, p, hqp, hqu⟩ := twisted_dirichlet_of_mem_returnLevelSet hn hm hv hα A hε0 hε1
      (Nat.nth_mem_of_infinite hε_inf k) b
    have hrect_q : b ∈ openAxisRect (fractVec (A *ᵥ fun j ↦ (q j : ℝ))) (ρ (u k)) := by
      rw [mem_openAxisRect_iff]
      intro i
      have hbi_bounds := ball_subset_Icc_coord_bounds hr hB_sub i
      have hbi_ball : |b i - x₀ i| < r' := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff hr'_pos).mp (Metric.mem_ball.mp hbB') i
      have hb_lo : η ≤ b i := by linarith [(abs_lt.mp hbi_ball).1, hbi_bounds.1]
      have hb_hi : b i ≤ 1 - η := by linarith [(abs_lt.mp hbi_ball).2, hbi_bounds.2]
      have hqp_i : |(A *ᵥ fun j ↦ (q j : ℝ)) i - (p i : ℝ) - b i| < ρ (u k) i := by
        rw [hρ_eq k i]
        exact hqp i
      have hlt_η := hqp_i.trans (hρ_lt i)
      have hfloor_eq : ⌊(A *ᵥ fun j ↦ (q j : ℝ)) i⌋ = p i := by
        rw [Int.floor_eq_iff]
        exact ⟨by linarith [(abs_lt.mp hlt_η).1], by linarith [(abs_lt.mp hlt_η).2]⟩
      have hfract_eq : fractVec (A *ᵥ fun j ↦ (q j : ℝ)) i =
          (A *ᵥ fun j ↦ (q j : ℝ)) i - (p i : ℝ) := by
        simp [fractVec_apply, Int.fract, hfloor_eq]
      rw [hfract_eq, abs_sub_comm]
      exact hqp_i
    by_cases hql : weightedIntSupNorm α q ≤ l k
    · refine Or.inl (mem_iUnion₂.mpr ⟨q, ?_, hrect_q⟩)
      rw [Finset.mem_filter, mem_weightedIntBall_iff hα.pos hl_pos.le]
      refine ⟨hql, ?_⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      have h1 : |fractVec (A *ᵥ fun j ↦ (q j : ℝ)) i - b i| < ρ (u k) i := by
        rw [abs_sub_comm]
        exact hrect_q i
      have h2 : |b i - x₀ i| < r' := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff hr'_pos).mp (Metric.mem_ball.mp hbB') i
      rw [Real.dist_eq]
      calc |fractVec (A *ᵥ fun j ↦ (q j : ℝ)) i - x₀ i|
          ≤ |fractVec (A *ᵥ fun j ↦ (q j : ℝ)) i - b i| + |b i - x₀ i| :=
            abs_sub_le _ _ _
        _ < ρ (u k) i + r' := add_lt_add h1 h2
        _ < r := by linarith [hρ_lt i]
    · push Not at hql
      refine Or.inr ⟨hB'_sub hbB', mem_iUnion₂.mpr
        ⟨fractVec (A *ᵥ fun j ↦ (q j : ℝ)), ⟨q, hql.le, hqu.le, rfl⟩, hrect_q⟩⟩
  have hsm_vol :
      volume.real (⋃ q ∈ F_sm, openAxisRect (fractVec (A *ᵥ fun j ↦ (q j : ℝ))) (ρ (u k))) ≤
        (1 / 4 : ℝ) * volume.real B := by
    have hρ_nn : ∀ i : Fin n, 0 ≤ ρ (u k) i := fun i ↦ by
      rw [hρ_eq k i]; positivity
    have h_card : (F_sm.card : ℝ) ≤ 2 * volume.real B * ((2 : ℝ) ^ m * (l k) ^ m) := by
      have hden_pos : 0 < (2 : ℝ) ^ m * (l k) ^ m := by positivity
      exact (div_le_iff₀ hden_pos).mp hweyl_k
    have hprod_ρ : ∏ i : Fin n, ρ (u k) i =
        ε ^ n * c₂ ^ n * (2 : ℝ) ^ (-((ℓ k : ℝ) * m)) := by
      simp_rw [hρ_eq k, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, prod_two_rpow_neg_mul_weights hn hv (ℓ k)]
    have hl_pow : (l k) ^ m = c₃ ^ m * c₂ ^ m * (2 : ℝ) ^ ((ℓ k : ℝ) * m) := by
      dsimp only [l, u]
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) (ℓ k * m), Nat.cast_mul]
      ring
    calc volume.real (⋃ q ∈ F_sm, openAxisRect (fractVec (A *ᵥ fun j ↦ (q j : ℝ))) (ρ (u k)))
        = (volume (⋃ q ∈ F_sm,
            openAxisRect (fractVec (A *ᵥ fun j ↦ (q j : ℝ))) (ρ (u k)))).toReal := rfl
      _ ≤ (∑ q ∈ F_sm, volume
            (openAxisRect (fractVec (A *ᵥ fun j ↦ (q j : ℝ))) (ρ (u k)))).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦
            volume_openAxisRect_lt_top _ _).ne (measure_biUnion_finset_le _ _)
      _ = ∑ q ∈ F_sm, volume.real
            (openAxisRect (fractVec (A *ᵥ fun j ↦ (q j : ℝ))) (ρ (u k))) := by
          simp only [measureReal_def]
          exact ENNReal.toReal_sum fun _ _ ↦ (volume_openAxisRect_lt_top _ _).ne
      _ = (F_sm.card : ℝ) * ((2 : ℝ) ^ n * ∏ i : Fin n, ρ (u k) i) := by
          simp_rw [volume_real_openAxisRect _ hρ_nn, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * volume.real B * ((2 : ℝ) ^ m * (l k) ^ m)) *
            ((2 : ℝ) ^ n * ∏ i : Fin n, ρ (u k) i) := by
          gcongr
      _ = ((2 : ℝ) ^ (n + m + 1) * ε ^ n * c₃ ^ m * c₂ ^ (n + m)) * volume.real B := by
          rw [hprod_ρ, hl_pow]
          have hcancel : (2 : ℝ) ^ ((ℓ k : ℝ) * m) * (2 : ℝ) ^ (-((ℓ k : ℝ) * m)) = 1 := by
            rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
          have hp2 : (2 : ℝ) ^ (n + m + 1) = 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ n := by
            rw [pow_add, pow_add]; ring
          have hpc : c₂ ^ (n + m) = c₂ ^ m * c₂ ^ n := by rw [pow_add]; ring
          rw [hp2, hpc]
          calc (2 * volume.real B * ((2 : ℝ) ^ m * (c₃ ^ m * c₂ ^ m * (2 : ℝ) ^ ((ℓ k : ℝ) * m)))) *
                ((2 : ℝ) ^ n * (ε ^ n * c₂ ^ n * (2 : ℝ) ^ (-((ℓ k : ℝ) * m))))
              = (2 * (2 : ℝ) ^ m * (2 : ℝ) ^ n) * ε ^ n * c₃ ^ m * (c₂ ^ m * c₂ ^ n) *
                  ((2 : ℝ) ^ ((ℓ k : ℝ) * m) * (2 : ℝ) ^ (-((ℓ k : ℝ) * m))) *
                  volume.real B := by ring
            _ = (2 * (2 : ℝ) ^ m * (2 : ℝ) ^ n * ε ^ n * c₃ ^ m * (c₂ ^ m * c₂ ^ n)) *
                  volume.real B := by rw [hcancel, mul_one]
      _ ≤ (1 / 4 : ℝ) * volume.real B := mul_le_mul_of_nonneg_right hc₃_pow_bd hvol_B_pos.le
  have hB_fin : volume B ≠ ⊤ := by rw [Real.volume_pi_ball x₀ hr]; exact ENNReal.ofReal_ne_top
  have hsm_fin :
      volume (⋃ q ∈ F_sm, openAxisRect (fractVec (A *ᵥ fun j ↦ (q j : ℝ))) (ρ (u k))) < ⊤ :=
    lt_of_le_of_lt (measure_biUnion_finset_le _ _)
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ volume_openAxisRect_lt_top _ _)
  have huni_le := measureReal_union_le (μ := volume)
    (⋃ q ∈ F_sm, openAxisRect (fractVec (A *ᵥ fun j ↦ (q j : ℝ))) (ρ (u k)))
    (B ∩ ⋃ y ∈ Jk, openAxisRect y (ρ (u k)))
  have hmono_B' : volume.real B' ≤
      volume.real ((⋃ q ∈ F_sm, openAxisRect (fractVec (A *ᵥ fun j ↦ (q j : ℝ))) (ρ (u k))) ∪
        (B ∩ ⋃ y ∈ Jk, openAxisRect y (ρ (u k)))) := by
    refine measureReal_mono hB'_cov (measure_union_lt_top hsm_fin ?_).ne
    exact lt_of_le_of_lt (measure_mono inter_subset_left) hB_fin.lt_top
  have h_le : volume.real B' ≤ (1 / 4 : ℝ) * volume.real B +
      volume.real (B ∩ ⋃ y ∈ Jk, openAxisRect y (ρ (u k))) :=
    hmono_B'.trans (huni_le.trans (add_le_add hsm_vol le_rfl))
  rw [hvol_B'] at h_le
  have hgoal :
      (1 / 2 : ℝ) * volume.real B ≤ volume.real (B ∩ ⋃ y ∈ Jk, openAxisRect y (ρ (u k))) := by
    linarith
  exact hgoal

/-- **Section 3.1 Weighted Local Ubiquity Proposition**: for any `(v, α)`-non-singular matrix
`A`, there exist `ε ∈ (0, 1]` with `(returnLevelSet v α A ε).Infinite` and `c₃ ∈ (0, 1)` such that
setting `l_k = c₃ * c₂ * 2^{ℓ_k}`, `u_k = c₂ * 2^{ℓ_k}`, and
`ρ_i(r) = ε * c₂^(1 + v_i m / n) * r^(-v_i m / n)`, the family `J_k = {fractVec (A q) |
l_k ≤ |q|_α ≤ u_k}` covers at least half the volume of every open ball `B ⊆ [0, 1]^n` for all
sufficiently large `k`. -/
theorem localUbiquitous_twisted_returnLevels_half {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hnsing : ¬IsWeightedSingular v α A) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ (returnLevelSet v α A ε).Infinite ∧
      let c₂ : ℝ := dirichletTransferenceConst v α ε
      let ℓ : ℕ → ℕ := Nat.nth (· ∈ returnLevelSet v α A ε)
      let u : ℕ → ℝ := fun k ↦ c₂ * (2 : ℝ) ^ ℓ k
      let ρ : ℝ → Fin n → ℝ := fun r i ↦
        ε * c₂ ^ (1 + v i * ((m : ℝ) / n)) * r ^ (-(v i * ((m : ℝ) / n)))
      ∃ c₃ : ℝ, 0 < c₃ ∧ c₃ < 1 ∧
        ∀ x₀ ∈ Set.Icc (0 : Fin n → ℝ) 1, ∀ r : ℝ, 0 < r →
          Metric.ball x₀ r ⊆ Set.Icc (0 : Fin n → ℝ) 1 →
          ∀ᶠ k in Filter.atTop,
            (1 / 2 : ℝ) * volume.real (Metric.ball x₀ r) ≤
              volume.real (Metric.ball x₀ r ∩
                ⋃ y ∈ {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
                  c₃ * u k ≤ weightedIntSupNorm α q ∧ weightedIntSupNorm α q ≤ u k ∧
                    y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))},
                  openAxisRect y (ρ (u k))) := by
  obtain ⟨ε, hε0, hε1, -, hε_inf, -⟩ :=
    exists_returnLevelSet_infinite_dirichlet hn hm hv hα hnsing
  obtain ⟨c₃, hc₃0, hc₃1, hhalf⟩ :=
    localUbiquitous_twisted_returnLevels_half_of_eps hn hm hv hα hnsing hε0 hε1 hε_inf
  exact ⟨ε, hε0, hε1, hε_inf, c₃, hc₃0, hc₃1, hhalf⟩

/-- `MeasureTheory.IsLocallyUbiquitousRect` packaging of the Section 3.1 proposition along
`L_α(v, A, ε)`. -/
theorem localUbiquitousRect_twisted_returnLevels {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hnsing : ¬IsWeightedSingular v α A)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε_inf : (returnLevelSet v α A ε).Infinite) :
    let c₂ : ℝ := dirichletTransferenceConst v α ε
    let ℓ : ℕ → ℕ := Nat.nth (· ∈ returnLevelSet v α A ε)
    let u : ℕ → ℝ := fun k ↦ c₂ * (2 : ℝ) ^ ℓ k
    let ρ : ℝ → Fin n → ℝ := fun r i ↦
      ε * c₂ ^ (1 + v i * ((m : ℝ) / n)) * r ^ (-(v i * ((m : ℝ) / n)))
    ∃ c₃ : ℝ, 0 < c₃ ∧ c₃ < 1 ∧
      IsLocallyUbiquitousRect
        (fun k ↦ {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
          c₃ * u k ≤ weightedIntSupNorm α q ∧ weightedIntSupNorm α q ≤ u k ∧
            y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))})
        (fun k ↦ ρ (u k)) := by
  obtain ⟨c₃, hc₃0, hc₃1, hhalf⟩ :=
    localUbiquitous_twisted_returnLevels_half_of_eps hn hm hv hα hnsing hε0 hε1 hε_inf
  refine ⟨c₃, hc₃0, hc₃1, isLocallyUbiquitousRect_iff_volume_real.mpr ?_⟩
  exact ⟨1 / 2, by norm_num, hhalf⟩

end Section31Proposition

/-! ### Dyadic-Separation Local Ubiquity at Scale `2^{ℓ_k}` -/

section DyadicSeparation

/-- Dyadic separation factor `c_α = (2 * max_j 2^((α j)⁻¹))⁻¹` ensuring that any two vectors
with `|q₁|_α, |q₂|_α ≤ c_α * 2^ℓ` satisfy `|q₁ - q₂|_α ≤ (1 / 2) * 2^ℓ < 2^ℓ`. Returns `1 / 4`
when `m = 0`. -/
noncomputable def dyadicSeparationConst {m : ℕ} (α : Fin m → ℝ) : ℝ :=
  if hm : m = 0 then 1 / 4
  else
    let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
    (2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ (2 : ℝ) ^ (α j)⁻¹))⁻¹

/-- Definitional unfolding of `dyadicSeparationConst`. -/
theorem dyadicSeparationConst_def {m : ℕ} (α : Fin m → ℝ) :
    dyadicSeparationConst α =
      if hm : m = 0 then 1 / 4
      else
        let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
        (2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ (2 : ℝ) ^ (α j)⁻¹))⁻¹ := rfl

@[simp, grind =]
theorem dyadicSeparationConst_zero_dim (α : Fin 0 → ℝ) :
    dyadicSeparationConst α = 1 / 4 := by
  simp [dyadicSeparationConst_def]

/-- `0 < dyadicSeparationConst α` and `dyadicSeparationConst α ≤ 1 / 4` whenever `α` is a weight
vector. -/
theorem dyadicSeparationConst_pos_le_quarter {m : ℕ} (hm : 1 ≤ m) {α : Fin m → ℝ}
    (hα : IsWeightVec α) :
    0 < dyadicSeparationConst α ∧ dyadicSeparationConst α ≤ 1 / 4 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦ (2 : ℝ) ^ (α j)⁻¹
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin m, α j ≤ 1 := by
    by_contra! hall
    have hsum : (m : ℝ) < ∑ j : Fin m, α j := by
      have h1 : (∑ _j : Fin m, (1 : ℝ)) < ∑ j : Fin m, α j :=
        Finset.sum_lt_sum (fun j _ ↦ (hall j).le) ⟨⟨0, hm⟩, Finset.mem_univ _, hall ⟨0, hm⟩⟩
      simpa using h1
    linarith [hα.sum_eq]
  have hK_ge_two : 2 ≤ K := by
    have hj_ge : 1 ≤ (α j₀)⁻¹ := (one_le_inv₀ (hα.pos j₀)).mpr hj₀
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (α j₀)⁻¹ := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hj_ge
    exact h2_le.trans (Finset.le_sup' (fun j : Fin m ↦ (2 : ℝ) ^ (α j)⁻¹) (Finset.mem_univ j₀))
  have h_eq : dyadicSeparationConst α = (2 * K)⁻¹ := by
    dsimp only [dyadicSeparationConst]
    simp only [hm0, ↓reduceDIte]
    rfl
  rw [h_eq]
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

private lemma weightedIntSupNorm_sub_le_dyadic {m : ℕ} (hm : 1 ≤ m) {α : Fin m → ℝ}
    (hα : ∀ j, 0 < α j) (q₁ q₂ : Fin m → ℤ) :
    weightedIntSupNorm α (q₁ - q₂) ≤
      (2 * dyadicSeparationConst α)⁻¹ *
        max (weightedIntSupNorm α q₁) (weightedIntSupNorm α q₂) := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦ (2 : ℝ) ^ (α j)⁻¹
  have hK_pos : 0 < K :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _)
      (Finset.le_sup' (fun j : Fin m ↦ (2 : ℝ) ^ (α j)⁻¹) (Finset.mem_univ ⟨0, hm⟩))
  have hK_eq : (2 * dyadicSeparationConst α)⁻¹ = K := by
    dsimp only [dyadicSeparationConst]
    simp only [hm0, ↓reduceDIte]
    rw [show (2 * (2 * K)⁻¹)⁻¹ = K by field_simp [hK_pos.ne']]
  rw [hK_eq]
  rw [weightedIntSupNorm_le_iff
    (mul_nonneg hK_pos.le (le_max_of_le_left (weightedIntSupNorm_nonneg α q₁)))]
  intro j
  have hexp : 0 < (α j)⁻¹ := inv_pos.mpr (hα j)
  have hj_abs : |((q₁ - q₂) j : ℝ)| ≤ 2 * max |(q₁ j : ℝ)| |(q₂ j : ℝ)| := by
    simp only [Pi.sub_apply, Int.cast_sub]
    calc |(q₁ j : ℝ) - (q₂ j : ℝ)|
        ≤ |(q₁ j : ℝ)| + |(q₂ j : ℝ)| := abs_sub _ _
      _ ≤ max |(q₁ j : ℝ)| |(q₂ j : ℝ)| + max |(q₁ j : ℝ)| |(q₂ j : ℝ)| :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |(q₁ j : ℝ)| |(q₂ j : ℝ)| := by ring
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hj_abs hexp.le
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))] at hpow
  have hmax_pow : (max |(q₁ j : ℝ)| |(q₂ j : ℝ)|) ^ (α j)⁻¹ ≤
      max (weightedIntSupNorm α q₁) (weightedIntSupNorm α q₂) := by
    rcases le_total |(q₁ j : ℝ)| |(q₂ j : ℝ)| with h12 | h21
    · rw [max_eq_right h12]
      exact (le_weightedIntSupNorm α q₂ j).trans (le_max_right _ _)
    · rw [max_eq_left h21]
      exact (le_weightedIntSupNorm α q₁ j).trans (le_max_left _ _)
  have h2_le : (2 : ℝ) ^ (α j)⁻¹ ≤ K :=
    Finset.le_sup' (fun k : Fin m ↦ (2 : ℝ) ^ (α k)⁻¹) (Finset.mem_univ j)
  exact hpow.trans (mul_le_mul h2_le hmax_pow (Real.rpow_nonneg (by positivity) _) hK_pos.le)

/-- **Dyadic-separation local ubiquity at scale `2^{ℓ_k}`**: for any `(v, α)`-non-singular
matrix `A` and `0 < ε` with `(returnLevelSet v α A ε).Infinite`, the shell centers
`J'_k = {fractVec (A q) | (c_α / 4) * 2^{ℓ_k} ≤ |q|_α ≤ c_α * 2^{ℓ_k}}` satisfy:
1. the rectangles `openAxisRect (fractVec (A q)) (ρ'_k)` with
   `ρ'_k i = (ε / 2) * 2 ^ (-(ℓ_k * v_i * m / n))` are pairwise disjoint across `q` with
   `|q|_α ≤ c_α * 2^{ℓ_k}`, and `q ↦ fractVec (A q)` is injective on that ball;
2. `IsLocallyUbiquitousRect J' ρ'` holds on `[0, 1]^n`. -/
theorem localUbiquitous_twisted_dyadic_separation {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {v : Fin n → ℝ} {α : Fin m → ℝ} (hv : IsWeightVec v) (hα : IsWeightVec α)
    {A : Matrix (Fin n) (Fin m) ℝ} (hnsing : ¬IsWeightedSingular v α A)
    {ε : ℝ} (hε0 : 0 < ε) (hε_inf : (returnLevelSet v α A ε).Infinite) :
    let c_α : ℝ := dyadicSeparationConst α
    let ℓ : ℕ → ℕ := Nat.nth (· ∈ returnLevelSet v α A ε)
    let J' : ℕ → Set (Fin n → ℝ) := fun k ↦
      {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
        (c_α / 4) * (2 : ℝ) ^ ℓ k ≤ weightedIntSupNorm α q ∧
          weightedIntSupNorm α q ≤ c_α * (2 : ℝ) ^ ℓ k ∧
          y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))}
    let ρ' : ℕ → Fin n → ℝ := fun k i ↦
      (ε / 2) * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n)))
    (∀ k : ℕ, ∀ q₁ q₂ : Fin m → ℤ, q₁ ≠ q₂ →
      weightedIntSupNorm α q₁ ≤ c_α * (2 : ℝ) ^ ℓ k →
      weightedIntSupNorm α q₂ ≤ c_α * (2 : ℝ) ^ ℓ k →
      Disjoint (openAxisRect (fractVec (A *ᵥ fun j ↦ (q₁ j : ℝ))) (ρ' k))
        (openAxisRect (fractVec (A *ᵥ fun j ↦ (q₂ j : ℝ))) (ρ' k)) ∧
      fractVec (A *ᵥ fun j ↦ (q₁ j : ℝ)) ≠ fractVec (A *ᵥ fun j ↦ (q₂ j : ℝ))) ∧
    IsLocallyUbiquitousRect J' ρ' := by
  classical
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let c_α : ℝ := dyadicSeparationConst α
  obtain ⟨hc_pos, -⟩ := dyadicSeparationConst_pos_le_quarter hm hα
  let ℓ : ℕ → ℕ := Nat.nth (· ∈ returnLevelSet v α A ε)
  let J' : ℕ → Set (Fin n → ℝ) := fun k ↦
    {y : Fin n → ℝ | ∃ q : Fin m → ℤ,
      (c_α / 4) * (2 : ℝ) ^ ℓ k ≤ weightedIntSupNorm α q ∧
        weightedIntSupNorm α q ≤ c_α * (2 : ℝ) ^ ℓ k ∧
        y = fractVec (A *ᵥ fun j ↦ (q j : ℝ))}
  let ρ' : ℕ → Fin n → ℝ := fun k i ↦
    (ε / 2) * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n)))
  have hρ'_pos : ∀ k i, 0 < ρ' k i := fun k i ↦ mul_pos (half_pos hε0)
    (Real.rpow_pos_of_pos zero_lt_two _)
  have hdisj : ∀ k : ℕ, ∀ q₁ q₂ : Fin m → ℤ, q₁ ≠ q₂ →
      weightedIntSupNorm α q₁ ≤ c_α * (2 : ℝ) ^ ℓ k →
      weightedIntSupNorm α q₂ ≤ c_α * (2 : ℝ) ^ ℓ k →
      Disjoint (openAxisRect (fractVec (A *ᵥ fun j ↦ (q₁ j : ℝ))) (ρ' k))
        (openAxisRect (fractVec (A *ᵥ fun j ↦ (q₂ j : ℝ))) (ρ' k)) ∧
      fractVec (A *ᵥ fun j ↦ (q₁ j : ℝ)) ≠ fractVec (A *ᵥ fun j ↦ (q₂ j : ℝ)) := by
    intro k q₁ q₂ hne hq₁ hq₂
    have hD : Disjoint (openAxisRect (fractVec (A *ᵥ fun j ↦ (q₁ j : ℝ))) (ρ' k))
        (openAxisRect (fractVec (A *ᵥ fun j ↦ (q₂ j : ℝ))) (ρ' k)) := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hq_ne : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
      have hq_pos : 0 < weightedIntSupNorm α (q₁ - q₂) :=
        (weightedIntSupNorm_pos_iff hα.pos).mpr hq_ne
      have hq_lt : weightedIntSupNorm α (q₁ - q₂) < (2 : ℝ) ^ ℓ k := by
        have htri := weightedIntSupNorm_sub_le_dyadic hm hα.pos q₁ q₂
        have hmul_eq : (2 * c_α)⁻¹ * (c_α * (2 : ℝ) ^ ℓ k) = (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ k := by
          rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ hc_pos.ne']; ring
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ k := pow_pos zero_lt_two (ℓ k)
        calc weightedIntSupNorm α (q₁ - q₂)
            ≤ (2 * c_α)⁻¹ * max (weightedIntSupNorm α q₁) (weightedIntSupNorm α q₂) := htri
          _ ≤ (2 * c_α)⁻¹ * (c_α * (2 : ℝ) ^ ℓ k) :=
              mul_le_mul_of_nonneg_left (max_le hq₁ hq₂) (by positivity)
          _ = (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ k := hmul_eq
          _ < (2 : ℝ) ^ ℓ k := by linarith
      let p : Fin n → ℤ := fun i ↦
        ⌊(A *ᵥ fun j ↦ (q₁ j : ℝ)) i⌋ - ⌊(A *ᵥ fun j ↦ (q₂ j : ℝ)) i⌋
      obtain ⟨i, hi⟩ := (mem_returnLevelSet_iff v α A ε (ℓ k)).mp
        (Nat.nth_mem_of_infinite hε_inf k) (q₁ - q₂) p hq_pos hq_lt
      have hx₁i : |x i - fractVec (A *ᵥ fun j ↦ (q₁ j : ℝ)) i| < ρ' k i := hx₁ i
      have hx₂i : |x i - fractVec (A *ᵥ fun j ↦ (q₂ j : ℝ)) i| < ρ' k i := hx₂ i
      have hdiff_eq : (A *ᵥ fun j ↦ ((q₁ - q₂) j : ℝ)) i - (p i : ℝ) =
          fractVec (A *ᵥ fun j ↦ (q₁ j : ℝ)) i - fractVec (A *ᵥ fun j ↦ (q₂ j : ℝ)) i := by
        have hlin : (A *ᵥ fun j ↦ ((q₁ - q₂) j : ℝ)) i =
            (A *ᵥ fun j ↦ (q₁ j : ℝ)) i - (A *ᵥ fun j ↦ (q₂ j : ℝ)) i := by
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Int.cast_sub]
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hlin]
        simp only [p, Int.cast_sub, fractVec_apply, Int.fract]
        ring
      have hlt_eps : |(A *ᵥ fun j ↦ ((q₁ - q₂) j : ℝ)) i - (p i : ℝ)| <
          ε * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n))) := by
        rw [hdiff_eq]
        calc |fractVec (A *ᵥ fun j ↦ (q₁ j : ℝ)) i - fractVec (A *ᵥ fun j ↦ (q₂ j : ℝ)) i|
            ≤ |fractVec (A *ᵥ fun j ↦ (q₁ j : ℝ)) i - x i| +
                |x i - fractVec (A *ᵥ fun j ↦ (q₂ j : ℝ)) i| := abs_sub_le _ _ _
          _ < ρ' k i + ρ' k i := by
              rw [abs_sub_comm (fractVec _ i) (x i)]
              exact add_lt_add hx₁i hx₂i
          _ = ε * (2 : ℝ) ^ (-((ℓ k : ℝ) * v i * ((m : ℝ) / n))) := by
              dsimp only [ρ']; ring
      exact hlt_eps.not_ge hi
    refine ⟨hD, fun heq ↦ ?_⟩
    have hmem : fractVec (A *ᵥ fun j ↦ (q₁ j : ℝ)) ∈
        openAxisRect (fractVec (A *ᵥ fun j ↦ (q₁ j : ℝ))) (ρ' k) ∩
        openAxisRect (fractVec (A *ᵥ fun j ↦ (q₂ j : ℝ))) (ρ' k) :=
      ⟨self_mem_openAxisRect (hρ'_pos k), heq ▸ self_mem_openAxisRect (hρ'_pos k)⟩
    exact Set.disjoint_left.mp hD hmem.1 hmem.2
  refine ⟨hdisj, isLocallyUbiquitousRect_iff_volume_real.mpr ?_⟩
  let c_u : ℝ := (1 / 4 : ℝ) * (2 : ℝ) ^ m * c_α ^ m * ε ^ n / (2 : ℝ) ^ n
  have hcu_pos : 0 < c_u := by positivity
  refine ⟨c_u, hcu_pos, fun x₀ _ r hr hB_sub ↦ ?_⟩
  let B : Set (Fin n → ℝ) := Metric.ball x₀ r
  let B'' : Set (Fin n → ℝ) := Metric.ball x₀ (r / 2)
  have hB''_sub : B'' ⊆ Set.Icc (0 : Fin n → ℝ) 1 :=
    (Metric.ball_subset_ball (by linarith)).trans hB_sub
  have hB_fin : volume B ≠ ⊤ := by rw [Real.volume_pi_ball x₀ hr]; exact ENNReal.ofReal_ne_top
  have hvol_B : volume.real B = (2 * r) ^ n := by
    rw [measureReal_def, Real.volume_pi_ball x₀ hr, Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) n)]
  have hvol_B'' : volume.real B'' = volume.real B / (2 : ℝ) ^ n := by
    rw [measureReal_def, Real.volume_pi_ball x₀ (half_pos hr), Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) n), hvol_B, ← div_pow]
    congr 1; ring
  have hvol_B''_pos : 0 < volume.real B'' := by
    rw [hvol_B'', hvol_B]; positivity
  have hℓ_atTop : Filter.Tendsto ℓ Filter.atTop Filter.atTop :=
    (Nat.nth_strictMono hε_inf).tendsto_atTop
  have hN1_atTop : Filter.Tendsto (fun k : ℕ ↦ c_α * (2 : ℝ) ^ ℓ k) Filter.atTop Filter.atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hℓ_atTop).const_mul_atTop hc_pos
  have hN0_atTop : Filter.Tendsto (fun k : ℕ ↦ (c_α / 4) * (2 : ℝ) ^ ℓ k)
      Filter.atTop Filter.atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hℓ_atTop).const_mul_atTop (by positivity)
  have hweyl :=
    tendsto_card_fractVec_mulVec_mem_ball_div_two_pow_of_not_isWeightedSingular
      hn hm hv hα A hnsing (half_pos hr) hB''_sub
  have hev_lb : ∀ᶠ k in Filter.atTop,
      (3 / 4 : ℝ) * volume.real B'' ≤
        (((@Finset.filter _ (fun q : Fin m → ℤ ↦
          fractVec (A *ᵥ fun j ↦ (q j : ℝ)) ∈ B'')
          (Classical.decPred _) (weightedIntBall α (c_α * (2 : ℝ) ^ ℓ k))).card : ℝ) /
          ((2 : ℝ) ^ m * (c_α * (2 : ℝ) ^ ℓ k) ^ m)) :=
    (hN1_atTop.eventually (hweyl.eventually (lt_mem_nhds (by linarith)))).mono fun _ h ↦ h.le
  have hev_ub : ∀ᶠ k in Filter.atTop,
      (((@Finset.filter _ (fun q : Fin m → ℤ ↦
        fractVec (A *ᵥ fun j ↦ (q j : ℝ)) ∈ B'')
        (Classical.decPred _) (weightedIntBall α ((c_α / 4) * (2 : ℝ) ^ ℓ k))).card : ℝ) /
        ((2 : ℝ) ^ m * ((c_α / 4) * (2 : ℝ) ^ ℓ k) ^ m)) ≤ (5 / 4 : ℝ) * volume.real B'' :=
    (hN0_atTop.eventually (hweyl.eventually (gt_mem_nhds (by linarith)))).mono fun _ h ↦ h.le
  have hev_ρ : ∀ᶠ k in Filter.atTop, ∀ i : Fin n, ρ' k i < r / 2 := by
    rw [Filter.eventually_all]
    intro i
    have hexp : 0 < v i * ((m : ℝ) / n) := mul_pos (hv.pos i) (div_pos hm0 hn0)
    have htend : Filter.Tendsto (fun k ↦ ρ' k i) Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun k ↦ ((2 : ℝ) ^ (-(v i * ((m : ℝ) / n)))) ^ ℓ k)
          Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hexp))).comp hℓ_atTop
      have hcongr : (fun k ↦ ρ' k i) =
          fun k ↦ (ε / 2) * ((2 : ℝ) ^ (-(v i * ((m : ℝ) / n)))) ^ ℓ k := by
        ext k
        dsimp only [ρ']
        congr 1
        rw [← Real.rpow_natCast _ (ℓ k), ← Real.rpow_mul zero_le_two]
        congr 1; ring
      rw [hcongr]
      simpa using hpow.const_mul (ε / 2)
    exact htend.eventually (gt_mem_nhds (half_pos hr))
  filter_upwards [hev_lb, hev_ub, hev_ρ] with k hlb hub hρ_lt
  let N₁ : ℝ := c_α * (2 : ℝ) ^ ℓ k
  let N₀ : ℝ := (c_α / 4) * (2 : ℝ) ^ ℓ k
  have hN₁_nn : 0 ≤ N₁ := by positivity
  have hN₀_nn : 0 ≤ N₀ := by positivity
  let F_all : Finset (Fin m → ℤ) :=
    @Finset.filter _ (fun q : Fin m → ℤ ↦ fractVec (A *ᵥ fun j ↦ (q j : ℝ)) ∈ B'')
      (Classical.decPred _) (weightedIntBall α N₁)
  let F_sm : Finset (Fin m → ℤ) :=
    @Finset.filter _ (fun q : Fin m → ℤ ↦ fractVec (A *ᵥ fun j ↦ (q j : ℝ)) ∈ B'')
      (Classical.decPred _) (weightedIntBall α N₀)
  let F_shell : Finset (Fin m → ℤ) := F_all.filter (fun q ↦ N₀ < weightedIntSupNorm α q)
  have hF_cov : F_all ⊆ F_sm ∪ F_shell := fun q hq ↦ by
    have hq' := Finset.mem_filter.mp hq
    have hqN1 : weightedIntSupNorm α q ≤ N₁ := (mem_weightedIntBall_iff hα.pos hN₁_nn q).mp hq'.1
    by_cases hle : weightedIntSupNorm α q ≤ N₀
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨(mem_weightedIntBall_iff hα.pos hN₀_nn q).mpr hle, hq'.2⟩)
    · push Not at hle
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hle⟩)
  have hcard_all : (3 / 4 : ℝ) * volume.real B'' * ((2 : ℝ) ^ m * N₁ ^ m) ≤ (F_all.card : ℝ) := by
    have hden_pos : 0 < (2 : ℝ) ^ m * N₁ ^ m := by positivity
    exact (le_div_iff₀ hden_pos).mp hlb
  have hcard_sm : (F_sm.card : ℝ) ≤ (5 / 4 : ℝ) * volume.real B'' * ((2 : ℝ) ^ m * N₀ ^ m) := by
    have hden_pos : 0 < (2 : ℝ) ^ m * N₀ ^ m := by positivity
    exact (div_le_iff₀ hden_pos).mp hub
  have hN0_pow : N₀ ^ m ≤ (1 / 4 : ℝ) * N₁ ^ m := by
    have hquarter : (1 / 4 : ℝ) ^ m ≤ (1 / 4 : ℝ) := by
      simpa using pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1) hm
    calc N₀ ^ m = (1 / 4 : ℝ) ^ m * N₁ ^ m := by
          dsimp only [N₀, N₁]
          rw [show c_α / 4 * (2 : ℝ) ^ ℓ k = (1 / 4) * (c_α * (2 : ℝ) ^ ℓ k) by ring, mul_pow]
      _ ≤ (1 / 4 : ℝ) * N₁ ^ m := mul_le_mul_of_nonneg_right hquarter (by positivity)
  have hcard_shell : (1 / 4 : ℝ) * volume.real B'' * ((2 : ℝ) ^ m * N₁ ^ m) ≤
      (F_shell.card : ℝ) := by
    have hcard_le : F_all.card ≤ F_sm.card + F_shell.card :=
      (Finset.card_le_card hF_cov).trans (Finset.card_union_le _ _)
    have hcast : (F_all.card : ℝ) ≤ (F_sm.card : ℝ) + (F_shell.card : ℝ) := by
      exact_mod_cast hcard_le
    have hsm_le : (F_sm.card : ℝ) ≤ (5 / 16 : ℝ) * volume.real B'' * ((2 : ℝ) ^ m * N₁ ^ m) :=
      hcard_sm.trans <| by
        calc (5 / 4 : ℝ) * volume.real B'' * ((2 : ℝ) ^ m * N₀ ^ m)
            ≤ (5 / 4 : ℝ) * volume.real B'' * ((2 : ℝ) ^ m * ((1 / 4 : ℝ) * N₁ ^ m)) := by gcongr
          _ = (5 / 16 : ℝ) * volume.real B'' * ((2 : ℝ) ^ m * N₁ ^ m) := by ring
    linarith [show (0 : ℝ) ≤ volume.real B'' * ((2 : ℝ) ^ m * N₁ ^ m) by positivity]
  let f_q : (Fin m → ℤ) → (Fin n → ℝ) := fun q ↦ fractVec (A *ᵥ fun j ↦ (q j : ℝ))
  let C : Finset (Fin n → ℝ) := F_shell.image f_q
  have hshell_mem : ∀ q ∈ F_shell,
      weightedIntSupNorm α q ≤ N₁ ∧ N₀ < weightedIntSupNorm α q ∧ f_q q ∈ B'' := fun q hq ↦ by
    have hq1 := Finset.mem_filter.mp hq
    have hq2 := Finset.mem_filter.mp hq1.1
    exact ⟨(mem_weightedIntBall_iff hα.pos hN₁_nn q).mp hq2.1, hq1.2, hq2.2⟩
  have hf_inj : Set.InjOn f_q (F_shell : Set (Fin m → ℤ)) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    by_contra hne
    exact (hdisj k q₁ q₂ hne (hshell_mem q₁ hq₁).1 (hshell_mem q₂ hq₂).1).2 heq
  have hC_card : C.card = F_shell.card := Finset.card_image_of_injOn hf_inj
  have hC_disj : (C : Set (Fin n → ℝ)).PairwiseDisjoint (fun y ↦ openAxisRect y (ρ' k)) := by
    rintro y₁ hy₁ y₂ hy₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨q₂, hq₂, rfl⟩
    have hq_ne : q₁ ≠ q₂ := fun heq ↦ hne (congrArg f_q heq)
    exact (hdisj k q₁ q₂ hq_ne (hshell_mem q₁ hq₁).1 (hshell_mem q₂ hq₂).1).1
  have hC_sub_J : ∀ y ∈ C, y ∈ J' k := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    have hqm := hshell_mem q hq
    exact ⟨q, hqm.2.1.le, hqm.1, rfl⟩
  have hC_sub_B : ∀ y ∈ C, openAxisRect y (ρ' k) ⊆ B := fun y hy z hz ↦ by
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    have hyB'' : f_q q ∈ B'' := (hshell_mem q hq).2.2
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    have h1 : |z i - f_q q i| < ρ' k i := hz i
    have h2 : |f_q q i - x₀ i| < r / 2 := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff (half_pos hr)).mp (Metric.mem_ball.mp hyB'') i
    rw [Real.dist_eq]
    calc |z i - x₀ i| ≤ |z i - f_q q i| + |f_q q i - x₀ i| := abs_sub_le _ _ _
      _ < ρ' k i + r / 2 := add_lt_add h1 h2
      _ < r := by linarith [hρ_lt i]
  have huni_sub : (⋃ y ∈ C, openAxisRect y (ρ' k)) ⊆ B ∩ ⋃ y ∈ J' k, openAxisRect y (ρ' k) :=
    iUnion₂_subset fun y hy z hz ↦ ⟨hC_sub_B y hy hz, mem_biUnion (hC_sub_J y hy) hz⟩
  have hprod_ρ' : ∏ i : Fin n, ρ' k i =
      (ε / 2) ^ n * (2 : ℝ) ^ (-((ℓ k : ℝ) * m)) := by
    simp_rw [ρ', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_two_rpow_neg_mul_weights hn hv (ℓ k)]
  have hvol_C : volume.real (⋃ y ∈ C, openAxisRect y (ρ' k)) =
      (F_shell.card : ℝ) * ε ^ n * (2 : ℝ) ^ (-((ℓ k : ℝ) * m)) := by
    rw [measureReal_biUnion_finset hC_disj (fun _ _ ↦ measurableSet_openAxisRect _ _)
      (fun _ _ ↦ (volume_openAxisRect_lt_top _ _).ne),
      Finset.sum_congr rfl fun y _ ↦ volume_real_openAxisRect y (fun i ↦ (hρ'_pos k i).le),
      Finset.sum_const, nsmul_eq_mul, hC_card, hprod_ρ']
    have h2ε : (2 : ℝ) ^ n * (ε / 2) ^ n = ε ^ n := by
      rw [← mul_pow]; congr 1; ring
    calc (F_shell.card : ℝ) * ((2 : ℝ) ^ n * ((ε / 2) ^ n * (2 : ℝ) ^ (-((ℓ k : ℝ) * m))))
        = (F_shell.card : ℝ) * ((2 : ℝ) ^ n * (ε / 2) ^ n) * (2 : ℝ) ^ (-((ℓ k : ℝ) * m)) := by
          ring
      _ = (F_shell.card : ℝ) * ε ^ n * (2 : ℝ) ^ (-((ℓ k : ℝ) * m)) := by rw [h2ε]
  calc c_u * volume.real B
      = (1 / 4 : ℝ) * (volume.real B / (2 : ℝ) ^ n) * ((2 : ℝ) ^ m * c_α ^ m) * ε ^ n := by
          dsimp [c_u]; ring
    _ = ((1 / 4 : ℝ) * volume.real B'' * ((2 : ℝ) ^ m * N₁ ^ m)) * ε ^ n *
          (2 : ℝ) ^ (-((ℓ k : ℝ) * m)) := by
          rw [hvol_B'']
          have hN₁_pow : N₁ ^ m = c_α ^ m * (2 : ℝ) ^ ((ℓ k : ℝ) * m) := by
            dsimp only [N₁]
            rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) (ℓ k * m), Nat.cast_mul]
          have hcancel : (2 : ℝ) ^ ((ℓ k : ℝ) * m) * (2 : ℝ) ^ (-((ℓ k : ℝ) * m)) = 1 := by
            rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
          rw [hN₁_pow]
          calc (1 / 4 : ℝ) * (volume.real B / (2 : ℝ) ^ n) * ((2 : ℝ) ^ m * c_α ^ m) * ε ^ n
              = (1 / 4 : ℝ) * (volume.real B / (2 : ℝ) ^ n) *
                  ((2 : ℝ) ^ m * (c_α ^ m * 1)) * ε ^ n := by ring
            _ = (1 / 4 : ℝ) * (volume.real B / (2 : ℝ) ^ n) *
                  ((2 : ℝ) ^ m * (c_α ^ m *
                    ((2 : ℝ) ^ ((ℓ k : ℝ) * m) * (2 : ℝ) ^ (-((ℓ k : ℝ) * m))))) * ε ^ n := by
                  rw [hcancel]
            _ = _ := by ring
    _ ≤ (F_shell.card : ℝ) * ε ^ n * (2 : ℝ) ^ (-((ℓ k : ℝ) * m)) := by gcongr
    _ = volume.real (⋃ y ∈ C, openAxisRect y (ρ' k)) := hvol_C.symm
    _ ≤ volume.real (B ∩ ⋃ y ∈ J' k, openAxisRect y (ρ' k)) :=
          measureReal_mono huni_sub (ne_top_of_le_ne_top hB_fin (measure_mono inter_subset_left))

end DyadicSeparation

end Papers.arxiv_2307_13210
