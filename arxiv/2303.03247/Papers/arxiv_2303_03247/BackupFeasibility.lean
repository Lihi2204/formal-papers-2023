module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Aaron D. Ames,
   "Safety-Critical Control with Bounded Inputs via Reduced Order Models", arXiv:2303.03247
   (v1), https://arxiv.org/abs/2303.03247v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03247.ControlBarrier
public import Papers.arxiv_2303_03247.FlowRegularity

/-!
# Backup Set Feasibility and Class-$\mathcal{K}_\infty$ Majorants

Formalization of Section II-B, Lemma 2, and its Appendix proof
from Tamas G. Molnar and Aaron D. Ames, *Safety-Critical Control with Bounded Inputs via Reduced
Order Models* (`arXiv:2303.03247v1`):

1. **Boundary nonnegativity (`(eq:Nagumo)`)**: along the backup flow $\phi_{\rm b}$ starting in
   $\mathcal{S}_{\rm I}(T)$ under a $C^1$ closed-loop backup field $f_{\rm b} = f + g k_{\rm b}$,
   vanishing of $h(\phi_{\rm b}(\theta, x))$ or $h_{\rm b}(\phi_{\rm b}(T, x))$ implies
   nonnegativity of the corresponding directional derivative along $k_{\rm b}(x)$.
2. **Compact class-$\mathcal{K}_\infty$ majorants**: existence of $\alpha \in \mathcal{K}_\infty$
   satisfying $-\alpha(G(z)) \le D(z)$ on a compact space $K$ whenever $G, D$ are continuous,
   $G \ge 0$, and $G(z) = 0 \implies D(z) \ge 0$.
3. **Backup controller feasibility**: existence of
   $\alpha, \alpha_{\rm b} \in \mathcal{K}_\infty$ such that $k_{\rm b}$ satisfies the backup CBF
   inequalities on compact $\mathcal{S}_{\rm I}(T)$ when $f_{\rm b} = f + g k_{\rm b}$ is $C^1$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2303_03247.exists_classKInf_majorant_of_compact`: constructive existence of a
  class-$\mathcal{K}_\infty$ majorant $\alpha \in \mathcal{K}_\infty$ for continuous functions
  $G, D$ on a compact space satisfying $G \ge 0$ and $G(z) = 0 \implies D(z) \ge 0$.
- `Papers.arxiv_2303_03247.composedHDot_nonneg_of_eq_zero`,
  `Papers.arxiv_2303_03247.composedHbDot_nonneg_of_eq_zero`: boundary nonnegativity of the Lie
  derivatives along the backup controller $k_{\rm b}$ on $\mathcal{S}_{\rm I}(T)$.
- `Papers.arxiv_2303_03247.backup_feasibility`: existence of $\alpha, \alpha_{\rm b} \in
  \mathcal{K}_\infty$ satisfying the backup CBF inequalities for $k_{\rm b}$ on compact
  $\mathcal{S}_{\rm I}(T)$ under $C^1$ regularity of $f_{\rm b}$.

## Source correspondence

- `2022_acc.tex` (`arXiv:2303.03247v1`), Section II-B and Appendix:
  - Appendix eq. `(eq:Nagumo)`: `composedHDot_nonneg_of_eq_zero`, `composedHbDot_nonneg_of_eq_zero`.
  - Section II-B, Lemma 2 and Appendix proof:
    `exists_classKInf_majorant_of_compact`, `backup_feasibility`.

## Formalization notes

Lemma 2 (`backup_feasibility`) requires compactness of $\mathcal{S}_{\rm I}(T)$ and $C^1$
regularity of the closed-loop backup field $f_{\rm b} = f + g k_{\rm b}$ (discharging backup flow
regularity via `FlowRegularity.lean` without `fderiv` totalization); see
`Papers/arxiv_2303_03247/README.md` (`## Formalization Notes`) and `Errata.lean`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Elementwise NNReal

namespace Papers.arxiv_2303_03247

section Majorant

private lemma right_deriv_nonneg_of_nonneg_on_Ici {g : ℝ → ℝ} {d : ℝ}
    (hg_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t) (hg0 : g 0 = 0)
    (hderiv : HasDerivWithinAt g d (Ici 0) 0) : 0 ≤ d := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv
  have hmem : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
  rw [hmem] at hderiv
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ slope g 0 t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, hg0, sub_zero, sub_zero]
    exact div_nonneg (hg_nonneg t (Set.mem_Ioi.mp ht).le) (Set.mem_Ioi.mp ht).le
  exact ge_of_tendsto hderiv hnonneg

/-- **Constructive class-$\mathcal{K}_\infty$ majorant on a compact domain**: if $K$ is a compact
topological space and $G, D : K \to \mathbb{R}$ are continuous functions satisfying $0 \le G(z)$
for all $z \in K$ and $G(z) = 0 \implies 0 \le D(z)$, then there exists $\alpha \in
\mathcal{K}_\infty$ (`ODE.IsClassKInf α`) such that $-\alpha(G(z)) \le D(z)$ for all $z \in K$. -/
theorem exists_classKInf_majorant_of_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {G D : K → ℝ} (hG : Continuous G) (hD : Continuous D)
    (hG_nonneg : ∀ z : K, 0 ≤ G z) (hD_bdry : ∀ z : K, G z = 0 → 0 ≤ D z) :
    ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧ ∀ z : K, -(α (G z)) ≤ D z := by
  classical
  rcases isEmpty_or_nonempty K with hempty | hne
  · exact ⟨id, ODE.isClassKInf_id, fun z ↦ (hempty.false z).elim⟩
  have hD_bdd : Bornology.IsBounded (range D) := (isCompact_range hD).isBounded
  obtain ⟨M₀, hM₀⟩ := hD_bdd.subset_closedBall 0
  let M : ℝ := max M₀ 1
  have hM_ge_one : 1 ≤ M := le_max_right M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hD_bound : ∀ z : K, |D z| ≤ M := fun z ↦ by
    have hmem : D z ∈ Metric.closedBall (0 : ℝ) M₀ := hM₀ (mem_range_self z)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact hmem.trans (le_max_left M₀ 1)
  have hδ_ex : ∀ k : ℕ, ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ z : K, G z < d → -((1 : ℝ) / ((k : ℝ) + 1)) < D z := by
    intro k
    let F : Set K := {z : K | D z ≤ -((1 : ℝ) / ((k : ℝ) + 1))}
    have hF_closed : IsClosed F := isClosed_Iic.preimage hD
    have hF_comp : IsCompact F := hF_closed.isCompact
    by_cases hF_ne : F.Nonempty
    · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hF_comp.exists_isMinOn hF_ne hG.continuousOn
      have hGz₀_pos : 0 < G z₀ := by
        refine lt_of_le_of_ne (hG_nonneg z₀) fun heq ↦ ?_
        have h1 : 0 ≤ D z₀ := hD_bdry z₀ heq.symm
        have h2 : D z₀ ≤ -((1 : ℝ) / ((k : ℝ) + 1)) := hz₀_mem
        have h3 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      refine ⟨min 1 (G z₀), lt_min zero_lt_one hGz₀_pos, min_le_left _ _, fun z hlt ↦ ?_⟩
      by_contra hle
      push Not at hle
      have hz_min : G z₀ ≤ G z := hz₀_min hle
      linarith [min_le_right (1 : ℝ) (G z₀)]
    · refine ⟨1, zero_lt_one, le_rfl, fun z _ ↦ ?_⟩
      by_contra hle
      push Not at hle
      exact hF_ne ⟨z, hle⟩
  choose δ hδ_pos hδ_le_one hδ_spec using hδ_ex
  let r : ℕ → ℝ := Nat.rec 1 (fun k rk ↦ min (rk / 2) (δ (k + 1) / 2))
  have hr_zero : r 0 = 1 := rfl
  have hr_succ : ∀ k, r (k + 1) = min (r k / 2) (δ (k + 1) / 2) := fun _ ↦ rfl
  have hr_pos : ∀ k, 0 < r k := by
    intro k
    induction k with
    | zero => rw [hr_zero]; exact zero_lt_one
    | succ k ih => rw [hr_succ]; exact lt_min (half_pos ih) (half_pos (hδ_pos (k + 1)))
  have hr_succ_lt : ∀ k, r (k + 1) < r k := fun k ↦ by
    have h1 : r (k + 1) ≤ r k / 2 := (hr_succ k).le.trans (min_le_left _ _)
    linarith [hr_pos k]
  have hr_strictAnti : StrictAnti r := strictAnti_nat_of_succ_lt hr_succ_lt
  have hr_le_half_pow : ∀ k, r k ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [hr_zero]
    | succ k ih =>
      have h1 : r (k + 1) ≤ r k / 2 := (hr_succ k).le.trans (min_le_left _ _)
      rw [pow_succ]
      linarith
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun k ↦ (hr_pos k).le) hr_le_half_pow
  have hr_lt_δ : ∀ k ≥ 1, r k < δ k := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    have h1 : r (m + 1) ≤ δ (m + 1) / 2 := (hr_succ m).le.trans (min_le_right _ _)
    linarith [hδ_pos (m + 1)]
  let y : ℕ → ℝ := fun k ↦ 2 * M / ((k : ℝ) + 1)
  have hy_zero : y 0 = 2 * M := by simp [y]
  have hy_pos : ∀ k, 0 < y k := fun k ↦ by dsimp [y]; positivity
  have hy_succ_lt : ∀ k, y (k + 1) < y k := fun k ↦ by
    dsimp [y]
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    push_cast
    linarith
  have hy_strictAnti : StrictAnti y := strictAnti_nat_of_succ_lt hy_succ_lt
  have hy_tendsto : Tendsto y atTop (𝓝 0) := by
    simpa [y, zero_div] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hex_idx : ∀ t : ℝ, 0 < t → ∃ k : ℕ, r k ≤ t := by
    intro t ht
    have hev : ∀ᶠ k : ℕ in atTop, r k < t := hr_tendsto (Iio_mem_nhds ht)
    obtain ⟨k, hk⟩ := hev.exists
    exact ⟨k, hk.le⟩
  let idx : ℝ → ℕ := fun t ↦
    if ht : 0 < t then @Nat.find _ (Classical.decPred _) (hex_idx t ht) else 0
  let α : ℝ → ℝ := fun t ↦
    if ht : 0 < t then
      let k := idx t
      if hk : k = 0 then y 0 + (t - 1)
      else y k + (y (k - 1) - y k) * ((t - r k) / (r (k - 1) - r k))
    else 0
  have hidx_spec : ∀ {t : ℝ} (ht : 0 < t), r (idx t) ≤ t := fun {t} ht ↦ by
    simp only [idx, ht, ↓reduceDIte]
    exact @Nat.find_spec _ (Classical.decPred _) (hex_idx t ht)
  have hidx_min : ∀ {t : ℝ} (ht : 0 < t) {m : ℕ}, r m ≤ t → idx t ≤ m := fun {t} ht {m} hm ↦ by
    simp only [idx, ht, ↓reduceDIte]
    exact @Nat.find_min' _ (Classical.decPred _) (hex_idx t ht) m hm
  have hidx_eq_zero_iff : ∀ {t : ℝ} (ht : 0 < t), idx t = 0 ↔ 1 ≤ t := fun ht ↦ by
    constructor
    · intro h0
      have h1 := hidx_spec ht
      rw [h0, hr_zero] at h1
      exact h1
    · intro h1
      exact Nat.eq_zero_of_le_zero (hidx_min ht (hr_zero.le.trans h1))
  have hidx_eq_of_Ico : ∀ {k : ℕ} {t : ℝ}, r (k + 1) ≤ t → t < r k → idx t = k + 1 := by
    intro k t hlo hhi
    have ht : 0 < t := lt_of_lt_of_le (hr_pos (k + 1)) hlo
    refine le_antisymm (hidx_min ht hlo) ?_
    by_contra hlt
    push Not at hlt
    have hle : idx t ≤ k := Nat.lt_succ_iff.mp hlt
    have h1 : r k ≤ r (idx t) := hr_strictAnti.antitone hle
    linarith [hidx_spec ht]
  have hα_zero : α 0 = 0 := by simp [α]
  have hα_ge_one : ∀ {t : ℝ}, 1 ≤ t → α t = y 0 + (t - 1) := by
    intro t ht
    have hpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have h0 : idx t = 0 := (hidx_eq_zero_iff hpos).mpr ht
    simp only [α, hpos, h0, ↓reduceDIte]
  have hα_on_Ico : ∀ {k : ℕ} {t : ℝ}, r (k + 1) ≤ t → t < r k →
      α t = y (k + 1) + (y k - y (k + 1)) * ((t - r (k + 1)) / (r k - r (k + 1))) := by
    intro k t hlo hhi
    have hpos : 0 < t := lt_of_lt_of_le (hr_pos (k + 1)) hlo
    have hidx : idx t = k + 1 := hidx_eq_of_Ico hlo hhi
    simp only [α, hpos, hidx, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel]
  have hα_at_r : ∀ k : ℕ, α (r k) = y k := by
    intro k
    cases k with
    | zero =>
      rw [hr_zero, hα_ge_one le_rfl]
      ring
    | succ k =>
      rw [hα_on_Ico le_rfl (hr_succ_lt k)]
      simp
  have hα_on_Icc : ∀ {k : ℕ} {t : ℝ}, r (k + 1) ≤ t → t ≤ r k →
      α t = y (k + 1) + (y k - y (k + 1)) * ((t - r (k + 1)) / (r k - r (k + 1))) := by
    intro k t hlo hhi
    rcases eq_or_lt_of_le hhi with rfl | hlt
    · rw [hα_at_r k]
      have hne : r k - r (k + 1) ≠ 0 := (sub_pos.mpr (hr_succ_lt k)).ne'
      field_simp [hne]
      ring
    · exact hα_on_Ico hlo hlt
  have hα_bounds_Icc : ∀ {k : ℕ} {t : ℝ}, r (k + 1) ≤ t → t ≤ r k →
      y (k + 1) ≤ α t ∧ α t ≤ y k := by
    intro k t hlo hhi
    rw [hα_on_Icc hlo hhi]
    have hden : 0 < r k - r (k + 1) := sub_pos.mpr (hr_succ_lt k)
    have hnum : 0 ≤ t - r (k + 1) := sub_nonneg.mpr hlo
    have hnum_le : t - r (k + 1) ≤ r k - r (k + 1) := sub_le_sub_right hhi _
    have hfrac0 : 0 ≤ (t - r (k + 1)) / (r k - r (k + 1)) := div_nonneg hnum hden.le
    have hfrac1 : (t - r (k + 1)) / (r k - r (k + 1)) ≤ 1 := (div_le_one hden).mpr hnum_le
    have hydiff : 0 ≤ y k - y (k + 1) := sub_nonneg.mpr (hy_succ_lt k).le
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  have hα_lt_upper : ∀ {k : ℕ} {t : ℝ}, r (k + 1) ≤ t → t < r k → α t < y k := by
    intro k t hlo hhi
    rw [hα_on_Ico hlo hhi]
    have hden : 0 < r k - r (k + 1) := sub_pos.mpr (hr_succ_lt k)
    have hfrac1 : (t - r (k + 1)) / (r k - r (k + 1)) < 1 :=
      (div_lt_one hden).mpr (sub_lt_sub_right hhi _)
    have hydiff : 0 < y k - y (k + 1) := sub_pos.mpr (hy_succ_lt k)
    nlinarith
  have hα_pos : ∀ {t : ℝ}, 0 < t → 0 < α t := by
    intro t ht
    classical
    by_cases h1 : 1 ≤ t
    · rw [hα_ge_one h1]
      linarith [hy_pos 0]
    · push Not at h1
      have hk_ne : idx t ≠ 0 := fun h0 ↦ not_le.mpr h1 ((hidx_eq_zero_iff ht).mp h0)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      rw [Nat.succ_eq_add_one] at hk
      have hlo : r (k + 1) ≤ t := by
        rw [← hk]
        exact hidx_spec ht
      rcases lt_or_ge t (r k) with hhi | hge
      · exact lt_of_lt_of_le (hy_pos (k + 1)) (hα_bounds_Icc hlo hhi.le).1
      · have hle := hidx_min ht hge
        omega
  have hα_strictMono : StrictMonoOn α (Ici 0) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | ha_pos
    · rw [hα_zero]
      exact hα_pos hab
    · have hb_pos : 0 < b := lt_trans ha_pos hab
      by_cases ha1 : 1 ≤ a
      · have hb1 : 1 ≤ b := ha1.trans hab.le
        rw [hα_ge_one ha1, hα_ge_one hb1]
        linarith
      · push Not at ha1
        have hka_ne : idx a ≠ 0 := fun h0 ↦ not_le.mpr ha1 ((hidx_eq_zero_iff ha_pos).mp h0)
        obtain ⟨ka, hka⟩ := Nat.exists_eq_succ_of_ne_zero hka_ne
        rw [Nat.succ_eq_add_one] at hka
        have ha_lo : r (ka + 1) ≤ a := by
          rw [← hka]
          exact hidx_spec ha_pos
        rcases lt_or_ge a (r ka) with ha_hi | hge
        · by_cases hb1 : 1 ≤ b
          · have h1 : α a < y ka := hα_lt_upper ha_lo ha_hi
            have h2 : y ka ≤ y 0 := hy_strictAnti.antitone (Nat.zero_le ka)
            have hb0 : 0 ≤ b - 1 := sub_nonneg.mpr hb1
            rw [hα_ge_one hb1]
            linarith [h1, h2, hb0]
          · push Not at hb1
            have hkb_ne : idx b ≠ 0 := fun h0 ↦ not_le.mpr hb1 ((hidx_eq_zero_iff hb_pos).mp h0)
            obtain ⟨kb, hkb⟩ := Nat.exists_eq_succ_of_ne_zero hkb_ne
            rw [Nat.succ_eq_add_one] at hkb
            have hb_lo : r (kb + 1) ≤ b := by
              rw [← hkb]
              exact hidx_spec hb_pos
            rcases lt_or_ge b (r kb) with hb_hi | hge_b
            · rcases le_or_gt kb ka with hkb_le | hgt
              · rcases eq_or_lt_of_le hkb_le with rfl | hkb_lt
                · rw [hα_on_Ico ha_lo ha_hi, hα_on_Ico hb_lo hb_hi]
                  have hden : 0 < r kb - r (kb + 1) := sub_pos.mpr (hr_succ_lt kb)
                  have hyd : 0 < y kb - y (kb + 1) := sub_pos.mpr (hy_succ_lt kb)
                  have hfrac : (a - r (kb + 1)) / (r kb - r (kb + 1)) <
                      (b - r (kb + 1)) / (r kb - r (kb + 1)) :=
                    div_lt_div_of_pos_right (by linarith) hden
                  nlinarith
                · have h1 : α a < y ka := hα_lt_upper ha_lo ha_hi
                  have h2 : y ka ≤ y (kb + 1) := hy_strictAnti.antitone (Nat.succ_le_of_lt hkb_lt)
                  have h3 : y (kb + 1) ≤ α b := (hα_bounds_Icc hb_lo hb_hi.le).1
                  linarith
              · have hle : ka + 1 ≤ kb := hgt
                have hr_le : r kb ≤ r (ka + 1) := hr_strictAnti.antitone hle
                linarith
            · have hle := hidx_min hb_pos hge_b
              omega
        · have hle := hidx_min ha_pos hge
          omega
  have hα_cont : ContinuousOn α (Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hev : ∀ᶠ k : ℕ in atTop, y k < ε := hy_tendsto (Iio_mem_nhds hε)
      obtain ⟨k, hk⟩ := hev.exists
      refine ⟨r k, hr_pos k, fun s hs_mem hs_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Set.mem_Ici.mp hs_mem)] at hs_dist
      rw [hα_zero, Real.dist_eq, sub_zero]
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hs_mem) with rfl | hs_pos
      · simp [hα_zero, hε]
      · have hmono : α s < α (r k) := hα_strictMono hs_mem (hr_pos k).le hs_dist
        rw [hα_at_r k] at hmono
        have hpos_s : 0 ≤ α s := (hα_pos hs_pos).le
        rw [abs_of_nonneg hpos_s]
        linarith
    · by_cases h1 : 1 < t
      · have hev : α =ᶠ[𝓝 t] fun s ↦ y 0 + (s - 1) := by
          filter_upwards [Ioi_mem_nhds h1] with s hs
          exact hα_ge_one (Set.mem_Ioi.mp hs).le
        exact ((continuousAt_const.add (continuousAt_id.sub continuousAt_const)).congr
          hev.symm).continuousWithinAt
      · push Not at h1
        rcases eq_or_lt_of_le h1 with rfl | ht_lt1
        · let f₁ : ℝ → ℝ := fun s ↦ y 1 + (y 0 - y 1) * ((s - r 1) / (r 0 - r 1))
          let f₂ : ℝ → ℝ := fun s ↦ y 0 + (s - 1)
          have hf₁ : ContinuousAt f₁ 1 := by dsimp [f₁]; fun_prop
          have hf₂ : ContinuousAt f₂ 1 := by dsimp [f₂]; fun_prop
          have hleft : ContinuousWithinAt α (Iic 1) 1 := by
            refine (hf₁.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
            · have hioi : Ioi (r 1) ∈ 𝓝 (1 : ℝ) := by
                rw [← hr_zero]
                exact Ioi_mem_nhds (hr_succ_lt 0)
              filter_upwards [nhdsWithin_le_nhds hioi, self_mem_nhdsWithin] with s hs_gt hs_le
              rw [Set.mem_Iic, ← hr_zero] at hs_le
              exact hα_on_Icc (Set.mem_Ioi.mp hs_gt).le hs_le
            · rw [hα_ge_one le_rfl]
              dsimp [f₁]
              rw [hr_zero]
              have hne : (1 : ℝ) - r 1 ≠ 0 := by
                have hlt : r 1 < 1 := hr_zero ▸ hr_succ_lt 0
                linarith
              field_simp [hne]
              ring
          have hright : ContinuousWithinAt α (Ici 1) 1 := by
            refine (hf₂.continuousWithinAt).congr_of_eventuallyEq ?_ (hα_ge_one le_rfl)
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact hα_ge_one hs
          have hunion : ContinuousWithinAt α (Iic 1 ∪ Ici 1) 1 := hleft.union hright
          rw [Iic_union_Ici] at hunion
          exact ((continuousWithinAt_univ _ _).1 hunion).continuousWithinAt
        · have hk_ne : idx t ≠ 0 := fun h0 ↦ not_le.mpr ht_lt1 ((hidx_eq_zero_iff ht_pos).mp h0)
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
          rw [Nat.succ_eq_add_one] at hk
          have ht_lo : r (k + 1) ≤ t := by
            rw [← hk]
            exact hidx_spec ht_pos
          rcases lt_or_ge t (r k) with ht_hi | hge
          · let f₁ : ℝ → ℝ := fun s ↦
              y (k + 2) + (y (k + 1) - y (k + 2)) * ((s - r (k + 2)) / (r (k + 1) - r (k + 2)))
            let f₂ : ℝ → ℝ := fun s ↦
              y (k + 1) + (y k - y (k + 1)) * ((s - r (k + 1)) / (r k - r (k + 1)))
            have hf₁ : ContinuousAt f₁ t := by dsimp [f₁]; fun_prop
            have hf₂ : ContinuousAt f₂ t := by dsimp [f₂]; fun_prop
            rcases eq_or_lt_of_le ht_lo with rfl | ht_gt
            · have hleft : ContinuousWithinAt α (Iic (r (k + 1))) (r (k + 1)) := by
                refine (hf₁.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
                · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (hr_succ_lt (k + 1))),
                    self_mem_nhdsWithin] with s hs_gt hs_le
                  exact hα_on_Icc (Set.mem_Ioi.mp hs_gt).le hs_le
                · rw [hα_at_r (k + 1)]
                  dsimp [f₁]
                  have hne : r (k + 1) - r (k + 2) ≠ 0 := (sub_pos.mpr (hr_succ_lt (k + 1))).ne'
                  field_simp [hne]
                  ring
              have hright : ContinuousWithinAt α (Ici (r (k + 1))) (r (k + 1)) := by
                refine (hf₂.continuousWithinAt).congr_of_eventuallyEq ?_
                  (hα_on_Icc le_rfl (hr_succ_lt k).le)
                filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hr_succ_lt k)),
                  self_mem_nhdsWithin] with s hs_lt hs_ge
                exact hα_on_Icc hs_ge (Set.mem_Iio.mp hs_lt).le
              have hunion := hleft.union hright
              rw [Iic_union_Ici] at hunion
              exact ((continuousWithinAt_univ _ _).1 hunion).continuousWithinAt
            · have hev : α =ᶠ[𝓝 t] f₂ := by
                filter_upwards [Ioo_mem_nhds ht_gt ht_hi] with s hs
                exact hα_on_Icc hs.1.le hs.2.le
              exact (hf₂.congr hev.symm).continuousWithinAt
          · have hle := hidx_min ht_pos hge
            omega
  have hα_tendsto : Tendsto α atTop atTop := by
    have hev : ∀ᶠ t : ℝ in atTop, α t = y 0 + (t - 1) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact hα_ge_one ht
    rw [tendsto_congr' hev]
    have heq : (fun t : ℝ ↦ y 0 + (t - 1)) = fun t ↦ t + (y 0 - 1) := by
      ext t
      ring
    rw [heq]
    exact tendsto_id.atTop_add (tendsto_const_nhds (x := y 0 - 1))
  refine ⟨α, ⟨⟨hα_cont, hα_zero, hα_strictMono⟩, hα_tendsto⟩, fun z ↦ ?_⟩
  rcases eq_or_lt_of_le (hG_nonneg z) with hGz0 | hGz_pos
  · rw [← hGz0, hα_zero, neg_zero]
    exact hD_bdry z hGz0.symm
  · by_cases hGz1 : 1 ≤ G z
    · rw [hα_ge_one hGz1, hy_zero]
      have hD_le : -M ≤ D z := (abs_le.mp (hD_bound z)).1
      linarith
    · push Not at hGz1
      have hk_ne : idx (G z) ≠ 0 := fun h0 ↦ not_le.mpr hGz1 ((hidx_eq_zero_iff hGz_pos).mp h0)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      rw [Nat.succ_eq_add_one] at hk
      have hlo : r (k + 1) ≤ G z := by
        rw [← hk]
        exact hidx_spec hGz_pos
      rcases lt_or_ge (G z) (r k) with hhi | hge
      · have hα_ge : y (k + 1) ≤ α (G z) := (hα_bounds_Icc hlo hhi.le).1
        cases k with
        | zero =>
          have hy1 : y 1 = M := by
            dsimp [y]
            push_cast
            ring
          have hD_le : -M ≤ D z := (abs_le.mp (hD_bound z)).1
          linarith
        | succ m =>
          have hlt_δ : G z < δ (m + 1) := lt_trans hhi (hr_lt_δ (m + 1) (Nat.succ_pos m))
          have hD_gt : -((1 : ℝ) / ((m : ℝ) + 2)) < D z := by
            have h1 := hδ_spec (m + 1) z hlt_δ
            push_cast at h1
            rw [one_div] at h1
            have h2 : (1 : ℝ) / ((m : ℝ) + 2) = ((m : ℝ) + 1 + 1)⁻¹ := by
              rw [one_div]
              congr 1
              ring
            linarith
          have hy_ge : (1 : ℝ) / ((m : ℝ) + 2) ≤ y (m + 2) := by
            dsimp [y]
            push_cast
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) m]
          linarith
      · have hle := hidx_min hGz_pos hge
        omega

end Majorant

section BackupFeasibility

variable {n m : ℕ}

private lemma hasDerivWithinAt_comp_flow
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH : ContDiff ℝ 1 H)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasDerivWithinAt (fun t ↦ H (φ_b t z))
      (fderiv ℝ H z (closedLoopField f g k_b z)) (Ici 0) 0 := by
  have h0 : φ_b 0 z = z := (ODE.isGlobalForwardODESol_iff.mp (hback.flow_sol z)).1
  have hflow_deriv :
      HasDerivWithinAt (fun t ↦ φ_b t z) (closedLoopField f g k_b z) (Ici 0) 0 := by
    have h1 := (ODE.isGlobalForwardODESol_iff.mp (hback.flow_sol z)).2.2 0 le_rfl
    rwa [h0] at h1
  have hH_diff : DifferentiableAt ℝ H (φ_b 0 z) := hH.differentiable one_ne_zero (φ_b 0 z)
  have h2 := hH_diff.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hflow_deriv
  rwa [h0] at h2

private lemma hasDerivWithinAt_composedHDot
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH : ContDiff ℝ 1 H)
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {θ : ℝ} (hθ : 0 ≤ θ) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivWithinAt (fun t ↦ H (φ_b θ (φ_b t x)))
      (composedHDot H f g φ_b θ x (k_b x)) (Ici 0) 0 := by
  have hcomp_c1 : ContDiff ℝ 1 (fun y ↦ H (φ_b θ y)) :=
    hH.comp (contDiff_flow_of_isGlobalForwardODESol hfb_c1 hback.flow_sol hθ)
  have hderiv := hasDerivWithinAt_comp_flow hback hcomp_c1 x
  rwa [closedLoopField_apply, ← composedHDot_apply] at hderiv

/-- **Boundary nonnegativity of $\dot{h}(\phi_{\rm b}(\theta, x), k_{\rm b}(x))$**: if
$x \in \mathcal{S}_{\rm I}(T)$, the closed-loop backup field $f_{\rm b} = f + g k_{\rm b}$ is
$C^1$, and $h(\phi_{\rm b}(\theta, x)) = 0$ for some $\theta \in [0, T]$, then
$\dot{h}(\phi_{\rm b}(\theta, x), k_{\rm b}(x)) \ge 0$. -/
theorem composedHDot_nonneg_of_eq_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {T : ℝ} (hT : 0 ≤ T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ backupEnlargedSet h h_b φ_b T)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) T)
    (hzero : h (φ_b θ x) = 0) :
    0 ≤ composedHDot h f g φ_b θ x (k_b x) := by
  have h0 : φ_b 0 x = x := (ODE.isGlobalForwardODESol_iff.mp (hback.flow_sol x)).1
  refine right_deriv_nonneg_of_nonneg_on_Ici (fun t ht ↦ ?_) (by simp [h0, hzero])
    (hasDerivWithinAt_composedHDot hback.reg_h.1 hback hfb_c1 hθ.1 x)
  exact (mem_backupEnlargedSet_iff.mp (backup_flow_mem hback hT hx ht)).1 θ hθ

/-- **Boundary nonnegativity of $\dot{h}_{\rm b}(\phi_{\rm b}(T, x), k_{\rm b}(x))$**: if
$x \in \mathcal{S}_{\rm I}(T)$, the closed-loop backup field $f_{\rm b} = f + g k_{\rm b}$ is
$C^1$, and $h_{\rm b}(\phi_{\rm b}(T, x)) = 0$, then
$\dot{h}_{\rm b}(\phi_{\rm b}(T, x), k_{\rm b}(x)) \ge 0$. -/
theorem composedHbDot_nonneg_of_eq_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {T : ℝ} (hT : 0 ≤ T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ backupEnlargedSet h h_b φ_b T)
    (hzero : h_b (φ_b T x) = 0) :
    0 ≤ composedHDot h_b f g φ_b T x (k_b x) := by
  have h0 : φ_b 0 x = x := (ODE.isGlobalForwardODESol_iff.mp (hback.flow_sol x)).1
  refine right_deriv_nonneg_of_nonneg_on_Ici (fun t ht ↦ ?_) (by simp [h0, hzero])
    (hasDerivWithinAt_composedHDot hback.reg_hb.1 hback hfb_c1 hT x)
  exact (mem_backupEnlargedSet_iff.mp (backup_flow_mem hback hT hx ht)).2

private lemma min_zero_fderiv_le_composedHDot
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ} (hH : ContDiff ℝ 1 H)
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {θ : ℝ} (hθ : 0 ≤ θ) (x : EuclideanSpace ℝ (Fin n)) :
    min 0 (fderiv ℝ H (φ_b θ x) (closedLoopField f g k_b (φ_b θ x))) ≤
      composedHDot H f g φ_b θ x (k_b x) := by
  have h0 : φ_b 0 x = x := (ODE.isGlobalForwardODESol_iff.mp (hback.flow_sol x)).1
  have hderiv₁ := hasDerivWithinAt_composedHDot hH hback hfb_c1 hθ x
  have hderiv₂_raw := hasDerivWithinAt_comp_flow hback hH (φ_b θ x)
  have hy0 : φ_b 0 (φ_b θ x) = φ_b θ x :=
    (ODE.isGlobalForwardODESol_iff.mp (hback.flow_sol (φ_b θ x))).1
  have hderiv₂ :
      HasDerivWithinAt (fun t ↦ H (φ_b θ (φ_b t x)))
        (fderiv ℝ H (φ_b θ x) (closedLoopField f g k_b (φ_b θ x))) (Ici 0) 0 :=
    hderiv₂_raw.congr
      (fun t ht ↦ by
        rw [← backupFlow_add hback hθ ht x, add_comm θ t, backupFlow_add hback ht hθ x])
      (by rw [h0, hy0])
  have heq : fderiv ℝ H (φ_b θ x) (closedLoopField f g k_b (φ_b θ x)) =
      composedHDot H f g φ_b θ x (k_b x) :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hderiv₂ hderiv₁
  rw [← heq]
  exact min_le_right 0 _

/-- **Backup controller feasibility on compact enlarged backup sets**: under backup assumptions
(`IsBackupData`), if the closed-loop backup field $f_{\rm b} = f + g k_{\rm b}$ is $C^1$ and
$\mathcal{S}_{\rm I}(T)$ is compact, then there exist $\alpha, \alpha_{\rm b} \in
\mathcal{K}_\infty$ such that for all $x \in \mathcal{S}_{\rm I}(T)$,
$\dot{h}(\phi_{\rm b}(\theta, x), k_{\rm b}(x)) \ge -\alpha(h(\phi_{\rm b}(\theta, x)))$ for all
$\theta \in [0, T]$ and $\dot{h}_{\rm b}(\phi_{\rm b}(T, x), k_{\rm b}(x)) \ge
-\alpha_{\rm b}(h_{\rm b}(\phi_{\rm b}(T, x)))$. -/
theorem backup_feasibility
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {T : ℝ} (hT : 0 ≤ T)
    (hSI_comp : IsCompact (backupEnlargedSet h h_b φ_b T)) :
    ∃ α α_b : ℝ → ℝ, ODE.IsClassKInf α ∧ ODE.IsClassKInf α_b ∧
      ∀ x ∈ backupEnlargedSet h h_b φ_b T,
        (∀ θ ∈ Icc (0 : ℝ) T,
          -(α (h (φ_b θ x))) ≤ composedHDot h f g φ_b θ x (k_b x)) ∧
        -(α_b (h_b (φ_b T x))) ≤ composedHDot h_b f g φ_b T x (k_b x) := by
  have hSI_compactSpace : CompactSpace (backupEnlargedSet h h_b φ_b T) :=
    isCompact_iff_compactSpace.mp hSI_comp
  have hprod_compact : CompactSpace (Icc (0 : ℝ) T × backupEnlargedSet h h_b φ_b T) :=
    inferInstance
  have hvb_cont : Continuous (closedLoopField f g k_b) := hfb_c1.continuous
  have hφ_contOn :
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ_b p.1 p.2)
        (Icc (0 : ℝ) T ×ˢ univ) :=
    continuousOn_flow_of_contDiff hfb_c1 hback.flow_sol hT
  have h0 : ∀ z, φ_b 0 z = z := fun z ↦ (ODE.isGlobalForwardODESol_iff.mp (hback.flow_sol z)).1
  have hmap₁ : Continuous (fun p : Icc (0 : ℝ) T × backupEnlargedSet h h_b φ_b T ↦
      (p.1.1, p.2.1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hφ₁_cont : Continuous (fun p : Icc (0 : ℝ) T × backupEnlargedSet h h_b φ_b T ↦
      φ_b p.1.1 p.2.1) :=
    hφ_contOn.comp_continuous hmap₁ fun p ↦ ⟨p.1.2, mem_univ _⟩
  let G₁ : Icc (0 : ℝ) T × backupEnlargedSet h h_b φ_b T → ℝ :=
    fun p ↦ h (φ_b p.1.1 p.2.1)
  let D₁ : Icc (0 : ℝ) T × backupEnlargedSet h h_b φ_b T → ℝ :=
    fun p ↦ min 0 (fderiv ℝ h (φ_b p.1.1 p.2.1) (closedLoopField f g k_b (φ_b p.1.1 p.2.1)))
  have hG₁_cont : Continuous G₁ := hback.reg_h.1.continuous.comp hφ₁_cont
  have hD₁_cont : Continuous D₁ := by
    have hfd_comp : Continuous (fun p : Icc (0 : ℝ) T × backupEnlargedSet h h_b φ_b T ↦
        fderiv ℝ h (φ_b p.1.1 p.2.1)) :=
      (hback.reg_h.1.continuous_fderiv one_ne_zero).comp hφ₁_cont
    have hv_comp : Continuous (fun p : Icc (0 : ℝ) T × backupEnlargedSet h h_b φ_b T ↦
        closedLoopField f g k_b (φ_b p.1.1 p.2.1)) :=
      hvb_cont.comp hφ₁_cont
    exact continuous_const.min (hfd_comp.clm_apply hv_comp)
  obtain ⟨α, hα, hα_maj⟩ := exists_classKInf_majorant_of_compact hG₁_cont hD₁_cont
    (fun p ↦ (mem_backupEnlargedSet_iff.mp p.2.2).1 p.1.1 p.1.2)
    (fun p hz ↦ by
      refine le_min le_rfl ?_
      have hy_mem : φ_b p.1.1 p.2.1 ∈ backupEnlargedSet h h_b φ_b T :=
        backup_flow_mem hback hT p.2.2 p.1.2.1
      refine right_deriv_nonneg_of_nonneg_on_Ici (fun t ht ↦ ?_) (by rw [h0]; exact hz)
        (hasDerivWithinAt_comp_flow hback hback.reg_h.1 (φ_b p.1.1 p.2.1))
      exact backupEnlargedSet_subset_safe hT h0 (backup_flow_mem hback hT hy_mem ht))
  have hmap₂ : Continuous (fun x : backupEnlargedSet h h_b φ_b T ↦ (T, x.1)) :=
    continuous_const.prodMk continuous_subtype_val
  have hφ₂_cont : Continuous (fun x : backupEnlargedSet h h_b φ_b T ↦ φ_b T x.1) :=
    hφ_contOn.comp_continuous hmap₂ fun _ ↦ ⟨⟨hT, le_rfl⟩, mem_univ _⟩
  let G₂ : backupEnlargedSet h h_b φ_b T → ℝ := fun x ↦ h_b (φ_b T x.1)
  let D₂ : backupEnlargedSet h h_b φ_b T → ℝ :=
    fun x ↦ min 0 (fderiv ℝ h_b (φ_b T x.1) (closedLoopField f g k_b (φ_b T x.1)))
  have hG₂_cont : Continuous G₂ := hback.reg_hb.1.continuous.comp hφ₂_cont
  have hD₂_cont : Continuous D₂ := by
    have hfd_comp : Continuous (fun x : backupEnlargedSet h h_b φ_b T ↦
        fderiv ℝ h_b (φ_b T x.1)) :=
      (hback.reg_hb.1.continuous_fderiv one_ne_zero).comp hφ₂_cont
    have hv_comp : Continuous (fun x : backupEnlargedSet h h_b φ_b T ↦
        closedLoopField f g k_b (φ_b T x.1)) :=
      hvb_cont.comp hφ₂_cont
    exact continuous_const.min (hfd_comp.clm_apply hv_comp)
  obtain ⟨α_b, hαb, hαb_maj⟩ := exists_classKInf_majorant_of_compact hG₂_cont hD₂_cont
    (fun x ↦ (mem_backupEnlargedSet_iff.mp x.2).2)
    (fun x hz ↦ by
      refine le_min le_rfl ?_
      have hsb_mem : φ_b T x.1 ∈ superlevelSet h_b := (mem_backupEnlargedSet_iff.mp x.2).2
      refine right_deriv_nonneg_of_nonneg_on_Ici
        (fun t ht ↦ hback.backup_inv (φ_b T x.1) hsb_mem t ht)
        (by rw [h0]; exact hz)
        (hasDerivWithinAt_comp_flow hback hback.reg_hb.1 (φ_b T x.1)))
  refine ⟨α, α_b, hα, hαb, fun x hx ↦ ⟨fun θ hθ ↦ ?_, ?_⟩⟩
  · exact (hα_maj (⟨θ, hθ⟩, ⟨x, hx⟩)).trans
      (min_zero_fderiv_le_composedHDot hback.reg_h.1 hback hfb_c1 hθ.1 x)
  · exact (hαb_maj ⟨x, hx⟩).trans
      (min_zero_fderiv_le_composedHDot hback.reg_hb.1 hback hfb_c1 hT x)

end BackupFeasibility

end Papers.arxiv_2303_03247
