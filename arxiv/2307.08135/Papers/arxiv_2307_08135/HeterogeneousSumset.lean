module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritro Pathak, "Open intervals in sums and
   products of Cantor sets", arXiv:2307.08135 (2023-07-16 preprint),
   https://arxiv.org/abs/2307.08135. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_08135.Prelims

/-!
# Heterogeneous Sumsets: Theorem 4

This module formalizes **Theorem 4** (Section 2, lines 205–228; Section 5, lines 597–705) of
`arXiv:2307.08135`: given central Cantor set parameter sequences
$\alpha_1 \ge \dots \ge \alpha_n$ and $\beta_1 \ge \dots \ge \beta_p$ in $(0, 1)$ with
$\alpha_1 = \beta_1$, $n = n_1 + n_2$, $p = r_1 + r_2$, and the Section 5 sum inequalities
holding, both $\tilde{I}$ (line 220) and the symmetric $\alpha \leftrightarrow \beta$ interval
(line 704, corrected for $n \leftrightarrow p$) are contained in the heterogeneous power sumset
$\Gamma = \bigl\{\sum_{i=1}^n c_i^m + \sum_{j=1}^p d_j^m : c_i \in C_{\alpha_i},\
  d_j \in C_{\beta_j}\bigr\}$.

## Main declarations

- `Papers.arxiv_2307_08135.heteroSumGamma`, `Papers.arxiv_2307_08135.heteroSumInterval`,
  `Papers.arxiv_2307_08135.heteroSumIntervalSymm`
- `Papers.arxiv_2307_08135.theorem4_heteroSumInterval_subset`,
  `Papers.arxiv_2307_08135.theorem4_heteroSumIntervalSymm_subset`

## Source correspondence

- `main.tex`:
  - Section 2, Theorem 4 (lines 205–228): `heteroSumGamma`, `heteroSumInterval`,
    `theorem4_heteroSumInterval_subset`
  - Section 5, Theorem 4 proof and symmetric remark (lines 597–705):
    `heteroSumIntervalSymm`, `theorem4_heteroSumIntervalSymm_subset`

## Formalization Notes

At line 704 of Section 5, when swapping the roles of $\alpha$ and $\beta$ ($n \leftrightarrow p$),
the summation index upper bound and additive constant remain written with $n$ and $p$ instead of
$p$ and $n$; `heteroSumIntervalSymm` uses the swapped indices $i = 2, \dots, p$ and additive
constants $n \pm 1$ matching the symmetric sumset.
-/

@[expose] public section

namespace Papers.arxiv_2307_08135

open PaperLib.MeasureTheory Set Filter

section HeterogeneousSumsetDefs

/-- The heterogeneous $m$-th power sumset
$\Gamma(\alpha, \beta, m) =
\bigl\{\sum_{i=1}^n c_i^m + \sum_{j=1}^p d_j^m : c_i \in C_{\alpha_i}, d_j \in C_{\beta_j}\bigr\}$.
-/
noncomputable def heteroSumGamma {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) (m : ℕ) : Set ℝ :=
  (fun cd : (Fin n → ℝ) × (Fin p → ℝ) ↦ ∑ i, cd.1 i ^ m + ∑ j, cd.2 j ^ m) ''
    ((Set.univ.pi fun i ↦ centralCantorSet (α i)) ×ˢ (Set.univ.pi fun j ↦ centralCantorSet (β j)))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.heteroSumGamma`. -/
lemma heteroSumGamma_def {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) (m : ℕ) :
    heteroSumGamma α β m =
      (fun cd : (Fin n → ℝ) × (Fin p → ℝ) ↦ ∑ i, cd.1 i ^ m + ∑ j, cd.2 j ^ m) ''
        ((Set.univ.pi fun i ↦ centralCantorSet (α i)) ×ˢ
          (Set.univ.pi fun j ↦ centralCantorSet (β j))) := rfl

/-- Membership characterization for `Papers.arxiv_2307_08135.heteroSumGamma`. -/
@[simp, grind =]
lemma mem_heteroSumGamma_iff {n p m : ℕ} {α : Fin n → ℝ} {β : Fin p → ℝ} {z : ℝ} :
    z ∈ heteroSumGamma α β m ↔
      ∃ (c : Fin n → ℝ) (d : Fin p → ℝ),
        (∀ i, c i ∈ centralCantorSet (α i)) ∧ (∀ j, d j ∈ centralCantorSet (β j)) ∧
          ∑ i, c i ^ m + ∑ j, d j ^ m = z := by
  simp only [heteroSumGamma_def, Set.mem_image, Set.mem_prod, Set.mem_pi, Set.mem_univ,
    forall_true_left, Prod.exists]
  exact ⟨fun ⟨c, d, ⟨hc, hd⟩, hsum⟩ ↦ ⟨c, d, hc, hd, hsum⟩,
    fun ⟨c, d, hc, hd, hsum⟩ ↦ ⟨c, d, ⟨hc, hd⟩, hsum⟩⟩

/-- Primary target interval $\tilde{I}$ of Theorem 4 (Section 2, line 220):
$\bigl[\sum_{i=2}^n \bigl(\frac{1+\alpha_i}{2}\bigr)^m + (p - 1) +
  2\bigl(\frac{1+\beta_1}{2}\bigr)^m,\
  \sum_{i=2}^n \bigl(\frac{1+\alpha_i}{2}\bigr)^m + (p + 1)\bigr]$. -/
noncomputable def heteroSumInterval {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) (m : ℕ) :
    Set ℝ :=
  let tailSum := ∑ i : Fin n, if 0 < i.val then ((1 + α i) / 2) ^ m else 0
  let b1 := if h : 0 < p then β ⟨0, h⟩ else 0
  Set.Icc
    (tailSum + ((p : ℝ) - 1) + 2 * ((1 + b1) / 2) ^ m)
    (tailSum + ((p : ℝ) + 1))

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.heteroSumInterval`. -/
lemma heteroSumInterval_def {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) (m : ℕ) :
    heteroSumInterval α β m =
      Set.Icc
        ((∑ i : Fin n, if 0 < i.val then ((1 + α i) / 2) ^ m else 0) +
          ((p : ℝ) - 1) + 2 * ((1 + (if h : 0 < p then β ⟨0, h⟩ else 0)) / 2) ^ m)
        ((∑ i : Fin n, if 0 < i.val then ((1 + α i) / 2) ^ m else 0) + ((p : ℝ) + 1)) := rfl

/-- Symmetric target interval of Theorem 4 obtained by interchanging $\alpha$ and $\beta$
(Section 5, line 704 corrected for $p \leftrightarrow n$). -/
noncomputable def heteroSumIntervalSymm {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ)
    (m : ℕ) : Set ℝ :=
  heteroSumInterval β α m

/-- Explicit unfolding equation for `Papers.arxiv_2307_08135.heteroSumIntervalSymm`. -/
lemma heteroSumIntervalSymm_def {n p : ℕ} (α : Fin n → ℝ) (β : Fin p → ℝ) (m : ℕ) :
    heteroSumIntervalSymm α β m = heteroSumInterval β α m := rfl

end HeterogeneousSumsetDefs

section HeterogeneousSumsetProofs

private lemma pow_biLipschitz_rightHalf {α : ℝ} (h0 : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) :
    let u := (1 + α) / 2
    StrictMonoOn (fun x : ℝ ↦ x ^ m) (Set.Icc u 1) ∧
      ∀ x y, x ∈ Set.Icc u 1 → y ∈ Set.Icc u 1 → x ≤ y →
        (m : ℝ) * u ^ (m - 1) * (y - x) ≤ y ^ m - x ^ m ∧
          y ^ m - x ^ m ≤ (m : ℝ) * (y - x) := by
  intro u
  have hu_pos : 0 < u := by dsimp [u]; linarith
  refine ⟨fun x hx _ _ hxy ↦ pow_lt_pow_left₀ hxy (hu_pos.le.trans hx.1) (by omega), ?_⟩
  intro x y hx hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ m) (Set.Icc x y) := (continuous_pow m).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun z : ℝ ↦ z ^ m) ((m : ℝ) * t ^ (m - 1)) t :=
      fun t _ ↦ hasDerivAt_pow m t
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ m)
      (fun t ↦ (m : ℝ) * t ^ (m - 1)) hlt hcont hderiv
    have hpos : 0 < y - x := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hmv
    have hcu : u ≤ c := hx.1.trans hc.1.le
    have hc_pos : 0 ≤ c := hu_pos.le.trans hcu
    have hc1 : c ≤ 1 := hc.2.le.trans hy.2
    have hpow_l : u ^ (m - 1) ≤ c ^ (m - 1) := pow_le_pow_left₀ hu_pos.le hcu (m - 1)
    have hpow_u : c ^ (m - 1) ≤ 1 := pow_le_one₀ hc_pos hc1
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (m : ℝ) * u ^ (m - 1) * (y - x) ≤ (m : ℝ) * c ^ (m - 1) * (y - x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_l hm_nn) hpos.le
    have h2 : (m : ℝ) * c ^ (m - 1) * (y - x) ≤ (m : ℝ) * (y - x) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hm_nn hpow_u) hpos.le
    rw [← hmv]
    exact ⟨h1, h2⟩

private lemma branch_Icc_eq_rightHalf_hetero {γ : ℝ} :
    Set.Icc (centralBranchLeft γ 1 (fun _ ↦ true))
        (centralBranchLeft γ 1 (fun _ ↦ true) + ((1 - γ) / 2) ^ 1) =
      Set.Icc ((1 + γ) / 2) 1 := by
  simp only [centralBranchLeft_succ, ↓reduceIte, centralBranchLeft_zero, mul_zero,
    add_zero, pow_one]
  congr 1
  ring

private lemma hetero_component_facts {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {m : ℕ} (hm : 1 ≤ m) :
    let u := (1 + γ) / 2
    let r := (1 - γ) / 2
    let F := (fun x : ℝ ↦ x ^ m) '' (centralCantorSet γ ∩ Set.Icc u 1)
    let τ := u ^ (m - 1) * r / γ
    IsCompact F ∧ F.Nonempty ∧ 0 < τ ∧ HasThickness F τ ∧
      sInf F = u ^ m ∧ sSup F = 1 ∧
      u ^ (m - 1) * r < τ / (1 + τ) ∧
      (∀ d : ℝ, 0 ≤ d → d ≤ 1 → u ^ (m - 1) * r * d ≤ sSup F - sInf F) := by
  intro u r F τ
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_lt : u < 1 := by dsimp [u]; linarith
  have hr_pos : 0 < r := by dsimp [r]; linarith
  let w₁ : Fin 1 → Bool := fun _ ↦ true
  have hI₀ : Set.Icc (centralBranchLeft γ 1 w₁) (centralBranchLeft γ 1 w₁ + r ^ 1) =
      Set.Icc u 1 := branch_Icc_eq_rightHalf_hetero
  let K := centralCantorSet γ ∩ Set.Icc u 1
  have hK_comp : IsCompact K := (isCompact_centralCantorSet h0.le h1).inter_right isClosed_Icc
  have hF_comp : IsCompact F := hK_comp.image_of_continuousOn (continuous_pow m).continuousOn
  have ha_mem : u ∈ K :=
    ⟨one_add_div_two_mem_centralCantorSet h0.le h1.le, left_mem_Icc.mpr hu_lt.le⟩
  have hb_mem : (1 : ℝ) ∈ K := ⟨one_mem_centralCantorSet γ, right_mem_Icc.mpr hu_lt.le⟩
  have hF_ne : F.Nonempty := ⟨u ^ m, mem_image_of_mem _ ha_mem⟩
  obtain ⟨hmono, hlip⟩ := pow_biLipschitz_rightHalf h0 hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hinf : sInf F = u ^ m := by
    refine le_antisymm (csInf_le hF_comp.bddBelow (mem_image_of_mem _ ha_mem)) ?_
    refine le_csInf hF_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hmono.monotoneOn ha_mem.2 hx.2 hx.2.1
  have hsup : sSup F = 1 := by
    rw [← one_pow m]
    refine le_antisymm (csSup_le hF_ne ?_) (le_csSup hF_comp.bddAbove (mem_image_of_mem _ hb_mem))
    rintro _ ⟨x, hx, rfl⟩
    exact hmono.monotoneOn hx.2 hb_mem.2 hx.2.2
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have hT_raw := hasThickness_image_of_strictMonoOn h0 h1 w₁ (mul_pos hm_pos (pow_pos hu_pos _))
    (by nlinarith [pow_le_one₀ hu_pos.le hu_lt.le (n := m - 1)]) (hI₀ ▸ hmono)
    (fun x y hx hy hxy ↦ hlip x y (hI₀ ▸ hx) (hI₀ ▸ hy) hxy)
  have hτ_eq : ((m : ℝ) * u ^ (m - 1) / (m : ℝ)) * ((1 - γ) / (2 * γ)) = τ := by
    dsimp [τ, r]
    field_simp [hm_pos.ne']
  rw [hI₀, hτ_eq] at hT_raw
  have ht_gt : u ^ (m - 1) * r < τ / (1 + τ) := by
    have hpow_le : u ^ (m - 1) ≤ 1 := pow_le_one₀ hu_pos.le hu_lt.le
    have hden_lt : γ + u ^ (m - 1) * r < 1 := by
      have : γ + r = u := by dsimp [u, r]; ring
      nlinarith
    have hden_pos : 0 < γ + u ^ (m - 1) * r := by positivity
    have h1τ : 1 + τ = (γ + u ^ (m - 1) * r) / γ := by
      dsimp [τ]
      field_simp [h0.ne']
    have hdiv : τ / (1 + τ) = u ^ (m - 1) * r / (γ + u ^ (m - 1) * r) := by
      rw [h1τ]
      dsimp [τ]
      field_simp [h0.ne', hden_pos.ne']
    rw [hdiv, lt_div_iff₀ hden_pos]
    nlinarith [mul_pos (pow_pos hu_pos (m - 1)) hr_pos]
  have hspan_bd : ∀ d : ℝ, 0 ≤ d → d ≤ 1 → u ^ (m - 1) * r * d ≤ sSup F - sInf F := by
    intro d _ hd1
    rw [hsup, hinf]
    have hmv := (hlip u 1 ha_mem.2 hb_mem.2 hu_lt.le).1
    rw [one_pow, show (1 : ℝ) - u = r by dsimp [u, r]; ring] at hmv
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc u ^ (m - 1) * r * d
        ≤ u ^ (m - 1) * r * 1 := mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ ≤ (m : ℝ) * u ^ (m - 1) * r := by nlinarith [mul_pos (pow_pos hu_pos (m - 1)) hr_pos]
      _ ≤ 1 - u ^ m := hmv
  exact ⟨hF_comp, hF_ne, hτ_pos, hT_raw, hinf, hsup, ht_gt, hspan_bd⟩

private lemma hetero_sumset_cover {n p m : ℕ} (hm : 1 ≤ m) {α : Fin n → ℝ} {β : Fin p → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ j, β j ∈ Set.Ioo 0 1)
    {n₁ r₁ : ℕ}
    (hα_tail : (∑ i : Fin n, if n₁ ≤ i.val then
        ((1 + α i) / 2) ^ (m - 1) * ((1 - α i) / 2) else 0) > 1)
    (hβ_tail : (∑ j : Fin p, if r₁ ≤ j.val then
        ((1 + β j) / 2) ^ (m - 1) * ((1 - β j) / 2) else 0) > 1) :
    Set.Icc
        (∑ i, ((1 + α i) / 2) ^ m + ∑ j, ((1 + β j) / 2) ^ m)
        ((n : ℝ) + p) ⊆
      heteroSumGamma α β m := by
  let γ : Fin (n + p) → ℝ := Fin.append α β
  have hγ_mem : ∀ k : Fin (n + p), γ k ∈ Set.Ioo 0 1 := by
    intro k
    rcases lt_or_ge k.val n with hlt | hge
    · let i : Fin n := ⟨k.val, hlt⟩
      have hk : k = Fin.castAdd p i := Fin.ext rfl
      rw [hk, show γ (Fin.castAdd p i) = α i from Fin.append_left α β i]
      exact hα_mem i
    · let j : Fin p := ⟨k.val - n, by omega⟩
      have hk : k = Fin.natAdd n j := Fin.ext (by simp [j]; omega)
      rw [hk, show γ (Fin.natAdd n j) = β j from Fin.append_right α β j]
      exact hβ_mem j
  let F : Fin (n + p) → Set ℝ := fun k ↦
    (fun x : ℝ ↦ x ^ m) '' (centralCantorSet (γ k) ∩ Set.Icc ((1 + γ k) / 2) 1)
  let τ : Fin (n + p) → ℝ := fun k ↦
    ((1 + γ k) / 2) ^ (m - 1) * ((1 - γ k) / 2) / γ k
  have hcomp : ∀ k, IsCompact (F k) := fun k ↦
    (hetero_component_facts (hγ_mem k).1 (hγ_mem k).2 hm).1
  have hne : ∀ k, (F k).Nonempty := fun k ↦
    (hetero_component_facts (hγ_mem k).1 (hγ_mem k).2 hm).2.1
  have hτ : ∀ k, 0 < τ k := fun k ↦
    (hetero_component_facts (hγ_mem k).1 (hγ_mem k).2 hm).2.2.1
  have hT : ∀ k, HasThickness (F k) (τ k) := fun k ↦
    (hetero_component_facts (hγ_mem k).1 (hγ_mem k).2 hm).2.2.2.1
  have hinf : ∀ k, sInf (F k) = ((1 + γ k) / 2) ^ m := fun k ↦
    (hetero_component_facts (hγ_mem k).1 (hγ_mem k).2 hm).2.2.2.2.1
  have hsup : ∀ k, sSup (F k) = 1 := fun k ↦
    (hetero_component_facts (hγ_mem k).1 (hγ_mem k).2 hm).2.2.2.2.2.1
  have ht_gt : ∀ k, ((1 + γ k) / 2) ^ (m - 1) * ((1 - γ k) / 2) < τ k / (1 + τ k) := fun k ↦
    (hetero_component_facts (hγ_mem k).1 (hγ_mem k).2 hm).2.2.2.2.2.2.1
  have hspan : ∀ (k : Fin (n + p)) (d : ℝ), 0 ≤ d → d ≤ 1 →
      ((1 + γ k) / 2) ^ (m - 1) * ((1 - γ k) / 2) * d ≤ sSup (F k) - sInf (F k) := fun k ↦
    (hetero_component_facts (hγ_mem k).1 (hγ_mem k).2 hm).2.2.2.2.2.2.2
  have hgap_cov : ∀ (k₀ : Fin (n + p)) (u v : ℝ), IsBoundedGap (F k₀) u v →
      v - u ≤ ∑ k ∈ Finset.univ.erase k₀,
        min (sSup (F k) - sInf (F k)) ((τ k / (1 + τ k)) * ((1 + τ k₀) * (v - u))) := by
    intro k₀ u v huv
    rw [isBoundedGap_iff] at huv
    have huv_pos : 0 < v - u := sub_pos.mpr huv.1
    have huv_le_span : v - u ≤ sSup (F k₀) - sInf (F k₀) :=
      sub_le_sub (le_csSup (hcomp k₀).bddAbove huv.2.2.1) (csInf_le (hcomp k₀).bddBelow huv.2.1)
    have hinf_pos : 0 < ((1 + γ k₀) / 2) ^ m := by
      have := (hγ_mem k₀).1
      positivity
    have huv_le1 : v - u ≤ 1 := by
      rw [hsup k₀, hinf k₀] at huv_le_span
      linarith
    have hterm_ge : ∀ k : Fin (n + p),
        ((1 + γ k) / 2) ^ (m - 1) * ((1 - γ k) / 2) * (v - u) ≤
          min (sSup (F k) - sInf (F k)) ((τ k / (1 + τ k)) * ((1 + τ k₀) * (v - u))) := by
      intro k
      refine le_min (hspan k (v - u) huv_pos.le huv_le1) ?_
      have h1τ : (1 : ℝ) ≤ 1 + τ k₀ := by linarith [hτ k₀]
      have ht_le : ((1 + γ k) / 2) ^ (m - 1) * ((1 - γ k) / 2) ≤
          (τ k / (1 + τ k)) * (1 + τ k₀) :=
        (ht_gt k).le.trans (le_mul_of_one_le_right (div_nonneg (hτ k).le (by linarith [hτ k])) h1τ)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ht_le huv_pos.le
    let w : Fin (n + p) → ℝ := fun k ↦
      min (sSup (F k) - sInf (F k)) ((τ k / (1 + τ k)) * ((1 + τ k₀) * (v - u)))
    have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ le_min
      (sub_nonneg.mpr (csInf_le_csSup (hne k) (hcomp k).bddBelow (hcomp k).bddAbove))
      (by have := hτ k; have := hτ k₀; positivity)
    change v - u ≤ ∑ k ∈ Finset.univ.erase k₀, w k
    rcases lt_or_ge k₀.val n with hk₀_lt | hk₀_ge
    · let S_β : Finset (Fin (n + p)) := Finset.univ.image (Fin.natAdd n)
      have hS_sub : S_β ⊆ Finset.univ.erase k₀ := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨j, _, rfl⟩ := hk
        exact Finset.mem_erase.mpr ⟨fun heq ↦ by
          have hv := congrArg Fin.val heq
          simp only [Fin.val_natAdd] at hv
          omega, Finset.mem_univ _⟩
      have hsum_β :
          ∑ k ∈ S_β, w k = ∑ j : Fin p, w (Fin.natAdd n j) := by
        rw [Finset.sum_image]
        intro a _ b _ heq
        exact Fin.ext (by
          have hv := congrArg Fin.val heq
          simpa [Fin.val_natAdd] using hv)
      have hlower_β : (∑ j : Fin p, if r₁ ≤ j.val then
            ((1 + β j) / 2) ^ (m - 1) * ((1 - β j) / 2) else 0) * (v - u) ≤
          ∑ j : Fin p, w (Fin.natAdd n j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hj
        · have hγ_eq : γ (Fin.natAdd n j) = β j := Fin.append_right α β j
          simpa [w, hγ_eq] using hterm_ge (Fin.natAdd n j)
        · rw [zero_mul]
          exact hw_nn _
      calc v - u ≤ (∑ j : Fin p, if r₁ ≤ j.val then
              ((1 + β j) / 2) ^ (m - 1) * ((1 - β j) / 2) else 0) * (v - u) :=
            le_mul_of_one_le_left huv_pos.le hβ_tail.le
        _ ≤ ∑ j : Fin p, w (Fin.natAdd n j) := hlower_β
        _ = ∑ k ∈ S_β, w k := hsum_β.symm
        _ ≤ ∑ k ∈ Finset.univ.erase k₀, w k :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦ hw_nn k
    · let S_α : Finset (Fin (n + p)) := Finset.univ.image (Fin.castAdd p)
      have hS_sub : S_α ⊆ Finset.univ.erase k₀ := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨i, _, rfl⟩ := hk
        exact Finset.mem_erase.mpr ⟨fun heq ↦ by
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castAdd] at hv
          omega, Finset.mem_univ _⟩
      have hsum_α :
          ∑ k ∈ S_α, w k = ∑ i : Fin n, w (Fin.castAdd p i) := by
        rw [Finset.sum_image]
        intro a _ b _ heq
        exact Fin.ext (by
          have hv := congrArg Fin.val heq
          simpa [Fin.val_castAdd] using hv)
      have hlower_α : (∑ i : Fin n, if n₁ ≤ i.val then
            ((1 + α i) / 2) ^ (m - 1) * ((1 - α i) / 2) else 0) * (v - u) ≤
          ∑ i : Fin n, w (Fin.castAdd p i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · have hγ_eq : γ (Fin.castAdd p i) = α i := Fin.append_left α β i
          simpa [w, hγ_eq] using hterm_ge (Fin.castAdd p i)
        · rw [zero_mul]
          exact hw_nn _
      calc v - u ≤ (∑ i : Fin n, if n₁ ≤ i.val then
              ((1 + α i) / 2) ^ (m - 1) * ((1 - α i) / 2) else 0) * (v - u) :=
            le_mul_of_one_le_left huv_pos.le hα_tail.le
        _ ≤ ∑ i : Fin n, w (Fin.castAdd p i) := hlower_α
        _ = ∑ k ∈ S_α, w k := hsum_α.symm
        _ ≤ ∑ k ∈ Finset.univ.erase k₀, w k :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun k _ _ ↦ hw_nn k
  have hsum := sumset_eq_Icc_of_hasThickness F τ hcomp hne hτ hT hgap_cov
  have hinf_sum : ∑ k : Fin (n + p), sInf (F k) =
      ∑ i, ((1 + α i) / 2) ^ m + ∑ j, ((1 + β j) / 2) ^ m := by
    simp_rw [hinf]
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show γ (Fin.castAdd p i) = α i from Fin.append_left α β i]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show γ (Fin.natAdd n j) = β j from Fin.append_right α β j]
  have hsup_sum : ∑ k : Fin (n + p), sSup (F k) = (n : ℝ) + p := by
    simp_rw [hsup, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add]
  intro z hz
  rw [← hinf_sum, ← hsup_sum, ← hsum] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  choose x hx_mem hx_eq using fun k ↦ hy k (mem_univ k)
  let c : Fin n → ℝ := fun i ↦ x (Fin.castAdd p i)
  let d : Fin p → ℝ := fun j ↦ x (Fin.natAdd n j)
  refine mem_heteroSumGamma_iff.mpr ⟨c, d, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · have hcx := (hx_mem (Fin.castAdd p i)).1
    rwa [show γ (Fin.castAdd p i) = α i from Fin.append_left α β i] at hcx
  · have hdx := (hx_mem (Fin.natAdd n j)).1
    rwa [show γ (Fin.natAdd n j) = β j from Fin.append_right α β j] at hdx
  · dsimp only
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (hx_eq (Fin.castAdd p i))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact (hx_eq (Fin.natAdd n j))

/-- **Theorem 4 (primary interval)**: given parameter sequences
$\alpha \in (0, 1)^n$ and $\beta \in (0, 1)^p$ with $\alpha_1 = \beta_1$, $n_1 \le n$, $r_1 \le p$,
and the Section 5 tail-sum inequalities holding, the interval
$\tilde{I} = \bigl[\sum_{i=2}^n \bigl(\frac{1+\alpha_i}{2}\bigr)^m + (p - 1) +
  2\bigl(\frac{1+\beta_1}{2}\bigr)^m,\
  \sum_{i=2}^n \bigl(\frac{1+\alpha_i}{2}\bigr)^m + (p + 1)\bigr]$
is contained in $\Gamma(\alpha, \beta, m)$ (generalizing the statement without requiring
antitonicity or head-sum bounds). -/
theorem theorem4_heteroSumInterval_subset {n p m : ℕ} (hm : 1 ≤ m)
    {α : Fin n → ℝ} {β : Fin p → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ j, β j ∈ Set.Ioo 0 1)
    {n₁ r₁ : ℕ}
    (hn₀ : 0 < n) (hp₀ : 0 < p) (hαβ_eq : α ⟨0, hn₀⟩ = β ⟨0, hp₀⟩)
    (hα_tail : (∑ i : Fin n, if n₁ ≤ i.val then
        ((1 + α i) / 2) ^ (m - 1) * ((1 - α i) / 2) else 0) > 1)
    (hβ_tail : (∑ j : Fin p, if r₁ ≤ j.val then
        ((1 + β j) / 2) ^ (m - 1) * ((1 - β j) / 2) else 0) > 1) :
    heteroSumInterval α β m ⊆ heteroSumGamma α β m := by
  have hcov := hetero_sumset_cover hm hα_mem hβ_mem hα_tail hβ_tail
  intro z hz
  rw [heteroSumInterval_def] at hz
  simp only [hp₀, ↓reduceDIte] at hz
  have hsplit_α : ∑ i : Fin n, ((1 + α i) / 2) ^ m =
      ((1 + α ⟨0, hn₀⟩) / 2) ^ m +
        ∑ i : Fin n, if 0 < i.val then ((1 + α i) / 2) ^ m else 0 := by
    let zeroFin : Fin n := ⟨0, hn₀⟩
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ ((1 + α i) / 2) ^ m)
      (Finset.mem_univ zeroFin)]
    congr 1
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ 0 < i.val) = Finset.univ.erase zeroFin := by
      ext i
      simp [zeroFin, Fin.ext_iff, Nat.pos_iff_ne_zero]
    rw [hfilt]
  have hβ_le : ∑ j : Fin p, ((1 + β j) / 2) ^ m ≤
      ((1 + β ⟨0, hp₀⟩) / 2) ^ m + ((p : ℝ) - 1) := by
    let zeroFin : Fin p := ⟨0, hp₀⟩
    rw [← Finset.add_sum_erase Finset.univ (fun j : Fin p ↦ ((1 + β j) / 2) ^ m)
      (Finset.mem_univ zeroFin)]
    refine add_le_add le_rfl ?_
    calc ∑ j ∈ Finset.univ.erase zeroFin, ((1 + β j) / 2) ^ m
        ≤ ∑ _j ∈ Finset.univ.erase zeroFin, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ pow_le_one₀ ?_ ?_
          · have := (hβ_mem j).1; linarith
          · have := (hβ_mem j).2; linarith
      _ = ((p : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ zeroFin),
            Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hp₀, Nat.cast_one]
  have htail_le : ∑ i : Fin n, (if 0 < i.val then ((1 + α i) / 2) ^ m else 0) ≤ (n : ℝ) - 1 := by
    let zeroFin : Fin n := ⟨0, hn₀⟩
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ 0 < i.val) =
        Finset.univ.erase zeroFin := by
      ext i
      simp [zeroFin, Fin.ext_iff, Nat.pos_iff_ne_zero]
    rw [← Finset.sum_filter, hfilt]
    calc ∑ i ∈ Finset.univ.erase zeroFin, ((1 + α i) / 2) ^ m
        ≤ ∑ _i ∈ Finset.univ.erase zeroFin, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ pow_le_one₀ ?_ ?_
          · have := (hα_mem i).1; linarith
          · have := (hα_mem i).2; linarith
      _ = (n : ℝ) - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ zeroFin),
            Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hn₀, Nat.cast_one]
  refine hcov ⟨?_, ?_⟩
  · rw [hsplit_α, hαβ_eq]
    linarith [hz.1, hβ_le]
  · linarith [hz.2, htail_le]

/-- **Theorem 4 (symmetric interval, Section 5 line 704)**: interchanging the roles of $\alpha$
and $\beta$ yields the symmetric interval inside $\Gamma(\alpha, \beta, m)$. -/
theorem theorem4_heteroSumIntervalSymm_subset {n p m : ℕ} (hm : 1 ≤ m)
    {α : Fin n → ℝ} {β : Fin p → ℝ}
    (hα_mem : ∀ i, α i ∈ Set.Ioo 0 1) (hβ_mem : ∀ j, β j ∈ Set.Ioo 0 1)
    {n₁ r₁ : ℕ}
    (hn₀ : 0 < n) (hp₀ : 0 < p) (hαβ_eq : α ⟨0, hn₀⟩ = β ⟨0, hp₀⟩)
    (hα_tail : (∑ i : Fin n, if n₁ ≤ i.val then
        ((1 + α i) / 2) ^ (m - 1) * ((1 - α i) / 2) else 0) > 1)
    (hβ_tail : (∑ j : Fin p, if r₁ ≤ j.val then
        ((1 + β j) / 2) ^ (m - 1) * ((1 - β j) / 2) else 0) > 1) :
    heteroSumIntervalSymm α β m ⊆ heteroSumGamma α β m := by
  intro z hz
  rw [heteroSumIntervalSymm_def] at hz
  have hsub := theorem4_heteroSumInterval_subset hm hβ_mem hα_mem
    hp₀ hn₀ hαβ_eq.symm hβ_tail hα_tail hz
  obtain ⟨d, c, hd, hc, hsum⟩ := mem_heteroSumGamma_iff.mp hsub
  exact mem_heteroSumGamma_iff.mpr ⟨c, d, hc, hd, by linarith⟩

end HeterogeneousSumsetProofs

end Papers.arxiv_2307_08135
