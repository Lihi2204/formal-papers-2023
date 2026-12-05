module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11083.Defs

/-!
# Conditions on Probability Allocation Vectors and Worst-Case Majorization

This module formalizes the probability-vector conditions $\mathcal{D}_0$, $\mathcal{D}_1$,
$\mathcal{C}_1$, and $\mathcal{C}_2$ from `arXiv:2308.11083`, discrete grid quantiles and the
real-to-grid quantile bridge, Proposition 2.2 ($\mathcal{D}_0 \wedge \mathcal{D}_1 \Rightarrow
\mathcal{C}_1$), and the two-level worst-case probability vector maximizing linear potential drift
over all $\mathcal{C}_1$ probability vectors (including Claim B.1).

## Main declarations

* `Papers.arxiv_2308_11083.suffixSum`, `Papers.arxiv_2308_11083.IsGridQuantile`,
  `Papers.arxiv_2308_11083.gridQuantileOf`,
  `Papers.arxiv_2308_11083.isGridQuantile_gridQuantileOf`
* `Papers.arxiv_2308_11083.IsCondD0`, `Papers.arxiv_2308_11083.IsCondD1`,
  `Papers.arxiv_2308_11083.IsCondC1`, `Papers.arxiv_2308_11083.IsCondC2`
* `Papers.arxiv_2308_11083.IsCondC1.of_prefixMajorizes`,
  `Papers.arxiv_2308_11083.IsCondC1.to_gridQuantile`,
  `Papers.arxiv_2308_11083.isCondC1_of_isCondD0_of_isCondD1`
* `Papers.arxiv_2308_11083.worstCaseProbVec`,
  `Papers.arxiv_2308_11083.prefixMajorizes_worstCaseProbVec_of_isCondC1`,
  `Papers.arxiv_2308_11083.exists_worstCase_probVec_of_isCondD0_of_isCondD1`

## Source correspondence

* `arXiv:2308.11083`, `\label{sec:notation_and_processes}`: `IsGridQuantile`, `IsCondD0`,
  `IsCondD1`, `IsCondC1`, `IsCondC2`.
* `arXiv:2308.11083`, `\label{pro:d0_and_d1_imply_c0_and_c1}`:
  `isCondC1_of_isCondD0_of_isCondD1`.
* `arXiv:2308.11083`, `\label{eq:gamma_worst_case_vector}` and `\label{clm:worst_case_process}`:
  `worstCaseProbVec`, `prefixMajorizes_worstCaseProbVec_of_isCondC1`,
  `exists_worstCase_probVec_of_isCondD0_of_isCondD1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11083

open Finset TauCeti

/-! ### 1. Suffix Sums and Grid Quantiles -/

section SuffixAndQuantile

lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  have hbij : (univ.filter fun i : Fin n ↦ i.1 < k) =
      (range k).attach.map ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le (mem_range.mp x.2) hk⟩,
        fun a b hab ↦ Subtype.ext (Fin.mk.inj hab)⟩ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists, mem_range]
    exact ⟨fun hi ↦ ⟨i.1, hi, rfl⟩, fun ⟨a, ha, hia⟩ ↦ hia ▸ ha⟩
  rw [hbij, card_map, card_attach, card_range]

lemma card_filter_val_ge (n m : ℕ) :
    (univ.filter fun i : Fin n ↦ m ≤ i.1).card = n - m := by
  have hbij : (univ.filter fun i : Fin n ↦ m ≤ i.1) =
      (Ico m n).attach.map ⟨fun x ↦ ⟨x.1, (mem_Ico.mp x.2).2⟩,
        fun a b hab ↦ Subtype.ext (Fin.mk.inj hab)⟩ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists, mem_Ico]
    exact ⟨fun hi ↦ ⟨i.1, ⟨hi, i.2⟩, rfl⟩, fun ⟨a, ha, hia⟩ ↦ hia ▸ ha.1⟩
  rw [hbij, card_map, card_attach, Nat.card_Ico]

/-- Sum of the coordinates of `p : Fin n → ℝ` at `0`-based indices `i ≥ m`
(corresponding to the `1`-based suffix $\sum_{i=m+1}^n p_i$ of length $n - m$). -/
def suffixSum {n : ℕ} (m : ℕ) (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n with m ≤ i.1, p i

lemma suffixSum_def {n : ℕ} (m : ℕ) (p : Fin n → ℝ) :
    suffixSum m p = ∑ i : Fin n with m ≤ i.1, p i := by rfl

@[simp, grind =]
lemma suffixSum_zero {n : ℕ} (p : Fin n → ℝ) : suffixSum 0 p = ∑ i, p i := by
  simp [suffixSum_def]

lemma suffixSum_of_le {n m : ℕ} (hm : n ≤ m) (p : Fin n → ℝ) : suffixSum m p = 0 := by
  rw [suffixSum_def]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [mem_filter] at hi
  omega

/-- Partition identity `prefixSum m p + suffixSum m p = ∑ i, p i`. -/
theorem prefixSum_add_suffixSum {n : ℕ} (m : ℕ) (p : Fin n → ℝ) :
    prefixSum m p + suffixSum m p = ∑ i, p i := by
  rw [prefixSum_def, suffixSum_def]
  have hdisj : Disjoint (univ.filter fun i : Fin n ↦ i.1 < m)
      (univ.filter fun i : Fin n ↦ m ≤ i.1) := by
    rw [disjoint_filter]
    intro _ _ hlt hle
    omega
  rw [← sum_union hdisj]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [lt_or_ge]

theorem suffixSum_eq_one_sub_prefixSum {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (m : ℕ) :
    suffixSum m p = 1 - prefixSum m p := by
  linarith [prefixSum_add_suffixSum m p, hp.sum_eq_one]

theorem PrefixMajorizes.suffixSum_le {n : ℕ} {p q : Fin n → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) (hpq : PrefixMajorizes p q) (m : ℕ) :
    suffixSum m p ≤ suffixSum m q := by
  rw [suffixSum_eq_one_sub_prefixSum hp, suffixSum_eq_one_sub_prefixSum hq]
  linarith [hpq.le m]

/-- Predicate asserting that $\delta \in \{1/n, 2/n, \dots, (n-1)/n\}$ is a non-trivial discrete
quantile on $n$ bins (`arXiv:2308.11083`, footnote 2 on Condition $\mathcal{C}_1$). -/
def IsGridQuantile (n : ℕ) (δ : ℝ) : Prop :=
  ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ < n ∧ δ = (k₀ : ℝ) / (n : ℝ)

lemma isGridQuantile_def (n : ℕ) (δ : ℝ) :
    IsGridQuantile n δ = ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ < n ∧ δ = (k₀ : ℝ) / (n : ℝ) := by rfl

@[simp, grind =]
lemma isGridQuantile_iff {n : ℕ} {δ : ℝ} :
    IsGridQuantile n δ ↔ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ < n ∧ δ = (k₀ : ℝ) / (n : ℝ) := by rfl

theorem IsGridQuantile.two_le_n {n : ℕ} {δ : ℝ} (h : IsGridQuantile n δ) : 2 ≤ n := by
  obtain ⟨k₀, hk1, hkn, _⟩ := h
  omega

theorem IsGridQuantile.pos {n : ℕ} {δ : ℝ} (h : IsGridQuantile n δ) : 0 < δ := by
  obtain ⟨k₀, hk1, hkn, rfl⟩ := h
  have hk_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos hk_pos hn_pos

theorem IsGridQuantile.lt_one {n : ℕ} {δ : ℝ} (h : IsGridQuantile n δ) : δ < 1 := by
  obtain ⟨k₀, _, hkn, rfl⟩ := h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_one hn_pos]
  exact Nat.cast_lt.mpr hkn

theorem IsGridQuantile.mem_Ioo {n : ℕ} {δ : ℝ} (h : IsGridQuantile n δ) : δ ∈ Set.Ioo 0 1 :=
  ⟨h.pos, h.lt_one⟩

theorem IsGridQuantile.one_sub {n : ℕ} {δ : ℝ} (h : IsGridQuantile n δ) :
    IsGridQuantile n (1 - δ) := by
  obtain ⟨k₀, hk1, hkn, rfl⟩ := h
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨n - k₀, by omega, by omega, ?_⟩
  rw [Nat.cast_sub hkn.le]
  field_simp [hn_ne]

/-- Grid rounding $\delta_n = \lfloor n \delta \rfloor / n$ of a real quantile $\delta$. -/
noncomputable def gridQuantileOf (n : ℕ) (δ : ℝ) : ℝ :=
  (Nat.floor ((n : ℝ) * δ) : ℝ) / (n : ℝ)

lemma gridQuantileOf_def (n : ℕ) (δ : ℝ) :
    gridQuantileOf n δ = (Nat.floor ((n : ℝ) * δ) : ℝ) / (n : ℝ) := by rfl

theorem gridQuantileOf_eq_self {n : ℕ} {δ : ℝ} (h : IsGridQuantile n δ) :
    gridQuantileOf n δ = δ := by
  obtain ⟨k₀, _, hkn, rfl⟩ := h
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * ((k₀ : ℝ) / (n : ℝ)) = (k₀ : ℝ) := mul_div_cancel₀ _ hn_ne
  rw [gridQuantileOf_def, hmul, Nat.floor_natCast]

theorem isGridQuantile_gridQuantileOf {n : ℕ} {δ : ℝ}
    (hδ1 : δ < 1) (hnδ : 1 ≤ (n : ℝ) * δ) :
    IsGridQuantile n (gridQuantileOf n δ) ∧
      δ / 2 < gridQuantileOf n δ ∧ gridQuantileOf n δ ≤ δ := by
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    subst hn0
    norm_num at hnδ
  let k₀ := Nat.floor ((n : ℝ) * δ)
  have hk1 : 1 ≤ k₀ := Nat.le_floor (by simpa using hnδ)
  have hk_le : (k₀ : ℝ) ≤ (n : ℝ) * δ := Nat.floor_le (by linarith)
  have hlt_n : (n : ℝ) * δ < (n : ℝ) := by nlinarith
  have hkn : k₀ < n := by
    by_contra hge
    push Not at hge
    have : (n : ℝ) ≤ (k₀ : ℝ) := Nat.cast_le.mpr hge
    linarith
  have hgt_half : (n : ℝ) * δ / 2 < (k₀ : ℝ) := by
    have hlt1 := Nat.lt_floor_add_one ((n : ℝ) * δ)
    rcases lt_or_ge ((n : ℝ) * δ) 2 with h2 | h2
    · have hk1r : (1 : ℝ) ≤ (k₀ : ℝ) := Nat.one_le_cast.mpr hk1
      linarith
    · linarith
  refine ⟨⟨k₀, hk1, hkn, rfl⟩, ?_, ?_⟩
  · rw [gridQuantileOf_def]
    have hdiv := div_lt_div_of_pos_right hgt_half hn_pos_real
    have hsimp : (n : ℝ) * δ / 2 / (n : ℝ) = δ / 2 := by field_simp [hn_pos_real.ne']
    linarith
  · rw [gridQuantileOf_def, div_le_iff₀ hn_pos_real]
    linarith

end SuffixAndQuantile

/-! ### 2. Conditions $\mathcal{D}_0$, $\mathcal{D}_1$, $\mathcal{C}_1$, and $\mathcal{C}_2$ -/

section Conditions

/-- Condition $\mathcal{D}_0$: $p$ is a non-decreasing probability vector on $[n]$. -/
def IsCondD0 {n : ℕ} (p : Fin n → ℝ) : Prop :=
  IsProbVec p ∧ Monotone p

/-- Condition $\mathcal{D}_1$: $\delta \in (0, 1)$, $\varepsilon \in (0, 1)$, and
$p_i \le (1 - \varepsilon) / n$ for every $1$-based rank $i \le n \cdot \delta$. -/
def IsCondD1 {n : ℕ} (δ ε : ℝ) (p : Fin n → ℝ) : Prop :=
  δ ∈ Set.Ioo 0 1 ∧ ε ∈ Set.Ioo 0 1 ∧
    ∀ i : Fin n, (i.1 + 1 : ℝ) ≤ (n : ℝ) * δ → p i ≤ (1 - ε) / (n : ℝ)

/-- Condition $\mathcal{C}_1$: $\delta \in (0, 1)$, $\varepsilon \in (0, 1)$, prefix sums up to
$n \cdot \delta$ are at most $(1 - \varepsilon) k / n$, and suffix sums starting at any $1$-based
index $k = m + 1 \ge n \cdot \delta + 1$ are at least
$(1 + \varepsilon \delta / (1 - \delta)) (n - k + 1) / n$. -/
def IsCondC1 {n : ℕ} (δ ε : ℝ) (p : Fin n → ℝ) : Prop :=
  δ ∈ Set.Ioo 0 1 ∧ ε ∈ Set.Ioo 0 1 ∧
    (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) * δ →
      prefixSum k p ≤ (1 - ε) * (k : ℝ) / (n : ℝ)) ∧
    (∀ m : ℕ, (n : ℝ) * δ ≤ (m : ℝ) → m < n →
      (1 + ε * δ / (1 - δ)) * ((n - m : ℕ) : ℝ) / (n : ℝ) ≤ suffixSum m p)

/-- Condition $\mathcal{C}_2$: $C \ge 1$ and $\max_{i \in [n]} p_i \le C / n$. -/
def IsCondC2 {n : ℕ} (C : ℝ) (p : Fin n → ℝ) : Prop :=
  1 ≤ C ∧ ∀ i : Fin n, p i ≤ C / (n : ℝ)

@[simp, grind =]
lemma isCondD0_iff {n : ℕ} {p : Fin n → ℝ} :
    IsCondD0 p ↔ IsProbVec p ∧ Monotone p := by rfl

@[simp, grind =]
lemma isCondD1_iff {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ} :
    IsCondD1 δ ε p ↔
      δ ∈ Set.Ioo 0 1 ∧ ε ∈ Set.Ioo 0 1 ∧
        ∀ i : Fin n, (i.1 + 1 : ℝ) ≤ (n : ℝ) * δ → p i ≤ (1 - ε) / (n : ℝ) := by rfl

@[simp, grind =]
lemma isCondC1_iff {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ} :
    IsCondC1 δ ε p ↔
      δ ∈ Set.Ioo 0 1 ∧ ε ∈ Set.Ioo 0 1 ∧
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) * δ →
          prefixSum k p ≤ (1 - ε) * (k : ℝ) / (n : ℝ)) ∧
        (∀ m : ℕ, (n : ℝ) * δ ≤ (m : ℝ) → m < n →
          (1 + ε * δ / (1 - δ)) * ((n - m : ℕ) : ℝ) / (n : ℝ) ≤ suffixSum m p) := by rfl

@[simp, grind =]
lemma isCondC2_iff {n : ℕ} {C : ℝ} {p : Fin n → ℝ} :
    IsCondC2 C p ↔ 1 ≤ C ∧ ∀ i : Fin n, p i ≤ C / (n : ℝ) := by rfl

theorem IsCondD0.isProbVec {n : ℕ} {p : Fin n → ℝ} (h : IsCondD0 p) : IsProbVec p := h.1

theorem IsCondD0.monotone {n : ℕ} {p : Fin n → ℝ} (h : IsCondD0 p) : Monotone p := h.2

theorem IsCondD1.δ_mem_Ioo {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ} (h : IsCondD1 δ ε p) :
    δ ∈ Set.Ioo 0 1 := h.1

theorem IsCondD1.ε_mem_Ioo {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ} (h : IsCondD1 δ ε p) :
    ε ∈ Set.Ioo 0 1 := h.2.1

theorem IsCondD1.le {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ} (h : IsCondD1 δ ε p) (i : Fin n)
    (hi : (i.1 + 1 : ℝ) ≤ (n : ℝ) * δ) : p i ≤ (1 - ε) / (n : ℝ) := h.2.2 i hi

theorem IsCondC1.δ_mem_Ioo {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ} (h : IsCondC1 δ ε p) :
    δ ∈ Set.Ioo 0 1 := h.1

theorem IsCondC1.ε_mem_Ioo {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ} (h : IsCondC1 δ ε p) :
    ε ∈ Set.Ioo 0 1 := h.2.1

theorem IsCondC1.prefixSum_le {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ} (h : IsCondC1 δ ε p)
    {k : ℕ} (hk1 : 1 ≤ k) (hkle : (k : ℝ) ≤ (n : ℝ) * δ) :
    prefixSum k p ≤ (1 - ε) * (k : ℝ) / (n : ℝ) := h.2.2.1 k hk1 hkle

theorem IsCondC1.suffixSum_ge {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ} (h : IsCondC1 δ ε p)
    {m : ℕ} (hm1 : (n : ℝ) * δ ≤ (m : ℝ)) (hm2 : m < n) :
    (1 + ε * δ / (1 - δ)) * ((n - m : ℕ) : ℝ) / (n : ℝ) ≤ suffixSum m p := h.2.2.2 m hm1 hm2

theorem IsCondC2.one_le {n : ℕ} {C : ℝ} {p : Fin n → ℝ} (h : IsCondC2 C p) : 1 ≤ C := h.1

theorem IsCondC2.le {n : ℕ} {C : ℝ} {p : Fin n → ℝ} (h : IsCondC2 C p) (i : Fin n) :
    p i ≤ C / (n : ℝ) := h.2 i

/-- Under `Monotone p` and $\delta = k_0 / n$ (`1 ≤ k₀ < n`), Condition $\mathcal{D}_1$ is
equivalent to the single-coordinate inequality $p_{k_0 - 1} \le (1 - \varepsilon) / n$
(`arXiv:2308.11083`, Condition $\mathcal{D}_1$). -/
theorem isCondD1_iff_of_monotone_of_eq_div {n k₀ : ℕ} {ε : ℝ} {p : Fin n → ℝ}
    (hmono : Monotone p) (hk1 : 1 ≤ k₀) (hkn : k₀ < n) :
    IsCondD1 ((k₀ : ℝ) / (n : ℝ)) ε p ↔
      ε ∈ Set.Ioo 0 1 ∧ p ⟨k₀ - 1, by omega⟩ ≤ (1 - ε) / (n : ℝ) := by
  have hgrid : IsGridQuantile n ((k₀ : ℝ) / (n : ℝ)) := ⟨k₀, hk1, hkn, rfl⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * ((k₀ : ℝ) / (n : ℝ)) = (k₀ : ℝ) := mul_div_cancel₀ _ hn_ne
  rw [isCondD1_iff]
  constructor
  · rintro ⟨_, hε, hle⟩
    refine ⟨hε, hle ⟨k₀ - 1, by omega⟩ ?_⟩
    rw [hmul]
    exact_mod_cast (show k₀ - 1 + 1 ≤ k₀ by omega)
  · rintro ⟨hε, hp_k⟩
    refine ⟨hgrid.mem_Ioo, hε, fun i hi ↦ ?_⟩
    rw [hmul] at hi
    have hi_le : i.1 ≤ k₀ - 1 := by
      have : i.1 + 1 ≤ k₀ := by exact_mod_cast hi
      omega
    exact (hmono (Fin.le_def.mpr hi_le)).trans hp_k

/-- Majorization inheritance for Condition $\mathcal{C}_1$: if $q \succeq p$ and $q$ satisfies
$\mathcal{C}_1(\delta, \varepsilon)$, then $p$ satisfies $\mathcal{C}_1(\delta, \varepsilon)$. -/
theorem IsCondC1.of_prefixMajorizes {n : ℕ} {δ ε : ℝ} {p q : Fin n → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) (hqp : PrefixMajorizes q p)
    (hc1 : IsCondC1 δ ε q) : IsCondC1 δ ε p := by
  obtain ⟨hδ, hε, hpref, hsuff⟩ := hc1
  refine ⟨hδ, hε, fun k hk1 hkle ↦ (hqp.le k).trans (hpref k hk1 hkle), fun m hm1 hm2 ↦ ?_⟩
  exact (hsuff m hm1 hm2).trans (hqp.suffixSum_le hq hp m)

/-- Real-to-grid quantile bridge: any probability vector satisfying
$\mathcal{C}_1(\delta, \varepsilon)$ with $n \delta \ge 1$ also satisfies
$\mathcal{C}_1(\delta_n, \varepsilon)$ at $\delta_n = \lfloor n \delta \rfloor / n \in
(\delta / 2, \delta]$ with the same $\varepsilon$. -/
theorem IsCondC1.to_gridQuantile {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ}
    (hp : IsProbVec p) (hc1 : IsCondC1 δ ε p) (hnδ : 1 ≤ (n : ℝ) * δ) :
    IsGridQuantile n (gridQuantileOf n δ) ∧
      (δ / 2 < gridQuantileOf n δ ∧ gridQuantileOf n δ ≤ δ) ∧
      IsCondC1 (gridQuantileOf n δ) ε p := by
  obtain ⟨hδ, hε, hpref, hsuff⟩ := hc1
  obtain ⟨hgrid, hgt, hle⟩ := isGridQuantile_gridQuantileOf hδ.2 hnδ
  refine ⟨hgrid, ⟨hgt, hle⟩, hgrid.mem_Ioo, hε, ?_, ?_⟩
  · intro k hk1 hkle
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith [hgrid.two_le_n])
    exact hpref k hk1 (hkle.trans (mul_le_mul_of_nonneg_left hle hn_pos.le))
  · intro m hm_ge hm_lt
    let k₀ := Nat.floor ((n : ℝ) * δ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by linarith [hgrid.two_le_n])
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hδn_eq : gridQuantileOf n δ = (k₀ : ℝ) / (n : ℝ) := gridQuantileOf_def n δ
    have hmul_grid : (n : ℝ) * gridQuantileOf n δ = (k₀ : ℝ) := by
      rw [hδn_eq]
      exact mul_div_cancel₀ _ hn_ne
    rw [hmul_grid] at hm_ge
    have hk0_le_m : k₀ ≤ m := by exact_mod_cast hm_ge
    rcases eq_or_lt_of_le hk0_le_m with rfl | hk0_lt_m
    · have hk1 : 1 ≤ k₀ := Nat.le_floor (by simpa using hnδ)
      have hk_le : (k₀ : ℝ) ≤ (n : ℝ) * δ := Nat.floor_le (by positivity)
      have hp0 := hpref k₀ hk1 hk_le
      rw [suffixSum_eq_one_sub_prefixSum hp]
      have h1sub : 1 - (k₀ : ℝ) / (n : ℝ) ≠ 0 := by
        rw [← hδn_eq]
        exact sub_ne_zero.mpr hgrid.lt_one.ne'
      have hsub_ne : (n : ℝ) - (k₀ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hm_lt).ne'
      have hident : (1 + ε * gridQuantileOf n δ / (1 - gridQuantileOf n δ)) *
          ((n - k₀ : ℕ) : ℝ) / (n : ℝ) = 1 - (1 - ε) * (k₀ : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub hm_lt.le, hδn_eq]
        field_simp [hn_ne, h1sub, hsub_ne]
        ring
      linarith
    · have hm_ge_δ : (n : ℝ) * δ ≤ (m : ℝ) := by
        have hlt1 := Nat.lt_floor_add_one ((n : ℝ) * δ)
        have h1 : (k₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk0_lt_m)
        linarith
      have hs := hsuff m hm_ge_δ hm_lt
      have hfrac : gridQuantileOf n δ / (1 - gridQuantileOf n δ) ≤ δ / (1 - δ) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hgrid.lt_one) (sub_pos.mpr hδ.2)]
        nlinarith
      have hterm : (1 + ε * gridQuantileOf n δ / (1 - gridQuantileOf n δ)) *
          ((n - m : ℕ) : ℝ) / (n : ℝ) ≤
          (1 + ε * δ / (1 - δ)) * ((n - m : ℕ) : ℝ) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [mul_div_assoc, mul_div_assoc]
        linarith [mul_le_mul_of_nonneg_left hfrac hε.1.le]
      exact hterm.trans hs

/-- Proposition 2.2 (`arXiv:2308.11083`): on any grid
quantile $\delta \in \{1/n, \dots, (n-1)/n\}$, Conditions $\mathcal{D}_0$ and $\mathcal{D}_1$
imply Condition $\mathcal{C}_1$ with the same $\delta$ and $\varepsilon$. -/
theorem isCondC1_of_isCondD0_of_isCondD1 {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ}
    (hgrid : IsGridQuantile n δ) (hd0 : IsCondD0 p) (hd1 : IsCondD1 δ ε p) :
    IsCondC1 δ ε p := by
  obtain ⟨hp, hmono⟩ := hd0
  obtain ⟨hδ, hε, hp_le⟩ := hd1
  obtain ⟨k₀, hk1, hkn, rfl⟩ := hgrid
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hmul : (n : ℝ) * ((k₀ : ℝ) / (n : ℝ)) = (k₀ : ℝ) := mul_div_cancel₀ _ hn_ne
  have hpref : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) * ((k₀ : ℝ) / (n : ℝ)) →
      prefixSum k p ≤ (1 - ε) * (k : ℝ) / (n : ℝ) := by
    intro k _ hkle
    rw [hmul] at hkle
    have hk_le_k0 : k ≤ k₀ := by exact_mod_cast hkle
    have hk_le_n : k ≤ n := hk_le_k0.trans hkn.le
    rw [prefixSum_def]
    calc
      ∑ i : Fin n with i.1 < k, p i
        ≤ ∑ _i : Fin n with _i.1 < k, (1 - ε) / (n : ℝ) := by
          refine sum_le_sum fun i hi ↦ hp_le i ?_
          rw [hmul]
          rw [mem_filter] at hi
          exact_mod_cast (show i.1 + 1 ≤ k₀ by omega)
      _ = ((univ.filter fun i : Fin n ↦ i.1 < k).card : ℝ) * ((1 - ε) / (n : ℝ)) := by simp
      _ = (1 - ε) * (k : ℝ) / (n : ℝ) := by
          rw [card_filter_val_lt hk_le_n]
          ring
  refine ⟨hδ, hε, hpref, ?_⟩
  intro m hm_ge hm_lt
  rw [hmul] at hm_ge
  have hk0_le_m : k₀ ≤ m := by exact_mod_cast hm_ge
  have hsuff_k0 : 1 - (1 - ε) * ((k₀ : ℝ) / (n : ℝ)) ≤ suffixSum k₀ p := by
    rw [suffixSum_eq_one_sub_prefixSum hp]
    have hp0 := hpref k₀ hk1 (by rw [hmul])
    have heq : (1 - ε) * (k₀ : ℝ) / (n : ℝ) = (1 - ε) * ((k₀ : ℝ) / (n : ℝ)) := by ring
    linarith
  have havg : ((n - m : ℕ) : ℝ) * suffixSum k₀ p ≤ suffixSum m p * ((n - k₀ : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hk0_le_m with rfl | hlt
    · ring_nf
      exact le_rfl
    · let A := univ.filter fun i : Fin n ↦ k₀ ≤ i.1 ∧ i.1 < m
      let B := univ.filter fun i : Fin n ↦ m ≤ i.1
      have hdisj : Disjoint A B := by
        rw [disjoint_filter]
        intro _ _ ha hb
        omega
      have hunion : A ∪ B = univ.filter fun i : Fin n ↦ k₀ ≤ i.1 := by
        ext i
        simp only [A, B, mem_union, mem_filter, mem_univ, true_and]
        omega
      have hk0_split : suffixSum k₀ p = (∑ i ∈ A, p i) + suffixSum m p := by
        rw [suffixSum_def, suffixSum_def, ← hunion, sum_union hdisj]
      have hcardA : A.card = m - k₀ := by
        have hbij : A = (Ico k₀ m).attach.map ⟨fun x ↦ ⟨x.1, lt_trans (mem_Ico.mp x.2).2 hm_lt⟩,
            fun a b hab ↦ Subtype.ext (Fin.mk.inj hab)⟩ := by
          ext i
          simp only [A, mem_filter, mem_univ, true_and, mem_map, mem_attach, Subtype.exists,
            mem_Ico]
          exact ⟨fun hi ↦ ⟨i.1, hi, rfl⟩, fun ⟨a, ha, hia⟩ ↦ hia ▸ ha⟩
        rw [hbij, card_map, card_attach, Nat.card_Ico]
      have hcardB : B.card = n - m := card_filter_val_ge n m
      have hA_le : ∑ i ∈ A, p i ≤ ((m - k₀ : ℕ) : ℝ) * p ⟨m, hm_lt⟩ := by
        calc
          ∑ i ∈ A, p i ≤ ∑ _i ∈ A, p ⟨m, hm_lt⟩ :=
            sum_le_sum fun i hi ↦ hmono (Fin.le_def.mpr (mem_filter.mp hi).2.2.le)
          _ = (A.card : ℝ) * p ⟨m, hm_lt⟩ := by simp
          _ = ((m - k₀ : ℕ) : ℝ) * p ⟨m, hm_lt⟩ := by rw [hcardA]
      have hB_ge : ((n - m : ℕ) : ℝ) * p ⟨m, hm_lt⟩ ≤ suffixSum m p := by
        rw [suffixSum_def]
        calc
          ((n - m : ℕ) : ℝ) * p ⟨m, hm_lt⟩ = (B.card : ℝ) * p ⟨m, hm_lt⟩ := by rw [hcardB]
          _ = ∑ _i ∈ B, p ⟨m, hm_lt⟩ := by simp
          _ ≤ ∑ i ∈ B, p i := sum_le_sum fun i hi ↦ hmono (Fin.le_def.mpr (mem_filter.mp hi).2)
      have hcross : ((n - m : ℕ) : ℝ) * ∑ i ∈ A, p i ≤
          ((m - k₀ : ℕ) : ℝ) * suffixSum m p := by
        calc
          ((n - m : ℕ) : ℝ) * ∑ i ∈ A, p i
            ≤ ((n - m : ℕ) : ℝ) * (((m - k₀ : ℕ) : ℝ) * p ⟨m, hm_lt⟩) :=
              mul_le_mul_of_nonneg_left hA_le (Nat.cast_nonneg _)
          _ = ((m - k₀ : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) * p ⟨m, hm_lt⟩) := by ring
          _ ≤ ((m - k₀ : ℕ) : ℝ) * suffixSum m p :=
              mul_le_mul_of_nonneg_left hB_ge (Nat.cast_nonneg _)
      have hnat : ((n - k₀ : ℕ) : ℝ) = ((m - k₀ : ℕ) : ℝ) + ((n - m : ℕ) : ℝ) := by
        exact_mod_cast (show n - k₀ = (m - k₀) + (n - m) by omega)
      rw [hk0_split, hnat]
      linarith
  have h1sub : 1 - (k₀ : ℝ) / (n : ℝ) ≠ 0 := sub_ne_zero.mpr hδ.2.ne'
  have hnk0_pos : (0 : ℝ) < ((n - k₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_ne : (n : ℝ) - (k₀ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hkn).ne'
  have hmul_bound : ((n - m : ℕ) : ℝ) * (1 - (1 - ε) * ((k₀ : ℝ) / (n : ℝ))) ≤
      suffixSum m p * ((n - k₀ : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hsuff_k0 (Nat.cast_nonneg _)).trans havg
  have hdiv := (div_le_iff₀ hnk0_pos).mpr hmul_bound
  have hlhs : ((n - m : ℕ) : ℝ) * (1 - (1 - ε) * ((k₀ : ℝ) / (n : ℝ))) / ((n - k₀ : ℕ) : ℝ) =
      (1 + ε * ((k₀ : ℝ) / (n : ℝ)) / (1 - (k₀ : ℝ) / (n : ℝ))) *
        ((n - m : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hkn.le]
    field_simp [hn_ne, h1sub, hsub_ne]
    ring
  linarith

end Conditions

/-! ### 3. Worst-Case Probability Vector -/

section WorstCase

/-- Simplified two-level worst-case probability vector
$r_i = (1 - \varepsilon)/n$ for $i \le n \delta$ and
$r_i = (1 + \varepsilon \delta / (1 - \delta))/n$ for $i > n \delta$
(`arXiv:2308.11083`, `\label{eq:gamma_worst_case_vector}` and `\label{clm:worst_case_process}`). -/
noncomputable def worstCaseProbVec {n : ℕ} (δ ε : ℝ) (i : Fin n) : ℝ :=
  if (i.1 + 1 : ℝ) ≤ (n : ℝ) * δ then (1 - ε) / (n : ℝ)
  else (1 + ε * δ / (1 - δ)) / (n : ℝ)

@[simp, grind =]
lemma worstCaseProbVec_apply {n : ℕ} (δ ε : ℝ) (i : Fin n) :
    worstCaseProbVec δ ε i =
      if (i.1 + 1 : ℝ) ≤ (n : ℝ) * δ then (1 - ε) / (n : ℝ)
      else (1 + ε * δ / (1 - δ)) / (n : ℝ) := by rfl

theorem monotone_worstCaseProbVec {n : ℕ} {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε) :
    Monotone (worstCaseProbVec δ ε : Fin n → ℝ) := by
  intro i j hij
  simp only [worstCaseProbVec_apply]
  have hij_r : (i.1 + 1 : ℝ) ≤ (j.1 + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hij 1
  split_ifs with hi hj hj
  · exact le_rfl
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hnn : 0 ≤ ε * δ / (1 - δ) := div_nonneg (mul_nonneg hε hδ.1.le) (sub_nonneg.mpr hδ.2.le)
    linarith
  · linarith
  · exact le_rfl

theorem isProbVec_worstCaseProbVec {n : ℕ} {δ ε : ℝ}
    (hgrid : IsGridQuantile n δ) (hε : ε ∈ Set.Ioo 0 1) :
    IsProbVec (worstCaseProbVec δ ε : Fin n → ℝ) := by
  obtain ⟨k₀, hk1, hkn, rfl⟩ := hgrid
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hδ1 : (k₀ : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hkn)
  have h1sub_pos : 0 < 1 - (k₀ : ℝ) / (n : ℝ) := sub_pos.mpr hδ1
  have hmul : (n : ℝ) * ((k₀ : ℝ) / (n : ℝ)) = (k₀ : ℝ) := mul_div_cancel₀ _ hn_ne
  have hsub_ne : (n : ℝ) - (k₀ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hkn).ne'
  rw [isProbVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [worstCaseProbVec_apply, Set.mem_Icc]
    split_ifs
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      exact ⟨div_nonneg (sub_nonneg.mpr hε.2.le) hn_pos.le,
        (div_le_one hn_pos).mpr (by linarith [hε.1])⟩
    · have hnn_frac : 0 ≤ ε * ((k₀ : ℝ) / (n : ℝ)) / (1 - (k₀ : ℝ) / (n : ℝ)) :=
        div_nonneg (mul_nonneg hε.1.le (by positivity)) h1sub_pos.le
      refine ⟨div_nonneg (by linarith) hn_pos.le, (div_le_one hn_pos).mpr ?_⟩
      have hnum : 1 + ε * ((k₀ : ℝ) / (n : ℝ)) / (1 - (k₀ : ℝ) / (n : ℝ)) ≤
          1 / (1 - (k₀ : ℝ) / (n : ℝ)) := by
        rw [le_div_iff₀ h1sub_pos]
        have hdiv_cancel : ε * ((k₀ : ℝ) / (n : ℝ)) / (1 - (k₀ : ℝ) / (n : ℝ)) *
            (1 - (k₀ : ℝ) / (n : ℝ)) = ε * ((k₀ : ℝ) / (n : ℝ)) :=
          div_mul_cancel₀ _ h1sub_pos.ne'
        nlinarith [hε.2]
      have hden : 1 / (1 - (k₀ : ℝ) / (n : ℝ)) ≤ (n : ℝ) := by
        rw [div_le_iff₀ h1sub_pos]
        have : (n : ℝ) * (1 - (k₀ : ℝ) / (n : ℝ)) = ((n - k₀ : ℕ) : ℝ) := by
          rw [Nat.cast_sub hkn.le]
          field_simp [hn_ne]
        rw [this]
        exact Nat.one_le_cast.mpr (by omega)
      exact hnum.trans hden
  · rw [← prefixSum_add_suffixSum k₀, prefixSum_def, suffixSum_def]
    have hsumA : ∑ i : Fin n with i.1 < k₀, worstCaseProbVec ((k₀ : ℝ) / (n : ℝ)) ε i =
        (k₀ : ℝ) * ((1 - ε) / (n : ℝ)) := by
      calc
        ∑ i : Fin n with i.1 < k₀, worstCaseProbVec ((k₀ : ℝ) / (n : ℝ)) ε i
          = ∑ _i : Fin n with _i.1 < k₀, (1 - ε) / (n : ℝ) := by
            refine sum_congr rfl fun i hi ↦ ?_
            rw [worstCaseProbVec_apply, hmul, ite_eq_left]
            exact_mod_cast (Nat.succ_le_of_lt (mem_filter.mp hi).2)
        _ = (k₀ : ℝ) * ((1 - ε) / (n : ℝ)) := by simp [card_filter_val_lt hkn.le]
    have hsumB : ∑ i : Fin n with k₀ ≤ i.1, worstCaseProbVec ((k₀ : ℝ) / (n : ℝ)) ε i =
        ((n - k₀ : ℕ) : ℝ) * ((1 + ε * ((k₀ : ℝ) / (n : ℝ)) /
          (1 - (k₀ : ℝ) / (n : ℝ))) / (n : ℝ)) := by
      calc
        ∑ i : Fin n with k₀ ≤ i.1, worstCaseProbVec ((k₀ : ℝ) / (n : ℝ)) ε i
          = ∑ _i : Fin n with k₀ ≤ _i.1, (1 + ε * ((k₀ : ℝ) / (n : ℝ)) /
              (1 - (k₀ : ℝ) / (n : ℝ))) / (n : ℝ) := by
            refine sum_congr rfl fun i hi ↦ ?_
            rw [worstCaseProbVec_apply, hmul, ite_eq_right]
            have hgt : (k₀ : ℝ) < (i.1 + 1 : ℝ) := by
              exact_mod_cast Nat.lt_succ_of_le (mem_filter.mp hi).2
            linarith
        _ = ((n - k₀ : ℕ) : ℝ) * ((1 + ε * ((k₀ : ℝ) / (n : ℝ)) /
              (1 - (k₀ : ℝ) / (n : ℝ))) / (n : ℝ)) := by simp [card_filter_val_ge n k₀]
    rw [hsumA, hsumB, Nat.cast_sub hkn.le]
    field_simp [hn_ne, h1sub_pos.ne', hsub_ne]
    ring

theorem isCondD0_worstCaseProbVec {n : ℕ} {δ ε : ℝ}
    (hgrid : IsGridQuantile n δ) (hε : ε ∈ Set.Ioo 0 1) :
    IsCondD0 (worstCaseProbVec δ ε : Fin n → ℝ) :=
  ⟨isProbVec_worstCaseProbVec hgrid hε, monotone_worstCaseProbVec hgrid.mem_Ioo hε.1.le⟩

theorem isCondD1_worstCaseProbVec {n : ℕ} {δ ε : ℝ}
    (hgrid : IsGridQuantile n δ) (hε : ε ∈ Set.Ioo 0 1) :
    IsCondD1 δ ε (worstCaseProbVec δ ε : Fin n → ℝ) := by
  refine ⟨hgrid.mem_Ioo, hε, fun i hi ↦ ?_⟩
  rw [worstCaseProbVec_apply, ite_eq_left hi]

theorem isCondC1_worstCaseProbVec {n : ℕ} {δ ε : ℝ}
    (hgrid : IsGridQuantile n δ) (hε : ε ∈ Set.Ioo 0 1) :
    IsCondC1 δ ε (worstCaseProbVec δ ε : Fin n → ℝ) :=
  isCondC1_of_isCondD0_of_isCondD1 hgrid (isCondD0_worstCaseProbVec hgrid hε)
    (isCondD1_worstCaseProbVec hgrid hε)

theorem isCondC2_worstCaseProbVec {n : ℕ} {δ ε : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) (hε : 0 ≤ ε) :
    IsCondC2 (1 + ε * δ / (1 - δ)) (worstCaseProbVec δ ε : Fin n → ℝ) := by
  have hnn : 0 ≤ ε * δ / (1 - δ) := div_nonneg (mul_nonneg hε hδ.1.le) (sub_nonneg.mpr hδ.2.le)
  refine ⟨by linarith, fun i ↦ ?_⟩
  rw [worstCaseProbVec_apply]
  split_ifs
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    linarith
  · exact le_rfl

/-- `worstCaseProbVec δ ε` prefix-majorizes every probability vector satisfying
$\mathcal{C}_1(\delta, \varepsilon)$ (`arXiv:2308.11083`, Step 1 of `\label{thm:main_ptw}`). -/
theorem prefixMajorizes_worstCaseProbVec_of_isCondC1 {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ}
    (hgrid : IsGridQuantile n δ) (hp : IsProbVec p) (hc1 : IsCondC1 δ ε p) :
    PrefixMajorizes (worstCaseProbVec δ ε) p := by
  obtain ⟨k₀, hk1, hkn, rfl⟩ := hgrid
  obtain ⟨_, hε, hpref, hsuff⟩ := hc1
  have hr_prob := isProbVec_worstCaseProbVec ⟨k₀, hk1, hkn, rfl⟩ hε
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (n : ℝ) * ((k₀ : ℝ) / (n : ℝ)) = (k₀ : ℝ) := mul_div_cancel₀ _ hn_ne
  rw [prefixMajorizes_iff]
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [prefixSum_zero]
  · by_cases hk_le : k ≤ k₀
    · have hp_k := hpref k hk_pos (by rw [hmul]; exact_mod_cast hk_le)
      have hr_k : prefixSum k (worstCaseProbVec ((k₀ : ℝ) / (n : ℝ)) ε : Fin n → ℝ) =
          (1 - ε) * (k : ℝ) / (n : ℝ) := by
        rw [prefixSum_def]
        have hconst : ∑ i : Fin n with i.1 < k,
            worstCaseProbVec ((k₀ : ℝ) / (n : ℝ)) ε i =
            ∑ _i : Fin n with _i.1 < k, (1 - ε) / (n : ℝ) := by
          refine sum_congr rfl fun i hi ↦ ?_
          rw [worstCaseProbVec_apply, hmul, ite_eq_left]
          rw [mem_filter] at hi
          exact_mod_cast (show i.1 + 1 ≤ k₀ by omega)
        rw [hconst, sum_const, card_filter_val_lt (hk_le.trans hkn.le), nsmul_eq_mul]
        ring
      linarith
    · by_cases hk_lt_n : k < n
      · have hs_p := hsuff k (by rw [hmul]; exact_mod_cast (show k₀ ≤ k by omega)) hk_lt_n
        have hr_s : suffixSum k (worstCaseProbVec ((k₀ : ℝ) / (n : ℝ)) ε : Fin n → ℝ) =
            (1 + ε * ((k₀ : ℝ) / (n : ℝ)) / (1 - (k₀ : ℝ) / (n : ℝ))) *
              ((n - k : ℕ) : ℝ) / (n : ℝ) := by
          rw [suffixSum_def]
          have hconst : ∑ i : Fin n with k ≤ i.1,
              worstCaseProbVec ((k₀ : ℝ) / (n : ℝ)) ε i =
              ∑ _i : Fin n with k ≤ _i.1,
                (1 + ε * ((k₀ : ℝ) / (n : ℝ)) / (1 - (k₀ : ℝ) / (n : ℝ))) / (n : ℝ) := by
            refine sum_congr rfl fun i hi ↦ ?_
            rw [worstCaseProbVec_apply, hmul, ite_eq_right]
            rw [mem_filter] at hi
            have : (k₀ : ℝ) < (i.1 + 1 : ℝ) := by exact_mod_cast (show k₀ < i.1 + 1 by omega)
            linarith
          rw [hconst, sum_const, card_filter_val_ge n k, nsmul_eq_mul]
          ring
        have hp_eq := prefixSum_add_suffixSum k p
        have hr_eq := prefixSum_add_suffixSum k
          (worstCaseProbVec ((k₀ : ℝ) / (n : ℝ)) ε : Fin n → ℝ)
        linarith [hp.sum_eq_one, hr_prob.sum_eq_one]
      · have hn_le_k : n ≤ k := by omega
        rw [prefixSum_of_le hn_le_k, prefixSum_of_le hn_le_k, hp.sum_eq_one, hr_prob.sum_eq_one]

/-- Claim B.1 (`arXiv:2308.11083`): for any probability vector $p$
satisfying $\mathcal{D}_0$ and $\mathcal{D}_1(\delta, \varepsilon)$ on a grid quantile $\delta$,
there exists a probability vector $q$ satisfying $\mathcal{C}_1(\delta, \varepsilon)$,
$\mathcal{C}_2(1 + \delta \varepsilon / (1 - \delta))$, and $q \succeq p$. -/
theorem exists_worstCase_probVec_of_isCondD0_of_isCondD1 {n : ℕ} {δ ε : ℝ} {p : Fin n → ℝ}
    (hgrid : IsGridQuantile n δ) (hd0 : IsCondD0 p) (hd1 : IsCondD1 δ ε p) :
    ∃ q : Fin n → ℝ, IsProbVec q ∧ IsCondC1 δ ε q ∧
      IsCondC2 (1 + δ * ε / (1 - δ)) q ∧ PrefixMajorizes q p := by
  have hc1_p := isCondC1_of_isCondD0_of_isCondD1 hgrid hd0 hd1
  refine ⟨worstCaseProbVec δ ε, isProbVec_worstCaseProbVec hgrid hd1.2.1,
    isCondC1_worstCaseProbVec hgrid hd1.2.1, ?_,
    prefixMajorizes_worstCaseProbVec_of_isCondC1 hgrid hd0.1 hc1_p⟩
  have hcomm : 1 + δ * ε / (1 - δ) = 1 + ε * δ / (1 - δ) := by ring
  rw [hcomm]
  exact isCondC2_worstCaseProbVec hgrid.mem_Ioo hd1.2.1.1.le

end WorstCase

end Papers.arxiv_2308_11083
