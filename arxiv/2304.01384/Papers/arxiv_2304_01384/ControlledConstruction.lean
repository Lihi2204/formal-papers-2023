module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01384.ControlledConstructionHelpers

/-!
# Self-Interacting Markov Chains: Controlled Process Construction (Section 6.1)

This module formalizes Construction 6.1 (`\label{constr}`, `main.tex:1690-1956`) together with its
Markov block-entry support repair, support admissibility, high-probability event bounds, empirical
measure positivity estimates (`main.tex:2283-2380`), and sliding-window ergodic expectation bounds
for Amarjit Budhiraja, Adam Waterbury, and Pavlos Zoubouloglou, *Large deviations for empirical
measures of self-interacting Markov chains* (`arXiv:2304.01384`). All results hold under standard
Lean axioms.

## Main declarations and source correspondence

- Block index helpers (`\eqref{eq:clinjdef}`, `main.tex:1692-1707`): `mIdx`, `endIdx`, `pIdx`,
  `mIdx_lt_endIdx`, `mIdx_add_kStar_le_endIdx`, `endIdx_eq_mIdx_succ`.
- History and path predicates: `phase1Good`, `firstGoodIdx`, `tau0TriggeredUpTo`, `phase2Good`,
  `blockTriggeredUpTo`, `blockGood`, `priorBlocksGood`, `goodEvent`, `goodUpTo`.
- Construction 6.1 feedback policy and law (`\label{constr}`, `main.tex:1765-1955`):
  `constructedFeedbackPolicy`, `isSupportFeedbackPolicy_constructedFeedbackPolicy`,
  `constructedLaw`.
- Event probability, empirical positivity, and sliding-window ergodic estimates:
  `prob_not_phase1Good_le`, `prob_phase2Bad_le`, `prob_blockFail_le`, `prob_phase3Bad_le`,
  `prob_not_goodEvent_le`, `minProbMass_empiricalMeasure_ge_delta_div_eight`,
  `minProbMass_empiricalMeasure_ge_delta_div_eight_kStar_warmup`,
  `minProbMass_empiricalMeasure_ge_delta_div_sixteen_trigger`, `expected_window_l1Dist_le`,
  `expected_window_l1Dist_goodEvent_le`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01384

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

variable {S : Type*} [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]
  {G : ProbabilityMeasure S → Matrix S S ℝ} {hG : ∀ m, IsStochasticMatrix (G m)}
  {A : Matrix S S ℝ} {x₀ : S} {F : ProbabilityMeasure S → ℝ} {ε L_F : ℝ} {hLF : 0 < L_F}
  {hFLip : ∀ m₁ m₂, |F m₁ - F m₂| ≤ L_F * l1Dist m₁ m₂}

/-! ### 1. Block Grid Index Helpers -/

section BlockIndices

variable (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)

/-- Start index $m_j^n = m(t_n - T + j c_{\mathrm{sub}})$ of refined block $j$. -/
noncomputable def mIdx (n : ℕ) (j : Fin (p.sub.lMax + 1)) : ℕ :=
  stepIndex (harmonicTime n - p.pc.T + (j.1 : ℝ) * p.sub.cSub)

/-- End index of refined block $j$: $m_{j+1}^n$ for $j < l_{\max}$ and $n$ for $j = l_{\max}$. -/
noncomputable def endIdx (n : ℕ) (j : Fin (p.sub.lMax + 1)) : ℕ :=
  if j.1 < p.sub.lMax
  then stepIndex (harmonicTime n - p.pc.T + ((j.1 : ℝ) + 1) * p.sub.cSub)
  else n

/-- Interior split index $p_j^n = m(t_n - T + j c_{\mathrm{sub}} + \varepsilon_0)$ of block $j$. -/
noncomputable def pIdx (n : ℕ) (j : Fin (p.sub.lMax + 1)) : ℕ :=
  stepIndex (harmonicTime n - p.pc.T + (j.1 : ℝ) * p.sub.cSub + p.ε₀)

theorem mIdx_zero_eq (n : ℕ) :
    mIdx p n ⟨0, Nat.succ_pos _⟩ = stepIndex (harmonicTime n - p.pc.T) := by
  simp [mIdx]

theorem mIdx_mono (n : ℕ) {i j : Fin (p.sub.lMax + 1)} (hij : i ≤ j) :
    mIdx p n i ≤ mIdx p n j :=
  stepIndex_mono (by
    have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
    nlinarith [p.sub.cSub_pos])

theorem endIdx_eq_mIdx_succ (n : ℕ) (j : Fin (p.sub.lMax + 1)) (hj : j.1 < p.sub.lMax) :
    endIdx p n j = mIdx p n ⟨j.1 + 1, by omega⟩ := by
  simp [endIdx, mIdx, hj]

theorem endIdx_last (n : ℕ) : endIdx p n (Fin.last p.sub.lMax) = n := by
  simp [endIdx]

theorem mIdx_add_kStar_succ_le_pIdx {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1)) :
    mIdx p n j + p.kStar + 1 ≤ pIdx p n j := by
  have h := p.hn₁_gap1 n hn j; change p.kStar + 1 ≤ pIdx p n j - mIdx p n j at h; omega

theorem pIdx_add_kStar_succ_le_endIdx {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1)) :
    pIdx p n j + p.kStar + 1 ≤ endIdx p n j := by
  have h := p.hn₁_gap2 n hn j; change p.kStar + 1 ≤ endIdx p n j - pIdx p n j at h; omega

theorem mIdx_lt_endIdx {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1)) :
    mIdx p n j < endIdx p n j := by
  have := mIdx_add_kStar_succ_le_pIdx p hn j; have := pIdx_add_kStar_succ_le_endIdx p hn j; omega

theorem mIdx_add_kStar_le_endIdx {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1)) :
    mIdx p n j + p.kStar ≤ endIdx p n j := by
  have := mIdx_add_kStar_succ_le_pIdx p hn j; have := pIdx_add_kStar_succ_le_endIdx p hn j; omega

theorem mIdx_add_kStar_le_endIdx_pred {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1)) :
    mIdx p n j + p.kStar ≤ endIdx p n j - 1 := by
  have := mIdx_add_kStar_succ_le_pIdx p hn j; have := pIdx_add_kStar_succ_le_endIdx p hn j; omega

theorem r1_add_k1_add_two_le_mIdx {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1)) :
    p.r₁ + p.k₁ + 2 ≤ mIdx p n j :=
  (p.hn₁_m0 n hn).trans ((mIdx_zero_eq p n).symm ▸ mIdx_mono p n (Fin.zero_le j))

theorem endIdx_le_n (n : ℕ) (j : Fin (p.sub.lMax + 1)) : endIdx p n j ≤ n := by
  dsimp only [endIdx]; split_ifs with hj
  · conv_rhs => rw [← stepIndex_harmonicTime n]
    refine stepIndex_mono ?_
    have hj1 : ((j.1 : ℝ) + 1) * p.sub.cSub ≤ p.pc.T := by
      have h1 : (j.1 : ℝ) + 1 ≤ (p.sub.lMax : ℝ) := by exact_mod_cast hj
      have h2 := mul_le_mul_of_nonneg_right h1 p.sub.cSub_pos.le
      linarith [p.sub.T_sub_lMax_mul_cSub, p.sub.minBlockLen_pos]
    linarith
  · exact le_rfl

theorem endIdx_pred_le_mIdx_pred {n : ℕ} {i j : Fin (p.sub.lMax + 1)} (hij : i.1 < j.1) :
    endIdx p n i ≤ mIdx p n j := by
  have hi : i.1 < p.sub.lMax := by omega
  rw [endIdx_eq_mIdx_succ p n i hi]
  exact mIdx_mono p n (show (⟨i.1 + 1, by omega⟩ : Fin (p.sub.lMax + 1)) ≤ j from hij)

theorem block_index_unique {n : ℕ} {j₁ j₂ : Fin (p.sub.lMax + 1)} {m : ℕ}
    (h₁ : mIdx p n j₁ ≤ m ∧ m < endIdx p n j₁) (h₂ : mIdx p n j₂ ≤ m ∧ m < endIdx p n j₂) :
    j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := endIdx_pred_le_mIdx_pred p (n := n) hlt; omega
  · have := endIdx_pred_le_mIdx_pred p (n := n) hlt; omega

end BlockIndices

/-! ### 2. History and Path Predicates -/

section Predicates

/-- Slice `u m₀, …, u (m₀ + r)` of a finite history `u : Fin (k + 1) → S`. -/
def blockSliceHist {α : Type*} {k : ℕ} (u : Fin (k + 1) → α) (m₀ r : ℕ) (h : m₀ + r ≤ k) :
    Fin (r + 1) → α :=
  fun i ↦ u ⟨m₀ + i.1, by omega⟩

omit [Fintype S] [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] [BorelSpace S] in
theorem empiricalMeasureOfFintype_blockSliceHist {k : ℕ} (ω : ℕ → S) (m₀ r : ℕ)
    (h : m₀ + r ≤ k) :
    empiricalMeasureOfFintype (blockSliceHist (fun i : Fin (k + 1) ↦ ω i.1) m₀ r h) =
      empiricalMeasure (fun i ↦ ω (m₀ + i)) r :=
  (empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) (fun i ↦ ω (m₀ + i)) r).symm

variable (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)

/-- Phase 1 success on a path: some empirical measure strictly before `r₁` exceeds `aStar`. -/
def phase1Good (ω : ℕ → S) : Prop :=
  ∃ t : Fin p.r₁, p.aStar < minProbMass (empiricalMeasure ω t.1)

/-- History-level Phase 1 success up to step `k`. -/
def phase1GoodUpTo {k : ℕ} (u : Fin (k + 1) → S) : Prop :=
  ∃ t : Fin (k + 1), t.1 < p.r₁ ∧
    p.aStar < minProbMass (empiricalMeasureOfFintype (prefixCast u (Nat.lt_succ_iff.mp t.2)))

/-- First index `t < r₁` at which `minProbMass (empiricalMeasure ω t) > aStar` (or `r₁` if none).
-/
noncomputable def firstGoodIdx (ω : ℕ → S) : ℕ := by
  classical
  exact if h : phase1Good p ω then
    Nat.find (by obtain ⟨t, ht⟩ := h; exact ⟨t.1, t.2, ht⟩ :
      ∃ t : ℕ, t < p.r₁ ∧ p.aStar < minProbMass (empiricalMeasure ω t))
  else p.r₁

/-- History-level version of `firstGoodIdx` on `u : Fin (k + 1) → S`. -/
noncomputable def firstGoodIdxUpTo {k : ℕ} (u : Fin (k + 1) → S) : ℕ := by
  classical
  exact if h : phase1GoodUpTo p u then
    Nat.find (by obtain ⟨t, ht1, ht2⟩ := h; exact ⟨t.1, Nat.lt_succ_iff.mp t.2, ht1, ht2⟩ :
      ∃ t : ℕ, ∃ htk : t ≤ k, t < p.r₁ ∧
        p.aStar < minProbMass (empiricalMeasureOfFintype (prefixCast u htk)))
  else p.r₁

theorem firstGoodIdx_lt_r1 {ω : ℕ → S} (h : phase1Good p ω) : firstGoodIdx p ω < p.r₁ := by
  classical
  simp only [firstGoodIdx, h, ↓reduceDIte]
  exact (Nat.find_spec (by obtain ⟨t, ht⟩ := h; exact ⟨t.1, t.2, ht⟩ :
    ∃ t : ℕ, t < p.r₁ ∧ p.aStar < minProbMass (empiricalMeasure ω t))).1

theorem aStar_lt_minProbMass_firstGoodIdx {ω : ℕ → S} (h : phase1Good p ω) :
    p.aStar < minProbMass (empiricalMeasure ω (firstGoodIdx p ω)) := by
  classical
  simp only [firstGoodIdx, h, ↓reduceDIte]
  exact (Nat.find_spec (by obtain ⟨t, ht⟩ := h; exact ⟨t.1, t.2, ht⟩ :
    ∃ t : ℕ, t < p.r₁ ∧ p.aStar < minProbMass (empiricalMeasure ω t))).2

theorem minProbMass_le_aStar_of_lt_firstGoodIdx {ω : ℕ → S} (h : phase1Good p ω) {t : ℕ}
    (ht : t < firstGoodIdx p ω) : minProbMass (empiricalMeasure ω t) ≤ p.aStar := by
  classical
  have hlt_r1 : t < p.r₁ := ht.trans (firstGoodIdx_lt_r1 p h)
  simp only [firstGoodIdx, h, ↓reduceDIte] at ht
  have hnot := Nat.find_min (by obtain ⟨t', ht'⟩ := h; exact ⟨t'.1, t'.2, ht'⟩ :
    ∃ t : ℕ, t < p.r₁ ∧ p.aStar < minProbMass (empiricalMeasure ω t)) ht
  exact not_lt.mp fun hgt ↦ hnot ⟨hlt_r1, hgt⟩

theorem phase1GoodUpTo_iff_firstGoodIdx_le {k : ℕ} (ω : ℕ → S) :
    phase1GoodUpTo p (fun i : Fin (k + 1) ↦ ω i.1) ↔ phase1Good p ω ∧ firstGoodIdx p ω ≤ k := by
  classical
  constructor
  · rintro ⟨t, ht1, ht2⟩
    have hemp : empiricalMeasureOfFintype
        (prefixCast (fun i : Fin (k + 1) ↦ ω i.1) (Nat.lt_succ_iff.mp t.2)) =
        empiricalMeasure ω t.1 :=
      (empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ω t.1).symm
    rw [hemp] at ht2
    have h1 : phase1Good p ω := ⟨⟨t.1, ht1⟩, ht2⟩
    refine ⟨h1, ?_⟩
    simp only [firstGoodIdx, h1, ↓reduceDIte]
    exact (Nat.find_min' _ ⟨ht1, ht2⟩).trans (Nat.lt_succ_iff.mp t.2)
  · rintro ⟨h1, hle⟩
    refine ⟨⟨firstGoodIdx p ω, Nat.lt_succ_of_le hle⟩, firstGoodIdx_lt_r1 p h1, ?_⟩
    have hemp : empiricalMeasureOfFintype (prefixCast (fun i : Fin (k + 1) ↦ ω i.1) hle) =
        empiricalMeasure ω (firstGoodIdx p ω) :=
      (empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ω (firstGoodIdx p ω)).symm
    rw [hemp]
    exact aStar_lt_minProbMass_firstGoodIdx p h1

theorem phase1GoodUpTo_iff_phase1Good {k : ℕ} (hk : p.r₁ - 1 ≤ k) (ω : ℕ → S) :
    phase1GoodUpTo p (fun i : Fin (k + 1) ↦ ω i.1) ↔ phase1Good p ω := by
  rw [phase1GoodUpTo_iff_firstGoodIdx_le]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by have := firstGoodIdx_lt_r1 p h; omega⟩⟩

theorem firstGoodIdxUpTo_eq_firstGoodIdx {k : ℕ} {ω : ℕ → S} (h1 : phase1Good p ω)
    (hle : firstGoodIdx p ω ≤ k) :
    firstGoodIdxUpTo p (fun i : Fin (k + 1) ↦ ω i.1) = firstGoodIdx p ω := by
  classical
  have hu : phase1GoodUpTo p (fun i : Fin (k + 1) ↦ ω i.1) :=
    (phase1GoodUpTo_iff_firstGoodIdx_le p ω).mpr ⟨h1, hle⟩
  have hgt1 := aStar_lt_minProbMass_firstGoodIdx p h1
  have hlt1 := firstGoodIdx_lt_r1 p h1
  simp only [firstGoodIdxUpTo, hu, ↓reduceDIte, firstGoodIdx, h1] at hle hgt1 hlt1 ⊢
  refine le_antisymm ?_ ?_
  · refine Nat.find_min' _ ⟨hle, hlt1, ?_⟩
    have hemp : empiricalMeasureOfFintype (prefixCast (fun i : Fin (k + 1) ↦ ω i.1) hle) =
        empiricalMeasure ω _ :=
      (empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ω _).symm
    rwa [hemp]
  · refine Nat.find_min' _ ?_
    obtain ⟨htk, htr1, hgt⟩ := Nat.find_spec (by
      obtain ⟨t, ht1, ht2⟩ := hu; exact ⟨t.1, Nat.lt_succ_iff.mp t.2, ht1, ht2⟩ :
        ∃ t : ℕ, ∃ htk : t ≤ k, t < p.r₁ ∧
          p.aStar < minProbMass (empiricalMeasureOfFintype
            (prefixCast (fun i : Fin (k + 1) ↦ ω i.1) htk)))
    have hemp : empiricalMeasureOfFintype (prefixCast (fun i : Fin (k + 1) ↦ ω i.1) htk) =
        empiricalMeasure ω _ :=
      (empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ω _).symm
    rw [hemp] at hgt
    exact ⟨htr1, hgt⟩

/-- Phase 2 stopping trigger up to `limit`: some `s ∈ [t₀ + k₁, limit]` deviates from `q` by more
than `2 ε₀`. -/
def tau0TriggeredUpTo (t₀ limit : ℕ) (ω : ℕ → S) : Prop :=
  ∃ s : ℕ, t₀ + p.k₁ ≤ s ∧ s ≤ limit ∧ 2 * p.ε₀ < l1Dist (empiricalMeasure ω s) p.pc.q

/-- History-level version of `tau0TriggeredUpTo`. -/
def tau0TriggeredUpToHist (t₀ limit : ℕ) {k : ℕ} (u : Fin (k + 1) → S) : Prop :=
  ∃ s : Fin (k + 1), t₀ + p.k₁ ≤ s.1 ∧ s.1 ≤ limit ∧
    2 * p.ε₀ < l1Dist (empiricalMeasureOfFintype (prefixCast u (Nat.lt_succ_iff.mp s.2))) p.pc.q

theorem tau0TriggeredUpToHist_iff {t₀ limit k : ℕ} (hlk : limit ≤ k) (ω : ℕ → S) :
    tau0TriggeredUpToHist p t₀ limit (fun i : Fin (k + 1) ↦ ω i.1) ↔
      tau0TriggeredUpTo p t₀ limit ω := by
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    have hemp : empiricalMeasureOfFintype
        (prefixCast (fun i : Fin (k + 1) ↦ ω i.1) (Nat.lt_succ_iff.mp s.2)) =
        empiricalMeasure ω s.1 :=
      (empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ω s.1).symm
    rw [hemp] at h3; exact ⟨s.1, h1, h2, h3⟩
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨⟨s, by omega⟩, h1, h2, ?_⟩
    have hemp : empiricalMeasureOfFintype
        (prefixCast (fun i : Fin (k + 1) ↦ ω i.1) (by omega : s ≤ k)) = empiricalMeasure ω s :=
      (empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ω s).symm
    rwa [hemp]

/-- Phase 2 success event: `tau0` does not trigger before block `0` begins. -/
def phase2Good (n : ℕ) (ω : ℕ → S) : Prop :=
  ¬ tau0TriggeredUpTo p (firstGoodIdx p ω) (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1) ω

/-- Block `j` trigger up to block-local offset `limit`: some `r ∈ [kStar, limit]` has block
empirical measure deviating from `fstProb (blockBeta j)` by more than `ε₀`. -/
def blockTriggeredUpTo (n : ℕ) (j : Fin (p.sub.lMax + 1)) (limit : ℕ) (ω : ℕ → S) : Prop :=
  ∃ r : ℕ, p.kStar ≤ r ∧ r ≤ limit ∧
    p.ε₀ < l1Dist (empiricalMeasure (fun i ↦ ω (mIdx p n j + i)) r) (fstProb (p.sub.blockBeta j))

/-- History-level version of `blockTriggeredUpTo`. -/
def blockTriggeredUpToHist (n : ℕ) (j : Fin (p.sub.lMax + 1)) (limit : ℕ) {k : ℕ}
    (u : Fin (k + 1) → S) : Prop :=
  ∃ r : ℕ, ∃ hmr : mIdx p n j + r ≤ k, p.kStar ≤ r ∧ r ≤ limit ∧
    p.ε₀ < l1Dist (empiricalMeasureOfFintype (blockSliceHist u (mIdx p n j) r hmr))
      (fstProb (p.sub.blockBeta j))

theorem blockTriggeredUpToHist_iff {n limit k : ℕ} {j : Fin (p.sub.lMax + 1)}
    (hlim : mIdx p n j + limit ≤ k) (ω : ℕ → S) :
    blockTriggeredUpToHist p n j limit (fun i : Fin (k + 1) ↦ ω i.1) ↔
      blockTriggeredUpTo p n j limit ω := by
  constructor
  · rintro ⟨r, hmr, h1, h2, h3⟩
    rw [empiricalMeasureOfFintype_blockSliceHist] at h3; exact ⟨r, h1, h2, h3⟩
  · rintro ⟨r, h1, h2, h3⟩
    refine ⟨r, by omega, h1, h2, ?_⟩
    rwa [empiricalMeasureOfFintype_blockSliceHist]

theorem blockTriggeredUpToHist_of_lt {n limit k : ℕ} {j : Fin (p.sub.lMax + 1)}
    (hk : k < mIdx p n j) (u : Fin (k + 1) → S) :
    ¬ blockTriggeredUpToHist p n j limit u := by
  rintro ⟨r, hmr, _⟩; omega

/-- Block `j` success event: no deviation trigger throughout block `j`. -/
def blockGood (n : ℕ) (j : Fin (p.sub.lMax + 1)) (ω : ℕ → S) : Prop :=
  ¬ blockTriggeredUpTo p n j (endIdx p n j - 1 - mIdx p n j) ω

/-- All blocks strictly preceding `j` succeed. -/
def priorBlocksGood (n : ℕ) (j : Fin (p.sub.lMax + 1)) (ω : ℕ → S) : Prop :=
  ∀ i : Fin (p.sub.lMax + 1), i.1 < j.1 → blockGood p n i ω

/-- Full high-probability good event across all three phases. -/
def goodEvent (n : ℕ) (ω : ℕ → S) : Prop :=
  phase1Good p ω ∧ phase2Good p n ω ∧ ∀ j : Fin (p.sub.lMax + 1), blockGood p n j ω

/-- Path-level good event up to step `r` inside block `j`. -/
def goodUpTo (n : ℕ) (j : Fin (p.sub.lMax + 1)) (r : ℕ) (ω : ℕ → S) : Prop :=
  phase1Good p ω ∧ phase2Good p n ω ∧ priorBlocksGood p n j ω ∧
    ¬ blockTriggeredUpTo p n j (r - mIdx p n j) ω

/-- History-level version of `goodUpTo` (and prior-block goodness at block entry). -/
def phase3ReadyHist (n : ℕ) (j : Fin (p.sub.lMax + 1)) {k : ℕ} (u : Fin (k + 1) → S) : Prop :=
  phase1GoodUpTo p u ∧
    ¬ tau0TriggeredUpToHist p (firstGoodIdxUpTo p u) (mIdx p n ⟨0, Nat.succ_pos _⟩ - 1) u ∧
    (∀ i : Fin (p.sub.lMax + 1), i.1 < j.1 →
      ¬ blockTriggeredUpToHist p n i (endIdx p n i - 1 - mIdx p n i) u) ∧
    ¬ blockTriggeredUpToHist p n j (k - mIdx p n j) u

theorem phase3ReadyHist_iff_goodUpTo {n k : ℕ} (hn : p.n₁ ≤ n) {j : Fin (p.sub.lMax + 1)}
    (hk : mIdx p n j ≤ k) (ω : ℕ → S) :
    phase3ReadyHist p n j (fun i : Fin (k + 1) ↦ ω i.1) ↔ goodUpTo p n j k ω := by
  have hm0 : p.r₁ + p.k₁ + 2 ≤ mIdx p n ⟨0, Nat.succ_pos _⟩ := r1_add_k1_add_two_le_mIdx p hn _
  have hm0_le : mIdx p n ⟨0, Nat.succ_pos _⟩ ≤ k := (mIdx_mono p n (Fin.zero_le j)).trans hk
  have hp1 := phase1GoodUpTo_iff_phase1Good p (k := k) (by omega) ω
  simp only [phase3ReadyHist, goodUpTo, hp1]
  refine and_congr_right fun h1 ↦ ?_
  have ht0 : firstGoodIdxUpTo p (fun i : Fin (k + 1) ↦ ω i.1) = firstGoodIdx p ω :=
    firstGoodIdxUpTo_eq_firstGoodIdx p h1 (by have := firstGoodIdx_lt_r1 p h1; omega)
  rw [ht0, tau0TriggeredUpToHist_iff p (by omega)]
  refine and_congr_right fun _ ↦ ?_
  have hprior : (∀ i : Fin (p.sub.lMax + 1), i.1 < j.1 →
      ¬ blockTriggeredUpToHist p n i (endIdx p n i - 1 - mIdx p n i)
        (fun l : Fin (k + 1) ↦ ω l.1)) ↔ priorBlocksGood p n j ω := by
    refine forall₂_congr fun i hij ↦ ?_
    have hi_end : endIdx p n i ≤ mIdx p n j := endIdx_pred_le_mIdx_pred p hij
    have hi_lt : mIdx p n i < endIdx p n i := mIdx_lt_endIdx p hn i
    rw [blockTriggeredUpToHist_iff p (by omega)]; rfl
  rw [hprior, blockTriggeredUpToHist_iff p (by omega)]

theorem phase3ReadyHist_entry_iff {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1)) (ω : ℕ → S) :
    phase3ReadyHist p n j (fun i : Fin (mIdx p n j - 1 + 1) ↦ ω i.1) ↔
      phase1Good p ω ∧ phase2Good p n ω ∧ priorBlocksGood p n j ω := by
  have hm0 : p.r₁ + p.k₁ + 2 ≤ mIdx p n ⟨0, Nat.succ_pos _⟩ := r1_add_k1_add_two_le_mIdx p hn _
  have hm0_le : mIdx p n ⟨0, Nat.succ_pos _⟩ ≤ mIdx p n j := mIdx_mono p n (Fin.zero_le j)
  have hp1 := phase1GoodUpTo_iff_phase1Good p (k := mIdx p n j - 1) (by omega) ω
  simp only [phase3ReadyHist, hp1]
  refine and_congr_right fun h1 ↦ ?_
  have ht0 : firstGoodIdxUpTo p (fun i : Fin (mIdx p n j - 1 + 1) ↦ ω i.1) = firstGoodIdx p ω :=
    firstGoodIdxUpTo_eq_firstGoodIdx p h1 (by have := firstGoodIdx_lt_r1 p h1; omega)
  rw [ht0, tau0TriggeredUpToHist_iff p (by omega)]
  refine and_congr_right fun _ ↦ ?_
  have hprior : (∀ i : Fin (p.sub.lMax + 1), i.1 < j.1 →
      ¬ blockTriggeredUpToHist p n i (endIdx p n i - 1 - mIdx p n i)
        (fun l : Fin (mIdx p n j - 1 + 1) ↦ ω l.1)) ↔ priorBlocksGood p n j ω := by
    refine forall₂_congr fun i hij ↦ ?_
    have hi_end : endIdx p n i ≤ mIdx p n j := endIdx_pred_le_mIdx_pred p hij
    have hi_lt : mIdx p n i < endIdx p n i := mIdx_lt_endIdx p hn i
    rw [blockTriggeredUpToHist_iff p (by omega)]; rfl
  have hnot : ¬ blockTriggeredUpToHist p n j 0 (fun i : Fin (mIdx p n j - 1 + 1) ↦ ω i.1) :=
    blockTriggeredUpToHist_of_lt p (by omega) _
  have hzero : mIdx p n j - 1 - mIdx p n j = 0 := by omega
  simp only [hprior, hzero, hnot, not_false_eq_true, and_true]

theorem blockGood_iff {n : ℕ} (j : Fin (p.sub.lMax + 1)) (ω : ℕ → S) :
    blockGood p n j ω ↔ ¬ blockTriggeredUpTo p n j (endIdx p n j - 1 - mIdx p n j) ω := Iff.rfl

end Predicates

/-! ### 3. Construction 6.1 Feedback Policy and Law -/

section ConstructedPolicy

variable (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)

/-- Feedback policy implementing Construction 6.1 (`\label{constr}`, `main.tex:1765-1955`) with
Markov block-entry repair: uses `G` initially and after any trigger, `pc.Q` in Phase 2, and
`blockTrans j` at block-entry `mIdx j - 1` and throughout block `j` while no trigger occurs. -/
noncomputable def constructedFeedbackPolicy (n : ℕ) : FeedbackPolicy S n := by
  classical
  exact fun k u ↦
    let Gstep := kernelRowProb (G (empiricalMeasureOfFintype u)) (hG _) (u (Fin.last k.1))
    if ¬ phase1GoodUpTo p u then Gstep
    else if k.1 + 1 < mIdx p n ⟨0, Nat.succ_pos _⟩ then
      if ¬ tau0TriggeredUpToHist p (firstGoodIdxUpTo p u) k.1 u then
        kernelRowProb p.pc.Q p.pc.hQ_stoch (u (Fin.last k.1))
      else Gstep
    else if hblk : ∃ j : Fin (p.sub.lMax + 1), mIdx p n j ≤ k.1 + 1 ∧ k.1 + 1 < endIdx p n j then
      let j := Classical.choose hblk
      if phase3ReadyHist p n j u then
        kernelRowProb (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
          (u (Fin.last k.1))
      else Gstep
    else Gstep

/-- Every transition chosen by `constructedFeedbackPolicy` is supported on `posSupport A`. -/
theorem isSupportFeedbackPolicy_constructedFeedbackPolicy (n : ℕ) :
    IsSupportFeedbackPolicy A (constructedFeedbackPolicy p n) := by
  classical
  intro k u y hy
  have hG0 : probMass (kernelRowProb (G (empiricalMeasureOfFintype u)) (hG _) (u (Fin.last k.1))) y
      = 0 := by
    rw [probMass_kernelRowProb]
    exact p.hCompat.2 _ _ (p.hCompat.1.notMem_posSupport_iff.mp hy) _
  dsimp only [constructedFeedbackPolicy]
  split_ifs with h1 h2 h3 h4 h5
  · exact hG0
  · rw [probMass_kernelRowProb]; exact (p.pc.hQ_zero _ _).mpr hy
  · rw [probMass_kernelRowProb]; exact (p.sub.blockTrans_eq_zero_iff _ _ _).mpr hy
  · exact hG0
  · exact hG0
  · exact hG0

/-- Canonical controlled path-space law on $S^{\mathbb{N}}$ induced by `constructedFeedbackPolicy`.
-/
noncomputable def constructedLaw (n : ℕ) : Measure (ℕ → S) :=
  feedbackCanonicalLaw G hG x₀ (constructedFeedbackPolicy p n)

instance instIsProbabilityMeasureConstructedLaw (n : ℕ) :
    IsProbabilityMeasure (constructedLaw p n) := by
  dsimp [constructedLaw]; infer_instance

/-- Step evaluation of `constructedFeedbackPolicy` inside Phase 2 (`k < mIdx 0 - 1`) before
triggering `τ₀`. -/
theorem constructedFeedbackPolicy_phase2 {n : ℕ} (hn : p.n₁ ≤ n) {k : ℕ}
    (hk : k + 1 < mIdx p n ⟨0, Nat.succ_pos _⟩) (u : Fin (k + 1) → S)
    (h1 : phase1GoodUpTo p u) (hnot : ¬ tau0TriggeredUpToHist p (firstGoodIdxUpTo p u) k u) :
    feedbackStepProb G hG (constructedFeedbackPolicy p n) k u =
      kernelRowProb p.pc.Q p.pc.hQ_stoch (u (Fin.last k)) := by
  classical
  have hkn : k < n := by
    have := mIdx_lt_endIdx p hn ⟨0, Nat.succ_pos _⟩; have := endIdx_le_n p n ⟨0, Nat.succ_pos _⟩
    omega
  rw [feedbackStepProb_of_lt _ _ _ hkn]; dsimp only [constructedFeedbackPolicy]
  simp only [h1, not_true_eq_false, ↓reduceIte, hk, hnot, not_false_eq_true]

/-- Step evaluation of `constructedFeedbackPolicy` at block `j` entry or interior
(`mIdx j ≤ k + 1 < endIdx j`) when `phase3ReadyHist` holds. -/
theorem constructedFeedbackPolicy_block {n : ℕ} (j : Fin (p.sub.lMax + 1)) {k : ℕ}
    (hk₁ : mIdx p n j ≤ k + 1) (hk₂ : k + 1 < endIdx p n j) (u : Fin (k + 1) → S)
    (hready : phase3ReadyHist p n j u) :
    feedbackStepProb G hG (constructedFeedbackPolicy p n) k u =
      kernelRowProb (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
        (u (Fin.last k)) := by
  classical
  have hkn : k < n := by have := endIdx_le_n p n j; omega
  have hnot_p2 : ¬ k + 1 < mIdx p n ⟨0, Nat.succ_pos _⟩ := by
    have : mIdx p n ⟨0, Nat.succ_pos _⟩ ≤ mIdx p n j := mIdx_mono p n (Fin.zero_le j); omega
  have hblk : ∃ i : Fin (p.sub.lMax + 1), mIdx p n i ≤ k + 1 ∧ k + 1 < endIdx p n i :=
    ⟨j, hk₁, hk₂⟩
  have hchoose : Classical.choose hblk = j :=
    block_index_unique p (Classical.choose_spec hblk) ⟨hk₁, hk₂⟩
  rw [feedbackStepProb_of_lt _ _ _ hkn]; dsimp only [constructedFeedbackPolicy]
  simp only [hready.1, not_true_eq_false, ↓reduceIte, hnot_p2, hblk, ↓reduceDIte, hchoose, hready]

theorem constructedFeedbackPolicy_eq_G_of_fallback {n : ℕ} (k : Fin n) (u : Fin (k.1 + 1) → S)
    (h : ¬ phase1GoodUpTo p u ∨ (k.1 + 1 < mIdx p n ⟨0, Nat.succ_pos _⟩ ∧
        tau0TriggeredUpToHist p (firstGoodIdxUpTo p u) k.1 u) ∨
      (¬ k.1 + 1 < mIdx p n ⟨0, Nat.succ_pos _⟩ ∧ ∀ j : Fin (p.sub.lMax + 1),
        mIdx p n j ≤ k.1 + 1 → k.1 + 1 < endIdx p n j → ¬ phase3ReadyHist p n j u)) :
    constructedFeedbackPolicy p n k u =
      kernelRowProb (G (empiricalMeasureOfFintype u)) (hG _) (u (Fin.last k.1)) := by
  classical
  dsimp only [constructedFeedbackPolicy]
  split_ifs with h1 h2 h3 h4 h5 <;> rcases h with ha | ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> first
    | exact absurd h1 ha | exact absurd hb h2 | exact absurd h2 hb | exact absurd hc h3
    | exact absurd h5 (hc _ (Classical.choose_spec h4).1 (Classical.choose_spec h4).2) | rfl

end ConstructedPolicy

/-! ### 4. Event Probability Bounds -/

section ProbabilityBounds

variable (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)

/-- Phase 1 failure probability bound: $P(\neg \text{phase1Good}) \le \varepsilon_1$. -/
theorem prob_not_phase1Good_le {n : ℕ} (hn : p.n₁ ≤ n) :
    (constructedLaw p n).real {ω | ¬ phase1Good p ω} ≤ p.ε₁ := by
  classical
  let m : ℕ := p.r₁ - 1
  have hm1 : m + 1 = p.r₁ := Nat.sub_add_cancel p.hr₁_ge1
  let E : (Fin (m + 1) → S) → Prop := fun u ↦ ¬ phase1GoodUpTo p u
  have hset : {ω : ℕ → S | ¬ phase1Good p ω} =
      {ω : ℕ → S | E (fun i : Fin (m + 1) ↦ ω i.1)} := by
    ext ω; exact not_congr (phase1GoodUpTo_iff_phase1Good p le_rfl ω).symm
  rw [hset, constructedLaw,
    measureReal_prefixEvent_eq_sum (map_prefix_feedbackCanonicalLaw G hG x₀ _ m) E]
  have hsum_eq : (∑ w : Fin (m + 1) → S,
        if E w then feedbackPrefixPMF G hG x₀ (constructedFeedbackPolicy p n) m w else 0) =
      ∑ w : Fin (m + 1) → S, if E w then simcPrefixPMF G hG x₀ m w else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hE : E w
    · simp only [hE, ↓reduceIte]
      refine feedbackPrefixPMF_eq_simcPrefixPMF_of_agree G hG x₀ _ w fun k hk ↦ ?_
      have hkn : k < n := by
        have := r1_add_k1_add_two_le_mIdx p hn ⟨0, Nat.succ_pos _⟩
        have := mIdx_lt_endIdx p hn ⟨0, Nat.succ_pos _⟩
        have := endIdx_le_n p n ⟨0, Nat.succ_pos _⟩
        omega
      have hnot1 : ¬ phase1GoodUpTo p (prefixCast w hk.le) := by
        rintro ⟨t, ht1, ht2⟩; exact hE ⟨⟨t.1, by omega⟩, ht1, ht2⟩
      rw [feedbackStepProb_of_lt _ _ _ hkn]
      dsimp only [constructedFeedbackPolicy]
      simp [hnot1]
    · simp [hE]
  rw [hsum_eq,
    ← measureReal_prefixEvent_eq_sum (map_prefix_simcCanonicalLaw G hG x₀ m) E, ← hset]
  have hsimc_eq : {ω : ℕ → S | ¬ phase1Good p ω} =
      {ω : ℕ → S | ∀ k ∈ Finset.Icc 1 p.r₁,
        ∃ x : S, probMass (empiricalMeasure ω (k - 1)) x ≤ p.aStar} := by
    ext ω
    simp only [Set.mem_ofPred_eq, phase1Good, not_exists, not_lt, Finset.mem_Icc,
      minProbMass_def, Finset.inf'_le_iff, Finset.mem_univ, true_and]
    exact ⟨fun h k hk ↦ h ⟨k - 1, by omega⟩, fun h t ↦ h (t.1 + 1) ⟨by omega, by omega⟩⟩
  rw [hsimc_eq]
  exact p.hr₁_bound

/-- Phase 2 failure probability bound:
$P(\text{phase1Good} \land \neg \text{phase2Good}) \le \varepsilon_1$. -/
theorem prob_phase2Bad_le {n : ℕ} (hn : p.n₁ ≤ n) :
    (constructedLaw p n).real {ω | phase1Good p ω ∧ ¬ phase2Good p n ω} ≤ p.ε₁ := by
  classical
  let m0 : ℕ := mIdx p n ⟨0, Nat.succ_pos _⟩
  have hm0_ge : p.r₁ + p.k₁ + 2 ≤ m0 := r1_add_k1_add_two_le_mIdx p hn ⟨0, Nat.succ_pos _⟩
  have hm0_le : m0 ≤ n :=
    (mIdx_lt_endIdx p hn ⟨0, Nat.succ_pos _⟩).le.trans (endIdx_le_n p n ⟨0, Nat.succ_pos _⟩)
  let M : ℕ := m0 - 1
  have hpiece : ∀ t₀ : Fin p.r₁,
      (constructedLaw p n).real
        {ω | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1 ∧ ¬ phase2Good p n ω} ≤
      (constructedLaw p n).real {ω | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1} *
        (p.ε₁ / (Fintype.card S : ℝ)) := fun t₀ ↦ by
    let d : ℕ := M - t₀.1
    have hMd : t₀.1 + d = M := by omega
    let P₀ : (Fin (t₀.1 + 1) → S) → Prop := fun u ↦
      phase1GoodUpTo p u ∧ firstGoodIdxUpTo p u = t₀.1
    let bad : (s : ℕ) → s ≤ d → (Fin (t₀.1 + s + 1) → S) → Prop := fun s _ u ↦
      p.k₁ ≤ s ∧ 2 * p.ε₀ < l1Dist (empiricalMeasureOfFintype u) p.pc.q
    let π_aux : FeedbackPolicy S n := fun k u ↦
      if hk : t₀.1 ≤ k.1 ∧ k.1 < M then
        if P₀ (prefixCast u hk.1) then kernelRowProb p.pc.Q p.pc.hQ_stoch (u (Fin.last k.1))
        else constructedFeedbackPolicy p n k u
      else constructedFeedbackPolicy p n k u
    let E_path : (Fin (t₀.1 + d + 1) → S) → Prop := fun w ↦
      P₀ (prefixCast w (Nat.le_add_right t₀.1 d)) ∧
        ∃ s : Fin (d + 1), bad s.1 (Nat.lt_succ_iff.mp s.2) (prefixCast w (by omega))
    have hset_eq : {ω : ℕ → S | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1 ∧ ¬ phase2Good p n ω} =
        {ω : ℕ → S | E_path (fun i : Fin (t₀.1 + d + 1) ↦ ω i.1)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, E_path, P₀, bad, phase2Good, tau0TriggeredUpTo, not_not]
      constructor
      · rintro ⟨h1, ht0, s, hs1, hs2, hdist⟩
        rw [ht0] at hs1
        change s ≤ M at hs2
        have hP0 : phase1GoodUpTo p (fun i : Fin (t₀.1 + 1) ↦ ω i.1) ∧
            firstGoodIdxUpTo p (fun i : Fin (t₀.1 + 1) ↦ ω i.1) = t₀.1 :=
          ⟨(phase1GoodUpTo_iff_firstGoodIdx_le p ω).mpr ⟨h1, ht0.le⟩,
            (firstGoodIdxUpTo_eq_firstGoodIdx p h1 ht0.le).trans ht0⟩
        refine ⟨hP0, ⟨s - t₀.1, by omega⟩, ?_, ?_⟩
        · dsimp only; omega
        have hs_eq : t₀.1 + (s - t₀.1) = s := by omega
        change 2 * p.ε₀ < l1Dist (empiricalMeasureOfFintype
          (fun i : Fin (t₀.1 + (s - t₀.1) + 1) ↦ ω i.1)) p.pc.q
        rw [← empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ω (t₀.1 + (s - t₀.1)), hs_eq]
        exact hdist
      · rintro ⟨⟨h1u, ht0u⟩, s, hs1, hdist⟩
        have h1 : phase1Good p ω := ((phase1GoodUpTo_iff_firstGoodIdx_le p ω).mp h1u).1
        have hle : firstGoodIdx p ω ≤ t₀.1 := ((phase1GoodUpTo_iff_firstGoodIdx_le p ω).mp h1u).2
        have ht0 : firstGoodIdx p ω = t₀.1 :=
          (firstGoodIdxUpTo_eq_firstGoodIdx p h1 hle).symm.trans ht0u
        refine ⟨h1, ht0, t₀.1 + s.1, by omega, by omega, ?_⟩
        change 2 * p.ε₀ < l1Dist (empiricalMeasureOfFintype
          (fun i : Fin (t₀.1 + s.1 + 1) ↦ ω i.1)) p.pc.q at hdist
        rwa [← empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ω (t₀.1 + s.1)] at hdist
    rw [hset_eq, constructedLaw,
      measureReal_prefixEvent_eq_sum (map_prefix_feedbackCanonicalLaw G hG x₀ _ _) E_path]
    have hagree : ∀ (s : ℕ) (hs : s ≤ d) (u : Fin (t₀.1 + s + 1) → S),
        P₀ (prefixCast u (Nat.le_add_right t₀.1 s)) →
        (∀ (s' : ℕ) (hs' : s' < s), ¬ bad s' (hs'.le.trans hs) (prefixCast u (by omega))) →
        ∀ (k : ℕ) (hk : k < t₀.1 + s),
          feedbackStepProb G hG (constructedFeedbackPolicy p n) k (prefixCast u hk.le) =
            feedbackStepProb G hG π_aux k (prefixCast u hk.le) := by
      intro s hs u hP₀ hnobad k hk
      have hkn : k < n := by omega
      by_cases hkt : t₀.1 ≤ k ∧ k < M
      · have hP₀' : P₀ (prefixCast (prefixCast u hk.le) hkt.1) := hP₀
        have hrhs : feedbackStepProb G hG π_aux k (prefixCast u hk.le) =
            kernelRowProb p.pc.Q p.pc.hQ_stoch (prefixCast u hk.le (Fin.last k)) := by
          rw [feedbackStepProb_of_lt _ _ _ hkn]; dsimp only [π_aux]
          simp only [hkt.1, hkt.2, and_self, ↓reduceDIte, hP₀', ↓reduceIte]
        let ωu : ℕ → S := fun i ↦ if hi : i ≤ t₀.1 + s then u ⟨i, by omega⟩ else x₀
        have hu_eq : ∀ {l : ℕ} (hl : l ≤ t₀.1 + s),
            prefixCast u hl = fun i : Fin (l + 1) ↦ ωu i.1 := fun hl ↦ by
          ext i; simp [ωu, show i.1 ≤ t₀.1 + s by omega]
        have h1ω : phase1Good p ωu ∧ firstGoodIdx p ωu = t₀.1 := by
          have hPω : phase1GoodUpTo p (fun i : Fin (t₀.1 + 1) ↦ ωu i.1) ∧
              firstGoodIdxUpTo p (fun i : Fin (t₀.1 + 1) ↦ ωu i.1) = t₀.1 := by
            simpa [hu_eq (Nat.le_add_right t₀.1 s)] using hP₀
          obtain ⟨h1, hle⟩ := (phase1GoodUpTo_iff_firstGoodIdx_le p ωu).mp hPω.1
          exact ⟨h1, (firstGoodIdxUpTo_eq_firstGoodIdx p h1 hle).symm.trans hPω.2⟩
        have h1k : phase1GoodUpTo p (prefixCast u hk.le) := by
          rw [hu_eq hk.le, phase1GoodUpTo_iff_firstGoodIdx_le]; exact ⟨h1ω.1, by omega⟩
        have ht0k : firstGoodIdxUpTo p (prefixCast u hk.le) = t₀.1 := by
          rw [hu_eq hk.le, firstGoodIdxUpTo_eq_firstGoodIdx p h1ω.1 (by omega), h1ω.2]
        have hnot_trig : ¬ tau0TriggeredUpToHist p (firstGoodIdxUpTo p (prefixCast u hk.le)) k
            (prefixCast u hk.le) := by
          rw [ht0k]
          rintro ⟨r, hr1, hr2, hr3⟩
          refine hnobad (r.1 - t₀.1) (by omega) ⟨by omega, ?_⟩
          have hemp_eq : empiricalMeasureOfFintype
              (prefixCast (prefixCast u hk.le) (Nat.lt_succ_iff.mp r.2)) =
              empiricalMeasureOfFintype (prefixCast u (by omega : t₀.1 + (r.1 - t₀.1) ≤ t₀.1 + s))
              := by
            rw [hu_eq hk.le, hu_eq (by omega)]
            have hEq : t₀.1 + (r.1 - t₀.1) = r.1 := by omega
            change empiricalMeasureOfFintype (fun i : Fin (r.1 + 1) ↦ ωu i.1) =
              empiricalMeasureOfFintype (fun i : Fin (t₀.1 + (r.1 - t₀.1) + 1) ↦ ωu i.1)
            rw [← empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ωu r.1,
              ← empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ωu (t₀.1 + (r.1 - t₀.1)),
              hEq]
          rwa [hemp_eq] at hr3
        rw [hrhs, constructedFeedbackPolicy_phase2 p hn (by omega) _ h1k hnot_trig]
      · rw [feedbackStepProb_of_lt _ _ _ hkn, feedbackStepProb_of_lt _ _ _ hkn]
        dsimp only [π_aux]; simp only [hkt, ↓reduceDIte]
    rw [sum_feedbackPrefixPMF_eq_of_agree_before_hit G hG x₀
      (constructedFeedbackPolicy p n) π_aux P₀ bad hagree]
    let f_tail : (Fin (d + 1) → S) → ℝ≥0∞ := fun v ↦
      if ∃ (m : ℕ) (_ : p.k₀ ≤ m) (hm : m ≤ d + 1),
          p.ε₀ ≤ l1Dist (empiricalMeasureOfFintype (prefixCast v (by omega : m - 1 ≤ d))) p.pc.q
      then 1 else 0
    have hle_tail : (∑ w : Fin (t₀.1 + d + 1) → S,
          if E_path w then feedbackPrefixPMF G hG x₀ π_aux (t₀.1 + d) w else 0) ≤
        ∑ w : Fin (t₀.1 + d + 1) → S,
          if P₀ (prefixCast w (Nat.le_add_right t₀.1 d)) then
            feedbackPrefixPMF G hG x₀ π_aux (t₀.1 + d) w * f_tail (tailCast w) else 0 := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      by_cases hEw : E_path w
      · simp only [hEw, hEw.1, ↓reduceIte]
        obtain ⟨s, hs1, hdist⟩ := hEw.2
        have hft : f_tail (tailCast w) = 1 := by
          simp only [f_tail, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
          refine ⟨s.1 + 1, by rw [p.hk₁_eq] at hs1; omega, by omega, ?_⟩
          let ωw : ℕ → S := fun i ↦ if hi : i ≤ t₀.1 + d then w ⟨i, by omega⟩ else x₀
          have h1 : empiricalMeasureOfFintype (prefixCast w (by omega : t₀.1 + s.1 ≤ t₀.1 + d)) =
              empiricalMeasure ωw (t₀.1 + s.1) := by
            rw [empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ωw (t₀.1 + s.1)]
            congr 1; ext i; simp [ωw, show i.1 ≤ t₀.1 + d by omega]
          have h2 : empiricalMeasureOfFintype
              (prefixCast (tailCast (m₀ := t₀.1) (d := d) w) (by omega : s.1 + 1 - 1 ≤ d)) =
              empiricalMeasure (fun i ↦ ωw (t₀.1 + i)) s.1 := by
            rw [empiricalMeasure_eq_empiricalMeasureOfFintype (S := S)]
            congr 1; ext i; simp [ωw, show t₀.1 + i.1 ≤ t₀.1 + d by omega]
          rw [h1] at hdist; rw [h2]
          have htri := l1Dist_triangle (empiricalMeasure ωw (t₀.1 + s.1))
            (empiricalMeasure (fun i ↦ ωw (t₀.1 + i)) s.1) p.pc.q
          have hdrift : l1Dist (empiricalMeasure ωw (t₀.1 + s.1))
              (empiricalMeasure (fun i ↦ ωw (t₀.1 + i)) s.1) ≤
              2 * (t₀.1 : ℝ) / (((t₀.1 + s.1 : ℕ) : ℝ) + 1) := by
            simpa [Nat.add_sub_cancel_left] using
              l1Dist_empiricalMeasure_tail_le ωw (Nat.le_add_right t₀.1 s.1)
          have hk1_gt : 4 * ((p.r₁ : ℝ) + 1) / p.ε₀ < (p.k₁ : ℝ) := by
            rw [p.hk₁_eq]; push_cast
            linarith [Nat.lt_floor_add_one (4 * ((p.r₁ : ℝ) + 1) / p.ε₀),
              (Nat.cast_nonneg p.k₀ : (0 : ℝ) ≤ (p.k₀ : ℝ))]
          have hdrift_le : 2 * (t₀.1 : ℝ) / (((t₀.1 + s.1 : ℕ) : ℝ) + 1) ≤ p.ε₀ := by
            have hnum : 2 * (t₀.1 : ℝ) ≤ 4 * ((p.r₁ : ℝ) + 1) := by
              have : (t₀.1 : ℝ) ≤ (p.r₁ : ℝ) := by exact_mod_cast t₀.2.le
              linarith
            have hden : 4 * ((p.r₁ : ℝ) + 1) / p.ε₀ ≤ ((t₀.1 + s.1 : ℕ) : ℝ) + 1 := by
              have : (p.k₁ : ℝ) ≤ ((t₀.1 + s.1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : p.k₁ ≤ t₀.1 + s.1)
              linarith
            rw [div_le_iff₀ (by positivity)]
            have hmul := (div_le_iff₀ p.hε₀_pos).mp hden
            nlinarith [p.hε₀_pos]
          linarith
        rw [hft, mul_one]
      · simp [hEw]
    have hmarkov := sum_feedbackPrefixPMF_tail_markov G hG x₀ π_aux t₀.1 d P₀ p.pc.Q p.pc.hQ_stoch
      (fun k hk₁ hk₂ u hP ↦ by
        have hkn : k < n := by omega
        rw [feedbackStepProb_of_lt _ _ _ hkn]
        dsimp only [π_aux]
        simp only [hk₁, show k < M by omega, and_self, ↓reduceDIte, hP, ↓reduceIte])
      f_tail
    have hinner : ∀ y : S,
        (∑ v : Fin (d + 1) → S, markovPrefixPMF p.pc.Q p.pc.hQ_stoch y d v * f_tail v) ≤
          ENNReal.ofReal (p.ε₁ / (Fintype.card S : ℝ)) := fun y ↦ by
      let Ev : (Fin (d + 1) → S) → Prop := fun v ↦
        ∃ (m : ℕ) (_ : p.k₀ ≤ m) (hm : m ≤ d + 1),
          p.ε₀ ≤ l1Dist (empiricalMeasureOfFintype (prefixCast v (by omega : m - 1 ≤ d))) p.pc.q
      have hsum_ev : (∑ v : Fin (d + 1) → S,
            markovPrefixPMF p.pc.Q p.pc.hQ_stoch y d v * f_tail v) =
          ∑ v : Fin (d + 1) → S, if Ev v then markovPrefixPMF p.pc.Q p.pc.hQ_stoch y d v else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by simp [f_tail, Ev]
      rw [hsum_ev]
      have hfin : (∑ v : Fin (d + 1) → S,
            if Ev v then markovPrefixPMF p.pc.Q p.pc.hQ_stoch y d v else 0) ≠ ∞ :=
        ne_of_lt (lt_of_le_of_lt (sum_markovPrefixPMF_ite_le_one _ _ _ _ _) ENNReal.one_lt_top)
      rw [← ENNReal.ofReal_toReal hfin]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← measureReal_prefixEvent_eq_sum
        (markovPrefixPMF_toMeasure_eq_map_markovChainLaw p.pc.Q p.pc.hQ_stoch y d).symm Ev]
      refine (measureReal_mono ?_).trans (p.hk₀_tail y)
      rintro ω ⟨m, hm1, hm2, hdist⟩
      refine ⟨m, hm1, ?_⟩
      have hemp : empiricalMeasureOfFintype
          (prefixCast (fun i : Fin (d + 1) ↦ ω i.1) (by omega : m - 1 ≤ d)) =
          empiricalMeasure ω (m - 1) :=
        (empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ω (m - 1)).symm
      rwa [hemp] at hdist
    have hπ_pref : ∀ u : Fin (t₀.1 + 1) → S,
        feedbackPrefixPMF G hG x₀ π_aux t₀.1 u =
          feedbackPrefixPMF G hG x₀ (constructedFeedbackPolicy p n) t₀.1 u := fun u ↦
      feedbackPrefixPMF_eq_of_agree G hG x₀ π_aux _ u fun k hk ↦ by
        have hkn : k < n := by omega
        rw [feedbackStepProb_of_lt _ _ _ hkn, feedbackStepProb_of_lt _ _ _ hkn]
        dsimp only [π_aux]; simp only [show ¬ (t₀.1 ≤ k ∧ k < M) by omega, ↓reduceDIte]
    have hbound_enn : (∑ w : Fin (t₀.1 + d + 1) → S,
          if E_path w then feedbackPrefixPMF G hG x₀ π_aux (t₀.1 + d) w else 0) ≤
        (∑ u : Fin (t₀.1 + 1) → S,
          if P₀ u then feedbackPrefixPMF G hG x₀ (constructedFeedbackPolicy p n) t₀.1 u else 0) *
          ENNReal.ofReal (p.ε₁ / (Fintype.card S : ℝ)) := by
      refine hle_tail.trans (hmarkov.trans_le ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      by_cases hP : P₀ u
      · simp only [hP, ↓reduceIte, hπ_pref u]; exact mul_le_mul_right (hinner _) _
      · simp [hP]
    have hP0_ne_top : (∑ u : Fin (t₀.1 + 1) → S,
          if P₀ u then feedbackPrefixPMF G hG x₀ (constructedFeedbackPolicy p n) t₀.1 u else 0) ≠
        ∞ :=
      ne_of_lt (lt_of_le_of_lt (sum_feedbackPrefixPMF_ite_le_one _ _ _ _ _ _) ENNReal.one_lt_top)
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hP0_ne_top ENNReal.ofReal_ne_top) hbound_enn
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_nonneg p.hε₁_pos.le (Nat.cast_nonneg _)),
      ← measureReal_prefixEvent_eq_sum (map_prefix_feedbackCanonicalLaw G hG x₀ _ t₀.1) P₀]
      at htoReal
    have hP0_set : {ω : ℕ → S | P₀ (fun i : Fin (t₀.1 + 1) ↦ ω i.1)} =
        {ω : ℕ → S | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1} := by
      ext ω; simp only [Set.mem_ofPred_eq, P₀, phase1GoodUpTo_iff_firstGoodIdx_le]
      exact ⟨fun ⟨⟨h1, hle⟩, heq⟩ ↦
          ⟨h1, (firstGoodIdxUpTo_eq_firstGoodIdx p h1 hle).symm.trans heq⟩,
        fun ⟨h1, heq⟩ ↦ ⟨⟨h1, heq.le⟩, (firstGoodIdxUpTo_eq_firstGoodIdx p h1 heq.le).trans heq⟩⟩
    rwa [hP0_set] at htoReal
  have hunion : {ω : ℕ → S | phase1Good p ω ∧ ¬ phase2Good p n ω} =
      ⋃ t₀ ∈ (Finset.univ : Finset (Fin p.r₁)),
        {ω | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1 ∧ ¬ phase2Good p n ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion₂, Finset.mem_univ, exists_const]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨firstGoodIdx p ω, firstGoodIdx_lt_r1 p h1⟩, h1, rfl, h2⟩,
      fun ⟨_, h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hunion]
  have hsum_disj : ∑ t₀ : Fin p.r₁,
      (constructedLaw p n).real {ω | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1} ≤ 1 := by
    have hmeas_t0 : ∀ t₀ : Fin p.r₁,
        MeasurableSet {ω : ℕ → S | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1} := fun t₀ ↦ by
      have hEq : {ω : ℕ → S | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1} =
          (fun (ω : ℕ → S) (i : Fin (t₀.1 + 1)) ↦ ω i.1) ⁻¹'
            {u | phase1GoodUpTo p u ∧ firstGoodIdxUpTo p u = t₀.1} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, phase1GoodUpTo_iff_firstGoodIdx_le]
        exact ⟨fun ⟨h1, heq⟩ ↦ ⟨⟨h1, heq.le⟩,
            (firstGoodIdxUpTo_eq_firstGoodIdx p h1 heq.le).trans heq⟩,
          fun ⟨⟨h1, hle⟩, heq⟩ ↦ ⟨h1, (firstGoodIdxUpTo_eq_firstGoodIdx p h1 hle).symm.trans heq⟩⟩
      rw [hEq]
      exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) MeasurableSet.of_discrete
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin p.r₁)) : Set (Fin p.r₁))
        (fun t₀ ↦ {ω : ℕ → S | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1}) := by
      intro a _ b _ hab
      refine Set.disjoint_left.mpr fun ω ha hb ↦ hab (Fin.ext (ha.2.symm.trans hb.2))
    rw [← measureReal_biUnion_finset hdisj fun t₀ _ ↦ hmeas_t0 t₀]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  calc (constructedLaw p n).real
        (⋃ t₀ ∈ (Finset.univ : Finset (Fin p.r₁)),
          {ω | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1 ∧ ¬ phase2Good p n ω})
      ≤ ∑ t₀ ∈ (Finset.univ : Finset (Fin p.r₁)),
          (constructedLaw p n).real
            {ω | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1 ∧ ¬ phase2Good p n ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t₀ : Fin p.r₁, (constructedLaw p n).real {ω | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1} *
          (p.ε₁ / (Fintype.card S : ℝ)) := Finset.sum_le_sum fun t₀ _ ↦ hpiece t₀
    _ = (∑ t₀ : Fin p.r₁,
          (constructedLaw p n).real {ω | phase1Good p ω ∧ firstGoodIdx p ω = t₀.1}) *
          (p.ε₁ / (Fintype.card S : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (p.ε₁ / (Fintype.card S : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_disj (div_nonneg p.hε₁_pos.le (Nat.cast_nonneg _))
    _ ≤ p.ε₁ := by rw [one_mul]; exact div_le_self p.hε₁_pos.le hcard_ge1

/-- Single-block Phase 3 failure bound:
$P(\text{phase1Good} \land \text{phase2Good} \land \text{priorBlocksGood } j \land
\neg \text{blockGood } j) \le \varepsilon_1 / (l_{\max} + 1)$. -/
theorem prob_blockFail_le {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1)) :
    (constructedLaw p n).real {ω | phase1Good p ω ∧ phase2Good p n ω ∧ priorBlocksGood p n j ω ∧
      ¬ blockGood p n j ω} ≤ p.ε₁ / ((p.sub.lMax + 1 : ℕ) : ℝ) := by
  classical
  have hm_ge : 3 ≤ mIdx p n j := by
    have := r1_add_k1_add_two_le_mIdx p hn j; have := p.hr₁_ge1; omega
  have hm_lt : mIdx p n j < endIdx p n j := mIdx_lt_endIdx p hn j
  have hend_le : endIdx p n j ≤ n := endIdx_le_n p n j
  let m₀ : ℕ := mIdx p n j - 1
  let d : ℕ := endIdx p n j - 1 - mIdx p n j
  have hm₀1 : m₀ + 1 = mIdx p n j := by omega
  have htot : m₀ + 1 + d = endIdx p n j - 1 := by omega
  let P₀ : (Fin (m₀ + 1) → S) → Prop := fun u ↦ phase3ReadyHist p n j u
  let bad : (s : ℕ) → s ≤ d + 1 → (Fin (m₀ + s + 1) → S) → Prop := fun s _ u ↦
    ∃ (_ : 1 ≤ s), p.kStar ≤ s - 1 ∧
      p.ε₀ < l1Dist (empiricalMeasureOfFintype (blockSliceHist u (m₀ + 1) (s - 1) (by omega)))
        (fstProb (p.sub.blockBeta j))
  let π_aux : FeedbackPolicy S n := fun k u ↦
    if hk : m₀ ≤ k.1 ∧ k.1 < m₀ + 1 + d then
      if P₀ (prefixCast u hk.1) then
        kernelRowProb (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
          (u (Fin.last k.1))
      else constructedFeedbackPolicy p n k u
    else constructedFeedbackPolicy p n k u
  let E_path : (Fin (m₀ + (d + 1) + 1) → S) → Prop := fun w ↦
    P₀ (prefixCast w (Nat.le_add_right m₀ (d + 1))) ∧
      ∃ s : Fin (d + 2), bad s.1 (Nat.lt_succ_iff.mp s.2) (prefixCast w (by omega))
  have hset_eq : {ω : ℕ → S | phase1Good p ω ∧ phase2Good p n ω ∧ priorBlocksGood p n j ω ∧
        ¬ blockGood p n j ω} =
      {ω : ℕ → S | E_path (fun i : Fin (m₀ + (d + 1) + 1) ↦ ω i.1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, E_path, P₀, bad, blockGood, blockTriggeredUpTo, not_not]
    have hP0_iff := phase3ReadyHist_entry_iff p hn j ω
    constructor
    · rintro ⟨h1, h2, hpr, r, hr1, hr2, hdist⟩
      change r ≤ d at hr2
      refine ⟨hP0_iff.mpr ⟨h1, h2, hpr⟩, ⟨r + 1, by omega⟩, Nat.succ_pos r, by simpa using hr1, ?_⟩
      have hslice : empiricalMeasureOfFintype (blockSliceHist
          (prefixCast (fun i : Fin (m₀ + (d + 1) + 1) ↦ ω i.1)
            (by omega : m₀ + (r + 1) ≤ m₀ + (d + 1))) (m₀ + 1) r (by omega)) =
          empiricalMeasure (fun i ↦ ω (mIdx p n j + i)) r := by
        rw [empiricalMeasure_eq_empiricalMeasureOfFintype (S := S)]
        congr 1; ext i; simp [blockSliceHist, hm₀1]
      simpa using hslice ▸ hdist
    · rintro ⟨hP0, s, hs1, hs2, hdist⟩
      obtain ⟨h1, h2, hpr⟩ := hP0_iff.mp hP0
      refine ⟨h1, h2, hpr, s.1 - 1, hs2, by omega, ?_⟩
      have hslice : empiricalMeasureOfFintype (blockSliceHist
          (prefixCast (fun i : Fin (m₀ + (d + 1) + 1) ↦ ω i.1)
            (by omega : m₀ + s.1 ≤ m₀ + (d + 1))) (m₀ + 1) (s.1 - 1) (by omega)) =
          empiricalMeasure (fun i ↦ ω (mIdx p n j + i)) (s.1 - 1) := by
        rw [empiricalMeasure_eq_empiricalMeasureOfFintype (S := S)]
        congr 1; ext i; simp [blockSliceHist, hm₀1]
      rwa [hslice] at hdist
  rw [hset_eq, constructedLaw,
    measureReal_prefixEvent_eq_sum (map_prefix_feedbackCanonicalLaw G hG x₀ _ _) E_path]
  have hagree : ∀ (s : ℕ) (hs : s ≤ d + 1) (u : Fin (m₀ + s + 1) → S),
      P₀ (prefixCast u (Nat.le_add_right m₀ s)) →
      (∀ (s' : ℕ) (hs' : s' < s), ¬ bad s' (hs'.le.trans hs) (prefixCast u (by omega))) →
      ∀ (k : ℕ) (hk : k < m₀ + s),
        feedbackStepProb G hG (constructedFeedbackPolicy p n) k (prefixCast u hk.le) =
          feedbackStepProb G hG π_aux k (prefixCast u hk.le) := by
    intro s hs u hP₀ hnobad k hk
    have hkn : k < n := by omega
    by_cases hkm : m₀ ≤ k ∧ k < m₀ + 1 + d
    · have hP₀' : P₀ (prefixCast (prefixCast u hk.le) hkm.1) := hP₀
      have hrhs : feedbackStepProb G hG π_aux k (prefixCast u hk.le) =
          kernelRowProb (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
            (prefixCast u hk.le (Fin.last k)) := by
        rw [feedbackStepProb_of_lt _ _ _ hkn]; dsimp only [π_aux]
        simp only [hkm.1, hkm.2, and_self, ↓reduceDIte, hP₀', ↓reduceIte]
      let ωu : ℕ → S := fun i ↦ if hi : i ≤ m₀ + s then u ⟨i, by omega⟩ else x₀
      have hu_eq : ∀ {l : ℕ} (hl : l ≤ m₀ + s),
          prefixCast u hl = fun i : Fin (l + 1) ↦ ωu i.1 := fun hl ↦ by
        ext i; simp [ωu, show i.1 ≤ m₀ + s by omega]
      have hbase : phase1Good p ωu ∧ phase2Good p n ωu ∧ priorBlocksGood p n j ωu :=
        (phase3ReadyHist_entry_iff p hn j ωu).mp (by
          simpa [hu_eq (Nat.le_add_right m₀ s)] using hP₀)
      have hready : phase3ReadyHist p n j (prefixCast u hk.le) := by
        rw [hu_eq hk.le]
        rcases eq_or_lt_of_le hkm.1 with rfl | hgt
        · exact (phase3ReadyHist_entry_iff p hn j ωu).mpr hbase
        · rw [phase3ReadyHist_iff_goodUpTo p hn (by omega)]
          refine ⟨hbase.1, hbase.2.1, hbase.2.2, ?_⟩
          rintro ⟨r, hr1, hr2, hdist⟩
          exact hnobad (r + 1) (by omega) ⟨Nat.succ_pos r, by simpa using hr1, by
            have hslice : empiricalMeasureOfFintype (blockSliceHist
                (prefixCast u (by omega : m₀ + (r + 1) ≤ m₀ + s)) (m₀ + 1) r (by omega)) =
                empiricalMeasure (fun i ↦ ωu (mIdx p n j + i)) r := by
              rw [empiricalMeasure_eq_empiricalMeasureOfFintype (S := S)]
              congr 1; ext i; simp [blockSliceHist, ωu, hm₀1,
                show mIdx p n j + i.1 ≤ m₀ + s by omega]
            simpa using hslice ▸ hdist⟩
      rw [hrhs, constructedFeedbackPolicy_block p j (by omega) (by omega) _ hready]
    · rw [feedbackStepProb_of_lt _ _ _ hkn, feedbackStepProb_of_lt _ _ _ hkn]
      dsimp only [π_aux]; simp only [hkm, ↓reduceDIte]
  rw [sum_feedbackPrefixPMF_eq_of_agree_before_hit G hG x₀
    (constructedFeedbackPolicy p n) π_aux P₀ bad hagree]
  let f_blk : (Fin (d + 1) → S) → ℝ≥0∞ := fun v ↦
    if ∃ (r : ℕ) (_ : p.kStar ≤ r) (hr : r ≤ d),
        p.ε₀ < l1Dist (empiricalMeasureOfFintype (prefixCast v hr)) (fstProb (p.sub.blockBeta j))
    then 1 else 0
  have hle_blk : (∑ w : Fin (m₀ + (d + 1) + 1) → S,
        if E_path w then feedbackPrefixPMF G hG x₀ π_aux (m₀ + (d + 1)) w else 0) =
      ∑ w : Fin (m₀ + 1 + d + 1) → S,
        if P₀ (prefixCast w (Nat.le_trans (Nat.le_succ m₀) (Nat.le_add_right (m₀ + 1) d))) then
          feedbackPrefixPMF G hG x₀ π_aux (m₀ + 1 + d) w *
            f_blk (tailCast (m₀ := m₀ + 1) (d := d) w) else 0 := by
    let e : (Fin (m₀ + 1 + d + 1) → S) ≃ (Fin (m₀ + (d + 1) + 1) → S) :=
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl S)
    rw [← e.sum_comp]
    have hpmf_cast : ∀ {a b : ℕ} (hab : a = b) (w : Fin (a + 1) → S),
        feedbackPrefixPMF G hG x₀ π_aux b (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl S) w)
          = feedbackPrefixPMF G hG x₀ π_aux a w := by rintro a _ rfl w; rfl
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hpmf_eq : feedbackPrefixPMF G hG x₀ π_aux (m₀ + (d + 1)) (e w) =
        feedbackPrefixPMF G hG x₀ π_aux (m₀ + 1 + d) w := hpmf_cast (by omega) w
    by_cases hP : P₀ (prefixCast w (Nat.le_trans (Nat.le_succ m₀) (Nat.le_add_right (m₀ + 1) d)))
    · have hP' : P₀ (prefixCast (e w) (Nat.le_add_right m₀ (d + 1))) := hP
      have hiff : (∃ s : Fin (d + 2), bad s.1 (Nat.lt_succ_iff.mp s.2)
            (prefixCast (e w) (by omega))) ↔
          (∃ (r : ℕ) (_ : p.kStar ≤ r) (hr : r ≤ d),
            p.ε₀ < l1Dist (empiricalMeasureOfFintype
              (prefixCast (tailCast (m₀ := m₀ + 1) (d := d) w) hr))
              (fstProb (p.sub.blockBeta j))) := by
        constructor
        · rintro ⟨s, hs1, hs2, hdist⟩
          refine ⟨s.1 - 1, hs2, by omega, ?_⟩
          have hslice : blockSliceHist (prefixCast (e w) (by omega : m₀ + s.1 ≤ m₀ + (d + 1)))
              (m₀ + 1) (s.1 - 1) (by omega) =
              prefixCast (tailCast (m₀ := m₀ + 1) (d := d) w) (by omega : s.1 - 1 ≤ d) := by
            ext i; rfl
          rwa [hslice] at hdist
        · rintro ⟨r, hr1, hr2, hdist⟩
          refine ⟨⟨r + 1, by omega⟩, Nat.succ_pos r, by simpa using hr1, ?_⟩
          have hslice : blockSliceHist (prefixCast (e w) (by omega : m₀ + (r + 1) ≤ m₀ + (d + 1)))
              (m₀ + 1) r (by omega) =
              prefixCast (tailCast (m₀ := m₀ + 1) (d := d) w) hr2 := by
            ext i; rfl
          simpa [hslice] using hdist
      simp only [E_path, hP', true_and, hP, ↓reduceIte, f_blk, hpmf_eq, hiff]
      split_ifs <;> simp
    · have hP' : ¬ P₀ (prefixCast (e w) (Nat.le_add_right m₀ (d + 1))) := hP
      simp [E_path, hP', hP]
  rw [hle_blk]
  have hmarkov := sum_feedbackPrefixPMF_entry_markov G hG x₀ π_aux m₀ d P₀
    (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
    (fun k hk₁ hk₂ u hP ↦ by
      have hkn : k < n := by omega
      rw [feedbackStepProb_of_lt _ _ _ hkn]
      dsimp only [π_aux]; simp only [hk₁, hk₂, and_self, ↓reduceDIte, hP, ↓reduceIte]) f_blk
  rw [hmarkov]
  have hinner : ∀ z : S,
      (∑ v : Fin (d + 1) → S,
        markovPrefixPMF (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) z d v *
          f_blk v) ≤
        ENNReal.ofReal (p.ε₁ / ((p.sub.lMax + 1 : ℕ) : ℝ)) := fun z ↦ by
    let Ev : (Fin (d + 1) → S) → Prop := fun v ↦
      ∃ (r : ℕ) (_ : p.kStar ≤ r) (hr : r ≤ d),
        p.ε₀ < l1Dist (empiricalMeasureOfFintype (prefixCast v hr)) (fstProb (p.sub.blockBeta j))
    have hsum_ev : (∑ v : Fin (d + 1) → S,
          markovPrefixPMF (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) z d v *
            f_blk v) =
        ∑ v : Fin (d + 1) → S, if Ev v then
          markovPrefixPMF (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) z d v
        else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by simp [f_blk, Ev]
    rw [hsum_ev]
    have hfin : (∑ v : Fin (d + 1) → S, if Ev v then
          markovPrefixPMF (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) z d v
        else 0) ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (sum_markovPrefixPMF_ite_le_one _ _ _ _ _) ENNReal.one_lt_top)
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← measureReal_prefixEvent_eq_sum (markovPrefixPMF_toMeasure_eq_map_markovChainLaw
      (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) z d).symm Ev]
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
    refine (measureReal_mono ?_).trans ((p.hkStar_tail j z).trans
      (div_le_self (div_nonneg p.hε₁_pos.le (Nat.cast_nonneg _)) hcard_ge1))
    rintro ω ⟨r, hr1, hr2, hdist⟩
    refine ⟨r, hr1, ?_⟩
    have hemp : empiricalMeasureOfFintype (prefixCast (fun i : Fin (d + 1) ↦ ω i.1) hr2) =
        empiricalMeasure ω r :=
      (empiricalMeasure_eq_empiricalMeasureOfFintype (S := S) ω r).symm
    rw [hemp] at hdist; exact hdist.le
  have houter : (∑ u : Fin (m₀ + 1) → S, if P₀ u then feedbackPrefixPMF G hG x₀ π_aux m₀ u *
        ∑ z : S, ENNReal.ofReal (p.sub.blockTrans j (u (Fin.last m₀)) z) *
          ∑ v : Fin (d + 1) → S,
            markovPrefixPMF (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) z d v *
              f_blk v else 0) ≤
      ENNReal.ofReal (p.ε₁ / ((p.sub.lMax + 1 : ℕ) : ℝ)) := by
    calc _ ≤ ∑ u : Fin (m₀ + 1) → S, feedbackPrefixPMF G hG x₀ π_aux m₀ u *
            ENNReal.ofReal (p.ε₁ / ((p.sub.lMax + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          by_cases hP : P₀ u
          · simp only [hP, ↓reduceIte]
            refine mul_le_mul_right ?_ _
            calc ∑ z : S, ENNReal.ofReal (p.sub.blockTrans j (u (Fin.last m₀)) z) *
                    ∑ v : Fin (d + 1) → S,
                      markovPrefixPMF (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
                        z d v * f_blk v
                ≤ ∑ z : S, ENNReal.ofReal (p.sub.blockTrans j (u (Fin.last m₀)) z) *
                    ENNReal.ofReal (p.ε₁ / ((p.sub.lMax + 1 : ℕ) : ℝ)) :=
                  Finset.sum_le_sum fun z _ ↦ mul_le_mul_right (hinner z) _
              _ = (∑ z : S, ENNReal.ofReal (p.sub.blockTrans j (u (Fin.last m₀)) z)) *
                    ENNReal.ofReal (p.ε₁ / ((p.sub.lMax + 1 : ℕ) : ℝ)) :=
                  (Finset.sum_mul _ _ _).symm
              _ = ENNReal.ofReal (p.ε₁ / ((p.sub.lMax + 1 : ℕ) : ℝ)) := by
                  rw [← ENNReal.ofReal_sum_of_nonneg
                    (fun z _ ↦ (p.sub.isStochasticMatrix_blockTrans j).nonneg _ z),
                    (p.sub.isStochasticMatrix_blockTrans j).row_sum, ENNReal.ofReal_one, one_mul]
          · simp [hP]
      _ = (∑ u : Fin (m₀ + 1) → S, feedbackPrefixPMF G hG x₀ π_aux m₀ u) *
            ENNReal.ofReal (p.ε₁ / ((p.sub.lMax + 1 : ℕ) : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (p.ε₁ / ((p.sub.lMax + 1 : ℕ) : ℝ)) := by
          rw [sum_feedbackPrefixPMF_eq_one, one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top houter).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg p.hε₁_pos.le (Nat.cast_nonneg _)))

/-- Phase 3 total failure probability bound:
$P(\text{phase1Good} \land \text{phase2Good} \land \neg \forall j, \text{blockGood } j) \le
\varepsilon_1$. -/
theorem prob_phase3Bad_le {n : ℕ} (hn : p.n₁ ≤ n) :
    (constructedLaw p n).real {ω | phase1Good p ω ∧ phase2Good p n ω ∧
      ¬ ∀ j : Fin (p.sub.lMax + 1), blockGood p n j ω} ≤ p.ε₁ := by
  classical
  have hsub : {ω : ℕ → S | phase1Good p ω ∧ phase2Good p n ω ∧
        ¬ ∀ j : Fin (p.sub.lMax + 1), blockGood p n j ω} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin (p.sub.lMax + 1))),
        {ω | phase1Good p ω ∧ phase2Good p n ω ∧ priorBlocksGood p n j ω ∧
          ¬ blockGood p n j ω} := by
    rintro ω ⟨h1, h2, hnot⟩
    push Not at hnot
    have hex : ∃ m : ℕ, ∃ hm : m < p.sub.lMax + 1, ¬ blockGood p n ⟨m, hm⟩ ω := by
      obtain ⟨j, hj⟩ := hnot; exact ⟨j.1, j.2, hj⟩
    let j₀ : ℕ := Nat.find hex
    obtain ⟨hj₀_lt, hj₀_bad⟩ := Nat.find_spec hex
    refine Set.mem_iUnion₂.mpr ⟨⟨j₀, hj₀_lt⟩, Finset.mem_univ _, h1, h2, ?_, hj₀_bad⟩
    intro i hi; by_contra hibad; exact Nat.find_min hex hi ⟨i.2, hibad⟩
  calc (constructedLaw p n).real _
      ≤ (constructedLaw p n).real (⋃ j ∈ (Finset.univ : Finset (Fin (p.sub.lMax + 1))),
          {ω | phase1Good p ω ∧ phase2Good p n ω ∧ priorBlocksGood p n j ω ∧
            ¬ blockGood p n j ω}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin (p.sub.lMax + 1))),
          (constructedLaw p n).real {ω | phase1Good p ω ∧ phase2Good p n ω ∧
            priorBlocksGood p n j ω ∧ ¬ blockGood p n j ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j : Fin (p.sub.lMax + 1), p.ε₁ / ((p.sub.lMax + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ prob_blockFail_le p hn j
    _ = p.ε₁ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]

/-- Total failure probability bound: $P(\neg \text{goodEvent}) \le 3 \varepsilon_1$. -/
theorem prob_not_goodEvent_le {n : ℕ} (hn : p.n₁ ≤ n) :
    (constructedLaw p n).real {ω | ¬ goodEvent p n ω} ≤ 3 * p.ε₁ := by
  have hsub : {ω : ℕ → S | ¬ goodEvent p n ω} ⊆
      ({ω | ¬ phase1Good p ω} ∪ {ω | phase1Good p ω ∧ ¬ phase2Good p n ω}) ∪
        {ω | phase1Good p ω ∧ phase2Good p n ω ∧
          ¬ ∀ j : Fin (p.sub.lMax + 1), blockGood p n j ω} := by
    intro ω hnot
    by_cases h1 : phase1Good p ω
    · by_cases h2 : phase2Good p n ω
      · exact Or.inr ⟨h1, h2, fun hall ↦ hnot ⟨h1, h2, hall⟩⟩
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inl (Or.inl h1)
  have h1 := measureReal_mono (μ := constructedLaw p n) hsub
  have h2 := measureReal_union_le (μ := constructedLaw p n)
    ({ω | ¬ phase1Good p ω} ∪ {ω | phase1Good p ω ∧ ¬ phase2Good p n ω})
    {ω | phase1Good p ω ∧ phase2Good p n ω ∧ ¬ ∀ j : Fin (p.sub.lMax + 1), blockGood p n j ω}
  have h3 := measureReal_union_le (μ := constructedLaw p n)
    {ω | ¬ phase1Good p ω} {ω | phase1Good p ω ∧ ¬ phase2Good p n ω}
  linarith [prob_not_phase1Good_le p hn, prob_phase2Bad_le p hn, prob_phase3Bad_le p hn]

end ProbabilityBounds

/-! ### 5. Empirical Positivity and Sliding-Window Ergodic Expectation Estimates -/

section PositivityAndWindow

variable (p : ControlledConstructionParams G hG A x₀ F ε L_F hLF hFLip)

/-- Phase 2 initial warmup positivity: for `firstGoodIdx ω ≤ k ≤ firstGoodIdx ω + k₁`,
`minProbMass (empiricalMeasure ω k) ≥ aStar / (k₁ + 2)`. -/
theorem minProbMass_empiricalMeasure_ge_aStar_div {ω : ℕ → S} (h1 : phase1Good p ω) {k : ℕ}
    (hk₁ : firstGoodIdx p ω ≤ k) (hk₂ : k ≤ firstGoodIdx p ω + p.k₁) :
    p.aStar / ((p.k₁ : ℝ) + 2) ≤ minProbMass (empiricalMeasure ω k) := by
  rw [minProbMass_def, Finset.le_inf'_iff]
  intro x _
  have ha : p.aStar ≤ probMass (empiricalMeasure ω (firstGoodIdx p ω)) x :=
    (aStar_lt_minProbMass_firstGoodIdx p h1).le.trans (minProbMass_le _ x)
  have hrat : (1 : ℝ) / ((p.k₁ : ℝ) + 2) ≤ ((firstGoodIdx p ω : ℝ) + 1) / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : (k : ℝ) ≤ (firstGoodIdx p ω : ℝ) + (p.k₁ : ℝ) := by exact_mod_cast hk₂
    have ht0 : (0 : ℝ) ≤ (firstGoodIdx p ω : ℝ) := Nat.cast_nonneg _
    have hk10 : (0 : ℝ) ≤ (p.k₁ : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc p.aStar / ((p.k₁ : ℝ) + 2) = (1 / ((p.k₁ : ℝ) + 2)) * p.aStar := by ring
    _ ≤ (((firstGoodIdx p ω : ℝ) + 1) / ((k : ℝ) + 1)) *
          probMass (empiricalMeasure ω (firstGoodIdx p ω)) x :=
        mul_le_mul hrat ha p.haStar_pos.le (by positivity)
    _ ≤ probMass (empiricalMeasure ω k) x := probMass_empiricalMeasure_ge_ratio ω hk₁ x

/-- Phase 2 body positivity: for `firstGoodIdx ω + k₁ ≤ k` before `tau0`,
`minProbMass (empiricalMeasure ω k) ≥ δ / 8`. -/
theorem minProbMass_empiricalMeasure_ge_delta_div_eight_phase2 {ω : ℕ → S} {k : ℕ}
    (hk₁ : firstGoodIdx p ω + p.k₁ ≤ k)
    (hnot : ¬ tau0TriggeredUpTo p (firstGoodIdx p ω) k ω) :
    p.pc.δ / 8 ≤ minProbMass (empiricalMeasure ω k) := by
  have hdist : l1Dist (empiricalMeasure ω k) p.pc.q ≤ 2 * p.ε₀ :=
    not_lt.mp fun hgt ↦ hnot ⟨k, hk₁, le_rfl, hgt⟩
  have hε₀_δ : p.ε₀ < p.pc.δ / 16 :=
    p.hε₀_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [minProbMass_def, Finset.le_inf'_iff]
  intro x _
  have hq_low : p.pc.δ / 4 ≤ probMass p.pc.q x := by
    simpa [p.pc.hM3_zero] using p.pc.hM3_low 0 x
  have habs : |probMass (empiricalMeasure ω k) x - probMass p.pc.q x| ≤
      l1Dist (empiricalMeasure ω k) p.pc.q := by
    rw [l1Dist_eq_sum]
    exact Finset.single_le_sum
      (f := fun y ↦ |probMass (empiricalMeasure ω k) y - probMass p.pc.q y|)
      (fun y _ ↦ abs_nonneg _) (Finset.mem_univ x)
  linarith [(abs_le.mp (habs.trans hdist)).1]

/-- Convex-combination positivity step inside block `j`: if `minProbMass (emp (mIdx j - 1)) ≥ δ / 8`
and block `j` has not triggered up to `r ≥ kStar`, then `minProbMass (emp (mIdx j + r)) ≥ δ / 8`. -/
private theorem minProbMass_empiricalMeasure_block_step {n : ℕ} (hn : p.n₁ ≤ n)
    (j : Fin (p.sub.lMax + 1)) {ω : ℕ → S}
    (hprev : p.pc.δ / 8 ≤ minProbMass (empiricalMeasure ω (mIdx p n j - 1)))
    {r : ℕ} (hr : p.kStar ≤ r) (hnot : ¬ blockTriggeredUpTo p n j r ω) :
    p.pc.δ / 8 ≤ minProbMass (empiricalMeasure ω (mIdx p n j + r)) := by
  have hm_pos : 1 ≤ mIdx p n j := by have := r1_add_k1_add_two_le_mIdx p hn j; omega
  have hdist : l1Dist (empiricalMeasure (fun i ↦ ω (mIdx p n j + i)) r)
      (fstProb (p.sub.blockBeta j)) ≤ p.ε₀ :=
    not_lt.mp fun hgt ↦ hnot ⟨r, hr, le_rfl, hgt⟩
  have hε₀_δ : p.ε₀ < p.pc.δ / 16 :=
    p.hε₀_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [minProbMass_def, Finset.le_inf'_iff]; intro x _
  have h1 : p.pc.δ / 8 ≤ probMass (empiricalMeasure ω (mIdx p n j - 1)) x :=
    hprev.trans (minProbMass_le _ x)
  have h2 : p.pc.δ / 8 ≤ probMass (empiricalMeasure (fun i ↦ ω (mIdx p n j + i)) r) x := by
    have hβ := p.sub.delta_le_probMass_fstProb_blockBeta j x
    have habs : |probMass (empiricalMeasure (fun i ↦ ω (mIdx p n j + i)) r) x -
        probMass (fstProb (p.sub.blockBeta j)) x| ≤
        l1Dist (empiricalMeasure (fun i ↦ ω (mIdx p n j + i)) r) (fstProb (p.sub.blockBeta j)) := by
      rw [l1Dist_eq_sum]
      exact Finset.single_le_sum
        (f := fun y ↦ |probMass (empiricalMeasure (fun i ↦ ω (mIdx p n j + i)) r) y -
          probMass (fstProb (p.sub.blockBeta j)) y|)
        (fun y _ ↦ abs_nonneg _) (Finset.mem_univ x)
    linarith [(abs_le.mp (habs.trans hdist)).1, p.pc.hδ_pos]
  rw [probMass_empiricalMeasure]
  have hsplit : ∑ i ∈ Finset.range (mIdx p n j + r + 1), ({x} : Set S).indicator (1 : S → ℝ) (ω i) =
      (∑ i ∈ Finset.range (mIdx p n j - 1 + 1), ({x} : Set S).indicator (1 : S → ℝ) (ω i)) +
      ∑ i ∈ Finset.range (r + 1), ({x} : Set S).indicator (1 : S → ℝ) (ω (mIdx p n j + i)) := by
    have hEq : mIdx p n j + r + 1 = mIdx p n j + (r + 1) := by omega
    have hEq2 : mIdx p n j - 1 + 1 = mIdx p n j := by omega
    rw [hEq, Finset.sum_range_add, hEq2]
  rw [hsplit]
  have h1' : (mIdx p n j : ℝ) * (p.pc.δ / 8) ≤
      ∑ i ∈ Finset.range (mIdx p n j - 1 + 1), ({x} : Set S).indicator (1 : S → ℝ) (ω i) := by
    rw [probMass_empiricalMeasure] at h1
    have hm1 : (mIdx p n j - 1 + 1 : ℕ) = mIdx p n j := by omega
    rw [hm1] at h1
    have hmR : (0 : ℝ) < (mIdx p n j : ℝ) := Nat.cast_pos.mpr hm_pos
    have hmul := mul_le_mul_of_nonneg_left h1 hmR.le
    rw [← mul_assoc, mul_inv_cancel₀ hmR.ne', one_mul] at hmul
    exact hmul.trans_eq (by rw [hm1])
  have h2' : ((r + 1 : ℕ) : ℝ) * (p.pc.δ / 8) ≤
      ∑ i ∈ Finset.range (r + 1), ({x} : Set S).indicator (1 : S → ℝ) (ω (mIdx p n j + i)) := by
    rw [probMass_empiricalMeasure] at h2
    have hrR : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hmul := mul_le_mul_of_nonneg_left h2 hrR.le
    rwa [← mul_assoc, mul_inv_cancel₀ hrR.ne', one_mul] at hmul
  rw [← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]
  have hcast : ((mIdx p n j + r + 1 : ℕ) : ℝ) = (mIdx p n j : ℝ) + ((r + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast]; linarith

/-- Block-entry empirical positivity: under `phase1Good ∧ phase2Good ∧ priorBlocksGood j`,
`minProbMass (empiricalMeasure ω (mIdx j - 1)) ≥ δ / 8`. -/
theorem minProbMass_empiricalMeasure_ge_delta_div_eight_blockEntry {n : ℕ} (hn : p.n₁ ≤ n)
    (j : Fin (p.sub.lMax + 1)) {ω : ℕ → S}
    (h1 : phase1Good p ω) (h2 : phase2Good p n ω) (hpr : priorBlocksGood p n j ω) :
    p.pc.δ / 8 ≤ minProbMass (empiricalMeasure ω (mIdx p n j - 1)) := by
  induction hj : j.1 generalizing j with
  | zero =>
    have hj0 : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj; subst hj0
    have hm0 := r1_add_k1_add_two_le_mIdx p hn ⟨0, Nat.succ_pos _⟩
    have ht0 := firstGoodIdx_lt_r1 p h1
    exact minProbMass_empiricalMeasure_ge_delta_div_eight_phase2 p (by omega) h2
  | succ i ih =>
    have hj_lt : j.1 < p.sub.lMax + 1 := j.2
    let jPrev : Fin (p.sub.lMax + 1) := ⟨i, by omega⟩
    have hprev_entry := ih jPrev (fun l hl ↦ hpr l (by
      have : l.1 < i := hl; omega)) rfl
    have hbg : blockGood p n jPrev ω := hpr jPrev (by change i < j.1; omega)
    have hr : p.kStar ≤ endIdx p n jPrev - 1 - mIdx p n jPrev := by
      have := mIdx_add_kStar_le_endIdx_pred p hn jPrev; omega
    have hstep := minProbMass_empiricalMeasure_block_step p hn jPrev hprev_entry hr hbg
    have hend : mIdx p n jPrev + (endIdx p n jPrev - 1 - mIdx p n jPrev) = mIdx p n j - 1 := by
      have hlt := mIdx_lt_endIdx p hn jPrev
      have heq := endIdx_eq_mIdx_succ p n jPrev (by change i < p.sub.lMax; omega)
      have hjPrev : jPrev.1 = i := rfl
      have hj_eq : (⟨jPrev.1 + 1, by omega⟩ : Fin (p.sub.lMax + 1)) = j := Fin.ext hj.symm
      rw [heq, hj_eq] at hlt ⊢; omega
    rwa [hend] at hstep

/-- Main empirical positivity bound (`main.tex:2367`): for `mIdx j + kStar ≤ k` under
`goodUpTo p n j k ω`, `minProbMass (empiricalMeasure ω k) ≥ δ / 8`. -/
theorem minProbMass_empiricalMeasure_ge_delta_div_eight {n : ℕ} (hn : p.n₁ ≤ n)
    (j : Fin (p.sub.lMax + 1)) {k : ℕ} (hk₁ : mIdx p n j + p.kStar ≤ k) {ω : ℕ → S}
    (hgood : goodUpTo p n j k ω) :
    p.pc.δ / 8 ≤ minProbMass (empiricalMeasure ω k) := by
  have hentry := minProbMass_empiricalMeasure_ge_delta_div_eight_blockEntry p hn j
    hgood.1 hgood.2.1 hgood.2.2.1
  have hstep := minProbMass_empiricalMeasure_block_step p hn j hentry (r := k - mIdx p n j)
    (by omega) hgood.2.2.2
  have hk_eq : mIdx p n j + (k - mIdx p n j) = k := by omega
  rwa [hk_eq] at hstep

/-- Block warmup positivity (`main.tex:2350`): for `mIdx j ≤ k ≤ mIdx j + kStar`,
`minProbMass (empiricalMeasure ω k) ≥ δ / (8 * (kStar + 2))` and `≥ δ / 16`. -/
theorem minProbMass_empiricalMeasure_ge_delta_div_eight_kStar_warmup {n : ℕ} (hn : p.n₁ ≤ n)
    (j : Fin (p.sub.lMax + 1)) {k : ℕ} (hk₁ : mIdx p n j ≤ k) (hk₂ : k ≤ mIdx p n j + p.kStar)
    {ω : ℕ → S} (h1 : phase1Good p ω) (h2 : phase2Good p n ω) (hpr : priorBlocksGood p n j ω) :
    p.pc.δ / (8 * ((p.kStar : ℝ) + 2)) ≤ minProbMass (empiricalMeasure ω k) ∧
      p.pc.δ / 16 ≤ minProbMass (empiricalMeasure ω k) := by
  have hentry := minProbMass_empiricalMeasure_ge_delta_div_eight_blockEntry p hn j h1 h2 hpr
  have hm_ge1 : 1 ≤ mIdx p n j := by have := r1_add_k1_add_two_le_mIdx p hn j; omega
  have h16 : p.pc.δ / 16 ≤ minProbMass (empiricalMeasure ω k) := by
    rw [minProbMass_def, Finset.le_inf'_iff]; intro x _
    have hm_x := hentry.trans (minProbMass_le _ x)
    have hrat : (1 / 2 : ℝ) ≤ (((mIdx p n j - 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) := by
      have hm_eq : ((mIdx p n j - 1 : ℕ) : ℝ) + 1 = (mIdx p n j : ℝ) := by
        exact_mod_cast (by omega : mIdx p n j - 1 + 1 = mIdx p n j)
      rw [hm_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hk_m0 := p.hn₁_kStar_m0 n hn
      have hm0_le : (stepIndex (harmonicTime n - p.pc.T) : ℝ) ≤ (mIdx p n j : ℝ) := by
        exact_mod_cast (mIdx_zero_eq p n ▸ mIdx_mono p n (Fin.zero_le j))
      have hε₀_lt1 : p.ε₀ < 1 := by
        have h1' := p.hε₀_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        linarith [p.pc.hδ_le]
      have hkS_le : (p.kStar : ℝ) ≤ max (p.kStar : ℝ) (max p.sub.cSub 1) := le_max_left _ _
      have h1_le : (1 : ℝ) ≤ max (p.kStar : ℝ) (max p.sub.cSub 1) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hkm : (k : ℝ) ≤ (mIdx p n j : ℝ) + (p.kStar : ℝ) := by exact_mod_cast hk₂
      nlinarith
    calc p.pc.δ / 16 = (1 / 2) * (p.pc.δ / 8) := by ring
      _ ≤ (((mIdx p n j - 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) *
            probMass (empiricalMeasure ω (mIdx p n j - 1)) x :=
          mul_le_mul hrat hm_x (div_nonneg p.pc.hδ_pos.le (by positivity)) (by positivity)
      _ ≤ probMass (empiricalMeasure ω k) x := probMass_empiricalMeasure_ge_ratio ω (by omega) x
  refine ⟨?_, h16⟩
  have hkS : (1 : ℝ) ≤ (p.kStar : ℝ) := by exact_mod_cast p.hkStar_ge1
  exact (div_le_div_of_nonneg_left p.pc.hδ_pos.le (by positivity) (by linarith)).trans h16

/-- Trigger-step positivity (`main.tex:2372`): at the first trigger step `k ≥ mIdx j + kStar`
(where block `j` had not triggered at `k - 1`), `minProbMass (empiricalMeasure ω k) ≥ δ / 16`. -/
theorem minProbMass_empiricalMeasure_ge_delta_div_sixteen_trigger {n : ℕ} (hn : p.n₁ ≤ n)
    (j : Fin (p.sub.lMax + 1)) {k : ℕ} (hk₁ : mIdx p n j + p.kStar ≤ k)
    {ω : ℕ → S} (h1 : phase1Good p ω) (h2 : phase2Good p n ω) (hpr : priorBlocksGood p n j ω)
    (hprev_not : ¬ blockTriggeredUpTo p n j (k - 1 - mIdx p n j) ω) :
    p.pc.δ / 16 ≤ minProbMass (empiricalMeasure ω k) := by
  rcases eq_or_lt_of_le hk₁ with rfl | hgt
  · exact (minProbMass_empiricalMeasure_ge_delta_div_eight_kStar_warmup p hn j
      (Nat.le_add_right _ _) le_rfl h1 h2 hpr).2
  · have hprev := minProbMass_empiricalMeasure_ge_delta_div_eight p hn j (k := k - 1)
      (by omega) ⟨h1, h2, hpr, hprev_not⟩
    rw [minProbMass_def, Finset.le_inf'_iff]; intro x _
    have hx := hprev.trans (minProbMass_le _ x)
    have hrat : (1 / 2 : ℝ) ≤ (((k - 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) := by
      have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        exact_mod_cast (by omega : k - 1 + 1 = k)
      rw [hk_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      linarith
    calc p.pc.δ / 16 = (1 / 2) * (p.pc.δ / 8) := by ring
      _ ≤ (((k - 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) * probMass (empiricalMeasure ω (k - 1)) x :=
          mul_le_mul hrat hx (div_nonneg p.pc.hδ_pos.le (by positivity)) (by positivity)
      _ ≤ probMass (empiricalMeasure ω k) x := probMass_empiricalMeasure_ge_ratio ω (by omega) x

/-- Sliding-window ergodic expectation bound (`\eqref{eq:236nb}`, `main.tex:1738-1741`): for every
block `j` and `r ∈ [mIdx j + kStar, endIdx j - 1]`, the expected L1 deviation of the
`kStar`-window empirical measure ending at `r` over `goodUpTo p n j r` is at most `ε₀`. -/
theorem expected_window_l1Dist_le {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1)) {r : ℕ}
    (hr₁ : mIdx p n j + p.kStar ≤ r) (hr₂ : r ≤ endIdx p n j - 1) :
    ∫ ω in {ω | goodUpTo p n j r ω},
      l1Dist (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar)
        (fstProb (p.sub.blockBeta j)) ∂constructedLaw p n ≤ p.ε₀ := by
  classical
  let m₀ : ℕ := r - p.kStar
  have hm₀_add : m₀ + p.kStar = r := by omega
  have hr_lt_end : r < endIdx p n j := by have := mIdx_lt_endIdx p hn j; omega
  have hend_le : endIdx p n j ≤ n := endIdx_le_n p n j
  let P₀ : (Fin (m₀ + 1) → S) → Prop := fun u ↦ phase3ReadyHist p n j u
  let E_r : (Fin (m₀ + p.kStar + 1) → S) → Prop := fun w ↦ phase3ReadyHist p n j w
  let π_aux : FeedbackPolicy S n := fun k u ↦
    if hk : m₀ ≤ k.1 ∧ k.1 < m₀ + p.kStar then
      if P₀ (prefixCast u hk.1) then
        kernelRowProb (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
          (u (Fin.last k.1))
      else constructedFeedbackPolicy p n k u
    else constructedFeedbackPolicy p n k u
  let g : (Fin (p.kStar + 1) → S) → ℝ := fun v ↦
    l1Dist (empiricalMeasureOfFintype v) (fstProb (p.sub.blockBeta j))
  have hg_nn : ∀ v, 0 ≤ g v := fun _ ↦ l1Dist_nonneg _ _
  let πr : (ℕ → S) → (Fin (m₀ + p.kStar + 1) → S) := fun ω i ↦ ω i.1
  have hπr_meas : Measurable πr := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hset_eq : {ω : ℕ → S | goodUpTo p n j r ω} = πr ⁻¹' {w | E_r w} := by
    ext ω
    change goodUpTo p n j r ω ↔
      phase3ReadyHist p n j (fun i : Fin (m₀ + p.kStar + 1) ↦ ω i.1)
    have hEq := phase3ReadyHist_iff_goodUpTo p hn (k := m₀ + p.kStar) (j := j) (by omega) ω
    simpa [hm₀_add] using hEq.symm
  have hfun_eq : (fun ω : ℕ → S ↦ l1Dist (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar)
      (fstProb (p.sub.blockBeta j))) = fun ω ↦ g (tailCast (m₀ := m₀) (d := p.kStar) (πr ω)) := by
    ext ω; dsimp only [g]; rw [empiricalMeasure_eq_empiricalMeasureOfFintype (S := S)]; congr 1
  rw [hset_eq, hfun_eq,
    ← setIntegral_map MeasurableSet.of_discrete
      (Measurable.of_discrete (f := fun w ↦ g (tailCast w))).aestronglyMeasurable
      hπr_meas.aemeasurable,
    constructedLaw, map_prefix_feedbackCanonicalLaw, ← integral_indicator MeasurableSet.of_discrete,
    integral_fintype (Integrable.of_finite)]
  have hsum_lhs : (∑ w : Fin (m₀ + p.kStar + 1) → S,
        ((feedbackPrefixPMF G hG x₀ (constructedFeedbackPolicy p n) (m₀ + p.kStar)).toMeasure).real
          {w} • ({w | E_r w}).indicator (fun w ↦ g (tailCast w)) w) =
      (∑ w : Fin (m₀ + p.kStar + 1) → S,
        if E_r w then feedbackPrefixPMF G hG x₀ (constructedFeedbackPolicy p n) (m₀ + p.kStar) w *
          ENNReal.ofReal (g (tailCast w)) else 0).toReal := by
    rw [ENNReal.toReal_sum fun w _ ↦ by
      by_cases hw : E_r w
      · simp [hw, ENNReal.mul_ne_top (PMF.apply_lt_top _ w).ne ENNReal.ofReal_ne_top]
      · simp [hw]]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, smul_eq_mul]
    by_cases hw : E_r w
    · simp only [hw, Set.mem_ofPred_eq, Set.indicator_of_mem, ↓reduceIte, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hg_nn _)]
    · simp [hw]
  rw [hsum_lhs]
  have hgood_pref : ∀ (w : Fin (m₀ + p.kStar + 1) → S) (_ : E_r w) {l : ℕ}
      (hl₁ : mIdx p n j ≤ l) (hl₂ : l ≤ m₀ + p.kStar),
      phase3ReadyHist p n j (prefixCast w hl₂) := by
    intro w hw l hl₁ hl₂
    let ωw : ℕ → S := fun i ↦ if hi : i ≤ m₀ + p.kStar then w ⟨i, by omega⟩ else x₀
    have hw_eq : ∀ {t : ℕ} (ht : t ≤ m₀ + p.kStar),
        prefixCast w ht = fun i : Fin (t + 1) ↦ ωw i.1 := fun ht ↦ by
      ext i; simp [ωw, show i.1 ≤ m₀ + p.kStar by omega]
    have hw' : phase3ReadyHist p n j (fun i : Fin (m₀ + p.kStar + 1) ↦ ωw i.1) := by
      have heq := hw_eq le_rfl; rw [prefixCast_self] at heq; rwa [← heq]
    have hgood_r := (phase3ReadyHist_iff_goodUpTo p hn (by omega) ωw).mp hw'
    rw [hw_eq hl₂, phase3ReadyHist_iff_goodUpTo p hn hl₁]
    exact ⟨hgood_r.1, hgood_r.2.1, hgood_r.2.2.1, fun ⟨r', hr'1, hr'2, hdist⟩ ↦
      hgood_r.2.2.2 ⟨r', hr'1, by omega, hdist⟩⟩
  have hagree : ∀ w : Fin (m₀ + p.kStar + 1) → S, E_r w →
      feedbackPrefixPMF G hG x₀ (constructedFeedbackPolicy p n) (m₀ + p.kStar) w =
        feedbackPrefixPMF G hG x₀ π_aux (m₀ + p.kStar) w := fun w hw ↦ by
    refine feedbackPrefixPMF_eq_of_agree G hG x₀ _ π_aux w fun k hk ↦ ?_
    have hkn : k < n := by omega
    by_cases hkm : m₀ ≤ k ∧ k < m₀ + p.kStar
    · have hP0_w : P₀ (prefixCast (prefixCast w hk.le) hkm.1) :=
        hgood_pref w hw (by omega) (hkm.1.trans hk.le)
      have hready_k : phase3ReadyHist p n j (prefixCast w hk.le) :=
        hgood_pref w hw (by omega) hk.le
      have hrhs : feedbackStepProb G hG π_aux k (prefixCast w hk.le) =
          kernelRowProb (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
            (prefixCast w hk.le (Fin.last k)) := by
        rw [feedbackStepProb_of_lt _ _ _ hkn]; dsimp only [π_aux]
        simp only [hkm.1, hkm.2, and_self, ↓reduceDIte, hP0_w, ↓reduceIte]
      rw [hrhs, constructedFeedbackPolicy_block p j (by omega) (by omega) _ hready_k]
    · rw [feedbackStepProb_of_lt _ _ _ hkn, feedbackStepProb_of_lt _ _ _ hkn]
      dsimp only [π_aux]; simp only [hkm, ↓reduceDIte]
  have hle_enn : (∑ w : Fin (m₀ + p.kStar + 1) → S,
        if E_r w then feedbackPrefixPMF G hG x₀ (constructedFeedbackPolicy p n) (m₀ + p.kStar) w *
          ENNReal.ofReal (g (tailCast w)) else 0) ≤
      ENNReal.ofReal p.ε₀ := by
    have hstep1 : (∑ w : Fin (m₀ + p.kStar + 1) → S,
          if E_r w then feedbackPrefixPMF G hG x₀ (constructedFeedbackPolicy p n) (m₀ + p.kStar) w *
            ENNReal.ofReal (g (tailCast w)) else 0) ≤
        ∑ w : Fin (m₀ + p.kStar + 1) → S,
          if P₀ (prefixCast w (Nat.le_add_right m₀ p.kStar)) then
            feedbackPrefixPMF G hG x₀ π_aux (m₀ + p.kStar) w *
              ENNReal.ofReal (g (tailCast w)) else 0 := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      by_cases hw : E_r w
      · have hP0 : P₀ (prefixCast w (Nat.le_add_right m₀ p.kStar)) :=
          hgood_pref w hw (by omega) (Nat.le_add_right m₀ p.kStar)
        simp only [hw, hP0, ↓reduceIte, hagree w hw, le_refl]
      · simp [hw]
    have hmarkov := sum_feedbackPrefixPMF_tail_markov G hG x₀ π_aux m₀ p.kStar P₀
      (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
      (fun k hk₁ hk₂ u hP ↦ by
        have hkn : k < n := by omega
        rw [feedbackStepProb_of_lt _ _ _ hkn]
        dsimp only [π_aux]; simp only [hk₁, hk₂, and_self, ↓reduceDIte, hP, ↓reduceIte])
      (fun v ↦ ENNReal.ofReal (g v))
    have hinner : ∀ x : S,
        (∑ v : Fin (p.kStar + 1) → S,
          markovPrefixPMF (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j) x p.kStar v *
            ENNReal.ofReal (g v)) ≤ ENNReal.ofReal p.ε₀ := fun x ↦ by
      have hfin : (∑ v : Fin (p.kStar + 1) → S,
            markovPrefixPMF (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
              x p.kStar v * ENNReal.ofReal (g v)) ≠ ∞ :=
        ENNReal.sum_ne_top.mpr fun v _ ↦
          ENNReal.mul_ne_top (PMF.apply_lt_top _ v).ne ENNReal.ofReal_ne_top
      rw [← ENNReal.ofReal_toReal hfin]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ENNReal.toReal_sum fun v _ ↦
        ENNReal.mul_ne_top (PMF.apply_lt_top _ v).ne ENNReal.ofReal_ne_top]
      let πk : (ℕ → S) → (Fin (p.kStar + 1) → S) := fun ω i ↦ ω i.1
      have hπk : Measurable πk := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
      have hint_eq : (∑ v : Fin (p.kStar + 1) → S,
            (markovPrefixPMF (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
              x p.kStar v * ENNReal.ofReal (g v)).toReal) =
          ∫ ω, l1Dist (empiricalMeasure ω p.kStar) (fstProb (p.sub.blockBeta j))
            ∂markovChainLaw (Measure.dirac x) (stochasticMatrixToKernel (p.sub.blockTrans j)
              (p.sub.isStochasticMatrix_blockTrans j)) := by
        have hcomp : (fun ω : ℕ → S ↦ l1Dist (empiricalMeasure ω p.kStar)
            (fstProb (p.sub.blockBeta j))) = fun ω ↦ g (πk ω) := by
          ext ω; dsimp only [g, πk]
          rw [empiricalMeasure_eq_empiricalMeasureOfFintype (S := S)]
        rw [hcomp, ← integral_map hπk.aemeasurable
          (Measurable.of_discrete (f := g)).aestronglyMeasurable,
          ← markovPrefixPMF_toMeasure_eq_map_markovChainLaw,
          integral_fintype (Integrable.of_finite)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
          smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg_nn v)]
      rw [hint_eq]; exact p.hkStar_exp j x
    calc _ ≤ ∑ u : Fin (m₀ + 1) → S,
            if P₀ u then feedbackPrefixPMF G hG x₀ π_aux m₀ u *
              ∑ v : Fin (p.kStar + 1) → S,
                markovPrefixPMF (p.sub.blockTrans j) (p.sub.isStochasticMatrix_blockTrans j)
                  (u (Fin.last m₀)) p.kStar v * ENNReal.ofReal (g v) else 0 :=
          hstep1.trans_eq hmarkov
      _ ≤ ∑ u : Fin (m₀ + 1) → S, feedbackPrefixPMF G hG x₀ π_aux m₀ u * ENNReal.ofReal p.ε₀ := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          by_cases hP : P₀ u
          · simp only [hP, ↓reduceIte]; exact mul_le_mul_right (hinner _) _
          · simp [hP]
      _ = (∑ u : Fin (m₀ + 1) → S, feedbackPrefixPMF G hG x₀ π_aux m₀ u) * ENNReal.ofReal p.ε₀ :=
          (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal p.ε₀ := by rw [sum_feedbackPrefixPMF_eq_one, one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal p.hε₀_pos.le)

/-- Corollary of `expected_window_l1Dist_le` restricted to the full `goodEvent`. -/
theorem expected_window_l1Dist_goodEvent_le {n : ℕ} (hn : p.n₁ ≤ n) (j : Fin (p.sub.lMax + 1))
    {r : ℕ} (hr₁ : mIdx p n j + p.kStar ≤ r) (hr₂ : r ≤ endIdx p n j - 1) :
    ∫ ω in {ω | goodEvent p n ω},
      l1Dist (empiricalMeasure (fun i ↦ ω (r - p.kStar + i)) p.kStar)
        (fstProb (p.sub.blockBeta j)) ∂constructedLaw p n ≤ p.ε₀ := by
  have hsub : {ω : ℕ → S | goodEvent p n ω} ⊆ {ω : ℕ → S | goodUpTo p n j r ω} :=
    fun ω ⟨h1, h2, hall⟩ ↦ ⟨h1, h2, fun i _ ↦ hall i, fun ⟨r', h1', h2', hd⟩ ↦
      hall j ⟨r', h1', by omega, hd⟩⟩
  have hmeas : Measurable (fun ω : ℕ → S ↦ l1Dist (empiricalMeasure
      (fun i ↦ ω (r - p.kStar + i)) p.kStar) (fstProb (p.sub.blockBeta j))) := by
    simp_rw [l1Dist_eq_sum]
    exact Finset.measurable_sum _ fun x _ ↦ continuous_abs.measurable.comp
      (((measurable_iff_forall_probMass.mp (measurable_empiricalMeasure p.kStar fun i _ ↦
        measurable_pi_apply (r - p.kStar + i))) x).sub measurable_const)
  have hint := (Integrable.of_bound (μ := constructedLaw p n) hmeas.aestronglyMeasurable 2
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (l1Dist_nonneg _ _)]
      exact l1Dist_le_two _ _)).integrableOn (s := {ω | goodUpTo p n j r ω})
  exact (setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ l1Dist_nonneg _ _)
    (Eventually.of_forall hsub)).trans (expected_window_l1Dist_le p hn j hr₁ hr₂)

end PositivityAndWindow

end Papers.arxiv_2304_01384
