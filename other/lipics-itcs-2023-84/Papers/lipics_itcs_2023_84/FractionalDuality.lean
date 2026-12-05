module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett and Jiapeng Zhang, "Fractional
   Certificates for Bounded Functions", lipics-itcs-2023-84, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.84. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_84.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Probability.Minimax.Value
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Duality, Smoothness, and Cover Probability

This module proves the foundational duality and smoothness results from Sections 2 and 3.1 of
"Fractional Certificates for Bounded Functions" (`lipics-itcs-2023-84`):

* **Example 9**: `fcEpsAt ((weight · : ℝ) / n) ε x ≤ 1 / ε`, contrasted with
  `certEpsAt ≥ (1 - ε) n`.
* **Claim 19**: LP duality `pSmooth S = pCover S` (with attainment of optimal distributions).
* **Lemma 10**: `bsEps ≤ fbsEps = fcEps ≤ certEps` (both pointwise and globally).
* **Claim 12**: `ε * bsEps ≤ bs` (both pointwise and globally).
* **Claim 20**: `0^n ∉ S → 1 / n ≤ pSmooth S`.
* **Claim 21**: Any `q`-smooth distribution places mass at most `q / p` on `S` when
  `p ≤ pSmooth S`.
* **Claim 22**: Pairwise intersections of `k` i.i.d. `p`-smooth samples form a `(p * k)^2`-smooth
  distribution.
-/

public section

namespace Papers.lipics_itcs_2023_84

open Cslib Cslib.BitString Cslib.QueryComplexity Finset
open scoped BigOperators

/-! ## Helper Bounds on `S_ε(f, x)` and `pSmooth` / `pCover` -/

theorem mem_sensBlocksEps_ne_empty {n : ℕ} {f : BitString n → ℝ} {ε : ℝ} (hε : 0 < ε)
    {x : BitString n} {B : Block n} (hB : B ∈ sensBlocksEps f ε x) : B ≠ ∅ := by
  rintro rfl
  exact empty_notMem_sensBlocksEps hε x hB

theorem pos_of_mem_sensBlocksEps_nonempty {n : ℕ} {f : BitString n → ℝ} {ε : ℝ} (hε : 0 < ε)
    {x : BitString n} (hS : (sensBlocksEps f ε x).Nonempty) : 0 < n := by
  rcases hS with ⟨B, hB⟩
  have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mem_sensBlocksEps_ne_empty hε hB)
  rcases hBne with ⟨i, _⟩
  exact Fin.pos i

theorem isProbDistOn_nonneg_of_smooth {n : ℕ} {S : Finset (Block n)} (hn : 0 < n)
    {ν : Block n → ℝ} {p : ℝ} (hν : IsProbDistOn ν S) (hs : IsSmoothOn ν p) : 0 ≤ p := by
  have hi : 0 ≤ ∑ B with (⟨0, hn⟩ : Fin n) ∈ B, ν B :=
    Finset.sum_nonneg fun B _ => hν.1 B
  exact hi.trans (hs ⟨0, hn⟩)

theorem pCover_bddAbove {n : ℕ} {S : Finset (Block n)} (hS : S.Nonempty) :
    BddAbove {p : ℝ | ∃ π : Fin n → ℝ, IsProbDistOn π Finset.univ ∧ IsCoverOn π S p} := by
  refine ⟨1, ?_⟩
  rintro p ⟨π, hπ, hcov⟩
  rcases hS with ⟨B, hB⟩
  calc
    p ≤ ∑ i ∈ B, π i := hcov B hB
    _ ≤ ∑ i : Fin n, π i := Finset.sum_le_univ_sum_of_nonneg hπ.1
    _ = 1 := hπ.2.1

/-! ## Weak and Strong LP Duality (Claim 19) -/

/-- Weak duality between any `p`-smooth distribution supported on `S` and any `q`-cover for `S`. -/
theorem cover_le_smooth {n : ℕ} {S : Finset (Block n)} {ν : Block n → ℝ} {p : ℝ}
    (hν : IsProbDistOn ν S) (hsmooth : IsSmoothOn ν p) {π : Fin n → ℝ} {q : ℝ}
    (hπ : IsProbDistOn π Finset.univ) (hcover : IsCoverOn π S q) :
    q ≤ p := by
  classical
  have h1 : q = ∑ B ∈ S, ν B * q := by
    rw [← Finset.sum_mul]
    have hsumS : ∑ B ∈ S, ν B = 1 := by
      rw [← hν.2.1]
      exact Finset.sum_subset (Finset.subset_univ S) fun B _ hBS => hν.2.2 B hBS
    rw [hsumS, one_mul]
  have h2 : ∑ B ∈ S, ν B * q ≤ ∑ B ∈ S, ν B * ∑ i ∈ B, π i :=
    Finset.sum_le_sum fun B hB => mul_le_mul_of_nonneg_left (hcover B hB) (hν.1 B)
  have h3 : (∑ B ∈ S, ν B * ∑ i ∈ B, π i) = ∑ i : Fin n, π i * ∑ B with i ∈ B, ν B := by
    have hS_univ : (∑ B ∈ S, ν B * ∑ i ∈ B, π i) = ∑ B : Block n, ν B * ∑ i ∈ B, π i := by
      refine Finset.sum_subset (Finset.subset_univ S) fun B _ hBS => ?_
      rw [hν.2.2 B hBS, zero_mul]
    rw [hS_univ]
    calc
      ∑ B : Block n, ν B * ∑ i ∈ B, π i
          = ∑ B : Block n, ∑ i : Fin n, if i ∈ B then ν B * π i else 0 := by
              refine Finset.sum_congr rfl fun B _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_filter]
              congr 1; ext i; simp
      _ = ∑ i : Fin n, ∑ B : Block n, if i ∈ B then ν B * π i else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, π i * ∑ B with i ∈ B, ν B := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun B _ => ?_
            split_ifs <;> ring
  have h4 : (∑ i : Fin n, π i * ∑ B with i ∈ B, ν B) ≤ ∑ i : Fin n, π i * p :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsmooth i) (hπ.1 i)
  have h5 : (∑ i : Fin n, π i * p) = p := by
    rw [← Finset.sum_mul, hπ.2.1, one_mul]
  linarith

/-- **Claim 19 (with attainment)**: Strong LP duality `pSmooth S = pCover S` for nonempty `S` and
`0 < n`, together with attainment of optimal distributions `ν` and `π`. -/
theorem exists_optimal_smooth_cover {n : ℕ} (hn : 0 < n) {S : Finset (Block n)}
    (hS : S.Nonempty) :
    ∃ (v : ℝ) (ν : Block n → ℝ) (π : Fin n → ℝ),
      0 ≤ v ∧ IsProbDistOn ν S ∧ IsSmoothOn ν v ∧
      IsProbDistOn π Finset.univ ∧ IsCoverOn π S v ∧
      pSmooth S = v ∧ pCover S = v := by
  classical
  have : Nonempty {B : Block n // B ∈ S} := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M : {B : Block n // B ∈ S} → Fin n → ℝ := fun B i => if i ∈ B.1 then 1 else 0
  obtain ⟨v, ⟨p, hp⟩, ⟨q, hq⟩⟩ := Cslib.Probability.exists_isMinimaxValue M
  let ν : Block n → ℝ := fun B => if hB : B ∈ S then p.weights ⟨B, hB⟩ else 0
  let π : Fin n → ℝ := q.weights
  have hν_sum : ∑ B : Block n, ν B = 1 := by
    have hsub : ∑ B : Block n, ν B = ∑ B ∈ S, ν B :=
      (Finset.sum_subset (Finset.subset_univ S) fun B _ hB => by simp [ν, hB]).symm
    rw [hsub, ← Finset.sum_coe_sort S ν]
    calc
      ∑ b : {B : Block n // B ∈ S}, ν b.1 = ∑ b : {B : Block n // B ∈ S}, p.weights b :=
        Finset.sum_congr rfl fun b _ => by simp [ν, b.2]
      _ = 1 := p.total_of_fintype
  have hν_dist : IsProbDistOn ν S := by
    refine ⟨fun B => ?_, hν_sum, fun B hB => by simp [ν, hB]⟩
    by_cases hB : B ∈ S
    · simp only [ν, hB, ↓reduceDIte]; exact p.weights_nonneg ⟨B, hB⟩
    · simp [ν, hB]
  have hν_smooth : IsSmoothOn ν v := by
    intro j
    have hsub : (∑ B with j ∈ B, ν B) = ∑ B ∈ S, if j ∈ B then ν B else 0 := by
      rw [Finset.sum_filter]
      refine (Finset.sum_subset (Finset.subset_univ S) fun B _ hB => ?_).symm
      simp [ν, hB]
    rw [hsub, ← Finset.sum_coe_sort S fun B => if j ∈ B then ν B else 0]
    have hEq :
        (∑ b : {B : Block n // B ∈ S}, if j ∈ b.1 then ν b.1 else 0) =
          ∑ b : {B : Block n // B ∈ S}, p.weights b * M b j := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [ν, b.2, M]
    rw [hEq]
    exact hp j
  have hπ_dist : IsProbDistOn π Finset.univ :=
    ⟨q.weights_nonneg, q.total_of_fintype, fun _ h => absurd (Finset.mem_univ _) h⟩
  have hπ_cover : IsCoverOn π S v := by
    intro B hB
    have hqB := hq ⟨B, hB⟩
    have hsum : (∑ j : Fin n, q.weights j * M ⟨B, hB⟩ j) = ∑ j ∈ B, π j := by
      have hfilt : (Finset.univ.filter fun j : Fin n => j ∈ B) = B := by
        ext j; simp
      calc
        ∑ j : Fin n, q.weights j * M ⟨B, hB⟩ j =
            ∑ j : Fin n, if j ∈ B then π j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [M, π]
        _ = ∑ j ∈ Finset.univ.filter fun j : Fin n => j ∈ B, π j := by
          rw [Finset.sum_filter]
        _ = ∑ j ∈ B, π j := by rw [hfilt]
    linarith
  have hv0 : 0 ≤ v := isProbDistOn_nonneg_of_smooth hn hν_dist hν_smooth
  have hpS_le : pSmooth S ≤ v :=
    csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hv0, ν, hν_dist, hν_smooth⟩
  have hv_le_pC : v ≤ pCover S :=
    le_csSup (pCover_bddAbove hS) ⟨π, hπ_dist, hπ_cover⟩
  have hpC_le_pS : pCover S ≤ pSmooth S := by
    refine csSup_le ⟨v, π, hπ_dist, hπ_cover⟩ ?_
    rintro q' ⟨π', hπ', hcov'⟩
    refine le_csInf ⟨v, hv0, ν, hν_dist, hν_smooth⟩ ?_
    rintro p' ⟨_, ν', hν', hs'⟩
    exact cover_le_smooth hν' hs' hπ' hcov'
  have hpS_eq : pSmooth S = v := le_antisymm hpS_le (hv_le_pC.trans hpC_le_pS)
  have hpC_eq : pCover S = v := le_antisymm (hpC_le_pS.trans hpS_le) hv_le_pC
  exact ⟨v, ν, π, hv0, hν_dist, hν_smooth, hπ_dist, hπ_cover, hpS_eq, hpC_eq⟩

/-- **Claim 19**: `pSmooth S = pCover S` for nonempty `S` and `0 < n`. -/
theorem pSmooth_eq_pCover {n : ℕ} (hn : 0 < n) {S : Finset (Block n)} (hS : S.Nonempty) :
    pSmooth S = pCover S := by
  obtain ⟨v, _, _, _, _, _, _, _, h1, h2⟩ := exists_optimal_smooth_cover hn hS
  rw [h1, h2]

/-! ## Lower Bound for Non-Empty Non-Zero Sets (Claim 20) -/

/-- **Claim 20**: If `0^n ∉ S` (i.e., `∅ ∉ S`), `S.Nonempty`, and `0 < n`, then
`1 / n ≤ pSmooth S = pCover S`. -/
theorem inv_card_le_pCover {n : ℕ} (hn : 0 < n) {S : Finset (Block n)} (hS : S.Nonempty)
    (h0 : (∅ : Block n) ∉ S) :
    (n : ℝ)⁻¹ ≤ pCover S := by
  let π : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hπ_dist : IsProbDistOn π Finset.univ := by
    refine ⟨fun _ => by positivity, ?_, fun _ h => absurd (Finset.mem_univ _) h⟩
    simp [π, hnpos.ne']
  have hπ_cov : IsCoverOn π S (n : ℝ)⁻¹ := by
    intro B hB
    have hBne : B ≠ ∅ := fun h => h0 (h ▸ hB)
    have hBpos : (1 : ℝ) ≤ (#B : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBne))
    calc
      (n : ℝ)⁻¹ = 1 * (n : ℝ)⁻¹ := by ring
      _ ≤ (#B : ℝ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hBpos (by positivity)
      _ = ∑ _i ∈ B, (n : ℝ)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
  exact le_csSup (pCover_bddAbove hS) ⟨π, hπ_dist, hπ_cov⟩

theorem inv_card_le_pSmooth {n : ℕ} (hn : 0 < n) {S : Finset (Block n)} (hS : S.Nonempty)
    (h0 : (∅ : Block n) ∉ S) :
    (n : ℝ)⁻¹ ≤ pSmooth S := by
  rw [pSmooth_eq_pCover hn hS]
  exact inv_card_le_pCover hn hS h0

/-! ## Lemma 10 and Claim 12 -/

/-- **Lemma 10 (equality)**: `FBS_ε(f, x) = FC_ε(f, x)` for all `ε > 0`. -/
theorem fbsEpsAt_eq_fcEpsAt {n : ℕ} (f : BitString n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : BitString n) :
    fbsEpsAt f ε x = fcEpsAt f ε x := by
  by_cases hS : (sensBlocksEps f ε x).Nonempty
  · have hn : 0 < n := pos_of_mem_sensBlocksEps_nonempty hε hS
    rw [fbsEpsAt_eq_of_nonempty hS, fcEpsAt_eq_of_nonempty hS, pSmooth_eq_pCover hn hS]
  · rw [fbsEpsAt_eq_zero hS, fcEpsAt_eq_zero hS]

/-- **Lemma 10 (global equality)**: `FBS_ε(f) = FC_ε(f)` for all `ε > 0`. -/
theorem fbsEps_eq_fcEps {n : ℕ} (f : BitString n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    fbsEps f ε = fcEps f ε := by
  simp only [fbsEps_eq, fcEps_eq, measureMax_eq]
  congr 1
  ext y
  simp [fbsEpsAt_eq_fcEpsAt f hε]

/-- **Lemma 10 (lower bound)**: `BS_ε(f, x) ≤ FBS_ε(f, x)` for all `ε > 0`. -/
theorem bsEpsAt_le_fbsEpsAt {n : ℕ} (f : BitString n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : BitString n) :
    (bsEpsAt f ε x : ℝ) ≤ fbsEpsAt f ε x := by
  classical
  by_cases hS : (sensBlocksEps f ε x).Nonempty
  · have hn : 0 < n := pos_of_mem_sensBlocksEps_nonempty hε hS
    have h0 : (∅ : Block n) ∉ sensBlocksEps f ε x := empty_notMem_sensBlocksEps hε x
    obtain ⟨v, _, _, _, _, _, _, _, hpS, _⟩ := exists_optimal_smooth_cover hn hS
    have hvpos : 0 < v := by
      have := inv_card_le_pSmooth hn hS h0
      rw [hpS] at this
      exact lt_of_lt_of_le (by positivity) this
    rcases Nat.eq_zero_or_pos (bsEpsAt f ε x) with hbs | hbs
    · rw [hbs, Nat.cast_zero, fbsEpsAt_eq_of_nonempty hS, hpS]
      positivity
    · obtain ⟨F, hF, hcard⟩ := exists_disjointSensFamily_eq_bsEpsAt f ε x
      have hFpos : (0 : ℝ) < #F := by
        exact_mod_cast (hcard ▸ hbs)
      let ν : Block n → ℝ := fun B => if B ∈ F then (#F : ℝ)⁻¹ else 0
      have hν_dist : IsProbDistOn ν (sensBlocksEps f ε x) := by
        refine ⟨fun B => ?_, ?_, fun B hB => ?_⟩
        · by_cases hBF : B ∈ F
          · simp only [ν, hBF, ↓reduceIte]; positivity
          · simp [ν, hBF]
        · simp [ν, Finset.sum_ite_mem, hFpos.ne']
        · have hBF : B ∉ F := fun hm => hB (hF.1 B hm)
          simp [ν, hBF]
      have hν_smooth : IsSmoothOn ν (#F : ℝ)⁻¹ := by
        intro i
        have hi_le : #(Finset.univ.filter fun B : Block n => B ∈ F ∧ i ∈ B) ≤ 1 := by
          refine Finset.card_le_one.mpr fun B₁ hB₁ B₂ hB₂ => ?_
          rw [Finset.mem_filter] at hB₁ hB₂
          by_contra hne
          exact Finset.disjoint_left.mp (hF.2 hB₁.2.1 hB₂.2.1 hne) hB₁.2.2 hB₂.2.2
        have hsum : (∑ B with i ∈ B, ν B) =
            (#(Finset.univ.filter fun B : Block n => B ∈ F ∧ i ∈ B) : ℝ) * (#F : ℝ)⁻¹ := by
          rw [Finset.sum_filter]
          simp_rw [ν]
          have hcond : (∑ B : Block n, if i ∈ B then (if B ∈ F then (#F : ℝ)⁻¹ else 0) else 0) =
              ∑ B ∈ Finset.univ.filter fun B : Block n => B ∈ F ∧ i ∈ B, (#F : ℝ)⁻¹ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun B _ => ?_
            by_cases h1 : i ∈ B <;> by_cases h2 : B ∈ F <;> simp [h1, h2]
          rw [hcond, Finset.sum_const, nsmul_eq_mul]
        rw [hsum]
        have hi_real : (#(Finset.univ.filter fun B : Block n => B ∈ F ∧ i ∈ B) : ℝ) ≤ 1 := by
          exact_mod_cast hi_le
        calc
          (#(Finset.univ.filter fun B : Block n => B ∈ F ∧ i ∈ B) : ℝ) * (#F : ℝ)⁻¹
              ≤ 1 * (#F : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hi_real (by positivity)
          _ = (#F : ℝ)⁻¹ := one_mul _
      have hv_le : v ≤ (#F : ℝ)⁻¹ := by
        rw [← hpS]
        exact csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨by positivity, ν, hν_dist, hν_smooth⟩
      rw [fbsEpsAt_eq_of_nonempty hS, hpS, ← hcard, ← one_div]
      refine (le_div_iff₀ hvpos).mpr ?_
      have hmul : (#F : ℝ) * v ≤ (#F : ℝ) * (#F : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hv_le hFpos.le
      simpa [hFpos.ne'] using hmul
  · have hbs0 : bsEpsAt f ε x = 0 := bsEpsAt_eq_zero_of_not_nonempty hS
    rw [hbs0, Nat.cast_zero, fbsEpsAt_eq_zero hS]

/-- **Lemma 10 (upper bound)**: `FC_ε(f, x) ≤ C_ε(f, x)` for all `ε > 0`. -/
theorem fcEpsAt_le_certEpsAt {n : ℕ} (f : BitString n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : BitString n) :
    fcEpsAt f ε x ≤ (certEpsAt f ε x : ℝ) := by
  by_cases hS : (sensBlocksEps f ε x).Nonempty
  · obtain ⟨I, hI, hI_card⟩ := exists_hittingSet_eq_certEpsAt f hε x
    rcases hS with ⟨B₀, hB₀⟩
    have hIne : I.Nonempty := by
      obtain ⟨i, hiI, _⟩ := Finset.not_disjoint_iff.mp (hI B₀ hB₀)
      exact ⟨i, hiI⟩
    have hIpos : (0 : ℝ) < #I := Nat.cast_pos.mpr (Finset.card_pos.mpr hIne)
    let π : Fin n → ℝ := fun i => if i ∈ I then (#I : ℝ)⁻¹ else 0
    have hπ_dist : IsProbDistOn π Finset.univ := by
      refine ⟨fun i => ?_, ?_, fun _ h => absurd (Finset.mem_univ _) h⟩
      · by_cases hiI : i ∈ I
        · simp only [π, hiI, ↓reduceIte]; positivity
        · simp [π, hiI]
      · simp [π, Finset.sum_ite_mem, hIpos.ne']
    have hπ_cov : IsCoverOn π (sensBlocksEps f ε x) (#I : ℝ)⁻¹ := by
      intro B hB
      obtain ⟨i, hiI, hiB⟩ := Finset.not_disjoint_iff.mp (hI B hB)
      calc
        (#I : ℝ)⁻¹ = π i := by simp [π, hiI]
        _ ≤ ∑ j ∈ B, π j := Finset.single_le_sum (fun j _ => hπ_dist.1 j) hiB
    have hinv_le_pC : (#I : ℝ)⁻¹ ≤ pCover (sensBlocksEps f ε x) :=
      le_csSup (pCover_bddAbove ⟨B₀, hB₀⟩) ⟨π, hπ_dist, hπ_cov⟩
    have hpCpos : 0 < pCover (sensBlocksEps f ε x) :=
      lt_of_lt_of_le (by positivity) hinv_le_pC
    have hS' : (sensBlocksEps f ε x).Nonempty := ⟨B₀, hB₀⟩
    rw [fcEpsAt_eq_of_nonempty hS', ← hI_card, ← one_div]
    refine (div_le_iff₀ hpCpos).mpr ?_
    have hmul : (#I : ℝ) * (#I : ℝ)⁻¹ ≤ (#I : ℝ) * pCover (sensBlocksEps f ε x) :=
      mul_le_mul_of_nonneg_left hinv_le_pC hIpos.le
    simpa [hIpos.ne', mul_comm] using hmul
  · rw [fcEpsAt_eq_zero hS]
    exact Nat.cast_nonneg _

/-- **Lemma 10 (global chain)**: `BS_ε(f) ≤ FBS_ε(f) = FC_ε(f) ≤ C_ε(f)` for `ε > 0`. -/
theorem bsEps_le_fbsEps_eq_fcEps_le_certEps {n : ℕ} (f : BitString n → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    (bsEps f ε : ℝ) ≤ fbsEps f ε ∧ fbsEps f ε = fcEps f ε ∧ fcEps f ε ≤ (certEps f ε : ℝ) := by
  refine ⟨?_, fbsEps_eq_fcEps f hε, ?_⟩
  · have h : ∀ x : BitString n, (bsEpsAt f ε x : ℝ) ≤ fbsEps f ε := fun x =>
      (bsEpsAt_le_fbsEpsAt f hε x).trans (fbsEpsAt_le_fbsEps f ε x)
    obtain ⟨x, hx⟩ := exists_eq_bsEps f ε
    rw [hx]
    exact h x
  · rw [fcEps_le_iff]
    intro x
    have hcx : (certEpsAt f ε x : ℝ) ≤ (certEps f ε : ℝ) := by
      exact_mod_cast certEpsAt_le_certEps f ε x
    exact (fcEpsAt_le_certEpsAt f hε x).trans hcx

/-- **Claim 12 (pointwise)**: `ε * BS_ε(f, x) ≤ BS(f, x)` for any `0 ≤ ε`. -/
theorem mul_bsEpsAt_le_bsAt {n : ℕ} (f : BitString n → ℝ) {ε : ℝ} (_hε : 0 ≤ ε)
    (x : BitString n) :
    ε * (bsEpsAt f ε x : ℝ) ≤ bsAt f x := by
  classical
  obtain ⟨F, hF, hcard⟩ := exists_disjointSensFamily_eq_bsEpsAt f ε x
  have h1 : ε * (bsEpsAt f ε x : ℝ) = ∑ _B ∈ F, ε := by
    rw [← hcard, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h2 : (∑ _B ∈ F, ε) ≤ ∑ B ∈ F, |f x - f (flipBlock B x)| := by
    refine Finset.sum_le_sum fun B hB => ?_
    simpa [abs_sub_comm] using (mem_sensBlocksEps.mp (hF.1 B hB))
  have h3 : (∑ B ∈ F, |f x - f (flipBlock B x)|) ≤ bsAt f x :=
    sum_abs_sub_le_bsAt f x hF.2
  linarith

/-- **Claim 12 (global)**: `ε * BS_ε(f) ≤ BS(f)` for any `0 ≤ ε`. -/
theorem mul_bsEps_le_bs {n : ℕ} (f : BitString n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ε * (bsEps f ε : ℝ) ≤ bs f := by
  obtain ⟨x, hx⟩ := exists_eq_bsEps f ε
  have h : (bsEps f ε : ℝ) = (bsEpsAt f ε x : ℝ) := by exact_mod_cast hx
  rw [h]
  exact (mul_bsEpsAt_le_bsAt f hε x).trans (bsAt_le_bs f x)

/-! ## Conditional Smoothness and Pairwise Intersections (Claims 21 and 22) -/

/-- **Claim 21**: If `0 < p`, `p ≤ pSmooth S`, and `ν` is a `q`-smooth distribution on `Block n`
with `0 ≤ q`, then `Pr_{B ~ ν}[B ∈ S] ≤ q / p`. -/
theorem prob_mem_le_div_of_smooth {n : ℕ} (_hn : 0 < n) {S : Finset (Block n)} {p q : ℝ}
    (hp : 0 < p) (hpS : p ≤ pSmooth S) {ν : Block n → ℝ} (hν : IsProbDistOn ν Finset.univ)
    (hs : IsSmoothOn ν q) (hq : 0 ≤ q) :
    (∑ B ∈ S, ν B) ≤ q / p := by
  classical
  set α : ℝ := ∑ B ∈ S, ν B
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun B _ => hν.1 B
  rcases eq_or_lt_of_le hα0 with hα_eq | hα_pos
  · rw [← hα_eq]
    exact div_nonneg hq hp.le
  · let ν' : Block n → ℝ := fun B => if B ∈ S then ν B / α else 0
    have hν'_dist : IsProbDistOn ν' S := by
      refine ⟨fun B => ?_, ?_, fun B hB => by simp [ν', hB]⟩
      · by_cases hBS : B ∈ S
        · simp only [ν', hBS, ↓reduceIte]; exact div_nonneg (hν.1 B) hα_pos.le
        · simp [ν', hBS]
      · have hsub : (∑ B : Block n, ν' B) = ∑ B ∈ S, ν' B :=
          (Finset.sum_subset (Finset.subset_univ S) fun B _ hB => by simp [ν', hB]).symm
        rw [hsub]
        calc
          ∑ B ∈ S, ν' B = ∑ B ∈ S, ν B * α⁻¹ :=
            Finset.sum_congr rfl fun B hB => by simp [ν', hB, div_eq_mul_inv]
          _ = (∑ B ∈ S, ν B) * α⁻¹ := by rw [← Finset.sum_mul]
          _ = 1 := mul_inv_cancel₀ hα_pos.ne'
    have hν'_smooth : IsSmoothOn ν' (q / α) := by
      intro i
      have hsum : (∑ B with i ∈ B, ν' B) ≤ (∑ B with i ∈ B, ν B) * α⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun B _ => ?_
        by_cases hBS : B ∈ S
        · simp [ν', hBS, div_eq_mul_inv]
        · simp only [ν', hBS, ↓reduceIte]
          exact mul_nonneg (hν.1 B) (inv_nonneg.mpr hα_pos.le)
      rw [div_eq_mul_inv]
      exact hsum.trans (mul_le_mul_of_nonneg_right (hs i) (inv_nonneg.mpr hα_pos.le))
    have hqα : 0 ≤ q / α := div_nonneg hq hα_pos.le
    have hp_le : p ≤ q / α :=
      hpS.trans (csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hqα, ν', hν'_dist, hν'_smooth⟩)
    have hmul : p * α ≤ q := (le_div_iff₀ hα_pos).mp hp_le
    exact (le_div_iff₀ hp).mpr (by linarith)

/-- The union of pairwise intersections `⋃_{i ≠ j} (y i ∩ y j)` of `k` blocks. -/
@[expose] def pairInter {n k : ℕ} (y : Fin k → Block n) : Block n :=
  Finset.univ.biUnion fun p : {p : Fin k × Fin k // p.1 ≠ p.2} => y p.1.1 ∩ y p.1.2

theorem mem_pairInter {n k : ℕ} {y : Fin k → Block n} {ℓ : Fin n} :
    ℓ ∈ pairInter y ↔ ∃ a b : Fin k, a ≠ b ∧ ℓ ∈ y a ∧ ℓ ∈ y b := by
  simp only [pairInter, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
    Subtype.exists, Prod.exists]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ => ⟨a, b, hab, ha, hb⟩,
    fun ⟨a, b, hab, ha, hb⟩ => ⟨a, b, hab, ha, hb⟩⟩

/-- Distribution of `pairInter y` for `y_1, ..., y_k` sampled independently from `ν`. -/
@[expose] noncomputable def pairInterDist {n : ℕ} (ν : Block n → ℝ) (k : ℕ)
    (B : Block n) : ℝ := by
  classical
  exact ∑ y : Fin k → Block n with pairInter y = B, ∏ r : Fin k, ν (y r)

theorem pairInterDist_apply {n : ℕ} (ν : Block n → ℝ) (k : ℕ) (B : Block n) :
    pairInterDist ν k B =
      ∑ y : Fin k → Block n, if pairInter y = B then ∏ r : Fin k, ν (y r) else 0 := by
  classical
  simp [pairInterDist, Finset.sum_filter]

/-- **Claim 22 (distribution validity)**: `pairInterDist ν k` is a probability distribution over
`Block n`. -/
theorem isProbDistOn_pairInterDist {n : ℕ} {ν : Block n → ℝ} {S : Finset (Block n)}
    (hν : IsProbDistOn ν S) (k : ℕ) :
    IsProbDistOn (pairInterDist ν k) Finset.univ := by
  classical
  refine ⟨fun B => Finset.sum_nonneg fun y _ => Finset.prod_nonneg fun r _ => hν.1 (y r), ?_,
    fun _ h => absurd (Finset.mem_univ _) h⟩
  simp only [pairInterDist, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun (B : Block n) (y : Fin k → Block n) =>
    if pairInter y = B then ∏ r : Fin k, ν (y r) else 0)]
  have hcollapse : (∑ y : Fin k → Block n, ∑ B : Block n,
      if pairInter y = B then ∏ r : Fin k, ν (y r) else 0) =
      ∑ y : Fin k → Block n, ∏ r : Fin k, ν (y r) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp
  rw [hcollapse, ← Fintype.sum_pow ν k, hν.2.1, one_pow]

/-- **Claim 22 (smoothness)**: For a `p`-smooth distribution `ν`, `pairInterDist ν k` is
`(p * k)^2`-smooth. -/
theorem isSmoothOn_pairInterDist {n : ℕ} {ν : Block n → ℝ} {S : Finset (Block n)}
    (hν : IsProbDistOn ν S) {p : ℝ} (hs : IsSmoothOn ν p) (hp : 0 ≤ p) (k : ℕ) :
    IsSmoothOn (pairInterDist ν k) ((p * k) ^ 2) := by
  classical
  intro ℓ
  have h1 : (∑ B with ℓ ∈ B, pairInterDist ν k B) =
      ∑ y : Fin k → Block n with ℓ ∈ pairInter y, ∏ r : Fin k, ν (y r) := by
    simp only [pairInterDist, Finset.sum_filter]
    have hinner : (∑ B : Block n, if ℓ ∈ B then
        ∑ y : Fin k → Block n, (if pairInter y = B then ∏ r : Fin k, ν (y r) else 0) else 0) =
        ∑ B : Block n, ∑ y : Fin k → Block n,
          (if ℓ ∈ B ∧ pairInter y = B then ∏ r : Fin k, ν (y r) else 0) := by
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hℓ : ℓ ∈ B
      · simp [hℓ]
      · simp [hℓ]
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hℓy : ℓ ∈ pairInter y
    · calc
        ∑ B : Block n, (if ℓ ∈ B ∧ pairInter y = B then ∏ r : Fin k, ν (y r) else 0)
            = ∑ B : Block n, (if pairInter y = B then ∏ r : Fin k, ν (y r) else 0) := by
              refine Finset.sum_congr rfl fun B _ => ?_
              by_cases hyB : pairInter y = B
              · subst hyB; simp [hℓy]
              · simp [hyB]
        _ = ∏ r : Fin k, ν (y r) := by simp
        _ = if ℓ ∈ pairInter y then ∏ r : Fin k, ν (y r) else 0 := by simp [hℓy]
    · calc
        ∑ B : Block n, (if ℓ ∈ B ∧ pairInter y = B then ∏ r : Fin k, ν (y r) else 0)
            = 0 := Finset.sum_eq_zero fun B _ => by
              by_cases hyB : pairInter y = B
              · subst hyB; simp [hℓy]
              · simp [hyB]
        _ = if ℓ ∈ pairInter y then ∏ r : Fin k, ν (y r) else 0 := by simp [hℓy]
  have h2 :
      (∑ y : Fin k → Block n with ℓ ∈ pairInter y, ∏ r : Fin k, ν (y r)) ≤
        ∑ p' : {p' : Fin k × Fin k // p'.1 ≠ p'.2},
          ∑ y : Fin k → Block n with ℓ ∈ y p'.1.1 ∧ ℓ ∈ y p'.1.2, ∏ r : Fin k, ν (y r) := by
    rw [Finset.sum_filter]
    simp_rw [Finset.sum_filter]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hℓ : ℓ ∈ pairInter y
    · simp only [hℓ, ↓reduceIte]
      simp only [pairInter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_inter] at hℓ
      rcases hℓ with ⟨p', hp'⟩
      refine (Finset.single_le_sum (f := fun q : {q : Fin k × Fin k // q.1 ≠ q.2} =>
          if ℓ ∈ y q.1.1 ∧ ℓ ∈ y q.1.2 then ∏ r : Fin k, ν (y r) else 0)
        (fun q _ => by
          split_ifs
          · exact Finset.prod_nonneg fun r _ => hν.1 (y r)
          · exact le_rfl)
        (Finset.mem_univ p')).trans' ?_
      simp [hp']
    · simp only [hℓ, ↓reduceIte]
      exact Finset.sum_nonneg fun q _ => by
        split_ifs
        · exact Finset.prod_nonneg fun r _ => hν.1 (y r)
        · exact le_rfl
  have h3 : ∀ p' : {p' : Fin k × Fin k // p'.1 ≠ p'.2},
      (∑ y : Fin k → Block n with ℓ ∈ y p'.1.1 ∧ ℓ ∈ y p'.1.2, ∏ r : Fin k, ν (y r)) ≤ p ^ 2 := by
    intro ⟨⟨i, j⟩, hij⟩
    let w : Fin k → Block n → ℝ := fun r B =>
      if r = i ∨ r = j then (if ℓ ∈ B then ν B else 0) else ν B
    have hfactor :
        (∑ y : Fin k → Block n with ℓ ∈ y i ∧ ℓ ∈ y j, ∏ r : Fin k, ν (y r)) =
          ∏ r : Fin k, ∑ B : Block n, w r B := by
      rw [Fintype.prod_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : ℓ ∈ y i ∧ ℓ ∈ y j
      · simp only [hy.1, hy.2, and_self, ↓reduceIte]
        refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hri : r = i
        · subst hri; simp [w, hy.1]
        · by_cases hrj : r = j
          · subst hrj; simp [w, hy.2]
          · simp [w, hri, hrj]
      · simp only [hy, ↓reduceIte]
        symm
        rcases not_and_or.mp hy with hi_not | hj_not
        · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [w, hi_not]
        · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          simp [w, hj_not]
    rw [hfactor]
    have hterm : ∀ r : Fin k, 0 ≤ ∑ B : Block n, w r B := fun r =>
      Finset.sum_nonneg fun B _ => by
        dsimp only [w]
        split_ifs <;> [exact hν.1 B; exact le_rfl; exact hν.1 B]
    have hcoord (r : Fin k) (hr : r = i ∨ r = j) : (∑ B : Block n, w r B) ≤ p := by
      have hrw : (∑ B : Block n, w r B) = ∑ B with ℓ ∈ B, ν B := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ => ?_
        simp [w, hr]
      rw [hrw]
      exact hs ℓ
    have hrest (r : Fin k) (hr : ¬ (r = i ∨ r = j)) : (∑ B : Block n, w r B) = 1 := by
      have hrw : (∑ B : Block n, w r B) = ∑ B : Block n, ν B := by
        refine Finset.sum_congr rfl fun B _ => by simp [w, hr]
      rw [hrw, hν.2.1]
    have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hsplit : (∏ r : Fin k, ∑ B : Block n, w r B) =
        (∑ B : Block n, w i B) * ((∑ B : Block n, w j B) *
          ∏ r ∈ (Finset.univ.erase i).erase j, ∑ B : Block n, w r B) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun r => ∑ B : Block n, w r B) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun r => ∑ B : Block n, w r B) hjmem]
    rw [hsplit]
    have hprod1 : (∏ r ∈ (Finset.univ.erase i).erase j, ∑ B : Block n, w r B) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hr
      exact hrest r (not_or.mpr ⟨hr.2.1, hr.1⟩)
    rw [hprod1, mul_one, sq]
    exact mul_le_mul (hcoord i (Or.inl rfl)) (hcoord j (Or.inr rfl)) (hterm j) hp
  have h4 : (Fintype.card {p' : Fin k × Fin k // p'.1 ≠ p'.2} : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hle : Fintype.card {p' : Fin k × Fin k // p'.1 ≠ p'.2} ≤ Fintype.card (Fin k × Fin k) :=
      Fintype.card_subtype_le _
    calc
      (Fintype.card {p' : Fin k × Fin k // p'.1 ≠ p'.2} : ℝ)
          ≤ (Fintype.card (Fin k × Fin k) : ℝ) := by exact_mod_cast hle
      _ = (k : ℝ) ^ 2 := by simp [sq]
  calc
    (∑ B with ℓ ∈ B, pairInterDist ν k B) =
        ∑ y : Fin k → Block n with ℓ ∈ pairInter y, ∏ r : Fin k, ν (y r) := h1
    _ ≤ ∑ p' : {p' : Fin k × Fin k // p'.1 ≠ p'.2},
          ∑ y : Fin k → Block n with ℓ ∈ y p'.1.1 ∧ ℓ ∈ y p'.1.2, ∏ r : Fin k, ν (y r) := h2
    _ ≤ ∑ _p' : {p' : Fin k × Fin k // p'.1 ≠ p'.2}, p ^ 2 := Finset.sum_le_sum fun p' _ => h3 p'
    _ = (Fintype.card {p' : Fin k × Fin k // p'.1 ≠ p'.2} : ℝ) * p ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg p)
    _ = (p * k) ^ 2 := by ring

/-! ## Example 9: Averaging Function -/

/-- **Example 9**: For `f(x) = (x₁ + ⋯ + xₙ) / n` (`n > 0`), `FC_ε(f, x) ≤ 1 / ε` independently
of `n`, while its deterministic certificate complexity at `0` satisfies
`C_ε(f, 0) > (1 - ε) n`. -/
theorem example9_avg_bounds {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (x : BitString n) :
    let f : BitString n → ℝ := fun y => (weight y : ℝ) / n
    IsBoundedCube f ∧ HasDegreeLe f 1 ∧ fcEpsAt f ε x ≤ 1 / ε ∧
      (n : ℝ) * (1 - ε) < (certEpsAt f ε (fun _ => false) : ℝ) := by
  classical
  intro f
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun y => ⟨div_nonneg (Nat.cast_nonneg _) hnpos.le,
      (div_le_one hnpos).mpr (by exact_mod_cast weight_le_length y)⟩, ?_, ?_, ?_⟩
  · have hf : f = (n : ℝ)⁻¹ • fun y : BitString n => (weight y : ℝ) := by
      funext y; simp [f, div_eq_inv_mul]
    rw [hf]
    exact Submodule.smul_mem _ _ weight_mem_lowDegree
  · by_cases hS : (sensBlocksEps f ε x).Nonempty
    · let π : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
      have hπ_dist : IsProbDistOn π Finset.univ := by
        refine ⟨fun _ => by positivity, ?_, fun _ h => absurd (Finset.mem_univ _) h⟩
        simp [π, hnpos.ne']
      have hπ_cov : IsCoverOn π (sensBlocksEps f ε x) ε := by
        intro B hB
        have hdiff : ε ≤ |(weight (flipBlock B x) : ℝ) / n - (weight x : ℝ) / n| :=
          mem_sensBlocksEps.mp hB
        have hstep : |((weight (flipBlock B x) : ℝ) - (weight x : ℝ))| ≤ (#B : ℝ) := by
          have hw_le (u v : BitString n) :
              (weight u : ℝ) - (weight v : ℝ) ≤ #(Finset.univ.filter fun i => u i ≠ v i) := by
            have hsub : (Finset.univ.filter fun i : Fin n => u i = true) ⊆
                (Finset.univ.filter fun i : Fin n => v i = true) ∪
                  (Finset.univ.filter fun i : Fin n => u i ≠ v i) := by
              intro i hi
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              by_cases hvi : v i = true
              · exact Or.inl hvi
              · exact Or.inr (hi ▸ Ne.symm hvi)
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hc' : (weight u : ℝ) ≤ (weight v : ℝ) +
                (#(Finset.univ.filter fun i => u i ≠ v i) : ℝ) := by
              exact_mod_cast hc
            linarith
          have hflip_sub : (Finset.univ.filter fun i => flipBlock B x i ≠ x i) ⊆ B := by
            intro i hi
            rw [Finset.mem_filter] at hi
            by_contra hiB
            exact hi.2 (flipBlock_apply_of_notMem hiB)
          have hcard_flip : #(Finset.univ.filter fun i => flipBlock B x i ≠ x i) ≤ #B :=
            Finset.card_le_card hflip_sub
          have hsym : (Finset.univ.filter fun i => x i ≠ flipBlock B x i) =
              Finset.univ.filter fun i => flipBlock B x i ≠ x i := by
            ext i; simp [ne_comm]
          rw [abs_le]
          constructor
          · have h1 := hw_le x (flipBlock B x)
            have h2 : (#(Finset.univ.filter fun i => x i ≠ flipBlock B x i) : ℝ) ≤ #B := by
              rw [hsym]; exact_mod_cast hcard_flip
            linarith
          · have h1 := hw_le (flipBlock B x) x
            have h2 : (#(Finset.univ.filter fun i => flipBlock B x i ≠ x i) : ℝ) ≤ #B := by
              exact_mod_cast hcard_flip
            linarith
        have hB_ge : ε * n ≤ (#B : ℝ) := by
          have habs : |((weight (flipBlock B x) : ℝ) - (weight x : ℝ))| / n =
              |(weight (flipBlock B x) : ℝ) / n - (weight x : ℝ) / n| := by
            rw [← sub_div, abs_div, abs_of_pos hnpos]
          have hdiv : ε ≤ (#B : ℝ) / n :=
            hdiff.trans (habs ▸ div_le_div_of_nonneg_right hstep hnpos.le)
          exact (le_div_iff₀ hnpos).mp hdiv
        calc
          ε = (ε * n) / n := by field_simp [hnpos.ne']
          _ ≤ (#B : ℝ) / n := div_le_div_of_nonneg_right hB_ge hnpos.le
          _ = ∑ _i ∈ B, (n : ℝ)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      have hε_le_pC : ε ≤ pCover (sensBlocksEps f ε x) :=
        le_csSup (pCover_bddAbove hS) ⟨π, hπ_dist, hπ_cov⟩
      rw [fcEpsAt_eq_of_nonempty hS, one_div]
      exact inv_anti₀ hε hε_le_pC
    · rw [fcEpsAt_eq_zero hS]
      positivity
  · by_cases hS : (sensBlocksEps f ε (fun _ => false)).Nonempty
    · obtain ⟨I, hI, hI_card⟩ := exists_hittingSet_eq_certEpsAt f hε (fun _ => false)
      rw [← hI_card]
      let B : Block n := Finset.univ \ I
      have hdisj : Disjoint I B := disjoint_sdiff_self_right
      have hBnot : B ∉ sensBlocksEps f ε (fun _ => false) := fun hB => hI B hB hdisj
      rw [mem_sensBlocksEps, not_le] at hBnot
      have hw0 : weight (fun _ : Fin n => false) = 0 := by
        simp [weight]
      have hwB : weight (flipBlock B (fun _ : Fin n => false)) = #B := by
        have hfilt : (Finset.univ.filter fun i =>
            flipBlock B (fun _ : Fin n => false) i = true) = B := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ B
          · rw [flipBlock_apply_of_mem hi]; simp [hi]
          · rw [flipBlock_apply_of_notMem hi]; simp [hi]
        rw [weight, hfilt]
      have hBval : |f (flipBlock B (fun _ => false)) - f (fun _ => false)| = (#B : ℝ) / n := by
        simp only [f, hw0, hwB, Nat.cast_zero, zero_div, sub_zero]
        exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hnpos.le)
      rw [hBval] at hBnot
      have hB_lt : (#B : ℝ) < ε * n := (div_lt_iff₀ hnpos).mp hBnot
      have hcard_sdiff : #B = n - #I := by
        have hcs := Finset.card_sdiff (s := I) (t := (Finset.univ : Finset (Fin n)))
        simpa [B] using hcs
      have hIle : #I ≤ n := (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
      have hIB : (#I : ℝ) + (#B : ℝ) = n := by
        exact_mod_cast (show #I + #B = n by omega)
      linarith
    · have huniv : (Finset.univ : Block n) ∉ sensBlocksEps f ε (fun _ => false) :=
        fun h => hS ⟨Finset.univ, h⟩
      rw [mem_sensBlocksEps, not_le] at huniv
      have hw0 : weight (fun _ : Fin n => false) = 0 := by simp [weight]
      have hwu : weight (flipBlock Finset.univ (fun _ : Fin n => false)) = n := by
        have hfilt : (Finset.univ.filter fun i =>
            flipBlock Finset.univ (fun _ : Fin n => false) i = true) = Finset.univ := by
          ext i
          rw [Finset.mem_filter, flipBlock_apply_of_mem (Finset.mem_univ i)]
          simp
        rw [weight, hfilt, Finset.card_univ, Fintype.card_fin]
      have h1 : (1 : ℝ) < ε := by
        have : (1 : ℝ) = |f (flipBlock Finset.univ (fun _ => false)) - f (fun _ => false)| := by
          simp [f, hw0, hwu, hnpos.ne']
        linarith
      have hneg : (n : ℝ) * (1 - ε) < 0 :=
        mul_neg_of_pos_of_neg hnpos (by linarith)
      exact lt_of_lt_of_le hneg (Nat.cast_nonneg _)

end Papers.lipics_itcs_2023_84
