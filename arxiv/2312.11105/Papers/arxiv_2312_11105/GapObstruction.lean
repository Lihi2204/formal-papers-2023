module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Christian Weiß, "Weak
   Poissonian box correlations of higher order", arXiv:2312.11105 (v2),
   https://arxiv.org/abs/2312.11105. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11105.Defs

import PaperLib.NumberTheory.BracketingCover.Geometry
import Mathlib.NumberTheory.Real.Irrational

/-!
# Gap Obstructions for Higher-Order Weak Poissonian Box Correlations

Existence of finite $\delta$-covers for scaled anchored box families, gap-count obstructions to
$(k, 1)$-Poissonian box correlations and $(2, 1)$-Poissonian pair correlations, and a concrete
counterexample to the zero-gap deduction in Section 3, formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.11105».exists_finite_isDeltaCover_cornerFamily`: existence of a finite
  $\delta$-cover for `cornerFamily (Set.pi Set.univ fun j ↦ Set.Icc 0 (U j))`.
* `Papers.«arxiv-2312.11105».not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostCircleGaps`,
  `Papers.«arxiv-2312.11105».not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostDistIntGaps`,
  `Papers.«arxiv-2312.11105».not_hasPoissonianBoxCorr_of_frequently_hasAtMostCircleGaps`,
  `Papers.«arxiv-2312.11105».not_hasPoissonianBoxCorr_of_frequently_hasAtMostDistIntGaps`:
  finite-gap obstructions to $(k, 1)$-Poissonian box correlations for every $k \ge 2$ in both
  positive-density subset and full-prefix forms.
* `Papers.«arxiv-2312.11105».not_hasPoissonianPairCorr_of_frequently_subset_hasAtMostCircleGaps`,
  `Papers.«arxiv-2312.11105».not_hasPoissonianPairCorr_of_frequently_subset_hasAtMostDistIntGaps`:
  specializations to $k = 2$ (Poissonian pair correlations).
* `Papers.«arxiv-2312.11105».errata_zero_gap_proof_step_counterexample`,
  `Papers.«arxiv-2312.11105».errata_zero_gap_div_N_le_one`: concrete sequence in $[0, 1)$ having
  $M$ equal adjacent sorted pairs on $\{1, \dots, 2M\}$ while `boxCorr x 3 1 0 (2 * M) = 0`, and
  universal upper bound `(1 / N) * boxCorr y 2 1 0 N ≤ 1` alongside a `Z = 2`, `Q_N / N → 1`
  witness in $[0, 1)$.

## Source correspondence

* `main.tex` (`arXiv:2312.11105v2`, Sections 1 and 3):
  - Section 3 ($\delta$-cover construction): `exists_finite_isDeltaCover_cornerFamily`.
  - Sections 1 and 3 (gap-obstruction theorems for $(k, 1)$-Poissonian box correlations and
    Poissonian pair correlations):
    `not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostCircleGaps`,
    `not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostDistIntGaps`,
    `not_hasPoissonianBoxCorr_of_frequently_hasAtMostCircleGaps`,
    `not_hasPoissonianBoxCorr_of_frequently_hasAtMostDistIntGaps`,
    `not_hasPoissonianPairCorr_of_frequently_subset_hasAtMostCircleGaps`,
    `not_hasPoissonianPairCorr_of_frequently_subset_hasAtMostDistIntGaps`.

## Formalization Notes

* In Section 3 of `main.tex` (`arXiv:2312.11105v2`), the zero-gap
  argument claims that having $Q_i \to \infty$ equal adjacent sorted pairs implies
  $\lim_{i \to \infty} \frac{1}{N_i} R_{k, 1}(0, \dots, 0, N_i) = \infty$ and equates this to
  $0$ using $(k, 1)$-Poissonian box correlations (which is only defined for strictly positive
  arguments $s_1, \dots, s_{k-1} > 0$). `errata_zero_gap_proof_step_counterexample` refutes the
  step from $Q_i \to \infty$ to $R_{3, 1}(0, 0, N_i) \to \infty$, while the theorem statements are
  proved unconditionally by analyzing all bounded-gap tuples directly on positive boxes.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2312_11105

/-! ### 1. Finite δ-Covers for Scaled Anchored Box Families -/

/-- Existence of a finite `δ`-cover for the anchored corner family `𝒞(∏ [0, U j])`, constructed
by scaling `NumberTheory.BracketingCover.equidistantGridCover`. -/
theorem exists_finite_isDeltaCover_cornerFamily (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (U : Fin d → ℝ) (hU : ∀ j, 0 ≤ U j) :
    ∃ Γ : Set (Set (Fin d → ℝ)), Set.Finite Γ ∧
      IsDeltaCover δ (cornerFamily (Set.pi Set.univ fun j ↦ Set.Icc 0 (U j))) Γ := by
  classical
  let X : Set (Fin d → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc 0 (U j)
  let Λ : ℝ := NumberTheory.BracketingCover.scaleFactor U
  have hΛ_nonneg : 0 ≤ Λ := NumberTheory.BracketingCover.scaleFactor_nonneg hU
  rcases eq_or_lt_of_le hΛ_nonneg with hΛ0 | hΛpos
  · refine ⟨∅, Set.finite_empty, ?_⟩
    rw [isDeltaCover_def]
    refine ⟨hδ, Set.empty_subset _, fun A hA ↦ ?_⟩
    rw [mem_cornerFamily_iff] at hA
    obtain ⟨x, hxX, rfl⟩ := hA
    have hprod0 : ∏ j : Fin d, U j = 0 := by
      simpa [Λ, NumberTheory.BracketingCover.scaleFactor_def] using hΛ0.symm
    obtain ⟨j₀, -, hj₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hxj₀ : x j₀ ≤ 0 := by
      have hx' := hxX j₀ (Set.mem_univ j₀)
      simpa [hj₀] using hx'.2
    have hAempty : NumberTheory.Discrepancy.axisBox 0 x = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro z hz
      have hzj := NumberTheory.Discrepancy.mem_axisBox.mp hz j₀
      simp only [Set.mem_Ico, Pi.zero_apply] at hzj
      linarith [hzj.1, hzj.2, hxj₀]
    rw [hAempty]
    refine ⟨∅, Set.mem_insert _ _, ∅, Set.mem_insert _ _, le_rfl, le_rfl, ?_, ?_⟩
    · simp
    · simp [hδ.le]
  · have hUpos : ∀ j : Fin d, 0 < U j := fun j ↦ by
      rcases eq_or_lt_of_le (hU j) with hj0 | hjpos
      · exfalso
        have hprod0 : Λ = 0 := by
          rw [show Λ = ∏ i : Fin d, U i from NumberTheory.BracketingCover.scaleFactor_def U]
          exact Finset.prod_eq_zero (Finset.mem_univ j) hj0.symm
        exact hΛpos.ne' hprod0
      · exact hjpos
    let δ' : ℝ := δ / Λ
    have hδ' : 0 < δ' := div_pos hδ hΛpos
    let ℬ := NumberTheory.BracketingCover.equidistantGridCover d δ'
    have hℬ := NumberTheory.BracketingCover.isBracketingCover_equidistantGridCover d hδ'
    let scale := NumberTheory.BracketingCover.coordScale U
    let Γ₀ : Finset (Set (Fin d → ℝ)) :=
      ℬ.biUnion fun p ↦
        {NumberTheory.Discrepancy.axisBox 0 (scale p.1),
          NumberTheory.Discrepancy.axisBox 0 (scale p.2)}
    refine ⟨(Γ₀ : Set (Set (Fin d → ℝ))), Γ₀.finite_toSet, ?_⟩
    rw [isDeltaCover_def]
    refine ⟨hδ, ?_, fun A hA ↦ ?_⟩
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_biUnion] at hA
      obtain ⟨p, hp, hAp⟩ := hA
      have hp' := (NumberTheory.BracketingCover.isBracketingCover_iff.mp hℬ).1 p hp
      have hp1 := (NumberTheory.BracketingCover.isDeltaBracket_iff.mp hp').1
      have hp2 := (NumberTheory.BracketingCover.isDeltaBracket_iff.mp hp').2.1
      rw [Finset.mem_insert, Finset.mem_singleton] at hAp
      rcases hAp with rfl | rfl
      · refine mem_cornerFamily_iff.mpr ⟨scale p.1, fun j _ ↦ ?_, rfl⟩
        have h1j := NumberTheory.BracketingCover.mem_closedUnitCube_iff.mp hp1 j
        dsimp only [scale]
        rw [NumberTheory.BracketingCover.coordScale_apply]
        exact ⟨mul_nonneg (hU j) h1j.1, mul_le_of_le_one_right (hU j) h1j.2⟩
      · refine mem_cornerFamily_iff.mpr ⟨scale p.2, fun j _ ↦ ?_, rfl⟩
        have h2j := NumberTheory.BracketingCover.mem_closedUnitCube_iff.mp hp2 j
        dsimp only [scale]
        rw [NumberTheory.BracketingCover.coordScale_apply]
        exact ⟨mul_nonneg (hU j) h2j.1, mul_le_of_le_one_right (hU j) h2j.2⟩
    · rw [mem_cornerFamily_iff] at hA
      obtain ⟨x, hxX, rfl⟩ := hA
      let z : Fin d → ℝ := fun j ↦ x j / U j
      have hz : z ∈ NumberTheory.BracketingCover.closedUnitCube d := by
        rw [NumberTheory.BracketingCover.mem_closedUnitCube_iff]
        intro j
        have hxj := hxX j (Set.mem_univ j)
        exact ⟨div_nonneg hxj.1 (hU j), (div_le_one (hUpos j)).mpr hxj.2⟩
      obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp
        ((NumberTheory.BracketingCover.isBracketingCover_iff.mp hℬ).2 hz)
      have hzp' := NumberTheory.BracketingCover.mem_closedBox_iff.mp hzp
      have hp' := (NumberTheory.BracketingCover.isBracketingCover_iff.mp hℬ).1 p hp
      have hp_bracket := NumberTheory.BracketingCover.isDeltaBracket_iff.mp hp'
      have h1x : scale p.1 ≤ x := fun j ↦ by
        dsimp only [scale]
        rw [NumberTheory.BracketingCover.coordScale_apply]
        calc U j * p.1 j ≤ U j * z j := mul_le_mul_of_nonneg_left (hzp'.1 j) (hU j)
          _ = x j := mul_div_cancel₀ (x j) (hUpos j).ne'
      have hx2 : x ≤ scale p.2 := fun j ↦ by
        dsimp only [scale]
        rw [NumberTheory.BracketingCover.coordScale_apply]
        calc x j = U j * z j := (mul_div_cancel₀ (x j) (hUpos j).ne').symm
          _ ≤ U j * p.2 j := mul_le_mul_of_nonneg_left (hzp'.2 j) (hU j)
      let U' := NumberTheory.Discrepancy.axisBox 0 (scale p.1)
      let V' := NumberTheory.Discrepancy.axisBox 0 (scale p.2)
      have hU'_mem : U' ∈ insert (∅ : Set (Fin d → ℝ)) (Γ₀ : Set (Set (Fin d → ℝ))) :=
        Set.mem_insert_of_mem _
          (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_insert_self _ _⟩))
      have hV'_mem : V' ∈ insert (∅ : Set (Fin d → ℝ)) (Γ₀ : Set (Set (Fin d → ℝ))) :=
        Set.mem_insert_of_mem _
          (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p, hp,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
      have hU'subA : U' ⊆ NumberTheory.Discrepancy.axisBox 0 x :=
        NumberTheory.BracketingCover.axisBox_mono le_rfl h1x
      have hAsubV' : NumberTheory.Discrepancy.axisBox 0 x ⊆ V' :=
        NumberTheory.BracketingCover.axisBox_mono le_rfl hx2
      have hU'subV' : U' ⊆ V' := hU'subA.trans hAsubV'
      have hV'_ne_top : volume V' ≠ ⊤ := by
        dsimp only [V']
        rw [NumberTheory.Discrepancy.axisBox_def, Real.volume_pi_Ico]
        exact ne_of_lt (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)
      refine ⟨U', hU'_mem, V', hV'_mem, hU'subA, hAsubV',
        ne_of_lt ((measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hV'_ne_top)),
        ?_⟩
      have hU'_ne_top : volume U' ≠ ⊤ :=
        ne_of_lt ((measure_mono hU'subV').trans_lt (lt_top_iff_ne_top.mpr hV'_ne_top))
      have hU'_meas : NullMeasurableSet U' volume :=
        (NumberTheory.Discrepancy.measurableSet_axisBox 0 (scale p.1)).nullMeasurableSet
      rw [measureReal_def, measure_sdiff hU'subV' hU'_meas hU'_ne_top,
        ENNReal.toReal_sub_of_le (measure_mono hU'subV') hV'_ne_top,
        ← measureReal_def, ← measureReal_def]
      have hs1_nonneg : ∀ j, 0 ≤ scale p.1 j := fun j ↦ by
        dsimp only [scale]
        rw [NumberTheory.BracketingCover.coordScale_apply]
        exact mul_nonneg (hU j)
          (NumberTheory.BracketingCover.mem_closedUnitCube_iff.mp hp_bracket.1 j).1
      have hs2_nonneg : ∀ j, 0 ≤ scale p.2 j := fun j ↦ by
        dsimp only [scale]
        rw [NumberTheory.BracketingCover.coordScale_apply]
        exact mul_nonneg (hU j)
          (NumberTheory.BracketingCover.mem_closedUnitCube_iff.mp hp_bracket.2.1 j).1
      rw [NumberTheory.Discrepancy.volume_real_axisBox_zero hs2_nonneg,
        NumberTheory.Discrepancy.volume_real_axisBox_zero hs1_nonneg]
      have hvol :
          (∏ j : Fin d, scale p.2 j) - ∏ j : Fin d, scale p.1 j =
            Λ * NumberTheory.BracketingCover.bracketWeight p.1 p.2 := by
        calc (∏ j : Fin d, scale p.2 j) - ∏ j : Fin d, scale p.1 j
            = NumberTheory.BracketingCover.bracketWeight (scale p.1) (scale p.2) := by
              simp [NumberTheory.BracketingCover.bracketWeight_def,
                NumberTheory.BracketingCover.cornerVolume_def]
          _ = Λ * NumberTheory.BracketingCover.bracketWeight p.1 p.2 :=
              NumberTheory.BracketingCover.bracketWeight_coordScale U p.1 p.2
      rw [hvol]
      calc Λ * NumberTheory.BracketingCover.bracketWeight p.1 p.2
          ≤ Λ * δ' := mul_le_mul_of_nonneg_left hp_bracket.2.2.2 hΛ_nonneg
        _ = δ := mul_div_cancel₀ δ hΛpos.ne'

/-! ### 2. Subsequence Extraction, Multiplicity-Preserving Indexing, and Gap Arithmetic -/

private lemma frequently_exists_finset_mem {α β : Type*} {f : Filter α}
    (s : Finset β) (P : β → α → Prop)
    (h : ∃ᶠ a in f, ∃ b ∈ s, P b a) :
    ∃ b ∈ s, ∃ᶠ a in f, P b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert b s hb ih =>
    have hsplit : ∃ᶠ a in f, P b a ∨ ∃ c ∈ s, P c a := by
      refine h.mono fun a ha ↦ ?_
      rcases ha with ⟨c, hc, hca⟩
      rw [Finset.mem_insert] at hc
      rcases hc with rfl | hcs
      · exact Or.inl hca
      · exact Or.inr ⟨c, hcs, hca⟩
    rcases Filter.frequently_or_distrib.mp hsplit with h1 | h2
    · exact ⟨b, Finset.mem_insert_self b s, h1⟩
    · obtain ⟨c, hcs, hfc⟩ := ih h2
      exact ⟨c, Finset.mem_insert_of_mem hcs, hfc⟩

private lemma tendsto_finset_sum_real {α ι : Type*} {f : Filter α} (s : Finset ι)
    (g : ι → α → ℝ) (L : ι → ℝ)
    (hg : ∀ i ∈ s, Tendsto (g i) f (nhds (L i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, g i a) f (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    have hterm : Tendsto (g i) f (nhds (L i)) := hg i (Finset.mem_insert_self i s)
    have hrest : Tendsto (fun a ↦ ∑ j ∈ s, g j a) f (nhds (∑ j ∈ s, L j)) :=
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hsum := hterm.add hrest
    simpa [Finset.sum_insert hi] using hsum

private lemma exists_subseq_tendsto_atTop_or_nhds (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (a ∘ φ) atTop atTop ∨ ∃ c : ℝ, 0 ≤ c ∧ Tendsto (a ∘ φ) atTop (nhds c)) := by
  classical
  by_cases hbd : ∃ m : ℕ, ∃ U : ℝ, ∀ n ≥ m, a n ≤ U
  · obtain ⟨m, U, hU⟩ := hbd
    let b : ℕ → ℝ := fun t ↦ a (m + t)
    have hb : ∀ t, b t ∈ Set.Icc (0 : ℝ) U := fun t ↦
      ⟨ha (m + t), hU (m + t) (Nat.le_add_right m t)⟩
    obtain ⟨c, hc, ψ, hψ, htend⟩ := isCompact_Icc.isSeqCompact hb
    refine ⟨fun t ↦ m + ψ t, fun t₁ t₂ ht ↦ Nat.add_lt_add_left (hψ ht) m, Or.inr ⟨c, hc.1, ?_⟩⟩
    simpa [Function.comp_def, b] using htend
  · push Not at hbd
    let step : ℕ → ℕ :=
      Nat.rec
        (Classical.choose (hbd 0 0))
        (fun t prev ↦ Classical.choose (hbd (prev + 1) ((t : ℝ) + 1)))
    have hstrict : StrictMono step := by
      refine strictMono_nat_of_lt_succ fun t ↦ ?_
      have hspec := Classical.choose_spec (hbd (step t + 1) ((t : ℝ) + 1))
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (step t)) hspec.1
    have hbound : ∀ t : ℕ, (t : ℝ) ≤ a (step t) := fun t ↦ by
      cases t with
      | zero => simpa using ha (step 0)
      | succ t =>
        have hspec := Classical.choose_spec (hbd (step t + 1) ((t : ℝ) + 1))
        simpa [step, Nat.cast_succ] using hspec.2.le
    refine ⟨step, hstrict, Or.inl ?_⟩
    exact tendsto_atTop_mono hbound tendsto_natCast_atTop_atTop

private lemma exists_subseq_pi_tendsto_atTop_or_nhds :
    ∀ (m : ℕ) (f : ℕ → Fin m → ℝ), (∀ n j, 0 ≤ f n j) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ j : Fin m,
          Tendsto (fun t ↦ f (φ t) j) atTop atTop ∨
            ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun t ↦ f (φ t) j) atTop (nhds c)
  | 0, _, _ => ⟨id, strictMono_id, fun j ↦ Fin.elim0 j⟩
  | m + 1, f, hf => by
    obtain ⟨φ₁, hφ₁, hlast⟩ :=
      exists_subseq_tendsto_atTop_or_nhds (fun n ↦ f n (Fin.last m)) (fun n ↦ hf n (Fin.last m))
    obtain ⟨φ₂, hφ₂, hinit⟩ :=
      exists_subseq_pi_tendsto_atTop_or_nhds m (fun n j ↦ f (φ₁ n) (Fin.castSucc j))
        (fun n j ↦ hf (φ₁ n) (Fin.castSucc j))
    refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun j ↦ ?_⟩
    induction j using Fin.lastCases with
    | cast j₀ => exact hinit j₀
    | last =>
      rcases hlast with htop | ⟨c, hc, hnhds⟩
      · exact Or.inl (htop.comp hφ₂.tendsto_atTop)
      · exact Or.inr ⟨c, hc, hnhds.comp hφ₂.tendsto_atTop⟩

private lemma exists_equiv_sortedPoints (x : ℕ → ℝ) (S : Finset ℕ) :
    ∃ e : Fin S.card ≃ {n : ℕ // n ∈ S},
      ∀ j : Fin S.card, x (e j).1 = sortedPoints x S j := by
  classical
  let f : Fin S.card → ℝ := sortedPoints x S
  let R : Finset ℝ := Finset.univ.image f
  have hxR : ∀ n ∈ S, x n ∈ R := fun n hn ↦ by
    have hpos : 0 < (S.filter fun m ↦ x m = x n).card :=
      Finset.card_pos.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
    rw [← count_sortedPoints_eq x S (x n), Finset.card_pos] at hpos
    obtain ⟨j, hj⟩ := hpos
    rw [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.2⟩
  let g₁ : Fin S.card → R := fun j ↦ ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
  let g₂ : {n : ℕ // n ∈ S} → R := fun n ↦ ⟨x n.1, hxR n.1 n.2⟩
  have hcard : ∀ r : R,
      Fintype.card {j : Fin S.card // g₁ j = r} =
        Fintype.card {n : {n : ℕ // n ∈ S} // g₂ n = r} := fun r ↦ by
    have h1 : Fintype.card {j : Fin S.card // g₁ j = r} =
        (Finset.univ.filter fun j : Fin S.card ↦ f j = r.1).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext j
      simp [g₁, Subtype.ext_iff]
    let Sr : Finset ℕ := S.filter fun m ↦ x m = r.1
    have heq : {n : {n : ℕ // n ∈ S} // g₂ n = r} ≃ {m : ℕ // m ∈ Sr} :=
      { toFun := fun n ↦ ⟨n.1.1, Finset.mem_filter.mpr ⟨n.1.2, congrArg Subtype.val n.2⟩⟩
        invFun := fun m ↦
          ⟨⟨m.1, (Finset.mem_filter.mp m.2).1⟩, Subtype.ext (Finset.mem_filter.mp m.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have h2 : Fintype.card {n : {n : ℕ // n ∈ S} // g₂ n = r} = Sr.card := by
      rw [Fintype.card_congr heq, Fintype.card_coe]
    rw [h1, h2, count_sortedPoints_eq]
  let er : ∀ r : R, {j : Fin S.card // g₁ j = r} ≃ {n : {n : ℕ // n ∈ S} // g₂ n = r} :=
    fun r ↦ Fintype.equivOfCardEq (hcard r)
  let e : Fin S.card ≃ {n : ℕ // n ∈ S} :=
    (Equiv.sigmaFiberEquiv g₁).symm.trans
      ((Equiv.sigmaCongrRight er).trans (Equiv.sigmaFiberEquiv g₂))
  refine ⟨e, fun j ↦ ?_⟩
  have he : g₂ (e j) = g₁ j := by
    dsimp only [e, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
    exact (er (g₁ j) ⟨j, rfl⟩).2
  exact congrArg Subtype.val he

private lemma sortedPoints_bounds {x : ℕ → ℝ} {S : Finset ℕ}
    (hx : ∀ n ∈ S, x n ∈ Set.Ico (0 : ℝ) 1) (j : Fin S.card) :
    sortedPoints x S j ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨n, hn, hyn⟩ := sortedPoints_mem_image x j
  rw [hyn]
  exact hx n hn

private lemma mem_sortedCircleGaps_bounds {x : ℕ → ℝ} {S : Finset ℕ}
    (hx : ∀ n ∈ S, x n ∈ Set.Ico (0 : ℝ) 1) {g : ℝ} (hg : g ∈ sortedCircleGaps x S) :
    0 ≤ g ∧ g ≤ 1 := by
  rw [sortedCircleGaps_def] at hg
  split_ifs at hg with hM
  · simp at hg
  · rw [Finset.mem_image] at hg
    obtain ⟨j, -, rfl⟩ := hg
    split_ifs with hj
    · have hmono : sortedPoints x S j ≤ sortedPoints x S ⟨j.val + 1, hj⟩ :=
        monotone_sortedPoints x S (Fin.le_def.mpr (Nat.le_succ j.val))
      have hb1 := sortedPoints_bounds hx j
      have hb2 := sortedPoints_bounds hx ⟨j.val + 1, hj⟩
      exact ⟨sub_nonneg.mpr hmono, by linarith [hb1.1, hb2.2]⟩
    · have hmono : sortedPoints x S ⟨0, Nat.pos_of_ne_zero hM⟩ ≤ sortedPoints x S j :=
        monotone_sortedPoints x S (Fin.le_def.mpr (Nat.zero_le j.val))
      have hb0 := sortedPoints_bounds hx ⟨0, Nat.pos_of_ne_zero hM⟩
      have hb1 := sortedPoints_bounds hx j
      exact ⟨by linarith [hb0.1, hb1.2], by linarith [hmono]⟩

private lemma sub_eq_sum_range {m : ℕ} (y : Fin m → ℝ) (a b : ℕ) (hb : a + b < m) :
    y ⟨a + b, hb⟩ - y ⟨a, by omega⟩ =
      ∑ r ∈ Finset.range b,
        ((if h1 : a + r + 1 < m then y ⟨a + r + 1, h1⟩ else 0) -
          (if h0 : a + r < m then y ⟨a + r, h0⟩ else 0)) := by
  let g : ℕ → ℝ := fun j ↦ if hj : a + j < m then y ⟨a + j, hj⟩ else 0
  have htel := Finset.sum_range_sub g b
  have hg_b : g b = y ⟨a + b, hb⟩ := dite_eq_left hb
  have hg_0 : g 0 = y ⟨a, by omega⟩ := dite_eq_left (by omega : a + 0 < m)
  rw [hg_b, hg_0] at htel
  rw [← htel]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  dsimp only [g]
  rw [dite_eq_left (by omega : a + (r + 1) < m), dite_eq_left (by omega : a + r < m),
    dite_eq_left (by omega : a + r + 1 < m)]
  have hidx : (⟨a + (r + 1), by omega⟩ : Fin m) = ⟨a + r + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx]

private lemma distInt_eq_self_of_nonneg_of_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.distInt t = t := by
  have hle : Real.distInt t ≤ t := by
    simpa [abs_of_nonneg ht0] using Real.distInt_le_abs_sub_int t 0
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq t
  have hge : t ≤ Real.distInt t := by
    rw [hm]
    rcases Int.lt_trichotomy m 0 with hm0 | rfl | hm0
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp [abs_of_nonneg ht0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      rw [abs_of_nonpos (by linarith)]
      linarith
  exact le_antisymm hle hge

private lemma boxCorr_one_eq_card_div (x : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin (k - 1) → ℝ) (N : ℕ) :
    boxCorr x k 1 s N =
      ((@Finset.filter (Fin k → ℕ)
        (fun i ↦ ∀ l : Fin (k - 1),
          Real.distInt (x (i ⟨l.val, by omega⟩) - x (i ⟨k - 1, by omega⟩)) ≤ s l / (N : ℝ))
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset k N)).card : ℝ) / (N : ℝ) := by
  rw [boxCorr_of_pos x (by omega : 1 ≤ k) 1 s N]
  have hexp : (k : ℝ) - ((k - 1 : ℕ) : ℝ) * 1 = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    ring
  rw [Real.rpow_one, hexp, Real.rpow_one]

/-! ### 3. General Finite-Gap Obstruction Theorems -/

private lemma blockCount_div_tendsto_zero_of_large {k : ℕ} (hk : 2 ≤ k) {Z' : ℕ}
    {N M : ℕ → ℕ} (hN_pos : ∀ i, 0 < N i) (hM_ge : ∀ i, k ≤ M i)
    {y : ∀ i, Fin (M i) → ℝ}
    (hy_mono : ∀ i, Monotone (y i))
    (hy_bounds : ∀ i (j : Fin (M i)), y i j ∈ Set.Ico (0 : ℝ) 1)
    {d : ℕ → Fin Z' → ℝ} {nvec : ∀ i, Fin (M i - k + 1) → Fin (k - 1) → Fin Z'}
    (hgap : ∀ i (m : Fin (M i - k + 1)) (r : Fin (k - 1)),
      d i (nvec i m r) =
        y i ⟨m.val + r.val + 1, by
          have hm := m.isLt; have hr := r.isLt; have hMk := hM_ge i; omega⟩ -
        y i ⟨m.val + r.val, by
          have hm := m.isLt; have hr := r.isLt; have hMk := hM_ge i; omega⟩)
    {nv : Fin (k - 1) → Fin Z'} {r₀ : Fin (k - 1)}
    (hr₀ : Tendsto (fun i ↦ (N i : ℝ) * d i (nv r₀)) atTop atTop) :
    Tendsto
      (fun i ↦
        ((Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv).card : ℝ) /
          (N i : ℝ))
      atTop (nhds 0) := by
  have hle_one : ∀ i,
      ((Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv).card : ℝ) *
        d i (nv r₀) ≤ 1 := fun i ↦ by
    let A := Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv
    have hMi : 1 ≤ M i := by have := hM_ge i; omega
    let g : ℕ → ℝ := fun j ↦
      if hj : j < M i then y i ⟨j, hj⟩ else y i ⟨M i - 1, by omega⟩
    have hsumA : (A.card : ℝ) * d i (nv r₀) =
        ∑ m ∈ A,
          (y i ⟨m.val + r₀.val + 1, by
              have hm := m.isLt; have hr := r₀.isLt; have hMk := hM_ge i; omega⟩ -
            y i ⟨m.val + r₀.val, by
              have hm := m.isLt; have hr := r₀.isLt; have hMk := hM_ge i; omega⟩) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_filter] at hm
      rw [← hm.2, hgap i m r₀]
    have hsum_le :
        (∑ m ∈ A,
          (y i ⟨m.val + r₀.val + 1, by
              have hm := m.isLt; have hr := r₀.isLt; have hMk := hM_ge i; omega⟩ -
            y i ⟨m.val + r₀.val, by
              have hm := m.isLt; have hr := r₀.isLt; have hMk := hM_ge i; omega⟩)) ≤
          ∑ j ∈ Finset.range (M i - 1), (g (j + 1) - g j) := by
      let φ : Fin (M i - k + 1) → ℕ := fun m ↦ m.val + r₀.val
      have hφ_inj : Function.Injective φ := fun m₁ m₂ hm ↦ by
        ext
        dsimp only [φ] at hm
        omega
      have himg : A.image φ ⊆ Finset.range (M i - 1) := by
        intro j hj
        rw [Finset.mem_image] at hj
        obtain ⟨m, _, rfl⟩ := hj
        rw [Finset.mem_range]
        dsimp only [φ]
        have hm_lt : m.val < M i - k + 1 := m.isLt
        have hr_lt : r₀.val < k - 1 := r₀.isLt
        have hMk : k ≤ M i := hM_ge i
        omega
      have hrewrite :
          ∑ m ∈ A,
            (y i ⟨m.val + r₀.val + 1, by
                have hm := m.isLt; have hr := r₀.isLt; have hMk := hM_ge i; omega⟩ -
              y i ⟨m.val + r₀.val, by
                have hm := m.isLt; have hr := r₀.isLt; have hMk := hM_ge i; omega⟩) =
            ∑ j ∈ A.image φ, (g (j + 1) - g j) := by
        rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ hφ_inj h)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm_lt : m.val < M i - k + 1 := m.isLt
        have hr_lt : r₀.val < k - 1 := r₀.isLt
        have hMk : k ≤ M i := hM_ge i
        have h1 : φ m + 1 < M i := by dsimp only [φ]; omega
        have h2 : φ m < M i := by dsimp only [φ]; omega
        simp [g, φ, h1, h2]
      rw [hrewrite]
      refine Finset.sum_le_sum_of_subset_of_nonneg himg fun j hj _ ↦ ?_
      rw [Finset.mem_range] at hj
      have hj1 : j + 1 < M i := by omega
      have hj0 : j < M i := by omega
      simp only [g, hj1, hj0, ↓reduceDIte, sub_nonneg]
      exact hy_mono i (Fin.le_def.mpr (Nat.le_succ j))
    have htel : ∑ j ∈ Finset.range (M i - 1), (g (j + 1) - g j) = g (M i - 1) - g 0 :=
      Finset.sum_range_sub g (M i - 1)
    have hgt : g (M i - 1) - g 0 ≤ 1 := by
      have hMk : 0 < M i := by omega
      have hlast : M i - 1 < M i := by omega
      simp only [g, hlast, hMk, ↓reduceDIte]
      linarith [(hy_bounds i ⟨M i - 1, hlast⟩).2, (hy_bounds i ⟨0, hMk⟩).1]
    linarith
  have hzero : Tendsto (fun i ↦ 1 / ((N i : ℝ) * d i (nv r₀))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hr₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · exact Eventually.of_forall fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hev : ∀ᶠ i in atTop, 0 < (N i : ℝ) * d i (nv r₀) :=
      hr₀.eventually (eventually_gt_atTop 0)
    filter_upwards [hev] with i hi
    have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN_pos i)
    rw [div_le_div_iff₀ hNi hi, one_mul]
    calc ((Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv).card : ℝ) *
          ((N i : ℝ) * d i (nv r₀))
        = (N i : ℝ) *
            (((Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv).card : ℝ) *
              d i (nv r₀)) := by ring
      _ ≤ (N i : ℝ) * 1 := mul_le_mul_of_nonneg_left (hle_one i) hNi.le
      _ = (N i : ℝ) := mul_one _

private lemma blockCount_div_tendsto_zero_of_bounded {x : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hBox : HasPoissonianBoxCorr x k 1) {Z' : ℕ}
    {N : ℕ → ℕ} {S : ℕ → Finset ℕ} {M : ℕ → ℕ}
    (hS_sub : ∀ i, S i ⊆ Finset.Icc 1 (N i))
    (hM_eq : ∀ i, M i = (S i).card)
    (hN_pos : ∀ i, 0 < N i) (hM_ge : ∀ i, k ≤ M i)
    (hN_top : Tendsto N atTop atTop)
    {y : ∀ i, Fin (M i) → ℝ}
    (hy_eq : ∀ i, y i = fun j ↦ sortedPoints x (S i) ⟨j.val, by rw [← hM_eq i]; exact j.isLt⟩)
    {d : ℕ → Fin Z' → ℝ} {nvec : ∀ i, Fin (M i - k + 1) → Fin (k - 1) → Fin Z'}
    (hgap : ∀ i (m : Fin (M i - k + 1)) (r : Fin (k - 1)),
      d i (nvec i m r) =
        y i ⟨m.val + r.val + 1, by
          have hm := m.isLt; have hr := r.isLt; have hMk := hM_ge i; omega⟩ -
        y i ⟨m.val + r.val, by
          have hm := m.isLt; have hr := r.isLt; have hMk := hM_ge i; omega⟩)
    (hd_nonneg : ∀ i j, 0 ≤ d i j)
    {nv : Fin (k - 1) → Fin Z'} {c : Fin (k - 1) → ℝ}
    (hc_nonneg : ∀ r, 0 ≤ c r)
    (hc_tend : ∀ r, Tendsto (fun i ↦ (N i : ℝ) * d i (nv r)) atTop (nhds (c r))) :
    Tendsto
      (fun i ↦
        ((Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv).card : ℝ) /
          (N i : ℝ))
      atTop (nhds 0) := by
  classical
  let chat : Fin (k - 1) → ℝ := fun l ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ r.val ≤ l.val), c r
  let gapSum : ℕ → Fin (k - 1) → ℝ := fun i l ↦
    ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ r.val ≤ l.val), d i (nv r)
  have hchat_nonneg : ∀ l, 0 ≤ chat l := fun l ↦
    Finset.sum_nonneg fun r _ ↦ hc_nonneg r
  have hgapSum_nonneg : ∀ i l, 0 ≤ gapSum i l := fun i l ↦
    Finset.sum_nonneg fun r _ ↦ hd_nonneg i (nv r)
  have hgapSum_tend : ∀ l, Tendsto (fun i ↦ (N i : ℝ) * gapSum i l) atTop (nhds (chat l)) := by
    intro l
    have heq : (fun i ↦ (N i : ℝ) * gapSum i l) =
        fun i ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ r.val ≤ l.val),
          (N i : ℝ) * d i (nv r) := by
      ext i
      simp [gapSum, Finset.mul_sum]
    rw [heq]
    exact tendsto_finset_sum_real _ _ _ fun r _ ↦ hc_tend r
  have hgapSum_zero : ∀ l, Tendsto (fun i ↦ gapSum i l) atTop (nhds 0) := by
    intro l
    have hinv : Tendsto (fun i ↦ ((N i : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN_top)
    have hprod := (hgapSum_tend l).mul hinv
    rw [mul_zero] at hprod
    refine hprod.congr' (Eventually.of_forall fun i ↦ ?_)
    have hNi : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN_pos i).ne'
    dsimp only
    rw [mul_assoc, mul_comm (gapSum i l), ← mul_assoc, mul_inv_cancel₀ hNi, one_mul]
  have hgapSum_half : ∀ᶠ i in atTop, ∀ l : Fin (k - 1), gapSum i l ≤ 1 / 2 := by
    rw [eventually_all]
    intro l
    exact (hgapSum_zero l).eventually (ge_mem_nhds (by norm_num))
  have htuple : ∀ i, ∃ tOf : Fin (M i - k + 1) → Fin k → ℕ,
      Function.Injective tOf ∧
      (∀ m, tOf m ∈ distinctTupleFinset k (N i)) ∧
      (∀ m, nvec i m = nv → ∀ l : Fin (k - 1),
        x (tOf m ⟨l.val, by have hl := l.isLt; omega⟩) -
          x (tOf m ⟨k - 1, by omega⟩) = gapSum i l) := by
    intro i
    obtain ⟨e, he⟩ := exists_equiv_sortedPoints x (S i)
    let e' : Fin (M i) ≃ {n : ℕ // n ∈ S i} :=
      (Fin.castOrderIso (hM_eq i)).toEquiv.trans e
    have he' : ∀ j : Fin (M i), x (e' j).1 = y i j := fun j ↦ by
      rw [hy_eq i]
      exact he ⟨j.val, by rw [← hM_eq i]; exact j.isLt⟩
    let tOf : Fin (M i - k + 1) → Fin k → ℕ := fun m r ↦
      if hr : r.val + 1 < k then
        (e' ⟨m.val + r.val + 1, by
          have hm := m.isLt; have hMk := hM_ge i; omega⟩).1
      else
        (e' ⟨m.val, by
          have hm := m.isLt; have hMk := hM_ge i; omega⟩).1
    refine ⟨tOf, ?_, ?_, ?_⟩
    · intro m₁ m₂ hm
      have hlast := congrFun hm ⟨k - 1, by omega⟩
      simp only [tOf, dite_eq_right (by omega : ¬ ((k - 1) + 1 < k))] at hlast
      have hsub := e'.injective (Subtype.ext hlast)
      ext
      simpa using congrArg Fin.val hsub
    · intro m
      rw [mem_distinctTupleFinset]
      refine ⟨fun r ↦ ?_, fun r₁ r₂ hrr ↦ ?_⟩
      · dsimp only [tOf]
        split_ifs
        · exact Finset.mem_Icc.mp (hS_sub i (e' _).2)
        · exact Finset.mem_Icc.mp (hS_sub i (e' _).2)
      · dsimp only [tOf] at hrr
        split_ifs at hrr with h1 h2
        · have hinj := congrArg Fin.val (e'.injective (Subtype.ext hrr))
          ext
          dsimp only at hinj
          omega
        · have hinj := congrArg Fin.val (e'.injective (Subtype.ext hrr))
          dsimp only at hinj
          omega
        · have hinj := congrArg Fin.val (e'.injective (Subtype.ext hrr))
          dsimp only at hinj
          omega
        · ext
          omega
    · intro m hmnv l
      have hl_lt : l.val + 1 < k := by have hl := l.isLt; omega
      have h1 : tOf m ⟨l.val, by have hl := l.isLt; omega⟩ =
          (e' ⟨m.val + l.val + 1, by
            have hm := m.isLt; have hl := l.isLt; have hMk := hM_ge i; omega⟩).1 := by
        dsimp only [tOf]
        exact dite_eq_left hl_lt
      have h2 : tOf m ⟨k - 1, by omega⟩ =
          (e' ⟨m.val, by
            have hm := m.isLt; have hMk := hM_ge i; omega⟩).1 := by
        dsimp only [tOf]
        exact dite_eq_right (by omega : ¬ ((k - 1) + 1 < k))
      rw [h1, h2, he', he']
      have hsum := sub_eq_sum_range (y i) m.val (l.val + 1)
        (by have hm := m.isLt; have hl := l.isLt; have hMk := hM_ge i; omega)
      have hidx : (⟨m.val + (l.val + 1), by
          have hm := m.isLt; have hl := l.isLt; have hMk := hM_ge i; omega⟩ : Fin (M i)) =
          ⟨m.val + l.val + 1, by
            have hm := m.isLt; have hl := l.isLt; have hMk := hM_ge i; omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← hidx, hsum]
      dsimp only [gapSum]
      refine Finset.sum_bij
        (fun r hr ↦ ⟨r, by rw [Finset.mem_range] at hr; have hl := l.isLt; omega⟩) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro r₁ _ r₂ _ h
        exact congrArg Fin.val h
      · intro r hr
        rw [Finset.mem_filter] at hr
        exact ⟨r.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
      · intro r hr
        rw [Finset.mem_range] at hr
        have h1' : m.val + r + 1 < M i := by
          have hm := m.isLt; have hl := l.isLt; have hMk := hM_ge i; omega
        have h0' : m.val + r < M i := by omega
        simp only [dite_eq_left h1', dite_eq_left h0']
        rw [← hmnv, hgap i m ⟨r, by have hl := l.isLt; omega⟩]
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [Real.dist_eq, sub_zero]
  have hev_nonneg : ∀ᶠ i in atTop,
      0 ≤ ((Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv).card : ℝ) /
        (N i : ℝ) :=
    Eventually.of_forall fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hev_lt : ∀ᶠ i in atTop,
      ((Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv).card : ℝ) /
        (N i : ℝ) < ε := by
    by_cases hzero : ∃ l₀ : Fin (k - 1), chat l₀ = 0
    · obtain ⟨l₀, hl₀⟩ := hzero
      let C : ℝ := ∏ l ∈ Finset.univ.erase l₀, 2 * (chat l + 1)
      have hC_nonneg : 0 ≤ C := Finset.prod_nonneg fun l _ ↦ by linarith [hchat_nonneg l]
      let η : ℝ := min 1 (ε / (2 * (2 * C + 1)))
      have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by linarith))
      have hη_le_one : η ≤ 1 := min_le_left _ _
      let b : Fin (k - 1) → ℝ := fun l ↦ if chat l = 0 then η else chat l + η
      have hb_pos : ∀ l, 0 < b l := fun l ↦ by
        dsimp only [b]
        split_ifs
        · exact hη_pos
        · linarith [hchat_nonneg l]
      have hprod_lt : (∏ l : Fin (k - 1), 2 * b l) < ε := by
        have hsplit := Finset.mul_prod_erase Finset.univ (fun l ↦ 2 * b l) (Finset.mem_univ l₀)
        have hb0 : 2 * b l₀ = 2 * η := by simp [b, hl₀]
        have hprod_le : (∏ l ∈ Finset.univ.erase l₀, 2 * b l) ≤ C := by
          refine Finset.prod_le_prod₀ (fun l _ ↦ mul_nonneg zero_le_two (hb_pos l).le) fun l _ ↦ ?_
          dsimp only [b]
          split_ifs with hl
          · linarith [hchat_nonneg l, hη_le_one]
          · linarith [hη_le_one]
        calc (∏ l : Fin (k - 1), 2 * b l)
            = (2 * b l₀) * ∏ l ∈ Finset.univ.erase l₀, 2 * b l := hsplit.symm
          _ ≤ (2 * η) * C := by
              rw [hb0]
              exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = (2 * C) * η := by ring
          _ ≤ (2 * C) * (ε / (2 * (2 * C + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ < ε := by
              rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
              nlinarith
      have hb_tend : Tendsto (fun i ↦ boxCorr x k 1 b (N i)) atTop
          (nhds (∏ l : Fin (k - 1), 2 * b l)) :=
        (hasPoissonianBoxCorr_def x k 1 ▸ hBox) b hb_pos |>.comp hN_top
      have hev_box : ∀ᶠ i in atTop, boxCorr x k 1 b (N i) < ε :=
        hb_tend.eventually (gt_mem_nhds hprod_lt)
      have hev_upper : ∀ᶠ i in atTop, ∀ l : Fin (k - 1), (N i : ℝ) * gapSum i l ≤ b l := by
        rw [eventually_all]
        intro l
        have hlt : chat l < b l := by
          dsimp only [b]
          split_ifs with hl
          · linarith
          · linarith
        exact ((hgapSum_tend l).eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
      filter_upwards [hgapSum_half, hev_upper, hev_box] with i hhalf hup hbox_i
      obtain ⟨tOf, htOf_inj, htOf_mem, htOf_diff⟩ := htuple i
      let A := Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv
      let Fb := @Finset.filter (Fin k → ℕ)
        (fun t ↦ ∀ l : Fin (k - 1),
          Real.distInt (x (t ⟨l.val, by omega⟩) - x (t ⟨k - 1, by omega⟩)) ≤ b l / (N i : ℝ))
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset k (N i))
      have hcard_le : A.card ≤ Fb.card := by
        refine Finset.card_le_card_of_injOn tOf (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ htOf_inj h)
        rw [Finset.mem_coe] at hm ⊢
        rw [Finset.mem_filter] at hm
        rw [show Fb = _ from rfl, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _]
        refine ⟨htOf_mem m, fun l ↦ ?_⟩
        rw [htOf_diff m hm.2 l, distInt_eq_self_of_nonneg_of_le_half (hgapSum_nonneg i l) (hhalf l)]
        exact (le_div_iff₀ (Nat.cast_pos.mpr (hN_pos i))).mpr (by simpa [mul_comm] using hup l)
      have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN_pos i)
      calc (A.card : ℝ) / (N i : ℝ)
          ≤ (Fb.card : ℝ) / (N i : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hNi.le
        _ = boxCorr x k 1 b (N i) := (boxCorr_one_eq_card_div x hk b (N i)).symm
        _ < ε := hbox_i
    · push Not at hzero
      have hchat_pos : ∀ l : Fin (k - 1), 0 < chat l := fun l ↦
        lt_of_le_of_ne (hchat_nonneg l) (Ne.symm (hzero l))
      have hne_fin : (Finset.univ : Finset (Fin (k - 1))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let η₀ : ℝ := (Finset.univ : Finset (Fin (k - 1))).inf' hne_fin chat
      have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hne_fin).mpr fun l _ ↦ hchat_pos l
      have hη₀_le : ∀ l : Fin (k - 1), η₀ ≤ chat l := fun l ↦
        Finset.inf'_le chat (Finset.mem_univ l)
      let diffProd : ℝ → ℝ := fun η ↦
        (∏ l : Fin (k - 1), 2 * (chat l + η)) - ∏ l : Fin (k - 1), 2 * (chat l - η)
      have hcont : Continuous diffProd := by fun_prop
      have hzero0 : diffProd 0 = 0 := by simp [diffProd]
      have hlim : Tendsto diffProd (nhds 0) (nhds 0) := by
        have h := hcont.continuousAt.tendsto (x := (0 : ℝ))
        rwa [hzero0] at h
      have hsmall : ∀ᶠ η in nhds (0 : ℝ), diffProd η < ε / 2 :=
        hlim.eventually (gt_mem_nhds (by linarith))
      rw [Metric.eventually_nhds_iff] at hsmall
      obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ := hsmall
      let η : ℝ := min (η₀ / 2) (δ₀ / 2)
      have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
      have hη_lt_η₀ : η < η₀ := (min_le_left _ _).trans_lt (by linarith)
      have hdiff_lt : diffProd η < ε / 2 := hδ₀_spec (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
        exact (min_le_right _ _).trans_lt (by linarith))
      let a : Fin (k - 1) → ℝ := fun l ↦ chat l - η
      let b : Fin (k - 1) → ℝ := fun l ↦ chat l + η
      have ha_pos : ∀ l, 0 < a l := fun l ↦ by linarith [hη_lt_η₀, hη₀_le l]
      have hb_pos : ∀ l, 0 < b l := fun l ↦ by linarith [ha_pos l, hη_pos]
      have hab : ∀ l, a l ≤ b l := fun l ↦ by linarith [hη_pos]
      have hbox_tend : Tendsto (fun i ↦ boxCorr x k 1 b (N i) - boxCorr x k 1 a (N i)) atTop
          (nhds (diffProd η)) := by
        have hb_tend := (hasPoissonianBoxCorr_def x k 1 ▸ hBox) b hb_pos |>.comp hN_top
        have ha_tend := (hasPoissonianBoxCorr_def x k 1 ▸ hBox) a ha_pos |>.comp hN_top
        exact hb_tend.sub ha_tend
      have hev_box : ∀ᶠ i in atTop, boxCorr x k 1 b (N i) - boxCorr x k 1 a (N i) < ε :=
        hbox_tend.eventually (gt_mem_nhds (by linarith))
      have hev_lower : ∀ᶠ i in atTop, ∀ l : Fin (k - 1), a l < (N i : ℝ) * gapSum i l := by
        rw [eventually_all]
        intro l
        exact (hgapSum_tend l).eventually (lt_mem_nhds (by dsimp [a]; linarith))
      have hev_upper : ∀ᶠ i in atTop, ∀ l : Fin (k - 1), (N i : ℝ) * gapSum i l ≤ b l := by
        rw [eventually_all]
        intro l
        have hlt : chat l < b l := by dsimp only [b]; linarith
        exact ((hgapSum_tend l).eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
      filter_upwards [hgapSum_half, hev_lower, hev_upper, hev_box] with i hhalf hlo hup hbox_i
      obtain ⟨tOf, htOf_inj, htOf_mem, htOf_diff⟩ := htuple i
      let A := Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv
      let Fa := @Finset.filter (Fin k → ℕ)
        (fun t ↦ ∀ l : Fin (k - 1),
          Real.distInt (x (t ⟨l.val, by omega⟩) - x (t ⟨k - 1, by omega⟩)) ≤ a l / (N i : ℝ))
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset k (N i))
      let Fb := @Finset.filter (Fin k → ℕ)
        (fun t ↦ ∀ l : Fin (k - 1),
          Real.distInt (x (t ⟨l.val, by omega⟩) - x (t ⟨k - 1, by omega⟩)) ≤ b l / (N i : ℝ))
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset k (N i))
      have hFa_sub_Fb : Fa ⊆ Fb := by
        intro t ht
        change t ∈ Fa at ht
        rw [show Fa = _ from rfl, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _]
          at ht
        rw [show Fb = _ from rfl, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _]
        exact ⟨ht.1, fun l ↦ (ht.2 l).trans
          (div_le_div_of_nonneg_right (hab l) (Nat.cast_nonneg (N i)))⟩
      have hcard_le : A.card ≤ (Fb \ Fa).card := by
        refine Finset.card_le_card_of_injOn tOf (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ htOf_inj h)
        rw [Finset.mem_coe] at hm ⊢
        rw [Finset.mem_filter] at hm
        rw [Finset.mem_sdiff]
        refine ⟨?_, fun hfa ↦ ?_⟩
        · rw [show Fb = _ from rfl, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _]
          refine ⟨htOf_mem m, fun l ↦ ?_⟩
          rw [htOf_diff m hm.2 l,
            distInt_eq_self_of_nonneg_of_le_half (hgapSum_nonneg i l) (hhalf l)]
          exact (le_div_iff₀ (Nat.cast_pos.mpr (hN_pos i))).mpr (by simpa [mul_comm] using hup l)
        · change tOf m ∈ Fa at hfa
          rw [show Fa = _ from rfl, @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _]
            at hfa
          let l₀ : Fin (k - 1) := ⟨0, by omega⟩
          have hbad := hfa.2 l₀
          rw [htOf_diff m hm.2 l₀,
            distInt_eq_self_of_nonneg_of_le_half (hgapSum_nonneg i l₀) (hhalf l₀)] at hbad
          have hgood : a l₀ / (N i : ℝ) < gapSum i l₀ :=
            (div_lt_iff₀ (Nat.cast_pos.mpr (hN_pos i))).mpr (by simpa [mul_comm] using hlo l₀)
          linarith
      have hcard_sdiff : ((Fb \ Fa).card : ℝ) = (Fb.card : ℝ) - (Fa.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hFa_sub_Fb, Nat.cast_sub (Finset.card_le_card hFa_sub_Fb)]
      have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN_pos i)
      calc (A.card : ℝ) / (N i : ℝ)
          ≤ ((Fb \ Fa).card : ℝ) / (N i : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hNi.le
        _ = (Fb.card : ℝ) / (N i : ℝ) - (Fa.card : ℝ) / (N i : ℝ) := by
            rw [hcard_sdiff, sub_div]
        _ = boxCorr x k 1 b (N i) - boxCorr x k 1 a (N i) := by
            rw [boxCorr_one_eq_card_div x hk b (N i),
              boxCorr_one_eq_card_div x hk a (N i)]
        _ < ε := hbox_i
  filter_upwards [hev_nonneg, hev_lt] with i h0 h1
  rw [abs_of_nonneg h0]
  exact h1

/-- General positive-density subset finite-gap obstruction: if `x : ℕ → ℝ` takes values in
`[0, 1)` and infinitely many prefixes `{1, ..., N}` admit subsets `S ⊆ {1, ..., N}` of density
`|S| ≥ γ N` (`γ > 0`) having at most `Z` distinct circular arc gap lengths, then `x` does not
have `(k, 1)`-Poissonian box correlations for any `k ≥ 2`. -/
theorem not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostCircleGaps
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    (hgap : ∃ Z : ℕ, ∃ γ : ℝ, 0 < γ ∧
      ∃ᶠ (N : ℕ) in Filter.atTop, ∃ S ⊆ Finset.Icc 1 N,
        γ * (N : ℝ) ≤ (S.card : ℝ) ∧ HasAtMostCircleGaps x S Z)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasPoissonianBoxCorr x k 1 := by
  classical
  intro hBox
  obtain ⟨Z, γ, hγ, hfreq⟩ := hgap
  have hfreq_fin : ∃ᶠ (N : ℕ) in atTop, ∃ z ∈ Finset.range (Z + 1),
      ∃ S ⊆ Finset.Icc 1 N, γ * (N : ℝ) ≤ (S.card : ℝ) ∧ (sortedCircleGaps x S).card = z := by
    refine hfreq.mono fun N ⟨S, hS, hcard, hZ⟩ ↦ ?_
    rw [hasAtMostCircleGaps_def] at hZ
    exact ⟨(sortedCircleGaps x S).card, Finset.mem_range.mpr (Nat.lt_succ_of_le hZ),
      S, hS, hcard, rfl⟩
  obtain ⟨Z', _, hfreq'⟩ := frequently_exists_finset_mem (Finset.range (Z + 1))
    (fun z (N : ℕ) ↦
      ∃ S ⊆ Finset.Icc 1 N, γ * (N : ℝ) ≤ (S.card : ℝ) ∧ (sortedCircleGaps x S).card = z)
    hfreq_fin
  rw [Filter.frequently_atTop] at hfreq'
  let N_min : ℕ := max 1 ⌈(k : ℝ) / γ⌉₊
  let step : ℕ → {N : ℕ // ∃ S ⊆ Finset.Icc 1 N,
      γ * (N : ℝ) ≤ (S.card : ℝ) ∧ (sortedCircleGaps x S).card = Z'} :=
    Nat.rec
      ⟨Classical.choose (hfreq' N_min), (Classical.choose_spec (hfreq' N_min)).2⟩
      (fun _ prev ↦
        ⟨Classical.choose (hfreq' (prev.1 + 1)),
          (Classical.choose_spec (hfreq' (prev.1 + 1))).2⟩)
  let N₀ : ℕ → ℕ := fun i ↦ (step i).1
  let S₀ : ℕ → Finset ℕ := fun i ↦ Classical.choose (step i).2
  have hN₀_strict : StrictMono N₀ := by
    refine strictMono_nat_of_lt_succ fun i ↦ ?_
    have hspec := (Classical.choose_spec (hfreq' ((step i).1 + 1))).1
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hspec
  have hN₀_ge : ∀ i, N_min ≤ N₀ i := fun i ↦ by
    have h0 : N_min ≤ N₀ 0 := (Classical.choose_spec (hfreq' N_min)).1
    cases i with
    | zero => exact h0
    | succ i => exact h0.trans (hN₀_strict (Nat.zero_lt_succ i)).le
  have hS₀_spec : ∀ i, S₀ i ⊆ Finset.Icc 1 (N₀ i) ∧
      γ * (N₀ i : ℝ) ≤ ((S₀ i).card : ℝ) ∧ (sortedCircleGaps x (S₀ i)).card = Z' :=
    fun i ↦ Classical.choose_spec (step i).2
  let d₀ : ∀ i, Fin Z' → ℝ := fun i j ↦
    (sortedCircleGaps x (S₀ i)).orderEmbOfFin (hS₀_spec i).2.2 j
  have hd₀_nonneg : ∀ i j, 0 ≤ (N₀ i : ℝ) * d₀ i j := fun i j ↦ by
    have hmem : d₀ i j ∈ sortedCircleGaps x (S₀ i) :=
      Finset.orderEmbOfFin_mem (sortedCircleGaps x (S₀ i)) (hS₀_spec i).2.2 j
    exact mul_nonneg (Nat.cast_nonneg _)
      (mem_sortedCircleGaps_bounds (fun n _ ↦ hx n) hmem).1
  obtain ⟨φ, hφ_strict, hφ_dich⟩ :=
    exists_subseq_pi_tendsto_atTop_or_nhds Z' (fun i j ↦ (N₀ i : ℝ) * d₀ i j) hd₀_nonneg
  let N : ℕ → ℕ := N₀ ∘ φ
  let S : ℕ → Finset ℕ := S₀ ∘ φ
  let M : ℕ → ℕ := fun i ↦ (S i).card
  let d : ℕ → Fin Z' → ℝ := fun i ↦ d₀ (φ i)
  let y : ∀ i, Fin (M i) → ℝ := fun i j ↦ sortedPoints x (S i) j
  have hN_strict : StrictMono N := hN₀_strict.comp hφ_strict
  have hN_top : Tendsto N atTop atTop := hN_strict.tendsto_atTop
  have hN_pos : ∀ i, 0 < N i := fun i ↦
    lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (hN₀_ge (φ i))
  have hS_sub : ∀ i, S i ⊆ Finset.Icc 1 (N i) := fun i ↦ (hS₀_spec (φ i)).1
  have hM_dense : ∀ i, γ * (N i : ℝ) ≤ (M i : ℝ) := fun i ↦ (hS₀_spec (φ i)).2.1
  have hM_ge : ∀ i, k ≤ M i := fun i ↦ by
    have hceil : (k : ℝ) / γ ≤ (N i : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans (hN₀_ge (φ i))))
    have hk_le : (k : ℝ) ≤ γ * (N i : ℝ) := by
      rw [div_le_iff₀ hγ] at hceil
      linarith
    exact Nat.cast_le.mp (hk_le.trans (hM_dense i))
  have hd_nonneg : ∀ i j, 0 ≤ d i j := fun i j ↦
    (mem_sortedCircleGaps_bounds (fun n _ ↦ hx n)
      (Finset.orderEmbOfFin_mem (sortedCircleGaps x (S i)) (hS₀_spec (φ i)).2.2 j)).1
  have hgap_mem : ∀ i (m : Fin (M i - k + 1)) (r : Fin (k - 1)),
      y i ⟨m.val + r.val + 1, by
        have hm := m.isLt; have hr := r.isLt; have hMk := hM_ge i; omega⟩ -
      y i ⟨m.val + r.val, by
        have hm := m.isLt; have hr := r.isLt; have hMk := hM_ge i; omega⟩ ∈
      sortedCircleGaps x (S i) := fun i m r ↦ by
    have hMk := hM_ge i
    have hMne : (S i).card ≠ 0 := by change M i ≠ 0; omega
    have hm := m.isLt
    have hr := r.isLt
    have hjlt : m.val + r.val + 1 < (S i).card := by change m.val + r.val + 1 < M i; omega
    let j₀ : Fin (S i).card := ⟨m.val + r.val, by change m.val + r.val < M i; omega⟩
    rw [sortedCircleGaps_def, dite_eq_right hMne, Finset.mem_image]
    refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
    exact dite_eq_left hjlt
  have hrange_d : ∀ i, Set.range (d i) = (sortedCircleGaps x (S i) : Set ℝ) := fun i ↦ by
    dsimp only [d, d₀]
    exact Finset.range_orderEmbOfFin (sortedCircleGaps x (S i)) (hS₀_spec (φ i)).2.2
  let hgap_range : ∀ i (m : Fin (M i - k + 1)) (r : Fin (k - 1)),
      y i ⟨m.val + r.val + 1, by
        have hm := m.isLt; have hr := r.isLt; have hMk := hM_ge i; omega⟩ -
      y i ⟨m.val + r.val, by
        have hm := m.isLt; have hr := r.isLt; have hMk := hM_ge i; omega⟩ ∈
      Set.range (d i) := fun i m r ↦ by
    rw [hrange_d i]
    exact hgap_mem i m r
  let nvec : ∀ i, Fin (M i - k + 1) → Fin (k - 1) → Fin Z' :=
    fun i m r ↦ Classical.choose (hgap_range i m r)
  have hgap_eq : ∀ i (m : Fin (M i - k + 1)) (r : Fin (k - 1)),
      d i (nvec i m r) =
        y i ⟨m.val + r.val + 1, by
          have hm := m.isLt; have hr := r.isLt; have hMk := hM_ge i; omega⟩ -
        y i ⟨m.val + r.val, by
          have hm := m.isLt; have hr := r.isLt; have hMk := hM_ge i; omega⟩ :=
    fun i m r ↦ Classical.choose_spec (hgap_range i m r)
  have hnv_zero : ∀ nv : Fin (k - 1) → Fin Z',
      Tendsto
        (fun i ↦
          ((Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv).card : ℝ) /
            (N i : ℝ))
        atTop (nhds 0) := fun nv ↦ by
    by_cases hlarge : ∃ r₀ : Fin (k - 1),
        Tendsto (fun i ↦ (N i : ℝ) * d i (nv r₀)) atTop atTop
    · obtain ⟨r₀, hr₀⟩ := hlarge
      exact blockCount_div_tendsto_zero_of_large hk hN_pos hM_ge
        (fun i ↦ monotone_sortedPoints x (S i))
        (fun i j ↦ sortedPoints_bounds (fun n _ ↦ hx n) j) hgap_eq hr₀
    · push Not at hlarge
      have hbd : ∀ r : Fin (k - 1), ∃ c : ℝ, 0 ≤ c ∧
          Tendsto (fun i ↦ (N i : ℝ) * d i (nv r)) atTop (nhds c) := fun r ↦ by
        rcases hφ_dich (nv r) with htop | hnhds
        · exact absurd htop (hlarge r)
        · exact hnhds
      let c : Fin (k - 1) → ℝ := fun r ↦ Classical.choose (hbd r)
      have hc_nonneg : ∀ r, 0 ≤ c r := fun r ↦ (Classical.choose_spec (hbd r)).1
      have hc_tend : ∀ r, Tendsto (fun i ↦ (N i : ℝ) * d i (nv r)) atTop (nhds (c r)) :=
        fun r ↦ (Classical.choose_spec (hbd r)).2
      exact blockCount_div_tendsto_zero_of_bounded hk hBox hS_sub (fun _ ↦ rfl)
        hN_pos hM_ge hN_top (fun i ↦ by ext j; rfl) hgap_eq hd_nonneg hc_nonneg hc_tend
  have hsum_zero :
      Tendsto (fun i ↦ ((M i - k + 1 : ℕ) : ℝ) / (N i : ℝ)) atTop (nhds 0) := by
    have heq : (fun i ↦ ((M i - k + 1 : ℕ) : ℝ) / (N i : ℝ)) =
        fun i ↦ ∑ nv : Fin (k - 1) → Fin Z',
          ((Finset.univ.filter fun m : Fin (M i - k + 1) ↦ nvec i m = nv).card : ℝ) /
            (N i : ℝ) := by
      ext i
      rw [← Finset.sum_div]
      congr 1
      have hfib := Finset.card_eq_sum_card_fiberwise (f := nvec i)
        (s := (Finset.univ : Finset (Fin (M i - k + 1))))
        (t := (Finset.univ : Finset (Fin (k - 1) → Fin Z')))
        (fun _ _ ↦ Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at hfib
      exact_mod_cast hfib
    rw [heq]
    simpa using tendsto_finset_sum_real Finset.univ _ _ fun nv _ ↦ hnv_zero nv
  have hlower : ∀ᶠ i in atTop, γ / 2 ≤ ((M i - k + 1 : ℕ) : ℝ) / (N i : ℝ) := by
    have hk_div : Tendsto (fun i ↦ γ - (k : ℝ) / (N i : ℝ)) atTop (nhds γ) := by
      have h0 : Tendsto (fun i ↦ (k : ℝ) / (N i : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN_top)
      simpa using tendsto_const_nhds.sub h0
    filter_upwards [hk_div.eventually (le_mem_nhds (by linarith : γ / 2 < γ))] with i hi
    have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN_pos i)
    have hMk : k ≤ M i := hM_ge i
    have hcast : ((M i - k + 1 : ℕ) : ℝ) ≥ (M i : ℝ) - (k : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hMk]
      linarith
    calc γ / 2 ≤ γ - (k : ℝ) / (N i : ℝ) := hi
      _ = (γ * (N i : ℝ) - (k : ℝ)) / (N i : ℝ) := by field_simp [hNi.ne']
      _ ≤ ((M i : ℝ) - (k : ℝ)) / (N i : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [hM_dense i]) hNi.le
      _ ≤ ((M i - k + 1 : ℕ) : ℝ) / (N i : ℝ) := div_le_div_of_nonneg_right hcast hNi.le
  have hbad : ∀ᶠ i in atTop, γ / 2 ≤ ((M i - k + 1 : ℕ) : ℝ) / (N i : ℝ) ∧
      ((M i - k + 1 : ℕ) : ℝ) / (N i : ℝ) < γ / 2 :=
    hlower.and (hsum_zero.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨i, hi1, hi2⟩ := hbad.exists
  linarith

/-- Subset finite-gap obstruction for nearest-integer gap lengths: if `x : ℕ → ℝ` in `[0, 1)`
frequently admits subsets `S ⊆ {1, ..., N}` of density `|S| ≥ γ N` (`γ > 0`) with at most `Z`
distinct nearest-integer gaps, then `x` does not have `(k, 1)`-Poissonian box correlations for
any `k ≥ 2`. -/
theorem not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostDistIntGaps
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    (hgap : ∃ Z : ℕ, ∃ γ : ℝ, 0 < γ ∧
      ∃ᶠ (N : ℕ) in Filter.atTop, ∃ S ⊆ Finset.Icc 1 N,
        γ * (N : ℝ) ≤ (S.card : ℝ) ∧ HasAtMostDistIntGaps x S Z)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasPoissonianBoxCorr x k 1 := by
  obtain ⟨Z, γ, hγ, hfreq⟩ := hgap
  refine not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostCircleGaps x hx
    ⟨2 * Z, γ, hγ, hfreq.mono fun N ⟨S, hS, hcard, hZ⟩ ↦ ?_⟩ hk
  rw [hasAtMostDistIntGaps_def] at hZ
  refine ⟨S, hS, hcard, ?_⟩
  rw [hasAtMostCircleGaps_def]
  exact (card_sortedCircleGaps_le_two_mul_card_sortedDistIntGaps x S (fun n _ ↦ hx n)).trans
    (Nat.mul_le_mul_left 2 hZ)

/-- Full-prefix finite-gap obstruction for circular arc gap lengths: if `x : ℕ → ℝ` in `[0, 1)`
frequently has at most `Z` distinct circular arc gap lengths on `{1, ..., N}`, then `x` does not
have `(k, 1)`-Poissonian box correlations for any `k ≥ 2`. -/
theorem not_hasPoissonianBoxCorr_of_frequently_hasAtMostCircleGaps
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    (hgap : ∃ Z : ℕ, ∃ᶠ N in Filter.atTop, HasAtMostCircleGaps x (Finset.Icc 1 N) Z)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasPoissonianBoxCorr x k 1 := by
  obtain ⟨Z, hfreq⟩ := hgap
  refine not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostCircleGaps x hx
    ⟨Z, 1, zero_lt_one, ?_⟩ hk
  exact hfreq.mono fun N hZ ↦ ⟨Finset.Icc 1 N, le_rfl, by simp, hZ⟩

/-- Full-prefix finite-gap obstruction for nearest-integer gap lengths: if `x : ℕ → ℝ` in `[0, 1)`
frequently has at most `Z` distinct nearest-integer gap lengths on `{1, ..., N}`, then `x` does not
have `(k, 1)`-Poissonian box correlations for any `k ≥ 2`. -/
theorem not_hasPoissonianBoxCorr_of_frequently_hasAtMostDistIntGaps
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    (hgap : ∃ Z : ℕ, ∃ᶠ N in Filter.atTop, HasAtMostDistIntGaps x (Finset.Icc 1 N) Z)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasPoissonianBoxCorr x k 1 := by
  obtain ⟨Z, hfreq⟩ := hgap
  refine not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostDistIntGaps x hx
    ⟨Z, 1, zero_lt_one, ?_⟩ hk
  exact hfreq.mono fun N hZ ↦ ⟨Finset.Icc 1 N, le_rfl, by simp, hZ⟩

/-- Specialization to `k = 2` (circular arc gaps): positive-density finite-gap subsets prevent
Poissonian pair correlations. -/
theorem not_hasPoissonianPairCorr_of_frequently_subset_hasAtMostCircleGaps
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    (hgap : ∃ Z : ℕ, ∃ γ : ℝ, 0 < γ ∧
      ∃ᶠ (N : ℕ) in Filter.atTop, ∃ S ⊆ Finset.Icc 1 N,
        γ * (N : ℝ) ≤ (S.card : ℝ) ∧ HasAtMostCircleGaps x S Z) :
    ¬ HasPoissonianPairCorr x := by
  rw [hasPoissonianPairCorr_def]
  exact not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostCircleGaps x hx hgap le_rfl

/-- Specialization to `k = 2` (nearest-integer gaps): positive-density finite-gap subsets prevent
Poissonian pair correlations. -/
theorem not_hasPoissonianPairCorr_of_frequently_subset_hasAtMostDistIntGaps
    (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1)
    (hgap : ∃ Z : ℕ, ∃ γ : ℝ, 0 < γ ∧
      ∃ᶠ (N : ℕ) in Filter.atTop, ∃ S ⊆ Finset.Icc 1 N,
        γ * (N : ℝ) ≤ (S.card : ℝ) ∧ HasAtMostDistIntGaps x S Z) :
    ¬ HasPoissonianPairCorr x := by
  rw [hasPoissonianPairCorr_def]
  exact not_hasPoissonianBoxCorr_of_frequently_subset_hasAtMostDistIntGaps x hx hgap le_rfl

/-! ### 4. Counterexample Refuting the Zero-Gap Deduction in Section 3 -/

private noncomputable def pairedSqrtTwo (n : ℕ) : ℝ :=
  Int.fract ((((n + 1) / 2 : ℕ) : ℝ) * Real.sqrt 2)

private lemma pairedSqrtTwo_mem_Ico (n : ℕ) : pairedSqrtTwo n ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private lemma pairedSqrtTwo_eq_iff {n₁ n₂ : ℕ} :
    pairedSqrtTwo n₁ = pairedSqrtTwo n₂ ↔ (n₁ + 1) / 2 = (n₂ + 1) / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [pairedSqrtTwo, h]⟩
  by_contra hne
  let m₁ : ℕ := (n₁ + 1) / 2
  let m₂ : ℕ := (n₂ + 1) / 2
  have h1 : Int.fract ((m₁ : ℝ) * Real.sqrt 2) = Int.fract ((m₂ : ℝ) * Real.sqrt 2) := h
  have hf1 := Int.fract_add_floor ((m₁ : ℝ) * Real.sqrt 2)
  have hf2 := Int.fract_add_floor ((m₂ : ℝ) * Real.sqrt 2)
  let den : ℤ := (m₁ : ℤ) - (m₂ : ℤ)
  let num : ℤ := ⌊(m₁ : ℝ) * Real.sqrt 2⌋ - ⌊(m₂ : ℝ) * Real.sqrt 2⌋
  have hden : (den : ℝ) ≠ 0 := by
    rw [Int.cast_ne_zero]
    intro hd
    exact hne (by dsimp [den, m₁, m₂] at hd; omega)
  have hmul : Real.sqrt 2 * (den : ℝ) = (num : ℝ) := by
    dsimp only [den, num]
    push_cast
    linarith
  exact irrational_sqrt_two.ne_rational num den (eq_div_of_mul_eq hden hmul)

private lemma distInt_pairedSqrtTwo_sub_le_zero_iff {n₁ n₂ : ℕ} :
    Real.distInt (pairedSqrtTwo n₁ - pairedSqrtTwo n₂) ≤ 0 ↔
      (n₁ + 1) / 2 = (n₂ + 1) / 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    have heq : pairedSqrtTwo n₁ = pairedSqrtTwo n₂ := pairedSqrtTwo_eq_iff.mpr h
    simp [heq]⟩
  have h0 : Real.distInt (pairedSqrtTwo n₁ - pairedSqrtTwo n₂) = 0 :=
    le_antisymm h (Real.distInt_nonneg _)
  obtain ⟨z, hz⟩ := Real.distInt_eq_zero_iff.mp h0
  have ⟨hb₁0, hb₁1⟩ := pairedSqrtTwo_mem_Ico n₁
  have ⟨hb₂0, hb₂1⟩ := pairedSqrtTwo_mem_Ico n₂
  have hz_r : (-1 : ℝ) < (z : ℝ) ∧ (z : ℝ) < 1 := ⟨by linarith, by linarith⟩
  have hz_int : (-1 : ℤ) < z ∧ z < 1 := by exact_mod_cast hz_r
  have hz0 : z = 0 := by omega
  rw [hz0, Int.cast_zero, sub_eq_zero] at hz
  exact pairedSqrtTwo_eq_iff.mp hz

private lemma card_filter_fin_val_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr hi.2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro a ha
      rw [Finset.mem_range] at ha
      refine ⟨⟨a, lt_of_lt_of_le ha hk⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ha⟩
  simpa using hbij

private lemma sortedPoints_pairedSqrtTwo_even_eq (M : ℕ) :
    (Finset.univ.filter fun i₀ : Fin ((Finset.Icc 1 (2 * M)).card - 1) ↦
      sortedPoints pairedSqrtTwo (Finset.Icc 1 (2 * M)) ⟨i₀.val, by omega⟩ =
        sortedPoints pairedSqrtTwo (Finset.Icc 1 (2 * M)) ⟨i₀.val + 1, by omega⟩).card = M := by
  classical
  cases M with
  | zero => simp
  | succ M =>
    set N : ℕ := 2 * (M + 1)
    set S : Finset ℕ := Finset.Icc 1 N
    have hS_card : S.card = N := by simp [S, N]
    let y : Fin S.card → ℝ := sortedPoints pairedSqrtTwo S
    have hy_mono : Monotone y := monotone_sortedPoints pairedSqrtTwo S
    have hfiber_two : ∀ j : Fin S.card,
        (Finset.univ.filter fun i : Fin S.card ↦ y i = y j).card = 2 := fun j ↦ by
      rw [count_sortedPoints_eq]
      obtain ⟨n₀, hn₀, hyn₀⟩ := sortedPoints_mem_image pairedSqrtTwo j
      let m : ℕ := (n₀ + 1) / 2
      have hn₀' := Finset.mem_Icc.mp hn₀
      have hm1 : 1 ≤ m := by dsimp [m]; omega
      have hmN : 2 * m ≤ N := by dsimp [m]; omega
      have hpair : S.filter (fun n ↦ pairedSqrtTwo n = y j) = {2 * m - 1, 2 * m} := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton, S]
        constructor
        · rintro ⟨⟨hn1, hnN⟩, hnr⟩
          have heq : pairedSqrtTwo n = pairedSqrtTwo n₀ := hnr.trans (by dsimp [y]; exact hyn₀)
          have hm' : (n + 1) / 2 = m := pairedSqrtTwo_eq_iff.mp heq
          omega
        · rintro (rfl | rfl)
          · refine ⟨⟨by omega, by omega⟩, ?_⟩
            dsimp only [y]
            rw [hyn₀, pairedSqrtTwo_eq_iff]
            dsimp only [m]
            omega
          · refine ⟨⟨by omega, hmN⟩, ?_⟩
            dsimp only [y]
            rw [hyn₀, pairedSqrtTwo_eq_iff]
            dsimp only [m]
            omega
      rw [hpair, Finset.card_pair (by omega : 2 * m - 1 ≠ 2 * m)]
    have hSlt_even : ∀ r : ℝ,
        Even (Finset.univ.filter fun i : Fin S.card ↦ y i < r).card := fun r ↦ by
      let Slt := Finset.univ.filter fun i : Fin S.card ↦ y i < r
      have hfib := Finset.card_eq_sum_card_fiberwise (f := y) (s := Slt) (t := Slt.image y)
        (fun i hi ↦ Finset.mem_image_of_mem y hi)
      have hterm : ∀ v ∈ Slt.image y, (Slt.filter fun i ↦ y i = v).card = 2 := fun v hv ↦ by
        rw [Finset.mem_image] at hv
        obtain ⟨i₀, hi₀, rfl⟩ := hv
        rw [Finset.mem_filter] at hi₀
        have heq : Slt.filter (fun i ↦ y i = y i₀) =
            Finset.univ.filter (fun i : Fin S.card ↦ y i = y i₀) := by
          ext i
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact hi₀.2, h⟩⟩
        rw [heq, hfiber_two i₀]
      rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      exact ⟨(Slt.image y).card, by ring⟩
    have hinit : ∀ (P : Fin S.card → Prop) (hmono : ∀ ⦃i j⦄, i ≤ j → P j → P i),
        Finset.univ.filter P =
          Finset.univ.filter fun i : Fin S.card ↦ i.val < (Finset.univ.filter P).card :=
      fun P hmono ↦ by
        let F := Finset.univ.filter P
        have hmem_lt : ∀ i ∈ F, i.val < F.card := fun i hi ↦ by
          have hsub : (Finset.univ.filter fun j : Fin S.card ↦ j.val < i.val + 1) ⊆ F := by
            intro j hj
            rw [Finset.mem_filter] at hj hi ⊢
            exact ⟨Finset.mem_univ _, hmono (Fin.le_def.mpr (Nat.lt_succ_iff.mp hj.2)) hi.2⟩
          have hcard_le := Finset.card_le_card hsub
          rw [card_filter_fin_val_lt S.card (i.val + 1) i.isLt] at hcard_le
          exact hcard_le
        refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hmem_lt i hi⟩
        · have hF_le : F.card ≤ S.card := (Finset.card_filter_le _ _).trans (by simp)
          rw [card_filter_fin_val_lt S.card F.card hF_le]
    have hy_pair : ∀ q : ℕ, (hq : 2 * q + 1 < S.card) →
        y ⟨2 * q, by omega⟩ = y ⟨2 * q + 1, hq⟩ := fun q hq ↦ by
      let j₀ : Fin S.card := ⟨2 * q, by omega⟩
      let r : ℝ := y j₀
      let Slt := Finset.univ.filter fun i : Fin S.card ↦ y i < r
      let Seq := Finset.univ.filter fun i : Fin S.card ↦ y i = r
      let Sle := Finset.univ.filter fun i : Fin S.card ↦ y i ≤ r
      have hdisj : Disjoint Slt Seq := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2
      have hunion : Sle = Slt ∪ Seq := by
        ext i
        simp only [Sle, Slt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_iff_lt_or_eq
      have hSle_card : Sle.card = Slt.card + 2 := by
        rw [hunion, Finset.card_union_of_disjoint hdisj, hfiber_two j₀]
      have hSlt_init := hinit (fun i ↦ y i < r) fun i₁ i₂ hij hi₂ ↦ (hy_mono hij).trans_lt hi₂
      have hSle_init := hinit (fun i ↦ y i ≤ r) fun i₁ i₂ hij hi₂ ↦ (hy_mono hij).trans hi₂
      have hj₀_not_lt : j₀ ∉ Slt := by simp [Slt, r]
      have hj₀_le : j₀ ∈ Sle := by simp [Sle, r]
      have hj₀_not_lt' : j₀ ∉ Finset.univ.filter fun i : Fin S.card ↦ i.val < Slt.card := by
        rwa [← hSlt_init]
      have hj₀_le' : j₀ ∈ Finset.univ.filter fun i : Fin S.card ↦ i.val < Sle.card := by
        rwa [← hSle_init]
      rw [Finset.mem_filter] at hj₀_not_lt' hj₀_le'
      obtain ⟨c, hc⟩ := hSlt_even r
      change Slt.card = c + c at hc
      have hc_eq : Slt.card = 2 * q := by
        have h1 : ¬ 2 * q < Slt.card := fun h ↦
          hj₀_not_lt' ⟨Finset.mem_univ _, by simpa [j₀] using h⟩
        have h2 : 2 * q < Sle.card := by simpa [j₀] using hj₀_le'.2
        omega
      have hSle_eq : (Finset.univ.filter fun i : Fin S.card ↦ y i ≤ r).card = 2 * q + 2 := by
        change Sle.card = 2 * q + 2
        omega
      have hSlt_eq : (Finset.univ.filter fun i : Fin S.card ↦ y i < r).card = 2 * q := hc_eq
      have hj₁_le : (⟨2 * q + 1, hq⟩ : Fin S.card) ∈ Sle := by
        dsimp only [Sle]
        rw [hSle_init, Finset.mem_filter, hSle_eq]
        exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
      have hj₁_not_lt : (⟨2 * q + 1, hq⟩ : Fin S.card) ∉ Slt := by
        dsimp only [Slt]
        rw [hSlt_init, Finset.mem_filter, hSlt_eq]
        dsimp only
        omega
      have hj₁_eq : (⟨2 * q + 1, hq⟩ : Fin S.card) ∈ Seq := by
        rw [hunion, Finset.mem_union] at hj₁_le
        exact hj₁_le.resolve_left hj₁_not_lt
      rw [Finset.mem_filter] at hj₁_eq
      exact hj₁_eq.2.symm
    have hy_step : ∀ q : ℕ, (hq : 2 * q + 2 < S.card) →
        y ⟨2 * q + 1, by omega⟩ ≠ y ⟨2 * q + 2, hq⟩ := fun q hq ↦ by
      have heq : y ⟨2 * q, by omega⟩ = y ⟨2 * q + 1, by omega⟩ := hy_pair q (by omega)
      rw [← heq]
      let j₀ : Fin S.card := ⟨2 * q, by omega⟩
      let r : ℝ := y j₀
      let Slt := Finset.univ.filter fun i : Fin S.card ↦ y i < r
      let Seq := Finset.univ.filter fun i : Fin S.card ↦ y i = r
      let Sle := Finset.univ.filter fun i : Fin S.card ↦ y i ≤ r
      have hdisj : Disjoint Slt Seq := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2
      have hunion : Sle = Slt ∪ Seq := by
        ext i
        simp only [Sle, Slt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_iff_lt_or_eq
      have hSle_card : Sle.card = Slt.card + 2 := by
        rw [hunion, Finset.card_union_of_disjoint hdisj, hfiber_two j₀]
      have hSlt_init := hinit (fun i ↦ y i < r) fun i₁ i₂ hij hi₂ ↦ (hy_mono hij).trans_lt hi₂
      have hSle_init := hinit (fun i ↦ y i ≤ r) fun i₁ i₂ hij hi₂ ↦ (hy_mono hij).trans hi₂
      have hj₀_not_lt : j₀ ∉ Slt := by simp [Slt, r]
      have hj₀_le : j₀ ∈ Sle := by simp [Sle, r]
      have hj₀_not_lt' : j₀ ∉ Finset.univ.filter fun i : Fin S.card ↦ i.val < Slt.card := by
        rwa [← hSlt_init]
      have hj₀_le' : j₀ ∈ Finset.univ.filter fun i : Fin S.card ↦ i.val < Sle.card := by
        rwa [← hSle_init]
      rw [Finset.mem_filter] at hj₀_not_lt' hj₀_le'
      obtain ⟨c, hc⟩ := hSlt_even r
      change Slt.card = c + c at hc
      have hc_eq : Slt.card = 2 * q := by
        have h1 : ¬ 2 * q < Slt.card := fun h ↦
          hj₀_not_lt' ⟨Finset.mem_univ _, by simpa [j₀] using h⟩
        have h2 : 2 * q < Sle.card := by simpa [j₀] using hj₀_le'.2
        omega
      have hSle_eq : (Finset.univ.filter fun i : Fin S.card ↦ y i ≤ r).card = 2 * q + 2 := by
        change Sle.card = 2 * q + 2
        omega
      have hj₂_not_le : (⟨2 * q + 2, hq⟩ : Fin S.card) ∉ Sle := by
        dsimp only [Sle]
        rw [hSle_init, Finset.mem_filter, hSle_eq]
        dsimp only
        omega
      rw [Finset.mem_filter] at hj₂_not_le
      intro hbad
      exact hj₂_not_le ⟨Finset.mem_univ _, hbad.symm.le⟩
    have hiff : ∀ i₀ : Fin (S.card - 1),
        (y ⟨i₀.val, by omega⟩ = y ⟨i₀.val + 1, by omega⟩) ↔ i₀.val % 2 = 0 := fun i₀ ↦ by
      have hi₀_lt := i₀.isLt
      constructor
      · intro heq
        by_contra hodd
        have hmod : i₀.val % 2 = 1 := by omega
        let q : ℕ := i₀.val / 2
        have hq : i₀.val = 2 * q + 1 := by omega
        have hq2 : 2 * q + 2 < S.card := by omega
        have ha : (⟨i₀.val, by omega⟩ : Fin S.card) = ⟨2 * q + 1, by omega⟩ := Fin.ext hq
        have hb : (⟨i₀.val + 1, by omega⟩ : Fin S.card) = ⟨2 * q + 2, hq2⟩ :=
          Fin.ext (by dsimp; omega)
        rw [ha, hb] at heq
        exact hy_step q hq2 heq
      · intro heven
        let q : ℕ := i₀.val / 2
        have hq : i₀.val = 2 * q := by omega
        have hq1 : 2 * q + 1 < S.card := by omega
        have ha : (⟨i₀.val, by omega⟩ : Fin S.card) = ⟨2 * q, by omega⟩ := Fin.ext hq
        have hb : (⟨i₀.val + 1, by omega⟩ : Fin S.card) = ⟨2 * q + 1, hq1⟩ :=
          Fin.ext (by dsimp; omega)
        rw [ha, hb]
        exact hy_pair q hq1
    let emb : Fin (M + 1) ↪ Fin (S.card - 1) :=
      ⟨fun q ↦ ⟨2 * q.val, by have := q.isLt; omega⟩,
        fun q₁ q₂ h ↦ by ext; have := congrArg Fin.val h; dsimp at this; omega⟩
    have hfilt : (Finset.univ.filter fun i₀ : Fin (S.card - 1) ↦
          y ⟨i₀.val, by omega⟩ = y ⟨i₀.val + 1, by omega⟩) = Finset.univ.map emb := by
      ext i₀
      rw [Finset.mem_filter, Finset.mem_map]
      simp only [Finset.mem_univ, true_and]
      rw [hiff i₀]
      have hi₀_lt := i₀.isLt
      constructor
      · intro heven
        refine ⟨⟨i₀.val / 2, by omega⟩, Fin.ext ?_⟩
        change 2 * (i₀.val / 2) = i₀.val
        omega
      · rintro ⟨q, hq⟩
        have hqv : 2 * q.val = i₀.val := congrArg Fin.val hq
        omega
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Explicit counterexample refuting the zero-gap deduction in Section 3: the sequence
`x n = Int.fract ((((n + 1) / 2 : ℕ) : ℝ) * √2)` lies in `[0, 1)` and satisfies that on every
prefix `{1, ..., 2 * M}`, the sorted enumeration `sortedPoints x (Finset.Icc 1 (2 * M))` has
exact count `M` of equal adjacent pairs `y_{i₀} = y_{i₀ + 1}` (hence `Q_M = M → ∞`), yet
`boxCorr x 3 1 0 (2 * M) = 0` for every `M : ℕ`. -/
theorem errata_zero_gap_proof_step_counterexample :
    ∃ x : ℕ → ℝ, (∀ n, x n ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ M : ℕ,
        (Finset.univ.filter fun i₀ : Fin ((Finset.Icc 1 (2 * M)).card - 1) ↦
          sortedPoints x (Finset.Icc 1 (2 * M)) ⟨i₀.val, by omega⟩ =
            sortedPoints x (Finset.Icc 1 (2 * M)) ⟨i₀.val + 1, by omega⟩).card = M) ∧
      (∀ M : ℕ, boxCorr x 3 1 0 (2 * M) = 0) := by
  refine ⟨pairedSqrtTwo, pairedSqrtTwo_mem_Ico, sortedPoints_pairedSqrtTwo_even_eq, fun M ↦ ?_⟩
  cases M with
  | zero => simp [boxCorr_zero]
  | succ M =>
    rw [boxCorr_one_eq_card_div pairedSqrtTwo (by omega : 2 ≤ 3) 0 (2 * (M + 1))]
    have hempty : @Finset.filter (Fin 3 → ℕ)
        (fun i ↦ ∀ l : Fin (3 - 1),
          Real.distInt (pairedSqrtTwo (i ⟨l.val, by omega⟩) -
            pairedSqrtTwo (i ⟨3 - 1, by omega⟩)) ≤
              (0 : Fin (3 - 1) → ℝ) l / ((2 * (M + 1) : ℕ) : ℝ))
        (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset 3 (2 * (M + 1))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _] at ht
      have hinj := (mem_distinctTupleFinset.mp ht.1).2
      have h0 : (t 0 + 1) / 2 = (t 2 + 1) / 2 := by
        have ht0 := ht.2 ⟨0, by omega⟩
        simp only [Pi.zero_apply, zero_div] at ht0
        exact distInt_pairedSqrtTwo_sub_le_zero_iff.mp ht0
      have h1 : (t 1 + 1) / 2 = (t 2 + 1) / 2 := by
        have ht1 := ht.2 ⟨1, by omega⟩
        simp only [Pi.zero_apply, zero_div] at ht1
        exact distInt_pairedSqrtTwo_sub_le_zero_iff.mp ht1
      have hdiv : t 0 = t 1 ∨ t 0 = t 2 ∨ t 1 = t 2 := by omega
      rcases hdiv with h | h | h
      · exact absurd (hinj h) (by decide)
      · exact absurd (hinj h) (by decide)
      · exact absurd (hinj h) (by decide)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- At `k = 2`, `(1 / N) * boxCorr y 2 1 0 N ≤ 1` holds for every sequence `y : ℕ → ℝ` and every
`N : ℕ` (so `(1 / N_i) * R_{2, 1}(0, N_i)` can never diverge to `∞`), while `x ≡ 0` lies in
`[0, 1)`, has at most `2` circular gaps on every `{1, ..., N}`, and satisfies `Q_N = N - 1`
(`Q_N / N → 1`). -/
theorem errata_zero_gap_div_N_le_one :
    (∀ y : ℕ → ℝ, ∀ N : ℕ, (1 / (N : ℝ)) * boxCorr y 2 1 0 N ≤ 1) ∧
    (∀ n : ℕ, ((fun _ : ℕ ↦ (0 : ℝ)) n) ∈ Set.Ico (0 : ℝ) 1) ∧
    (∀ N : ℕ, HasAtMostCircleGaps (fun _ : ℕ ↦ (0 : ℝ)) (Finset.Icc 1 N) 2) ∧
    (∀ N : ℕ, 1 ≤ N →
      (Finset.univ.filter fun i₀ : Fin ((Finset.Icc 1 N).card - 1) ↦
        sortedPoints (fun _ : ℕ ↦ (0 : ℝ)) (Finset.Icc 1 N) ⟨i₀.val, by omega⟩ =
          sortedPoints (fun _ : ℕ ↦ (0 : ℝ)) (Finset.Icc 1 N) ⟨i₀.val + 1, by omega⟩).card =
        N - 1) := by
  refine ⟨fun y N ↦ ?_, fun _ ↦ ⟨le_rfl, zero_lt_one⟩, fun N ↦ ?_, fun N hN ↦ ?_⟩
  · rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have h0 : (0 : Fin (2 - 1) → ℝ) = fun _ ↦ 0 := rfl
      rw [h0, boxCorr_two_one]
      have hcard : (@Finset.filter (Fin 2 → ℕ)
          (fun t ↦ Real.distInt (y (t 0) - y (t 1)) ≤ 0 / (N : ℝ))
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset 2 N)).card ≤ N * N :=
        (Finset.card_le_card (@Finset.filter_subset _ _
          (fun _ ↦ Classical.propDecidable _) _)).trans
          (by rw [card_distinctTupleFinset]; exact (Nat.descFactorial_le_pow N 2).trans_eq (sq N))
      have hcast : ((@Finset.filter (Fin 2 → ℕ)
          (fun t ↦ Real.distInt (y (t 0) - y (t 1)) ≤ 0 / (N : ℝ))
          (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset 2 N)).card : ℝ) ≤
          (N : ℝ) * (N : ℝ) := by exact_mod_cast hcard
      calc (1 / (N : ℝ)) * (((@Finset.filter (Fin 2 → ℕ)
              (fun t ↦ Real.distInt (y (t 0) - y (t 1)) ≤ 0 / (N : ℝ))
              (fun _ ↦ Classical.propDecidable _) (distinctTupleFinset 2 N)).card : ℝ) / (N : ℝ))
          ≤ (1 / (N : ℝ)) * (((N : ℝ) * (N : ℝ)) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcast hNpos.le) (by positivity)
        _ = 1 := by field_simp [hNpos.ne']
  · rw [hasAtMostCircleGaps_def, sortedCircleGaps_def]
    split_ifs with hM
    · simp
    · have hval : ∀ j : Fin (Finset.Icc 1 N).card,
          sortedPoints (fun _ : ℕ ↦ (0 : ℝ)) (Finset.Icc 1 N) j = 0 := fun j ↦ by
        obtain ⟨_, _, h⟩ := sortedPoints_mem_image (fun _ : ℕ ↦ (0 : ℝ)) j
        exact h
      have hsub : (Finset.univ.image fun j : Fin (Finset.Icc 1 N).card ↦
          if hj : j.val + 1 < (Finset.Icc 1 N).card then
            sortedPoints (fun _ : ℕ ↦ (0 : ℝ)) (Finset.Icc 1 N) ⟨j.val + 1, hj⟩ -
              sortedPoints (fun _ : ℕ ↦ (0 : ℝ)) (Finset.Icc 1 N) j
          else
            1 + sortedPoints (fun _ : ℕ ↦ (0 : ℝ)) (Finset.Icc 1 N)
              ⟨0, Nat.pos_of_ne_zero hM⟩ -
              sortedPoints (fun _ : ℕ ↦ (0 : ℝ)) (Finset.Icc 1 N) j) ⊆ {(0 : ℝ), 1} := by
        intro g hg
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
        split_ifs <;> simp [hval]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  · have hval : ∀ j : Fin (Finset.Icc 1 N).card,
        sortedPoints (fun _ : ℕ ↦ (0 : ℝ)) (Finset.Icc 1 N) j = 0 := fun j ↦ by
      obtain ⟨_, _, h⟩ := sortedPoints_mem_image (fun _ : ℕ ↦ (0 : ℝ)) j
      exact h
    simp [hval, Nat.card_Icc, show N + 1 - 1 = N by omega]

end Papers.arxiv_2312_11105
