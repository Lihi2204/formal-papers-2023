module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candida Bowtell, Patrick Morris, Yanitsa
   Pehova, Katherine Staden, "Universality for transversal Hamilton cycles", arXiv:2310.04138,
   https://arxiv.org/abs/2310.04138, DOI: https://doi.org/10.1112/blms.13223. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04138.DegreePartition

import PaperLib.Probability.Concentration.Hypergeometric.Chernoff
import Papers.arxiv_2310_04138.ChernoffHall
import Papers.arxiv_2310_04138.PathBite
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Almost-Spanning Path Collection via Rödl Nibble

This module formalizes the almost-spanning path collection lemma and its Rödl-nibble proof from
*Universality for transversal Hamilton cycles* under standard Lean axioms:

1. **Single-bite and multi-bite Rödl-nibble concentration**
   (`exists_pathCollection_of_balancedPartition`, `exists_pathCollection_of_kPartite`,
   `exists_pathCollection_fin`):
   - Consuming the deterministic `b`-step path-builder bite process and its hypergeometric residual
     cross-degree marginals (`BiteChoices`, `bitePaths`, `biteRem`,
     `hasLaw_crossDegree_biteRem_hypergeometric`), a multiplicative lower-tail hypergeometric
     Chernoff bound (`HasLaw.measureReal_le_one_sub_mul_le_exp_of_hypergeometricMeasure`) combined
     with a union bound over the at most `|V|` active colours shows that with positive probability
     all consecutive cross-degrees shrink by at most a `(1 - δ)` factor across a bite of size
     `⌊γ |V|⌋₊`.
   - Iterating across `O(1 / (ε α))` bites extracts `s ≤ (1 - ε) |V| / K` vertex-disjoint pattern
     paths on `K` vertices realizing any prescribed colour patterns `χ : Fin s → Fin (K - 1) → ι`,
     proved both in general form (`exists_pathCollection_of_balancedPartition`) and specialized to
     `K`-partite `n`-graph collections (`exists_pathCollection_of_kPartite`,
     `exists_pathCollection_fin`).
2. **Intended-domain concrete witness on `Fin 9` (`tripartitePatternCollection`,
   `finNineBalancedParts`, `exists_nontrivial_pathCollection_witness`)**:
   - A genuine `3`-partite `2`-colour graph collection on `Fin 9` with distinct non-complete graphs
     and independent parts `{0, 1, 2}`, `{3, 4, 5}`, `{6, 7, 8}` satisfying every hypothesis of
     the path collection theorems at `K = 3, s = 2, α = 1 / 4, ε = 1 / 3` and admitting two
     explicit vertex-disjoint pattern paths.

## Main declarations

- `Papers.arxiv_2310_04138.exists_pathCollection_of_balancedPartition`
- `Papers.arxiv_2310_04138.exists_pathCollection_of_kPartite`
- `Papers.arxiv_2310_04138.exists_pathCollection_fin`
- `Papers.arxiv_2310_04138.tripartitePatternCollection`
- `Papers.arxiv_2310_04138.finNineBalancedParts`
- `Papers.arxiv_2310_04138.exists_nontrivial_pathCollection_witness`

## Source correspondence

Corresponds to `colour_patterns_arxiv.tex`:

- `\label{lemma:pathcoll}` (lines 379–384) and Section 6 (`\label{sec:path cover}`, lines 546–626):
  `exists_pathCollection_of_balancedPartition`, `exists_pathCollection_of_kPartite`,
  `exists_pathCollection_fin`, `tripartitePatternCollection`, `finNineBalancedParts`,
  `exists_nontrivial_pathCollection_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04138

open SimpleGraph MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory ENNReal

/-! ### 1. Probabilistic concentration across a single bite and multi-bite nibble -/

section Nibble

private lemma measureReal_bite_crossDegree_bad_le_exp {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℕ} {N d m' : ℕ} {θ δ c_rate : ℝ} {n : ℕ}
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N d m') P)
    (hd_le : d ≤ N) (hm'_le : m' ≤ N) (hN_pos : 0 < N)
    (hδ0 : 0 < δ) (hθ_half : 1 / 2 ≤ θ) (hd_ge : θ * (N : ℝ) ≤ d)
    (hrate : c_rate * (n : ℝ) ≤ (m' : ℝ) * δ ^ 2 / 4) :
    P.real {ω | (X ω : ℝ) < (1 - δ) * θ * (m' : ℝ)} ≤ Real.exp (-c_rate * n) := by
  let μ_hg : ℝ := (d : ℝ) * (m' : ℝ) / (N : ℝ)
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hμ_ge : θ * (m' : ℝ) ≤ μ_hg := by
    dsimp only [μ_hg]; rw [le_div_iff₀ hN_rpos]
    linarith [mul_le_mul_of_nonneg_right hd_ge (Nat.cast_nonneg m')]
  have hsub : {ω | (X ω : ℝ) < (1 - δ) * θ * (m' : ℝ)} ⊆
      {ω | (X ω : ℝ) ≤ (1 - δ) * μ_hg} := fun ω hω ↦ by
    change (X ω : ℝ) ≤ (1 - δ) * μ_hg
    by_cases h1d : 0 ≤ 1 - δ
    · linarith [mul_le_mul_of_nonneg_left hμ_ge h1d,
        show (X ω : ℝ) < (1 - δ) * θ * m' from hω]
    · exfalso
      have hneg : (1 - δ) * θ * (m' : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (by linarith)) (Nat.cast_nonneg m')
      linarith [Nat.cast_nonneg (α := ℝ) (X ω),
        show (X ω : ℝ) < (1 - δ) * θ * m' from hω]
  refine (measureReal_mono hsub).trans ?_
  have htail :=
    hX.measureReal_le_one_sub_mul_le_exp_of_hypergeometricMeasure hd_le hm'_le hδ0.le
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have hμ_half : (m' : ℝ) / 2 ≤ μ_hg := by
    linarith [mul_le_mul_of_nonneg_right hθ_half (Nat.cast_nonneg m')]
  have hsq : (m' : ℝ) * δ ^ 2 / 4 ≤ μ_hg * δ ^ 2 / 2 := by nlinarith [sq_nonneg δ]
  linarith [show -μ_hg * δ ^ 2 / 2 = -(μ_hg * δ ^ 2 / 2) by ring]

private lemma exists_bite_paths_and_rem {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj]
    {M : ℕ} (usedColors : Finset ι) (hcolors : usedColors.card ≤ Fintype.card V)
    {N b : ℕ} (hb : b ≤ N) (hN_pos : 0 < N) {χ : Fin b → Fin M → ι}
    (hχ : ∀ i j, χ i j ∈ usedColors)
    {Q : Fin (M + 1) → Finset V} (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (Q r₁) (Q r₂))
    (hcard : ∀ r, (Q r).card = N) {θ δ c_rate : ℝ} (hδ0 : 0 < δ) (hθ_half : 1 / 2 ≤ θ)
    (hb_deg : (N : ℝ) / 2 + (b : ℝ) - 1 ≤ θ * (N : ℝ))
    (hdeg : ∀ c ∈ usedColors, ∀ j : Fin M,
      (∀ x ∈ Q j.castSucc, θ * (N : ℝ) ≤ (G c).crossDegree (Q j.succ) x) ∧
      (∀ y ∈ Q j.succ, θ * (N : ℝ) ≤ (G c).crossDegree (Q j.castSucc) y))
    (hrate : c_rate * (Fintype.card V : ℝ) ≤ ((N - b : ℕ) : ℝ) * δ ^ 2 / 4)
    (hc_pos : 0 < c_rate)
    (hn_large : 12 * ((M + 1 : ℕ) : ℝ) < c_rate ^ 3 * (Fintype.card V : ℝ)) :
    ∃ (paths : Fin b → Fin (M + 1) → V) (Q' : Fin (M + 1) → Finset V),
      (∀ r, Q' r ⊆ Q r) ∧
      (∀ r, (Q' r).card = N - b) ∧
      (∀ i : Fin b, IsPatternPath G (χ i) (paths i)) ∧
      (∀ i₁ i₂ : Fin b, i₁ ≠ i₂ →
        Disjoint (patternPathVerts (paths i₁)) (patternPathVerts (paths i₂))) ∧
      (∀ (i : Fin b) (r : Fin (M + 1)), paths i r ∈ Q r \ Q' r) ∧
      (∀ c ∈ usedColors, ∀ j : Fin M,
        (∀ x ∈ Q' j.castSucc,
          (1 - δ) * θ * ((N - b : ℕ) : ℝ) ≤ (G c).crossDegree (Q' j.succ) x) ∧
        (∀ y ∈ Q' j.succ,
          (1 - δ) * θ * ((N - b : ℕ) : ℝ) ≤ (G c).crossDegree (Q' j.castSucc) y)) := by
  classical
  let n : ℕ := Fintype.card V
  have hn1 : 1 ≤ n := by
    have hQr := Finset.card_le_univ (Q 0); rw [hcard 0] at hQr; omega
  let m' : ℕ := N - b
  have hm'b : m' + b = N := Nat.sub_add_cancel hb
  have hcard' : ∀ r, (Q r).card = m' + b := fun r ↦ (hcard r).trans hm'b.symm
  have hbite_deg : HasBiteDeg G χ Q (m' + b) := by
    rw [hm'b, hasBiteDeg_iff]; intro i j
    have hc := hdeg (χ i j) (hχ i j) j
    exact ⟨fun x hx ↦ hb_deg.trans (hc.1 x hx), fun y hy ↦ hb_deg.trans (hc.2 y hy)⟩
  let _ : MeasurableSpace (Finset V) := ⊤
  have _ : MeasurableSingletonClass (Finset V) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (BiteChoices m' b) := ⊤
  have _ : MeasurableSingletonClass (BiteChoices m' b) := ⟨fun _ ↦ trivial⟩
  let P_bite : Measure (BiteChoices m' b) := uniformOn (Set.univ : Set (BiteChoices m' b))
  let _ : IsProbabilityMeasure P_bite :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hcross_bad : ∀ (c : ι) (r : Fin (M + 1)) (v : V),
      θ * (N : ℝ) ≤ (G c).crossDegree (Q r) v →
      P_bite.real {ω : BiteChoices m' b |
        ((G c).crossDegree (biteRem G hcard' hbite_deg ω r) v : ℝ) <
          (1 - δ) * θ * (m' : ℝ)} ≤
        Real.exp (-c_rate * n) := fun c r v hdv ↦ by
    let d : ℕ := (G c).crossDegree (Q r) v
    have hd_le : d ≤ N := hcard r ▸ (G c).crossDegree_le_card (Q r) v
    have hinter : HasLaw
        (fun ω : BiteChoices m' b ↦ (G c).crossDegree (biteRem G hcard' hbite_deg ω r) v)
        (TauCeti.Probability.hypergeometricMeasure N d m') P_bite := by
      simpa only [hm'b] using
        hasLaw_crossDegree_biteRem_hypergeometric G hcard' hbite_deg c r v
    exact measureReal_bite_crossDegree_bad_le_exp hinter hd_le (Nat.sub_le N b) hN_pos
      hδ0 hθ_half hdv hrate
  let idxSet : Finset (ι × Fin M × V) := usedColors ×ˢ Finset.univ ×ˢ Finset.univ
  let bad₁ : ι × Fin M × V → Set (BiteChoices m' b) := fun p ↦
    if p.2.2 ∈ Q p.2.1.castSucc then
      {ω | ((G p.1).crossDegree (biteRem G hcard' hbite_deg ω p.2.1.succ) p.2.2 : ℝ) <
        (1 - δ) * θ * (m' : ℝ)}
    else ∅
  let bad₂ : ι × Fin M × V → Set (BiteChoices m' b) := fun p ↦
    if p.2.2 ∈ Q p.2.1.succ then
      {ω | ((G p.1).crossDegree (biteRem G hcard' hbite_deg ω p.2.1.castSucc) p.2.2 : ℝ) <
        (1 - δ) * θ * (m' : ℝ)}
    else ∅
  let bad : ι × Fin M × V → Set (BiteChoices m' b) := fun p ↦ bad₁ p ∪ bad₂ p
  have hbad_le : ∀ p ∈ idxSet, P_bite.real (bad p) ≤ 2 * Real.exp (-c_rate * n) := by
    rintro ⟨c, j, v⟩ hp; have hc : c ∈ usedColors := (Finset.mem_product.mp hp).1
    have hb1 : P_bite.real (bad₁ (c, j, v)) ≤ Real.exp (-c_rate * n) := by
      dsimp only [bad₁]; split_ifs with hv
      · exact hcross_bad c j.succ v ((hdeg c hc j).1 v hv)
      · simp [(Real.exp_pos _).le]
    have hb2 : P_bite.real (bad₂ (c, j, v)) ≤ Real.exp (-c_rate * n) := by
      dsimp only [bad₂]; split_ifs with hv
      · exact hcross_bad c j.castSucc v ((hdeg c hc j).2 v hv)
      · simp [(Real.exp_pos _).le]
    linarith [measureReal_union_le (μ := P_bite) (bad₁ (c, j, v)) (bad₂ (c, j, v))]
  have hunion_lt : P_bite.real (⋃ p ∈ idxSet, bad p) < 1 := by
    have h1 := measureReal_biUnion_finset_le P_bite idxSet bad hbad_le
    have hcard_idx : idxSet.card ≤ n * (M + 1) * n := by
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        Finset.card_univ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right n (Nat.mul_le_mul hcolors (Nat.le_succ M))
    have hcast : (idxSet.card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hcard_idx; push_cast at h ⊢
      linarith [show (n : ℝ) ^ 2 = n * n by ring]
    have hcard_r : (idxSet.card : ℝ) * (2 * Real.exp (-c_rate * n)) ≤
        2 * ((M + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * Real.exp (-c_rate * n) := by
      linarith [mul_le_mul_of_nonneg_right hcast
        (by positivity : 0 ≤ 2 * Real.exp (-c_rate * n))]
    exact (h1.trans hcard_r).trans_lt (mul_sq_mul_exp_neg_lt_one
      (C := 2 * ((M + 1 : ℕ) : ℝ)) hc_pos hn1
      (by linarith : 6 * (2 * ((M + 1 : ℕ) : ℝ)) < c_rate ^ 3 * n))
  have hex : ∃ ω₀ : BiteChoices m' b, ω₀ ∉ ⋃ p ∈ idxSet, bad p := by
    by_contra hnone; push Not at hnone
    have h1 : (1 : ℝ) ≤ P_bite.real (⋃ p ∈ idxSet, bad p) := by
      simpa [P_bite] using measureReal_mono (fun ω (_ : ω ∈ Set.univ) ↦ hnone ω)
        (measure_ne_top P_bite _)
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex
  refine ⟨bitePaths G hcard' hbite_deg ω₀, biteRem G hcard' hbite_deg ω₀,
    biteRem_subset G hcard' hbite_deg ω₀, biteRem_card G hcard' hbite_deg ω₀,
    bitePaths_isPatternPath G hdisj hcard' hbite_deg ω₀,
    fun i₁ i₂ hne ↦ bitePaths_disjoint G hdisj hcard' hbite_deg ω₀ hne,
    bitePaths_mem_sdiff_biteRem G hcard' hbite_deg ω₀,
    fun c hc j ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · have hxQ : x ∈ Q j.castSucc := biteRem_subset G hcard' hbite_deg ω₀ j.castSucc hx
    have hnot : ω₀ ∉ bad₁ (c, j, x) := fun h ↦ hω₀ (Set.mem_iUnion₂.mpr ⟨(c, j, x),
      Finset.mem_product.mpr ⟨hc,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
      Or.inl h⟩)
    dsimp only [bad₁] at hnot; simp only [hxQ, ↓reduceIte] at hnot; exact le_of_not_gt hnot
  · have hyQ : y ∈ Q j.succ := biteRem_subset G hcard' hbite_deg ω₀ j.succ hy
    have hnot : ω₀ ∉ bad₂ (c, j, y) := fun h ↦ hω₀ (Set.mem_iUnion₂.mpr ⟨(c, j, y),
      Finset.mem_product.mpr ⟨hc,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
      Or.inr h⟩)
    dsimp only [bad₂] at hnot; simp only [hyQ, ↓reduceIte] at hnot; exact le_of_not_gt hnot

private lemma exists_multi_bite_paths {V ι : Type*} [Fintype V] [DecidableEq V]
    (G : ι → SimpleGraph V) [∀ c, DecidableRel (G c).Adj]
    {M b₀ : ℕ} (usedColors : Finset ι) (hcolors : usedColors.card ≤ Fintype.card V)
    {α δ c_rate N_min : ℝ} (hα_pos : 0 < α) (hδ0 : 0 < δ)
    (hb₀_le : (b₀ : ℝ) ≤ α / 2 * N_min) (hN_min_pos : 1 ≤ N_min)
    (hc_pos : 0 < c_rate)
    (hrate_min : c_rate * (Fintype.card V : ℝ) ≤ N_min * δ ^ 2 / 4)
    (hn_large : 12 * ((M + 1 : ℕ) : ℝ) < c_rate ^ 3 * (Fintype.card V : ℝ)) :
    ∀ (k : ℕ) {m N : ℕ} (_hm_kb : m ≤ k * b₀) (_hm_le_N : m ≤ N)
      (_hN_rem : N_min ≤ ((N - m : ℕ) : ℝ))
      {χ : Fin m → Fin M → ι} (_hχ : ∀ i j, χ i j ∈ usedColors)
      {Q : Fin (M + 1) → Finset V},
      (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (Q r₁) (Q r₂)) →
      ∀ (_hcard : ∀ r, (Q r).card = N)
        {θ : ℝ} (_hθ_ge : ∀ r ≤ k, 1 / 2 + α / 2 ≤ (1 - δ) ^ r * θ)
        (_hdeg : ∀ c ∈ usedColors, ∀ j : Fin M,
          (∀ x ∈ Q j.castSucc, θ * (N : ℝ) ≤ (G c).crossDegree (Q j.succ) x) ∧
          (∀ y ∈ Q j.succ, θ * (N : ℝ) ≤ (G c).crossDegree (Q j.castSucc) y)),
      ∃ paths : Fin m → Fin (M + 1) → V,
        (∀ i : Fin m, IsPatternPath G (χ i) (paths i)) ∧
        (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
          Disjoint (patternPathVerts (paths i₁)) (patternPathVerts (paths i₂))) ∧
        (∀ (i : Fin m) (r : Fin (M + 1)), paths i r ∈ Q r)
  | 0, m, _, hm_kb, _, _, _, _, _, _, _, _, _, _ => by
    have hm0 : m = 0 := Nat.le_zero.mp (by simpa using hm_kb)
    subst hm0
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i₁ ↦ i₁.elim0, fun i ↦ i.elim0⟩
  | k + 1, m, N, hm_kb, hm_le_N, hN_rem, χ, hχ, Q, hdisj, hcard, θ, hθ_ge, hdeg => by
    let b : ℕ := min m b₀
    have hb_le_m : b ≤ m := Nat.min_le_left m b₀
    have hb_le_N : b ≤ N := hb_le_m.trans hm_le_N
    have hNb_ge : N_min ≤ ((N - b : ℕ) : ℝ) :=
      hN_rem.trans (Nat.cast_le.mpr (Nat.sub_le_sub_left hb_le_m N))
    have hN_ge : N_min ≤ (N : ℝ) := hNb_ge.trans (Nat.cast_le.mpr (Nat.sub_le N b))
    have hN_pos : 0 < N := by exact_mod_cast (hN_min_pos.trans hN_ge)
    have hθ_cur : 1 / 2 + α / 2 ≤ θ := by simpa using hθ_ge 0 (Nat.zero_le _)
    have hb_deg : (N : ℝ) / 2 + (b : ℝ) - 1 ≤ θ * (N : ℝ) := by
      have hb_r : (b : ℝ) ≤ (b₀ : ℝ) := Nat.cast_le.mpr (Nat.min_le_right m b₀)
      linarith [mul_le_mul_of_nonneg_left hN_ge (by positivity : 0 ≤ α / 2),
        mul_le_mul_of_nonneg_right hθ_cur (Nat.cast_nonneg N)]
    have hrate : c_rate * (Fintype.card V : ℝ) ≤ ((N - b : ℕ) : ℝ) * δ ^ 2 / 4 :=
      hrate_min.trans (by nlinarith [sq_nonneg δ])
    let χ₁ : Fin b → Fin M → ι := fun i ↦ χ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hb_le_m⟩
    obtain ⟨paths₁, Q', hQ'_sub, hQ'_card, hpaths₁, hdisj₁, hmem₁, hdeg'⟩ :=
      exists_bite_paths_and_rem G usedColors hcolors hb_le_N hN_pos
        (χ := χ₁) (fun _ j ↦ hχ _ j) hdisj hcard hδ0 (by linarith) hb_deg hdeg hrate hc_pos
        hn_large
    have hm'_kb : m - b ≤ k * b₀ := by rw [Nat.succ_mul] at hm_kb; omega
    have hrem' : N_min ≤ (((N - b) - (m - b) : ℕ) : ℝ) := by
      rwa [show (N - b) - (m - b) = N - m by omega]
    let χ₂ : Fin (m - b) → Fin M → ι := fun i ↦ χ ⟨b + i.val, by omega⟩
    have hθ'_ge : ∀ r ≤ k, 1 / 2 + α / 2 ≤ (1 - δ) ^ r * ((1 - δ) * θ) := fun r hr ↦ by
      rw [show (1 - δ) ^ r * ((1 - δ) * θ) = (1 - δ) ^ (r + 1) * θ by rw [pow_succ]; ring]
      exact hθ_ge (r + 1) (Nat.succ_le_succ hr)
    obtain ⟨paths₂, hpaths₂, hdisj₂, hmem₂⟩ :=
      exists_multi_bite_paths G usedColors hcolors hα_pos hδ0 hb₀_le hN_min_pos hc_pos
        hrate_min hn_large k hm'_kb (Nat.sub_le_sub_right hm_le_N b) hrem'
        (χ := χ₂) (fun _ j ↦ hχ _ j)
        (fun r₁ r₂ hne ↦ (hdisj r₁ r₂ hne).mono (hQ'_sub r₁) (hQ'_sub r₂))
        hQ'_card hθ'_ge hdeg'
    let paths : Fin m → Fin (M + 1) → V := fun i ↦
      if h : i.val < b then paths₁ ⟨i.val, h⟩ else paths₂ ⟨i.val - b, by omega⟩
    have hcross_disj : ∀ (a : Fin b) (c : Fin (m - b)),
        Disjoint (patternPathVerts (paths₁ a)) (patternPathVerts (paths₂ c)) := by
      intro a c; rw [Finset.disjoint_left]; intro v hv₁ hv₂
      obtain ⟨r₁, rfl⟩ := (mem_patternPathVerts_iff _ v).mp hv₁
      obtain ⟨r₂, heq⟩ := (mem_patternPathVerts_iff _ _).mp hv₂
      have ha_sdiff := Finset.mem_sdiff.mp (hmem₁ a r₁)
      have hc_mem := hmem₂ c r₂; rw [heq] at hc_mem
      by_cases hr : r₁ = r₂
      · subst hr; exact ha_sdiff.2 hc_mem
      · exact Finset.disjoint_left.mp (hdisj r₁ r₂ hr) ha_sdiff.1 (hQ'_sub r₂ hc_mem)
    refine ⟨paths, fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_, fun i r ↦ ?_⟩
    · dsimp only [paths]; split_ifs with hi
      · exact hpaths₁ ⟨i.val, hi⟩
      · have hχ_eq : χ i = χ₂ ⟨i.val - b, by omega⟩ :=
          congrArg χ (Fin.ext (by simp; omega))
        rw [hχ_eq]; exact hpaths₂ ⟨i.val - b, by omega⟩
    · dsimp only [paths]; split_ifs with h1 h2 h2
      · exact hdisj₁ ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩
          (fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin b → ℕ) h)))
      · exact hcross_disj ⟨i₁.val, h1⟩ ⟨i₂.val - b, by omega⟩
      · exact (hcross_disj ⟨i₂.val, h2⟩ ⟨i₁.val - b, by omega⟩).symm
      · exact hdisj₂ ⟨i₁.val - b, by omega⟩ ⟨i₂.val - b, by omega⟩ (fun h ↦ by
          have hval : i₁.val - b = i₂.val - b := congrArg (Fin.val : Fin (m - b) → ℕ) h
          exact hne (Fin.ext (by omega)))
    · dsimp only [paths]; split_ifs with hi
      · exact (Finset.mem_sdiff.mp (hmem₁ ⟨i.val, hi⟩ r)).1
      · exact hQ'_sub r (hmem₂ ⟨i.val - b, by omega⟩ r)

/-- **Almost-spanning path collection for balanced `K`-partitions**: for every `α ∈ (0, 1]`,
`ε > 0`, and `K ≥ 2`, there exists `n₀ ≥ 1` such that for any finite vertex type `V` with
`|V| ≥ n₀`, any graph collection `G : ι → SimpleGraph V`, any balanced `K`-partition
`P : Fin K → Finset V` of `V` whose consecutive bipartite cross-degrees in every colour are at
least `(1 / 2 + α) |V| / K`, any `s ≤ (1 - ε) |V| / K`, and any prescribed edge-colour patterns
`χ : Fin s → Fin (K - 1) → ι`, there exist `s` vertex-disjoint pattern paths on `K` vertices
realizing `χ 0, …, χ (s - 1)`. -/
theorem exists_pathCollection_of_balancedPartition
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε)
    {K : ℕ} (hK : 2 ≤ K) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V →
      ∀ {ι : Type*} (G : ι → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
        (P : Fin K → Finset V),
        IsBalancedPartition Finset.univ K P →
        (∀ (j : Fin (K - 1)) (c : ι),
          (∀ x ∈ P (j.castSucc.cast (by omega)),
            (1 / 2 + α) * (Fintype.card V : ℝ) / K ≤
              (G c).crossDegree (P (j.succ.cast (by omega))) x) ∧
          (∀ y ∈ P (j.succ.cast (by omega)),
            (1 / 2 + α) * (Fintype.card V : ℝ) / K ≤
              (G c).crossDegree (P (j.castSucc.cast (by omega))) y)) →
        ∀ {s : ℕ}, (s : ℝ) ≤ (1 - ε) * (Fintype.card V : ℝ) / K →
        ∀ (χ : Fin s → Fin (K - 1) → ι),
          ∃ paths : Fin s → (Fin (K - 1 + 1) → V),
            (∀ i : Fin s, IsPatternPath G (χ i) (paths i)) ∧
            (∀ i₁ i₂ : Fin s, i₁ ≠ i₂ →
              Disjoint (patternPathVerts (paths i₁)) (patternPathVerts (paths i₂))) := by
  let M : ℕ := K - 1
  have hMK : M + 1 = K := Nat.sub_add_cancel (by omega)
  have hK_pos : 0 < (K : ℝ) := by positivity
  let γ : ℝ := ε * α / (8 * K)
  have hγ_pos : 0 < γ := by positivity
  let T : ℕ := ⌈2 / (K * γ)⌉₊ + 1
  have hT_pos : 1 ≤ T := Nat.le_add_left 1 _
  let δ : ℝ := α / (8 * T)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := by
    have hT_r : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT_pos
    dsimp only [δ]; rw [div_le_one (by positivity)]; linarith
  let c_rate : ℝ := ε * δ ^ 2 / (8 * K)
  have hc_pos : 0 < c_rate := by positivity
  let B_max : ℝ := max (max (2 : ℝ) (2 / γ))
    (max (2 * K / ε) (max (K * (4 / α + 1)) (12 * K / c_rate ^ 3)))
  obtain ⟨n₀, hn₀_gt⟩ := exists_nat_gt B_max
  have hn₀_ge1 : 1 ≤ n₀ := by
    have h2n : 2 < n₀ := by
      exact_mod_cast (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hn₀_gt)
    omega
  refine ⟨n₀, hn₀_ge1, fun {V} _ _ hnV {ι} G _ P hP hdeg {s} hs χ ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card V
  have hB_lt_n : B_max < (n : ℝ) := hn₀_gt.trans_le (Nat.cast_le.mpr hnV)
  have hγn_gt : 2 < γ * (n : ℝ) := by
    linarith [(div_lt_iff₀ hγ_pos).mp
      (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hB_lt_n)]
  have hεn_gt : 2 < ε * (n : ℝ) / K := by
    rw [lt_div_iff₀ hK_pos]
    linarith [(div_lt_iff₀ hε_pos).mp
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hB_lt_n)]
  have hαn_gt : K * (4 / α + 1) < (n : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hB_lt_n
  have hcn_gt : 12 * K / c_rate ^ 3 < (n : ℝ) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt hB_lt_n
  let n₁ : ℕ := n / K
  have hn₁_gt : (n : ℝ) / K - 1 < (n₁ : ℝ) := by
    have hdiv : K * n₁ + n % K = n := Nat.div_add_mod n K
    have hmod := Nat.mod_lt n (by omega : 0 < K)
    have hlt_r : (n : ℝ) < (K : ℝ) * ((n₁ : ℝ) + 1) := by
      exact_mod_cast (by rw [Nat.mul_succ]; omega : n < K * (n₁ + 1))
    linarith [(div_lt_iff₀ hK_pos).mpr (by linarith : (n : ℝ) < ((n₁ : ℝ) + 1) * K)]
  let N_min : ℝ := ε * (n : ℝ) / (2 * K)
  have hN_min_ge1 : 1 ≤ N_min := by
    linarith [show N_min = (ε * (n : ℝ) / K) / 2 by dsimp only [N_min]; ring]
  have hs_sub : (s : ℝ) ≤ (n : ℝ) / K - ε * (n : ℝ) / K := by
    linarith [show (1 - ε) * (n : ℝ) / K = (n : ℝ) / K - ε * (n : ℝ) / K by ring]
  have hs_lt_n₁ : s < n₁ := by exact_mod_cast (by linarith : (s : ℝ) < (n₁ : ℝ))
  have hrem_ge : N_min ≤ ((n₁ - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs_lt_n₁.le]
    linarith [show N_min = (ε * (n : ℝ) / K) / 2 by dsimp only [N_min]; ring]
  let b₀ : ℕ := ⌊γ * (n : ℝ)⌋₊
  have hb₀_gt : γ * (n : ℝ) / 2 < (b₀ : ℝ) := by
    linarith [Nat.sub_one_lt_floor (γ * (n : ℝ))]
  have hs_le_Tb₀ : s ≤ T * b₀ := by
    have hT_ge : 2 / (K * γ) ≤ (T : ℝ) := by
      have h1 : 2 / (K * γ) ≤ (⌈2 / (K * γ)⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [T]; push_cast; linarith
    have hprod : (n : ℝ) / K < (T : ℝ) * (b₀ : ℝ) := by
      have h1 := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hT_ge hb₀_gt (by positivity)
        (by linarith [hT_ge, show 0 < 2 / (K * γ) by positivity])
      rwa [show (2 / (K * γ)) * (γ * (n : ℝ) / 2) = (n : ℝ) / K by
        field_simp [hK_pos.ne', hγ_pos.ne']] at h1
    have hs_le_div : (s : ℝ) ≤ (n : ℝ) / K := by
      have : 0 ≤ ε * (n : ℝ) / K := by positivity
      linarith
    have hlt : (s : ℝ) < ((T * b₀ : ℕ) : ℝ) := by push_cast; exact hs_le_div.trans_lt hprod
    exact (Nat.cast_lt.mp hlt).le
  have hb₀_le_Nmin : (b₀ : ℝ) ≤ α / 2 * N_min := by
    have hfl : (b₀ : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
    linarith [show α / 2 * N_min = 2 * (γ * (n : ℝ)) by
      dsimp only [N_min, γ]; field_simp [hK_pos.ne']; ring]
  let P' : Fin (M + 1) → Finset V := fun r ↦ P (r.cast hMK)
  have hQ₀_ex : ∀ r : Fin (M + 1), ∃ Qr ⊆ P' r, Qr.card = n₁ := fun r ↦ by
    have hge := hP.card_ge_div (by omega) (r.cast hMK)
    rw [Finset.card_univ] at hge; exact Finset.exists_subset_card_eq hge
  let Q₀ : Fin (M + 1) → Finset V := fun r ↦ (hQ₀_ex r).choose
  have hQ₀_sub : ∀ r : Fin (M + 1), Q₀ r ⊆ P' r := fun r ↦ (hQ₀_ex r).choose_spec.1
  have hQ₀_card : ∀ r : Fin (M + 1), (Q₀ r).card = n₁ := fun r ↦ (hQ₀_ex r).choose_spec.2
  have hP_disj := ((isBalancedPartition_iff _ _ _).mp hP).2.1
  have hQ₀_disj : ∀ r₁ r₂ : Fin (M + 1), r₁ ≠ r₂ → Disjoint (Q₀ r₁) (Q₀ r₂) :=
    fun r₁ r₂ hne ↦
      (hP_disj _ _ fun h ↦ hne (Fin.cast_injective hMK h)).mono (hQ₀_sub r₁) (hQ₀_sub r₂)
  let θ₀ : ℝ := 1 / 2 + 3 * α / 4
  have hQ₀_deg : ∀ (c : ι) (j : Fin M),
      (∀ x ∈ Q₀ j.castSucc, θ₀ * (n₁ : ℝ) ≤ (G c).crossDegree (Q₀ j.succ) x) ∧
      (∀ y ∈ Q₀ j.succ, θ₀ * (n₁ : ℝ) ≤ (G c).crossDegree (Q₀ j.castSucc) y) := by
    have hdiff_le1 : ∀ r : Fin (M + 1), ((P' r).card - (Q₀ r).card : ℕ) ≤ 1 := fun r ↦ by
      have hle := hP.card_le_div_add_one (by omega) (r.cast hMK); rw [Finset.card_univ] at hle
      have hqr : (Q₀ r).card = Fintype.card V / K := hQ₀_card r
      change (P (r.cast hMK)).card - (Q₀ r).card ≤ 1; omega
    have hα_n₁ : 1 ≤ (α / 4) * (n₁ : ℝ) := by
      have h1 : 4 / α + 1 < (n : ℝ) / K := (lt_div_iff₀ hK_pos).mpr (by linarith)
      linarith [(div_lt_iff₀ hα_pos).mp (by linarith : 4 / α < (n₁ : ℝ))]
    have htrim : ∀ (c : ι) (r_dst : Fin (M + 1)) (v : V),
        (1 / 2 + α) * (n : ℝ) / K ≤ (G c).crossDegree (P' r_dst) v →
        θ₀ * (n₁ : ℝ) ≤ (G c).crossDegree (Q₀ r_dst) v := fun c r_dst v h1 ↦ by
      have h2 := crossDegree_real_ge_sub_card_diff (G c) (hQ₀_sub r_dst) v
      have h3 : (((P' r_dst).card - (Q₀ r_dst).card : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast hdiff_le1 r_dst
      have h4 : (1 / 2 + α) * (n₁ : ℝ) ≤ (1 / 2 + α) * (n : ℝ) / K := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
      dsimp only [θ₀]; linarith
    exact fun c j ↦ ⟨fun x hx ↦ htrim c j.succ x ((hdeg j c).1 x (hQ₀_sub j.castSucc hx)),
      fun y hy ↦ htrim c j.castSucc y ((hdeg j c).2 y (hQ₀_sub j.succ hy))⟩
  let usedColors : Finset ι :=
    Finset.univ.biUnion (fun i : Fin s ↦ Finset.univ.image (χ i))
  have hcolors_le : usedColors.card ≤ n := calc
    usedColors.card ≤ ∑ i ∈ (Finset.univ : Finset (Fin s)),
        (Finset.univ.image (χ i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin s)), M := Finset.sum_le_sum fun _ _ ↦
        Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    _ = s * M := by simp
    _ ≤ n₁ * K := Nat.mul_le_mul hs_lt_n₁.le (by omega)
    _ ≤ n := Nat.div_mul_le_self n K
  have hθ₀_ge : ∀ r ≤ T, 1 / 2 + α / 2 ≤ (1 - δ) ^ r * θ₀ := fun r hr ↦ by
    have hbern := one_sub_mul_le_one_sub_pow hδ_pos.le hδ_le_one r
    have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT_pos).ne'
    have hrδ : (r : ℝ) * δ ≤ α / 8 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) hδ_pos.le).trans_eq
        (by dsimp only [δ]; field_simp [hT_ne])
    have hmul : (1 - α / 8) * θ₀ ≤ (1 - δ) ^ r * θ₀ :=
      mul_le_mul_of_nonneg_right (by linarith) (by dsimp only [θ₀]; positivity)
    have hbase : 1 / 2 + α / 2 ≤ (1 - α / 8) * θ₀ := by
      dsimp only [θ₀]; nlinarith [mul_pos hα_pos (by linarith : 0 < 2 - α)]
    exact hbase.trans hmul
  have hrate_min : c_rate * (n : ℝ) ≤ N_min * δ ^ 2 / 4 := by
    dsimp only [c_rate, N_min]; linarith [show ε * δ ^ 2 / (8 * K) * n =
      ε * n / (2 * K) * δ ^ 2 / 4 by ring]
  have hn_large : 12 * ((M + 1 : ℕ) : ℝ) < c_rate ^ 3 * (n : ℝ) := by
    rw [hMK]; linarith [(div_lt_iff₀ (pow_pos hc_pos 3)).mp hcn_gt]
  have hχ_mem : ∀ (i : Fin s) (j : Fin M), χ i j ∈ usedColors := fun i j ↦
    Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  obtain ⟨paths, hpaths, hdisj_paths, _⟩ :=
    exists_multi_bite_paths G usedColors hcolors_le hα_pos hδ_pos hb₀_le_Nmin hN_min_ge1
      hc_pos hrate_min hn_large T hs_le_Tb₀ hs_lt_n₁.le hrem_ge hχ_mem
      hQ₀_disj hQ₀_card hθ₀_ge (fun c _ j ↦ hQ₀_deg c j)
  exact ⟨paths, hpaths, hdisj_paths⟩

/-- **Almost-spanning path collection for balanced `K`-partite `n`-graph collections**:
specialization of `exists_pathCollection_of_balancedPartition` to `K`-partite graph collections
`G : Fin (Fintype.card V) → SimpleGraph V` whose parts `P j` are independent sets in every
colour, producing `s` vertex-disjoint pattern paths each of cardinality `K`. -/
theorem exists_pathCollection_of_kPartite
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) {ε : ℝ} (hε_pos : 0 < ε) {K : ℕ} (hK : 2 ≤ K) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V →
      ∀ (G : Fin (Fintype.card V) → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
        (P : Fin K → Finset V),
        IsBalancedPartition Finset.univ K P →
        (∀ (c : Fin (Fintype.card V)) (j : Fin K) {u v : V},
          u ∈ P j → v ∈ P j → ¬ (G c).Adj u v) →
        (∀ (j : Fin (K - 1)) (c : Fin (Fintype.card V)),
          (∀ x ∈ P (j.castSucc.cast (by omega)),
            (1 / 2 + α) * (Fintype.card V : ℝ) / K ≤
              (G c).crossDegree (P (j.succ.cast (by omega))) x) ∧
          (∀ y ∈ P (j.succ.cast (by omega)),
            (1 / 2 + α) * (Fintype.card V : ℝ) / K ≤
              (G c).crossDegree (P (j.castSucc.cast (by omega))) y)) →
        ∀ {s : ℕ}, (s : ℝ) ≤ (1 - ε) * (Fintype.card V : ℝ) / K →
        ∀ (χ : Fin s → Fin (K - 1) → Fin (Fintype.card V)),
          ∃ paths : Fin s → (Fin (K - 1 + 1) → V),
            (∀ i : Fin s, IsPatternPath G (χ i) (paths i)) ∧
            (∀ i : Fin s, (patternPathVerts (paths i)).card = K) ∧
            (∀ i₁ i₂ : Fin s, i₁ ≠ i₂ →
              Disjoint (patternPathVerts (paths i₁)) (patternPathVerts (paths i₂))) := by
  obtain ⟨n₀, hn₀_ge1, hmain⟩ :=
    exists_pathCollection_of_balancedPartition hα_pos hα_le hε_pos hK
  refine ⟨n₀, hn₀_ge1, fun {V} _ _ hnV G _ P hP _ hdeg {s} hs χ ↦ ?_⟩
  obtain ⟨paths, hpaths, hdisj⟩ := hmain hnV G P hP hdeg hs χ
  exact ⟨paths, hpaths, fun i ↦ by
    rw [card_patternPathVerts_of_injective (hpaths i).injective]; omega, hdisj⟩

/-- **`Fin n`-indexed almost-spanning path collection for balanced `K`-partite graph
collections**: for `α ∈ (0, 1]`, `ε > 0`, and `K ≥ 2`, sufficiently large `n`, any `n`-graph
collection `G : Fin n → SimpleGraph (Fin n)` that is `K`-partite on a balanced partition
`P : Fin K → Finset (Fin n)` with consecutive bipartite cross-degrees at least
`(1 / 2 + α) n / K`, any `s ≤ (1 - ε) n / K`, and any patterns `χ : Fin s → Fin (K - 1) → Fin n`,
there exist `s` vertex-disjoint pattern paths on `K` vertices realizing `χ`. -/
theorem exists_pathCollection_fin
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) {ε : ℝ} (hε_pos : 0 < ε) {K : ℕ} (hK : 2 ≤ K) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ (G : Fin n → SimpleGraph (Fin n)) [∀ i, DecidableRel (G i).Adj]
        (P : Fin K → Finset (Fin n)),
        IsBalancedPartition Finset.univ K P →
        (∀ (c : Fin n) (j : Fin K) {u v : Fin n},
          u ∈ P j → v ∈ P j → ¬ (G c).Adj u v) →
        (∀ (j : Fin (K - 1)) (c : Fin n),
          (∀ x ∈ P (j.castSucc.cast (by omega)),
            (1 / 2 + α) * (n : ℝ) / K ≤
              (G c).crossDegree (P (j.succ.cast (by omega))) x) ∧
          (∀ y ∈ P (j.succ.cast (by omega)),
            (1 / 2 + α) * (n : ℝ) / K ≤
              (G c).crossDegree (P (j.castSucc.cast (by omega))) y)) →
        ∀ {s : ℕ}, (s : ℝ) ≤ (1 - ε) * (n : ℝ) / K →
        ∀ (χ : Fin s → Fin (K - 1) → Fin n),
          ∃ paths : Fin s → (Fin (K - 1 + 1) → Fin n),
            (∀ i : Fin s, IsPatternPath G (χ i) (paths i)) ∧
            (∀ i : Fin s, (patternPathVerts (paths i)).card = K) ∧
            (∀ i₁ i₂ : Fin s, i₁ ≠ i₂ →
              Disjoint (patternPathVerts (paths i₁)) (patternPathVerts (paths i₂))) := by
  obtain ⟨n₀, hn₀_ge1, hmain⟩ :=
    exists_pathCollection_of_balancedPartition hα_pos hα_le hε_pos hK
  refine ⟨n₀, hn₀_ge1, fun {n} hn G _ P hP _ hdeg {s} hs χ ↦ ?_⟩
  obtain ⟨paths, hpaths, hdisj⟩ := hmain (V := Fin n) (by rwa [Fintype.card_fin]) G P hP
    (by simpa only [Fintype.card_fin] using hdeg) (by simpa only [Fintype.card_fin] using hs) χ
  exact ⟨paths, hpaths, fun i ↦ by
    rw [card_patternPathVerts_of_injective (hpaths i).injective]; omega, hdisj⟩

end Nibble

/-! ### 2. Intended-domain concrete witness on `Fin 9` -/

section Witness

/-- Two-colour genuine `3`-partite graph collection on `Fin 9` with parts `{0, 1, 2}`,
`{3, 4, 5}`, and `{6, 7, 8}`: colour `0` is the complete tripartite graph across `v.val / 3`,
while colour `1` retains only edges between consecutive parts (`|u.val / 3 - v.val / 3| = 1`). -/
def tripartitePatternCollection (c : Fin 2) : SimpleGraph (Fin 9) where
  Adj u v :=
    if c = 0 then u.val / 3 ≠ v.val / 3
    else u.val / 3 + 1 = v.val / 3 ∨ v.val / 3 + 1 = u.val / 3
  symm := ⟨fun u v h ↦ by
    split_ifs at h ⊢
    · exact h.symm
    · exact h.elim Or.inr Or.inl⟩
  loopless := ⟨fun v h ↦ by
    split_ifs at h
    · exact h rfl
    · omega⟩

/-- Definitional adjacency unfolding of `tripartitePatternCollection`. -/
lemma tripartitePatternCollection_def (c : Fin 2) (u v : Fin 9) :
    (tripartitePatternCollection c).Adj u v ↔
      if c = 0 then u.val / 3 ≠ v.val / 3
      else u.val / 3 + 1 = v.val / 3 ∨ v.val / 3 + 1 = u.val / 3 := by rfl

/-- Adjacency characterization for `tripartitePatternCollection`. -/
@[simp, grind =]
lemma tripartitePatternCollection_adj (c : Fin 2) (u v : Fin 9) :
    (tripartitePatternCollection c).Adj u v ↔
      if c = 0 then u.val / 3 ≠ v.val / 3
      else u.val / 3 + 1 = v.val / 3 ∨ v.val / 3 + 1 = u.val / 3 := by rfl

/-- Computable decidable adjacency for `tripartitePatternCollection`. -/
instance instDecidableRelTripartitePatternCollection (c : Fin 2) :
    DecidableRel (tripartitePatternCollection c).Adj :=
  fun u v ↦ decidable_of_iff _ (tripartitePatternCollection_adj c u v).symm

/-- Canonical balanced `3`-partition `{0, 1, 2}, {3, 4, 5}, {6, 7, 8}` of `Fin 9`. -/
def finNineBalancedParts : Fin 3 → Finset (Fin 9) :=
  ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}]

/-- Definitional unfolding of `finNineBalancedParts`. -/
lemma finNineBalancedParts_def :
    finNineBalancedParts = ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}] := by rfl

/-- Evaluation of `finNineBalancedParts` at part index `j`. -/
@[simp, grind =]
lemma finNineBalancedParts_apply (j : Fin 3) :
    finNineBalancedParts j =
      (![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}] : Fin 3 → Finset (Fin 9)) j := by rfl

/-- Concrete non-vacuity witness on `Fin 9` (`K = 3, s = 2, α = 1 / 4, ε = 1 / 3`):
`tripartitePatternCollection` consists of two distinct non-complete `3`-partite graphs whose
balanced part decomposition `finNineBalancedParts` has independent parts in every colour,
satisfies every hypothesis of `exists_pathCollection_of_balancedPartition`, and admits two
explicit vertex-disjoint pattern paths `![0, 3, 6]` and `![1, 4, 7]` for alternating patterns
`![0, 1]` and `![1, 0]`. -/
theorem exists_nontrivial_pathCollection_witness :
    tripartitePatternCollection 0 ≠ tripartitePatternCollection 1 ∧
    tripartitePatternCollection 0 ≠ ⊤ ∧
    IsBalancedPartition (Finset.univ : Finset (Fin 9)) 3 finNineBalancedParts ∧
    (∀ (c : Fin 2) (j : Fin 3) {u v : Fin 9},
      u ∈ finNineBalancedParts j → v ∈ finNineBalancedParts j →
        ¬ (tripartitePatternCollection c).Adj u v) ∧
    (∀ (j : Fin 2) (c : Fin 2),
      (∀ x ∈ finNineBalancedParts (j.castSucc.cast rfl),
        (1 / 2 + (1 / 4 : ℝ)) * (Fintype.card (Fin 9) : ℝ) / 3 ≤
          (tripartitePatternCollection c).crossDegree
            (finNineBalancedParts (j.succ.cast rfl)) x) ∧
      (∀ y ∈ finNineBalancedParts (j.succ.cast rfl),
        (1 / 2 + (1 / 4 : ℝ)) * (Fintype.card (Fin 9) : ℝ) / 3 ≤
          (tripartitePatternCollection c).crossDegree
            (finNineBalancedParts (j.castSucc.cast rfl)) y)) ∧
    ∃ paths : Fin 2 → Fin 3 → Fin 9,
      (∀ i : Fin 2,
        IsPatternPath tripartitePatternCollection (![![0, 1], ![1, 0]] i) (paths i)) ∧
      (∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ →
        Disjoint (patternPathVerts (paths i₁)) (patternPathVerts (paths i₂))) := by
  refine ⟨fun heq ↦ ?_, fun htop ↦ ?_, ?_, ?_, ?_, ![![0, 3, 6], ![1, 4, 7]], ?_, ?_⟩
  · have h06 : (tripartitePatternCollection 0).Adj 0 6 := by
      rw [tripartitePatternCollection_adj]; decide
    rw [heq, tripartitePatternCollection_adj] at h06; exact absurd h06 (by decide)
  · have h01 : (⊤ : SimpleGraph (Fin 9)).Adj 0 1 := by decide
    rw [← htop, tripartitePatternCollection_adj] at h01; exact absurd h01 (by decide)
  · rw [isBalancedPartition_iff]
    refine ⟨fun _ ↦ Finset.subset_univ _,
      by simp only [finNineBalancedParts_apply]; decide,
      by rw [finNineBalancedParts_def]; decide,
      by simp only [finNineBalancedParts_apply]; decide⟩
  · intro c j u v hu hv
    simp only [finNineBalancedParts_apply] at hu hv
    rw [tripartitePatternCollection_adj]; revert c j u v hu hv; decide
  · intro j c
    rw [show (Fintype.card (Fin 9) : ℝ) = 9 by norm_num,
      show (1 / 2 + (1 / 4 : ℝ)) * 9 / 3 = 9 / 4 by norm_num]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have h3 : 3 ≤ (tripartitePatternCollection c).crossDegree
          (finNineBalancedParts (j.succ.cast rfl)) x := by
        rw [SimpleGraph.crossDegree_def, SimpleGraph.crossNeighbors_def]
        simp only [finNineBalancedParts_apply, tripartitePatternCollection_adj] at hx ⊢
        revert x hx c j; decide
      have hr : (3 : ℝ) ≤ ((tripartitePatternCollection c).crossDegree
          (finNineBalancedParts (j.succ.cast rfl)) x : ℝ) := by exact_mod_cast h3
      linarith
    · have h3 : 3 ≤ (tripartitePatternCollection c).crossDegree
          (finNineBalancedParts (j.castSucc.cast rfl)) y := by
        rw [SimpleGraph.crossDegree_def, SimpleGraph.crossNeighbors_def]
        simp only [finNineBalancedParts_apply, tripartitePatternCollection_adj] at hy ⊢
        revert y hy c j; decide
      have hr : (3 : ℝ) ≤ ((tripartitePatternCollection c).crossDegree
          (finNineBalancedParts (j.castSucc.cast rfl)) y : ℝ) := by exact_mod_cast h3
      linarith
  · intro i; rw [isPatternPath_iff]
    fin_cases i <;> refine ⟨by decide, fun k ↦ ?_⟩ <;>
      (rw [tripartitePatternCollection_adj]; revert k; decide)
  · simp only [patternPathVerts_def]; decide

end Witness

end Papers.arxiv_2310_04138
