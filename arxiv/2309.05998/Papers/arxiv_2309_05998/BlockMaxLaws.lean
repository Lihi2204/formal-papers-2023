module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lukas Igelbrink, Jasper Ischebeck,
   "Ancestral reproductive bias in continuous time branching trees under various sampling
   schemes", arXiv:2309.05998, https://arxiv.org/abs/2309.05998, DOI:
   https://doi.org/10.1007/s00285-024-02105-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05998.BlockMaxMarkers

import PaperLib.Probability.BranchingProcess.Semigroup
import Mathlib.Probability.Independence.InfinitePi

/-!
# Block-Maximum Density Laws and Winning-Block Symmetry

This module formalizes the winning-block symmetry decomposition and the block-maximum density
laws for deterministic and random block counts (`\label{Lemma1}`, `\eqref{gen1}`,
`\eqref{gen2}` in Section 3, and Section 4) of Jan Lukas Igelbrink and
Jasper Ischebeck, *Ancestral reproductive bias in continuous-time branching trees under various
sampling schemes* (`arXiv:2309.05998`, `II.tex`).

## Main declarations

- `Papers.arxiv_2309_05998.measure_blockArgmax_mem_eq_lintegral`: winning-block symmetry kernel
  for
  i.i.d. enriched blocks `(X k, N k)` independent of `U`.
- `Papers.arxiv_2309_05998.map_blockMaxSup_toReal_eq_withDensity`,
  `Papers.arxiv_2309_05998.map_blockMaxSup_eq_withDensity`: real-valued and `EReal` measure
  forms of the
  fixed-count block-maximum density law (`\label{Lemma1}`, `\eqref{gen1}`) for all `ℓ : ℕ`.
- `Papers.arxiv_2309_05998.map_blockMaxSup_toReal_restrict_eq_eq_withDensity`,
  `Papers.arxiv_2309_05998.map_blockMaxSup_restrict_eq_eq_withDensity`: real-valued and `EReal`
  measure
  forms of the random-count block-maximum density law (`\label{coro2}`, `\eqref{gen2}`) for all
  `ℓ : ℕ`.
- `Papers.arxiv_2309_05998.exists_maxMarkers_witness`: concrete non-vacuity witness constructed
  from
  `Measure.infinitePi` of `binaryOffspringMeasure (1 / 4) (1 / 4) (1 / 2)` and
  `uniformMeasure 0 1`, verifying strictly positive restricted mass at `ℓ = 2`.

## Source correspondence

- `II.tex`:
  - Section 3 (`\label{maxmarkers}`, `\eqref{gen1}`, `II.tex:204-224`):
    `Papers.arxiv_2309_05998.map_blockMaxSup_toReal_eq_withDensity`,
    `Papers.arxiv_2309_05998.map_blockMaxSup_eq_withDensity`.
  - Section 3 (`\label{coro2}`, `\eqref{gen2}`, `II.tex:225-236`):
    `Papers.arxiv_2309_05998.map_blockMaxSup_toReal_restrict_eq_eq_withDensity`,
    `Papers.arxiv_2309_05998.map_blockMaxSup_restrict_eq_eq_withDensity`,
    `Papers.arxiv_2309_05998.exists_maxMarkers_witness`.
  - Section 4 (`II.tex:240-254`):
    `Papers.arxiv_2309_05998.measure_blockArgmax_mem_eq_lintegral`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory

open TauCeti.Probability

private lemma ae_eq_set_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s t : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∈ s ↔ ω ∈ t) : s =ᵐ[P] t := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun ω ⟨hs, ht⟩ ↦ ?_) (ae_iff.mp h),
    measure_mono_null (fun ω ⟨ht, hs⟩ ↦ ?_) (ae_iff.mp h)⟩
  · change ¬(ω ∈ s ↔ ω ∈ t); exact fun hiff ↦ ht (hiff.mp hs)
  · change ¬(ω ∈ s ↔ ω ∈ t); exact fun hiff ↦ hs (hiff.mpr ht)

private lemma pgf_nonneg_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ}
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ pgf X P s := by
  rw [pgf_def]
  exact integral_nonneg fun ω ↦ pow_nonneg hs.1 (X ω)

section BlockLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For an i.i.d. sequence of enriched blocks `(X k, N k)` independent of the uniform markers `U`,
the event that the winning block index `blockArgmax ℓ U N` achieves
`(X (blockArgmax ℓ U N), (blockMaxSup ℓ (blockMax U N)).toReal) ∈ A` decomposes by symmetry into
`ℓ` times the block-`0` integral weighted by `(pgf (N 0) P (blockMax U N 0).toReal) ^ (ℓ - 1)`. -/
theorem measure_blockArgmax_mem_eq_lintegral {α : Type*} [MeasurableSpace α]
    {X : ℕ → Ω → α} {N : ℕ → Ω → ℕ} {U : ℕ → ℕ → Ω → ℝ}
    (hXN_ind : iIndepFun (fun k ω ↦ (X k ω, N k ω)) P)
    (hXN_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, N k ω)) (fun ω ↦ (X 0 ω, N 0 ω)) P P)
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P)
    (hXNU_ind : IndepFun (fun ω k ↦ (X k ω, N k ω)) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P)
    (ℓ : ℕ) {A : Set (α × ℝ)} (hA : MeasurableSet A) :
    P {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω ∧ blockArgmax ℓ U N ω < ℓ ∧
        (X (blockArgmax ℓ U N ω) ω, (blockMaxSup ℓ (blockMax U N) ω).toReal) ∈ A} =
      (ℓ : ℝ≥0∞) * ∫⁻ ω in {ω | 0 < N 0 ω ∧ (X 0 ω, (blockMax U N 0 ω).toReal) ∈ A},
        ENNReal.ofReal ((pgf (N 0) P (blockMax U N 0 ω).toReal) ^ (ℓ - 1)) ∂P := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  obtain ⟨X', N', U', hX'_meas, hN'_meas, hU'_meas, hX_ae, hN_ae, hU_ae,
      hblocks_ind, hblocks_id, hU'_ind, hU'_law⟩ :=
    enriched_block_indep_ident hXN_ind hXN_id hU_ind hU_law hXNU_ind
  have hN_id : ∀ k, IdentDistrib (N k) (N 0) P P :=
    fun k ↦ (hXN_id k).comp measurable_snd
  have hN'_id : ∀ k, IdentDistrib (N' k) (N' 0) P P :=
    fun k ↦ (hblocks_id k).comp (measurable_fst.comp measurable_snd)
  have hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P :=
    hXNU_ind.comp (measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_pi_apply k))
      measurable_id
  have hNU'_ind : IndepFun (fun ω k ↦ N' k ω) (fun ω (p : ℕ × ℕ) ↦ U' p.1 p.2 ω) P := by
    have hN_fun_ae : (fun ω k ↦ N k ω) =ᵐ[P] (fun ω k ↦ N' k ω) := by
      filter_upwards [ae_all_iff.mpr hN_ae] with ω hω
      exact funext hω
    have hU_fun_ae : (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) =ᵐ[P]
        (fun ω (p : ℕ × ℕ) ↦ U' p.1 p.2 ω) := by
      filter_upwards [ae_all_iff.mpr (fun p : ℕ × ℕ ↦ hU_ae p.1 p.2)] with ω hω
      exact funext hω
    exact hNU_ind.congr hN_fun_ae hU_fun_ae
  have hbm'_ind : iIndepFun (blockMax U' N') P :=
    hblocks_ind.comp (fun _ z ↦ z.2.2) (fun _ ↦ measurable_snd.comp measurable_snd)
  have hbm_ae : ∀ k, blockMax U N k =ᵐ[P] blockMax U' N' k := by
    intro k
    have hU_row : ∀ᵐ ω ∂P, ∀ j, U k j ω = U' k j ω := ae_all_iff.mpr (hU_ae k)
    filter_upwards [hN_ae k, hU_row] with ω hNω hUω
    exact blockMax_congr hNω fun j _ ↦ hUω j
  have hX_all_ae : ∀ᵐ ω ∂P, ∀ k, X k ω = X' k ω := ae_all_iff.mpr hX_ae
  have hN_all_ae : ∀ᵐ ω ∂P, ∀ k, N k ω = N' k ω := ae_all_iff.mpr hN_ae
  have hbm_all_ae : ∀ᵐ ω ∂P, ∀ k, blockMax U N k ω = blockMax U' N' k ω :=
    ae_all_iff.mpr hbm_ae
  have hae_pair : ∀ᵐ ω ∂P, ∀ k₁ j₁ k₂ j₂, (k₁, j₁) ≠ (k₂, j₂) → U' k₁ j₁ ω ≠ U' k₂ j₂ ω :=
    ae_pairwise_ne_unif hU'_ind hU'_law
  have hLHS_congr :
      {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω ∧ blockArgmax ℓ U N ω < ℓ ∧
        (X (blockArgmax ℓ U N ω) ω, (blockMaxSup ℓ (blockMax U N) ω).toReal) ∈ A} =ᵐ[P]
      {ω | 0 < ∑ k ∈ Finset.range ℓ, N' k ω ∧ blockArgmax ℓ U' N' ω < ℓ ∧
        (X' (blockArgmax ℓ U' N' ω) ω, (blockMaxSup ℓ (blockMax U' N') ω).toReal) ∈ A} := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [hX_all_ae, hN_all_ae, hbm_all_ae] with ω hXω hNω hbmω
    have hsum : ∑ k ∈ Finset.range ℓ, N k ω = ∑ k ∈ Finset.range ℓ, N' k ω :=
      Finset.sum_congr rfl fun k _ ↦ hNω k
    have harg : blockArgmax ℓ U N ω = blockArgmax ℓ U' N' ω :=
      blockArgmax_congr fun k _ ↦ hbmω k
    have hsup : blockMaxSup ℓ (blockMax U N) ω = blockMaxSup ℓ (blockMax U' N') ω :=
      blockMaxSup_congr fun k _ ↦ hbmω k
    simp [hsum, harg, hsup, hXω]
  let E (k : ℕ) : Set Ω :=
    {ω | 0 < N' k ω ∧ (X' k ω, (blockMax U' N' k ω).toReal) ∈ A ∧
      ∀ m ∈ (Finset.range ℓ).erase k, blockMax U' N' m ω < blockMax U' N' k ω}
  have hE_part :
      {ω | 0 < ∑ k ∈ Finset.range ℓ, N' k ω ∧ blockArgmax ℓ U' N' ω < ℓ ∧
        (X' (blockArgmax ℓ U' N' ω) ω, (blockMaxSup ℓ (blockMax U' N') ω).toReal) ∈ A} =ᵐ[P]
      ⋃ k ∈ Finset.range ℓ, E k := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [hae_pair] with ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, E, Finset.mem_erase]
    constructor
    · rintro ⟨hsum, hlt, hA_mem⟩
      refine ⟨blockArgmax ℓ U' N' ω, hlt, ?_, ?_, fun m ⟨hm_ne, hm_lt⟩ ↦ ?_⟩
      · exact pos_apply_blockArgmax U' N' hsum
      · rwa [blockMax_blockArgmax hℓ U' N' ω]
      · have hle : blockMax U' N' m ω ≤ blockMax U' N' (blockArgmax ℓ U' N' ω) ω := by
          rw [blockMax_blockArgmax hℓ U' N' ω]
          exact (blockMaxSup_le_iff ℓ _ ω _).mp le_rfl m hm_lt
        refine lt_of_le_of_ne hle fun hEq ↦ ?_
        have hpos_win : 0 < N' (blockArgmax ℓ U' N' ω) ω := pos_apply_blockArgmax U' N' hsum
        have hne_bot : blockMax U' N' m ω ≠ ⊥ := by
          rw [hEq]
          exact (blockMax_eq_bot_iff U' N' _ ω).not.mpr hpos_win.ne'
        have hpos_m : 0 < N' m ω :=
          Nat.pos_of_ne_zero ((blockMax_eq_bot_iff U' N' m ω).not.mp hne_bot)
        obtain ⟨jm, _, hjm⟩ := Finset.exists_mem_eq_sup'
          (Finset.nonempty_range_iff.mpr hpos_m.ne') (fun j ↦ (U' m j ω : EReal))
        obtain ⟨jw, _, hjw⟩ := Finset.exists_mem_eq_sup'
          (Finset.nonempty_range_iff.mpr hpos_win.ne')
          (fun j ↦ (U' (blockArgmax ℓ U' N' ω) j ω : EReal))
        have hU_eq : U' m jm ω = U' (blockArgmax ℓ U' N' ω) jw ω := by
          apply EReal.coe_injective
          have hm' : (U' m jm ω : EReal) = blockMax U' N' m ω := by
            rw [← hjm, Finset.sup'_eq_sup, ← blockMax_def]
          have hw' : (U' (blockArgmax ℓ U' N' ω) jw ω : EReal) =
              blockMax U' N' (blockArgmax ℓ U' N' ω) ω := by
            rw [← hjw, Finset.sup'_eq_sup, ← blockMax_def]
          exact hm'.trans (hEq.trans hw'.symm)
        exact hω m jm (blockArgmax ℓ U' N' ω) jw (fun heq ↦ hm_ne (Prod.ext_iff.mp heq).1) hU_eq
    · rintro ⟨k, hk_lt, hk_pos, hk_A, hk_strict⟩
      have harg_k : blockArgmax ℓ U' N' ω = k := by
        rw [blockArgmax_eq_iff hℓ]
        refine ⟨Finset.mem_range.mpr hk_lt, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
        · by_cases hmk : m = k
          · subst m; exact le_rfl
          · exact (hk_strict m ⟨hmk, Finset.mem_range.mp hm⟩).le
        · have hm' : m < ℓ := (Finset.mem_range.mp hm).trans hk_lt
          exact hk_strict m ⟨(Finset.mem_range.mp hm).ne, hm'⟩
      have hsum_pos : 0 < ∑ m ∈ Finset.range ℓ, N' m ω :=
        lt_of_lt_of_le hk_pos
          (Finset.single_le_sum (f := fun m ↦ N' m ω) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr hk_lt))
      refine ⟨hsum_pos, harg_k.symm ▸ hk_lt, ?_⟩
      rwa [harg_k, ← blockMax_blockArgmax hℓ U' N' ω, harg_k]
  have hE_meas : ∀ k ∈ Finset.range ℓ, MeasurableSet (E k) := fun k _ ↦ by
    have h1 : MeasurableSet {ω | 0 < N' k ω} :=
      (hN'_meas k) (measurableSet_Ioi (a := 0))
    have h2 : MeasurableSet {ω | (X' k ω, (blockMax U' N' k ω).toReal) ∈ A} :=
      ((hX'_meas k).prodMk (measurable_blockMax (hU'_meas k) (hN'_meas k)).ereal_toReal) hA
    have h3 : MeasurableSet
        {ω | ∀ m ∈ (Finset.range ℓ).erase k, blockMax U' N' m ω < blockMax U' N' k ω} := by
      rw [show {ω | ∀ m ∈ (Finset.range ℓ).erase k, blockMax U' N' m ω < blockMax U' N' k ω} =
          ⋂ m ∈ (Finset.range ℓ).erase k, {ω | blockMax U' N' m ω < blockMax U' N' k ω} by
        ext ω; simp]
      exact Finset.measurableSet_biInter _ fun m _ ↦
        measurableSet_lt (measurable_blockMax (hU'_meas m) (hN'_meas m))
          (measurable_blockMax (hU'_meas k) (hN'_meas k))
    exact h1.inter (h2.inter h3)
  have hE_disj : (Finset.range ℓ : Set ℕ).PairwiseDisjoint E := by
    intro k₁ hk₁ k₂ hk₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    have hlt1 : blockMax U' N' k₂ ω < blockMax U' N' k₁ ω :=
      h1.2.2 k₂ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_coe.mp hk₂⟩)
    have hlt2 : blockMax U' N' k₁ ω < blockMax U' N' k₂ ω :=
      h2.2.2 k₁ (Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hk₁⟩)
    exact (hlt1.trans hlt2).false
  let Ay : Set (α × ℕ × EReal) := {y | 0 < y.2.1 ∧ (y.1, y.2.2.toReal) ∈ A}
  have hAy_meas : MeasurableSet Ay :=
    (measurable_fst.comp measurable_snd) (measurableSet_Ioi (a := 0)) |>.inter
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd).ereal_toReal) hA)
  let φ : α × ℕ × EReal → ℝ≥0∞ := fun y ↦
    if y.2.2.toReal ∈ Icc (0 : ℝ) 1 then
      ENNReal.ofReal (1 * (pgf (N 0) P y.2.2.toReal) ^ (ℓ - 1)) else 0
  have hφ_meas : Measurable φ :=
    (measurable_blockMax_density_real_factor (hN_id 0).aemeasurable_fst 1 (ℓ - 1)).comp
      (measurable_snd.comp measurable_snd).ereal_toReal
  let Y₀ (ω : Ω) : α × ℕ × EReal := (X' 0 ω, N' 0 ω, blockMax U' N' 0 ω)
  have hY₀_meas : Measurable Y₀ :=
    (hX'_meas 0).prodMk ((hN'_meas 0).prodMk (measurable_blockMax (hU'_meas 0) (hN'_meas 0)))
  have hE_val : ∀ k ∈ Finset.range ℓ,
      P (E k) = ∫⁻ ω in {ω | 0 < N 0 ω ∧ (X 0 ω, (blockMax U N 0 ω).toReal) ∈ A},
        ENNReal.ofReal ((pgf (N 0) P (blockMax U N 0 ω).toReal) ^ (ℓ - 1)) ∂P := by
    intro k hk
    let ιk := {m : ℕ // m ∈ (Finset.range ℓ).erase k}
    let Yk (ω : Ω) : α × ℕ × EReal := (X' k ω, N' k ω, blockMax U' N' k ω)
    let Zk (ω : Ω) (m : ιk) : EReal := blockMax U' N' m.1 ω
    have hYk_meas : Measurable Yk :=
      (hX'_meas k).prodMk ((hN'_meas k).prodMk (measurable_blockMax (hU'_meas k) (hN'_meas k)))
    have hZk_meas : Measurable Zk :=
      measurable_pi_iff.mpr fun m ↦ measurable_blockMax (hU'_meas m.1) (hN'_meas m.1)
    have hYZ_ind : IndepFun Yk Zk P := by
      let S₁ : Finset ℕ := {k}
      let S₂ : Finset ℕ := (Finset.range ℓ).erase k
      have hS12 : Disjoint S₁ S₂ := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase k _)
      have hblocks_meas : ∀ m, Measurable fun ω ↦ (X' m ω, N' m ω, blockMax U' N' m ω) :=
        fun m ↦ (hX'_meas m).prodMk
          ((hN'_meas m).prodMk (measurable_blockMax (hU'_meas m) (hN'_meas m)))
      have hind_set := hblocks_ind.indepFun_finset S₁ S₂ hS12 hblocks_meas
      have hkS₁ : k ∈ S₁ := Finset.mem_singleton_self k
      have hφ1 : Measurable (fun f : (i : S₁) → α × ℕ × EReal ↦
          f (⟨k, hkS₁⟩ : S₁)) :=
        measurable_pi_apply (⟨k, hkS₁⟩ : S₁)
      have hφ2 : Measurable (fun f : (i : S₂) → α × ℕ × EReal ↦ fun m : ιk ↦ (f m).2.2) :=
        measurable_pi_iff.mpr fun m ↦
          (measurable_snd.comp measurable_snd).comp (measurable_pi_apply m)
      exact hind_set.comp hφ1 hφ2
    let Sk : Set ((α × ℕ × EReal) × (ιk → EReal)) :=
      {p | 0 < p.1.2.1 ∧ (p.1.1, p.1.2.2.toReal) ∈ A ∧ ∀ m : ιk, p.2 m < p.1.2.2}
    have hSk_meas : MeasurableSet Sk := by
      have h1 : MeasurableSet {p : (α × ℕ × EReal) × (ιk → EReal) | 0 < p.1.2.1} :=
        (measurable_fst.comp (measurable_snd.comp measurable_fst)) (measurableSet_Ioi (a := 0))
      have h2 : MeasurableSet {p : (α × ℕ × EReal) × (ιk → EReal) |
          (p.1.1, p.1.2.2.toReal) ∈ A} :=
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).ereal_toReal)) hA
      have h3 : MeasurableSet {p : (α × ℕ × EReal) × (ιk → EReal) |
          ∀ m : ιk, p.2 m < p.1.2.2} := by
        rw [show {p : (α × ℕ × EReal) × (ιk → EReal) | ∀ m : ιk, p.2 m < p.1.2.2} =
            ⋂ m : ιk, {p | p.2 m < p.1.2.2} by ext p; simp]
        exact MeasurableSet.iInter fun m ↦
          measurableSet_lt ((measurable_pi_apply m).comp measurable_snd)
            (measurable_snd.comp (measurable_snd.comp measurable_fst))
      exact h1.inter (h2.inter h3)
    have hE_pre : E k = (fun ω ↦ (Yk ω, Zk ω)) ⁻¹' Sk := by
      ext ω
      simp [E, Sk, Yk, Zk, ιk]
    rw [hE_pre, ← Measure.map_apply (hYk_meas.prodMk hZk_meas) hSk_meas,
      hYZ_ind.map_prod_eq_prod_map_map hYk_meas.aemeasurable hZk_meas.aemeasurable,
      Measure.prod_apply hSk_meas]
    have hprod_ind : (fun y : α × ℕ × EReal ↦ (P.map Zk) (Prod.mk y ⁻¹' Sk)) =
        Ay.indicator (fun y ↦ (P.map Zk) (Prod.mk y ⁻¹' Sk)) := by
      funext y
      by_cases hy : y ∈ Ay
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        have hpre : Prod.mk y ⁻¹' Sk = ∅ := by
          ext z
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sk, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _⟩
          exact hy ⟨h1, h2⟩
        rw [hpre, measure_empty]
    rw [hprod_ind, lintegral_indicator hAy_meas,
      setLIntegral_map hAy_meas (measurable_measure_prodMk_left hSk_meas) hYk_meas]
    have hZ_eval : ∀ ω ∈ Yk ⁻¹' Ay,
        (P.map Zk) (Prod.mk (Yk ω) ⁻¹' Sk) =
          (P.map Zk) {z : ιk → EReal | ∀ m : ιk, z m < blockMax U' N' k ω} := by
      intro ω hω
      congr 1
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sk, Yk]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Ay, Yk] at hω
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hω.1, hω.2, h⟩⟩
    have hZ_eq_φ : ∀ᵐ ω ∂P.restrict (Yk ⁻¹' Ay),
        (P.map Zk) (Prod.mk (Yk ω) ⁻¹' Sk) = φ (Yk ω) := by
      rw [ae_restrict_iff' (hYk_meas hAy_meas)]
      filter_upwards [ae_toReal_blockMax_mem_Ioc hU'_law k] with ω hIoc hω
      rw [hZ_eval ω hω]
      have hpos : 0 < N' k ω := hω.1
      have hs_Ioc : (blockMax U' N' k ω).toReal ∈ Ioc (0 : ℝ) 1 := hIoc hpos
      have hs_Icc : (blockMax U' N' k ω).toReal ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs_Ioc
      have hpreZ : Zk ⁻¹' {z : ιk → EReal | ∀ m : ιk, z m < blockMax U' N' k ω} =
          ⋂ m ∈ (Finset.range ℓ).erase k,
            blockMax U' N' m ⁻¹' Iio (((blockMax U' N' k ω).toReal : ℝ) : EReal) := by
        ext ω'
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_Iio,
          coe_toReal_blockMax_of_pos U' N' hpos, Zk]
        exact ⟨fun h m hm ↦ h ⟨m, hm⟩, fun h m ↦ h m.1 m.2⟩
      rw [Measure.map_apply hZk_meas (by
            rw [show {z : ιk → EReal | ∀ m : ιk, z m < blockMax U' N' k ω} =
                ⋂ m : ιk, (fun z : ιk → EReal ↦ z m) ⁻¹' Iio (blockMax U' N' k ω) by
              ext z; simp]
            exact MeasurableSet.iInter fun m ↦ (measurable_pi_apply m) measurableSet_Iio),
        hpreZ,
        hbm'_ind.measure_inter_preimage_eq_mul ((Finset.range ℓ).erase k)
          (fun m _ ↦ measurableSet_Iio)]
      have hfac : ∀ m : ℕ,
          P (blockMax U' N' m ⁻¹' Iio ((blockMax U' N' k ω).toReal : EReal)) =
            ENNReal.ofReal (pgf (N 0) P (blockMax U' N' k ω).toReal) := by
        intro m
        have hpgf_eq : pgf (N' 0) P (blockMax U' N' k ω).toReal =
            pgf (N 0) P (blockMax U' N' k ω).toReal :=
          congrFun (pgf_congr_ae (hN_ae 0).symm) _
        rw [← hpgf_eq]
        exact measure_blockMax_lt_eq_pgf hN'_id hU'_ind hU'_law hNU'_ind m hs_Icc
      simp_rw [hfac, Finset.prod_const, Finset.card_erase_of_mem hk, Finset.card_range]
      simp only [φ, Yk, hs_Icc, ↓reduceIte, one_mul]
      exact (ENNReal.ofReal_pow (pgf_nonneg_of_mem_Icc hs_Icc) (ℓ - 1)).symm
    rw [lintegral_congr_ae hZ_eq_φ, ← setLIntegral_map hAy_meas hφ_meas hYk_meas,
      (hblocks_id k).map_eq, setLIntegral_map hAy_meas hφ_meas hY₀_meas]
    have hY₀_pre : Y₀ ⁻¹' Ay =ᵐ[P]
        {ω | 0 < N 0 ω ∧ (X 0 ω, (blockMax U N 0 ω).toReal) ∈ A} := by
      refine ae_eq_set_of_ae ?_
      filter_upwards [hX_ae 0, hN_ae 0, hbm_ae 0] with ω hXω hNω hbmω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Ay, Y₀, hXω, hNω, hbmω]
    have hY₀_eq :
        ∫⁻ ω in Y₀ ⁻¹' Ay, φ (Y₀ ω) ∂P =
          ∫⁻ ω in Y₀ ⁻¹' Ay,
            ENNReal.ofReal ((pgf (N 0) P (blockMax U N 0 ω).toReal) ^ (ℓ - 1)) ∂P := by
      refine lintegral_congr_ae ?_
      change ∀ᵐ ω ∂P.restrict (Y₀ ⁻¹' Ay),
        φ (Y₀ ω) = ENNReal.ofReal ((pgf (N 0) P (blockMax U N 0 ω).toReal) ^ (ℓ - 1))
      rw [ae_restrict_iff' (hY₀_meas hAy_meas)]
      filter_upwards [ae_toReal_blockMax_mem_Ioc hU_law 0, hN_ae 0, hbm_ae 0]
        with ω hIoc hNω hbmω hω
      have hpos0 : 0 < N 0 ω := by
        simpa [Ay, Y₀, ← hNω] using hω.1
      have hs_Icc : (blockMax U N 0 ω).toReal ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (hIoc hpos0)
      simp only [φ, Y₀, ← hbmω, hs_Icc, ↓reduceIte, one_mul]
    rw [hY₀_eq, Measure.restrict_congr_set hY₀_pre]
  rw [measure_congr hLHS_congr, measure_congr hE_part,
    measure_biUnion_finset hE_disj hE_meas]
  simp_rw [Finset.sum_congr rfl hE_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- For all `ℓ : ℕ`, `(P.restrict {ω | 0 < ∑ k ∈ range ℓ, N k ω}).map
(fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal)` equals
`((P.restrict {ω | 0 < N 0 ω}).map (fun ω ↦ (blockMax U N 0 ω).toReal)).withDensity` of
`ℓ * (pgf (N 0) P s) ^ (ℓ - 1)` on `[0, 1]`. -/
theorem map_blockMaxSup_toReal_eq_withDensity {N : ℕ → Ω → ℕ} {U : ℕ → ℕ → Ω → ℝ}
    (hN_ind : iIndepFun N P) (hN_id : ∀ k, IdentDistrib (N k) (N 0) P P)
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P)
    (hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P) (ℓ : ℕ) :
    ((P.restrict {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω}).map
        (fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal)) =
      ((P.restrict {ω | 0 < N 0 ω}).map
        (fun ω ↦ (blockMax U N 0 ω).toReal)).withDensity
          (fun s ↦ if s ∈ Icc (0 : ℝ) 1 then
            ENNReal.ofReal ((ℓ : ℝ) * (pgf (N 0) P s) ^ (ℓ - 1)) else 0) := by
  let X : ℕ → Ω → Unit := fun _ _ ↦ ()
  have hXN_ind : iIndepFun (fun k ω ↦ (X k ω, N k ω)) P :=
    hN_ind.comp (fun _ n ↦ ((), n)) (fun _ ↦ measurable_const.prodMk measurable_id)
  have hXN_id : ∀ k, IdentDistrib (fun ω ↦ (X k ω, N k ω)) (fun ω ↦ (X 0 ω, N 0 ω)) P P :=
    fun k ↦ (hN_id k).comp (measurable_const.prodMk measurable_id)
  have hXNU_ind : IndepFun (fun ω k ↦ (X k ω, N k ω)) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P :=
    hNU_ind.comp (measurable_pi_iff.mpr fun k ↦ measurable_const.prodMk (measurable_pi_apply k))
      measurable_id
  obtain ⟨_, N', U', _, hN'_meas, hU'_meas, _, hN_ae, hU_ae, _, _, _, _⟩ :=
    enriched_block_indep_ident hXN_ind hXN_id hU_ind hU_law hXNU_ind
  let ρ : ℝ → ℝ≥0∞ := fun s ↦
    if s ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal ((ℓ : ℝ) * (pgf (N 0) P s) ^ (ℓ - 1)) else 0
  let ρ₁ : ℝ → ℝ≥0∞ := fun s ↦
    if s ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (1 * (pgf (N 0) P s) ^ (ℓ - 1)) else 0
  have hρ_meas : Measurable ρ :=
    measurable_blockMax_density_real_factor (hN_id 0).aemeasurable_fst ℓ (ℓ - 1)
  have hρ₁_meas : Measurable ρ₁ :=
    measurable_blockMax_density_real_factor (hN_id 0).aemeasurable_fst 1 (ℓ - 1)
  have hbm_ae : ∀ k, blockMax U N k =ᵐ[P] blockMax U' N' k := fun k ↦ by
    filter_upwards [hN_ae k, ae_all_iff.mpr (hU_ae k)] with ω hNω hUω
    exact blockMax_congr hNω fun j _ ↦ hUω j
  have hsup_meas : Measurable fun ω ↦ (blockMaxSup ℓ (blockMax U' N') ω).toReal :=
    (measurable_blockMaxSup ℓ fun k _ ↦
      measurable_blockMax (hU'_meas k) (hN'_meas k)).ereal_toReal
  have hbm0_meas : Measurable fun ω ↦ (blockMax U' N' 0 ω).toReal :=
    (measurable_blockMax (hU'_meas 0) (hN'_meas 0)).ereal_toReal
  have hsup_ae : (fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal) =ᵐ[P]
      (fun ω ↦ (blockMaxSup ℓ (blockMax U' N') ω).toReal) := by
    filter_upwards [ae_all_iff.mpr hbm_ae] with ω hω
    exact congrArg EReal.toReal (blockMaxSup_congr fun k _ ↦ hω k)
  have hset_sup_ae : {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω} =ᵐ[P]
      {ω | 0 < ∑ k ∈ Finset.range ℓ, N' k ω} := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [ae_all_iff.mpr hN_ae] with ω hNω
    simp [Finset.sum_congr rfl fun k _ ↦ hNω k]
  have hset_0_ae : {ω | 0 < N 0 ω} =ᵐ[P] {ω | 0 < N' 0 ω} := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [hN_ae 0] with ω hNω
    simp [hNω]
  have hmapL : (P.restrict {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω}).map
      (fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal) =
      (P.restrict {ω | 0 < ∑ k ∈ Finset.range ℓ, N' k ω}).map
        (fun ω ↦ (blockMaxSup ℓ (blockMax U' N') ω).toReal) := by
    rw [Measure.restrict_congr_set hset_sup_ae]
    exact Measure.map_congr (ae_restrict_of_ae hsup_ae)
  have hmapR : (P.restrict {ω | 0 < N 0 ω}).map (fun ω ↦ (blockMax U N 0 ω).toReal) =
      (P.restrict {ω | 0 < N' 0 ω}).map (fun ω ↦ (blockMax U' N' 0 ω).toReal) := by
    rw [Measure.restrict_congr_set hset_0_ae]
    exact Measure.map_congr (ae_restrict_of_ae ((hbm_ae 0).mono fun _ h ↦ congrArg EReal.toReal h))
  rw [hmapL, hmapR]
  ext B hB
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · have hS_meas : MeasurableSet {ω | 0 < ∑ k ∈ Finset.range ℓ, N' k ω} := by
      change MeasurableSet ((fun ω ↦ ∑ k ∈ Finset.range ℓ, N' k ω) ⁻¹' Ioi 0)
      exact (Finset.measurable_sum _ fun k _ ↦ hN'_meas k) measurableSet_Ioi
    have hS0_meas : MeasurableSet {ω | 0 < N' 0 ω} := hN'_meas 0 measurableSet_Ioi
    rw [Measure.map_apply hsup_meas hB, Measure.restrict_apply' hS_meas]
    have hset_L : (fun ω ↦ (blockMaxSup ℓ (blockMax U' N') ω).toReal) ⁻¹' B ∩
        {ω | 0 < ∑ k ∈ Finset.range ℓ, N' k ω} =ᵐ[P]
        {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω ∧ blockArgmax ℓ U N ω < ℓ ∧
          (X (blockArgmax ℓ U N ω) ω, (blockMaxSup ℓ (blockMax U N) ω).toReal) ∈
            (Set.univ ×ˢ B)} := by
      refine ae_eq_set_of_ae ?_
      filter_upwards [ae_all_iff.mpr hN_ae, ae_all_iff.mpr hbm_ae] with ω hNω hbmω
      have hsum : ∑ k ∈ Finset.range ℓ, N' k ω = ∑ k ∈ Finset.range ℓ, N k ω :=
        Finset.sum_congr rfl fun k _ ↦ (hNω k).symm
      have hsup : blockMaxSup ℓ (blockMax U' N') ω = blockMaxSup ℓ (blockMax U N) ω :=
        blockMaxSup_congr fun k _ ↦ (hbmω k).symm
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod,
        Set.mem_univ, true_and, hsum, hsup]
      exact ⟨fun ⟨hBω, hpos⟩ ↦ ⟨hpos, blockArgmax_lt hℓ U N ω, hBω⟩,
        fun ⟨hpos, _, hBω⟩ ↦ ⟨hBω, hpos⟩⟩
    rw [measure_congr hset_L,
      measure_blockArgmax_mem_eq_lintegral hXN_ind hXN_id hU_ind hU_law hXNU_ind ℓ
        (MeasurableSet.univ.prod hB),
      withDensity_apply _ hB, setLIntegral_map hB hρ_meas hbm0_meas,
      Measure.restrict_restrict (hbm0_meas hB)]
    have hset_R : {ω | 0 < N 0 ω ∧ (X 0 ω, (blockMax U N 0 ω).toReal) ∈ (Set.univ ×ˢ B)} =ᵐ[P]
        (fun ω ↦ (blockMax U' N' 0 ω).toReal) ⁻¹' B ∩ {ω | 0 < N' 0 ω} := by
      refine ae_eq_set_of_ae ?_
      filter_upwards [hN_ae 0, hbm_ae 0] with ω hNω hbmω
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_inter_iff,
        Set.mem_preimage, hNω, hbmω, and_comm]
    rw [Measure.restrict_congr_set hset_R]
    have hLHS_congr :
        (ℓ : ℝ≥0∞) * ∫⁻ ω in (fun ω ↦ (blockMax U' N' 0 ω).toReal) ⁻¹' B ∩ {ω | 0 < N' 0 ω},
            ENNReal.ofReal ((pgf (N 0) P (blockMax U N 0 ω).toReal) ^ (ℓ - 1)) ∂P =
          (ℓ : ℝ≥0∞) * ∫⁻ ω in (fun ω ↦ (blockMax U' N' 0 ω).toReal) ⁻¹' B ∩
              {ω | 0 < N' 0 ω},
            ρ₁ (blockMax U' N' 0 ω).toReal ∂P := by
      congr 1
      refine lintegral_congr_ae ?_
      change ∀ᵐ ω ∂P.restrict ((fun ω ↦ (blockMax U' N' 0 ω).toReal) ⁻¹' B ∩ {ω | 0 < N' 0 ω}),
        ENNReal.ofReal ((pgf (N 0) P (blockMax U N 0 ω).toReal) ^ (ℓ - 1)) =
          ρ₁ (blockMax U' N' 0 ω).toReal
      rw [ae_restrict_iff' ((hbm0_meas hB).inter hS0_meas)]
      filter_upwards [ae_toReal_blockMax_mem_Ioc hU_law 0, hN_ae 0, hbm_ae 0] with ω hIoc hNω hbmω
        hmem
      have hpos0 : 0 < N 0 ω := hNω ▸ hmem.2
      have hs_Icc : (blockMax U N 0 ω).toReal ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (hIoc hpos0)
      simp only [ρ₁, ← hbmω, hs_Icc, ↓reduceIte, one_mul]
    have hconst_mul :
        (ℓ : ℝ≥0∞) * ∫⁻ ω in (fun ω ↦ (blockMax U' N' 0 ω).toReal) ⁻¹' B ∩
            {ω | 0 < N' 0 ω}, ρ₁ (blockMax U' N' 0 ω).toReal ∂P =
          ∫⁻ ω in (fun ω ↦ (blockMax U' N' 0 ω).toReal) ⁻¹' B ∩ {ω | 0 < N' 0 ω},
            (ℓ : ℝ≥0∞) * ρ₁ (blockMax U' N' 0 ω).toReal ∂P := by
      have hm : Measurable fun ω ↦ ρ₁ (blockMax U' N' 0 ω).toReal := hρ₁_meas.comp hbm0_meas
      exact (lintegral_const_mul _ hm).symm
    rw [hLHS_congr, hconst_mul]
    refine lintegral_congr_ae ?_
    change ∀ᵐ ω ∂P.restrict ((fun ω ↦ (blockMax U' N' 0 ω).toReal) ⁻¹' B ∩ {ω | 0 < N' 0 ω}),
      (ℓ : ℝ≥0∞) * ρ₁ (blockMax U' N' 0 ω).toReal = ρ (blockMax U' N' 0 ω).toReal
    rw [ae_restrict_iff' ((hbm0_meas hB).inter hS0_meas)]
    filter_upwards [ae_toReal_blockMax_mem_Ioc hU_law 0, hN_ae 0, hbm_ae 0] with ω hIoc hNω hbmω
      hmem
    have hpos0 : 0 < N 0 ω := hNω ▸ hmem.2
    have hs_Icc : (blockMax U N 0 ω).toReal ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (hIoc hpos0)
    have hs_Icc' : (blockMax U' N' 0 ω).toReal ∈ Icc (0 : ℝ) 1 := by rwa [← hbmω]
    simp only [ρ, ρ₁, hs_Icc', ↓reduceIte, one_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg ℓ)]

/-- For all `ℓ : ℕ`,
`(P.restrict {ω | 0 < ∑ k ∈ range ℓ, N k ω}).map (blockMaxSup ℓ (blockMax U N))` equals
`((P.restrict {ω | 0 < N 0 ω}).map (blockMax U N 0)).withDensity` of
`ℓ * (pgf (N 0) P s.toReal) ^ (ℓ - 1)` on `[0, 1]` in `EReal`. -/
theorem map_blockMaxSup_eq_withDensity {N : ℕ → Ω → ℕ} {U : ℕ → ℕ → Ω → ℝ}
    (hN_ind : iIndepFun N P) (hN_id : ∀ k, IdentDistrib (N k) (N 0) P P)
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P)
    (hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P) (ℓ : ℕ) :
    ((P.restrict {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω}).map
        (blockMaxSup ℓ (blockMax U N))) =
      ((P.restrict {ω | 0 < N 0 ω}).map (blockMax U N 0)).withDensity
        (fun s : EReal ↦ if s ∈ Icc (0 : EReal) 1 then
          ENNReal.ofReal ((ℓ : ℝ) * (pgf (N 0) P s.toReal) ^ (ℓ - 1)) else 0) := by
  let N' (k : ℕ) : Ω → ℕ := (hN_id k).aemeasurable_fst.mk (N k)
  let U' (k j : ℕ) : Ω → ℝ := (hU_law k j).aemeasurable.mk (U k j)
  have hN_ae : ∀ k, N k =ᵐ[P] N' k := fun k ↦ (hN_id k).aemeasurable_fst.ae_eq_mk
  have hU_ae : ∀ k j, U k j =ᵐ[P] U' k j := fun k j ↦ (hU_law k j).aemeasurable.ae_eq_mk
  have hN'_meas : ∀ k, Measurable (N' k) := fun k ↦ (hN_id k).aemeasurable_fst.measurable_mk
  have hU'_meas : ∀ k j, Measurable (U' k j) := fun k j ↦ (hU_law k j).aemeasurable.measurable_mk
  have hbm_ae : ∀ k, blockMax U N k =ᵐ[P] blockMax U' N' k := fun k ↦ by
    filter_upwards [hN_ae k, ae_all_iff.mpr (hU_ae k)] with ω hNω hUω
    exact blockMax_congr hNω fun j _ ↦ hUω j
  have hsup_meas' : Measurable (blockMaxSup ℓ (blockMax U' N')) :=
    measurable_blockMaxSup ℓ fun k _ ↦ measurable_blockMax (hU'_meas k) (hN'_meas k)
  have hbm0_meas' : Measurable (blockMax U' N' 0) :=
    measurable_blockMax (hU'_meas 0) (hN'_meas 0)
  have hsup_ae : blockMaxSup ℓ (blockMax U N) =ᵐ[P] blockMaxSup ℓ (blockMax U' N') := by
    filter_upwards [ae_all_iff.mpr hbm_ae] with ω hω
    exact blockMaxSup_congr fun k _ ↦ hω k
  have hset_sup_ae : {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω} =ᵐ[P]
      {ω | 0 < ∑ k ∈ Finset.range ℓ, N' k ω} :=
    ae_eq_set_of_ae ((ae_all_iff.mpr hN_ae).mono fun ω hNω ↦ by
      simp [Finset.sum_congr rfl fun k _ ↦ hNω k])
  have hset_0_ae : {ω | 0 < N 0 ω} =ᵐ[P] {ω | 0 < N' 0 ω} :=
    ae_eq_set_of_ae ((hN_ae 0).mono fun ω hNω ↦ by simp [hNω])
  have hS_meas' : MeasurableSet {ω | 0 < ∑ k ∈ Finset.range ℓ, N' k ω} :=
    (Finset.measurable_sum _ fun k _ ↦ hN'_meas k) measurableSet_Ioi
  have hS0_meas' : MeasurableSet {ω | 0 < N' 0 ω} := hN'_meas 0 measurableSet_Ioi
  have hL_map : (P.restrict {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω}).map
      (blockMaxSup ℓ (blockMax U N)) =
      ((P.restrict {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω}).map
        (fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal)).map Real.toEReal := by
    rw [Measure.restrict_congr_set hset_sup_ae, Measure.map_congr (ae_restrict_of_ae hsup_ae),
      Measure.map_congr (ae_restrict_of_ae (hsup_ae.mono fun _ h ↦ congrArg EReal.toReal h)),
      Measure.map_map continuous_coe_real_ereal.measurable hsup_meas'.ereal_toReal]
    refine Measure.map_congr ?_
    change ∀ᵐ ω ∂P.restrict {ω | 0 < ∑ k ∈ Finset.range ℓ, N' k ω},
      blockMaxSup ℓ (blockMax U' N') ω = ((blockMaxSup ℓ (blockMax U' N') ω).toReal : EReal)
    rw [ae_restrict_iff' hS_meas']
    exact ae_of_all P fun ω hω ↦ (coe_toReal_blockMaxSup_of_sum_pos ℓ U' N' hω).symm
  have hR_map : (P.restrict {ω | 0 < N 0 ω}).map (blockMax U N 0) =
      ((P.restrict {ω | 0 < N 0 ω}).map (fun ω ↦ (blockMax U N 0 ω).toReal)).map
        Real.toEReal := by
    rw [Measure.restrict_congr_set hset_0_ae, Measure.map_congr (ae_restrict_of_ae (hbm_ae 0)),
      Measure.map_congr (ae_restrict_of_ae ((hbm_ae 0).mono fun _ h ↦ congrArg EReal.toReal h)),
      Measure.map_map continuous_coe_real_ereal.measurable hbm0_meas'.ereal_toReal]
    refine Measure.map_congr ?_
    change ∀ᵐ ω ∂P.restrict {ω | 0 < N' 0 ω},
      blockMax U' N' 0 ω = ((blockMax U' N' 0 ω).toReal : EReal)
    rw [ae_restrict_iff' hS0_meas']
    exact ae_of_all P fun ω hω ↦ (coe_toReal_blockMax_of_pos U' N' hω).symm
  let ρE : EReal → ℝ≥0∞ := fun s ↦
    if s ∈ Icc (0 : EReal) 1 then
      ENNReal.ofReal ((ℓ : ℝ) * (pgf (N 0) P s.toReal) ^ (ℓ - 1)) else 0
  let ρR : ℝ → ℝ≥0∞ := fun s ↦
    if s ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal ((ℓ : ℝ) * (pgf (N 0) P s) ^ (ℓ - 1)) else 0
  have hρE_meas : Measurable ρE :=
    measurable_blockMax_density_ereal_factor (hN_id 0).aemeasurable_fst ℓ (ℓ - 1)
  have hρ_comp : ∀ s : ℝ, ρR s = ρE (s : EReal) := fun s ↦ by
    have h01 : ((0 : EReal) ≤ (s : EReal) ∧ (s : EReal) ≤ 1) ↔ (0 ≤ s ∧ s ≤ 1) := by
      simp [← EReal.coe_zero, ← EReal.coe_one, EReal.coe_le_coe_iff]
    by_cases h1 : (s : EReal) ∈ Icc (0 : EReal) 1 <;>
      by_cases h2 : s ∈ Icc (0 : ℝ) 1 <;>
      simp only [ρE, ρR, h1, h2, ↓reduceIte, EReal.toReal_coe]
    · exact absurd (h01.mp h1) h2
    · exact absurd (h01.mpr h2) h1
  rw [hL_map, hR_map, map_blockMaxSup_toReal_eq_withDensity hN_ind hN_id hU_ind hU_law hNU_ind ℓ]
  ext B hB
  rw [Measure.map_apply continuous_coe_real_ereal.measurable hB,
    withDensity_apply _ (continuous_coe_real_ereal.measurable hB),
    withDensity_apply _ hB,
    setLIntegral_map hB hρE_meas continuous_coe_real_ereal.measurable]
  refine lintegral_congr_ae (ae_of_all _ hρ_comp)

end BlockLaws

section RandomBlockCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- If `L : Ω → ℕ` is `AEMeasurable` and independent of `(N, U)`, then for all `ℓ : ℕ` the law of
`(blockMaxSup ℓ (blockMax U N)).toReal` restricted to `{ω | L ω = ℓ ∧ 0 < ∑ k ∈ range ℓ, N k ω}`
has density `ℓ * P.real {ω | L ω = ℓ} * (pgf (N 0) P s) ^ (ℓ - 1)` on `[0, 1]` with respect to
`(P.restrict {ω | 0 < N 0 ω}).map (fun ω ↦ (blockMax U N 0 ω).toReal)`. -/
theorem map_blockMaxSup_toReal_restrict_eq_eq_withDensity
    {N : ℕ → Ω → ℕ} {U : ℕ → ℕ → Ω → ℝ} {L : Ω → ℕ}
    (hN_ind : iIndepFun N P) (hN_id : ∀ k, IdentDistrib (N k) (N 0) P P)
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P)
    (hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P)
    (hL_meas : AEMeasurable L P)
    (hL : IndepFun L (fun ω ↦ (fun k ↦ N k ω, fun p : ℕ × ℕ ↦ U p.1 p.2 ω)) P) (ℓ : ℕ) :
    ((P.restrict {ω | L ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N k ω}).map
        (fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal)) =
      ((P.restrict {ω | 0 < N 0 ω}).map
        (fun ω ↦ (blockMax U N 0 ω).toReal)).withDensity
          (fun s ↦ if s ∈ Icc (0 : ℝ) 1 then
            ENNReal.ofReal ((ℓ : ℝ) * P.real {ω | L ω = ℓ} * (pgf (N 0) P s) ^ (ℓ - 1))
          else 0) := by
  let N' (k : ℕ) : Ω → ℕ := (hN_id k).aemeasurable_fst.mk (N k)
  let U' (k j : ℕ) : Ω → ℝ := (hU_law k j).aemeasurable.mk (U k j)
  let L' : Ω → ℕ := hL_meas.mk L
  have hN_ae : ∀ k, N k =ᵐ[P] N' k := fun k ↦ (hN_id k).aemeasurable_fst.ae_eq_mk
  have hU_ae : ∀ k j, U k j =ᵐ[P] U' k j := fun k j ↦ (hU_law k j).aemeasurable.ae_eq_mk
  have hL_ae : L =ᵐ[P] L' := hL_meas.ae_eq_mk
  have hN'_meas : ∀ k, Measurable (N' k) := fun k ↦ (hN_id k).aemeasurable_fst.measurable_mk
  have hU'_meas : ∀ k j, Measurable (U' k j) := fun k j ↦ (hU_law k j).aemeasurable.measurable_mk
  have hL'_meas : Measurable L' := hL_meas.measurable_mk
  have hL'_ind : IndepFun L' (fun ω ↦ (fun k ↦ N' k ω, fun p : ℕ × ℕ ↦ U' p.1 p.2 ω)) P := by
    refine hL.congr hL_ae ?_
    filter_upwards [ae_all_iff.mpr hN_ae,
      ae_all_iff.mpr fun p : ℕ × ℕ ↦ hU_ae p.1 p.2] with ω hNω hUω
    ext1 <;> [exact funext hNω; exact funext hUω]
  have hbm_ae : ∀ k, blockMax U N k =ᵐ[P] blockMax U' N' k := fun k ↦ by
    filter_upwards [hN_ae k, ae_all_iff.mpr (hU_ae k)] with ω hNω hUω
    exact blockMax_congr hNω fun j _ ↦ hUω j
  have hsup_meas : Measurable fun ω ↦ (blockMaxSup ℓ (blockMax U' N') ω).toReal :=
    (measurable_blockMaxSup ℓ fun k _ ↦
      measurable_blockMax (hU'_meas k) (hN'_meas k)).ereal_toReal
  have hbm0_meas : Measurable fun ω ↦ (blockMax U' N' 0 ω).toReal :=
    (measurable_blockMax (hU'_meas 0) (hN'_meas 0)).ereal_toReal
  have hsup_ae : (fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal) =ᵐ[P]
      (fun ω ↦ (blockMaxSup ℓ (blockMax U' N') ω).toReal) := by
    filter_upwards [ae_all_iff.mpr hbm_ae] with ω hω
    exact congrArg EReal.toReal (blockMaxSup_congr fun k _ ↦ hω k)
  have hset_congr : {ω | L ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N k ω} =ᵐ[P]
      {ω | L' ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N' k ω} := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [hL_ae, ae_all_iff.mpr hN_ae] with ω hLω hNω
    simp [hLω, Finset.sum_congr rfl fun k _ ↦ hNω k]
  have hmap_eq : (P.restrict {ω | L ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N k ω}).map
      (fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal) =
      (P.restrict {ω | L' ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N' k ω}).map
        (fun ω ↦ (blockMaxSup ℓ (blockMax U' N') ω).toReal) := by
    rw [Measure.restrict_congr_set hset_congr]
    exact Measure.map_congr (ae_restrict_of_ae hsup_ae)
  have hP_L : P (L' ⁻¹' {ℓ}) = ENNReal.ofReal (P.real {ω | L ω = ℓ}) := by
    have hL_set : {ω | L' ω = ℓ} =ᵐ[P] {ω | L ω = ℓ} :=
      ae_eq_set_of_ae (hL_ae.mono fun ω hω ↦ by simp [hω])
    change P {ω | L' ω = ℓ} = _
    rw [measure_congr hL_set, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  let ρ : ℝ → ℝ≥0∞ := fun s ↦
    if s ∈ Icc (0 : ℝ) 1 then
      ENNReal.ofReal ((ℓ : ℝ) * P.real {ω | L ω = ℓ} * (pgf (N 0) P s) ^ (ℓ - 1))
    else 0
  let ρ₀ : ℝ → ℝ≥0∞ := fun s ↦
    if s ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal ((ℓ : ℝ) * (pgf (N 0) P s) ^ (ℓ - 1)) else 0
  have hρ_meas : Measurable ρ :=
    measurable_blockMax_density_real_factor (hN_id 0).aemeasurable_fst
      ((ℓ : ℝ) * P.real {ω | L ω = ℓ}) (ℓ - 1)
  have hρ₀_meas : Measurable ρ₀ :=
    measurable_blockMax_density_real_factor (hN_id 0).aemeasurable_fst ℓ (ℓ - 1)
  have hbm0_ae : (fun ω ↦ (blockMax U N 0 ω).toReal) =ᵐ[P]
      (fun ω ↦ (blockMax U' N' 0 ω).toReal) :=
    (hbm_ae 0).mono fun _ h ↦ congrArg EReal.toReal h
  have hset0_ae : {ω | 0 < N 0 ω} =ᵐ[P] {ω | 0 < N' 0 ω} :=
    ae_eq_set_of_ae ((hN_ae 0).mono fun _ h ↦ by simp [h])
  have hmapR : (P.restrict {ω | 0 < N 0 ω}).map (fun ω ↦ (blockMax U N 0 ω).toReal) =
      (P.restrict {ω | 0 < N' 0 ω}).map (fun ω ↦ (blockMax U' N' 0 ω).toReal) := by
    rw [Measure.restrict_congr_set hset0_ae]
    exact Measure.map_congr (ae_restrict_of_ae hbm0_ae)
  rw [hmap_eq]
  ext B hB
  let Uf : ℕ → ℕ → (ℕ → ℕ) × (ℕ × ℕ → ℝ) → ℝ := fun k j z ↦ z.2 (k, j)
  let Nf : ℕ → (ℕ → ℕ) × (ℕ × ℕ → ℝ) → ℕ := fun k z ↦ z.1 k
  have hUf_meas : ∀ k j, Measurable (Uf k j) :=
    fun k j ↦ (measurable_pi_apply (k, j)).comp measurable_snd
  have hNf_meas : ∀ k, Measurable (Nf k) :=
    fun k ↦ (measurable_pi_apply k).comp measurable_fst
  let T : Set ((ℕ → ℕ) × (ℕ × ℕ → ℝ)) :=
    {z | 0 < ∑ k ∈ Finset.range ℓ, Nf k z ∧ (blockMaxSup ℓ (blockMax Uf Nf) z).toReal ∈ B}
  have hT_meas : MeasurableSet T := by
    have hsum_m : Measurable fun z : (ℕ → ℕ) × (ℕ × ℕ → ℝ) ↦ ∑ k ∈ Finset.range ℓ, Nf k z :=
      Finset.measurable_sum _ fun k _ ↦ hNf_meas k
    have hsup_m : Measurable fun z : (ℕ → ℕ) × (ℕ × ℕ → ℝ) ↦
        (blockMaxSup ℓ (blockMax Uf Nf) z).toReal :=
      (measurable_blockMaxSup ℓ fun k _ ↦
        measurable_blockMax (hUf_meas k) (hNf_meas k)).ereal_toReal
    exact (hsum_m measurableSet_Ioi).inter (hsup_m hB)
  have hsum'_meas : Measurable fun ω ↦ ∑ k ∈ Finset.range ℓ, N' k ω :=
    Finset.measurable_sum _ fun k _ ↦ hN'_meas k
  have hS'_meas : MeasurableSet {ω | 0 < ∑ k ∈ Finset.range ℓ, N' k ω} :=
    hsum'_meas measurableSet_Ioi
  have hS_meas : MeasurableSet {ω | L' ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N' k ω} :=
    (hL'_meas (measurableSet_singleton ℓ)).inter hS'_meas
  rw [Measure.map_apply hsup_meas hB, Measure.restrict_apply' hS_meas]
  have hpre : (fun ω ↦ (blockMaxSup ℓ (blockMax U' N') ω).toReal) ⁻¹' B ∩
      {ω | L' ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N' k ω} =
      L' ⁻¹' {ℓ} ∩ (fun ω ↦ (fun k ↦ N' k ω, fun p : ℕ × ℕ ↦ U' p.1 p.2 ω)) ⁻¹' T := by
    ext ω
    have hsup_z : blockMaxSup ℓ (blockMax Uf Nf)
        (fun k ↦ N' k ω, fun p : ℕ × ℕ ↦ U' p.1 p.2 ω) =
        blockMaxSup ℓ (blockMax U' N') ω :=
      blockMaxSup_congr fun k _ ↦ blockMax_congr rfl fun _ _ ↦ rfl
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, T,
      Nf, hsup_z]
    tauto
  rw [hpre, hL'_ind.measure_inter_preimage_eq_mul {ℓ} T (measurableSet_singleton ℓ) hT_meas]
  have hT_pre : (fun ω ↦ (fun k ↦ N' k ω, fun p : ℕ × ℕ ↦ U' p.1 p.2 ω)) ⁻¹' T =ᵐ[P]
      (fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal) ⁻¹' B ∩
        {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω} := by
    refine ae_eq_set_of_ae ?_
    filter_upwards [ae_all_iff.mpr hN_ae, ae_all_iff.mpr hbm_ae] with ω hNω hbmω
    have hsum : ∑ k ∈ Finset.range ℓ, N' k ω = ∑ k ∈ Finset.range ℓ, N k ω :=
      Finset.sum_congr rfl fun k _ ↦ (hNω k).symm
    have hsup_z : blockMaxSup ℓ (blockMax Uf Nf)
        (fun k ↦ N' k ω, fun p : ℕ × ℕ ↦ U' p.1 p.2 ω) =
        blockMaxSup ℓ (blockMax U N) ω :=
      blockMaxSup_congr fun k _ ↦
        (blockMax_congr (U := Uf) (N := Nf) (U' := U') (N' := N') rfl fun _ _ ↦ rfl).trans
          (hbmω k).symm
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, Set.mem_inter_iff, Nf, hsup_z]
    change (0 < ∑ k ∈ Finset.range ℓ, N' k ω ∧
        (blockMaxSup ℓ (blockMax U N) ω).toReal ∈ B) ↔ _
    rw [hsum]
    exact and_comm
  have h_lemma1 :=
    congrArg (fun μ : Measure ℝ ↦ μ B)
      (map_blockMaxSup_toReal_eq_withDensity hN_ind hN_id hU_ind hU_law hNU_ind ℓ)
  have hS_orig_ae : {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω} =ᵐ[P]
      {ω | 0 < ∑ k ∈ Finset.range ℓ, N' k ω} :=
    ae_eq_set_of_ae ((ae_all_iff.mpr hN_ae).mono fun ω hω ↦ by
      simp [Finset.sum_congr rfl fun k _ ↦ hω k])
  have hmapL1 : ((P.restrict {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω}).map
      (fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal)) B =
      P ((fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal) ⁻¹' B ∩
        {ω | 0 < ∑ k ∈ Finset.range ℓ, N k ω}) := by
    rw [Measure.restrict_congr_set hS_orig_ae,
      Measure.map_congr (ae_restrict_of_ae hsup_ae),
      Measure.map_apply hsup_meas hB,
      Measure.restrict_apply' hS'_meas]
    refine measure_congr (ae_eq_set_of_ae ?_)
    filter_upwards [ae_all_iff.mpr hN_ae, ae_all_iff.mpr hbm_ae] with ω hNω hbmω
    have hsum : ∑ k ∈ Finset.range ℓ, N' k ω = ∑ k ∈ Finset.range ℓ, N k ω :=
      Finset.sum_congr rfl fun k _ ↦ (hNω k).symm
    have hsup : blockMaxSup ℓ (blockMax U' N') ω = blockMaxSup ℓ (blockMax U N) ω :=
      blockMaxSup_congr fun k _ ↦ (hbmω k).symm
    simp [hsum, hsup]
  have hconst_mul :
      ENNReal.ofReal (P.real {ω | L ω = ℓ}) *
          ∫⁻ ω in (fun ω ↦ (blockMax U' N' 0 ω).toReal) ⁻¹' B,
            ρ₀ (blockMax U' N' 0 ω).toReal ∂P.restrict {ω | 0 < N' 0 ω} =
        ∫⁻ ω in (fun ω ↦ (blockMax U' N' 0 ω).toReal) ⁻¹' B,
          ENNReal.ofReal (P.real {ω | L ω = ℓ}) * ρ₀ (blockMax U' N' 0 ω).toReal
            ∂P.restrict {ω | 0 < N' 0 ω} := by
    have hm : Measurable fun ω ↦ ρ₀ (blockMax U' N' 0 ω).toReal := hρ₀_meas.comp hbm0_meas
    exact (lintegral_const_mul _ hm).symm
  rw [measure_congr hT_pre, ← hmapL1, h_lemma1, withDensity_apply _ hB,
    withDensity_apply _ hB, hP_L, hmapR,
    setLIntegral_map hB hρ₀_meas hbm0_meas, setLIntegral_map hB hρ_meas hbm0_meas,
    hconst_mul]
  refine lintegral_congr_ae ?_
  have hS0'_meas : MeasurableSet {ω | 0 < N' 0 ω} := hN'_meas 0 measurableSet_Ioi
  change ∀ᵐ ω ∂(P.restrict {ω | 0 < N' 0 ω}).restrict
      ((fun ω ↦ (blockMax U' N' 0 ω).toReal) ⁻¹' B),
    ENNReal.ofReal (P.real {ω | L ω = ℓ}) * ρ₀ (blockMax U' N' 0 ω).toReal =
      ρ (blockMax U' N' 0 ω).toReal
  rw [ae_restrict_iff' (hbm0_meas hB), ae_restrict_iff' hS0'_meas]
  filter_upwards [ae_toReal_blockMax_mem_Ioc hU_law 0, hN_ae 0, hbm_ae 0] with ω hIoc hNω hbmω
    hpos _
  have hpos0 : 0 < N 0 ω := hNω ▸ hpos
  have hs_Icc : (blockMax U N 0 ω).toReal ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (hIoc hpos0)
  have hs_Icc' : (blockMax U' N' 0 ω).toReal ∈ Icc (0 : ℝ) 1 := by rwa [← hbmω]
  simp only [ρ, ρ₀, hs_Icc', ↓reduceIte, ← ENNReal.ofReal_mul measureReal_nonneg]
  congr 1
  ring

/-- If `L : Ω → ℕ` is `AEMeasurable` and independent of `(N, U)`, then for all `ℓ : ℕ` the `EReal`
law of `blockMaxSup ℓ (blockMax U N)` restricted to `{ω | L ω = ℓ ∧ 0 < ∑ k ∈ range ℓ, N k ω}` has
density `ℓ * P.real {ω | L ω = ℓ} * (pgf (N 0) P s.toReal) ^ (ℓ - 1)` on `[0, 1]` with respect to
`(P.restrict {ω | 0 < N 0 ω}).map (blockMax U N 0)`. -/
theorem map_blockMaxSup_restrict_eq_eq_withDensity
    {N : ℕ → Ω → ℕ} {U : ℕ → ℕ → Ω → ℝ} {L : Ω → ℕ}
    (hN_ind : iIndepFun N P) (hN_id : ∀ k, IdentDistrib (N k) (N 0) P P)
    (hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P)
    (hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P)
    (hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P)
    (hL_meas : AEMeasurable L P)
    (hL : IndepFun L (fun ω ↦ (fun k ↦ N k ω, fun p : ℕ × ℕ ↦ U p.1 p.2 ω)) P) (ℓ : ℕ) :
    ((P.restrict {ω | L ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N k ω}).map
        (blockMaxSup ℓ (blockMax U N))) =
      ((P.restrict {ω | 0 < N 0 ω}).map (blockMax U N 0)).withDensity
        (fun s : EReal ↦ if s ∈ Icc (0 : EReal) 1 then
          ENNReal.ofReal ((ℓ : ℝ) * P.real {ω | L ω = ℓ} * (pgf (N 0) P s.toReal) ^ (ℓ - 1))
        else 0) := by
  let N' (k : ℕ) : Ω → ℕ := (hN_id k).aemeasurable_fst.mk (N k)
  let U' (k j : ℕ) : Ω → ℝ := (hU_law k j).aemeasurable.mk (U k j)
  let L' : Ω → ℕ := hL_meas.mk L
  have hN_ae : ∀ k, N k =ᵐ[P] N' k := fun k ↦ (hN_id k).aemeasurable_fst.ae_eq_mk
  have hU_ae : ∀ k j, U k j =ᵐ[P] U' k j := fun k j ↦ (hU_law k j).aemeasurable.ae_eq_mk
  have hL_ae : L =ᵐ[P] L' := hL_meas.ae_eq_mk
  have hN'_meas : ∀ k, Measurable (N' k) := fun k ↦ (hN_id k).aemeasurable_fst.measurable_mk
  have hU'_meas : ∀ k j, Measurable (U' k j) := fun k j ↦ (hU_law k j).aemeasurable.measurable_mk
  have hL'_meas : Measurable L' := hL_meas.measurable_mk
  have hbm_ae : ∀ k, blockMax U N k =ᵐ[P] blockMax U' N' k := fun k ↦ by
    filter_upwards [hN_ae k, ae_all_iff.mpr (hU_ae k)] with ω hNω hUω
    exact blockMax_congr hNω fun j _ ↦ hUω j
  have hsup_meas' : Measurable (blockMaxSup ℓ (blockMax U' N')) :=
    measurable_blockMaxSup ℓ fun k _ ↦ measurable_blockMax (hU'_meas k) (hN'_meas k)
  have hbm0_meas' : Measurable (blockMax U' N' 0) :=
    measurable_blockMax (hU'_meas 0) (hN'_meas 0)
  have hsup_ae : blockMaxSup ℓ (blockMax U N) =ᵐ[P] blockMaxSup ℓ (blockMax U' N') := by
    filter_upwards [ae_all_iff.mpr hbm_ae] with ω hω
    exact blockMaxSup_congr fun k _ ↦ hω k
  have hset_congr : {ω | L ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N k ω} =ᵐ[P]
      {ω | L' ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N' k ω} :=
    ae_eq_set_of_ae (by
      filter_upwards [hL_ae, ae_all_iff.mpr hN_ae] with ω hLω hNω
      simp [hLω, Finset.sum_congr rfl fun k _ ↦ hNω k])
  have hset0_ae : {ω | 0 < N 0 ω} =ᵐ[P] {ω | 0 < N' 0 ω} :=
    ae_eq_set_of_ae ((hN_ae 0).mono fun ω hNω ↦ by simp [hNω])
  have hS'_meas : MeasurableSet {ω | L' ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N' k ω} := by
    have hm : Measurable fun ω ↦ ∑ k ∈ Finset.range ℓ, N' k ω :=
      Finset.measurable_sum _ fun k _ ↦ hN'_meas k
    exact (hL'_meas (measurableSet_singleton ℓ)).inter (hm measurableSet_Ioi)
  have hS0'_meas : MeasurableSet {ω | 0 < N' 0 ω} := hN'_meas 0 measurableSet_Ioi
  have hL_map : (P.restrict {ω | L ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N k ω}).map
      (blockMaxSup ℓ (blockMax U N)) =
      ((P.restrict {ω | L ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N k ω}).map
        (fun ω ↦ (blockMaxSup ℓ (blockMax U N) ω).toReal)).map Real.toEReal := by
    rw [Measure.restrict_congr_set hset_congr, Measure.map_congr (ae_restrict_of_ae hsup_ae),
      Measure.map_congr (ae_restrict_of_ae (hsup_ae.mono fun _ h ↦ congrArg EReal.toReal h)),
      Measure.map_map continuous_coe_real_ereal.measurable hsup_meas'.ereal_toReal]
    refine Measure.map_congr ?_
    change ∀ᵐ ω ∂P.restrict {ω | L' ω = ℓ ∧ 0 < ∑ k ∈ Finset.range ℓ, N' k ω},
      blockMaxSup ℓ (blockMax U' N') ω = ((blockMaxSup ℓ (blockMax U' N') ω).toReal : EReal)
    rw [ae_restrict_iff' hS'_meas]
    exact ae_of_all P fun ω hω ↦ (coe_toReal_blockMaxSup_of_sum_pos ℓ U' N' hω.2).symm
  have hR_map : (P.restrict {ω | 0 < N 0 ω}).map (blockMax U N 0) =
      ((P.restrict {ω | 0 < N 0 ω}).map (fun ω ↦ (blockMax U N 0 ω).toReal)).map
        Real.toEReal := by
    rw [Measure.restrict_congr_set hset0_ae, Measure.map_congr (ae_restrict_of_ae (hbm_ae 0)),
      Measure.map_congr (ae_restrict_of_ae ((hbm_ae 0).mono fun _ h ↦ congrArg EReal.toReal h)),
      Measure.map_map continuous_coe_real_ereal.measurable hbm0_meas'.ereal_toReal]
    refine Measure.map_congr ?_
    change ∀ᵐ ω ∂P.restrict {ω | 0 < N' 0 ω},
      blockMax U' N' 0 ω = ((blockMax U' N' 0 ω).toReal : EReal)
    rw [ae_restrict_iff' hS0'_meas]
    exact ae_of_all P fun ω hω ↦ (coe_toReal_blockMax_of_pos U' N' hω).symm
  let ρE : EReal → ℝ≥0∞ := fun s ↦
    if s ∈ Icc (0 : EReal) 1 then
      ENNReal.ofReal ((ℓ : ℝ) * P.real {ω | L ω = ℓ} * (pgf (N 0) P s.toReal) ^ (ℓ - 1))
    else 0
  let ρR : ℝ → ℝ≥0∞ := fun s ↦
    if s ∈ Icc (0 : ℝ) 1 then
      ENNReal.ofReal ((ℓ : ℝ) * P.real {ω | L ω = ℓ} * (pgf (N 0) P s) ^ (ℓ - 1))
    else 0
  have hρE_meas : Measurable ρE :=
    measurable_blockMax_density_ereal_factor (hN_id 0).aemeasurable_fst
      ((ℓ : ℝ) * P.real {ω | L ω = ℓ}) (ℓ - 1)
  have hρ_comp : ∀ s : ℝ, ρR s = ρE (s : EReal) := fun s ↦ by
    have h01 : ((0 : EReal) ≤ (s : EReal) ∧ (s : EReal) ≤ 1) ↔ (0 ≤ s ∧ s ≤ 1) := by
      simp [← EReal.coe_zero, ← EReal.coe_one, EReal.coe_le_coe_iff]
    by_cases h1 : (s : EReal) ∈ Icc (0 : EReal) 1 <;>
      by_cases h2 : s ∈ Icc (0 : ℝ) 1 <;>
      simp only [ρE, ρR, h1, h2, ↓reduceIte, EReal.toReal_coe]
    · exact absurd (h01.mp h1) h2
    · exact absurd (h01.mpr h2) h1
  rw [hL_map, hR_map,
    map_blockMaxSup_toReal_restrict_eq_eq_withDensity hN_ind hN_id hU_ind hU_law hNU_ind
      hL_meas hL ℓ]
  ext B hB
  rw [Measure.map_apply continuous_coe_real_ereal.measurable hB,
    withDensity_apply _ (continuous_coe_real_ereal.measurable hB),
    withDensity_apply _ hB,
    setLIntegral_map hB hρE_meas continuous_coe_real_ereal.measurable]
  exact lintegral_congr_ae (ae_of_all _ hρ_comp)

end RandomBlockCount

section Witness

private lemma iIndepFun_comp_measurePreserving {Ω Ω' ι : Type*} {α : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} {P' : Measure Ω'} {f : Ω → Ω'} (hf : MeasurePreserving f P P')
    {X : ∀ i, Ω' → α i} (hX : iIndepFun X P') (hX_meas : ∀ i, Measurable (X i)) :
    iIndepFun (fun i ω ↦ X i (f ω)) P := by
  have hprob : IsProbabilityMeasure P' := hX.isProbabilityMeasure
  have hprobP : IsProbabilityMeasure P :=
    ⟨by
      rw [← Set.preimage_univ (f := f),
        hf.measure_preimage MeasurableSet.univ.nullMeasurableSet]
      simp⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpre : (⋂ i ∈ S, (fun ω ↦ X i (f ω)) ⁻¹' sets i) =
      f ⁻¹' (⋂ i ∈ S, X i ⁻¹' sets i) := by
    ext ω; simp
  have hmeasS : MeasurableSet (⋂ i ∈ S, X i ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi ↦ (hX_meas i) (hsets i hi)
  rw [hpre, hf.measure_preimage hmeasS.nullMeasurableSet,
    hX.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [show (fun ω ↦ X i (f ω)) ⁻¹' sets i = f ⁻¹' (X i ⁻¹' sets i) from rfl,
    hf.measure_preimage ((hX_meas i) (hsets i hi)).nullMeasurableSet]

/-- Concrete non-vacuity witness constructed from `Measure.infinitePi` over
`binaryOffspringMeasure (1 / 4) (1 / 4) (1 / 2)` for `N` and `L` and `uniformMeasure 0 1` for
`U`, satisfying all independence and distribution hypotheses simultaneously with strictly positive
restricted block-maximum mass at `ℓ = 2`. -/
theorem exists_maxMarkers_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : ℕ → Ω → ℕ) (U : ℕ → ℕ → Ω → ℝ) (L : Ω → ℕ),
      iIndepFun N P ∧ (∀ k, IdentDistrib (N k) (N 0) P P) ∧
      iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P ∧
      (∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P) ∧
      IndepFun (fun ω k ↦ N k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P ∧
      IndepFun L (fun ω ↦ (fun k ↦ N k ω, fun p : ℕ × ℕ ↦ U p.1 p.2 ω)) P ∧
      0 < ((P.restrict {ω | L ω = 2 ∧ 0 < ∑ k ∈ Finset.range 2, N k ω}).map
        (fun ω ↦ (blockMaxSup 2 (blockMax U N) ω).toReal)) Set.univ ∧
      ((P.restrict {ω | L ω = 2 ∧ 0 < ∑ k ∈ Finset.range 2, N k ω}).map
        (fun ω ↦ (blockMaxSup 2 (blockMax U N) ω).toReal)) =
      ((P.restrict {ω | 0 < N 0 ω}).map
        (fun ω ↦ (blockMax U N 0 ω).toReal)).withDensity
          (fun s ↦ if s ∈ Icc (0 : ℝ) 1 then
            ENNReal.ofReal ((2 : ℝ) * P.real {ω | L ω = 2} * (pgf (N 0) P s) ^ 1) else 0) := by
  let μ : Measure ℕ := binaryOffspringMeasure (1 / 4) (1 / 4) (1 / 2)
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  let Ω₁ := ℕ → ℕ
  let Ω₂ := (ℕ × ℕ) → ℝ
  let P₁ : Measure Ω₁ := Measure.infinitePi fun _ : ℕ ↦ μ
  let P₂ : Measure Ω₂ := Measure.infinitePi fun _ : ℕ × ℕ ↦ uniformMeasure 0 1
  let Ω := (Ω₁ × Ω₂) × ℕ
  let P : Measure Ω := (P₁.prod P₂).prod μ
  let N (k : ℕ) (ω : Ω) : ℕ := ω.1.1 k
  let U (k j : ℕ) (ω : Ω) : ℝ := ω.1.2 (k, j)
  let L (ω : Ω) : ℕ := ω.2
  have hmp12 : MeasurePreserving Prod.fst P (P₁.prod P₂) := measurePreserving_fst
  have hmp1 : MeasurePreserving (fun ω : Ω ↦ ω.1.1) P P₁ :=
    measurePreserving_fst.comp hmp12
  have hmp2 : MeasurePreserving (fun ω : Ω ↦ ω.1.2) P P₂ :=
    measurePreserving_snd.comp hmp12
  have hmp3 : MeasurePreserving L P μ := measurePreserving_snd
  have hN_ind : iIndepFun N P :=
    iIndepFun_comp_measurePreserving hmp1 (iIndepFun_infinitePi fun _ ↦ measurable_id)
      measurable_pi_apply
  have hN_law : ∀ k, HasLaw (N k) μ P := fun k ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).comp hmp1).hasLaw
  have hN_id : ∀ k, IdentDistrib (N k) (N 0) P P := fun k ↦ (hN_law k).identDistrib (hN_law 0)
  have hU_ind : iIndepFun (fun p : ℕ × ℕ ↦ U p.1 p.2) P :=
    iIndepFun_comp_measurePreserving hmp2 (iIndepFun_infinitePi fun _ ↦ measurable_id)
      measurable_pi_apply
  have hU_law : ∀ k j, HasLaw (U k j) (uniformMeasure 0 1) P := fun k j ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ uniformMeasure 0 1) (k, j)).comp
      hmp2).hasLaw
  have hNU_ind : IndepFun (fun ω k ↦ N k ω) (fun ω (p : ℕ × ℕ) ↦ U p.1 p.2 ω) P := by
    have h12 : IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) Prod.snd (P₁.prod P₂) :=
      indepFun_prod measurable_id measurable_id
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S T hS hT
    have hpre1 : (fun ω : Ω ↦ ω.1.1) ⁻¹' S = Prod.fst ⁻¹' (Prod.fst ⁻¹' S) := rfl
    have hpre2 : (fun ω : Ω ↦ ω.1.2) ⁻¹' T = Prod.fst ⁻¹' (Prod.snd ⁻¹' T) := rfl
    change P ((fun ω : Ω ↦ ω.1.1) ⁻¹' S ∩ (fun ω : Ω ↦ ω.1.2) ⁻¹' T) =
      P ((fun ω : Ω ↦ ω.1.1) ⁻¹' S) * P ((fun ω : Ω ↦ ω.1.2) ⁻¹' T)
    rw [hpre1, hpre2, ← Set.preimage_inter,
      hmp12.measure_preimage ((measurable_fst hS).inter (measurable_snd hT)).nullMeasurableSet,
      h12.measure_inter_preimage_eq_mul S T hS hT,
      hmp12.measure_preimage (measurable_fst hS).nullMeasurableSet,
      hmp12.measure_preimage (measurable_snd hT).nullMeasurableSet]
  have hL_ind : IndepFun L (fun ω ↦ (fun k ↦ N k ω, fun p : ℕ × ℕ ↦ U p.1 p.2 ω)) P :=
    (indepFun_prod measurable_id measurable_id).symm
  have hpos : 0 < ((P.restrict {ω | L ω = 2 ∧ 0 < ∑ k ∈ Finset.range 2, N k ω}).map
      (fun ω ↦ (blockMaxSup 2 (blockMax U N) ω).toReal)) Set.univ := by
    have hN_meas : ∀ k, Measurable (N k) :=
      fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)
    have hU_meas : ∀ k j, Measurable (U k j) :=
      fun k j ↦ (measurable_pi_apply (k, j)).comp (measurable_snd.comp measurable_fst)
    have hsup_meas : Measurable fun ω ↦ (blockMaxSup 2 (blockMax U N) ω).toReal :=
      (measurable_blockMaxSup 2 fun k _ ↦ measurable_blockMax (hU_meas k) (hN_meas k)).ereal_toReal
    have hS_meas : MeasurableSet {ω | L ω = 2 ∧ 0 < ∑ k ∈ Finset.range 2, N k ω} :=
      (measurable_snd (measurableSet_singleton 2)).inter
        ((Finset.measurable_sum _ fun k _ ↦ hN_meas k) measurableSet_Ioi)
    rw [Measure.map_apply hsup_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply' hS_meas, Set.univ_inter]
    have hsub : L ⁻¹' {2} ∩ (N 0) ⁻¹' {2} ⊆
        {ω | L ω = 2 ∧ 0 < ∑ k ∈ Finset.range 2, N k ω} := by
      intro ω ⟨hLω, hNω⟩
      refine ⟨hLω, ?_⟩
      have h0 : 0 ∈ Finset.range 2 := by simp
      have hle : N 0 ω ≤ ∑ k ∈ Finset.range 2, N k ω :=
        Finset.single_le_sum (f := fun k ↦ N k ω) (fun _ _ ↦ Nat.zero_le _) h0
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hNω
      omega
    have hLN0 : IndepFun L (N 0) P :=
      hL_ind.comp measurable_id ((measurable_pi_apply 0).comp measurable_fst)
    have hμ2 : μ {2} = ENNReal.ofReal (1 / 2) := by
      rw [binaryOffspringMeasure_apply]
      norm_num
    have hL2 : P (L ⁻¹' {2}) = ENNReal.ofReal (1 / 2) := by
      rw [hmp3.measure_preimage (measurableSet_singleton 2).nullMeasurableSet, hμ2]
    have hN02 : P ((N 0) ⁻¹' {2}) = ENNReal.ofReal (1 / 2) := by
      rw [← Measure.map_apply (hN_meas 0) (measurableSet_singleton 2), (hN_law 0).map_eq, hμ2]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [hLN0.measure_inter_preimage_eq_mul {2} {2} (measurableSet_singleton 2)
      (measurableSet_singleton 2), hL2, hN02]
    norm_num
  refine ⟨Ω, inferInstance, P, inferInstance, N, U, L, hN_ind, hN_id, hU_ind, hU_law,
    hNU_ind, hL_ind, hpos, ?_⟩
  simpa using map_blockMaxSup_toReal_restrict_eq_eq_withDensity
    hN_ind hN_id hU_ind hU_law hNU_ind measurable_snd.aemeasurable hL_ind 2

end Witness

end Papers.arxiv_2309_05998
