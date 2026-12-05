module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.BlockDecomp
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Single-Pattern Corollary and Uniform Local Scaling (Corollary 1 & Lemma 2)

Formalization of repaired Corollary 1 (`coroflem1`, `main.tex:208-216`) and Lemma 2 (`lem2`,
`main.tex:226-241`) from Section 4 of Benjamin Bedert, *"On the zeros of reciprocal Littlewood
polynomials"* (`arXiv:2312.04454v1`), proved under standard Lean axioms and
`Fourier.sahasrabudhe_boundedComplexity`.

## Main declarations

- `coroflem1`: single-pattern `D`-aligned correction decomposition when all macroscopic blocks share
  a common periodic pattern `ε`.
- `lem2`: sequential compactness and uniform local scaling limit on `(-C, C)` around `γ_N ∈ [0, 1]`
  for bounded-complexity trigonometric sums `H_N(θ)`.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset Filter

public section

/-- Repaired Corollary 1 (`main.tex:208-216`): when `Q N` satisfies the hypotheses of
`structurelem` on an infinite set `S'` and all macroscopic blocks share a common `D`-periodic
pattern `ε` (`D = structurePeriod R d`), on an infinite subset `S'' ⊆ S'` we have `Q N` equal to
the pure `ε`-periodic polynomial on `[0, N]` plus `L' ≤ D` disjoint `D`-aligned correction blocks
`[a N j, b N j)` of lengths `o(N)`. -/
theorem coroflem1 (R : Finset ℤ) (d : ℕ) (S' : Set ℕ) (hS' : S'.Infinite) (Q : ℕ → ℂ[X])
    (hQ : ∀ N ∈ S', (Q N).natDegree = N ∧
      (∀ n ≤ N, ∃ c ∈ R, (Q N).coeff n = (c : ℂ)) ∧
      trigZeroCount (fun θ ↦ ((Q N).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤ d)
    {l : ℕ} {ρ : Fin (l + 1) → ℝ} (hρ_mono : StrictMono ρ) (hρ0 : ρ 0 = 0)
    (hρl : ρ ⟨l, Nat.lt_succ_self l⟩ = 1)
    {εFam : Fin l → Fin (structurePeriod R d) → ℤ} {ε : Fin (structurePeriod R d) → ℤ}
    (hε_eq : ∀ j : Fin l, εFam j = ε) {E : ℕ → ℂ[X]}
    (hQN : ∀ N ∈ S', Q N =
      ∑ j : Fin l,
        (∑ n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊,
          C (εFam j ⟨n % structurePeriod R d,
            Nat.mod_lt n (lt_of_lt_of_le Nat.zero_lt_two (two_le_structurePeriod R d))⟩ : ℂ) *
            X ^ n) + E N)
    (hE : Filter.Tendsto (fun N : ℕ ↦ ((E N).support.card : ℝ) / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal S') (nhds 0)) :
    let D := structurePeriod R d
    let hDpos := lt_of_lt_of_le Nat.zero_lt_two (two_le_structurePeriod R d)
    ∃ S'' ⊆ S', S''.Infinite ∧ ∃ L' : ℕ, L' ≤ D ∧
      ∃ τ : Fin L' → ℝ, (∀ j, τ j ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone τ ∧
      ∃ δ : Fin L' → Fin D → ℤ, ∃ a b : ℕ → Fin L' → ℕ,
        (∀ j : Fin L', Filter.Tendsto (fun N : ℕ ↦ (a N j : ℝ) / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S'') (nhds (τ j))) ∧
        (∀ j : Fin L', Filter.Tendsto (fun N : ℕ ↦ (b N j : ℝ) / (N : ℝ))
          (Filter.atTop ⊓ Filter.principal S'') (nhds (τ j))) ∧
        ∀ N ∈ S'',
          (∀ j : Fin L', a N j < b N j ∧ b N j ≤ N + 1) ∧
          (∀ j₁ j₂ : Fin L', j₁ < j₂ → b N j₁ ≤ a N j₂) ∧
          Pairwise (fun j₁ j₂ : Fin L' ↦
            Disjoint (Finset.Ico (a N j₁) (b N j₁)) (Finset.Ico (a N j₂) (b N j₂))) ∧
          (∀ j : Fin L', D ∣ a N j ∧ (b N j < N + 1 → D ∣ b N j)) ∧
          (∀ j : Fin L', ∀ m : Fin D,
            ∃ n ≤ N, n % D = m.val ∧ (Q N).coeff n = ((ε m + δ j m : ℤ) : ℂ)) ∧
          Q N = (∑ n ∈ Finset.range (N + 1), C (ε ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ) * X ^ n) +
            ∑ j : Fin L', ∑ n ∈ Finset.Ico (a N j) (b N j),
              C (δ j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ) * X ^ n := by
  classical
  intro D hDpos
  obtain ⟨D₁, _, hD₁_eq, _, hblock⟩ := exists_periodic_block_subseq R d
  have hD₁_D : D₁ = D := hD₁_eq; subst hD₁_D
  obtain ⟨S'', hS''_sub, hS''_inf, L, _, hLD, εBlock, _, s, σ, hσ0, hσL, hσ_mono, hσ_lim, hs⟩ :=
    hblock S' hS' Q hQ
  have hρ_nonneg : ∀ r, 0 ≤ ρ r := fun r ↦ hρ0 ▸ hρ_mono.monotone (Fin.zero_le r)
  let badIdx : ℕ → Finset ℕ := fun N ↦
    (Finset.range (N + 1)).filter fun n ↦ (Q N).coeff n ≠ (ε ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ)
  have hbad_card : ∀ N ∈ S'', (badIdx N).card ≤ (E N).support.card + (l + 1) := fun N hN ↦ by
    have hsub : badIdx N ⊆ (E N).support ∪
        Finset.univ.image (fun r : Fin (l + 1) ↦ ⌊ρ r * (N : ℝ)⌋₊) := by
      intro n hn; simp only [badIdx, Finset.mem_filter, Finset.mem_range] at hn; by_contra hnot
      simp only [Finset.mem_union, Polynomial.mem_support_iff, not_or, not_not,
        Finset.mem_image, Finset.mem_univ, true_and] at hnot
      rcases hnot with ⟨hEn0, hno_fl⟩
      have hno_eq : ∀ r : Fin (l + 1), ρ r * (N : ℝ) ≠ (n : ℝ) := fun r heq ↦
        hno_fl ⟨r, by rw [heq, Nat.floor_natCast]⟩
      have hlt_N : (n : ℝ) < ρ ⟨l, Nat.lt_succ_self l⟩ * (N : ℝ) := by
        rw [hρl, one_mul]; exact lt_of_le_of_ne (by exact_mod_cast (by omega : n ≤ N))
          (Ne.symm (by simpa [hρl] using hno_eq ⟨l, Nat.lt_succ_self l⟩))
      rcases exists_interval_idx (f := fun r ↦ ρ r * (N : ℝ))
          (by rw [hρ0, zero_mul]; exact Nat.cast_nonneg n) hlt_N with ⟨j, hj1, hj2⟩
      have hnIoo : n ∈ Finset.Ioo ⌊ρ j.castSucc * (N : ℝ)⌋₊ ⌈ρ j.succ * (N : ℝ)⌉₊ := by
        rw [Finset.mem_Ioo, Nat.floor_lt (mul_nonneg (hρ_nonneg _) (Nat.cast_nonneg N)),
          Nat.lt_ceil]
        exact ⟨lt_of_le_of_ne hj1 (hno_eq _), hj2⟩
      have hQc := congrArg (fun P : ℂ[X] ↦ P.coeff n) (hQN N (hS''_sub hN))
      rw [coeff_add, hEn0, add_zero, finsetSum_coeff] at hQc; simp_rw [coeff_sum_C_X_pow] at hQc
      rw [Finset.sum_eq_single j] at hQc
      · simp only [hnIoo, ↓reduceIte, hε_eq j] at hQc; exact hn.2 hQc
      · intro j' _ hj'; exact ite_eq_right_iff.mpr fun hm ↦ absurd hm (Finset.disjoint_left.mp
          (disjoint_Ioo_floor_ceil hρ_mono (hρ0 ▸ le_rfl) N hj'.symm) hnIoo)
      · intro h; exact absurd (Finset.mem_univ j) h
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _))
  have hlong_eq : ∀ i : Fin L, σ i.castSucc < σ i.succ → εBlock i = ε := fun i hlt ↦ by
    funext m
    let η := (σ i.succ - σ i.castSucc) / 2; have hη : 0 < η := by dsimp [η]; linarith
    have hη_lt : η < σ i.succ - σ i.castSucc := by dsimp [η]; linarith
    have hev1 := ((hσ_lim i.succ).sub (hσ_lim i.castSucc)).eventually (lt_mem_nhds hη_lt)
    have hlim_bad : Filter.Tendsto
        (fun N : ℕ ↦ (((E N).support.card + (l + 2) : ℕ) : ℝ) * (D : ℝ) / (N : ℝ))
        (Filter.atTop ⊓ Filter.principal S'') (nhds 0) := by
      have h1 := ((hE.mono_left (inf_le_inf_left _ (Filter.principal_mono.mpr hS''_sub))).add
        ((tendsto_const_nhds (x := ((l + 2 : ℕ) : ℝ)).div_atTop
          tendsto_natCast_atTop_atTop).mono_left inf_le_left)).mul_const (D : ℝ)
      simp only [add_zero, zero_mul] at h1
      exact h1.congr' (Filter.Eventually.of_forall fun N ↦ by push_cast; ring)
    have hev3 : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S'', N ∈ S'' :=
      Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)
    rcases (neBot_inf_princ hS''_inf).nonempty_of_mem
        (hev1.and ((hlim_bad.eventually (gt_mem_nhds hη)).and hev3)) with ⟨N, h1, h2, hN⟩
    have hDN := (hs N hN).1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le hDpos hDN
    have hlt_real : (((E N).support.card + (l + 2) : ℕ) : ℝ) * (D : ℝ) <
        (s N i.succ : ℝ) - (s N i.castSucc : ℝ) := by
      have h := lt_trans h2 h1; rwa [← sub_div, div_lt_div_iff_of_pos_right hNpos] at h
    let K_cnt := (badIdx N).card + 1
    have hK_le : K_cnt ≤ (E N).support.card + (l + 2) := by have := hbad_card N hN; omega
    have hKD_lt : K_cnt * D < s N i.succ - s N i.castSucc := by
      have hle : s N i.castSucc ≤ s N i.succ := (hs N hN).2.1.monotone (by simp [Fin.le_def])
      exact_mod_cast (by
        rw [Nat.cast_sub hle]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hK_le) (Nat.cast_nonneg D)).trans_lt
          hlt_real : (K_cnt : ℝ) * (D : ℝ) < ((s N i.succ - s N i.castSucc : ℕ) : ℝ))
    let pts := (Finset.range K_cnt).image fun t ↦ s N i.castSucc + t * D + m.val
    have hpts_card : pts.card = K_cnt :=
      (Finset.card_image_of_injective _ fun _ _ ht ↦
        Nat.mul_right_cancel hDpos (Nat.add_left_cancel (Nat.add_right_cancel ht))).trans
          (Finset.card_range K_cnt)
    rcases Finset.exists_mem_notMem_of_card_lt_card
        (show (badIdx N).card < pts.card by rw [hpts_card]; dsimp [K_cnt]; omega) with
      ⟨n, hn_pts, hn_not_bad⟩
    rcases Finset.mem_image.mp hn_pts with ⟨t, ht, rfl⟩; rw [Finset.mem_range] at ht
    have hn_lt : s N i.castSucc + t * D + m.val < s N i.succ := by
      have hm_lt : m.val < D := m.isLt
      have htD : (t + 1) * D ≤ K_cnt * D := Nat.mul_le_mul_right D (by omega)
      have h1 : t * D + m.val < (t + 1) * D := by rw [add_mul, one_mul]; omega
      omega
    have hn_le_N : s N i.castSucc + t * D + m.val ≤ N := by
      have : s N i.succ ≤ N + 1 := (hs N hN).2.2.2.1 ▸ (hs N hN).2.1.monotone (by simp [Fin.le_def])
      omega
    have hgood : (Q N).coeff (s N i.castSucc + t * D + m.val) =
        (ε ⟨(s N i.castSucc + t * D + m.val) % D, Nat.mod_lt _ hDpos⟩ : ℂ) := by
      by_contra hne
      exact hn_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
    rcases (hs N hN).2.2.2.2.1 i with ⟨ka, hka⟩
    have hmod : (s N i.castSucc + t * D + m.val) % D = m.val := by
      rw [show s N i.castSucc + t * D + m.val = D * (ka + t) + m.val by rw [hka]; ring,
        Nat.mul_add_mod, Nat.mod_eq_of_lt m.isLt]
    have hpatN := (hs N hN).2.2.2.2.2.2.2 i (s N i.castSucc + t * D + m.val) (by omega) hn_lt
    rw [hgood, show (⟨(s N i.castSucc + t * D + m.val) % D, Nat.mod_lt _ hDpos⟩ : Fin D) = m from
      Fin.ext hmod] at hpatN
    exact Int.cast_inj.mp hpatN.symm
  let shortBlocks := Finset.univ.filter fun i : Fin L ↦ σ i.castSucc = σ i.succ
  let L' := shortBlocks.card; let idx := shortBlocks.orderEmbOfFin rfl
  have hidx_eq : ∀ j : Fin L', σ (idx j).castSucc = σ (idx j).succ := fun j ↦
    (Finset.mem_filter.mp (shortBlocks.orderEmbOfFin_mem rfl j)).2
  let τ : Fin L' → ℝ := fun j ↦ σ (idx j).castSucc
  let δ : Fin L' → Fin D → ℤ := fun j m ↦ εBlock (idx j) m - ε m
  let a : ℕ → Fin L' → ℕ := fun N j ↦ s N (idx j).castSucc
  let b : ℕ → Fin L' → ℕ := fun N j ↦ s N (idx j).succ
  refine ⟨S'', hS''_sub, hS''_inf, L', (Finset.card_le_univ _).trans (by simp; omega), τ,
    fun j ↦ ⟨hσ0 ▸ hσ_mono (Fin.zero_le _), hσL ▸ hσ_mono (show (idx j).castSucc ≤
      ⟨L, Nat.lt_succ_self L⟩ by simp [Fin.le_def])⟩,
    fun j₁ j₂ hj ↦ hσ_mono (by
      have := idx.strictMono.monotone hj; simp only [Fin.le_def, Fin.val_castSucc] at this ⊢
      exact this),
    δ, a, b, fun j ↦ hσ_lim (idx j).castSucc,
    fun j ↦ by dsimp [b, τ]; rw [hidx_eq j]; exact hσ_lim (idx j).succ, fun N hN ↦ ?_⟩
  have hsN := hs N hN
  have hab : ∀ j : Fin L', a N j < b N j ∧ b N j ≤ N + 1 := fun j ↦
    ⟨hsN.2.1 (by simp [Fin.lt_def]), hsN.2.2.2.1 ▸ hsN.2.1.monotone (by simp [Fin.le_def])⟩
  have hord : ∀ j₁ j₂ : Fin L', j₁ < j₂ → b N j₁ ≤ a N j₂ := fun j₁ j₂ hj ↦
    hsN.2.1.monotone (by
      have hlt := idx.strictMono hj
      simp only [Fin.lt_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hlt ⊢; omega)
  have hdisj : Pairwise fun j₁ j₂ : Fin L' ↦
      Disjoint (Finset.Ico (a N j₁) (b N j₁)) (Finset.Ico (a N j₂) (b N j₂)) := fun j₁ j₂ hne ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro n hn₁ hn₂; rw [Finset.mem_Ico] at hn₁ hn₂
    rcases lt_or_gt_of_ne hne with h1 | h2 <;> have := hord _ _ ‹_› <;> omega
  refine ⟨hab, hord, hdisj, fun j ↦ ⟨hsN.2.2.2.2.1 (idx j), hsN.2.2.2.2.2.1 (idx j)⟩,
    fun j m ↦ ?_, ?_⟩
  · rcases hsN.2.2.2.2.2.2.1 (idx j) m with ⟨n, hnN, hmod, hqn⟩
    exact ⟨n, hnN, hmod, by rw [hqn]; congr 1; dsimp [δ]; omega⟩
  · ext n; rw [coeff_add, coeff_sum_C_X_pow, finsetSum_coeff]; simp_rw [coeff_sum_C_X_pow]
    by_cases hn : n ≤ N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
      rcases exists_interval_idx (hsN.2.2.1 ▸ Nat.zero_le n)
          (hsN.2.2.2.1.symm ▸ Nat.lt_succ_of_le hn) with ⟨i, hi1, hi2⟩
      rw [hsN.2.2.2.2.2.2.2 i n hi1 hi2]
      by_cases hi : i ∈ shortBlocks
      · rcases (Finset.range_orderEmbOfFin shortBlocks rfl ▸ hi :
            i ∈ Set.range (shortBlocks.orderEmbOfFin rfl)) with ⟨j, hj⟩
        change idx j = i at hj
        have hnIco : n ∈ Finset.Ico (a N j) (b N j) := Finset.mem_Ico.mpr
          ⟨by dsimp [a]; exact hj.symm ▸ hi1, by dsimp [b]; exact hj.symm ▸ hi2⟩
        rw [Finset.sum_eq_single j]
        · simp only [hnIco, ↓reduceIte, δ]; change (εBlock i _ : ℂ) = _; rw [← hj]; push_cast; ring
        · intro j' _ hj'; exact ite_eq_right_iff.mpr fun h ↦
            absurd h (Finset.disjoint_left.mp (hdisj hj'.symm) hnIco)
        · intro h; exact absurd (Finset.mem_univ j) h
      · rw [hlong_eq i (lt_of_le_of_ne (hσ_mono (by simp [Fin.le_def]))
          fun h ↦ hi (by simp [shortBlocks, h]))]
        have hzero : (∑ j : Fin L', if n ∈ Finset.Ico (a N j) (b N j) then
            (δ j ⟨n % D, Nat.mod_lt n hDpos⟩ : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hx ↦ by
            rw [Finset.mem_Ico] at hx
            have hne : idx j ≠ i := fun h ↦ hi (h ▸ shortBlocks.orderEmbOfFin_mem rfl j)
            rcases lt_or_gt_of_ne hne with h1 | h2
            · have := hsN.2.1.monotone (show (idx j).succ ≤ i.castSucc by
                simp only [Fin.lt_def, Fin.le_def] at h1 ⊢; exact h1); dsimp [b] at hx; omega
            · have := hsN.2.1.monotone (show i.succ ≤ (idx j).castSucc by
                simp only [Fin.lt_def, Fin.le_def] at h2 ⊢; exact h2); dsimp [a] at hx; omega
        rw [hzero, add_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [(hQ N (hS''_sub hN)).1]; omega),
        ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_range] at h; omega, zero_add]
      symm; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by
        rw [Finset.mem_Ico] at h; have := (hab j).2; omega

/-- Lemma 2 (`main.tex:226-241`): sequential compactness and uniform local scaling limit on
`(-C, C)` around `γ N ∈ [0, 1]` for bounded-complexity trigonometric sums `H N θ`. -/
theorem lem2 {l D : ℕ} {R : Finset ℂ} {S : Set ℕ} (hS : S.Infinite)
    {ρ : Fin (l + 1) → ℝ}
    {K : ℕ → Fin (l + 1) → ℕ} (hK : ∀ N ∈ S, ∀ j, K N j ≤ D)
    {coeff : ℕ → Fin (l + 1) → ℕ → ℂ}
    (hcoeff : ∀ N ∈ S, ∀ j k, k < K N j → coeff N j k ∈ R)
    {freq : ℕ → Fin (l + 1) → ℕ → ℝ}
    (hfreq : ∀ j, Filter.Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.range (K N j), |freq N j k|) / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal S) (nhds 0))
    {r : ℕ → Fin (l + 1) → ℝ}
    (hr : ∀ j, Filter.Tendsto (fun N : ℕ ↦ r N j / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal S) (nhds (ρ j)))
    {γ : ℕ → ℝ} (hγ : ∀ N ∈ S, γ N ∈ Set.Icc (0 : ℝ) 1) :
    let B : ℕ → Fin (l + 1) → ℝ → ℂ := fun N j θ ↦
      ∑ k ∈ Finset.range (K N j), coeff N j k * eUnit (freq N j k * θ)
    let H : ℕ → ℝ → ℂ := fun N θ ↦ ∑ j : Fin (l + 1), B N j θ * eUnit (r N j * θ)
    ∃ S' ⊆ S, S'.Infinite ∧ ∃ b : Fin (l + 1) → ℂ,
      (∀ j, Filter.Tendsto (fun N : ℕ ↦ B N j (γ N) * eUnit (r N j * γ N))
        (Filter.atTop ⊓ Filter.principal S') (nhds (b j))) ∧
      ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N in Filter.atTop ⊓ Filter.principal S', ∀ u ∈ Set.Ioo (-C) C,
          ‖H N (γ N + u / (N : ℝ)) - ∑ j : Fin (l + 1), b j * eUnit (ρ j * u)‖ < ε := by
  classical
  intro B H
  let M : ℝ := if hR : R.Nonempty then R.sup' hR (fun z ↦ ‖z‖) else 0
  have hM0 : 0 ≤ M := by
    dsimp only [M]; split_ifs with hR
    · rcases hR with ⟨z, hz⟩; exact (norm_nonneg z).trans (Finset.le_sup' (fun z ↦ ‖z‖) hz)
    · exact le_rfl
  have hR_le : ∀ z ∈ R, ‖z‖ ≤ M := fun z hz ↦ by
    have hne : R.Nonempty := ⟨z, hz⟩
    simp only [M, hne, ↓reduceDIte]; exact Finset.le_sup' (fun w ↦ ‖w‖) hz
  let v : ℕ → Fin (l + 1) → ℂ := fun N j ↦ B N j (γ N) * eUnit (r N j * γ N)
  have hv_mem : ∀ N ∈ S, v N ∈ Set.pi Set.univ fun _ : Fin (l + 1) ↦
      Metric.closedBall (0 : ℂ) ((D : ℝ) * M) := fun N hN j _ ↦ by
    have _ := hγ N hN
    simp only [Metric.mem_closedBall, dist_zero_right, v, norm_mul, norm_eUnit, mul_one]
    calc ‖B N j (γ N)‖ ≤ ∑ k ∈ Finset.range (K N j), ‖coeff N j k * eUnit (freq N j k * γ N)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (K N j), M := Finset.sum_le_sum fun k hk ↦ by
          rw [norm_mul, norm_eUnit, mul_one]
          exact hR_le _ (hcoeff N hN j k (Finset.mem_range.mp hk))
      _ = (K N j : ℝ) * M := by simp
      _ ≤ (D : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hK N hN j) hM0
  rcases exists_infinite_subset_tendsto
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) ((D : ℝ) * M)) hS hv_mem with
    ⟨S', hS'_sub, hS'_inf, b, hb_mem, hb_lim⟩
  have hb_coord := tendsto_pi_nhds.mp hb_lim
  refine ⟨S', hS'_sub, hS'_inf, b, hb_coord, fun C hC ε hε ↦ ?_⟩
  let δ : ℝ := ε / (3 * ((l + 1 : ℕ) : ℝ)); have hδ : 0 < δ := by positivity
  let Kconst : ℝ := 2 * Real.pi * ((D : ℝ) * M + M + 1) * C
  have hKpos : 0 < Kconst := by positivity
  have hterm : ∀ j : Fin (l + 1), ∀ᶠ N in Filter.atTop ⊓ Filter.principal S',
      ∀ u ∈ Set.Ioo (-C) C,
        ‖B N j (γ N + u / (N : ℝ)) * eUnit (r N j * (γ N + u / (N : ℝ))) -
          b j * eUnit (ρ j * u)‖ < 3 * δ := fun j ↦ by
    have h1 : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S', ‖v N j - b j‖ < δ :=
      ((hb_coord j).eventually (Metric.ball_mem_nhds (b j) hδ)).mono fun N hN ↦ by
        simpa [Metric.mem_ball, dist_eq_norm] using hN
    have h2 : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S',
        (∑ k ∈ Finset.range (K N j), |freq N j k|) / (N : ℝ) < δ / Kconst :=
      ((hfreq j).mono_left (inf_le_inf_left _ (Filter.principal_mono.mpr hS'_sub))).eventually
        (gt_mem_nhds (div_pos hδ hKpos))
    have h3 : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S', |r N j / (N : ℝ) - ρ j| < δ / Kconst :=
      (((hr j).mono_left (inf_le_inf_left _ (Filter.principal_mono.mpr hS'_sub))).eventually
        (Metric.ball_mem_nhds (ρ j) (div_pos hδ hKpos))).mono fun N hN ↦ by
          simpa [Metric.mem_ball, Real.dist_eq] using hN
    have h4 : ∀ᶠ N in Filter.atTop ⊓ Filter.principal S', N ∈ S' ∧ 1 ≤ N :=
      (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)).and
        (Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1))
    filter_upwards [h1, h2, h3, h4] with N h1N h2N h3N ⟨hNS', hN1⟩ u hu
    have hNS : N ∈ S := hS'_sub hNS'; have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have huC : |u| < C := abs_lt.mpr hu
    have hb_le : ‖b j‖ ≤ (D : ℝ) * M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hb_mem j (Set.mem_univ j)
    have hsplit : B N j (γ N + u / (N : ℝ)) * eUnit (r N j * (γ N + u / (N : ℝ))) -
        b j * eUnit (ρ j * u) =
        ((B N j (γ N + u / (N : ℝ)) - B N j (γ N)) * eUnit (r N j * γ N)) *
          eUnit (r N j * (u / (N : ℝ))) +
        (v N j - b j) * eUnit (r N j * (u / (N : ℝ))) +
        b j * (eUnit (r N j * (u / (N : ℝ))) - eUnit (ρ j * u)) := by
      simp only [v, mul_add, eUnit_add]; ring
    rw [hsplit]
    have hA : ‖((B N j (γ N + u / (N : ℝ)) - B N j (γ N)) * eUnit (r N j * γ N)) *
        eUnit (r N j * (u / (N : ℝ)))‖ < δ := by
      rw [norm_mul, norm_mul, norm_eUnit, norm_eUnit, mul_one, mul_one]
      have hdiff : B N j (γ N + u / (N : ℝ)) - B N j (γ N) =
          ∑ k ∈ Finset.range (K N j), coeff N j k *
            (eUnit (freq N j k * (γ N + u / (N : ℝ))) - eUnit (freq N j k * γ N)) := by
        simp only [B, ← Finset.sum_sub_distrib, mul_sub]
      rw [hdiff]
      have hsum_le : ‖∑ k ∈ Finset.range (K N j), coeff N j k *
          (eUnit (freq N j k * (γ N + u / (N : ℝ))) - eUnit (freq N j k * γ N))‖ ≤
          M * (2 * Real.pi * ((∑ k ∈ Finset.range (K N j), |freq N j k|) / (N : ℝ)) * C) := by
        calc ‖_‖ ≤ ∑ k ∈ Finset.range (K N j), ‖coeff N j k *
                (eUnit (freq N j k * (γ N + u / (N : ℝ))) - eUnit (freq N j k * γ N))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range (K N j), M * (2 * Real.pi * |freq N j k| * (C / (N : ℝ))) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_; rw [norm_mul]
              have hed := norm_eUnit_sub_le (freq N j k * (γ N + u / (N : ℝ))) (freq N j k * γ N)
              rw [show freq N j k * (γ N + u / (N : ℝ)) - freq N j k * γ N =
                freq N j k * (u / (N : ℝ)) by ring, abs_mul, abs_div, abs_of_pos hNpos] at hed
              have hed' : ‖eUnit (freq N j k * (γ N + u / (N : ℝ))) -
                  eUnit (freq N j k * γ N)‖ ≤ 2 * Real.pi * |freq N j k| * (C / (N : ℝ)) :=
                hed.trans (by
                  have hle := div_le_div_of_nonneg_right huC.le hNpos.le
                  have h1 : 2 * Real.pi * (|freq N j k| * (|u| / (N : ℝ))) ≤
                      2 * Real.pi * (|freq N j k| * (C / (N : ℝ))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hle (abs_nonneg _)) (by positivity)
                  linarith)
              exact mul_le_mul (hR_le _ (hcoeff N hNS j k (Finset.mem_range.mp hk)))
                hed' (norm_nonneg _) hM0
          _ = M * (2 * Real.pi * ((∑ k ∈ Finset.range (K N j), |freq N j k|) / (N : ℝ)) * C) := by
              rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      have hmul : Kconst * ((∑ k ∈ Finset.range (K N j), |freq N j k|) / (N : ℝ)) < δ :=
        (lt_div_iff₀' hKpos).mp h2N
      have hle : M * (2 * Real.pi * ((∑ k ∈ Finset.range (K N j), |freq N j k|) / (N : ℝ)) * C) ≤
          Kconst * ((∑ k ∈ Finset.range (K N j), |freq N j k|) / (N : ℝ)) := by
        dsimp only [Kconst]
        have : 0 ≤ 2 * Real.pi * C * ((∑ k ∈ Finset.range (K N j), |freq N j k|) / (N : ℝ)) := by
          positivity
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hM0]
      exact hsum_le.trans_lt (hle.trans_lt hmul)
    have hB' : ‖(v N j - b j) * eUnit (r N j * (u / (N : ℝ)))‖ < δ := by
      rw [norm_mul, norm_eUnit, mul_one]; exact h1N
    have hC' : ‖b j * (eUnit (r N j * (u / (N : ℝ))) - eUnit (ρ j * u))‖ < δ := by
      rw [norm_mul]
      have hed := norm_eUnit_sub_le (r N j * (u / (N : ℝ))) (ρ j * u)
      rw [show r N j * (u / (N : ℝ)) - ρ j * u = (r N j / (N : ℝ) - ρ j) * u by ring,
        abs_mul] at hed
      have hle1 : ‖b j‖ * ‖eUnit (r N j * (u / (N : ℝ))) - eUnit (ρ j * u)‖ ≤
          ((D : ℝ) * M) * (2 * Real.pi * (|r N j / (N : ℝ) - ρ j| * C)) := by
        refine mul_le_mul hb_le (hed.trans ?_) (norm_nonneg _) (by positivity)
        have := mul_le_mul_of_nonneg_left huC.le (abs_nonneg (r N j / (N : ℝ) - ρ j))
        nlinarith [Real.pi_pos]
      have hmul : Kconst * |r N j / (N : ℝ) - ρ j| < δ := (lt_div_iff₀' hKpos).mp h3N
      have hstep : ((D : ℝ) * M) * (2 * Real.pi * (|r N j / (N : ℝ) - ρ j| * C)) ≤
          Kconst * |r N j / (N : ℝ) - ρ j| := by
        dsimp only [Kconst]; have : 0 ≤ 2 * Real.pi * C * |r N j / (N : ℝ) - ρ j| := by positivity
        nlinarith [hM0]
      exact hle1.trans_lt (hstep.trans_lt hmul)
    have htri1 := norm_add_le
      (((B N j (γ N + u / (N : ℝ)) - B N j (γ N)) * eUnit (r N j * γ N)) *
        eUnit (r N j * (u / (N : ℝ))) + (v N j - b j) * eUnit (r N j * (u / (N : ℝ))))
      (b j * (eUnit (r N j * (u / (N : ℝ))) - eUnit (ρ j * u)))
    have htri2 := norm_add_le
      (((B N j (γ N + u / (N : ℝ)) - B N j (γ N)) * eUnit (r N j * γ N)) *
        eUnit (r N j * (u / (N : ℝ))))
      ((v N j - b j) * eUnit (r N j * (u / (N : ℝ))))
    linarith
  filter_upwards [Filter.eventually_all.mpr hterm] with N hN u hu
  calc ‖H N (γ N + u / (N : ℝ)) - ∑ j : Fin (l + 1), b j * eUnit (ρ j * u)‖
      = ‖∑ j : Fin (l + 1), (B N j (γ N + u / (N : ℝ)) *
          eUnit (r N j * (γ N + u / (N : ℝ))) - b j * eUnit (ρ j * u))‖ := by
        simp only [H, Finset.sum_sub_distrib]
    _ ≤ ∑ j : Fin (l + 1), ‖B N j (γ N + u / (N : ℝ)) *
          eUnit (r N j * (γ N + u / (N : ℝ))) - b j * eUnit (ρ j * u)‖ := norm_sum_le _ _
    _ < ∑ _j : Fin (l + 1), (3 * δ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hN j u hu
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
        field_simp

end

end Papers.arxiv_2312_04454
