module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import PaperLib.Dynamics.Circle.OstrowskiBirkhoff

/-!
# Ostrowski Cartesian-Block Counting and Zero-Mean Digit `L²` Orthogonality

This module provides the finite combinatorial infrastructure on remainders `N' < q_{K-1}` needed to
control Ostrowski prefix remainders in upper-density window proofs without any `ψ(K) / (K log K)
→ ∞` growth-reduction assumption:

- **Cartesian leading-digit block counting**: `ostrowskiCartesianWindow_card_div_ge`,
  `ostrowskiClosedWindow_avoidBad_card_div_ge`, and `ostrowskiTailWindow_avoidBad_card_div_ge` count
  integers `N = b * q + N'` with `b` in `[b₁, b₂)` and `N' ∈ range q \ BadN'`, giving sharp
  proportion lower bounds `((c - c') / c - 3 / (c * A)) * (1 - ε)`.
- **Finite Markov / Chebyshev bound**: `card_filter_abs_ge_le_of_sum_sq` bounds the number of
  bad remainders `N' < q` where `|f N'| ≥ L` from `∑_{N' < q} (f N')^2 ≤ q * W`.
- **Deterministic zero-mean Ostrowski-digit `L²` orthogonality**:
  `abs_sum_ostrowski_zeroMean_mul_le` proves `|∑_{N' < q_M} U_ℓ(b_ℓ(N')) U_m(b_m(N'))| ≤
  4 * B_ℓ * B_m * q_M` whenever `ℓ < m < M` and `U_ℓ, U_m` have mean zero on
  `Finset.range a_{ℓ+1}` and `Finset.range a_{m+1}`; `sum_sq_sum_ostrowski_zeroMean_le` sums over
  all pairs to give
  `∑_{N' < q_M} (∑_{ℓ < M} U_ℓ(b_ℓ(N')))^2 ≤ q_M * (∑ (B_ℓ a_{ℓ+1})^2 + 4 * (∑ B_ℓ)^2)`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - Combinatorial replacement for the WLOG super-`K log K` step at lines 857 and 1298 by
    Carrying `L²` remainder control over Ostrowski remainders `N' < q_{K-1}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_15992

open Dynamics Finset

/-! ### 1. Cartesian Leading-Digit Block Counting Avoiding `BadN'` -/

section CartesianCounting

/-- Explicit Cartesian block counting lower bound on `Finset.Icc 1 M`: for `1 ≤ q`, `1 ≤ b₁`,
`b₁ ≤ b₂`, `b₂ * q ≤ M + 1` (or `b₂ * q - 1 ≤ M`), the image of
`Finset.Ico b₁ b₂ ×ˢ (Finset.range q \ BadN')` under `(b, N') ↦ b * q + N'` lands inside
`Finset.Icc 1 M` with quotient `N / q ∈ Finset.Ico b₁ b₂`, remainder `N % q ∈ Finset.range q \
BadN'`, `q ≤ N`, and exact cardinality `(b₂ - b₁) * (Finset.range q \ BadN').card`. -/
theorem ostrowskiCartesianWindow_card_div_ge {q b₁ b₂ M : ℕ} (hq : 1 ≤ q) (hb₁ : 1 ≤ b₁)
    (_hb : b₁ ≤ b₂) (hM : b₂ * q ≤ M + 1) (BadN' : Finset ℕ) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧
      (∀ N ∈ B, 1 ≤ N ∧ N ≤ M ∧ q ≤ N ∧ N / q ∈ Finset.Ico b₁ b₂ ∧
        N % q ∈ Finset.range q \ BadN') ∧
      (b₂ - b₁) * (q - BadN'.card) ≤ B.card := by
  classical
  let R : Finset ℕ := Finset.range q \ BadN'
  let P : Finset (ℕ × ℕ) := Finset.Ico b₁ b₂ ×ˢ R
  let φ : ℕ × ℕ → ℕ := fun p ↦ p.1 * q + p.2
  have hinj : Set.InjOn φ (P : Set (ℕ × ℕ)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    obtain ⟨_, hR₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨_, hR₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
    have hlt₁ : p₁.2 < q := Finset.mem_range.mp (Finset.mem_sdiff.mp hR₁).1
    have hlt₂ : p₂.2 < q := Finset.mem_range.mp (Finset.mem_sdiff.mp hR₂).1
    have hq1 : (φ p₁) / q = p₁.1 := by
      dsimp only [φ]; rw [add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hlt₁, zero_add]
    have hq2 : (φ p₂) / q = p₂.1 := by
      dsimp only [φ]; rw [add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hlt₂, zero_add]
    have hr1 : (φ p₁) % q = p₁.2 := by
      dsimp only [φ]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt₁]
    have hr2 : (φ p₂) % q = p₂.2 := by
      dsimp only [φ]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt₂]
    exact Prod.ext (by rw [← hq1, ← hq2, heq]) (by rw [← hr1, ← hr2, heq])
  let B : Finset ℕ := P.image φ
  have hB_prop : ∀ N ∈ B, 1 ≤ N ∧ N ≤ M ∧ q ≤ N ∧ N / q ∈ Finset.Ico b₁ b₂ ∧
      N % q ∈ Finset.range q \ BadN' := fun N hN ↦ by
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hN
    obtain ⟨hpI, hpR⟩ := Finset.mem_product.mp hpP
    obtain ⟨hpb₁, hpb₂⟩ := Finset.mem_Ico.mp hpI
    have hp_lt : p.2 < q := Finset.mem_range.mp (Finset.mem_sdiff.mp hpR).1
    have hqN : q ≤ p.1 * q + p.2 := by
      have : 1 * q ≤ p.1 * q := Nat.mul_le_mul_right q (hb₁.trans hpb₁)
      omega
    have h1N : 1 ≤ p.1 * q + p.2 := hq.trans hqN
    have hNM : p.1 * q + p.2 ≤ M := by
      have h1 : (p.1 + 1) * q ≤ b₂ * q := Nat.mul_le_mul_right q hpb₂
      rw [Nat.succ_mul] at h1
      omega
    have hdiv : (p.1 * q + p.2) / q = p.1 := by
      rw [add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hp_lt, zero_add]
    have hmod : (p.1 * q + p.2) % q = p.2 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp_lt]
    exact ⟨h1N, hNM, hqN, hdiv ▸ hpI, hmod ▸ hpR⟩
  have hB_sub : B ⊆ Finset.Icc 1 M := fun N hN ↦ by
    obtain ⟨h1N, hNM, _⟩ := hB_prop N hN
    exact Finset.mem_Icc.mpr ⟨h1N, hNM⟩
  have hR_card : q - BadN'.card ≤ R.card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.range q) BadN'
    have h2 : (Finset.range q ∩ BadN').card ≤ BadN'.card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [Finset.card_range] at h1; dsimp only [R]; omega
  have hB_card : B.card = (b₂ - b₁) * R.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.card_Ico]
  exact ⟨B, hB_sub, hB_prop, hB_card ▸ Nat.mul_le_mul_left (b₂ - b₁) hR_card⟩

/-- Closed-window Cartesian Ostrowski counting avoiding `BadN'`: for `0 ≤ c' < c`, `1 / c ≤ A`,
`1 ≤ q`, `M = Nat.floor (c * A * q)`, and `(BadN'.card : ℝ) ≤ ε * q` (`0 ≤ ε ≤ 1`), produces a
subset `B ⊆ Finset.Icc 1 M` of elements with `c' * A ≤ N / q ≤ c * A`, `q ≤ N`,
`N % q ∈ Finset.range q \ BadN'`, and relative density at least `((c - c') / c - 3 / (c * A)) *
(1 - ε)`. -/
theorem ostrowskiClosedWindow_avoidBad_card_div_ge {c' c : ℝ} (hc' : 0 ≤ c') (hcc' : c' < c)
    {A : ℝ} (hA : 1 / c ≤ A) {q : ℕ} (hq : 1 ≤ q) (BadN' : Finset ℕ) {ε : ℝ}
    (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hBad_card : (BadN'.card : ℝ) ≤ ε * (q : ℝ)) :
    let M : ℕ := Nat.floor (c * A * (q : ℝ))
    1 ≤ M ∧ ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧
      (∀ N ∈ B, 1 ≤ N ∧ N ≤ M ∧ q ≤ N ∧
        c' * A ≤ ((N / q : ℕ) : ℝ) ∧ ((N / q : ℕ) : ℝ) ≤ c * A ∧
        N % q ∈ Finset.range q \ BadN') ∧
      ((c - c') / c - 3 / (c * A)) * (1 - ε) ≤ (B.card : ℝ) / (M : ℝ) := by
  intro M
  have hc_pos : 0 < c := hc'.trans_lt hcc'
  have hA_pos : 0 < A := lt_of_lt_of_le (div_pos one_pos hc_pos) hA
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hcA_ge1 : 1 ≤ c * A := by rw [mul_comm]; exact (div_le_iff₀ hc_pos).mp hA
  have hcAq_ge1 : ((1 : ℕ) : ℝ) ≤ c * A * (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [Nat.cast_one]; nlinarith
  have hM_ge1 : 1 ≤ M := (Nat.le_floor_iff (by positivity)).mpr hcAq_ge1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hM_le_prod : (M : ℝ) ≤ c * A * (q : ℝ) := Nat.floor_le (by positivity)
  refine ⟨hM_ge1, ?_⟩
  by_cases hgap : (c - c') * A ≤ 3
  · refine ⟨∅, Finset.empty_subset _, fun _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
    have hcA_pos : 0 < c * A := mul_pos hc_pos hA_pos
    have hnum_le : c - c' ≤ 3 / A := (le_div_iff₀ hA_pos).mpr hgap
    have hdiv_le : (c - c') / c ≤ 3 / (c * A) := by
      have h := div_le_div_of_nonneg_right hnum_le hc_pos.le
      rwa [div_div, mul_comm A c] at h
    have hnonpos : ((c - c') / c - 3 / (c * A)) * (1 - ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdiv_le) (by linarith)
    simpa using hnonpos
  · push Not at hgap
    let b₁ : ℕ := max 1 (Nat.ceil (c' * A))
    let b₂ : ℕ := Nat.floor (c * A)
    have hb₁_pos : 1 ≤ b₁ := le_max_left 1 _
    have hb₁_ge : c' * A ≤ (b₁ : ℝ) :=
      (Nat.le_ceil (c' * A)).trans (by exact_mod_cast le_max_right 1 _)
    have hb₁_le : (b₁ : ℝ) ≤ c' * A + 1 := by
      have hc'A_nn : 0 ≤ c' * A := mul_nonneg hc' hA_pos.le
      have h1 : (1 : ℝ) ≤ c' * A + 1 := by linarith
      have h2 : (Nat.ceil (c' * A) : ℝ) ≤ c' * A + 1 := (Nat.ceil_lt_add_one hc'A_nn).le
      exact_mod_cast (by
        dsimp only [b₁]; rw [Nat.cast_max, Nat.cast_one]; exact max_le h1 h2)
    have hb₂_gt : c * A - 1 < (b₂ : ℝ) := by
      have := Nat.lt_floor_add_one (c * A); linarith
    have hb₂_le : (b₂ : ℝ) ≤ c * A := Nat.floor_le (by positivity)
    have hb₁_le_b₂ : b₁ ≤ b₂ := by
      have hlt : (b₁ : ℝ) < (b₂ : ℝ) + 1 := by linarith
      have hnat : b₁ < b₂ + 1 := by exact_mod_cast hlt
      omega
    have hMb₂ : b₂ * q ≤ M := by
      rw [Nat.le_floor_iff (by positivity)]; push_cast
      exact mul_le_mul_of_nonneg_right hb₂_le hqR.le
    obtain ⟨B, hB_sub, hB_prop, hB_card⟩ := ostrowskiCartesianWindow_card_div_ge
      hq hb₁_pos hb₁_le_b₂ (hMb₂.trans (Nat.le_succ M)) BadN'
    refine ⟨B, hB_sub, fun N hN ↦ ?_, ?_⟩
    · obtain ⟨h1N, hNM, hqN, hdivIco, hmodR⟩ := hB_prop N hN
      obtain ⟨hd1, hd2⟩ := Finset.mem_Ico.mp hdivIco
      have hlo_R : c' * A ≤ ((N / q : ℕ) : ℝ) := hb₁_ge.trans (by exact_mod_cast hd1)
      have hhi_R : ((N / q : ℕ) : ℝ) ≤ c * A :=
        (by exact_mod_cast hd2.le : ((N / q : ℕ) : ℝ) ≤ (b₂ : ℝ)).trans hb₂_le
      exact ⟨h1N, hNM, hqN, hlo_R, hhi_R, hmodR⟩
    · have hdiff_ge : (c - c') * A - 2 ≤ ((b₂ - b₁ : ℕ) : ℝ) := by
        rw [Nat.cast_sub hb₁_le_b₂]; linarith
      have hrem_ge : (1 - ε) * (q : ℝ) ≤ ((q - BadN'.card : ℕ) : ℝ) := by
        by_cases hle : BadN'.card ≤ q
        · rw [Nat.cast_sub hle]; linarith
        · push Not at hle
          have hq_lt : (q : ℝ) < (BadN'.card : ℝ) := by exact_mod_cast hle
          have hε_eq1 : 1 - ε ≤ 0 := by
            have h1 : (1 : ℝ) < ε := by nlinarith
            linarith
          exact (mul_nonpos_of_nonpos_of_nonneg hε_eq1 hqR.le).trans (Nat.cast_nonneg _)
      have hprod_ge : ((c - c') * A - 2) * (1 - ε) * (q : ℝ) ≤ (B.card : ℝ) := by
        have hB_R : ((b₂ - b₁ : ℕ) : ℝ) * ((q - BadN'.card : ℕ) : ℝ) ≤ (B.card : ℝ) := by
          exact_mod_cast hB_card
        have hmul := mul_le_mul hdiff_ge hrem_ge (mul_nonneg (by linarith) hqR.le) (by linarith)
        linarith
      have hcA_pos : 0 < c * A := mul_pos hc_pos hA_pos
      calc ((c - c') / c - 3 / (c * A)) * (1 - ε)
          ≤ ((c - c') / c - 2 / (c * A)) * (1 - ε) := by
            have h23 : 2 / (c * A) ≤ 3 / (c * A) :=
              div_le_div_of_nonneg_right (by norm_num) hcA_pos.le
            exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = ((c - c') * A - 2) * (1 - ε) * (q : ℝ) / (c * A * (q : ℝ)) := by
            field_simp [hc_pos.ne', hA_pos.ne', hqR.ne']
        _ ≤ ((c - c') * A - 2) * (1 - ε) * (q : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hqR.le)
              hM_pos hM_le_prod
        _ ≤ (B.card : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right hprod_ge hM_pos.le

/-- Tail-window specialization (`c' = δ`) of `ostrowskiClosedWindow_avoidBad_card_div_ge`, giving
density lower bound `(1 - δ / c - 3 / (c * A)) * (1 - ε)`. -/
theorem ostrowskiTailWindow_avoidBad_card_div_ge {δ c : ℝ} (hδ : 0 < δ) (hδc : δ < c)
    {A : ℝ} (hA : 1 / c ≤ A) {q : ℕ} (hq : 1 ≤ q) (BadN' : Finset ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hBad_card : (BadN'.card : ℝ) ≤ ε * (q : ℝ)) :
    let M : ℕ := Nat.floor (c * A * (q : ℝ))
    1 ≤ M ∧ ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧
      (∀ N ∈ B, 1 ≤ N ∧ N ≤ M ∧ q ≤ N ∧
        δ * A ≤ ((N / q : ℕ) : ℝ) ∧ ((N / q : ℕ) : ℝ) ≤ c * A ∧
        N % q ∈ Finset.range q \ BadN') ∧
      (1 - δ / c - 3 / (c * A)) * (1 - ε) ≤ (B.card : ℝ) / (M : ℝ) := by
  have hc_pos : 0 < c := hδ.trans hδc
  have heq : (c - δ) / c = 1 - δ / c := by field_simp [hc_pos.ne']
  simpa only [heq] using ostrowskiClosedWindow_avoidBad_card_div_ge
    hδ.le hδc hA hq BadN' hε0 hε1 hBad_card

end CartesianCounting

/-! ### 2. Finite Markov Inequality on `Finset.range q` -/

section FiniteMarkov

/-- Chebyshev / Markov cardinality bound on `Finset.range q`: if `∑_{n < q} (f n)^2 ≤ q * W` and
`0 < L`, then at most `q * W / L^2` points `n < q` satisfy `L ≤ |f n|`. -/
theorem card_filter_abs_ge_le_of_sum_sq {q : ℕ} {f : ℕ → ℝ} {W L : ℝ} (hL : 0 < L)
    (hsum : ∑ n ∈ Finset.range q, f n ^ 2 ≤ (q : ℝ) * W) :
    (((Finset.range q).filter fun n ↦ L ≤ |f n|).card : ℝ) ≤ (q : ℝ) * W / L ^ 2 := by
  let S : Finset ℕ := (Finset.range q).filter fun n ↦ L ≤ |f n|
  have h1 : (S.card : ℝ) * L ^ 2 ≤ ∑ n ∈ S, f n ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hL_le : L ≤ |f n| := (Finset.mem_filter.mp hn).2
    simpa only [sq_abs] using pow_le_pow_left₀ hL.le hL_le 2
  have h2 : ∑ n ∈ S, f n ^ 2 ≤ ∑ n ∈ Finset.range q, f n ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  exact (le_div_iff₀ (sq_pos_of_pos hL)).mpr (h1.trans (h2.trans hsum))

end FiniteMarkov

/-! ### 3. Deterministic Zero-Mean Ostrowski-Digit `L²` Orthogonality -/

section OstrowskiOrthogonality

private abbrev AdmTuple (α : ℝ) (M : ℕ) :=
  {b : ℕ → ℕ // IsOstrowskiAdmissible α M b ∧ ∀ ℓ, M ≤ ℓ → b ℓ = 0}

private noncomputable def updateDigit (α : ℝ) (M : ℕ) (b : AdmTuple α M) (k u : ℕ)
    (hk : k < M) (hu : u < cfPartQuotNat α (k + 1))
    (hnext : k + 1 < M → b.1 (k + 1) < cfPartQuotNat α (k + 2)) : AdmTuple α M :=
  ⟨fun j ↦ if j = k then u else b.1 j, by
    refine ⟨⟨fun h0 ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ heq ↦ ?_⟩, fun ℓ hℓ ↦ ?_⟩
    · dsimp only
      split_ifs with h
      · subst h; exact hu
      · exact b.2.1.1 h0
    · dsimp only
      split_ifs with h
      · subst h; exact hu.le
      · exact b.2.1.2.1 ℓ hℓ
    · dsimp only at heq ⊢
      split_ifs at heq with h1
      · rw [show ℓ + 2 = ℓ + 1 + 1 by omega, h1] at heq; exact absurd heq hu.ne
      · split_ifs with h2
        · exfalso; rw [h2] at hℓ heq; exact (hnext hℓ).ne heq
        · exact b.2.1.2.2 ℓ hℓ heq
    · dsimp only
      rw [ite_eq_right_iff.mpr (by omega)]; exact b.2.2 ℓ hℓ⟩

private def zeroDigit (α : ℝ) (M : ℕ) (hM : (M : ℕ∞) ≤ cfLength α) (b : AdmTuple α M) (k : ℕ) :
    AdmTuple α M :=
  ⟨fun j ↦ if j = k then 0 else b.1 j, by
    refine ⟨⟨fun h0 ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ heq ↦ ?_⟩, fun ℓ hℓ ↦ ?_⟩
    · dsimp only
      split_ifs with h
      · exact one_le_cfPartQuotNat_succ_of_lt_cfLength (lt_of_lt_of_le (by exact_mod_cast h0) hM)
      · exact b.2.1.1 h0
    · dsimp only
      split_ifs
      · exact Nat.zero_le _
      · exact b.2.1.2.1 ℓ hℓ
    · dsimp only at heq ⊢
      split_ifs at heq with h1
      · exfalso
        have hlt : ((ℓ + 1 : ℕ) : ℕ∞) < cfLength α :=
          lt_of_lt_of_le (by exact_mod_cast hℓ) hM
        have hpos := one_le_cfPartQuotNat_succ_of_lt_cfLength hlt
        rw [show ℓ + 2 = ℓ + 1 + 1 by omega] at heq
        omega
      · split_ifs
        · rfl
        · exact b.2.1.2.2 ℓ hℓ heq
    · dsimp only
      split_ifs
      · rfl
      · exact b.2.2 ℓ hℓ⟩

private lemma zeroDigit_idem (α : ℝ) (M : ℕ) (hM : (M : ℕ∞) ≤ cfLength α) (b : AdmTuple α M)
    (k : ℕ) : zeroDigit α M hM (zeroDigit α M hM b k) k = zeroDigit α M hM b k := by
  ext j; simp only [zeroDigit]; split_ifs <;> rfl

private lemma updateDigit_apply_self (α : ℝ) (M : ℕ) (b : AdmTuple α M) (k u : ℕ)
    (hk : k < M) (hu : u < cfPartQuotNat α (k + 1))
    (hnext : k + 1 < M → b.1 (k + 1) < cfPartQuotNat α (k + 2)) :
    (updateDigit α M b k u hk hu hnext).1 k = u := by
  simp [updateDigit]

private lemma zeroDigit_updateDigit (α : ℝ) (M : ℕ) (hM : (M : ℕ∞) ≤ cfLength α) (b : AdmTuple α M)
    (k u : ℕ) (hk : k < M) (hu : u < cfPartQuotNat α (k + 1))
    (hnext : k + 1 < M → b.1 (k + 1) < cfPartQuotNat α (k + 2)) :
    zeroDigit α M hM (updateDigit α M b k u hk hu hnext) k = zeroDigit α M hM b k := by
  ext j; simp only [zeroDigit, updateDigit]; split_ifs <;> rfl

private lemma fiber_sum_zero {α : ℝ} {M : ℕ} [Fintype (AdmTuple α M)]
    (hM : (M : ℕ∞) ≤ cfLength α) (k : ℕ) (hk : k < M)
    (P : AdmTuple α M → Prop) [DecidablePred P]
    (hP_pres : ∀ b u (hu : u < cfPartQuotNat α (k + 1))
      (hnext : k + 1 < M → (zeroDigit α M hM b k).1 (k + 1) < cfPartQuotNat α (k + 2)),
      P b → P (updateDigit α M (zeroDigit α M hM b k) k u hk hu hnext))
    (hP_lt : ∀ b, P b → b.1 k < cfPartQuotNat α (k + 1))
    (hP_next : ∀ b, P b → k + 1 < M → b.1 (k + 1) < cfPartQuotNat α (k + 2))
    (f : ℕ → ℝ) (hf_sum : ∑ u ∈ Finset.range (cfPartQuotNat α (k + 1)), f u = 0)
    (g : AdmTuple α M → ℝ) (hg_indep : ∀ b₁ b₂ : AdmTuple α M,
      (∀ j, j ≠ k → b₁.1 j = b₂.1 j) → g b₁ = g b₂) :
    ∑ b ∈ (Finset.univ : Finset (AdmTuple α M)).filter P, f (b.1 k) * g b = 0 := by
  classical
  let S : Finset (AdmTuple α M) := Finset.univ.filter P
  let F : Finset (AdmTuple α M) := S.image (zeroDigit α M hM · k)
  have hfib : ∑ b₀ ∈ F, ∑ b ∈ S with zeroDigit α M hM b k = b₀, f (b.1 k) * g b =
      ∑ b ∈ S, f (b.1 k) * g b :=
    Finset.sum_fiberwise_of_maps_to (fun b hb ↦ Finset.mem_image_of_mem _ hb)
      (fun b ↦ f (b.1 k) * g b)
  rw [← hfib]
  refine Finset.sum_eq_zero fun b₀ hb₀ ↦ ?_
  obtain ⟨b_wit, hb_witS, rfl⟩ := Finset.mem_image.mp hb₀
  have hb_witP : P b_wit := (Finset.mem_filter.mp hb_witS).2
  have hnext : k + 1 < M → (zeroDigit α M hM b_wit k).1 (k + 1) < cfPartQuotNat α (k + 2) :=
    fun h ↦ by simpa [zeroDigit, show k + 1 ≠ k by omega] using hP_next b_wit hb_witP h
  let φ : (u : ℕ) → u ∈ Finset.range (cfPartQuotNat α (k + 1)) → AdmTuple α M :=
    fun u hu ↦ updateDigit α M (zeroDigit α M hM b_wit k) k u hk (Finset.mem_range.mp hu) hnext
  have hbij : ∑ b ∈ S.filter (fun b ↦ zeroDigit α M hM b k = zeroDigit α M hM b_wit k),
      f (b.1 k) * g b =
      ∑ u ∈ Finset.range (cfPartQuotNat α (k + 1)),
        f u * g (zeroDigit α M hM b_wit k) := by
    refine Finset.sum_bij (i := fun b _ ↦ b.1 k)
      (hi := fun b hb ↦ Finset.mem_range.mpr
        (hP_lt b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2))
      (i_inj := fun b₁ hb₁ b₂ hb₂ heq ↦ by
        have hz₁ := (Finset.mem_filter.mp hb₁).2
        have hz₂ := (Finset.mem_filter.mp hb₂).2
        ext j
        by_cases hj : j = k
        · rw [hj, heq]
        · have h1 : (zeroDigit α M hM b₁ k).1 j = b₁.1 j := by simp [zeroDigit, hj]
          have h2 : (zeroDigit α M hM b₂ k).1 j = b₂.1 j := by simp [zeroDigit, hj]
          rw [← h1, ← h2, hz₁, hz₂])
      (i_surj := fun u hu ↦ by
        refine ⟨φ u hu, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hP_pres b_wit u (Finset.mem_range.mp hu) hnext hb_witP⟩, ?_⟩, ?_⟩
        · dsimp only [φ]
          rw [zeroDigit_updateDigit, zeroDigit_idem]
        · dsimp only [φ]; rw [updateDigit_apply_self])
      (h := fun b hb ↦ by
        rw [hg_indep b (zeroDigit α M hM b_wit k) fun j hj ↦ by
          have hz := (Finset.mem_filter.mp hb).2
          have h1 : (zeroDigit α M hM b k).1 j = b.1 j := by simp [zeroDigit, hj]
          rw [← h1, hz]])
  rw [hbij, ← Finset.sum_mul, hf_sum, zero_mul]

private lemma card_fixedCoords_mul_prod_le {α : ℝ} {M : ℕ}
    (hM : (M : ℕ∞) ≤ cfLength α) (I : Finset ℕ) (hI_lt : ∀ j ∈ I, j < M)
    (S : Finset (AdmTuple α M)) (val : ℕ → ℕ)
    (hS_val : ∀ b ∈ S, ∀ j ∈ I, b.1 j = val j)
    (hS_next : ∀ b ∈ S, ∀ j ∈ I, j + 1 < M → j + 1 ∉ I →
      b.1 (j + 1) < cfPartQuotNat α (j + 2)) :
    (∏ j ∈ I, cfPartQuotNat α (j + 1)) * S.card ≤ convDen α M := by
  classical
  let : Fintype (AdmTuple α M) := Fintype.ofEquiv (Fin (convDen α M)) (ostrowskiEquiv hM)
  let F := ∀ j : I, Fin (cfPartQuotNat α (j.1 + 1))
  let ψ : AdmTuple α M × F → AdmTuple α M := fun ⟨b, v⟩ ↦
    if hbS : b ∈ S then
      ⟨fun j ↦ if hj : j ∈ I then (v ⟨j, hj⟩).1 else b.1 j, by
        refine ⟨⟨fun h0 ↦ ?_, fun j hj ↦ ?_, fun j hj heq ↦ ?_⟩, fun j hj ↦ ?_⟩
        · dsimp only
          split_ifs with h0I
          · exact (v ⟨0, h0I⟩).2
          · exact b.2.1.1 h0
        · dsimp only
          split_ifs with hjI
          · exact (v ⟨j, hjI⟩).2.le
          · exact b.2.1.2.1 j hj
        · dsimp only at heq ⊢
          split_ifs at heq with hj1I
          · exact absurd heq (Nat.ne_of_lt (v ⟨j + 1, hj1I⟩).2)
          · split_ifs with hjI
            · exfalso; exact (hS_next b hbS j hjI hj hj1I).ne heq
            · exact b.2.1.2.2 j hj heq
        · dsimp only
          split_ifs with hjI
          · exact absurd (hI_lt j hjI) (not_lt.mpr hj)
          · exact b.2.2 j hj⟩
    else b
  have hinj : Set.InjOn ψ
      ((S ×ˢ (Finset.univ : Finset F) : Finset (AdmTuple α M × F)) : Set (AdmTuple α M × F)) := by
    rintro ⟨b₁, v₁⟩ h₁ ⟨b₂, v₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have hb₁ : b₁ ∈ S := h₁.1
    have hb₂ : b₂ ∈ S := h₂.1
    have hfun : ∀ j, (ψ ⟨b₁, v₁⟩).1 j = (ψ ⟨b₂, v₂⟩).1 j := fun j ↦ by rw [heq]
    have hv : v₁ = v₂ := by
      ext ⟨j, hj⟩
      have h := hfun j
      simpa only [ψ, hb₁, hb₂, ↓reduceDIte, hj] using h
    have hb : b₁ = b₂ := by
      ext j
      by_cases hj : j ∈ I
      · rw [hS_val b₁ hb₁ j hj, hS_val b₂ hb₂ j hj]
      · have h := hfun j
        simpa only [ψ, hb₁, hb₂, ↓reduceDIte, hj] using h
    exact Prod.ext hb hv
  have hcard_le : (S ×ˢ (Finset.univ : Finset F)).card ≤
      (Finset.univ : Finset (AdmTuple α M)).card :=
    Finset.card_le_card_of_injOn ψ (fun _ _ ↦ Finset.mem_univ _) hinj
  have hcard_F : Fintype.card F = ∏ j ∈ I, cfPartQuotNat α (j + 1) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_coe_sort I (fun j ↦ cfPartQuotNat α (j + 1))
  have hcard_Adm : (Finset.univ : Finset (AdmTuple α M)).card = convDen α M := by
    rw [Finset.card_univ, Fintype.card_congr (ostrowskiEquiv hM).symm, Fintype.card_fin]
  rw [Finset.card_product, Finset.card_univ, hcard_F, mul_comm] at hcard_le
  exact hcard_le.trans_eq hcard_Adm

private lemma card_maxDigit_both_le {α : ℝ} {M : ℕ} [Fintype (AdmTuple α M)]
    (hM : (M : ℕ∞) ≤ cfLength α) {ℓ m : ℕ} (hℓm : ℓ < m) (hmM : m < M) :
    cfPartQuotNat α (ℓ + 1) * cfPartQuotNat α (m + 1) *
      ((Finset.univ : Finset (AdmTuple α M)).filter fun b ↦
        (b.1 ℓ = cfPartQuotNat α (ℓ + 1) ∨ b.1 (ℓ + 1) = cfPartQuotNat α (ℓ + 2)) ∧
        (b.1 m = cfPartQuotNat α (m + 1) ∨
          (m + 1 < M ∧ b.1 (m + 1) = cfPartQuotNat α (m + 2)))).card ≤
      4 * convDen α M := by
  classical
  let a : ℕ → ℕ := fun j ↦ cfPartQuotNat α (j + 1)
  have ha_pos : ∀ j < M, 1 ≤ a j := fun j hj ↦ one_le_cfPartQuotNat_succ_of_lt_cfLength
    (lt_of_lt_of_le (by exact_mod_cast hj) hM)
  let S₁ : Finset (AdmTuple α M) := Finset.univ.filter fun b ↦ b.1 ℓ = a ℓ ∧ b.1 m = a m
  let S₂ : Finset (AdmTuple α M) :=
    Finset.univ.filter fun b ↦ b.1 ℓ = a ℓ ∧ m + 1 < M ∧ b.1 (m + 1) = a (m + 1)
  let S₃ : Finset (AdmTuple α M) := Finset.univ.filter fun b ↦ b.1 (ℓ + 1) = a (ℓ + 1) ∧ b.1 m = a m
  let S₄ : Finset (AdmTuple α M) :=
    Finset.univ.filter fun b ↦ b.1 (ℓ + 1) = a (ℓ + 1) ∧ m + 1 < M ∧ b.1 (m + 1) = a (m + 1)
  have hS₁ : a ℓ * a m * S₁.card ≤ convDen α M := by
    let I : Finset ℕ := {ℓ, m}
    have hprod : ∏ j ∈ I, a j = a ℓ * a m := by
      dsimp only [I]; rw [Finset.prod_pair hℓm.ne]
    have hcard := card_fixedCoords_mul_prod_le hM I
      (fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with hj_eq | h
        · rw [hj_eq]; omega
        · rw [Finset.mem_singleton.mp h]; exact hmM)
      S₁ a
      (fun b hb j hj ↦ by
        have hb' := (Finset.mem_filter.mp hb).2
        rcases Finset.mem_insert.mp hj with hj_eq | h
        · rw [hj_eq]; exact hb'.1
        · rw [Finset.mem_singleton.mp h]; exact hb'.2)
      (fun b hb j hj hjm hj1I ↦ by
        have hb' := (Finset.mem_filter.mp hb).2
        have hbj : b.1 j = a j := by
          rcases Finset.mem_insert.mp hj with hj_eq | h
          · rw [hj_eq]; exact hb'.1
          · rw [Finset.mem_singleton.mp h]; exact hb'.2
        by_contra hnot; push Not at hnot
        have hge : b.1 (j + 1) = a (j + 1) := le_antisymm (b.2.1.2.1 (j + 1) hjm) hnot
        have h0 := b.2.1.2.2 j hjm hge
        have hj_lt : j < M := by omega
        have := ha_pos j hj_lt
        omega)
    change (∏ j ∈ I, a j) * S₁.card ≤ convDen α M at hcard
    rwa [hprod] at hcard
  have hS₂ : a ℓ * a m * S₂.card ≤ convDen α M := by
    by_cases hm1 : m + 1 < M
    · let I : Finset ℕ := {ℓ, m, m + 1}
      have hℓ_nin : ℓ ∉ ({m, m + 1} : Finset ℕ) := by simp; omega
      have hm_nin : m ∉ ({m + 1} : Finset ℕ) := by simp
      have hprod : ∏ j ∈ I, a j = a ℓ * a m * a (m + 1) := by
        dsimp only [I]
        rw [Finset.prod_insert hℓ_nin, Finset.prod_insert hm_nin, Finset.prod_singleton, mul_assoc]
      have hcard := card_fixedCoords_mul_prod_le hM I
        (fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with hj_eq | h
          · rw [hj_eq]; omega
          · rcases Finset.mem_insert.mp h with hj_eq | h'
            · rw [hj_eq]; exact hmM
            · rw [Finset.mem_singleton.mp h']; exact hm1)
        S₂ (fun j ↦ if j = m then 0 else a j)
        (fun b hb j hj ↦ by
          have hb' := (Finset.mem_filter.mp hb).2
          rcases Finset.mem_insert.mp hj with hj_eq | h
          · rw [hj_eq]; simp [hℓm.ne, hb'.1]
          · rcases Finset.mem_insert.mp h with hj_eq | h'
            · rw [hj_eq]; simp [b.2.1.2.2 m hb'.2.1 hb'.2.2]
            · rw [Finset.mem_singleton.mp h']; simp [hb'.2.2])
        (fun b hb j hj hjm hj1I ↦ by
          have hb' := (Finset.mem_filter.mp hb).2
          rcases Finset.mem_insert.mp hj with hj_eq | h
          · rw [hj_eq] at hjm ⊢
            by_contra hnot; push Not at hnot
            have hge : b.1 (ℓ + 1) = a (ℓ + 1) := le_antisymm (b.2.1.2.1 (ℓ + 1) hjm) hnot
            have h0 := b.2.1.2.2 ℓ hjm hge
            have := ha_pos ℓ (by omega)
            omega
          · rcases Finset.mem_insert.mp h with hj_eq | h'
            · rw [hj_eq] at hj1I; exfalso; apply hj1I; simp [I]
            · rw [Finset.mem_singleton.mp h'] at hjm ⊢
              by_contra hnot; push Not at hnot
              have hge : b.1 (m + 1 + 1) = a (m + 1 + 1) :=
                le_antisymm (b.2.1.2.1 (m + 1 + 1) hjm) hnot
              have h0 := b.2.1.2.2 (m + 1) hjm hge
              have := ha_pos (m + 1) hm1
              omega)
      change (∏ j ∈ I, a j) * S₂.card ≤ convDen α M at hcard
      rw [hprod] at hcard
      have ha_m1 := ha_pos (m + 1) hm1
      calc a ℓ * a m * S₂.card ≤ a ℓ * a m * a (m + 1) * S₂.card :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ha_m1)
        _ ≤ convDen α M := hcard
    · have hS₂0 : S₂ = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ hm1 h.2.1
      rw [hS₂0, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  have hS₃ : a ℓ * a m * S₃.card ≤ convDen α M := by
    by_cases hℓ1m : ℓ + 1 = m
    · let I : Finset ℕ := {ℓ, m}
      have hprod : ∏ j ∈ I, a j = a ℓ * a m := by
        dsimp only [I]; rw [Finset.prod_pair hℓm.ne]
      have hcard := card_fixedCoords_mul_prod_le hM I
        (fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with hj_eq | h
          · rw [hj_eq]; omega
          · rw [Finset.mem_singleton.mp h]; exact hmM)
        S₃ (fun j ↦ if j = ℓ then 0 else a j)
        (fun b hb j hj ↦ by
          have hb' := (Finset.mem_filter.mp hb).2
          rcases Finset.mem_insert.mp hj with hj_eq | h
          · rw [hj_eq]; simp [b.2.1.2.2 ℓ (hℓ1m ▸ hmM) hb'.1]
          · rw [Finset.mem_singleton.mp h]; simp [hℓm.ne', hb'.2])
        (fun b hb j hj hjm hj1I ↦ by
          have hb' := (Finset.mem_filter.mp hb).2
          rcases Finset.mem_insert.mp hj with hj_eq | h
          · rw [hj_eq] at hj1I; exfalso; apply hj1I; simp [I, hℓ1m]
          · rw [Finset.mem_singleton.mp h] at hjm ⊢
            by_contra hnot; push Not at hnot
            have hge : b.1 (m + 1) = a (m + 1) := le_antisymm (b.2.1.2.1 (m + 1) hjm) hnot
            have h0 := b.2.1.2.2 m hjm hge
            have := ha_pos m hmM
            omega)
      change (∏ j ∈ I, a j) * S₃.card ≤ convDen α M at hcard
      rwa [hprod] at hcard
    · have hℓ1_lt : ℓ + 1 < m := by omega
      let I : Finset ℕ := {ℓ, ℓ + 1, m}
      have hℓ_nin : ℓ ∉ ({ℓ + 1, m} : Finset ℕ) := by simp; omega
      have hℓ1_nin : ℓ + 1 ∉ ({m} : Finset ℕ) := by simp [hℓ1_lt.ne]
      have hprod : ∏ j ∈ I, a j = a ℓ * a (ℓ + 1) * a m := by
        dsimp only [I]
        rw [Finset.prod_insert hℓ_nin, Finset.prod_insert hℓ1_nin, Finset.prod_singleton, mul_assoc]
      have hcard := card_fixedCoords_mul_prod_le hM I
        (fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with hj_eq | h
          · rw [hj_eq]; omega
          · rcases Finset.mem_insert.mp h with hj_eq | h'
            · rw [hj_eq]; omega
            · rw [Finset.mem_singleton.mp h']; exact hmM)
        S₃ (fun j ↦ if j = ℓ then 0 else a j)
        (fun b hb j hj ↦ by
          have hb' := (Finset.mem_filter.mp hb).2
          rcases Finset.mem_insert.mp hj with hj_eq | h
          · rw [hj_eq]; simp [b.2.1.2.2 ℓ (by omega) hb'.1]
          · rcases Finset.mem_insert.mp h with hj_eq | h'
            · rw [hj_eq]; simp [hb'.1]
            · rw [Finset.mem_singleton.mp h']; simp [hℓm.ne', hb'.2])
        (fun b hb j hj hjm hj1I ↦ by
          have hb' := (Finset.mem_filter.mp hb).2
          rcases Finset.mem_insert.mp hj with hj_eq | h
          · rw [hj_eq] at hj1I; exfalso; apply hj1I; simp [I]
          · rcases Finset.mem_insert.mp h with hj_eq | h'
            · rw [hj_eq] at hjm ⊢
              by_contra hnot; push Not at hnot
              have hge : b.1 (ℓ + 1 + 1) = a (ℓ + 1 + 1) :=
                le_antisymm (b.2.1.2.1 (ℓ + 1 + 1) hjm) hnot
              have h0 := b.2.1.2.2 (ℓ + 1) hjm hge
              have := ha_pos (ℓ + 1) (by omega)
              omega
            · rw [Finset.mem_singleton.mp h'] at hjm ⊢
              by_contra hnot; push Not at hnot
              have hge : b.1 (m + 1) = a (m + 1) := le_antisymm (b.2.1.2.1 (m + 1) hjm) hnot
              have h0 := b.2.1.2.2 m hjm hge
              have := ha_pos m hmM
              omega)
      change (∏ j ∈ I, a j) * S₃.card ≤ convDen α M at hcard
      rw [hprod] at hcard
      have ha_ℓ1 := ha_pos (ℓ + 1) (by omega)
      calc a ℓ * a m * S₃.card ≤ a ℓ * a (ℓ + 1) * a m * S₃.card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (a m) (Nat.le_mul_of_pos_right _ ha_ℓ1))
        _ ≤ convDen α M := hcard
  have hS₄ : a ℓ * a m * S₄.card ≤ convDen α M := by
    by_cases hm1 : m + 1 < M
    · by_cases hℓ1m : ℓ + 1 = m
      · have hS₄0 : S₄ = ∅ := Finset.filter_eq_empty_iff.mpr fun b _ h ↦ by
          have h0 := b.2.1.2.2 m hm1 h.2.2
          have h1 : b.1 m = a m := by simpa [hℓ1m] using h.1
          have := ha_pos m hmM
          omega
        rw [hS₄0, Finset.card_empty, mul_zero]; exact Nat.zero_le _
      · have hℓ1_lt : ℓ + 1 < m := by omega
        let I : Finset ℕ := {ℓ, ℓ + 1, m, m + 1}
        have hℓ_nin : ℓ ∉ ({ℓ + 1, m, m + 1} : Finset ℕ) := by simp; omega
        have hℓ1_nin : ℓ + 1 ∉ ({m, m + 1} : Finset ℕ) := by simp; omega
        have hm_nin : m ∉ ({m + 1} : Finset ℕ) := by simp
        have hprod : ∏ j ∈ I, a j = a ℓ * a (ℓ + 1) * a m * a (m + 1) := by
          dsimp only [I]
          rw [Finset.prod_insert hℓ_nin, Finset.prod_insert hℓ1_nin,
            Finset.prod_insert hm_nin, Finset.prod_singleton]
          ring
        have hcard := card_fixedCoords_mul_prod_le hM I
          (fun j hj ↦ by
            rcases Finset.mem_insert.mp hj with hj_eq | h
            · rw [hj_eq]; omega
            · rcases Finset.mem_insert.mp h with hj_eq | h'
              · rw [hj_eq]; omega
              · rcases Finset.mem_insert.mp h' with hj_eq | h''
                · rw [hj_eq]; exact hmM
                · rw [Finset.mem_singleton.mp h'']; exact hm1)
          S₄ (fun j ↦ if j = ℓ ∨ j = m then 0 else a j)
          (fun b hb j hj ↦ by
            have hb' := (Finset.mem_filter.mp hb).2
            rcases Finset.mem_insert.mp hj with hj_eq | h
            · rw [hj_eq]; simp [b.2.1.2.2 ℓ (by omega) hb'.1]
            · rcases Finset.mem_insert.mp h with hj_eq | h'
              · rw [hj_eq]; simp [hℓ1_lt.ne, hb'.1]
              · rcases Finset.mem_insert.mp h' with hj_eq | h''
                · rw [hj_eq]; simp [b.2.1.2.2 m hb'.2.1 hb'.2.2]
                · rw [Finset.mem_singleton.mp h'']
                  simp [show m + 1 ≠ ℓ by omega, hb'.2.2])
          (fun b hb j hj hjm hj1I ↦ by
            have hb' := (Finset.mem_filter.mp hb).2
            rcases Finset.mem_insert.mp hj with hj_eq | h
            · rw [hj_eq] at hj1I; exfalso; apply hj1I; simp [I]
            · rcases Finset.mem_insert.mp h with hj_eq | h'
              · rw [hj_eq] at hjm ⊢
                by_contra hnot; push Not at hnot
                have hge : b.1 (ℓ + 1 + 1) = a (ℓ + 1 + 1) :=
                  le_antisymm (b.2.1.2.1 (ℓ + 1 + 1) hjm) hnot
                have h0 := b.2.1.2.2 (ℓ + 1) hjm hge
                have := ha_pos (ℓ + 1) (by omega)
                omega
              · rcases Finset.mem_insert.mp h' with hj_eq | h''
                · rw [hj_eq] at hj1I; exfalso; apply hj1I; simp [I]
                · rw [Finset.mem_singleton.mp h''] at hjm ⊢
                  by_contra hnot; push Not at hnot
                  have hge : b.1 (m + 1 + 1) = a (m + 1 + 1) :=
                    le_antisymm (b.2.1.2.1 (m + 1 + 1) hjm) hnot
                  have h0 := b.2.1.2.2 (m + 1) hjm hge
                  have := ha_pos (m + 1) hm1
                  omega)
        change (∏ j ∈ I, a j) * S₄.card ≤ convDen α M at hcard
        rw [hprod] at hcard
        have ha_ℓ1 := ha_pos (ℓ + 1) (by omega)
        have ha_m1 := ha_pos (m + 1) hm1
        have hmul_le : a ℓ * a m ≤ a ℓ * a (ℓ + 1) * a m * a (m + 1) :=
          (Nat.mul_le_mul_right (a m) (Nat.le_mul_of_pos_right _ ha_ℓ1)).trans
            (Nat.le_mul_of_pos_right _ ha_m1)
        exact (Nat.mul_le_mul_right _ hmul_le).trans hcard
    · have hS₄0 : S₄ = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ hm1 h.2.1
      rw [hS₄0, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  let S_both : Finset (AdmTuple α M) := Finset.univ.filter fun b ↦
    (b.1 ℓ = a ℓ ∨ b.1 (ℓ + 1) = a (ℓ + 1)) ∧ (b.1 m = a m ∨ (m + 1 < M ∧ b.1 (m + 1) = a (m + 1)))
  have hsub : S_both ⊆ ((S₁ ∪ S₂) ∪ (S₃ ∪ S₄)) := fun b hb ↦ by
    obtain ⟨_, hℓp, hmp⟩ := Finset.mem_filter.mp hb
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, S₃, S₄]
    rcases hℓp with hℓ1 | hℓ2 <;> rcases hmp with hm1 | hm2
    · exact Or.inl (Or.inl ⟨hℓ1, hm1⟩)
    · exact Or.inl (Or.inr ⟨hℓ1, hm2⟩)
    · exact Or.inr (Or.inl ⟨hℓ2, hm1⟩)
    · exact Or.inr (Or.inr ⟨hℓ2, hm2⟩)
  have hcard_tot : S_both.card ≤ S₁.card + S₂.card + S₃.card + S₄.card := by
    have h0 := Finset.card_le_card hsub
    have h1 := Finset.card_union_le (S₁ ∪ S₂) (S₃ ∪ S₄)
    have h2 := Finset.card_union_le S₁ S₂
    have h3 := Finset.card_union_le S₃ S₄
    omega
  calc a ℓ * a m * S_both.card
      ≤ a ℓ * a m * (S₁.card + S₂.card + S₃.card + S₄.card) := Nat.mul_le_mul_left _ hcard_tot
    _ = a ℓ * a m * S₁.card + a ℓ * a m * S₂.card + a ℓ * a m * S₃.card +
          a ℓ * a m * S₄.card := by ring
    _ ≤ convDen α M + convDen α M + convDen α M + convDen α M := by linarith
    _ = 4 * convDen α M := by ring

/-- **Zero-mean Ostrowski-digit correlation bound**: for `(M : ℕ∞) ≤ cfLength α`, distinct digit
indices `ℓ < m < M`, and functions `U_ℓ, U_m : ℕ → ℝ` with mean zero on
`Finset.range (cfPartQuotNat α (ℓ + 1))` and `Finset.range (cfPartQuotNat α (m + 1))` satisfying
`|U_ℓ u| ≤ B_ℓ * a_{ℓ+1}` (`u ≤ a_{ℓ+1}`) and `|U_m u| ≤ B_m * a_{m+1}` (`u ≤ a_{m+1}`),
`|∑ N' ∈ range (convDen α M), U_ℓ (ostrowskiDigit α N' ℓ) * U_m (ostrowskiDigit α N' m)| ≤
4 * B_ℓ * B_m * convDen α M`. -/
theorem abs_sum_ostrowski_zeroMean_mul_le {α : ℝ} {M : ℕ} (hM : (M : ℕ∞) ≤ cfLength α)
    {ℓ m : ℕ} (hℓm : ℓ < m) (hmM : m < M) {U_ℓ U_m : ℕ → ℝ} {B_ℓ B_m : ℝ}
    (hB_ℓ : 0 ≤ B_ℓ) (hB_m : 0 ≤ B_m)
    (hU_ℓ_sum : ∑ u ∈ Finset.range (cfPartQuotNat α (ℓ + 1)), U_ℓ u = 0)
    (hU_m_sum : ∑ u ∈ Finset.range (cfPartQuotNat α (m + 1)), U_m u = 0)
    (hU_ℓ_bd : ∀ u ≤ cfPartQuotNat α (ℓ + 1), |U_ℓ u| ≤ B_ℓ * (cfPartQuotNat α (ℓ + 1) : ℝ))
    (hU_m_bd : ∀ u ≤ cfPartQuotNat α (m + 1), |U_m u| ≤ B_m * (cfPartQuotNat α (m + 1) : ℝ)) :
    |∑ N' ∈ Finset.range (convDen α M),
        U_ℓ (ostrowskiDigit α N' ℓ) * U_m (ostrowskiDigit α N' m)| ≤
      4 * B_ℓ * B_m * (convDen α M : ℝ) := by
  classical
  let : Fintype (AdmTuple α M) := Fintype.ofEquiv (Fin (convDen α M)) (ostrowskiEquiv hM)
  let a : ℕ → ℕ := fun j ↦ cfPartQuotNat α (j + 1)
  let eqv := ostrowskiEquiv hM
  have hsum_adm : ∑ N' ∈ Finset.range (convDen α M),
        U_ℓ (ostrowskiDigit α N' ℓ) * U_m (ostrowskiDigit α N' m) =
      ∑ b : AdmTuple α M, U_ℓ (b.1 ℓ) * U_m (b.1 m) := by
    rw [← Fin.sum_univ_eq_sum_range (fun N' ↦ U_ℓ (ostrowskiDigit α N' ℓ) *
      U_m (ostrowskiDigit α N' m))]
    refine Fintype.sum_equiv eqv _ (fun b ↦ U_ℓ (b.1 ℓ) * U_m (b.1 m)) fun n ↦ ?_
    simp [eqv, ostrowskiEquiv_apply]
  rw [hsum_adm]
  let badℓ : AdmTuple α M → Prop := fun b ↦ b.1 ℓ = a ℓ ∨ b.1 (ℓ + 1) = a (ℓ + 1)
  let badm : AdmTuple α M → Prop := fun b ↦ b.1 m = a m ∨ (m + 1 < M ∧ b.1 (m + 1) = a (m + 1))
  have hzero_m : ∑ b ∈ Finset.univ.filter (fun b : AdmTuple α M ↦ ¬ badm b),
      U_ℓ (b.1 ℓ) * U_m (b.1 m) = 0 := by
    rw [show ∑ b ∈ Finset.univ.filter (fun b : AdmTuple α M ↦ ¬ badm b),
        U_ℓ (b.1 ℓ) * U_m (b.1 m) =
      ∑ b ∈ Finset.univ.filter (fun b : AdmTuple α M ↦ ¬ badm b),
        U_m (b.1 m) * U_ℓ (b.1 ℓ) from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    exact fiber_sum_zero hM m hmM (fun b ↦ ¬ badm b)
      (fun b u hu _ hb ↦ by
        intro hbad
        rcases hbad with h1 | ⟨hm1, h2⟩
        · simp only [updateDigit, ↓reduceIte] at h1; exact hu.ne h1
        · apply hb; right; refine ⟨hm1, ?_⟩
          simpa [updateDigit, zeroDigit, show m + 1 ≠ m by omega] using h2)
      (fun b hb ↦ lt_of_le_of_ne (b.2.1.2.1 m hmM) fun heq ↦ hb (Or.inl heq))
      (fun b hb hm1 ↦ lt_of_le_of_ne (b.2.1.2.1 (m + 1) hm1) fun heq ↦ hb (Or.inr ⟨hm1, heq⟩))
      U_m hU_m_sum (fun b ↦ U_ℓ (b.1 ℓ))
      (fun b₁ b₂ hind ↦ by rw [hind ℓ hℓm.ne])
  have hzero_ℓ : ∑ b ∈ Finset.univ.filter (fun b : AdmTuple α M ↦ badm b ∧ ¬ badℓ b),
      U_ℓ (b.1 ℓ) * U_m (b.1 m) = 0 :=
    fiber_sum_zero hM ℓ (hℓm.trans hmM) (fun b ↦ badm b ∧ ¬ badℓ b)
      (fun b u hu _ ⟨hbm, hnℓ⟩ ↦ by
        refine ⟨?_, ?_⟩
        · rcases hbm with h1 | ⟨hm1, h2⟩
          · left; simpa [updateDigit, zeroDigit, hℓm.ne'] using h1
          · right; exact ⟨hm1, by
              simpa [updateDigit, zeroDigit, show m + 1 ≠ ℓ by omega] using h2⟩
        · intro hbad
          rcases hbad with h1 | h2
          · simp only [updateDigit, ↓reduceIte] at h1; exact hu.ne h1
          · apply hnℓ; right
            simpa [updateDigit, zeroDigit, show ℓ + 1 ≠ ℓ by omega] using h2)
      (fun b ⟨_, hnℓ⟩ ↦ lt_of_le_of_ne (b.2.1.2.1 ℓ (hℓm.trans hmM)) fun heq ↦ hnℓ (Or.inl heq))
      (fun b ⟨_, hnℓ⟩ hℓ1 ↦ lt_of_le_of_ne (b.2.1.2.1 (ℓ + 1) hℓ1) fun heq ↦ hnℓ (Or.inr heq))
      U_ℓ hU_ℓ_sum (fun b ↦ U_m (b.1 m))
      (fun b₁ b₂ hind ↦ by rw [hind m hℓm.ne'])
  have hsplit_all : ∑ b : AdmTuple α M, U_ℓ (b.1 ℓ) * U_m (b.1 m) =
      ∑ b ∈ Finset.univ.filter (fun b : AdmTuple α M ↦ badℓ b ∧ badm b),
        U_ℓ (b.1 ℓ) * U_m (b.1 m) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (AdmTuple α M))
      badm (fun b ↦ U_ℓ (b.1 ℓ) * U_m (b.1 m))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (AdmTuple α M))
      (fun b ↦ badm b ∧ badℓ b) (fun b ↦ U_ℓ (b.1 ℓ) * U_m (b.1 m))).symm
    rw [hzero_m, add_zero] at h1
    have hpart : (Finset.univ.filter fun b : AdmTuple α M ↦ badm b) =
        (Finset.univ.filter fun b : AdmTuple α M ↦ badℓ b ∧ badm b) ∪
          (Finset.univ.filter fun b : AdmTuple α M ↦ badm b ∧ ¬ badℓ b) := by
      ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint (Finset.univ.filter fun b : AdmTuple α M ↦ badℓ b ∧ badm b)
        (Finset.univ.filter fun b : AdmTuple α M ↦ badm b ∧ ¬ badℓ b) :=
      Finset.disjoint_left.mpr fun b h1 h2 ↦
        (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.1
    rw [h1, hpart, Finset.sum_union hdisj, hzero_ℓ, add_zero]
  rw [hsplit_all]
  let S_both : Finset (AdmTuple α M) :=
    Finset.univ.filter fun b ↦ badℓ b ∧ badm b
  have hterm_bd : ∀ b ∈ S_both,
      |U_ℓ (b.1 ℓ) * U_m (b.1 m)| ≤ B_ℓ * (a ℓ : ℝ) * (B_m * (a m : ℝ)) := fun b _ ↦ by
    rw [abs_mul]
    exact mul_le_mul (hU_ℓ_bd (b.1 ℓ) (b.2.1.2.1 ℓ (hℓm.trans hmM)))
      (hU_m_bd (b.1 m) (b.2.1.2.1 m hmM)) (abs_nonneg _)
      (mul_nonneg hB_ℓ (Nat.cast_nonneg _))
  have hcard_R : (a ℓ : ℝ) * (a m : ℝ) * (S_both.card : ℝ) ≤ 4 * (convDen α M : ℝ) := by
    have hnat := card_maxDigit_both_le hM hℓm hmM
    have hsub : S_both = Finset.univ.filter fun b : AdmTuple α M ↦
        (b.1 ℓ = cfPartQuotNat α (ℓ + 1) ∨ b.1 (ℓ + 1) = cfPartQuotNat α (ℓ + 2)) ∧
        (b.1 m = cfPartQuotNat α (m + 1) ∨
          (m + 1 < M ∧ b.1 (m + 1) = cfPartQuotNat α (m + 2))) := by
      ext b; simp [S_both, badℓ, badm, a]
    rw [hsub]
    exact_mod_cast hnat
  calc |∑ b ∈ S_both, U_ℓ (b.1 ℓ) * U_m (b.1 m)|
      ≤ ∑ b ∈ S_both, |U_ℓ (b.1 ℓ) * U_m (b.1 m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ S_both, B_ℓ * (a ℓ : ℝ) * (B_m * (a m : ℝ)) := Finset.sum_le_sum hterm_bd
    _ = B_ℓ * B_m * ((a ℓ : ℝ) * (a m : ℝ) * (S_both.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ B_ℓ * B_m * (4 * (convDen α M : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard_R (mul_nonneg hB_ℓ hB_m)
    _ = 4 * B_ℓ * B_m * (convDen α M : ℝ) := by ring

/-- **Zero-mean Ostrowski-digit `L²` inequality**: for `(M : ℕ∞) ≤ cfLength α` and zero-mean
digit functions `U ℓ` with `|U ℓ u| ≤ B ℓ * a_{ℓ+1}` (`u ≤ a_{ℓ+1}`),
`∑ N' < q_M, (∑ ℓ < M, U ℓ (b_ℓ(N')))^2 ≤`
`q_M * (∑ ℓ < M, (B ℓ * a_{ℓ+1})^2 + 4 * (∑ ℓ < M, B ℓ)^2)`. -/
theorem sum_sq_sum_ostrowski_zeroMean_le {α : ℝ} {M : ℕ} (hM : (M : ℕ∞) ≤ cfLength α)
    {U : ℕ → ℕ → ℝ} {B : ℕ → ℝ} (hB_nn : ∀ ℓ < M, 0 ≤ B ℓ)
    (hU_sum : ∀ ℓ < M, ∑ u ∈ Finset.range (cfPartQuotNat α (ℓ + 1)), U ℓ u = 0)
    (hU_bd : ∀ ℓ < M, ∀ u ≤ cfPartQuotNat α (ℓ + 1),
      |U ℓ u| ≤ B ℓ * (cfPartQuotNat α (ℓ + 1) : ℝ)) :
    ∑ N' ∈ Finset.range (convDen α M),
        (∑ ℓ ∈ Finset.range M, U ℓ (ostrowskiDigit α N' ℓ)) ^ 2 ≤
      (convDen α M : ℝ) *
        ((∑ ℓ ∈ Finset.range M, (B ℓ * (cfPartQuotNat α (ℓ + 1) : ℝ)) ^ 2) +
          4 * (∑ ℓ ∈ Finset.range M, B ℓ) ^ 2) := by
  have hsq_exp : ∀ N' : ℕ,
      (∑ ℓ ∈ Finset.range M, U ℓ (ostrowskiDigit α N' ℓ)) ^ 2 =
      ∑ ℓ ∈ Finset.range M, ∑ m ∈ Finset.range M,
        U ℓ (ostrowskiDigit α N' ℓ) * U m (ostrowskiDigit α N' m) := fun N' ↦ by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq_exp]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.range (convDen α M))]
  have hpair_bd : ∀ ℓ ∈ Finset.range M, ∀ m ∈ Finset.range M,
      ∑ N' ∈ Finset.range (convDen α M),
        U ℓ (ostrowskiDigit α N' ℓ) * U m (ostrowskiDigit α N' m) ≤
      (if ℓ = m then (convDen α M : ℝ) * (B ℓ * (cfPartQuotNat α (ℓ + 1) : ℝ)) ^ 2 else 0) +
        4 * (convDen α M : ℝ) * (B ℓ * B m) := fun ℓ hℓ m hm ↦ by
    have hℓM : ℓ < M := Finset.mem_range.mp hℓ
    have hmM : m < M := Finset.mem_range.mp hm
    rcases lt_trichotomy ℓ m with hlt | rfl | hgt
    · have hne : ℓ ≠ m := hlt.ne
      have habs := abs_sum_ostrowski_zeroMean_mul_le hM hlt hmM (hB_nn ℓ hℓM) (hB_nn m hmM)
        (hU_sum ℓ hℓM) (hU_sum m hmM) (hU_bd ℓ hℓM) (hU_bd m hmM)
      simp only [hne, ↓reduceIte, zero_add]
      exact (le_abs_self _).trans (habs.trans_eq (by ring))
    · simp only [↓reduceIte]
      have hterm_le : ∀ N' ∈ Finset.range (convDen α M),
          U ℓ (ostrowskiDigit α N' ℓ) * U ℓ (ostrowskiDigit α N' ℓ) ≤
            (B ℓ * (cfPartQuotNat α (ℓ + 1) : ℝ)) ^ 2 := fun N' hN' ↦ by
        have hN'_lt : N' < convDen α M := Finset.mem_range.mp hN'
        have hadm := isOstrowskiAdmissible_ostrowskiDigit hM hN'_lt
        have hbd := hU_bd ℓ hℓM (ostrowskiDigit α N' ℓ) (hadm.2.1 ℓ hℓM)
        rw [← sq]
        calc U ℓ (ostrowskiDigit α N' ℓ) ^ 2
            = |U ℓ (ostrowskiDigit α N' ℓ)| ^ 2 := (sq_abs _).symm
          _ ≤ (B ℓ * (cfPartQuotNat α (ℓ + 1) : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hbd 2
      have hsum_le : ∑ N' ∈ Finset.range (convDen α M),
          U ℓ (ostrowskiDigit α N' ℓ) * U ℓ (ostrowskiDigit α N' ℓ) ≤
          (convDen α M : ℝ) * (B ℓ * (cfPartQuotNat α (ℓ + 1) : ℝ)) ^ 2 :=
        (Finset.sum_le_sum hterm_le).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hnn : 0 ≤ 4 * (convDen α M : ℝ) * (B ℓ * B ℓ) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (mul_nonneg (hB_nn ℓ hℓM) (hB_nn ℓ hℓM))
      linarith
    · have hne : ℓ ≠ m := hgt.ne'
      have habs := abs_sum_ostrowski_zeroMean_mul_le hM hgt hℓM (hB_nn m hmM) (hB_nn ℓ hℓM)
        (hU_sum m hmM) (hU_sum ℓ hℓM) (hU_bd m hmM) (hU_bd ℓ hℓM)
      simp only [hne, ↓reduceIte, zero_add]
      have hcomm : ∑ N' ∈ Finset.range (convDen α M),
            U ℓ (ostrowskiDigit α N' ℓ) * U m (ostrowskiDigit α N' m) =
          ∑ N' ∈ Finset.range (convDen α M),
            U m (ostrowskiDigit α N' m) * U ℓ (ostrowskiDigit α N' ℓ) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]
      exact (le_abs_self _).trans (habs.trans_eq (by ring))
  have hsum_pair := Finset.sum_le_sum fun ℓ (hℓ : ℓ ∈ Finset.range M) ↦
    Finset.sum_le_sum fun m (hm : m ∈ Finset.range M) ↦ hpair_bd ℓ hℓ m hm
  simp only [Finset.sum_add_distrib] at hsum_pair
  have hdiag : ∑ ℓ ∈ Finset.range M, ∑ m ∈ Finset.range M,
        (if ℓ = m then (convDen α M : ℝ) * (B ℓ * (cfPartQuotNat α (ℓ + 1) : ℝ)) ^ 2 else 0) =
      (convDen α M : ℝ) * ∑ ℓ ∈ Finset.range M, (B ℓ * (cfPartQuotNat α (ℓ + 1) : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [Finset.sum_ite_eq]; simp [hℓ]
  have hoff : ∑ ℓ ∈ Finset.range M, ∑ m ∈ Finset.range M,
        4 * (convDen α M : ℝ) * (B ℓ * B m) =
      (convDen α M : ℝ) * (4 * (∑ ℓ ∈ Finset.range M, B ℓ) ^ 2) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  linarith [hsum_pair, hdiag, hoff]

end OstrowskiOrthogonality

end Papers.arxiv_2303_15992
