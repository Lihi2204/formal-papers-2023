module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429, https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.DegreeThreeZero
public import Papers.arxiv_2302_04429.DegreeThreeTwo

/-!
# Explicit Degree-Three Siegel Series: Theorem 6.3 at $d = 1$ (Split & Shared Evaluations)

This module decomposes `explicitSiegelSeriesChi` at $n = 3$, $d = 1$ into its 10 surviving
partition contributions (`explicitSiegelSeriesChi_three_one_split`), defines the $d = 1$ geometric
sum helpers (`s0`, `s01`, `s01'`, `sTri1`), and evaluates the length-2 and shared length-3 blocks
(`d1_len2_*`, `d1_len3_a_0_hi`, `d1_len3_a_b_bulk`, `d1_len3_top_sum_mul`) in Masahiro Watanabe,
*On the calculation of the ramified Siegel series* (`arXiv:2302.04429`), under standard Lean
axioms. The even and odd parity cases ($e_1 + e_2$ even and odd) of Theorem 6.3 at $n = 3$, $d = 1$
are proved in `Papers.arxiv_2302_04429.DegreeThreeOneEven` and
`Papers.arxiv_2302_04429.DegreeThreeOneOdd`, respectively.

## Main declarations

- `Papers.arxiv_2302_04429.d1Len2Sum`, `Papers.arxiv_2302_04429.d1Len3Sum`,
  `Papers.arxiv_2302_04429.explicitSiegelSeriesChi_three_one_split`: decomposition of
  `explicitSiegelSeriesChi` at $n = 3$, $d = 1$ into 6 length-2 and 4 length-3 partition sums.
- `Papers.arxiv_2302_04429.d1_len2_swap01`, `Papers.arxiv_2302_04429.d1_len2_swap02`,
  `Papers.arxiv_2302_04429.d1_len2_swap12`, `Papers.arxiv_2302_04429.d1_len2_id01`,
  `Papers.arxiv_2302_04429.d1_len2_id02`, `Papers.arxiv_2302_04429.d1_len2_id12`: closed
  evaluations of the six length-2 partition sums.
- `Papers.arxiv_2302_04429.s0`, `Papers.arxiv_2302_04429.s01`,
  `Papers.arxiv_2302_04429.s01'`, `Papers.arxiv_2302_04429.sTri1`,
  `Papers.arxiv_2302_04429.d1_len3_a_0_hi`, `Papers.arxiv_2302_04429.d1_len3_a_b_bulk`,
  `Papers.arxiv_2302_04429.d1_len3_top_sum_mul`: parity-filtered geometric sums and shared
  length-3 block evaluations.

## Source correspondence

- `main.tex` lines 1510–1530 (Theorem 6.3, $d = 1$; decomposition
  and shared partition evaluations).
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

section AlgebraAndGeometricHelpers

private lemma zpow_even_sub {x : ℂ} (hx : x ^ 2 = 1) {a b : ℤ} (h : Even (a - b)) :
    x ^ a = x ^ b := by
  rw [show a = b + (a - b) by omega, zpow_add₀ (ne_zero_of_sq_eq_one hx),
    zpow_even_eq_one hx h, mul_one]

private lemma zpow_odd_sub {x : ℂ} (hx : x ^ 2 = 1) {a b : ℤ} (h : Odd (a - b)) :
    x ^ a = x * x ^ b := by
  rw [show a = b + (a - b) by omega, zpow_add₀ (ne_zero_of_sq_eq_one hx),
    zpow_odd_eq_self hx h, mul_comm]

private lemma mul_neg1_sum_Icc {r : ℂ} (hr0 : r ≠ 0) {a b : ℤ} (hab : a ≤ b + 1) :
    (1 - r ^ (-1 : ℤ)) * ∑ k ∈ Finset.Icc a b, r ^ k = r ^ b - r ^ (a - 1) := by
  have hm : r ^ (-1 : ℤ) * r = 1 := by rw [zpow_neg_one, inv_mul_cancel₀ hr0]
  rw [show (1 : ℂ) - r ^ (-1 : ℤ) = -(r ^ (-1 : ℤ)) * (1 - r) by linear_combination -hm,
    mul_assoc, mul_zpow_sum_Icc hr0 hab, mul_sub, neg_mul, neg_mul, zpow_neg_one,
    show r⁻¹ * r ^ (b + 1) = r ^ b by rw [zpow_add_one₀ hr0]; field_simp [hr0],
    show r⁻¹ * r ^ a = r ^ (a - 1) by rw [sub_eq_add_neg, zpow_add₀ hr0, zpow_neg_one, mul_comm]]
  ring

private lemma mul_neg2_sum_Icc_filter_dvd {r : ℂ} (hr0 : r ≠ 0) (a b p : ℤ) (hab : a ≤ b) :
    (1 - r ^ (-2 : ℤ)) * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ (2 : ℤ) ∣ (k - p)), r ^ k =
      r ^ (if (2 : ℤ) ∣ (b - p) then b else b - 1) -
        r ^ ((if (2 : ℤ) ∣ (a - p) then a else a + 1) - 2) := by
  have hm : r ^ (-2 : ℤ) * r ^ 2 = 1 := by rw [← zpow_natCast r 2, ← zpow_add₀ hr0]; norm_num
  rw [show (1 : ℂ) - r ^ (-2 : ℤ) = -(r ^ (-2 : ℤ)) * (1 - r ^ 2) by linear_combination -hm,
    mul_assoc, mul_zpow_sum_Icc_filter_dvd hr0 a b p, ite_eq_left_iff.mpr fun hn ↦ absurd hab hn]
  dsimp only
  rw [mul_sub, neg_mul, neg_mul, ← zpow_add₀ hr0, ← zpow_add₀ hr0,
    show -2 + ((if (2 : ℤ) ∣ (b - p) then b else b - 1) + 2) =
      if (2 : ℤ) ∣ (b - p) then b else b - 1 by ring,
    show -2 + (if (2 : ℤ) ∣ (a - p) then a else a + 1) =
      (if (2 : ℤ) ∣ (a - p) then a else a + 1) - 2 by ring]
  ring

private lemma mul_neg2_sum_Icc_filter_not_dvd {r : ℂ} (hr0 : r ≠ 0) (a b p : ℤ) (hab : a ≤ b) :
    (1 - r ^ (-2 : ℤ)) * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r ^ k =
      r ^ (if ¬ (2 : ℤ) ∣ (b - p) then b else b - 1) -
        r ^ ((if ¬ (2 : ℤ) ∣ (a - p) then a else a + 1) - 2) := by
  have heq : ∀ k : ℤ, (¬ (2 : ℤ) ∣ (k - p)) ↔ (2 : ℤ) ∣ (k - (p + 1)) := fun k ↦ by omega
  simp_rw [heq]; exact mul_neg2_sum_Icc_filter_dvd hr0 a b (p + 1) hab

private lemma mul_neg2_sum_Icc_tri_not_dvd {r₀ r₁ : ℂ} (hr₀0 : r₀ ≠ 0) (hr₁0 : r₁ ≠ 0)
    {a b b' : ℤ} (hbb' : b ≤ b') (p : ℤ) :
    (1 - r₁ ^ (-2 : ℤ)) *
      ∑ l₀ ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)),
        r₀ ^ l₀ *
          ∑ l₁ ∈ (Finset.Icc (l₀ + 1) b').filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r₁ ^ l₁ =
      let hi₁ := if ¬ (2 : ℤ) ∣ (b' - p) then b' else b' - 1
      let S₀₁ := ∑ l₀ ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), (r₀ * r₁) ^ l₀
      let S₀ := ∑ l₀ ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - p)), r₀ ^ l₀
      r₁ ^ hi₁ * S₀ - S₀₁ := by
  dsimp only
  have hm : r₁ ^ (-2 : ℤ) * r₁ ^ 2 = 1 := by
    rw [← zpow_natCast r₁ 2, ← zpow_add₀ hr₁0]; norm_num
  rw [show (1 : ℂ) - r₁ ^ (-2 : ℤ) = -(r₁ ^ (-2 : ℤ)) * (1 - r₁ ^ 2) by linear_combination -hm,
    mul_assoc, mul_zpow_sum_Icc_tri_not_dvd hr₀0 hr₁0 hbb' p]
  dsimp only
  rw [mul_sub, neg_mul, neg_mul, ← mul_assoc, ← mul_assoc, hm, one_mul,
    show r₁ ^ (-2 : ℤ) * r₁ ^ ((if ¬ (2 : ℤ) ∣ (b' - p) then b' else b' - 1) + 2) =
      r₁ ^ (if ¬ (2 : ℤ) ∣ (b' - p) then b' else b' - 1) by
      rw [← zpow_add₀ hr₁0]; congr 1; ring]
  ring

private lemma cpow_XH {q X H : ℂ} (hq0 : q ≠ 0) (s : ℂ) (hX : X = q ^ (-s))
    (hH : H = q ^ (1 / 2 : ℂ)) (a b : ℤ) {c : ℂ} (hc : c = (a : ℂ) * s + (b : ℂ) / 2) :
    q ^ c = X ^ (-a) * H ^ b := by rw [hc, hX, hH, cpow_linear_eq_neg_mul_half hq0]

/-- Dictionary converting powers of $q$ into powers of $X = q^{-s}$ and $H = q^{1/2}$. -/
theorem d1_q_to_XH {q X H : ℂ} (hq0 : q ≠ 0) (s : ℂ) (hX : X = q ^ (-s))
    (hH : H = q ^ (1 / 2 : ℂ)) :
    (X ≠ 0 ∧ H ≠ 0 ∧ H ^ (2 : ℤ) = q ∧ q = H ^ (2 : ℤ) ∧ q⁻¹ = H ^ (-2 : ℤ) ∧
      q ^ (-1 : ℤ) = H ^ (-2 : ℤ) ∧ q ^ (-2 : ℤ) = H ^ (-4 : ℤ) ∧
      q ^ (-3 : ℤ) = H ^ (-6 : ℤ)) ∧
    (q ^ (-2 * s - 1) = X ^ (2 : ℤ) * H ^ (-2 : ℤ) ∧ q ^ (-2 * s) = X ^ (2 : ℤ) ∧
      q ^ (-2 * s + 1) = X ^ (2 : ℤ) * H ^ (2 : ℤ) ∧
      q ^ (-2 * s - 2) = X ^ (2 : ℤ) * H ^ (-4 : ℤ)) ∧
    (q ^ (2 * s - 1) = X ^ (-2 : ℤ) * H ^ (-2 : ℤ) ∧ q ^ (2 * s) = X ^ (-2 : ℤ) ∧
      q ^ (s - 1 / 2) = X ^ (-1 : ℤ) * H ^ (-1 : ℤ) ∧
      q ^ (s + 1 / 2) = X ^ (-1 : ℤ) * H ^ (1 : ℤ)) := by
  have hH2 : H ^ (2 : ℤ) = q := by rw [hH]; exact cpow_half_sq_zpow q
  have hqi : q⁻¹ = H ^ (-2 : ℤ) := by rw [zpow_neg, hH2]
  have hE (a b : ℤ) {c : ℂ} (hc : c = (a : ℂ) * s + (b : ℂ) / 2 := by push_cast; ring) :=
    cpow_XH hq0 s hX hH a b hc
  refine ⟨⟨by rw [hX]; exact Complex.cpow_ne_zero_iff.mpr (Or.inl hq0),
      by rw [hH]; exact cpow_half_ne_zero hq0, hH2, hH2.symm, hqi,
      by rw [zpow_neg_one, hqi], by rw [← hH2, ← zpow_mul]; rfl,
      by rw [← hH2, ← zpow_mul]; rfl⟩,
    ⟨by simpa using hE (-2) (-2), by simpa using hE (-2) 0,
      by simpa using hE (-2) 2, by simpa using hE (-2) (-4)⟩,
    ⟨by simpa using hE 2 (-2), by simpa using hE 2 0,
      by simpa using hE 1 (-1), by simpa using hE 1 1⟩⟩

end AlgebraAndGeometricHelpers

section DegreeThreeOneSplit

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Length-2 partition block sum appearing in the $d = 1$ decomposition of
`explicitSiegelSeriesChi` at $n = 3$. -/
noncomputable def d1Len2Sum (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3)) (A : Finset (Fin 3)) : ℂ :=
  ∑ lam ∈ Finset.Icc (-blockLowerBound σ A e) (-1),
    (Nat.card 𝓀[F] : ℂ) ^ ((lam : ℂ) * (2 * s - 1) + (rhoTildeTwo σ A e lam : ℂ) / 2) *
    ∏ x ∈ A.filter (fun x ↦ σ x = x), xiChi h2u ϖ α e x lam

/-- Defining formula for `d1Len2Sum`. -/
theorem d1Len2Sum_def (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3)) (A : Finset (Fin 3)) :
    d1Len2Sum h2u ϖ α e s σ A =
      ∑ lam ∈ Finset.Icc (-blockLowerBound σ A e) (-1),
        (Nat.card 𝓀[F] : ℂ) ^ ((lam : ℂ) * (2 * s - 1) + (rhoTildeTwo σ A e lam : ℂ) / 2) *
        ∏ x ∈ A.filter (fun x ↦ σ x = x), xiChi h2u ϖ α e x lam := by rfl

/-- Length-3 partition block sum appearing in the $d = 1$ decomposition of
`explicitSiegelSeriesChi` at $n = 3$. -/
noncomputable def d1Len3Sum (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (a b : Fin 3) : ℂ :=
  ∑ l₀ ∈ Finset.Icc (-e a - 1) (-e 0 - 2),
    ∑ l₁ ∈ Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 1),
      chiNegOne h2u ϖ ^ (l₁ - l₀) * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ (-l₀ - l₁) *
        ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^
          (-2 * l₀ + rhoTildeTwo 1 {a} e l₀ + rhoTildeTwo 1 {b} e l₁) *
        xiChi h2u ϖ α e a l₀ * xiChi h2u ϖ α e b l₁

/-- Defining formula for `d1Len3Sum`. -/
theorem d1Len3Sum_def (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (a b : Fin 3) :
    d1Len3Sum h2u ϖ α e s a b =
      ∑ l₀ ∈ Finset.Icc (-e a - 1) (-e 0 - 2),
        ∑ l₁ ∈ Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 1),
          chiNegOne h2u ϖ ^ (l₁ - l₀) * ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ (-l₀ - l₁) *
            ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^
              (-2 * l₀ + rhoTildeTwo 1 {a} e l₀ + rhoTildeTwo 1 {b} e l₁) *
            xiChi h2u ϖ α e a l₀ * xiChi h2u ϖ α e b l₁ := by rfl

private lemma d1_k_sum_len2 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (σ : Equiv.Perm (Fin 3)) (A B : Finset (Fin 3))
    (hA : A.card = 2) (hB : B.card = 1) (hbf : blockFixedCount σ B = 1) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (∑ k ∈ (Finset.range ([A, B].length + 1)).filter (fun k ↦ tailCount [A, B] k = 1),
      q ^ (-((partitionInversion [A, B] + sigmaCrossing σ [A, B] : ℕ) : ℤ)) *
      (((1 - q⁻¹) ^ (∑ l ∈ Finset.Ico k [A, B].length, blockFixedCount σ ([A, B].getD l ∅)) *
          q ^ tailTriangular [A, B] k) /
        ∏ l ∈ Finset.Ico k [A, B].length, (q ^ tailTriangular [A, B] l - 1)) *
      ∑ ν ∈ nuIndexSet σ [A, B] k e, ∏ l : Fin k,
        let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
        chiNegOne h2u ϖ ^ (ν l * ((tailCount [A, B] l.val : ℤ) -
            (tailCount [A, B] k : ℤ))) *
        q ^ ((ν l : ℂ) * (((s + 2) * (tailCount [A, B] l.val : ℂ) -
            (tailTriangular [A, B] l.val : ℂ)) -
            ((s + 2) * (tailCount [A, B] k : ℂ) - (tailTriangular [A, B] k : ℂ))) +
          (rhoTildeTwo σ ([A, B].getD l.val ∅) e lam : ℂ) / 2) *
        ∏ x ∈ ([A, B].getD l.val ∅).filter (fun x ↦ σ x = x),
          xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e x lam) =
    q ^ (-((partitionInversion [A, B] + sigmaCrossing σ [A, B] : ℕ) : ℤ)) *
      d1Len2Sum h2u ϖ α e s σ A := by
  dsimp only
  have hq : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (Nat.card 𝓀[F] : ℂ) - 1 ≠ 0 := by
    simpa using pow_sub_one_ne_zero_of_one_lt hq (by decide : 0 < 1)
  have htc := tailCount_three_2_1 hA hB; have htt := tailTriangular_three_2_1 hA hB
  have hfilt : (Finset.range ([A, B].length + 1)).filter
      (fun k ↦ tailCount [A, B] k = 1) = {1} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      List.length_cons, List.length_nil]
    exact ⟨fun ⟨_, _⟩ ↦ by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> omega,
      by rintro rfl; exact ⟨by omega, htc.2.1⟩⟩
  have htail : ((1 - (Nat.card 𝓀[F] : ℂ)⁻¹) ^ (∑ l ∈ Finset.Ico 1 [A, B].length,
        blockFixedCount σ ([A, B].getD l ∅)) * (Nat.card 𝓀[F] : ℂ) ^ tailTriangular [A, B] 1) /
      ∏ l ∈ Finset.Ico 1 [A, B].length,
        ((Nat.card 𝓀[F] : ℂ) ^ tailTriangular [A, B] l - 1) = 1 := by
    rw [show [A, B].length = 2 by rfl, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
      Finset.prod_singleton, List.getD_cons_succ, List.getD_cons_zero, hbf, htt.2, pow_one, pow_one]
    field_simp [hq0, hq1]
  have hf1 : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {(0 : Fin 1)} := by
    ext m; simp [Subsingleton.elim m 0]
  rw [hfilt, Finset.sum_singleton, htail, mul_one]; congr 1
  rw [sum_nuIndexSet_one_blk, List.getD_cons_zero, d1Len2Sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hchi2 : chiNegOne h2u ϖ ^ (lam * ((3 : ℤ) - 1)) = 1 :=
    zpow_even_eq_one (chiNegOne_sq h2u ϖ) ⟨lam, by ring⟩
  simp only [Fin.prod_univ_one, Fin.val_zero, List.getD_cons_zero, hf1, Finset.sum_singleton,
    htc.1, htc.2.1, htt.1, htt.2, Nat.cast_ofNat, Nat.cast_one]
  rw [hchi2, one_mul]; congr 1; · congr 2; ring
  · simp [xiChi_def]

private lemma d1_k_sum_len3 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (_he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ)
    (a b c : Fin 3) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let L : List (Finset (Fin 3)) := [{a}, {b}, {c}]
    (∑ k ∈ (Finset.range (L.length + 1)).filter (fun k ↦ tailCount L k = 1),
      q ^ (-((partitionInversion L + sigmaCrossing (1 : Equiv.Perm (Fin 3)) L : ℕ) : ℤ)) *
      (((1 - q⁻¹) ^ (∑ l ∈ Finset.Ico k L.length, blockFixedCount 1 (L.getD l ∅)) *
          q ^ tailTriangular L k) /
        ∏ l ∈ Finset.Ico k L.length, (q ^ tailTriangular L l - 1)) *
      ∑ ν ∈ nuIndexSet 1 L k e, ∏ l : Fin k,
        let lam : ℤ := ∑ m ∈ Finset.univ.filter (· ≤ l), ν m
        chiNegOne h2u ϖ ^ (ν l * ((tailCount L l.val : ℤ) - (tailCount L k : ℤ))) *
        q ^ ((ν l : ℂ) * (((s + 2) * (tailCount L l.val : ℂ) - (tailTriangular L l.val : ℂ)) -
            ((s + 2) * (tailCount L k : ℂ) - (tailTriangular L k : ℂ))) +
          (rhoTildeTwo 1 (L.getD l.val ∅) e lam : ℂ) / 2) *
        ∏ x ∈ (L.getD l.val ∅).filter (fun x ↦ (1 : Equiv.Perm (Fin 3)) x = x),
          xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e x lam) =
    q ^ (-(partitionInversion [{a}, {b}, {c}] : ℤ)) * d1Len3Sum h2u ϖ α e s a b := by
  dsimp only
  have hq : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (Nat.card 𝓀[F] : ℂ) - 1 ≠ 0 := by
    simpa using pow_sub_one_ne_zero_of_one_lt hq (by decide : 0 < 1)
  have htc := tailCount_three_1_1_1 (Finset.card_singleton a) (Finset.card_singleton b)
    (Finset.card_singleton c)
  have htt := tailTriangular_three_1_1_1 (Finset.card_singleton a) (Finset.card_singleton b)
    (Finset.card_singleton c)
  have hfilt : (Finset.range (([{a}, {b}, {c}] : List (Finset (Fin 3))).length + 1)).filter
      (fun k ↦ tailCount [{a}, {b}, {c}] k = 1) = {2} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      List.length_cons, List.length_nil]
    exact ⟨fun ⟨_, _⟩ ↦ by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
      rfl | rfl | rfl | rfl <;> omega, by rintro rfl; exact ⟨by omega, htc.2.2.1⟩⟩
  have htail : ((1 - (Nat.card 𝓀[F] : ℂ)⁻¹) ^ (∑ l ∈ Finset.Ico 2
        ([{a}, {b}, {c}] : List (Finset (Fin 3))).length,
        blockFixedCount 1 (([{a}, {b}, {c}] : List (Finset (Fin 3))).getD l ∅)) *
      (Nat.card 𝓀[F] : ℂ) ^ tailTriangular [{a}, {b}, {c}] 2) /
      ∏ l ∈ Finset.Ico 2 ([{a}, {b}, {c}] : List (Finset (Fin 3))).length,
        ((Nat.card 𝓀[F] : ℂ) ^ tailTriangular [{a}, {b}, {c}] l - 1) = 1 := by
    rw [show ([{a}, {b}, {c}] : List (Finset (Fin 3))).length = 3 by rfl,
      show Finset.Ico 2 3 = {2} by decide, Finset.sum_singleton, Finset.prod_singleton,
      show ([{a}, {b}, {c}] : List (Finset (Fin 3))).getD 2 ∅ = {c} by rfl,
      show blockFixedCount (1 : Equiv.Perm (Fin 3)) {c} = 1 by simp [blockFixedCount_def],
      htt.2.2, pow_one, pow_one]
    field_simp [hq0, hq1]
  have hf0 : (Finset.univ.filter (· ≤ (0 : Fin 2))) = {(0 : Fin 2)} := by decide
  have hf1 : (Finset.univ.filter (· ≤ (1 : Fin 2))) = {0, 1} := by decide
  have hfix (x : Fin 3) :
      ({x} : Finset (Fin 3)).filter (fun y ↦ (1 : Equiv.Perm (Fin 3)) y = y) = {x} := by ext y; simp
  rw [hfilt, Finset.sum_singleton, sigmaCrossing_three_id_zero, add_zero, htail, mul_one]; congr 1
  rw [sum_nuIndexSet_three_len2, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
    blockLowerBound_three_single 1 a rfl e, blockLowerBound_three_single 1 b rfl e, d1Len3Sum]
  have hget1 : ([{a}, {b}, {c}] : List (Finset (Fin 3))).getD 1 ∅ = {b} := rfl
  have hzero (l₀ l₁ : ℤ) (hl₁ : -e 0 ≤ l₁) :
      ∏ l : Fin 2, (chiNegOne h2u ϖ ^ (![l₀, l₁ - l₀] l * ((tailCount [{a}, {b}, {c}] l.val : ℤ) -
          (tailCount [{a}, {b}, {c}] 2 : ℤ))) *
        (Nat.card 𝓀[F] : ℂ) ^ ((![l₀, l₁ - l₀] l : ℂ) * (((s + 2) *
          (tailCount [{a}, {b}, {c}] l.val : ℂ) - (tailTriangular [{a}, {b}, {c}] l.val : ℂ)) -
          ((s + 2) * (tailCount [{a}, {b}, {c}] 2 : ℂ) - (tailTriangular [{a}, {b}, {c}] 2 : ℂ))) +
          (rhoTildeTwo 1 (([{a}, {b}, {c}] : List (Finset (Fin 3))).getD l.val ∅) e
            (∑ m ∈ Finset.univ.filter (· ≤ l), ![l₀, l₁ - l₀] m) : ℂ) / 2) *
        ∏ x ∈ (([{a}, {b}, {c}] : List (Finset (Fin 3))).getD l.val ∅).filter
            (fun x ↦ (1 : Equiv.Perm (Fin 3)) x = x),
          xiFactorChi (Nat.card 𝓀[F]) (chiUnit h2u ϖ) (chiNegOne h2u ϖ) α e x
            (∑ m ∈ Finset.univ.filter (· ≤ l), ![l₀, l₁ - l₀] m)) = 0 := by
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, hget1, hfix b, hf1,
      Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.prod_singleton, show l₀ + (l₁ - l₀) = l₁ by omega, ← xiChi_def,
      xiChi_eq_zero_of_le h2u ϖ α he01 he12 hl₁ b, mul_zero]
  rw [← Finset.sum_subset (s₁ := Finset.Icc (-e a - 1) (-e 0 - 2))
      (fun x hx ↦ by have := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun l₀ hl₀ hnm ↦ Finset.sum_eq_zero fun l₁ hl₁ ↦ hzero l₀ l₁ (by
        have := Finset.mem_Icc.mp hl₀; have := Finset.mem_Icc.mp hl₁
        simp only [Finset.mem_Icc, not_and, not_le] at hnm; omega))]
  refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
  rw [← Finset.sum_subset (s₁ := Finset.Icc (max (-(e b + 1)) (l₀ + 1)) (-e 0 - 1))
      (fun x hx ↦ by have := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩)
      (fun l₁ hl₁ hnm ↦ hzero l₀ l₁ (by
        have := Finset.mem_Icc.mp hl₁; simp only [Finset.mem_Icc, not_and, not_le] at hnm; omega)),
    show max (-(e b + 1)) (l₀ + 1) = max (-e b - 1) (l₀ + 1) by ring_nf]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  have hchi2 : chiNegOne h2u ϖ ^ (l₀ * ((3 : ℤ) - 1)) = 1 :=
    zpow_even_eq_one (chiNegOne_sq h2u ϖ) ⟨l₀, by ring⟩
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, List.getD_cons_zero,
    List.getD_cons_succ, hf0, hf1, Finset.sum_singleton,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero, Matrix.cons_val_one,
    htc.1, htc.2.1, htc.2.2.1, htt.1, htt.2.1, htt.2.2, Nat.cast_ofNat, Nat.cast_one, mul_one,
    hfix a, hfix b, Finset.prod_singleton, show l₀ + (l₁ - l₀) = l₁ by omega, ← xiChi_def]
  rw [hchi2, one_mul, show (l₁ - l₀) * ((2 : ℤ) - 1) = l₁ - l₀ by ring]
  have hpow : (Nat.card 𝓀[F] : ℂ) ^ ((l₀ : ℂ) * (((s + 2) * 3 - 6) - (s + 2 - 1)) +
        (rhoTildeTwo 1 {a} e l₀ : ℂ) / 2) *
      (Nat.card 𝓀[F] : ℂ) ^ (((l₁ - l₀ : ℤ) : ℂ) * (((s + 2) * 2 - 3) - (s + 2 - 1)) +
        (rhoTildeTwo 1 {b} e l₁ : ℂ) / 2) =
      ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ^ (-l₀ - l₁) * ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^
        (-2 * l₀ + rhoTildeTwo 1 {a} e l₀ + rhoTildeTwo 1 {b} e l₁) := by
    rw [← Complex.cpow_add _ _ hq0,
      show (l₀ : ℂ) * (((s + 2) * 3 - 6) - (s + 2 - 1)) + (rhoTildeTwo 1 {a} e l₀ : ℂ) / 2 +
          (((l₁ - l₀ : ℤ) : ℂ) * (((s + 2) * 2 - 3) - (s + 2 - 1)) +
            (rhoTildeTwo 1 {b} e l₁ : ℂ) / 2) =
        ((l₀ + l₁ : ℤ) : ℂ) * s +
          ((-2 * l₀ + rhoTildeTwo 1 {a} e l₀ + rhoTildeTwo 1 {b} e l₁ : ℤ) : ℂ) / 2 by
        push_cast; ring, cpow_linear_eq_neg_mul_half hq0, show -(l₀ + l₁) = -l₀ - l₁ by ring]
  linear_combination (chiNegOne h2u ϖ ^ (l₁ - l₀) * xiChi h2u ϖ α e a l₀ *
    xiChi h2u ϖ α e b l₁) * hpow

private lemma d1_len3_zero_left (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (s : ℂ) (b : Fin 3) : d1Len3Sum h2u ϖ α e s 0 b = 0 := by
  rw [d1Len3Sum, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Decomposition of `explicitSiegelSeriesChi` at $n = 3$ and $d = 1$ (evaluated at $s + 2$)
into 6 length-2 and 4 length-3 partition sums. -/
theorem explicitSiegelSeriesChi_three_one_split (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (hc : addCharConductor hψ = 0)
    (ϖ : Fˣ) (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1) (α : Fin 3 → 𝒪[F]ˣ)
    (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    explicitSiegelSeriesChi h2u hψ ϖ 1 α e (s + 2) =
      chiNegOne h2u ϖ *
        (q ^ (-2 : ℤ) * d1Len2Sum h2u ϖ α e s 1 {0, 1} +
          q ^ (-1 : ℤ) * d1Len2Sum h2u ϖ α e s 1 {0, 2} +
          d1Len2Sum h2u ϖ α e s 1 {1, 2} +
          (1 - q⁻¹) * q ^ (-3 : ℤ) * d1Len2Sum h2u ϖ α e s (Equiv.swap 0 1) {0, 1} +
          (1 - q⁻¹) * q ^ (-2 : ℤ) * d1Len2Sum h2u ϖ α e s (Equiv.swap 0 2) {0, 2} +
          (1 - q⁻¹) * q ^ (-1 : ℤ) * d1Len2Sum h2u ϖ α e s (Equiv.swap 1 2) {1, 2} +
          q ^ (-2 : ℤ) * d1Len3Sum h2u ϖ α e s 1 0 +
          q ^ (-1 : ℤ) * d1Len3Sum h2u ϖ α e s 1 2 +
          q ^ (-1 : ℤ) * d1Len3Sum h2u ϖ α e s 2 0 +
          d1Len3Sum h2u ϖ α e s 2 1) := by
  dsimp only
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
  rw [explicitSiegelSeriesChi_def]; dsimp only
  rw [show (3 - 1 : ℕ) = 2 by rfl, weilConstant_sq_eq_chiNegOne h2u hψ hc hϖ,
    involutionSet_three, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [sigmaPartitions_three_id, sigmaPartitions_three_swap01, sigmaPartitions_three_swap02,
    sigmaPartitions_three_swap12, List.sum_toFinset _ (by decide),
    List.sum_toFinset _ (by decide), List.sum_toFinset _ (by decide),
    List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases twoCycleCount_three_vals with ⟨h2c_id, h2c_01, h2c_02, h2c_12⟩
  rcases partitionInversion_three_id_vals with
    ⟨_, _, _, _, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11, hi12⟩
  rcases sigmaCrossing_three_swap_vals with ⟨_, hs01, _, _, hs02, _, _, hs12, _⟩
  have h1_emp : (Finset.range ([({0, 1, 2} : Finset (Fin 3))].length + 1)).filter
      (fun k ↦ tailCount [({0, 1, 2} : Finset (Fin 3))] k = 1) = ∅ := by
    simp only [tailCount_def]; decide
  have h12_emp (A B : Finset (Fin 3)) (hA : A.card = 1) (hB : B.card = 2) :
      (Finset.range ([A, B].length + 1)).filter (fun k ↦ tailCount [A, B] k = 1) = ∅ := by
    have htc := tailCount_three_1_2 hA hB
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
      List.length_cons, List.length_nil]
    rintro ⟨hk, hv⟩; rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> omega
  have hbf_id (c : Fin 3) : blockFixedCount (1 : Equiv.Perm (Fin 3)) {c} = 1 := by
    simp [blockFixedCount_def]
  have hbf_sw (a b c : Fin 3) (hσc : Equiv.swap a b c = c) :
      blockFixedCount (Equiv.swap a b) {c} = 1 := by
    simp [blockFixedCount_def, Finset.filter_singleton, hσc]
  rw [h2c_id, h2c_01, h2c_02, h2c_12, h1_emp,
    h12_emp {0} {1, 2} (by decide) (by decide), h12_emp {1} {0, 2} (by decide) (by decide),
    h12_emp {2} {0, 1} (by decide) (by decide),
    d1_k_sum_len2 h2u ϖ α e s 1 {0, 1} {2} (by decide) (by decide) (hbf_id 2),
    d1_k_sum_len2 h2u ϖ α e s 1 {0, 2} {1} (by decide) (by decide) (hbf_id 1),
    d1_k_sum_len2 h2u ϖ α e s 1 {1, 2} {0} (by decide) (by decide) (hbf_id 0),
    d1_k_sum_len3 h2u ϖ α he0 he01 he12 s 0 1 2, d1_k_sum_len3 h2u ϖ α he0 he01 he12 s 0 2 1,
    d1_k_sum_len3 h2u ϖ α he0 he01 he12 s 1 0 2, d1_k_sum_len3 h2u ϖ α he0 he01 he12 s 1 2 0,
    d1_k_sum_len3 h2u ϖ α he0 he01 he12 s 2 0 1, d1_k_sum_len3 h2u ϖ α he0 he01 he12 s 2 1 0,
    d1_k_sum_len2 h2u ϖ α e s (Equiv.swap 0 1) {0, 1} {2} (by decide) (by decide)
      (hbf_sw 0 1 2 (by decide)),
    d1_k_sum_len2 h2u ϖ α e s (Equiv.swap 0 2) {0, 2} {1} (by decide) (by decide)
      (hbf_sw 0 2 1 (by decide)),
    d1_k_sum_len2 h2u ϖ α e s (Equiv.swap 1 2) {1, 2} {0} (by decide) (by decide)
      (hbf_sw 1 2 0 (by decide)),
    d1_len3_zero_left, d1_len3_zero_left]
  simp only [Finset.sum_empty, sigmaCrossing_three_zero_vals.1, hi4, hi5, hi6, hi9, hi10, hi11,
    hi12, hs01, hs02, hs12, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, neg_zero, zpow_zero,
    one_mul, mul_zero, add_zero, zero_add, Nat.cast_ofNat]
  have hqm11 : (Nat.card 𝓀[F] : ℂ) ^ (-1 : ℤ) * ((Nat.card 𝓀[F] : ℂ) ^ (-1 : ℤ) *
      d1Len2Sum h2u ϖ α e s (Equiv.swap 0 2) {0, 2}) =
      (Nat.card 𝓀[F] : ℂ) ^ (-2 : ℤ) * d1Len2Sum h2u ϖ α e s (Equiv.swap 0 2) {0, 2} := by
    rw [← mul_assoc, ← zpow_add₀ hq0]; rfl
  have hqm12 : (Nat.card 𝓀[F] : ℂ) ^ (-1 : ℤ) * ((Nat.card 𝓀[F] : ℂ) ^ (-2 : ℤ) *
      d1Len2Sum h2u ϖ α e s (Equiv.swap 0 1) {0, 1}) =
      (Nat.card 𝓀[F] : ℂ) ^ (-3 : ℤ) * d1Len2Sum h2u ϖ α e s (Equiv.swap 0 1) {0, 1} := by
    rw [← mul_assoc, ← zpow_add₀ hq0]; rfl
  simp only [mul_assoc, hqm11, hqm12]; ring

end DegreeThreeOneSplit

section DegreeThreeOneEval

private noncomputable abbrev qC (F : Type*) [Field F] [ValuativeRel F] : ℂ :=
  (Nat.card 𝓀[F] : ℂ)

private noncomputable abbrev Hq (F : Type*) [Field F] [ValuativeRel F] : ℂ :=
  (qC F) ^ (1 / 2 : ℂ)

private noncomputable abbrev Xq (F : Type*) [Field F] [ValuativeRel F] (s : ℂ) : ℂ :=
  (qC F) ^ (-s)

private lemma natCard_ne_zero {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : (Nat.card 𝓀[F] : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'

private lemma Icc_union_split {a b c : ℤ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega

private lemma Icc_disjoint_split (a b c : ℤ) :
    Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Finset.mem_Icc] at h1 h2; omega

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma d1_term_cpow (lam rho : ℤ) (s : ℂ) :
    qC F ^ ((lam : ℂ) * (2 * s - 1) + (rho : ℂ) / 2) =
      Xq F s ^ (-2 * lam) * Hq F ^ (rho - 2 * lam) := by
  have hexp : (lam : ℂ) * (2 * s - 1) + (rho : ℂ) / 2 =
      ((2 * lam : ℤ) : ℂ) * s + ((rho - 2 * lam : ℤ) : ℂ) / 2 := by
    push_cast; ring
  rw [hexp, cpow_linear_eq_neg_mul_half natCard_ne_zero]; congr 2; ring

private lemma d1_len2_swap_term_eq (lam rho : ℤ) (s : ℂ) :
    qC F ^ ((lam : ℂ) * (2 * s - 1) + (rho : ℂ) / 2) =
      (Xq F s ^ (-2 : ℤ)) ^ lam * Hq F ^ (rho - 2 * lam) := by
  rw [d1_term_cpow, ← zpow_mul, show (-2 : ℤ) * lam = -2 * lam by ring]

private lemma d1_len2_swap_0j (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (s : ℂ) (σ : Equiv.Perm (Fin 3)) (A : Finset (Fin 3))
    (hbl : blockLowerBound σ A e = e 0) (hf : A.filter (fun x ↦ σ x = x) = ∅)
    (hrho : ∀ lam, -e 0 ≤ lam → rhoTildeTwo σ A e lam = 0) :
    d1Len2Sum h2u ϖ α e s σ A =
      ∑ lam ∈ Finset.Icc (-e 0) (-1), (Xq F s ^ (-2 : ℤ) * Hq F ^ (-2 : ℤ)) ^ lam := by
  rw [d1Len2Sum, hbl, hf]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  rw [hrho lam (Finset.mem_Icc.mp hlam).1, Finset.prod_empty, mul_one, d1_len2_swap_term_eq,
    show (0 : ℤ) - 2 * lam = (-2 : ℤ) * lam by ring, zpow_mul, ← mul_zpow]

/-- Evaluation of `d1Len2Sum` for `σ = swap 0 1`, `A = {0, 1}`. -/
theorem d1_len2_swap01 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    let X : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-s)
    let H : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)
    d1Len2Sum h2u ϖ α e s (Equiv.swap 0 1) {0, 1} =
      ∑ lam ∈ Finset.Icc (-e 0) (-1), (X ^ (-2 : ℤ) * H ^ (-2 : ℤ)) ^ lam :=
  d1_len2_swap_0j h2u ϖ α s _ _
    (blockLowerBound_three_pair_swap (by decide : (0 : Fin 3) < 1) e he01) (by decide)
    (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.1

/-- Evaluation of `d1Len2Sum` for `σ = swap 0 2`, `A = {0, 2}`. -/
theorem d1_len2_swap02 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    let X : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-s)
    let H : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)
    d1Len2Sum h2u ϖ α e s (Equiv.swap 0 2) {0, 2} =
      ∑ lam ∈ Finset.Icc (-e 0) (-1), (X ^ (-2 : ℤ) * H ^ (-2 : ℤ)) ^ lam :=
  d1_len2_swap_0j h2u ϖ α s _ _
    (blockLowerBound_three_pair_swap (by decide : (0 : Fin 3) < 2) e (he01.trans he12)) (by decide)
    (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.1

/-- Evaluation of `d1Len2Sum` for `σ = swap 1 2`, `A = {1, 2}`. -/
theorem d1_len2_swap12 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (_he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    let X : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-s)
    let H : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)
    d1Len2Sum h2u ϖ α e s (Equiv.swap 1 2) {1, 2} =
      H ^ (2 * e 0) * ∑ lam ∈ Finset.Icc (-e 1) (-e 0 - 1), (X ^ (-2 : ℤ)) ^ lam +
        ∑ lam ∈ Finset.Icc (-e 0) (-1), (X ^ (-2 : ℤ) * H ^ (-2 : ℤ)) ^ lam := by
  dsimp only
  have hf : ({1, 2} : Finset (Fin 3)).filter (fun x ↦ Equiv.swap (1 : Fin 3) 2 x = x) = ∅ := by
    decide
  rw [d1Len2Sum, blockLowerBound_three_pair_swap (by decide : (1 : Fin 3) < 2) e he12, hf,
    Icc_union_split (by omega : -e 1 ≤ -e 0 - 1 + 1) (by omega : -e 0 - 1 ≤ -1),
    Finset.sum_union (Icc_disjoint_split (-e 1) (-e 0 - 1) (-1)),
    show -e 0 - 1 + 1 = -e 0 by ring, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    have hl := Finset.mem_Icc.mp hlam
    have hrho : rhoTildeTwo (Equiv.swap 1 2) {1, 2} e lam = 2 * (e 0 + lam) := by
      rw [rhoTildeTwo_def, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [sigmaShift_def, show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide,
        show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide]
      omega
    rw [hrho, Finset.prod_empty, mul_one, d1_len2_swap_term_eq,
      show 2 * (e 0 + lam) - 2 * lam = 2 * e 0 by ring]; ring
  · refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    rw [(rhoTildeTwo_three_vals he01 he12).2.2.2.2.1 lam (Finset.mem_Icc.mp hlam).1,
      Finset.prod_empty, mul_one, d1_len2_swap_term_eq,
      show (0 : ℤ) - 2 * lam = (-2 : ℤ) * lam by ring, zpow_mul, ← mul_zpow]

private lemma d1_len2_id0j_reduce (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) (j : Fin 3)
    (hj0 : (0 : Fin 3) ≠ j) (hej : e 0 ≤ e j) :
    d1Len2Sum h2u ϖ α e s 1 {0, j} =
      Xq F s ^ (2 * e 0 + 2) * Hq F ^ (rhoTildeTwo 1 {0, j} e (-e 0 - 1) + 2 * e 0 + 2) *
        (chiUnit h2u ϖ (α 0) * chiNegOne h2u ϖ * xiChi h2u ϖ α e j (-e 0 - 1)) := by
  have hf : ({0, j} : Finset (Fin 3)).filter (fun x ↦ (1 : Equiv.Perm (Fin 3)) x = x) = {0, j} := by
    ext x; simp
  rw [d1Len2Sum, blockLowerBound_three_pair_id 0 j e hej, hf, show -(e 0 + 1) = -e 0 - 1 by ring,
    Finset.sum_eq_single (-e 0 - 1)
      (fun lam hlam _ ↦ by
        have hl := Finset.mem_Icc.mp hlam
        rw [Finset.prod_pair hj0, xiChi_eq_zero_of_le h2u ϖ α he01 he12 (by omega) 0,
          zero_mul, mul_zero])
      (fun hm ↦ (hm (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).elim),
    Finset.prod_pair hj0, d1_term_cpow, xiFactorChi_three_0 h2u ϖ α he01 he12,
    show -2 * (-e 0 - 1) = 2 * e 0 + 2 by ring,
    show rhoTildeTwo 1 {0, j} e (-e 0 - 1) - 2 * (-e 0 - 1) =
      rhoTildeTwo 1 {0, j} e (-e 0 - 1) + 2 * e 0 + 2 by ring]

/-- Evaluation of `d1Len2Sum` for `σ = 1`, `A = {0, 1}`. -/
theorem d1_len2_id01 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    let X : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-s)
    let H : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)
    d1Len2Sum h2u ϖ α e s 1 {0, 1} =
      if e 0 = e 1 then -(X ^ (2 * e 0 + 2) * H ^ (2 * e 0 - 2))
      else (1 - H ^ (-2 : ℤ)) * X ^ (2 * e 0 + 2) * H ^ (2 * e 0) := by
  dsimp only
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  rw [d1_len2_id0j_reduce h2u ϖ α he0 he01 he12 s 1 (by decide) he01,
    (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.2.2.2.1]
  by_cases h01 : e 0 = e 1
  · have hxi1 : xiChi h2u ϖ α e 1 (-e 0 - 1) =
        -(chiUnit h2u ϖ (α 0) * Hq F ^ (-1 : ℤ) * chiNegOne h2u ϖ) := by
      rw [h01]; exact (xiFactorChi_three_1_bd h2u ϖ α he01 he12).1 ⟨e 1, by omega⟩
    have hH21 : Hq F ^ (2 * e 0 - 1) * Hq F ^ (-1 : ℤ) = Hq F ^ (2 * e 0 - 2) := by
      rw [← zpow_add₀ hH0]; congr 1; ring
    simp only [eq_true h01, ↓reduceIte, hxi1, show (-3 : ℤ) + 2 * e 0 + 2 = 2 * e 0 - 1 by ring]
    linear_combination -Xq F s ^ (2 * e 0 + 2) * hH21 -
      Xq F s ^ (2 * e 0 + 2) * Hq F ^ (2 * e 0 - 1) * Hq F ^ (-1 : ℤ) *
        (chiNegOne h2u ϖ ^ 2 * ha02 + hc2)
  · have hxi1 : xiChi h2u ϖ α e 1 (-e 0 - 1) =
        chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * chiNegOne h2u ϖ := by
      rw [(xiFactorChi_three_1_2_of_ge h2u ϖ α he12 (by omega) le_rfl).1,
        ite_eq_left_iff.mpr fun h ↦ by omega]
    simp only [eq_false h01, ↓reduceIte, hxi1, show (-2 : ℤ) + 2 * e 0 + 2 = 2 * e 0 by ring]
    linear_combination (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (2 * e 0 + 2) * Hq F ^ (2 * e 0) *
      (chiNegOne h2u ϖ ^ 2 * ha02 + hc2)

/-- Evaluation of `d1Len2Sum` for `σ = 1`, `A = {0, 2}`. -/
theorem d1_len2_id02 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    let X : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-s)
    let H : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)
    d1Len2Sum h2u ϖ α e s 1 {0, 2} =
      if e 0 = e 1 then
        if e 1 = e 2 then
          chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
            X ^ (2 * e 0 + 2) * H ^ (2 * e 0 - 2)
        else 0
      else (1 - H ^ (-2 : ℤ)) * X ^ (2 * e 0 + 2) * H ^ (2 * e 0) := by
  dsimp only
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  rw [d1_len2_id0j_reduce h2u ϖ α he0 he01 he12 s 2 (by decide) (he01.trans he12)]
  by_cases h01 : e 0 = e 1
  · simp only [eq_true h01, ↓reduceIte, xiFactorChi_three_2_eq_neg_one h2u ϖ α h01 he12]
    by_cases h12 : e 1 = e 2
    · have hrho : rhoTildeTwo 1 {0, 2} e (-e 0 - 1) = -4 := by
        rw [rhoTildeTwo_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), Fin.sum_univ_three,
          Fin.sum_univ_three]
        simp only [sigmaShift_fixed (σ := (1 : Equiv.Perm (Fin 3))) rfl]; omega
      simp only [eq_true h12, ↓reduceIte, hrho, show (-4 : ℤ) + 2 * e 0 + 2 = 2 * e 0 - 2 by ring]
      linear_combination chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
        Xq F s ^ (2 * e 0 + 2) * Hq F ^ (2 * e 0 - 2) * ha02
    · simp only [eq_false h12, ↓reduceIte, mul_zero]
  · have hlt : e 0 < e 1 := lt_of_le_of_ne he01 h01
    have hxi2 : xiChi h2u ϖ α e 2 (-e 0 - 1) =
        chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * chiNegOne h2u ϖ := by
      rw [(xiFactorChi_three_1_2_of_ge h2u ϖ α he12 (by omega) le_rfl).2,
        ite_eq_left_iff.mpr fun h ↦ by omega]
    simp only [eq_false h01, ↓reduceIte, hxi2,
      (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.2.2.1 hlt,
      show (-2 : ℤ) + 2 * e 0 + 2 = 2 * e 0 by ring]
    linear_combination (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (2 * e 0 + 2) * Hq F ^ (2 * e 0) *
      (chiNegOne h2u ϖ ^ 2 * ha02 + hc2)

/-- Evaluation of `d1Len2Sum` for `σ = 1`, `A = {1, 2}`. -/
theorem d1_len2_id12 (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (_he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) :
    let X : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-s)
    let H : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)
    d1Len2Sum h2u ϖ α e s 1 {1, 2} =
      (if e 1 = e 2 then
        (if Even (e 0 + e 1) then -(chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2))
         else -1) * X ^ (2 * e 1 + 2) * H ^ (2 * e 0 - 4)
       else if Even (e 0 + e 1) then 0
       else (1 - H ^ (-2 : ℤ)) * X ^ (2 * e 1 + 2) * H ^ (2 * e 0 - 2)) +
      (1 - H ^ (-2 : ℤ)) ^ 2 * H ^ (2 * e 0) *
        ∑ lam ∈ (Finset.Icc (-e 1) (-e 0 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e 0 - k)),
          (X ^ (-2 : ℤ)) ^ lam := by
  dsimp only
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have hf : ({1, 2} : Finset (Fin 3)).filter (fun x ↦ (1 : Equiv.Perm (Fin 3)) x = x) = {1, 2} := by
    ext x; simp
  rw [d1Len2Sum, blockLowerBound_three_pair_id 1 2 e he12, hf, show -(e 1 + 1) = -e 1 - 1 by ring,
    Icc_union_split (by omega : -e 1 - 1 ≤ -e 1 - 1 + 1) (by omega : -e 1 - 1 ≤ -1),
    Finset.sum_union (Icc_disjoint_split (-e 1 - 1) (-e 1 - 1) (-1)),
    show -e 1 - 1 + 1 = -e 1 by ring, Finset.Icc_self, Finset.sum_singleton,
    Icc_union_split (by omega : -e 1 ≤ -e 0 - 1 + 1) (by omega : -e 0 - 1 ≤ -1),
    Finset.sum_union (Icc_disjoint_split (-e 1) (-e 0 - 1) (-1)),
    show -e 0 - 1 + 1 = -e 0 by ring,
    show (∑ lam ∈ Finset.Icc (-e 0) (-1),
        qC F ^ ((lam : ℂ) * (2 * s - 1) + (rhoTildeTwo 1 {1, 2} e lam : ℂ) / 2) *
          ∏ x ∈ ({1, 2} : Finset (Fin 3)), xiChi h2u ϖ α e x lam) = 0 from
      Finset.sum_eq_zero fun lam hlam ↦ by
        rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
          xiChi_eq_zero_of_le h2u ϖ α he01 he12 (Finset.mem_Icc.mp hlam).1 1, zero_mul, mul_zero],
    add_zero]
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have ha12 : chiUnit h2u ϖ (α 1) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 1)
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  congr 1
  · rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), d1_term_cpow,
      (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.2.1 (-e 1 - 1) le_rfl (by omega),
      min_eq_left (by omega : e 1 + (-e 1 - 1) ≤ 0), show -2 * (-e 1 - 1) = 2 * e 1 + 2 by ring]
    by_cases h12 : e 1 = e 2
    · have hH4 : Hq F ^ (2 * e 0 - 3) * Hq F ^ (-1 : ℤ) = Hq F ^ (2 * e 0 - 4) := by
        rw [← zpow_add₀ hH0]; congr 1; ring
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h12 h,
        min_eq_left (by omega : e 2 + (-e 1 - 1) ≤ 0),
        show 2 * (e 0 + (-e 1 - 1)) + 2 * (e 1 + (-e 1 - 1)) + (e 2 + (-e 1 - 1)) -
          2 * (-e 1 - 1) = 2 * e 0 - 3 by omega]
      by_cases hev : Even (e 0 + e 1)
      · have hP0 : e 0 + (-e 1 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 1 - 1)) := by
          rcases hev with ⟨m, hm⟩; exact ⟨by omega, by omega⟩
        have hxi2 : xiChi h2u ϖ α e 2 (-e 1 - 1) =
            chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) := by
          rw [xiFactorChi_three_2_eval]; dsimp only
          simp only [eq_true hP0, eq_true (⟨by omega, by omega⟩ :
              e 1 + (-e 1 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - (-e 1 - 1))), ↓reduceIte,
            eq_false (by omega : ¬ 0 ≤ e 2 + (-e 1 - 1)),
            eq_true (by omega : e 2 + (-e 1 - 1) = -1), show (1 : ℕ) + 1 = 2 by rfl,
            show Even (2 : ℕ) by decide, Nat.reduceDiv, chiNegOne_sq, mul_one]
        simp only [eq_true hev, ↓reduceIte, (xiFactorChi_three_1_bd h2u ϖ α he01 he12).1 hev, hxi2]
        linear_combination -(chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) * chiUnit h2u ϖ (α 2) *
          Xq F s ^ (2 * e 1 + 2)) * hH4 - chiNegOne h2u ϖ * chiUnit h2u ϖ (α 1) *
            chiUnit h2u ϖ (α 2) * Xq F s ^ (2 * e 1 + 2) * Hq F ^ (2 * e 0 - 3) * Hq F ^ (-1 : ℤ) *
            ha02
      · have hodd : Odd (e 0 + e 1) := Int.not_even_iff_odd.mp hev
        have hP0 : ¬ (e 0 + (-e 1 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 0 - (-e 1 - 1))) := by
          rcases hodd with ⟨m, hm⟩; omega
        have hxi2 : xiChi h2u ϖ α e 2 (-e 1 - 1) =
            -(chiUnit h2u ϖ (α 1) * Hq F ^ (-1 : ℤ) * chiNegOne h2u ϖ) := by
          rw [xiFactorChi_three_2_eval]; dsimp only
          simp only [eq_false hP0, eq_true (⟨by omega, by omega⟩ :
              e 1 + (-e 1 - 1) < 0 ∧ ¬ (2 : ℤ) ∣ (e 1 - (-e 1 - 1))), ↓reduceIte,
            eq_false (by omega : ¬ 0 ≤ e 2 + (-e 1 - 1)),
            eq_true (by omega : e 2 + (-e 1 - 1) = -1), zero_add, one_mul,
            show ¬ Even (1 : ℕ) by decide, Nat.reduceDiv, pow_one]; ring
        simp only [eq_false hev, ↓reduceIte,
          (xiFactorChi_three_1_bd h2u ϖ α he01 he12).2 hodd, hxi2]
        linear_combination -Xq F s ^ (2 * e 1 + 2) * hH4 - Xq F s ^ (2 * e 1 + 2) *
          Hq F ^ (2 * e 0 - 3) * Hq F ^ (-1 : ℤ) * (chiNegOne h2u ϖ ^ 2 * ha12 + hc2)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h12,
        min_eq_right (by omega : 0 ≤ e 2 + (-e 1 - 1)),
        show 2 * (e 0 + (-e 1 - 1)) + 2 * (e 1 + (-e 1 - 1)) + 0 - 2 * (-e 1 - 1) =
          2 * e 0 - 2 by omega]
      by_cases hev : Even (e 0 + e 1)
      · simp only [eq_true hev, ↓reduceIte,
          (xiFactorChi_three_2_of_ge h2u ϖ α he01 (by omega) le_rfl).1 hev, mul_zero]
      · have hodd : Odd (e 0 + e 1) := Int.not_even_iff_odd.mp hev
        have hxi2 : xiChi h2u ϖ α e 2 (-e 1 - 1) =
            chiUnit h2u ϖ (α 1) * (1 - Hq F ^ (-2 : ℤ)) * chiNegOne h2u ϖ := by
          rw [(xiFactorChi_three_2_of_ge h2u ϖ α he01 (by omega) le_rfl).2 hodd,
            ite_eq_right_iff.mpr fun h ↦ absurd (by rcases hodd with ⟨m, hm⟩; omega) h]
        simp only [eq_false hev, ↓reduceIte,
          (xiFactorChi_three_1_bd h2u ϖ α he01 he12).2 hodd, hxi2]
        linear_combination (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (2 * e 1 + 2) *
          Hq F ^ (2 * e 0 - 2) * (chiNegOne h2u ϖ ^ 2 * ha12 + hc2)
  · rw [Finset.sum_filter, Finset.mul_sum]; refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    have hl := Finset.mem_Icc.mp hlam
    have hxi := xiFactorChi_three_1_2_of_ge h2u ϖ α he12 hl.1 hl.2
    rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), hxi.1, hxi.2, d1_len2_swap_term_eq,
      (rhoTildeTwo_three_vals he01 he12).2.2.2.2.2.2.2.2.2.2.1 lam (by omega) hl.2,
      min_eq_right (by omega : 0 ≤ e 1 + lam), min_eq_right (by omega : 0 ≤ e 2 + lam),
      show 2 * (e 0 + lam) + 2 * 0 + 0 - 2 * lam = 2 * e 0 by ring]
    by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - lam)
    · simp only [eq_true hp, ↓reduceIte]
      linear_combination (1 - Hq F ^ (-2 : ℤ)) ^ 2 * Hq F ^ (2 * e 0) *
        (Xq F s ^ (-2 : ℤ)) ^ lam * (chiNegOne h2u ϖ ^ 2 * ha02 + hc2)
    · simp [hp]

end DegreeThreeOneEval

section DegreeThreeOneSums

/-- Finite geometric sum over $[-e_0, -1]$. -/
noncomputable def s0 (r : ℂ) (e0 : ℤ) : ℂ := ∑ k ∈ Finset.Icc (-e0) (-1), r ^ k

/-- Defining formula for `s0`. -/
theorem s0_def (r : ℂ) (e0 : ℤ) : s0 r e0 = ∑ k ∈ Finset.Icc (-e0) (-1), r ^ k := by rfl

/-- Parity-filtered geometric sum over $[-e_1, -e_0 - 1]$ for $2 \nmid (e_0 - k)$. -/
noncomputable def s01 (r : ℂ) (e0 e1 : ℤ) : ℂ :=
  ∑ k ∈ (Finset.Icc (-e1) (-e0 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)), r ^ k

/-- Defining formula for `s01`. -/
theorem s01_def (r : ℂ) (e0 e1 : ℤ) :
    s01 r e0 e1 =
      ∑ k ∈ (Finset.Icc (-e1) (-e0 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)), r ^ k := by rfl

/-- Parity-filtered geometric sum over $[-e_1, -e_0 - 2]$ for $2 \nmid (e_0 - k)$. -/
noncomputable def s01' (r : ℂ) (e0 e1 : ℤ) : ℂ :=
  ∑ k ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)), r ^ k

/-- Defining formula for `s01'`. -/
theorem s01'_def (r : ℂ) (e0 e1 : ℤ) :
    s01' r e0 e1 =
      ∑ k ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)), r ^ k := by rfl

/-- Triangular 2D parity-filtered geometric sum over $-e_1 \le l_0 < l_1 \le -e_0 - 1$ for
$2 \nmid (e_0 - l_0)$ and $2 \nmid (e_0 - l_1)$. -/
noncomputable def sTri1 (X H : ℂ) (e0 e1 : ℤ) : ℂ :=
  ∑ l₀ ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)),
    (X⁻¹ * H⁻¹) ^ l₀ *
      ∑ l₁ ∈ (Finset.Icc (l₀ + 1) (-e0 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)),
        (X⁻¹ * H) ^ l₁

/-- Defining formula for `sTri1`. -/
theorem sTri1_def (X H : ℂ) (e0 e1 : ℤ) :
    sTri1 X H e0 e1 =
      ∑ l₀ ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)),
        (X⁻¹ * H⁻¹) ^ l₀ *
          ∑ l₁ ∈ (Finset.Icc (l₀ + 1) (-e0 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)),
            (X⁻¹ * H) ^ l₁ := by rfl

/-- Cleared-denominator evaluation of `s0`. -/
theorem mul_s0 {r : ℂ} (hr0 : r ≠ 0) {e0 : ℤ} (he0 : 0 ≤ e0) :
    (1 - r⁻¹) * s0 r e0 = r ^ (-1 : ℤ) - r ^ (-e0 - 1) := by
  rw [s0, ← zpow_neg_one]; exact mul_neg1_sum_Icc hr0 (by omega)

/-- Vanishing of `s01` on the diagonal `e0 = e1`. -/
theorem s01_self (r : ℂ) (e0 : ℤ) : s01 r e0 e0 = 0 := by simp [s01]

/-- Vanishing of `s01'` on the diagonal `e0 = e1`. -/
theorem s01'_self (r : ℂ) (e0 : ℤ) : s01' r e0 e0 = 0 := by simp [s01']

/-- Vanishing of `sTri1` on the diagonal `e0 = e1`. -/
theorem sTri1_self (X H : ℂ) (e0 : ℤ) : sTri1 X H e0 e0 = 0 := by simp [sTri1]

/-- Relation between `s01'` and `s01` when `e0 < e1`. -/
theorem s01'_eq_of_lt {r : ℂ} {e0 e1 : ℤ} (hlt : e0 < e1) :
    s01' r e0 e1 = s01 r e0 e1 - r ^ (-e0 - 1) := by
  have hIcc : Finset.Icc (-e1) (-e0 - 1) = insert (-e0 - 1) (Finset.Icc (-e1) (-e0 - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hfilt : (Finset.Icc (-e1) (-e0 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k)) =
      insert (-e0 - 1) ((Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (e0 - k))) := by
    rw [hIcc, Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  rw [s01, hfilt, Finset.sum_insert (fun h ↦ by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2; omega), s01']; ring

/-- Cleared-denominator evaluation of `s01` when `e0 < e1` and `Even (e0 + e1)`. -/
theorem mul_s01_even {r : ℂ} (hr0 : r ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1) (hev : Even (e0 + e1)) :
    (1 - r ^ (-2 : ℤ)) * s01 r e0 e1 = r ^ (-e0 - 1) - r ^ (-e1 - 1) := by
  have hfilt (k : ℤ) : (¬ (2 : ℤ) ∣ (e0 - k)) ↔ ¬ (2 : ℤ) ∣ (k - e0) := not_congr dvd_sub_comm
  simp_rw [s01, hfilt]; rw [mul_neg2_sum_Icc_filter_not_dvd hr0 (-e1) (-e0 - 1) e0 (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : ¬ (2 : ℤ) ∣ (-e0 - 1 - e0)) h,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by rcases hev with ⟨m, hm⟩; omega)]; ring_nf

/-- Cleared-denominator evaluation of `sTri1` for `e0 ≤ e1`. -/
theorem mul_sTri1 {X H : ℂ} (hX : X ≠ 0) (hH : H ≠ 0) {e0 e1 : ℤ} (he01 : e0 ≤ e1) :
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * sTri1 X H e0 e1 =
      X ^ (e0 + 1) * H ^ (-e0 - 1) * s01 (X⁻¹ * H⁻¹) e0 e1 - s01 (X ^ (-2 : ℤ)) e0 e1 := by
  by_cases hlt : e0 < e1
  · have hfilt (k : ℤ) : (¬ (2 : ℤ) ∣ (e0 - k)) ↔ ¬ (2 : ℤ) ∣ (k - e0) := not_congr dvd_sub_comm
    have hr0 : X⁻¹ * H⁻¹ ≠ 0 := mul_ne_zero (inv_ne_zero hX) (inv_ne_zero hH)
    have hr1 : X⁻¹ * H ≠ 0 := mul_ne_zero (inv_ne_zero hX) hH
    have hr12 : (X⁻¹ * H) ^ (-2 : ℤ) = X ^ 2 * H ^ (-2 : ℤ) := by
      rw [mul_zpow, inv_zpow, ← zpow_neg]; rfl
    have hr01 : (X⁻¹ * H⁻¹) * (X⁻¹ * H) = X ^ (-2 : ℤ) := by rw [zpow_neg]; field_simp [hX, hH]
    have hsT : sTri1 X H e0 e1 =
        ∑ l₀ ∈ (Finset.Icc (-e1) (-e0 - 2)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - e0)),
          (X⁻¹ * H⁻¹) ^ l₀ *
            ∑ l₁ ∈ (Finset.Icc (l₀ + 1) (-e0 - 1)).filter (fun k ↦ ¬ (2 : ℤ) ∣ (k - e0)),
              (X⁻¹ * H) ^ l₁ := by rw [sTri1]; simp only [hfilt]
    rw [hsT, ← hr12, mul_neg2_sum_Icc_tri_not_dvd hr0 hr1 (by omega : -e0 - 2 ≤ -e0 - 1) e0]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : ¬ (2 : ℤ) ∣ (-e0 - 1 - e0)) h,
      mul_zpow, inv_zpow, ← zpow_neg, show -(-e0 - 1) = e0 + 1 by ring, hr01]
    simp_rw [← hfilt]; rw [← s01', ← s01', s01'_eq_of_lt hlt, s01'_eq_of_lt hlt]
    have hcancel : X ^ (e0 + 1) * H ^ (-e0 - 1) * (X⁻¹ * H⁻¹) ^ (-e0 - 1) =
        (X ^ (-2 : ℤ)) ^ (-e0 - 1) := by
      rw [mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg, ← zpow_mul, mul_assoc,
        mul_left_comm (H ^ (-e0 - 1)), ← mul_assoc (X ^ (e0 + 1)), ← zpow_add₀ hX, ← zpow_add₀ hH,
        show e0 + 1 + -(-e0 - 1) = 2 * e0 + 2 by ring,
        show -e0 - 1 + -(-e0 - 1) = 0 by ring, zpow_zero, mul_one]; congr 1; ring
    linear_combination -hcancel
  · have heq : e0 = e1 := by omega
    rw [heq, sTri1_self, s01_self, s01_self, mul_zero, mul_zero, sub_self]

private lemma sum_Icc_even_left_odd_right {r : ℂ} (hr0 : r ≠ 0) {a b p : ℤ}
    (ha : (2 : ℤ) ∣ (p - a)) (hb : ¬ (2 : ℤ) ∣ (p - b)) :
    ∑ k ∈ Finset.Icc a b, r ^ k =
      (1 + r⁻¹) * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (p - k)), r ^ k := by
  by_cases hab : a ≤ b
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc a b) (fun k ↦ ¬ (2 : ℤ) ∣ (p - k))]
    simp only [not_not]
    have heven : ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ (2 : ℤ) ∣ (p - k)), r ^ k =
        r⁻¹ * ∑ k ∈ (Finset.Icc a b).filter (fun k ↦ ¬ (2 : ℤ) ∣ (p - k)), r ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ by
          rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          have hne : k ≠ b := fun he ↦ hb (he ▸ hk.2); exact ⟨⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ by
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          have hne : m ≠ a := fun he ↦ hm.2 (he ▸ ha)
          exact ⟨m - 1, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by have := hm.2; omega⟩, by omega⟩)
        fun k _ ↦ by rw [zpow_add_one₀ hr0]; field_simp [hr0]
    rw [heven]; ring
  · rw [Finset.Icc_eq_empty hab, Finset.filter_empty, Finset.sum_empty, mul_zero]

/-- Unfiltered geometric sum on `[-e1, -e0 - 1]` expressed via `s01` when `Even (e0 + e1)`. -/
theorem s01_all_even {X : ℂ} (hX : X ≠ 0) {e0 e1 : ℤ} (_he01 : e0 ≤ e1)
    (hev : Even (e0 + e1)) :
    ∑ lam ∈ Finset.Icc (-e1) (-e0 - 1), (X ^ (-2 : ℤ)) ^ lam =
      (1 + X ^ 2) * s01 (X ^ (-2 : ℤ)) e0 e1 := by
  have hr0 : X ^ (-2 : ℤ) ≠ 0 := zpow_ne_zero (-2) hX
  have hri : (X ^ (-2 : ℤ))⁻¹ = X ^ 2 := by rw [zpow_neg, inv_inv]; norm_cast
  rw [s01, sum_Icc_even_left_odd_right (p := e0) hr0
    (by rcases hev with ⟨m, hm⟩; exact ⟨m, by omega⟩) (by omega), hri]

/-- Cleared-denominator evaluation of `s0 (X ^ (-2) * H ^ (-2)) e0`. -/
theorem mul_s0_XH {X H : ℂ} (hX : X ≠ 0) (hH : H ≠ 0) {e0 : ℤ} (he0 : 0 ≤ e0) :
    (1 - X ^ 2 * H ^ 2) * s0 (X ^ (-2 : ℤ) * H ^ (-2 : ℤ)) e0 =
      X ^ 2 * H ^ 2 - (X ^ e0) ^ 2 * X ^ 2 * (H ^ e0) ^ 2 * H ^ 2 := by
  have hri : (X ^ (-2 : ℤ) * H ^ (-2 : ℤ))⁻¹ = X ^ 2 * H ^ 2 := by
    rw [mul_inv, zpow_neg, zpow_neg, inv_inv, inv_inv]; simp only [zpow_ofNat]
  have hm := mul_s0 (mul_ne_zero (zpow_ne_zero (-2) hX) (zpow_ne_zero (-2) hH)) he0
  rw [hri, zpow_neg_one, hri, mul_zpow, ← zpow_mul, ← zpow_mul,
    show (-2 : ℤ) * (-e0 - 1) = e0 * 2 + 2 by ring, zpow_add₀ hX, zpow_add₀ hH,
    zpow_mul, zpow_mul] at hm
  simp only [zpow_ofNat] at hm; linear_combination hm

/-- Cleared-denominator evaluation of `sTri1 X H e0 e1` in expanded `X, H` form. -/
theorem mul_sTri1_XH {X H : ℂ} (hX : X ≠ 0) (hH : H ≠ 0) {e0 e1 : ℤ} (he01 : e0 ≤ e1) :
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * sTri1 X H e0 e1 =
      X ^ e0 * X * (H ^ e0)⁻¹ * H⁻¹ * s01 (X⁻¹ * H⁻¹) e0 e1 - s01 (X ^ (-2 : ℤ)) e0 e1 := by
  have hm := mul_sTri1 hX hH he01
  have hH1 : H ^ (-e0 - 1) = (H ^ e0)⁻¹ * H⁻¹ := by
    rw [show -e0 - 1 = -(e0 + 1) by ring, zpow_neg, zpow_add_one₀ hH, mul_inv, mul_comm]
  rw [zpow_add_one₀ hX, hH1] at hm; linear_combination hm

/-- Cleared-denominator evaluations of `s01` at `X ^ (-2)`, `X⁻¹ * H⁻¹`, and `X⁻¹ * H` when
`e0 < e1` and `Even (e0 + e1)`. -/
theorem mul_s01_even_XH {X H : ℂ} (hX : X ≠ 0) (hH : H ≠ 0) {e0 e1 : ℤ} (hlt : e0 < e1)
    (hev : Even (e0 + e1)) :
    (1 - X ^ 4) * s01 (X ^ (-2 : ℤ)) e0 e1 = (X ^ e0) ^ 2 * X ^ 2 - (X ^ e1) ^ 2 * X ^ 2 ∧
    (1 - X ^ 2 * H ^ 2) * s01 (X⁻¹ * H⁻¹) e0 e1 =
      X ^ e0 * X * H ^ e0 * H - X ^ e1 * X * H ^ e1 * H ∧
    (1 - X ^ 2 * H ^ (-2 : ℤ)) * s01 (X⁻¹ * H) e0 e1 =
      X ^ e0 * X * (H ^ e0)⁻¹ * H⁻¹ - X ^ e1 * X * (H ^ e1)⁻¹ * H⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · have hm := mul_s01_even (zpow_ne_zero (-2) hX) hlt hev
    rw [← zpow_mul, ← zpow_mul, ← zpow_mul, show (-2 : ℤ) * (-2 : ℤ) = (4 : ℕ) by rfl,
      show (-2 : ℤ) * (-e0 - 1) = e0 * 2 + 2 by ring,
      show (-2 : ℤ) * (-e1 - 1) = e1 * 2 + 2 by ring, zpow_add₀ hX, zpow_add₀ hX, zpow_mul,
      zpow_mul] at hm
    simp only [zpow_natCast, zpow_ofNat] at hm; exact hm
  · have hm := mul_s01_even (mul_ne_zero (inv_ne_zero hX) (inv_ne_zero hH)) hlt hev
    rw [mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg, mul_zpow, inv_zpow, inv_zpow,
      ← zpow_neg, ← zpow_neg, mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg,
      show -(-2 : ℤ) = 2 by rfl, show -(-e0 - 1) = e0 + 1 by ring,
      show -(-e1 - 1) = e1 + 1 by ring, zpow_add_one₀ hX, zpow_add_one₀ hH, zpow_add_one₀ hX,
      zpow_add_one₀ hH] at hm
    simp only [zpow_ofNat] at hm; linear_combination hm
  · have hm := mul_s01_even (mul_ne_zero (inv_ne_zero hX) hH) hlt hev
    have hH1 (k : ℤ) : H ^ (-k - 1) = (H ^ k)⁻¹ * H⁻¹ := by
      rw [show -k - 1 = -(k + 1) by ring, zpow_neg, zpow_add_one₀ hH, mul_inv, mul_comm]
    rw [mul_zpow, inv_zpow, ← zpow_neg, mul_zpow, inv_zpow, ← zpow_neg, mul_zpow, inv_zpow,
      ← zpow_neg, show -(-2 : ℤ) = 2 by rfl, show -(-e0 - 1) = e0 + 1 by ring,
      show -(-e1 - 1) = e1 + 1 by ring, zpow_add_one₀ hX, zpow_add_one₀ hX, hH1 e0, hH1 e1] at hm
    simp only [zpow_ofNat] at hm; linear_combination hm

end DegreeThreeOneSums

section DegreeThreeOneShared

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma zpow_sub_eq_mul_inv_zpow {x : ℂ} (hx : x ≠ 0) (a b : ℤ) :
    x ^ (a - b) = x ^ a * x⁻¹ ^ b := by
  rw [sub_eq_add_neg, zpow_add₀ hx, zpow_neg, inv_zpow]

/-- Evaluation of `rhoTildeTwo 1 {a} e l` for `a ∈ {1, 2}` and `-e 1 ≤ l ≤ -e 0 - 1`. -/
theorem d1_rho12_hi {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2)
    {a : Fin 3} (ha : a = 1 ∨ a = 2) {l : ℤ} (hl1 : -e 1 ≤ l) (hl2 : l ≤ -e 0 - 1) :
    rhoTildeTwo 1 {a} e l = e 0 + l := by
  rcases ha with rfl | rfl
  · rw [(rhoTildeTwo_three_vals he01 he12).2.1 l (by omega) hl2,
      min_eq_right (by omega : 0 ≤ e 1 + l), add_zero]
  · rw [(rhoTildeTwo_three_vals he01 he12).2.2.1 l (by omega) hl2,
      min_eq_right (by omega : 0 ≤ e 1 + l), min_eq_right (by omega : 0 ≤ e 2 + l),
      add_zero, add_zero]

/-- Evaluation of `xiChi h2u ϖ α e a l` for `a ∈ {1, 2}` and `-e 1 ≤ l ≤ -e 0 - 1`. -/
theorem d1_xi12_hi (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he12 : e 1 ≤ e 2) {a : Fin 3} (ha : a = 1 ∨ a = 2)
    {l : ℤ} (hl1 : -e 1 ≤ l) (hl2 : l ≤ -e 0 - 1) :
    xiChi h2u ϖ α e a l =
      if ¬ (2 : ℤ) ∣ (e 0 - l) then
        chiUnit h2u ϖ (α 0) * (1 - ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-2 : ℤ)) *
          chiNegOne h2u ϖ
      else 0 := by
  have hp := xiFactorChi_three_1_2_of_ge h2u ϖ α he12 hl1 hl2
  rcases ha with rfl | rfl <;> [exact hp.1; exact hp.2]

/-- High-range (`-e 1 ≤ l₀ ≤ -e 0 - 2`, `l₁ = -e 0 - 1`) contribution to `d1Len3Sum` for
`a ∈ {1, 2}` and `b = 0`. -/
theorem d1_len3_a_0_hi (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) (a : Fin 3)
    (ha : a = 1 ∨ a = 2) :
    let X : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-s)
    let H : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)
    (∑ l₀ ∈ Finset.Icc (-e 1) (-e 0 - 2),
      ∑ l₁ ∈ Finset.Icc (max (-e 0 - 1) (l₀ + 1)) (-e 0 - 1),
        chiNegOne h2u ϖ ^ (l₁ - l₀) * X ^ (-l₀ - l₁) *
          H ^ (-2 * l₀ + rhoTildeTwo 1 {a} e l₀ + rhoTildeTwo 1 {0} e l₁) *
          xiChi h2u ϖ α e a l₀ * xiChi h2u ϖ α e 0 l₁) =
      (1 - H ^ (-2 : ℤ)) * X ^ (e 0 + 1) * H ^ (e 0 - 1) * s01' (X⁻¹ * H⁻¹) (e 0) (e 1) := by
  dsimp only
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  rw [s01', Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
  have hl := Finset.mem_Icc.mp hl₀
  rw [show max (-e 0 - 1) (l₀ + 1) = -e 0 - 1 by omega, Finset.Icc_self, Finset.sum_singleton,
    (rhoTildeTwo_three_vals he01 he12).1, xiFactorChi_three_0 h2u ϖ α he01 he12,
    d1_rho12_hi he01 he12 ha hl.1 (by omega), d1_xi12_hi h2u ϖ α he12 ha hl.1 (by omega)]
  by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - l₀)
  · simp only [eq_true hp, ↓reduceIte]
    have hce : chiNegOne h2u ϖ ^ (-e 0 - 1 - l₀) * chiNegOne h2u ϖ ^ 2 = 1 := by
      rw [hc2, mul_one]; exact zpow_even_eq_one hc2 (even_iff_two_dvd.mpr (by omega))
    have hXsp : Xq F s ^ (-l₀ - (-e 0 - 1)) = Xq F s ^ (e 0 + 1) * (Xq F s)⁻¹ ^ l₀ := by
      rw [show -l₀ - (-e 0 - 1) = e 0 + 1 - l₀ by ring]; exact zpow_sub_eq_mul_inv_zpow hX0 _ _
    have hHsp : Hq F ^ (-2 * l₀ + (e 0 + l₀) + (-1)) = Hq F ^ (e 0 - 1) * (Hq F)⁻¹ ^ l₀ := by
      rw [show -2 * l₀ + (e 0 + l₀) + (-1) = e 0 - 1 - l₀ by ring]
      exact zpow_sub_eq_mul_inv_zpow hH0 _ _
    rw [mul_zpow, hXsp, hHsp]
    linear_combination (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (e 0 + 1) * Hq F ^ (e 0 - 1) *
      ((Xq F s)⁻¹ ^ l₀ * (Hq F)⁻¹ ^ l₀) * (ha02 + chiUnit h2u ϖ (α 0) ^ 2 * hce)
  · simp [hp]

/-- Bulk-range (`-e 1 ≤ l₀ < l₁ ≤ -e 0 - 1`) contribution to `d1Len3Sum` for `{a, b} = {1, 2}`. -/
theorem d1_len3_a_b_bulk (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) (a b : Fin 3)
    (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) :
    let X : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-s)
    let H : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)
    (∑ l₀ ∈ Finset.Icc (-e 1) (-e 0 - 2),
      ∑ l₁ ∈ Finset.Icc (max (-e b - 1) (l₀ + 1)) (-e 0 - 1),
        chiNegOne h2u ϖ ^ (l₁ - l₀) * X ^ (-l₀ - l₁) *
          H ^ (-2 * l₀ + rhoTildeTwo 1 {a} e l₀ + rhoTildeTwo 1 {b} e l₁) *
          xiChi h2u ϖ α e a l₀ * xiChi h2u ϖ α e b l₁) =
      (1 - H ^ (-2 : ℤ)) ^ 2 * H ^ (2 * e 0) * sTri1 X H (e 0) (e 1) := by
  dsimp only
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have ha02 : chiUnit h2u ϖ (α 0) ^ 2 = 1 := chiUnit_sq h2u ϖ (α 0)
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have ha12 : a = 1 ∨ a = 2 := hab.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hb12 : b = 1 ∨ b = 2 := hab.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
  rw [sTri1, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l₀ hl₀ ↦ ?_
  have hl0 := Finset.mem_Icc.mp hl₀
  have hmax : max (-e b - 1) (l₀ + 1) = l₀ + 1 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  rw [hmax, d1_rho12_hi he01 he12 ha12 hl0.1 (by omega),
    d1_xi12_hi h2u ϖ α he12 ha12 hl0.1 (by omega)]
  by_cases hp0 : ¬ (2 : ℤ) ∣ (e 0 - l₀)
  · simp only [eq_true hp0, ↓reduceIte, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
    have hl1 := Finset.mem_Icc.mp hl₁
    rw [d1_rho12_hi he01 he12 hb12 (by omega) hl1.2, d1_xi12_hi h2u ϖ α he12 hb12 (by omega) hl1.2]
    by_cases hp1 : ¬ (2 : ℤ) ∣ (e 0 - l₁)
    · simp only [eq_true hp1, ↓reduceIte]
      have hce : chiNegOne h2u ϖ ^ (l₁ - l₀) = 1 :=
        zpow_even_eq_one hc2 (even_iff_two_dvd.mpr (by omega))
      have hXsp : Xq F s ^ (-l₀ - l₁) = (Xq F s)⁻¹ ^ l₀ * (Xq F s)⁻¹ ^ l₁ := by
        rw [show -l₀ - l₁ = (-l₀) + (-l₁) by ring, zpow_add₀ hX0, zpow_neg, zpow_neg,
          inv_zpow, inv_zpow]
      have hHsp : Hq F ^ (-2 * l₀ + (e 0 + l₀) + (e 0 + l₁)) =
          Hq F ^ (2 * e 0) * (Hq F)⁻¹ ^ l₀ * Hq F ^ l₁ := by
        rw [show -2 * l₀ + (e 0 + l₀) + (e 0 + l₁) = 2 * e 0 + (-l₀) + l₁ by ring,
          zpow_add₀ hH0, zpow_add₀ hH0, zpow_neg, inv_zpow]
      rw [hXsp, hHsp, mul_zpow, mul_zpow]
      linear_combination (1 - Hq F ^ (-2 : ℤ)) ^ 2 * Hq F ^ (2 * e 0) *
        ((Xq F s)⁻¹ ^ l₀ * (Hq F)⁻¹ ^ l₀ * ((Xq F s)⁻¹ ^ l₁ * Hq F ^ l₁)) *
        (chiUnit h2u ϖ (α 0) ^ 2 * chiNegOne h2u ϖ ^ 2 * hce +
          chiNegOne h2u ϖ ^ 2 * ha02 + hc2)
    · simp [hp1]
  · simp [hp0]

/-- Shared inner sum over `-e 1 ≤ l₁ ≤ -e 0 - 1` for `d1Len3Sum` with `b ∈ {1, 2}`,
arbitrary `l₀ : ℤ`, `K : ℤ`, and constant factor `C`. -/
theorem d1_len3_top_sum_mul (h2u : IsUnit (2 : 𝒪[F])) (ϖ : Fˣ) (α : Fin 3 → 𝒪[F]ˣ)
    {e : Fin 3 → ℤ} (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ) (b : Fin 3)
    (hb : b = 1 ∨ b = 2) (l₀ K : ℤ) (C : ℂ) :
    let X : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (-s)
    let H : ℂ := (Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)
    (∑ l₁ ∈ Finset.Icc (-e 1) (-e 0 - 1),
      chiNegOne h2u ϖ ^ (l₁ - l₀) * X ^ (-l₀ - l₁) * H ^ (K + rhoTildeTwo 1 {b} e l₁) *
        C * xiChi h2u ϖ α e b l₁) =
      C * (chiNegOne h2u ϖ ^ (e 0 - l₀) * chiUnit h2u ϖ (α 0) * (1 - H ^ (-2 : ℤ)) *
        X ^ (-l₀) * H ^ (K + e 0) * s01 (X⁻¹ * H) (e 0) (e 1)) := by
  dsimp only
  have hX0 : Xq F s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl natCard_ne_zero)
  have hH0 : Hq F ≠ 0 := cpow_half_ne_zero natCard_ne_zero
  have hc2 : chiNegOne h2u ϖ ^ 2 = 1 := chiNegOne_sq h2u ϖ
  have hc0 : chiNegOne h2u ϖ ≠ 0 := ne_zero_of_sq_eq_one hc2
  rw [s01, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₁ hl₁ ↦ ?_
  have hl := Finset.mem_Icc.mp hl₁
  rw [d1_rho12_hi he01 he12 hb hl.1 hl.2, d1_xi12_hi h2u ϖ α he12 hb hl.1 hl.2]
  by_cases hp : ¬ (2 : ℤ) ∣ (e 0 - l₁)
  · simp only [eq_true hp, ↓reduceIte]
    have hXsp : Xq F s ^ (-l₀ - l₁) = Xq F s ^ (-l₀) * (Xq F s)⁻¹ ^ l₁ :=
      zpow_sub_eq_mul_inv_zpow hX0 (-l₀) l₁
    have hHsp : Hq F ^ (K + (e 0 + l₁)) = Hq F ^ (K + e 0) * Hq F ^ l₁ := by
      rw [← add_assoc, zpow_add₀ hH0]
    have hce : chiNegOne h2u ϖ ^ (l₁ - l₀) * chiNegOne h2u ϖ = chiNegOne h2u ϖ ^ (e 0 - l₀) := by
      rw [← zpow_add_one₀ hc0]; exact zpow_even_sub hc2 (even_iff_two_dvd.mpr (by omega))
    have hHq2 : ((Nat.card 𝓀[F] : ℂ) ^ (1 / 2 : ℂ)) ^ (-2 : ℤ) = Hq F ^ (-2 : ℤ) := rfl
    rw [hXsp, hHsp, hHq2, mul_zpow]
    linear_combination C * chiUnit h2u ϖ (α 0) * (1 - Hq F ^ (-2 : ℤ)) * Xq F s ^ (-l₀) *
      Hq F ^ (K + e 0) * ((Xq F s)⁻¹ ^ l₁ * Hq F ^ l₁) * hce
  · simp [hp]

end DegreeThreeOneShared

end Papers.arxiv_2302_04429
