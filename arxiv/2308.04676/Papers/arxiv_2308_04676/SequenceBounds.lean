module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyang Xiao, Xiwang Cao, "New
   Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based
   on Extended Boolean Functions", arXiv:2308.04676 (v1), https://arxiv.org/abs/2308.04676v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04676.SequenceCorrelation
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Theoretical Set-Size Bounds for MOCS and ZCCS (`arXiv:2308.04676v1`, Section 2)

This module establishes the set-size upper bounds for Mutually Orthogonal Complementary Sets
(MOCSs) and $Z$-Complementary Code Sets (ZCCSs) via complex linear-algebraic embeddings on
`Fin N → ℂ` and `(Fin N × Fin K) → ℂ`, together with the senary counterexample showing that the
unrestricted floor bound $M \le N \lfloor L / Z \rfloor$ of Lemma 2.5 fails when $Z \nmid L$.

## Main declarations

* `Papers.arxiv_2308_04676.mocs_card_le`: Suehiro–Hatori bound $M \le N$ for any $(M, N, L)$-MOCS
  with $N \ge 1$ and $L \ge 1$.
* `Papers.arxiv_2308_04676.zccs_card_mul_le`: general shift-embedding bound
  $M Z \le N (L + Z - 1)$ for any $(M, N, L, Z)$-ZCCS with $N \ge 1$ and $1 \le Z \le L$.
* `Papers.arxiv_2308_04676.zccs_card_le_div_add`, `Papers.arxiv_2308_04676.zccs_card_le_of_eq`,
  `Papers.arxiv_2308_04676.zccs_card_le_of_one`,
  `Papers.arxiv_2308_04676.zccs_card_le_of_subcarrier_one`: specializations to
  $M \le \lfloor N(L + Z - 1) / Z \rfloor$, $M \le N$ at $Z = L$, $M \le N L$ at $Z = 1$, and
  $M \le L / Z$ when $N = 1$ and $Z \mid L$.
* `Papers.arxiv_2308_04676.zccs_card_le_of_two_mul`,
  `Papers.arxiv_2308_04676.zccs_card_le_of_two_dvd`: exact bound $M \le N (L / 2)$ for
  $(M, N, L, 2)$-ZCCSs whenever $2 \mid L$ and $N, L \ge 1$.
* `Papers.arxiv_2308_04676.zccsWitnessThreeTwoThreeTwo`,
  `Papers.arxiv_2308_04676.isZCCS_zccsWitnessThreeTwoThreeTwo`,
  `Papers.arxiv_2308_04676.not_le_mul_div_zccsWitnessThreeTwoThreeTwo`: explicit
  $(3, 2, 3, 2)$-ZCCS over $\mathbb{Z}/6\mathbb{Z}$ demonstrating
  $M = 3 > 2 = N \lfloor L / Z \rfloor$.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Section 2):
  - Lemma 2.4 (lines 145–147): `mocs_card_le`.
  - Lemma 2.5 (`\label{15}`, lines 149–152): `zccs_card_mul_le`, `zccs_card_le_div_add`,
    `zccs_card_le_of_eq`, `zccs_card_le_of_one`, `zccs_card_le_of_subcarrier_one`,
    `zccs_card_le_of_two_mul`, `zccs_card_le_of_two_dvd`, `zccsWitnessThreeTwoThreeTwo`,
    `isZCCS_zccsWitnessThreeTwoThreeTwo`, `not_le_mul_div_zccsWitnessThreeTwoThreeTwo`.

## Formalization Notes

* Lemma 2.5 states $M \le N \lfloor L / Z \rfloor$ without assuming $Z \mid L$;
  `zccsWitnessThreeTwoThreeTwo` refutes this unrestricted inequality at $(6, 3, 2, 3, 2)$, while
  `zccs_card_mul_le` proves $M Z \le N (L + Z - 1)$ unconditionally. See
  `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

section LinearAlgebraHelpers

private def cdot {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ℂ :=
  ∑ p : ι, x p * star (y p)

private lemma cdot_def {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    cdot x y = ∑ p : ι, x p * star (y p) := rfl

private lemma cdot_sum_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : κ → ℂ) (x : κ → (ι → ℂ)) (y : ι → ℂ) :
    cdot (∑ i : κ, a i • x i) y = ∑ i : κ, a i * cdot (x i) y := by
  simp_rw [cdot_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private lemma cdot_sum_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℂ) (b : κ → ℂ) (y : κ → (ι → ℂ)) :
    cdot x (∑ j : κ, b j • y j) = ∑ j : κ, star (b j) * cdot x (y j) := by
  simp_rw [cdot_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private lemma eq_zero_of_cdot_self_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℂ}
    (hx : cdot x x = 0) : x = 0 := by
  have hreal : (∑ p : ι, ‖x p‖ ^ 2 : ℝ) = 0 := by
    rw [← Complex.ofReal_eq_zero]
    push_cast
    rw [← hx, cdot_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hmul : x p * star (x p) = (‖x p‖ : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      rfl
    exact hmul.symm
  have hsq : ∀ p ∈ (Finset.univ : Finset ι), ‖x p‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ sq_nonneg (‖x p‖))).mp hreal
  ext p
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq p (Finset.mem_univ p)))

private lemma linearIndependent_of_cdot {ι κ : Type*} [Fintype ι] [Finite κ]
    (v : κ → (ι → ℂ)) (c : ℂ) (hc : c ≠ 0)
    (hdiag : ∀ i : κ, cdot (v i) (v i) = c)
    (hoff : ∀ i j : κ, i ≠ j → cdot (v i) (v j) = 0) :
    LinearIndependent ℂ v := by
  have := Fintype.ofFinite κ
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have h0 : cdot (∑ i : κ, a i • v i) (v j) = 0 := by
    rw [ha]
    simp [cdot_def]
  rw [cdot_sum_left] at h0
  have hsingle : ∑ i : κ, a i * cdot (v i) (v j) = a j * cdot (v j) (v j) := by
    refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)
    rw [hoff i j hij, mul_zero]
  rw [hsingle, hdiag j] at h0
  exact (mul_eq_zero.mp h0).resolve_right hc

private lemma card_le_of_cdot {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : κ → (ι → ℂ)) (c : ℂ) (hc : c ≠ 0)
    (hdiag : ∀ i : κ, cdot (v i) (v i) = c)
    (hoff : ∀ i j : κ, i ≠ j → cdot (v i) (v j) = 0) :
    Fintype.card κ ≤ Fintype.card ι :=
  (Pi.basisFun ℂ ι).card_le_card_of_linearIndependent
    (linearIndependent_of_cdot v c hc hdiag hoff)

end LinearAlgebraHelpers

section MOCSBounds

/-- Suehiro–Hatori bound: any $(M, N, L)$-MOCS with $N \ge 1$ and $L \ge 1$ satisfies $M \le N$. -/
theorem mocs_card_le {q M N L : ℕ} [NeZero q] (hN : 1 ≤ N) (hL : 1 ≤ L)
    {S : Fin M → Fin N → Fin L → ZMod q} (hS : IsMOCS q M N L S) :
    M ≤ N := by
  let v : Fin M → (Fin N → ℂ) := fun i k ↦ ∑ r : Fin L, phaseChar q (S i k r)
  have hdot : ∀ i j : Fin M,
      cdot (v i) (v j) =
        ∑ τ ∈ Finset.Icc (-(L - 1 : ℤ)) (L - 1 : ℤ), setCrossCorr q N L (S i) (S j) τ := by
    intro i j
    rw [cdot_def]
    have hterm : ∀ k : Fin N, v i k * star (v j k) =
        ∑ τ ∈ Finset.Icc (-(L - 1 : ℤ)) (L - 1 : ℤ),
          aperiodicCrossCorr q L (S i k) (S j k) τ :=
      fun k ↦ (sum_aperiodicCrossCorr_Ioo (S i k) (S j k) hL).symm
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [setCrossCorr_def]
  have hc : ((N : ℂ) * (L : ℂ)) ≠ 0 := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hN0 hL0
  have hS' := isMOCS_iff.mp hS
  have hdiag : ∀ i : Fin M, cdot (v i) (v i) = (N : ℂ) * (L : ℂ) := by
    intro i
    rw [hdot i i]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(L - 1 : ℤ)) (L - 1 : ℤ) := by
      rw [Finset.mem_Icc]
      omega
    have hsingle : ∑ τ ∈ Finset.Icc (-(L - 1 : ℤ)) (L - 1 : ℤ),
        setCrossCorr q N L (S i) (S i) τ = setCrossCorr q N L (S i) (S i) 0 := by
      refine Finset.sum_eq_single 0 (fun τ hτ hne ↦ ?_) (fun h0 ↦ absurd h0mem h0)
      rw [Finset.mem_Icc] at hτ
      have hle : |τ| ≤ (L : ℤ) - 1 := abs_le.mpr hτ
      rw [← setAutoCorr_def]
      exact isGolayComplementarySet_iff.mp (hS'.1 i) τ hne hle
    rw [hsingle, ← setAutoCorr_def, setAutoCorr_zero]
  have hoff : ∀ i j : Fin M, i ≠ j → cdot (v i) (v j) = 0 := by
    intro i j hij
    rw [hdot i j]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    rw [Finset.mem_Icc] at hτ
    exact hS'.2 i j hij τ (abs_le.mpr hτ)
  have hcard := card_le_of_cdot v ((N : ℂ) * (L : ℂ)) hc hdiag hoff
  simpa using hcard

end MOCSBounds

section ZCCSBounds

/-- General shift-embedding bound: any $(M, N, L, Z)$-ZCCS with $N \ge 1$ and $1 \le Z \le L$
satisfies $M Z \le N (L + Z - 1)$. -/
theorem zccs_card_mul_le {q M N L Z : ℕ} [NeZero q] (hN : 1 ≤ N) (hZ : 1 ≤ Z) (hZL : Z ≤ L)
    {S : Fin M → Fin N → Fin L → ZMod q} (hS : IsZCCS q M N L Z S) :
    M * Z ≤ N * (L + Z - 1) := by
  let v : (Fin M × Fin Z) → ((Fin N × Fin (L + Z - 1)) → ℂ) := fun ⟨i, s⟩ ⟨k, t⟩ ↦
    if h : s.val ≤ t.val ∧ t.val - s.val < L then
      phaseChar q (S i k ⟨t.val - s.val, h.2⟩)
    else 0
  have hdot : ∀ a b : Fin M × Fin Z,
      cdot (v a) (v b) = setCrossCorr q N L (S a.1) (S b.1) ((a.2.val : ℤ) - (b.2.val : ℤ)) := by
    rintro ⟨i, s⟩ ⟨j, s'⟩
    rw [cdot_def, Fintype.sum_prod_type, setCrossCorr_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [aperiodicCrossCorr_def]
    let T := (Finset.univ : Finset (Fin (L + Z - 1))).filter
      (fun t ↦ (s.val ≤ t.val ∧ t.val - s.val < L) ∧ (s'.val ≤ t.val ∧ t.val - s'.val < L))
    let R := (Finset.univ : Finset (Fin L × Fin L)).filter
      (fun r ↦ (r.2 : ℤ) - (r.1 : ℤ) = (s.val : ℤ) - (s'.val : ℤ))
    have hsupp : ∑ t : Fin (L + Z - 1), v (i, s) (k, t) * star (v (j, s') (k, t)) =
        ∑ t ∈ T, v (i, s) (k, t) * star (v (j, s') (k, t)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht ↦ ?_
      rw [Finset.mem_filter] at ht
      have hnot : ¬((s.val ≤ t.val ∧ t.val - s.val < L) ∧
          (s'.val ≤ t.val ∧ t.val - s'.val < L)) := fun h ↦ ht ⟨Finset.mem_univ _, h⟩
      dsimp only [v]
      by_cases h1 : s.val ≤ t.val ∧ t.val - s.val < L
      · have h2 : ¬(s'.val ≤ t.val ∧ t.val - s'.val < L) := fun h2 ↦ hnot ⟨h1, h2⟩
        rw [dite_eq_right h2, star_zero, mul_zero]
      · rw [dite_eq_right h1, zero_mul]
    rw [hsupp]
    refine Finset.sum_bij
      (fun t ht ↦
        (⟨t.val - s.val, (Finset.mem_filter.mp ht).2.1.2⟩,
         ⟨t.val - s'.val, (Finset.mem_filter.mp ht).2.2.2⟩))
      ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      rcases ht with ⟨_, ⟨hs1, _⟩, ⟨hs2, _⟩⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp
      omega
    · intro t₁ ht₁ t₂ ht₂ h
      rw [Finset.mem_filter] at ht₁ ht₂
      have hfst : t₁.val - s.val = t₂.val - s.val := congrArg (fun x ↦ x.1.val) h
      have hs1 := ht₁.2.1.1
      have hs2 := ht₂.2.1.1
      exact Fin.ext (by omega)
    · rintro ⟨r₁, r₂⟩ hr
      rw [Finset.mem_filter] at hr
      rcases hr with ⟨_, hdiff⟩
      dsimp at hdiff
      have hsum_eq : r₁.val + s.val = r₂.val + s'.val := by omega
      have hlt : r₁.val + s.val < L + Z - 1 := by
        have hr1 := r₁.isLt
        have hs := s.isLt
        omega
      let t : Fin (L + Z - 1) := ⟨r₁.val + s.val, hlt⟩
      have ht_mem : t ∈ T := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ⟨by dsimp [t]; omega, ?_⟩, ⟨by dsimp [t]; omega, ?_⟩⟩
        · have : t.val - s.val = r₁.val := by dsimp [t]; omega
          rw [this]; exact r₁.isLt
        · have : t.val - s'.val = r₂.val := by dsimp [t]; omega
          rw [this]; exact r₂.isLt
      refine ⟨t, ht_mem, ?_⟩
      ext
      · dsimp [t]; omega
      · dsimp [t]; omega
    · intro t ht
      rw [Finset.mem_filter] at ht
      rcases ht with ⟨_, h1, h2⟩
      dsimp only [v]
      rw [dite_eq_left h1, dite_eq_left h2, star_phaseChar, ← phaseChar_add, sub_eq_add_neg]
  have hc : ((N : ℂ) * (L : ℂ)) ≠ 0 := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hN0 hL0
  have hS' := isZCCS_iff.mp hS
  have hdiag : ∀ a : Fin M × Fin Z, cdot (v a) (v a) = (N : ℂ) * (L : ℂ) := by
    rintro ⟨i, s⟩
    rw [hdot ⟨i, s⟩ ⟨i, s⟩, sub_self]
    have h0lt : |(0 : ℤ)| < Z := by
      rw [abs_zero]
      exact Int.ofNat_lt.mpr hZ
    rw [← setAutoCorr_def]
    exact (hS'.1 i 0 h0lt).1 rfl
  have hoff : ∀ a b : Fin M × Fin Z, a ≠ b → cdot (v a) (v b) = 0 := by
    rintro ⟨i, s⟩ ⟨j, s'⟩ hab
    rw [hdot ⟨i, s⟩ ⟨j, s'⟩]
    have hlt : |(s.val : ℤ) - (s'.val : ℤ)| < Z := by
      have hs := s.isLt
      have hs' := s'.isLt
      rw [abs_lt]
      omega
    by_cases hij : i = j
    · subst hij
      have hss' : s ≠ s' := fun h ↦ hab (congrArg (Prod.mk i) h)
      have hne : (s.val : ℤ) - (s'.val : ℤ) ≠ 0 := by
        intro h0
        apply hss'
        exact Fin.ext (by omega)
      rw [← setAutoCorr_def]
      exact (hS'.1 i ((s.val : ℤ) - (s'.val : ℤ)) hlt).2 hne
    · exact hS'.2 i j hij ((s.val : ℤ) - (s'.val : ℤ)) hlt
  have hcard := card_le_of_cdot v ((N : ℂ) * (L : ℂ)) hc hdiag hoff
  simpa [Fintype.card_prod] using hcard

/-- Integer-division form of the shift bound: $M \le N(L + Z - 1) / Z$. -/
theorem zccs_card_le_div_add {q M N L Z : ℕ} [NeZero q] (hN : 1 ≤ N) (hZ : 1 ≤ Z) (hZL : Z ≤ L)
    {S : Fin M → Fin N → Fin L → ZMod q} (hS : IsZCCS q M N L Z S) :
    M ≤ N * (L + Z - 1) / Z :=
  (Nat.le_div_iff_mul_le hZ).mpr (zccs_card_mul_le hN hZ hZL hS)

/-- When $Z = L$, an $(M, N, L, L)$-ZCCS is an $(M, N, L)$-MOCS and satisfies $M \le N$. -/
theorem zccs_card_le_of_eq {q M N L : ℕ} [NeZero q] (hN : 1 ≤ N) (hL : 1 ≤ L)
    {S : Fin M → Fin N → Fin L → ZMod q} (hS : IsZCCS q M N L L S) :
    M ≤ N :=
  mocs_card_le hN hL (isZCCS_self_iff_isMOCS.mp hS)

/-- When $Z = 1$, an $(M, N, L, 1)$-ZCCS satisfies $M \le N L$. -/
theorem zccs_card_le_of_one {q M N L : ℕ} [NeZero q] (hN : 1 ≤ N) (hL : 1 ≤ L)
    {S : Fin M → Fin N → Fin L → ZMod q} (hS : IsZCCS q M N L 1 S) :
    M ≤ N * L := by
  have h := zccs_card_mul_le hN (le_refl 1) hL hS
  simpa using h

/-- Single-subcarrier bound: when $N = 1$ and $Z \mid L$, an $(M, 1, L, Z)$-ZCCS satisfies
$M \le L / Z$. -/
theorem zccs_card_le_of_subcarrier_one {q M L Z : ℕ} [NeZero q] (hZ : 1 ≤ Z) (hL : 1 ≤ L)
    (hdvd : Z ∣ L) {S : Fin M → Fin 1 → Fin L → ZMod q} (hS : IsZCCS q M 1 L Z S) :
    M ≤ L / Z := by
  rcases hdvd with ⟨K, rfl⟩
  have hZL : Z ≤ Z * K := by
    by_cases hK : K = 0
    · subst hK; simp at hL
    · exact Nat.le_mul_of_pos_right Z (Nat.pos_of_ne_zero hK)
  have hmul := zccs_card_mul_le (le_refl 1) hZ hZL hS
  have hdiv : (Z * K) / Z = K := Nat.mul_div_cancel_left K hZ
  rw [hdiv]
  have hcomm : K * Z = Z * K := mul_comm K Z
  have hlt : M * Z < (K + 1) * Z := by
    rw [Nat.succ_mul]
    omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)

/-- Even-length bound for $Z = 2$: any $(M, N, 2K, 2)$-ZCCS with $N, K \ge 1$ satisfies
$M \le N K$. -/
theorem zccs_card_le_of_two_mul {q M N K : ℕ} [NeZero q] (hN : 1 ≤ N) (hK : 1 ≤ K)
    {S : Fin M → Fin N → Fin (2 * K) → ZMod q} (hS : IsZCCS q M N (2 * K) 2 S) :
    M ≤ N * K := by
  let W := (Fin N × Fin (2 * K)) → ℂ
  let H := (Fin N × Fin K) → ℂ
  let v : Fin M → W := fun i p ↦ phaseChar q (S i p.1 p.2)
  have hdot_v : ∀ i j : Fin M,
      cdot (v i) (v j) = setCrossCorr q N (2 * K) (S i) (S j) 0 := by
    intro i j
    rw [cdot_def, Fintype.sum_prod_type, setCrossCorr_zero]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [v]
    rw [star_phaseChar, ← phaseChar_add, sub_eq_add_neg]
  have hc : ((N : ℂ) * ((2 * K : ℕ) : ℂ)) ≠ 0 := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hK0 : ((2 * K : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hN0 hK0
  have hv : LinearIndependent ℂ v := by
    refine linearIndependent_of_cdot v ((N : ℂ) * ((2 * K : ℕ) : ℂ)) hc ?_ ?_
    · intro i
      rw [hdot_v i i, ← setAutoCorr_def, setAutoCorr_zero]
    · intro i j hij
      rw [hdot_v i j]
      exact (isZCCS_iff.mp hS).2 i j hij 0 (by decide)
  let V : Submodule ℂ W := Submodule.span ℂ (Set.range v)
  let bV : Module.Basis (Fin M) ℂ V := Module.Basis.span hv
  have hdimV : Module.finrank ℂ V = M := by
    rw [Module.finrank_eq_card_basis bV, Fintype.card_fin]
  let P₀ : W →ₗ[ℂ] H :=
    { toFun := fun w p ↦ w (p.1, ⟨2 * p.2.val, by omega⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let P₁ : W →ₗ[ℂ] H :=
    { toFun := fun w p ↦ w (p.1, ⟨2 * p.2.val + 1, by omega⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f₀ : V →ₗ[ℂ] H := P₀.domRestrict V
  let K₀ : Submodule ℂ V := LinearMap.ker f₀
  let f₁ : K₀ →ₗ[ℂ] H := (P₁.comp V.subtype).domRestrict K₀
  have hf₁_inj : Function.Injective f₁ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hu0 : P₀ u.1.1 = 0 := by
      have hmem : u.1 ∈ K₀ := u.2
      rw [LinearMap.mem_ker] at hmem
      exact hmem
    have hu1 : P₁ u.1.1 = 0 := hu
    ext ⟨k, r⟩
    have hr2 : r.val = 2 * (r.val / 2) + r.val % 2 := (Nat.div_add_mod r.val 2).symm
    have hdivK : r.val / 2 < K := Nat.div_lt_of_lt_mul (by omega)
    let e : Fin K := ⟨r.val / 2, hdivK⟩
    rcases Nat.mod_two_eq_zero_or_one r.val with hmod | hmod
    · have hr_eq : r = ⟨2 * e.val, by omega⟩ := Fin.ext (by dsimp [e]; omega)
      have hp0 := congrFun hu0 (k, e)
      change u.1.1 (k, ⟨2 * e.val, _⟩) = 0 at hp0
      rw [← hr_eq] at hp0
      exact hp0
    · have hr_eq : r = ⟨2 * e.val + 1, by omega⟩ := Fin.ext (by dsimp [e]; omega)
      have hp1 := congrFun hu1 (k, e)
      change u.1.1 (k, ⟨2 * e.val + 1, _⟩) = 0 at hp1
      rw [← hr_eq] at hp1
      exact hp1
  let shiftDot : W → W → ℂ := fun w u ↦
    ∑ k : Fin N, ∑ r ∈ Finset.range (2 * K - 1),
      if h : r + 1 < 2 * K then
        w (k, ⟨r, by omega⟩) * star (u (k, ⟨r + 1, h⟩))
      else 0
  have hshift_eq : ∀ w u : W, P₀ u = 0 → cdot (P₀ w) (P₁ u) = shiftDot w u := by
    intro w u hu0
    rw [cdot_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit : ∑ r ∈ Finset.range (2 * K - 1),
        (if h : r + 1 < 2 * K then
          w (k, ⟨r, by omega⟩) * star (u (k, ⟨r + 1, h⟩))
        else 0) =
        (∑ r ∈ (Finset.range (2 * K - 1)).filter (fun r ↦ r % 2 = 0),
          if h : r + 1 < 2 * K then
            w (k, ⟨r, by omega⟩) * star (u (k, ⟨r + 1, h⟩))
          else 0) +
        (∑ r ∈ (Finset.range (2 * K - 1)).filter (fun r ↦ r % 2 ≠ 0),
          if h : r + 1 < 2 * K then
            w (k, ⟨r, by omega⟩) * star (u (k, ⟨r + 1, h⟩))
          else 0) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range (2 * K - 1))
        (fun r ↦ r % 2 = 0) _).symm
    have hodd0 : ∑ r ∈ (Finset.range (2 * K - 1)).filter (fun r ↦ r % 2 ≠ 0),
        (if h : r + 1 < 2 * K then
          w (k, ⟨r, by omega⟩) * star (u (k, ⟨r + 1, h⟩))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hr
      split_ifs with hlt
      · have hmod1 : r % 2 = 1 := by omega
        have hdiv_lt : r / 2 + 1 < K := by omega
        let e : Fin K := ⟨r / 2 + 1, hdiv_lt⟩
        have hr_eq : (⟨r + 1, hlt⟩ : Fin (2 * K)) = ⟨2 * e.val, by omega⟩ :=
          Fin.ext (by dsimp [e]; omega)
        have hp0 := congrFun hu0 (k, e)
        change u (k, ⟨2 * e.val, _⟩) = 0 at hp0
        rw [← hr_eq] at hp0
        rw [hp0, star_zero, mul_zero]
      · rfl
    rw [hsplit, hodd0, add_zero]
    refine Finset.sum_bij (fun e _ ↦ 2 * e.val) ?_ ?_ ?_ ?_
    · intro e _
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro e₁ _ e₂ _ h
      exact Fin.ext (by omega)
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨⟨r / 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro e _
      have hlt : 2 * e.val + 1 < 2 * K := by omega
      rw [dite_eq_left hlt]
      rfl
  have hshift_v : ∀ i j : Fin M, shiftDot (v i) (v j) = 0 := by
    intro i j
    have hcorr : shiftDot (v i) (v j) = setCrossCorr q N (2 * K) (S i) (S j) 1 := by
      rw [setCrossCorr_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [aperiodicCrossCorr_of_nonneg (S i k) (S j k) (by decide)]
      change (∑ r ∈ Finset.range (2 * K - 1),
        if h : r + 1 < 2 * K then v i (k, ⟨r, by omega⟩) * star (v j (k, ⟨r + 1, h⟩)) else 0) =
        ∑ r ∈ Finset.range (2 * K - 1),
          if h : r + 1 < 2 * K then
            phaseChar q (S i k ⟨r, by omega⟩ - S j k ⟨r + 1, h⟩)
          else 0
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hlt : r + 1 < 2 * K
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        dsimp only [v]
        rw [star_phaseChar, ← phaseChar_add, sub_eq_add_neg]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
    rw [hcorr]
    by_cases hij : i = j
    · subst hij
      rw [← setAutoCorr_def]
      exact ((isZCCS_iff.mp hS).1 i 1 (by decide)).2 one_ne_zero
    · exact (isZCCS_iff.mp hS).2 i j hij 1 (by decide)
  have hdisj : Disjoint (LinearMap.range f₀) (LinearMap.range f₁) := by
    rw [disjoint_iff]
    ext z
    simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_bot]
    refine ⟨?_, fun hz ↦ by rw [hz]; exact ⟨⟨0, map_zero f₀⟩, ⟨0, map_zero f₁⟩⟩⟩
    rintro ⟨⟨⟨w, hw⟩, rfl⟩, ⟨⟨⟨u, hu⟩, hu_ker⟩, hu_eq⟩⟩
    have hu0 : P₀ u = 0 := hu_ker
    have hzw : f₀ ⟨w, hw⟩ = P₀ w := rfl
    have hzu : P₁ u = P₀ w := by
      have h1 : f₁ ⟨⟨u, hu⟩, hu_ker⟩ = P₁ u := rfl
      rw [← h1, hu_eq, hzw]
    rw [hzw]
    apply eq_zero_of_cdot_self_eq_zero
    conv_lhs => rhs; rw [← hzu]
    rw [hshift_eq w u hu0]
    have hw_exp : w = ∑ i : Fin M, bV.repr ⟨w, hw⟩ i • v i := by
      have h := congrArg V.subtype (bV.sum_repr ⟨w, hw⟩).symm
      rw [map_sum] at h
      refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [map_smul, Submodule.coe_subtype, Module.Basis.span_apply]
    have hu_exp : u = ∑ j : Fin M, bV.repr ⟨u, hu⟩ j • v j := by
      have h := congrArg V.subtype (bV.sum_repr ⟨u, hu⟩).symm
      rw [map_sum] at h
      refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [map_smul, Submodule.coe_subtype, Module.Basis.span_apply]
    have hw_app : ∀ p, w p = ∑ i : Fin M, bV.repr ⟨w, hw⟩ i * v i p := by
      intro p
      conv_lhs => rw [hw_exp]
      rw [Finset.sum_apply]
      rfl
    have hu_app : ∀ p, u p = ∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j p := by
      intro p
      conv_lhs => rw [hu_exp]
      rw [Finset.sum_apply]
      rfl
    dsimp only [shiftDot]
    simp_rw [hw_app, hu_app]
    have hlin1 : ∀ i : Fin M,
        (∑ k : Fin N, ∑ r ∈ Finset.range (2 * K - 1),
          if h : r + 1 < 2 * K then
            (bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
              star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
          else 0) =
        bV.repr ⟨w, hw⟩ i * ∑ j : Fin M, star (bV.repr ⟨u, hu⟩ j) * shiftDot (v i) (v j) := by
      intro i
      rw [Finset.mul_sum]
      have hswap : (∑ k : Fin N, ∑ r ∈ Finset.range (2 * K - 1),
          if h : r + 1 < 2 * K then
            (bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
              star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
          else 0) =
          ∑ j : Fin M, bV.repr ⟨w, hw⟩ i * (star (bV.repr ⟨u, hu⟩ j) *
            ∑ k : Fin N, ∑ r ∈ Finset.range (2 * K - 1),
              if h : r + 1 < 2 * K then
                v i (k, ⟨r, by omega⟩) * star (v j (k, ⟨r + 1, h⟩))
              else 0) := by
        have hterm : ∀ (k : Fin N) (r : ℕ) (hr : r < 2 * K - 1),
            (if h : r + 1 < 2 * K then
              (bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
                star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
            else 0) =
            ∑ j : Fin M, bV.repr ⟨w, hw⟩ i * (star (bV.repr ⟨u, hu⟩ j) *
              if h : r + 1 < 2 * K then
                v i (k, ⟨r, by omega⟩) * star (v j (k, ⟨r + 1, h⟩))
              else 0) := by
          intro k r _
          split_ifs with hlt
          · rw [star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [star_mul']
            ring
          · symm
            exact Finset.sum_eq_zero fun _ _ ↦ by rw [mul_zero, mul_zero]
        have hcongr1 : (∑ k : Fin N, ∑ r ∈ Finset.range (2 * K - 1),
            if h : r + 1 < 2 * K then
              (bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
                star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
            else 0) =
            ∑ k : Fin N, ∑ r ∈ Finset.range (2 * K - 1),
              ∑ j : Fin M, bV.repr ⟨w, hw⟩ i * (star (bV.repr ⟨u, hu⟩ j) *
                if h : r + 1 < 2 * K then
                  v i (k, ⟨r, by omega⟩) * star (v j (k, ⟨r + 1, h⟩))
                else 0) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r hr ↦
            hterm k r (Finset.mem_range.mp hr)
        rw [hcongr1]
        have hcomm1 : ∀ k : Fin N,
            (∑ r ∈ Finset.range (2 * K - 1), ∑ j : Fin M,
              bV.repr ⟨w, hw⟩ i * (star (bV.repr ⟨u, hu⟩ j) *
                if h : r + 1 < 2 * K then
                  v i (k, ⟨r, by omega⟩) * star (v j (k, ⟨r + 1, h⟩))
                else 0)) =
            ∑ j : Fin M, ∑ r ∈ Finset.range (2 * K - 1),
              bV.repr ⟨w, hw⟩ i * (star (bV.repr ⟨u, hu⟩ j) *
                if h : r + 1 < 2 * K then
                  v i (k, ⟨r, by omega⟩) * star (v j (k, ⟨r + 1, h⟩))
                else 0) :=
          fun _ ↦ Finset.sum_comm
        simp_rw [hcomm1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
      exact hswap
    have houter : (∑ k : Fin N, ∑ r ∈ Finset.range (2 * K - 1),
        if h : r + 1 < 2 * K then
          (∑ i : Fin M, bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
            star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
        else 0) =
        ∑ i : Fin M, ∑ k : Fin N, ∑ r ∈ Finset.range (2 * K - 1),
          if h : r + 1 < 2 * K then
            (bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
              star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
          else 0 := by
      have hterm : ∀ (k : Fin N) (r : ℕ) (hr : r < 2 * K - 1),
          (if h : r + 1 < 2 * K then
            (∑ i : Fin M, bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
              star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
          else 0) =
          ∑ i : Fin M,
            if h : r + 1 < 2 * K then
              (bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
                star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
            else 0 := by
        intro k r _
        split_ifs with hlt
        · exact Finset.sum_mul _ _ _
        · symm
          exact Finset.sum_const_zero
      have hcongr2 : (∑ k : Fin N, ∑ r ∈ Finset.range (2 * K - 1),
          if h : r + 1 < 2 * K then
            (∑ i : Fin M, bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
              star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
          else 0) =
          ∑ k : Fin N, ∑ r ∈ Finset.range (2 * K - 1),
            ∑ i : Fin M,
              if h : r + 1 < 2 * K then
                (bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
                  star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
              else 0 :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r hr ↦
          hterm k r (Finset.mem_range.mp hr)
      rw [hcongr2]
      have hcomm2 : ∀ k : Fin N,
          (∑ r ∈ Finset.range (2 * K - 1), ∑ i : Fin M,
            if h : r + 1 < 2 * K then
              (bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
                star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
            else 0) =
          ∑ i : Fin M, ∑ r ∈ Finset.range (2 * K - 1),
            if h : r + 1 < 2 * K then
              (bV.repr ⟨w, hw⟩ i * v i (k, ⟨r, by omega⟩)) *
                star (∑ j : Fin M, bV.repr ⟨u, hu⟩ j * v j (k, ⟨r + 1, h⟩))
            else 0 :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hcomm2]
      exact Finset.sum_comm
    rw [houter]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hlin1 i]
    have hinner : ∑ j : Fin M, star (bV.repr ⟨u, hu⟩ j) * shiftDot (v i) (v j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hshift_v i j, mul_zero]
    rw [hinner, mul_zero]
  have hsum_le : Module.finrank ℂ (LinearMap.range f₀) + Module.finrank ℂ (LinearMap.range f₁) ≤
      Module.finrank ℂ H :=
    Submodule.finrank_add_finrank_le_of_disjoint hdisj
  have hrk : Module.finrank ℂ (LinearMap.range f₀) + Module.finrank ℂ K₀ = M := by
    rw [← hdimV]
    exact LinearMap.finrank_range_add_finrank_ker f₀
  have hr1 : Module.finrank ℂ (LinearMap.range f₁) = Module.finrank ℂ K₀ :=
    LinearMap.finrank_range_of_inj hf₁_inj
  have hdimH : Module.finrank ℂ H = N * K := by
    change Module.finrank ℂ ((Fin N × Fin K) → ℂ) = N * K
    rw [Module.finrank_pi_fintype]
    simp
  omega

/-- Divisibility form for $Z = 2$: any $(M, N, L, 2)$-ZCCS with $2 \mid L$ and $N, L \ge 1$
satisfies $M \le N (L / 2)$. -/
theorem zccs_card_le_of_two_dvd {q M N L : ℕ} [NeZero q] (hN : 1 ≤ N) (hL : 1 ≤ L)
    (hdvd : 2 ∣ L) {S : Fin M → Fin N → Fin L → ZMod q} (hS : IsZCCS q M N L 2 S) :
    M ≤ N * (L / 2) := by
  rcases hdvd with ⟨K, rfl⟩
  have hK : 1 ≤ K := by omega
  have hdiv : (2 * K) / 2 = K := Nat.mul_div_cancel_left K (by decide)
  rw [hdiv]
  exact zccs_card_le_of_two_mul hN hK hS

end ZCCSBounds

section Counterexample

/-- Explicit senary $(3, 2, 3, 2)$-ZCCS over $\mathbb{Z}/6\mathbb{Z}$ with $M = 3 > 2 =
N \lfloor L / Z \rfloor$. -/
def zccsWitnessThreeTwoThreeTwo : Fin 3 → Fin 2 → Fin 3 → ZMod 6
  | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 3
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 4
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩ => 4
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 5
  | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 4

/-- `zccsWitnessThreeTwoThreeTwo` is a valid $(3, 2, 3, 2)$-ZCCS over $\mathbb{Z}/6\mathbb{Z}$. -/
theorem isZCCS_zccsWitnessThreeTwoThreeTwo :
    IsZCCS 6 3 2 3 2 zccsWitnessThreeTwoThreeTwo := by
  let ω : ℂ := phaseChar 6 2
  have hω2 : ω ^ 2 = phaseChar 6 4 := by
    have h22 : (2 + 2 : ZMod 6) = 4 := by decide
    rw [sq, ← phaseChar_add, h22]
  have hω3 : ω ^ 3 = 1 := by
    have h : ω ^ 3 = phaseChar 6 (2 + 2 + 2) := by
      rw [pow_succ, pow_succ, pow_one, phaseChar_add, phaseChar_add]
    have h0 : (2 + 2 + 2 : ZMod 6) = 0 := by decide
    rw [h, h0, phaseChar_zero]
  have hωne : ω - 1 ≠ 0 := by
    intro h
    have h1 : ω = 1 := sub_eq_zero.mp h
    rw [phaseChar_eq_one_iff] at h1
    exact absurd h1 (by decide)
  have hcube : 1 + ω + ω ^ 2 = 0 := by
    have hmul : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
      calc
        (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [hω3]
        _ = 0 := sub_self 1
    exact (mul_eq_zero.mp hmul).resolve_left hωne
  refine IsZCCS.of_nonneg ?_ ?_
  · intro i j hij
    rw [setCrossCorr_zero, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change (phaseChar 6 (0 - 0) + phaseChar 6 (0 - 4) + phaseChar 6 (0 - 2)) +
          (phaseChar 6 (0 - 0) + phaseChar 6 (3 - 1) + phaseChar 6 (0 - 2)) = 0
      have h00 : (0 - 0 : ZMod 6) = 0 := by decide
      have h04 : (0 - 4 : ZMod 6) = 2 := by decide
      have h02 : (0 - 2 : ZMod 6) = 4 := by decide
      have h31 : (3 - 1 : ZMod 6) = 2 := by decide
      rw [h00, h04, h02, h31, phaseChar_zero, ← hω2]
      change (1 + ω + ω ^ 2) + (1 + ω + ω ^ 2) = 0
      rw [hcube, add_zero]
    · change (phaseChar 6 (0 - 0) + phaseChar 6 (0 - 2) + phaseChar 6 (0 - 4)) +
          (phaseChar 6 (0 - 0) + phaseChar 6 (3 - 5) + phaseChar 6 (0 - 4)) = 0
      have h00 : (0 - 0 : ZMod 6) = 0 := by decide
      have h02 : (0 - 2 : ZMod 6) = 4 := by decide
      have h04 : (0 - 4 : ZMod 6) = 2 := by decide
      have h35 : (3 - 5 : ZMod 6) = 4 := by decide
      rw [h00, h02, h04, h35, phaseChar_zero, ← hω2]
      linear_combination 2 * hcube
    · change (phaseChar 6 (0 - 0) + phaseChar 6 (4 - 0) + phaseChar 6 (2 - 0)) +
          (phaseChar 6 (0 - 0) + phaseChar 6 (1 - 3) + phaseChar 6 (2 - 0)) = 0
      have h00 : (0 - 0 : ZMod 6) = 0 := by decide
      have h40 : (4 - 0 : ZMod 6) = 4 := by decide
      have h20 : (2 - 0 : ZMod 6) = 2 := by decide
      have h13 : (1 - 3 : ZMod 6) = 4 := by decide
      rw [h00, h40, h20, h13, phaseChar_zero, ← hω2]
      linear_combination 2 * hcube
    · exact absurd rfl hij
    · change (phaseChar 6 (0 - 0) + phaseChar 6 (4 - 2) + phaseChar 6 (2 - 4)) +
          (phaseChar 6 (0 - 0) + phaseChar 6 (1 - 5) + phaseChar 6 (2 - 4)) = 0
      have h00 : (0 - 0 : ZMod 6) = 0 := by decide
      have h42 : (4 - 2 : ZMod 6) = 2 := by decide
      have h24 : (2 - 4 : ZMod 6) = 4 := by decide
      have h15 : (1 - 5 : ZMod 6) = 2 := by decide
      rw [h00, h42, h24, h15, phaseChar_zero, ← hω2]
      linear_combination 2 * hcube
    · change (phaseChar 6 (0 - 0) + phaseChar 6 (2 - 0) + phaseChar 6 (4 - 0)) +
          (phaseChar 6 (0 - 0) + phaseChar 6 (5 - 3) + phaseChar 6 (4 - 0)) = 0
      have h00 : (0 - 0 : ZMod 6) = 0 := by decide
      have h20 : (2 - 0 : ZMod 6) = 2 := by decide
      have h40 : (4 - 0 : ZMod 6) = 4 := by decide
      have h53 : (5 - 3 : ZMod 6) = 2 := by decide
      rw [h00, h20, h40, h53, phaseChar_zero, ← hω2]
      linear_combination 2 * hcube
    · change (phaseChar 6 (0 - 0) + phaseChar 6 (2 - 4) + phaseChar 6 (4 - 2)) +
          (phaseChar 6 (0 - 0) + phaseChar 6 (5 - 1) + phaseChar 6 (4 - 2)) = 0
      have h00 : (0 - 0 : ZMod 6) = 0 := by decide
      have h24 : (2 - 4 : ZMod 6) = 4 := by decide
      have h42 : (4 - 2 : ZMod 6) = 2 := by decide
      have h51 : (5 - 1 : ZMod 6) = 4 := by decide
      rw [h00, h24, h42, h51, phaseChar_zero, ← hω2]
      linear_combination 2 * hcube
    · exact absurd rfl hij
  · intro i j τ hτ0 hτ2
    have hτ1 : τ = 1 := by omega
    subst hτ1
    rw [setCrossCorr_def, Fin.sum_univ_two]
    have hacc : ∀ a b : Fin 3 → ZMod 6,
        aperiodicCrossCorr 6 3 a b 1 =
          phaseChar 6 (a 0 - b 1) + phaseChar 6 (a 1 - b 2) := by
      intro a b
      rw [aperiodicCrossCorr_of_nonneg a b (by decide)]
      change (∑ r ∈ Finset.range 2,
        if h : r + 1 < 3 then phaseChar 6 (a ⟨r, by omega⟩ - b ⟨r + 1, h⟩) else 0) = _
      rw [Finset.sum_range_succ, Finset.sum_range_one,
        dite_eq_left (by decide), dite_eq_left (by decide)]
      rfl
    rw [hacc, hacc]
    have hsub : ∀ k : Fin 2,
        zccsWitnessThreeTwoThreeTwo i 1 k.castSucc - zccsWitnessThreeTwoThreeTwo j 1 k.succ =
          (zccsWitnessThreeTwoThreeTwo i 0 k.castSucc - zccsWitnessThreeTwoThreeTwo j 0 k.succ) +
            3 := by
      intro k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
    have hs0 := hsub 0
    have hs1 := hsub 1
    change zccsWitnessThreeTwoThreeTwo i 1 0 - zccsWitnessThreeTwoThreeTwo j 1 1 =
      (zccsWitnessThreeTwoThreeTwo i 0 0 - zccsWitnessThreeTwoThreeTwo j 0 1) + 3 at hs0
    change zccsWitnessThreeTwoThreeTwo i 1 1 - zccsWitnessThreeTwoThreeTwo j 1 2 =
      (zccsWitnessThreeTwoThreeTwo i 0 1 - zccsWitnessThreeTwoThreeTwo j 0 2) + 3 at hs1
    change (phaseChar 6 (zccsWitnessThreeTwoThreeTwo i 0 0 - zccsWitnessThreeTwoThreeTwo j 0 1) +
        phaseChar 6 (zccsWitnessThreeTwoThreeTwo i 0 1 - zccsWitnessThreeTwoThreeTwo j 0 2)) +
      (phaseChar 6 (zccsWitnessThreeTwoThreeTwo i 1 0 - zccsWitnessThreeTwoThreeTwo j 1 1) +
        phaseChar 6 (zccsWitnessThreeTwoThreeTwo i 1 1 - zccsWitnessThreeTwoThreeTwo j 1 2)) = 0
    rw [hs0, hs1, phaseChar_add, phaseChar_add, phaseChar_six_three]
    ring

/-- `zccsWitnessThreeTwoThreeTwo` violates `M ≤ N * (L / Z)` (`3 ≤ 2 * (3 / 2) = 2`). -/
theorem not_le_mul_div_zccsWitnessThreeTwoThreeTwo : ¬ (3 ≤ 2 * (3 / 2)) := by
  decide

end Counterexample

end Papers.arxiv_2308_04676
