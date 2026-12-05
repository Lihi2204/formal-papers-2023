module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Valentin Promies, Erika
   Ábrahám, Paul Kobialka, "FMplex: A Novel Method for Solving Linear Real Arithmetic Problems",
   arXiv:2310.00995, https://arxiv.org/abs/2310.00995, DOI: https://doi.org/10.4204/EPTCS.390.2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00995.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith

/-!
# Preliminaries: Farkas' Lemma, Fundamental Theorem of LP, Fourier–Motzkin, and Redundancy

Formalizes Section 2 of *FMplex: A Novel Method for Solving Linear Real Arithmetic Problems*
(`arXiv:2310.00995`):

## Main results

- `satisfiable_iff_rat`: every satisfiable rational linear inequality system admits a rational
  solution (`main.tex:288`).
- `farkas_lemma`: **Theorem 1** (`thm:farkas`, `main.tex:294-297`), reusing
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas.exists_mulVec_le_iff`.
- `fundamental_theorem_linear_programming`: **Theorem 2** (`thm:linearprogramming`,
  `main.tex:300-303`).
- `fmElim_correct`: correctness of Fourier–Motzkin variable elimination (`main.tex:307,346-347`).
- `redundancy_by_construction`: **Lemma 1** (`def:redundancyconstruction`, `main.tex:354-358`).
-/

public section

namespace Papers.arxiv_2310_00995

open Matrix

/-- Every satisfiable rational system `A x ≤ b` has a rational-valued solution (`main.tex:288`). -/
theorem satisfiable_iff_rat {ι : Type*} [Finite ι] {n : ℕ}
    (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ) :
    IsSatisfiable A b ↔ ∃ α : Fin n → ℚ, SatisfiesRat A b α := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [isSatisfiable_iff]
  simp_rw [satisfiesRat_iff_mulVec_le]
  constructor
  · rintro ⟨α, hα⟩
    rw [Matrix.exists_mulVec_le_iff]
    intro f hf hfA
    have hreal : ∀ y : ι → ℝ, 0 ≤ y → y ᵥ* A.map (Rat.cast : ℚ → ℝ) = 0 →
        0 ≤ y ⬝ᵥ fun i => (b i : ℝ) :=
      (Matrix.exists_mulVec_le_iff (A.map (Rat.cast : ℚ → ℝ)) (fun i => (b i : ℝ))).mp
        ⟨α, satisfiesReal_iff_mulVec_le.mp hα⟩
    have hfR : 0 ≤ (fun i => (f i : ℝ)) := fun i => Rat.cast_nonneg.mpr (hf i)
    have hfAR : (fun i => (f i : ℝ)) ᵥ* A.map (Rat.cast : ℚ → ℝ) = 0 := by
      funext k
      have hk := congr_fun hfA k
      simp only [vecMul, dotProduct, map_apply, Pi.zero_apply] at hk ⊢
      exact_mod_cast hk
    have hdot := hreal (fun i => (f i : ℝ)) hfR hfAR
    have hdot' : ((f ⬝ᵥ b : ℚ) : ℝ) = (fun i => (f i : ℝ)) ⬝ᵥ fun i => (b i : ℝ) := by
      simp [dotProduct]
    rw [← hdot'] at hdot
    exact Rat.cast_nonneg.mp hdot
  · rintro ⟨α, hα⟩
    exact ⟨fun k => (α k : ℝ),
      satisfiesReal_of_satisfiesRat (satisfiesRat_iff_mulVec_le.mpr hα)⟩

/-- **Theorem 1 (Farkas' Lemma)** (`thm:farkas`, `main.tex:294-297`):
`A x ≤ b` is satisfiable over `ℝ` iff every nonnegative rational combination `f ≥ 0` with
`f ᵥ* A = 0` satisfies `f ⬝ᵥ b ≥ 0`. Reuses `Matrix.exists_mulVec_le_iff` from `CslibFrontier`. -/
theorem farkas_lemma {ι : Type*} [Fintype ι] {n : ℕ}
    (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ) :
    IsSatisfiable A b ↔ ∀ f : ι → ℚ, 0 ≤ f → f ᵥ* A = 0 → 0 ≤ f ⬝ᵥ b := by
  rw [satisfiable_iff_rat]
  simp_rw [satisfiesRat_iff_mulVec_le]
  exact Matrix.exists_mulVec_le_iff A b

/-- Certificate form of **Theorem 1 (Farkas' Lemma)**: `A x ≤ b` is unsatisfiable iff there
exists `f ≥ 0` with `f ᵥ* A = 0` and `f ⬝ᵥ b < 0`. -/
theorem farkas_lemma_unsat {ι : Type*} [Fintype ι] {n : ℕ}
    (A : Matrix ι (Fin n) ℚ) (b : ι → ℚ) :
    ¬ IsSatisfiable A b ↔ ∃ f : ι → ℚ, 0 ≤ f ∧ f ᵥ* A = 0 ∧ f ⬝ᵥ b < 0 := by
  rw [farkas_lemma]
  push Not
  rfl

/-! ### Fundamental Theorem of Linear Programming (`thm:linearprogramming`) -/

/-- Active (tight) row indices of a rational solution `x` to `A x ≤ b`. -/
private def activeRows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (x : Fin n → ℚ) : Finset (Fin m) :=
  Finset.univ.filter fun i => (A *ᵥ x) i = b i

/-- Rank-nullity helper: `(subMatrix A S).rank + finrank (ker (subMatrix A S).mulVecLin) = n`. -/
private theorem rank_add_finrank_ker_subMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (S : Finset (Fin m)) :
    (subMatrix A S).rank +
      Module.finrank ℚ (LinearMap.ker (subMatrix A S).mulVecLin) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker (subMatrix A S).mulVecLin
  rw [Module.finrank_pi] at h
  simpa [Matrix.rank] using h

/-- Rank-nullity helper for the full matrix `A`. -/
private theorem rank_add_finrank_ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    A.rank + Module.finrank ℚ (LinearMap.ker A.mulVecLin) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi] at h
  simpa [Matrix.rank] using h

/-- Monotonicity of `ker (subMatrix A S).mulVecLin`: larger `S` yields smaller kernel. -/
private theorem ker_subMatrix_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    {S₁ S₂ : Finset (Fin m)} (hsub : S₁ ⊆ S₂) :
    LinearMap.ker (subMatrix A S₂).mulVecLin ≤ LinearMap.ker (subMatrix A S₁).mulVecLin := by
  intro d hd
  rw [LinearMap.mem_ker] at hd ⊢
  funext i
  have hi := congr_fun hd ⟨i.1, hsub i.2⟩
  simpa [mulVecLin_apply, mulVec, dotProduct] using hi

/-- The kernel of `A.mulVecLin` lies inside the kernel of `(subMatrix A S).mulVecLin`. -/
private theorem ker_le_ker_subMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (S : Finset (Fin m)) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker (subMatrix A S).mulVecLin := by
  intro d hd
  rw [LinearMap.mem_ker] at hd ⊢
  funext i
  have hi := congr_fun hd i.1
  simpa [mulVecLin_apply, mulVec, dotProduct] using hi

/-- If `x` is a rational solution of `A x ≤ b` whose tight rows have rank strictly less than
`A.rank`, then we can step to a rational solution with strictly larger tight-row rank. -/
private theorem exists_higher_active_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {x : Fin n → ℚ} (hx : SatisfiesRat A b x)
    (hlt : (subMatrix A (activeRows A b x)).rank < A.rank) :
    ∃ x' : Fin n → ℚ, SatisfiesRat A b x' ∧
      (subMatrix A (activeRows A b x)).rank < (subMatrix A (activeRows A b x')).rank := by
  have hx' : ∀ i : Fin m, (A *ᵥ x) i ≤ b i := satisfiesRat_iff.mp hx
  set S := activeRows A b x
  have hker_le : LinearMap.ker A.mulVecLin ≤ LinearMap.ker (subMatrix A S).mulVecLin :=
    ker_le_ker_subMatrix A S
  have hker_lt : Module.finrank ℚ (LinearMap.ker A.mulVecLin) <
      Module.finrank ℚ (LinearMap.ker (subMatrix A S).mulVecLin) := by
    have h1 := rank_add_finrank_ker A
    have h2 := rank_add_finrank_ker_subMatrix A S
    omega
  have hker_ne : LinearMap.ker A.mulVecLin ≠ LinearMap.ker (subMatrix A S).mulVecLin := by
    intro heq
    rw [heq] at hker_lt
    exact lt_irrefl _ hker_lt
  have hker_ssub : LinearMap.ker A.mulVecLin < LinearMap.ker (subMatrix A S).mulVecLin :=
    lt_of_le_of_ne hker_le hker_ne
  obtain ⟨d₀, hd₀S, hd₀A⟩ := IsConcreteLE.exists_of_lt hker_ssub
  rw [LinearMap.mem_ker] at hd₀S hd₀A
  have hne0 : ∃ i₀ : Fin m, (A *ᵥ d₀) i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hd₀A (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne0
  obtain ⟨d, hdS, hpos_ex⟩ :
      ∃ d : Fin n → ℚ, (∀ i ∈ S, (A *ᵥ d) i = 0) ∧ ∃ i₁ : Fin m, 0 < (A *ᵥ d) i₁ := by
    have hd₀S' : ∀ i ∈ S, (A *ᵥ d₀) i = 0 := fun i hi => by
      have := congr_fun hd₀S ⟨i, hi⟩
      simpa [mulVecLin_apply, mulVec, dotProduct] using this
    rcases lt_or_gt_of_ne hi₀ with hneg | hpos
    · refine ⟨-d₀, fun i hi => by simp [mulVec_neg, hd₀S' i hi], i₀, ?_⟩
      simp [mulVec_neg, hneg]
    · exact ⟨d₀, hd₀S', i₀, hpos⟩
  let P : Finset (Fin m) := Finset.univ.filter fun i => 0 < (A *ᵥ d) i
  have hPne : P.Nonempty := by
    obtain ⟨i₁, hi₁⟩ := hpos_ex
    exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
  obtain ⟨iStar, hiStarP, hiStarMin⟩ :=
    Finset.exists_min_image P (fun i => (b i - (A *ᵥ x) i) / (A *ᵥ d) i) hPne
  have hAd_pos : 0 < (A *ᵥ d) iStar := (Finset.mem_filter.mp hiStarP).2
  set t : ℚ := (b iStar - (A *ᵥ x) iStar) / (A *ᵥ d) iStar
  have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx' iStar)) hAd_pos.le
  set x' : Fin n → ℚ := x + t • d
  have hx'_sat : SatisfiesRat A b x' := by
    rw [satisfiesRat_iff]
    intro i
    change (A *ᵥ (x + t • d)) i ≤ b i
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt ((A *ᵥ d) i) 0 with hle | hgt
    · have hmul : t * (A *ᵥ d) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg hle
      linarith [hx' i]
    · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hmin : t ≤ (b i - (A *ᵥ x) i) / (A *ᵥ d) i := hiStarMin i hiP
      have hmul : t * (A *ᵥ d) i ≤ b i - (A *ᵥ x) i := (le_div_iff₀ hgt).mp hmin
      linarith
  have hsub : S ⊆ activeRows A b x' := by
    intro i hi
    have hxi : (A *ᵥ x) i = b i := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdS i hi,
      mul_zero, add_zero, hxi]
  have hiStar_mem : iStar ∈ activeRows A b x' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : t * (A *ᵥ d) iStar = b iStar - (A *ᵥ x) iStar :=
      div_mul_cancel₀ _ hAd_pos.ne'
    linarith
  have hker_le' : LinearMap.ker (subMatrix A (activeRows A b x')).mulVecLin ≤
      LinearMap.ker (subMatrix A S).mulVecLin := ker_subMatrix_antitone A hsub
  have hd_in_S : d ∈ LinearMap.ker (subMatrix A S).mulVecLin := by
    rw [LinearMap.mem_ker]
    funext i
    simpa [mulVecLin_apply, mulVec, dotProduct] using hdS i.1 i.2
  have hd_not_in_S' : d ∉ LinearMap.ker (subMatrix A (activeRows A b x')).mulVecLin := by
    intro hmem
    rw [LinearMap.mem_ker] at hmem
    have hi := congr_fun hmem ⟨iStar, hiStar_mem⟩
    have h0 : (A *ᵥ d) iStar = 0 := by
      simpa [mulVecLin_apply, mulVec, dotProduct] using hi
    linarith
  have hker_lt' : LinearMap.ker (subMatrix A (activeRows A b x')).mulVecLin <
      LinearMap.ker (subMatrix A S).mulVecLin :=
    lt_of_le_of_ne hker_le' fun heq => hd_not_in_S' (heq ▸ hd_in_S)
  have hfinrank_lt : Module.finrank ℚ (LinearMap.ker (subMatrix A (activeRows A b x')).mulVecLin) <
      Module.finrank ℚ (LinearMap.ker (subMatrix A S).mulVecLin) :=
    Submodule.finrank_lt_finrank_of_lt hker_lt'
  have h1 := rank_add_finrank_ker_subMatrix A S
  have h2 := rank_add_finrank_ker_subMatrix A (activeRows A b x')
  exact ⟨x', hx'_sat, by omega⟩

/-- Every satisfiable rational system admits a rational solution whose tight rows have rank equal
to `A.rank`. -/
private theorem exists_full_active_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {x : Fin n → ℚ} (hx : SatisfiesRat A b x) :
    ∃ x' : Fin n → ℚ, SatisfiesRat A b x' ∧ (subMatrix A (activeRows A b x')).rank = A.rank := by
  have hle : (subMatrix A (activeRows A b x)).rank ≤ A.rank :=
    subMatrix_rank_le A (activeRows A b x)
  by_cases heq : (subMatrix A (activeRows A b x)).rank = A.rank
  · exact ⟨x, hx, heq⟩
  · have hlt : (subMatrix A (activeRows A b x)).rank < A.rank := lt_of_le_of_ne hle heq
    obtain ⟨x₁, hx₁, hrank_lt⟩ := exists_higher_active_rank A b hx hlt
    exact exists_full_active_rank A b hx₁
termination_by A.rank - (subMatrix A (activeRows A b x)).rank
decreasing_by
  have hle₁ : (subMatrix A (activeRows A b x₁)).rank ≤ A.rank :=
    subMatrix_rank_le A (activeRows A b x₁)
  omega

/-- Every row subset `S` contains a linearly independent subset `I ⊆ S` of cardinality equal to
`(subMatrix A S).rank`. -/
private theorem exists_linearIndependent_subMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (S : Finset (Fin m)) :
    ∃ I ⊆ S, RowsLinearIndependent (subMatrix A I) ∧ I.card = (subMatrix A S).rank := by
  by_cases hli : RowsLinearIndependent (subMatrix A S)
  · refine ⟨S, Finset.Subset.refl _, hli, ?_⟩
    have hrank := rowsLinearIndependent_rank hli
    simpa [Fintype.card_coe] using hrank.symm
  · rw [rowsLinearIndependent_iff_vecMul] at hli
    push Not at hli
    obtain ⟨v, hvA, hvne⟩ := hli
    have hne_ex : ∃ i : S, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hvne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne_ex
    let S' : Finset (Fin m) := S.erase i₀.1
    have hker_eq : LinearMap.ker (subMatrix A S').mulVecLin =
        LinearMap.ker (subMatrix A S).mulVecLin := by
      apply le_antisymm
      · intro d hd
        rw [LinearMap.mem_ker] at hd ⊢
        funext i
        by_cases hi : i.1 = i₀.1
        · have hi_eq : i = i₀ := Subtype.ext hi
          rw [hi_eq]
          have hdot : v ⬝ᵥ (subMatrix A S *ᵥ d) = 0 := by
            rw [dotProduct_mulVec, hvA, zero_dotProduct]
          have hsum : ∑ k : S, v k * (subMatrix A S *ᵥ d) k = 0 := hdot
          have hzero_other : ∀ k ∈ Finset.univ.erase i₀, v k * (subMatrix A S *ᵥ d) k = 0 := by
            intro k hk
            have hkne : k.1 ≠ i₀.1 := fun h => (Finset.ne_of_mem_erase hk) (Subtype.ext h)
            have hkS' : k.1 ∈ S' := Finset.mem_erase.mpr ⟨hkne, k.2⟩
            have hdk := congr_fun hd ⟨k.1, hkS'⟩
            have hdk' : (subMatrix A S *ᵥ d) k = 0 := by
              simpa [mulVecLin_apply, mulVec, dotProduct] using hdk
            rw [hdk', mul_zero]
          have hsplit := Finset.add_sum_erase (s := Finset.univ)
            (f := fun k : S => v k * (subMatrix A S *ᵥ d) k) (a := i₀) (Finset.mem_univ i₀)
          rw [Finset.sum_eq_zero hzero_other, add_zero] at hsplit
          have hprod : v i₀ * (subMatrix A S *ᵥ d) i₀ = 0 := hsplit.trans hsum
          exact (mul_eq_zero.mp hprod).resolve_left hi₀
        · have hiS' : i.1 ∈ S' := Finset.mem_erase.mpr ⟨hi, i.2⟩
          have hdi := congr_fun hd ⟨i.1, hiS'⟩
          simpa [mulVecLin_apply, mulVec, dotProduct] using hdi
      · exact ker_subMatrix_antitone A (Finset.erase_subset _ _)
    have hrank_eq : (subMatrix A S').rank = (subMatrix A S).rank := by
      have h1 := rank_add_finrank_ker_subMatrix A S'
      have h2 := rank_add_finrank_ker_subMatrix A S
      rw [hker_eq] at h1
      omega
    have hcard_lt : S'.card < S.card := Finset.card_erase_lt_of_mem i₀.2
    obtain ⟨I, hIS', hIli, hIcard⟩ := exists_linearIndependent_subMatrix A S'
    exact ⟨I, hIS'.trans (Finset.erase_subset _ _), hIli, hIcard.trans hrank_eq⟩
termination_by S.card
decreasing_by exact hcard_lt

/-- **Theorem 2 (Fundamental Theorem of Linear Programming)** (`thm:linearprogramming`,
`main.tex:300-303`):
`A x ≤ b` is satisfiable iff there exists a row subset `I ⊆ Fin m` such that `A[I]` has linearly
independent rows, `|I| = rank(A)`, and there exists `α : Fin n → ℝ` satisfying both `A[I] x = b[I]`
and `A x ≤ b`. -/
theorem fundamental_theorem_linear_programming {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    IsSatisfiable A b ↔
      ∃ I : Finset (Fin m), RowsLinearIndependent (subMatrix A I) ∧ I.card = A.rank ∧
        ∃ α : Fin n → ℝ, SatisfiesEqReal A b I α ∧ SatisfiesReal A b α := by
  constructor
  · intro hsat
    obtain ⟨x₀, hx₀⟩ := (satisfiable_iff_rat A b).mp hsat
    obtain ⟨x, hx, hrank⟩ := exists_full_active_rank A b hx₀
    obtain ⟨I, hIS, hIli, hIcard⟩ := exists_linearIndependent_subMatrix A (activeRows A b x)
    refine ⟨I, hIli, hIcard.trans hrank, fun k => (x k : ℝ), ?_, satisfiesReal_of_satisfiesRat hx⟩
    rw [satisfiesEqReal_iff]
    intro i hi
    have hact : (A *ᵥ x) i = b i := (Finset.mem_filter.mp (hIS hi)).2
    rw [evalMat_ratCast, evalRhs_apply, hact]
  · rintro ⟨_, _, _, α, _, hα⟩
    exact isSatisfiable_iff.mpr ⟨α, hα⟩

/-! ### Fourier–Motzkin Correctness and Redundancy by Construction (`main.tex`, Section 2.1) -/

/-- Correctness of one step of **Fourier–Motzkin Variable Elimination** (`main.tex:307,320-339`):
`α` satisfies `FM_j(A x ≤ b)` iff there exists `r ∈ ℝ` such that `α[x_j ↦ r]` satisfies
`A x ≤ b`. -/
theorem fmElim_correct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (j : Fin n) (α : Fin n → ℝ) :
    (∃ r : ℝ, SatisfiesReal A b (Function.update α j r)) ↔
      SatisfiesReal (fmMatrix A j * A) (fmMatrix A j *ᵥ b) α := by
  constructor
  · rintro ⟨r, hr⟩
    rw [satisfiesReal_iff]
    intro row
    have hsat := satisfiesReal_iff.mp (satisfiesReal_mul_of_nonneg (fmMatrix_nonneg A j) hr) row
    have hcol := fmMatrix_mul_col_self A j row
    rwa [evalMat_update_of_eq_zero α hcol r] at hsat
  · intro h
    have h' := satisfiesReal_iff.mp h
    have hpair : ∀ (l : { l : Fin m // A l j < 0 }) (u : { u : Fin m // 0 < A u j }),
        boundVal A b j l.1 α ≤ boundVal A b j u.1 α := fun l u =>
      (fmMatrix_inl_le_iff A b j l u α).mp (h' (.inl (l, u)))
    obtain ⟨r, hlo, hhi⟩ : ∃ r : ℝ,
        (∀ l : { l : Fin m // A l j < 0 }, boundVal A b j l.1 α ≤ r) ∧
        (∀ u : { u : Fin m // 0 < A u j }, r ≤ boundVal A b j u.1 α) := by
      by_cases hL : (lowerBounds A j).Nonempty
      · obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image (lowerBounds A j)
          (fun l => boundVal A b j l α) hL
        refine ⟨boundVal A b j l₀ α, fun l => hmax l.1 (mem_lowerBounds.mpr l.2),
          fun u => hpair ⟨l₀, mem_lowerBounds.mp hl₀⟩ u⟩
      · by_cases hU : (upperBounds A j).Nonempty
        · obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image (upperBounds A j)
            (fun u => boundVal A b j u α) hU
          refine ⟨boundVal A b j u₀ α,
            fun l => (hL ⟨l.1, mem_lowerBounds.mpr l.2⟩).elim,
            fun u => hmin u.1 (mem_upperBounds.mpr u.2)⟩
        · exact ⟨0, fun l => (hL ⟨l.1, mem_lowerBounds.mpr l.2⟩).elim,
            fun u => (hU ⟨u.1, mem_upperBounds.mpr u.2⟩).elim⟩
    refine ⟨r, satisfiesReal_iff.mpr fun i => ?_⟩
    rcases lt_trichotomy (A i j) 0 with hlt | heq | hgt
    · rw [evalMat_le_iff_boundVal_le hlt, boundVal_update_self, Function.update_self]
      exact hlo ⟨i, hlt⟩
    · rw [evalMat_update_of_eq_zero α heq r]
      exact (fmMatrix_inr_le_iff A b j ⟨i, heq⟩ α).mp (h' (.inr ⟨i, heq⟩))
    · rw [evalMat_le_iff_le_boundVal hgt, boundVal_update_self, Function.update_self]
      exact hhi ⟨i, hgt⟩

/-- **Lemma 1 (Redundancy by Construction)** (`def:redundancyconstruction`, `main.tex:354-358`):
If `A' = F A`, `b' = F b`, and row `i` of `F` is a nonnegative combination `r ᵥ* F = F_{i,-}` of
the remaining rows (`r ≥ 0`, `r i = 0`), then omitting row `i` does not change the solution set. -/
theorem redundancy_by_construction {m m' n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (F : Matrix (Fin m') (Fin m) ℚ)
    (i : Fin m') (r : Fin m' → ℚ) (hr_nonneg : 0 ≤ r) (hr_i : r i = 0)
    (hrF : r ᵥ* F = F i) :
    solSet (F * A) (F *ᵥ b) =
      solSet (subMatrix (F * A) (Finset.univ.erase i))
        (subVec (F *ᵥ b) (Finset.univ.erase i)) := by
  ext α
  rw [mem_solSet_iff, mem_solSet_iff, satisfiesReal_subMatrix_iff, satisfiesReal_iff]
  constructor
  · intro h k _
    exact h k
  · intro h k
    by_cases hki : k = i
    · subst hki
      have hsum_le : ∑ t : Fin m', (r t : ℝ) * evalMat (F * A) α t ≤
          ∑ t : Fin m', (r t : ℝ) * evalRhs (F *ᵥ b) t := by
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases hti : t = k
        · subst hti
          simp [hr_i]
        · exact mul_le_mul_of_nonneg_left (h t (Finset.mem_erase.mpr ⟨hti, Finset.mem_univ t⟩))
            (Rat.cast_nonneg.mpr (hr_nonneg t))
      have hlhs : ∑ t : Fin m', (r t : ℝ) * evalMat (F * A) α t = evalMat (F * A) α k := by
        change (fun t => (r t : ℝ)) ⬝ᵥ evalMat (F * A) α = _
        rw [dotProduct_rat_evalMat, evalMat_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 2
        rw [← Matrix.vecMul_vecMul, hrF]
        rfl
      have hrhs : ∑ t : Fin m', (r t : ℝ) * evalRhs (F *ᵥ b) t = evalRhs (F *ᵥ b) k := by
        change (fun t => (r t : ℝ)) ⬝ᵥ evalRhs (F *ᵥ b) = _
        rw [dotProduct_rat_evalRhs, evalRhs_apply]
        congr 1
        rw [dotProduct_mulVec, hrF]
        rfl
      linarith
    · exact h k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)

end Papers.arxiv_2310_00995
