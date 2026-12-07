module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Okano, Masaaki Imaizumi,
   "Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian
   Case", arXiv:2307.06137 (v3), https://arxiv.org/abs/2307.06137. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06137.Defs
public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalTheorem

/-!
# Parameter Identification for Basic and Low-Rank Models

Formalization of Appendix B (Parameter Identification) of `arXiv:2307.06137v3`, establishing
parameter identifiability for the basic regression model (`draft_arXiv.tex:1348-1350`, Eq. (47))
and the rank-$K$ low-rank regression model (`draft_arXiv.tex:1416-1421`), together with genuine
counterexamples and sharp repairs for both source discrepancies (`draft_arXiv.tex:1319` and
`draft_arXiv.tex:1423-1430`).

## Main declarations

- `errata_basic_ident_upper_bound_counterexample`: counterexample at $d_1 = 2, d_2 = 1$ refuting
  identifiability under the literal column bound $p + 2 \le q \le d_2 + 1$.
- `basic_model_identifiable`, `basic_model_gammaLin_identifiable`: parameter identifiability in
  $\mathcal{B}^*$ under the repaired bound $p + 2 \le q \le d_1 + 1$.
- `twoKFactorB1`, `twoKFactorB2`, `twoKFactorB3`, `twoKFactorB4`,
  `blockTensor4_eq_cpTensor4_twoK`: explicit rank-$2K$ CP expansion of
  $(\llbracket A_1, A_2, A_3, A_4 \rrbracket + \llbracket A_1, A_2, A_3, A_4 \rrbracket^*) / 2$.
- `symSliceFactor`, `blockTensor4_apply_eq_sum_symSliceFactor`,
  `low_rank_model_identifiable_of_kRank`: factor-matrix identifiability in
  $\mathcal{B}_{\mathrm{low}}^*$ (directly for $K = 1$ and via 3-way Kruskal uniqueness on
  $(A_1, A_2, M)$ for $2 \le K$), plus `exists_low_rank_identifiable_nonvacuity_witness`.
- `errata_low_rank_twoK_kRank_le`: proof that the rank-$2K$ matrices $(B_1, B_2, B_3, B_4)$ always
  have Kruskal-rank sum $\le 4K + 2 < 4K + 3$ when $1 \le K$.
- `errata_low_rank_ordinary_rank_counterexample`: counterexample in $\mathcal{B}_{\mathrm{low}}^*$
  at $d_1 = 3, d_2 = 6, K = 3$ refuting the ordinary-rank condition (`draft_arXiv.tex:1423-1430`)
  for `blockTensor4` under `Matrix.rank`.

## Source correspondence

- Appendix B.1: `errata_basic_ident_upper_bound_counterexample`, `basic_model_identifiable`,
  `basic_model_gammaLin_identifiable`.
- Appendix B.2: `twoKFactorB1`, `twoKFactorB2`, `twoKFactorB3`, `twoKFactorB4`,
  `blockTensor4_eq_cpTensor4_twoK`, `symSliceFactor`, `low_rank_model_identifiable_of_kRank`,
  `errata_low_rank_twoK_kRank_le`, `errata_low_rank_ordinary_rank_counterexample`,
  `exists_low_rank_identifiable_nonvacuity_witness`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2307_06137

/-! ### 1. Basic Model Parameter Identification and Discrepancy Counterexample -/

/-- Source discrepancy counterexample for Appendix B.1 (`draft_arXiv.tex:1319`, Eq. (45)): when
$d_1 = 2$ and $d_2 = 1$, the literal upper column bound $p + 2 \le q \le d_2 + 1$
($p.1 + 1 < q.1 \le 1$) is vacuous, so distinct tensors $B \ne B'$ in $\mathcal{B}$ induce
identical operators `gammaAugMat B = gammaAugMat B'` on $\Xi_2$ via $X.V_{0,1} = X.V_{1,0}$. -/
theorem errata_basic_ident_upper_bound_counterexample :
    ∃ B B' : Tensor4 2 1,
      B ≠ B' ∧
      IsBasicTensor B ∧ IsBasicTensor B' ∧
      (∀ (p : Fin 2) (q : Fin 3) (r : Fin 1) (s : Fin 2),
        p.1 + 1 < q.1 → q.1 ≤ 1 → B p q r s = 0) ∧
      (∀ (p : Fin 2) (q : Fin 3) (r : Fin 1) (s : Fin 2),
        p.1 + 1 < q.1 → q.1 ≤ 1 → B' p q r s = 0) ∧
      ∀ X : XiSpace 2, gammaAugMat B X = gammaAugMat B' X := by
  let B : Tensor4 2 1 := fun p q _ s ↦ if p = 0 ∧ q = 2 ∧ s = 0 then 1 else 0
  let B' : Tensor4 2 1 := fun p q _ s ↦ if p = 1 ∧ q = 1 ∧ s = 0 then 1 else 0
  refine ⟨B, B', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hval := congrFun (congrFun (congrFun (congrFun h 0) 2) 0) 0
    norm_num [B, B'] at hval
  · rw [isBasicTensor_iff]; intro p q r s; fin_cases r; fin_cases s; rfl
  · rw [isBasicTensor_iff]; intro p q r s; fin_cases r; fin_cases s; rfl
  · intro p q _ _ hpq hq1; omega
  · intro p q _ _ hpq hq1; omega
  · intro X
    ext r s
    fin_cases r
    rw [gammaAugMat_def, gammaAugMat_def, tensorContract₂_apply, tensorContract₂_apply]
    simp only [Fin.sum_univ_two]
    have hsym : X.V 0 1 = X.V 1 0 := congrFun (congrFun X.symm 1) 0
    have h02 : xiToAugMat X 0 2 = X.V 0 1 := xiToAugMat_succ_col X 0 1
    have h11 : xiToAugMat X 1 1 = X.V 1 0 := xiToAugMat_succ_col X 1 0
    fin_cases s <;> simp [B, B', h02, h11, hsym]

private def xiUnitVec {d : ℕ} (p₀ : Fin d) : XiSpace d where
  a := WithLp.toLp 2 fun p ↦ if p = p₀ then 1 else 0
  V := 0
  symm := Matrix.isSymm_zero

private def xiSymBasis {d : ℕ} (i j : Fin d) : XiSpace d where
  a := 0
  V := Matrix.of fun p q ↦
    if i = j then (if p = i ∧ q = i then 1 else 0)
    else if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then 1 else 0
  symm := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    split_ifs with hij h1 h2 <;> tauto

private lemma gammaAugMat_xiUnitVec {d₁ d₂ : ℕ} (C : Tensor4 d₁ d₂)
    (p : Fin d₁) (r : Fin d₂) (s : Fin (d₂ + 1)) :
    gammaAugMat C (xiUnitVec p) r s = C p 0 r s := by
  rw [gammaAugMat_def, tensorContract₂_apply, Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single 0]
    · simp [xiUnitVec]
    · intro q' _
      refine Fin.cases (fun hq' ↦ absurd rfl hq') (fun j' _ ↦ ?_) q'
      simp [xiUnitVec]
    · simp
  · intro p' _ hp'
    refine Finset.sum_eq_zero fun q' _ ↦ ?_
    refine Fin.cases ?_ (fun j' ↦ ?_) q'
    · simp [xiUnitVec, hp']
    · simp [xiUnitVec]
  · simp

private lemma gammaAugMat_xiSymBasis_diag {d₁ d₂ : ℕ} (C : Tensor4 d₁ d₂)
    (p : Fin d₁) (r : Fin d₂) (s : Fin (d₂ + 1)) :
    gammaAugMat C (xiSymBasis p p) r s = C p p.succ r s := by
  rw [gammaAugMat_def, tensorContract₂_apply, Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single p.succ]
    · simp [xiSymBasis]
    · intro q' _
      refine Fin.cases (fun _ ↦ by simp [xiSymBasis]) (fun j' hj' ↦ ?_) q'
      have hne : j' ≠ p := fun h ↦ hj' (congrArg Fin.succ h)
      simp [xiSymBasis, hne]
    · simp
  · intro p' _ hp'
    refine Finset.sum_eq_zero fun q' _ ↦ ?_
    refine Fin.cases ?_ (fun j' ↦ ?_) q'
    · simp [xiSymBasis]
    · simp [xiSymBasis, hp']
  · simp

private lemma gammaAugMat_xiSymBasis_offDiag {d₁ d₂ : ℕ} (C : Tensor4 d₁ d₂)
    (hC0 : ∀ (p' : Fin d₁) (q' : Fin (d₁ + 1)) (r' : Fin d₂) (s' : Fin (d₂ + 1)),
      p'.1 + 1 < q'.1 → C p' q' r' s' = 0)
    {p j : Fin d₁} (hjlt : j.1 < p.1) (r : Fin d₂) (s : Fin (d₂ + 1)) :
    gammaAugMat C (xiSymBasis p j) r s = C p j.succ r s := by
  have hpj : p ≠ j := fun h ↦ Nat.ne_of_gt hjlt (congrArg Fin.val h)
  have hgt : j.1 + 1 < p.succ.1 := by simp [Fin.val_succ]; omega
  rw [gammaAugMat_def, tensorContract₂_apply]
  have hsum_p : ∀ p' : Fin d₁,
      (∑ q' : Fin (d₁ + 1), xiToAugMat (xiSymBasis p j) p' q' * C p' q' r s) =
        if p' = p then C p j.succ r s else if p' = j then C j p.succ r s else 0 := fun p' ↦ by
    by_cases hp1 : p' = p
    · subst hp1; simp only [↓reduceIte]
      rw [Finset.sum_eq_single j.succ]
      · simp [xiSymBasis, hpj]
      · intro q' _
        refine Fin.cases (fun _ ↦ by simp [xiSymBasis]) (fun j' hj' ↦ ?_) q'
        have hne : j' ≠ j := fun h ↦ hj' (congrArg Fin.succ h)
        simp [xiSymBasis, hpj, hne]
      · simp
    · by_cases hp2 : p' = j
      · subst p'; simp only [hp1, ↓reduceIte]
        rw [Finset.sum_eq_single p.succ]
        · simp [xiSymBasis, hpj]
        · intro q' _
          refine Fin.cases (fun _ ↦ by simp [xiSymBasis]) (fun j' hj' ↦ ?_) q'
          have hne : j' ≠ p := fun h ↦ hj' (congrArg Fin.succ h)
          simp [xiSymBasis, hpj, hpj.symm, hne]
        · simp
      · simp only [hp1, hp2, ↓reduceIte]
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        refine Fin.cases ?_ (fun j' ↦ ?_) q'
        · simp [xiSymBasis]
        · simp [xiSymBasis, hpj, hp1, hp2]
  simp_rw [hsum_p]
  simp [hC0 j p.succ r s hgt]

/-- Parameter identifiability for the basic regression model (Eq. (47),
`draft_arXiv.tex:1348`): if two tensors $B, B' \in \mathcal{B}^*$ satisfy `IsIdentBasicTensor`
(with repaired bound $p + 2 \le q \le d_1 + 1$) and induce the same operator `gammaAugMat` on
all $X \in \Xi_{d_1}$, then $B = B'$. -/
theorem basic_model_identifiable {d₁ d₂ : ℕ} {B B' : Tensor4 d₁ d₂}
    (hB : IsIdentBasicTensor B) (hB' : IsIdentBasicTensor B')
    (heq : ∀ X : XiSpace d₁, gammaAugMat B X = gammaAugMat B' X) :
    B = B' := by
  have hB0 := (isIdentBasicTensor_iff B).mp hB |>.2
  have hB'0 := (isIdentBasicTensor_iff B').mp hB' |>.2
  funext p q r s
  refine Fin.cases ?_ (fun j ↦ ?_) q
  · rw [← gammaAugMat_xiUnitVec B p r s, ← gammaAugMat_xiUnitVec B' p r s, heq (xiUnitVec p)]
  · by_cases hlt : p.1 < j.1
    · have hgt : p.1 + 1 < j.succ.1 := by simp [Fin.val_succ]; omega
      rw [hB0 p j.succ r s hgt, hB'0 p j.succ r s hgt]
    · by_cases hpj : p = j
      · subst hpj
        rw [← gammaAugMat_xiSymBasis_diag B p r s, ← gammaAugMat_xiSymBasis_diag B' p r s,
          heq (xiSymBasis p p)]
      · have hjlt : j.1 < p.1 := by
          have hne : p.1 ≠ j.1 := fun h ↦ hpj (Fin.ext h)
          omega
        rw [← gammaAugMat_xiSymBasis_offDiag B hB0 hjlt r s,
          ← gammaAugMat_xiSymBasis_offDiag B' hB'0 hjlt r s, heq (xiSymBasis p j)]

/-- Operator-form basic model identifiability via `gammaLin`. -/
theorem basic_model_gammaLin_identifiable {d₁ d₂ : ℕ} {B B' : Tensor4 d₁ d₂}
    (hB : IsIdentBasicTensor B) (hB' : IsIdentBasicTensor B')
    (heq : ∀ X : XiSpace d₁,
      gammaLin B ((isIdentBasicTensor_iff B).mp hB).1 X =
        gammaLin B' ((isIdentBasicTensor_iff B').mp hB').1 X) :
    B = B' := by
  refine basic_model_identifiable hB hB' fun X ↦ ?_
  ext r s
  refine Fin.cases ?_ (fun j ↦ ?_) s
  · simpa only [gammaLin_a] using congrArg (fun Y : XiSpace d₂ ↦ Y.a.ofLp r) (heq X)
  · simpa only [gammaLin_V] using congrArg (fun Y : XiSpace d₂ ↦ Y.V r j) (heq X)

/-! ### 2. Low-Rank Model Rank-$2K$ Expansion -/

private def twoKEquiv {K : ℕ} : Fin K ⊕ Fin K ≃ Fin (2 * K) where
  toFun
    | Sum.inl k => ⟨k.1, by omega⟩
    | Sum.inr k => ⟨K + k.1, by omega⟩
  invFun t := if h : t.1 < K then Sum.inl ⟨t.1, h⟩ else Sum.inr ⟨t.1 - K, by omega⟩
  left_inv x := by
    cases x with
    | inl k => simp [k.isLt]
    | inr k =>
      have hnot : ¬ K + k.1 < K := by omega
      simp [hnot]
  right_inv t := by
    dsimp only
    split_ifs with h
    · rfl
    · exact Fin.ext (by dsimp; omega)

/-- First mode rank-$2K$ factor matrix $B_1 = [A_1, A_1] \in \mathbb{R}^{d_1 \times 2K}$. -/
@[expose, nolint defsWithUnderscore]
def twoKFactorB1 {d₁ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ) :
    Matrix (Fin d₁) (Fin (2 * K)) ℝ :=
  Matrix.of fun p t ↦ if h : t.1 < K then A₁ p ⟨t.1, h⟩ else A₁ p ⟨t.1 - K, by omega⟩

/-- Definitional unfolding of `twoKFactorB1`. -/
theorem twoKFactorB1_def {d₁ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ) :
    twoKFactorB1 A₁ = Matrix.of fun p t ↦
      if h : t.1 < K then A₁ p ⟨t.1, h⟩ else A₁ p ⟨t.1 - K, by omega⟩ := rfl

@[simp]
theorem twoKFactorB1_apply_left {d₁ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (p : Fin d₁) (k : Fin K) :
    twoKFactorB1 A₁ p ⟨k.1, by omega⟩ = A₁ p k := by simp [twoKFactorB1, k.isLt]

@[simp]
theorem twoKFactorB1_apply_right {d₁ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (p : Fin d₁) (k : Fin K) :
    twoKFactorB1 A₁ p ⟨K + k.1, by omega⟩ = A₁ p k := by
  have hnot : ¬ K + k.1 < K := by omega
  simp [twoKFactorB1, hnot]

/-- Second mode rank-$2K$ factor matrix $B_2 = [A_2, A_2] \in \mathbb{R}^{(d_1+1) \times 2K}$. -/
@[expose, nolint defsWithUnderscore]
def twoKFactorB2 {d₁ K : ℕ} (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) :
    Matrix (Fin (d₁ + 1)) (Fin (2 * K)) ℝ :=
  Matrix.of fun q t ↦ if h : t.1 < K then A₂ q ⟨t.1, h⟩ else A₂ q ⟨t.1 - K, by omega⟩

/-- Definitional unfolding of `twoKFactorB2`. -/
theorem twoKFactorB2_def {d₁ K : ℕ} (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) :
    twoKFactorB2 A₂ = Matrix.of fun q t ↦
      if h : t.1 < K then A₂ q ⟨t.1, h⟩ else A₂ q ⟨t.1 - K, by omega⟩ := rfl

@[simp]
theorem twoKFactorB2_apply_left {d₁ K : ℕ} (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (q : Fin (d₁ + 1)) (k : Fin K) :
    twoKFactorB2 A₂ q ⟨k.1, by omega⟩ = A₂ q k := by simp [twoKFactorB2, k.isLt]

@[simp]
theorem twoKFactorB2_apply_right {d₁ K : ℕ} (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (q : Fin (d₁ + 1)) (k : Fin K) :
    twoKFactorB2 A₂ q ⟨K + k.1, by omega⟩ = A₂ q k := by
  have hnot : ¬ K + k.1 < K := by omega
  simp [twoKFactorB2, hnot]

/-- Third mode rank-$2K$ factor matrix $B_3 = [a_3^{(1)}, \dots, a_3^{(K)}, c^{(1)}, \dots,
c^{(K)}] \in \mathbb{R}^{d_2 \times 2K}$, where $c^{(k)}[r] = a_4^{(k)}[r + 1]$. -/
@[expose, nolint defsWithUnderscore]
def twoKFactorB3 {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    Matrix (Fin d₂) (Fin (2 * K)) ℝ :=
  Matrix.of fun r t ↦ if h : t.1 < K then A₃ r ⟨t.1, h⟩ else A₄ r.succ ⟨t.1 - K, by omega⟩

/-- Definitional unfolding of `twoKFactorB3`. -/
theorem twoKFactorB3_def {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    twoKFactorB3 A₃ A₄ = Matrix.of fun r t ↦
      if h : t.1 < K then A₃ r ⟨t.1, h⟩ else A₄ r.succ ⟨t.1 - K, by omega⟩ := rfl

@[simp]
theorem twoKFactorB3_apply_left {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) (r : Fin d₂) (k : Fin K) :
    twoKFactorB3 A₃ A₄ r ⟨k.1, by omega⟩ = A₃ r k := by simp [twoKFactorB3, k.isLt]

@[simp]
theorem twoKFactorB3_apply_right {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) (r : Fin d₂) (k : Fin K) :
    twoKFactorB3 A₃ A₄ r ⟨K + k.1, by omega⟩ = A₄ r.succ k := by
  have hnot : ¬ K + k.1 < K := by omega
  simp [twoKFactorB3, hnot]

/-- Fourth mode rank-$2K$ factor matrix $B_4 = [(a_4^{(1)} + b^{(1)})/2, \dots,
(a_4^{(K)} + b^{(K)})/2, d^{(1)}/2, \dots, d^{(K)}/2] \in \mathbb{R}^{(d_2+1) \times 2K}$. -/
@[expose, nolint defsWithUnderscore]
def twoKFactorB4 {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    Matrix (Fin (d₂ + 1)) (Fin (2 * K)) ℝ :=
  Matrix.of fun s t ↦
    if h : t.1 < K then Fin.cases (A₄ 0 ⟨t.1, h⟩) (fun j ↦ A₄ j.succ ⟨t.1, h⟩ / 2) s
    else Fin.cases 0 (fun j ↦ A₃ j ⟨t.1 - K, by omega⟩ / 2) s

/-- Definitional unfolding of `twoKFactorB4`. -/
theorem twoKFactorB4_def {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    twoKFactorB4 A₃ A₄ = Matrix.of fun s t ↦
      if h : t.1 < K then Fin.cases (A₄ 0 ⟨t.1, h⟩) (fun j ↦ A₄ j.succ ⟨t.1, h⟩ / 2) s
      else Fin.cases 0 (fun j ↦ A₃ j ⟨t.1 - K, by omega⟩ / 2) s := rfl

@[simp]
theorem twoKFactorB4_apply_left_zero {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) (k : Fin K) :
    twoKFactorB4 A₃ A₄ 0 ⟨k.1, by omega⟩ = A₄ 0 k := by simp [twoKFactorB4, k.isLt]

@[simp]
theorem twoKFactorB4_apply_left_succ {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) (j : Fin d₂) (k : Fin K) :
    twoKFactorB4 A₃ A₄ j.succ ⟨k.1, by omega⟩ = A₄ j.succ k / 2 := by simp [twoKFactorB4, k.isLt]

@[simp]
theorem twoKFactorB4_apply_right_zero {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) (k : Fin K) :
    twoKFactorB4 A₃ A₄ 0 ⟨K + k.1, by omega⟩ = 0 := by
  have hnot : ¬ K + k.1 < K := by omega
  simp [twoKFactorB4, hnot]

@[simp]
theorem twoKFactorB4_apply_right_succ {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) (j : Fin d₂) (k : Fin K) :
    twoKFactorB4 A₃ A₄ j.succ ⟨K + k.1, by omega⟩ = A₃ j k / 2 := by
  have hnot : ¬ K + k.1 < K := by omega
  simp [twoKFactorB4, hnot]

/-- Rank-$2K$ CP decomposition identity (`Appendix B.2`): the symmetrized rank-$K$ tensor
`blockTensor4 A₁ A₂ A₃ A₄ = (⟦A₁, A₂, A₃, A₄⟧ + ⟦A₁, A₂, A₃, A₄⟧*) / 2` equals the rank-$2K$
CP tensor `⟦B₁, B₂, B₃, B₄⟧`. -/
theorem blockTensor4_eq_cpTensor4_twoK {d₁ d₂ K : ℕ}
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    blockTensor4 A₁ A₂ A₃ A₄ =
      cpTensor4 (twoKFactorB1 A₁) (twoKFactorB2 A₂)
        (twoKFactorB3 A₃ A₄) (twoKFactorB4 A₃ A₄) := by
  funext p q r s
  rw [blockTensor4_def, cpTensor4_def, cpTensor4_def]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← twoKEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, twoKEquiv, Equiv.coe_fn_mk, Finset.sum_apply,
    outerProd4_apply, Matrix.col_apply, twoKFactorB1_apply_left, twoKFactorB1_apply_right,
    twoKFactorB2_apply_left, twoKFactorB2_apply_right, twoKFactorB3_apply_left,
    twoKFactorB3_apply_right]
  refine Fin.cases ?_ (fun j ↦ ?_) s
  · simp only [symmTensor4_zero_col, Finset.sum_apply, outerProd4_apply, Matrix.col_apply,
      twoKFactorB4_apply_left_zero, twoKFactorB4_apply_right_zero, mul_zero,
      Finset.sum_const_zero, add_zero]
    ring
  · simp only [symmTensor4_succ_col, Finset.sum_apply, outerProd4_apply, Matrix.col_apply,
      twoKFactorB4_apply_left_succ, twoKFactorB4_apply_right_succ]
    simp_rw [← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### 3. Symmetric-Slice Kruskal Reduction and Low-Rank Identifiability -/

/-- Matricized symmetric-slice factor matrix $M \in \mathbb{R}^{d_2(d_2+1) \times K}$ obtained
by grouping the output indices $(r, s)$ of `blockTensor4 A₁ A₂ A₃ A₄` across each rank-$1$
component $k \in \mathrm{Fin}\,K$:
$M_{(r, 0), k} = A_3[r, k] A_4[0, k]$ and
$M_{(r, j+1), k} = (A_3[r, k] A_4[j+1, k] + A_3[j, k] A_4[r+1, k]) / 2$. -/
@[expose, nolint defsWithUnderscore]
def symSliceFactor {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    Matrix (Fin (d₂ * (d₂ + 1))) (Fin K) ℝ :=
  Matrix.of fun rs k ↦
    let r := (finProdFinEquiv.symm rs).1
    let s := (finProdFinEquiv.symm rs).2
    Fin.cases (A₃ r k * A₄ 0 k)
      (fun j ↦ (A₃ r k * A₄ j.succ k + A₃ j k * A₄ r.succ k) / 2) s

/-- Definitional unfolding of `symSliceFactor`. -/
theorem symSliceFactor_def {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    symSliceFactor A₃ A₄ = Matrix.of fun rs k ↦
      let r := (finProdFinEquiv.symm rs).1
      let s := (finProdFinEquiv.symm rs).2
      Fin.cases (A₃ r k * A₄ 0 k)
        (fun j ↦ (A₃ r k * A₄ j.succ k + A₃ j k * A₄ r.succ k) / 2) s := rfl

@[simp]
theorem symSliceFactor_apply_zero {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) (r : Fin d₂) (k : Fin K) :
    symSliceFactor A₃ A₄ (finProdFinEquiv (r, 0)) k = A₃ r k * A₄ 0 k := by
  dsimp [symSliceFactor]; rw [Equiv.symm_apply_apply]; rfl

@[simp]
theorem symSliceFactor_apply_succ {d₂ K : ℕ} (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) (r j : Fin d₂) (k : Fin K) :
    symSliceFactor A₃ A₄ (finProdFinEquiv (r, j.succ)) k =
      (A₃ r k * A₄ j.succ k + A₃ j k * A₄ r.succ k) / 2 := by
  dsimp [symSliceFactor]; rw [Equiv.symm_apply_apply]; rfl

/-- Entrywise $3$-way CP expansion of `blockTensor4 A₁ A₂ A₃ A₄` with mode-$3$ factor matrix
`symSliceFactor A₃ A₄`. -/
theorem blockTensor4_apply_eq_sum_symSliceFactor {d₁ d₂ K : ℕ}
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ)
    (p : Fin d₁) (q : Fin (d₁ + 1)) (r : Fin d₂) (s : Fin (d₂ + 1)) :
    blockTensor4 A₁ A₂ A₃ A₄ p q r s =
      ∑ k : Fin K, A₁ p k * A₂ q k * symSliceFactor A₃ A₄ (finProdFinEquiv (r, s)) k := by
  rw [blockTensor4_def, cpTensor4_def]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.sum_apply, outerProd4_apply,
    Matrix.col_apply]
  refine Fin.cases ?_ (fun j ↦ ?_) s
  · simp only [symmTensor4_zero_col, Finset.sum_apply, outerProd4_apply, Matrix.col_apply,
      symSliceFactor_apply_zero]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [symmTensor4_succ_col, Finset.sum_apply, outerProd4_apply, Matrix.col_apply,
      symSliceFactor_apply_succ]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma factorCols_eq_of_symSliceFactor_col_eq {d₁ d₂ K : ℕ} [NeZero d₁] [NeZero d₂]
    {A₁ : Matrix (Fin d₁) (Fin K) ℝ} {A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ}
    {A₃ : Matrix (Fin d₂) (Fin K) ℝ} {A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ}
    {A₁' : Matrix (Fin d₁) (Fin K) ℝ} {A₂' : Matrix (Fin (d₁ + 1)) (Fin K) ℝ}
    {A₃' : Matrix (Fin d₂) (Fin K) ℝ} {A₄' : Matrix (Fin (d₂ + 1)) (Fin K) ℝ}
    (hscale : IsScaledFactorMatrices A₁ A₂ A₃ A₄)
    (hscale' : IsScaledFactorMatrices A₁' A₂' A₃' A₄')
    {k k' : Fin K}
    (hcol : (symSliceFactor A₃' A₄').col k' = (symSliceFactor A₃ A₄).col k) :
    A₃'.col k' = A₃.col k ∧ A₄'.col k' = A₄.col k := by
  have h3 : A₃'.col k' = A₃.col k := by
    ext r
    have hr := congrFun hcol (finProdFinEquiv (r, 0))
    simp only [Matrix.col_apply, symSliceFactor_apply_zero,
      (hscale k).2.2.2, (hscale' k').2.2.2, mul_one] at hr
    exact hr
  have h4_succ0 : A₄' (0 : Fin d₂).succ k' = A₄ (0 : Fin d₂).succ k := by
    have h00 := congrFun hcol (finProdFinEquiv (0, (0 : Fin d₂).succ))
    simp only [Matrix.col_apply, symSliceFactor_apply_succ,
      (hscale k).2.2.1, (hscale' k').2.2.1, one_mul] at h00
    linarith
  refine ⟨h3, ?_⟩
  ext s
  refine Fin.cases ?_ (fun j ↦ ?_) s
  · simp only [Matrix.col_apply, (hscale k).2.2.2, (hscale' k').2.2.2]
  · have h0j := congrFun hcol (finProdFinEquiv (0, j.succ))
    have hj3 : A₃' j k' = A₃ j k := congrFun h3 j
    simp only [Matrix.col_apply, symSliceFactor_apply_succ,
      (hscale k).2.2.1, (hscale' k').2.2.1, one_mul, hj3, h4_succ0] at h0j
    dsimp only [Matrix.col_apply]
    linarith

/-- Parameter and factor-matrix identifiability for the rank-$K$ low-rank model
(`draft_arXiv.tex:1416-1421`): under first-row unit scaling (`IsScaledFactorMatrices`), last-row
descending order (`IsOrderedFactorMatrices`), and (for $2 \le K$) the $3$-way Kruskal rank
condition $\mathrm{kRank}(A_1) + \mathrm{kRank}(A_2) + \mathrm{kRank}(M) \ge 2K + 2$ on the
symmetric-slice factor matrix $M = \mathrm{symSliceFactor}(A_3, A_4)$, the factor matrices
$(A_1, A_2, A_3, A_4)$ are uniquely determined by `blockTensor4 A₁ A₂ A₃ A₄`. (When $K = 1$,
identifiability holds directly from `IsScaledFactorMatrices`.) -/
theorem low_rank_model_identifiable_of_kRank {d₁ d₂ K : ℕ} [NeZero d₁] [NeZero d₂]
    (hK : 1 ≤ K)
    {A₁ : Matrix (Fin d₁) (Fin K) ℝ} {A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ}
    {A₃ : Matrix (Fin d₂) (Fin K) ℝ} {A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ}
    {A₁' : Matrix (Fin d₁) (Fin K) ℝ} {A₂' : Matrix (Fin (d₁ + 1)) (Fin K) ℝ}
    {A₃' : Matrix (Fin d₂) (Fin K) ℝ} {A₄' : Matrix (Fin (d₂ + 1)) (Fin K) ℝ}
    (hscale : IsScaledFactorMatrices A₁ A₂ A₃ A₄)
    (hscale' : IsScaledFactorMatrices A₁' A₂' A₃' A₄')
    (hord : IsOrderedFactorMatrices A₃ A₄)
    (hord' : IsOrderedFactorMatrices A₃' A₄')
    (hkr : 2 ≤ K → 2 * K + 2 ≤ A₁.kRank + A₂.kRank + (symSliceFactor A₃ A₄).kRank)
    (heq : blockTensor4 A₁ A₂ A₃ A₄ = blockTensor4 A₁' A₂' A₃' A₄') :
    A₁ = A₁' ∧ A₂ = A₂' ∧ A₃ = A₃' ∧ A₄ = A₄' := by
  by_cases hK1 : K = 1
  · let k₀ : Fin K := ⟨0, hK⟩
    have hk_eq : ∀ k : Fin K, k = k₀ := fun k ↦ Fin.ext (by omega)
    have hM_col : (symSliceFactor A₃' A₄').col k₀ = (symSliceFactor A₃ A₄).col k₀ := by
      ext rs
      have h00 := congrFun (congrFun (congrFun (congrFun heq 0) 0)
        (finProdFinEquiv.symm rs).1) (finProdFinEquiv.symm rs).2
      rw [blockTensor4_apply_eq_sum_symSliceFactor,
        blockTensor4_apply_eq_sum_symSliceFactor] at h00
      have hsum : ∀ f : Fin K → ℝ, (∑ k : Fin K, f k) = f k₀ := fun f ↦
        Finset.sum_eq_single k₀ (fun k _ hk ↦ absurd (hk_eq k) hk) (by simp)
      simp only [hsum, (hscale k₀).1, (hscale k₀).2.1, (hscale' k₀).1, (hscale' k₀).2.1,
        one_mul, Matrix.col_apply] at h00 ⊢
      have hrs : finProdFinEquiv ((finProdFinEquiv.symm rs).1, (finProdFinEquiv.symm rs).2) =
          rs :=
        finProdFinEquiv.apply_symm_apply rs
      rw [hrs] at h00
      exact h00.symm
    obtain ⟨h3_col, h4_col⟩ :=
      factorCols_eq_of_symSliceFactor_col_eq hscale hscale' hM_col
    have h12 : ∀ p q, A₁' p k₀ * A₂' q k₀ = A₁ p k₀ * A₂ q k₀ := fun p q ↦ by
      have h00 := congrFun (congrFun (congrFun (congrFun heq p) q) 0) 0
      rw [blockTensor4_apply_eq_sum_symSliceFactor,
        blockTensor4_apply_eq_sum_symSliceFactor] at h00
      have hsum : ∀ f : Fin K → ℝ, (∑ k : Fin K, f k) = f k₀ := fun f ↦
        Finset.sum_eq_single k₀ (fun k _ hk ↦ absurd (hk_eq k) hk) (by simp)
      simp only [hsum, symSliceFactor_apply_zero, (hscale k₀).2.2.1, (hscale k₀).2.2.2,
        (hscale' k₀).2.2.1, (hscale' k₀).2.2.2, mul_one] at h00
      exact h00.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext p k; rw [hk_eq k]
      have hp := h12 p 0
      simpa only [(hscale k₀).2.1, (hscale' k₀).2.1, mul_one] using hp.symm
    · ext q k; rw [hk_eq k]
      have hq := h12 0 q
      simpa only [(hscale k₀).1, (hscale' k₀).1, one_mul] using hq.symm
    · ext r k; rw [hk_eq k]; exact (congrFun h3_col r).symm
    · ext s k; rw [hk_eq k]; exact (congrFun h4_col s).symm
  · have hK2 : 2 ≤ K := by omega
    let M := symSliceFactor A₃ A₄
    let M' := symSliceFactor A₃' A₄'
    have heq3 : (∑ k : Fin K, Matrix.outerProd (Matrix.tripleCols A₁' A₂' M' k)) =
        ∑ k : Fin K, Matrix.outerProd (Matrix.tripleCols A₁ A₂ M k) := by
      ext t
      simp only [Finset.sum_apply, Matrix.outerProd_tripleCols_apply]
      let p₀ : Fin d₁ := t 0
      let q₀ : Fin (d₁ + 1) := t 1
      let rs : Fin (d₂ * (d₂ + 1)) := t 2
      have h4 := congrFun (congrFun (congrFun (congrFun heq p₀) q₀)
        (finProdFinEquiv.symm rs).1) (finProdFinEquiv.symm rs).2
      rw [blockTensor4_apply_eq_sum_symSliceFactor,
        blockTensor4_apply_eq_sum_symSliceFactor] at h4
      have hrs : finProdFinEquiv ((finProdFinEquiv.symm rs).1, (finProdFinEquiv.symm rs).2) =
          rs :=
        finProdFinEquiv.apply_symm_apply rs
      rw [hrs] at h4
      exact h4.symm
    obtain ⟨_, _, σ, α, β, γ, hprod, hA1, hA2, hM⟩ :=
      Matrix.kruskal_uniqueness_cpDecomp A₁ A₂ M (hkr hK2) le_rfl A₁' A₂' M' heq3
    have hα_one : ∀ k, α k = 1 := fun k ↦ by
      have h0 := congrFun (hA1 k) 0
      simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
        (hscale k).1, (hscale' (σ k)).1] at h0
      linarith
    have hβ_one : ∀ k, β k = 1 := fun k ↦ by
      have h0 := congrFun (hA2 k) 0
      simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
        (hscale k).2.1, (hscale' (σ k)).2.1] at h0
      linarith
    have hγ_one : ∀ k, γ k = 1 := fun k ↦ by
      have hp := hprod k
      rw [hα_one k, hβ_one k, one_mul, one_mul] at hp
      exact hp
    have hM_col : ∀ k, M'.col (σ k) = M.col k := fun k ↦ by
      simpa only [hγ_one k, one_smul] using hM k
    have h34_col : ∀ k, A₃'.col (σ k) = A₃.col k ∧ A₄'.col (σ k) = A₄.col k := fun k ↦
      factorCols_eq_of_symSliceFactor_col_eq hscale hscale' (hM_col k)
    have hlast_eq : ∀ k, A₄' (Fin.last d₂) (σ k) = A₄ (Fin.last d₂) k := fun k ↦
      congrFun (h34_col k).2 (Fin.last d₂)
    have hσ_mono : StrictMono σ := fun k₁ k₂ hk ↦ by
      have hlt : A₄' (Fin.last d₂) (σ k₂) < A₄' (Fin.last d₂) (σ k₁) := by
        rw [hlast_eq k₂, hlast_eq k₁]
        exact hord.1 k₁ k₂ hk
      by_contra hle
      have hge : σ k₂ ≤ σ k₁ := not_lt.mp hle
      rcases eq_or_lt_of_le hge with heqσ | hltσ
      · exact hk.ne (σ.injective heqσ.symm)
      · exact hlt.not_gt (hord'.1 (σ k₂) (σ k₁) hltσ)
    have hσ_symm_mono : StrictMono σ.symm := fun k₁ k₂ hk ↦ by
      have hlt : A₄ (Fin.last d₂) (σ.symm k₂) < A₄ (Fin.last d₂) (σ.symm k₁) := by
        rw [← hlast_eq (σ.symm k₂), ← hlast_eq (σ.symm k₁), σ.apply_symm_apply,
          σ.apply_symm_apply]
        exact hord'.1 k₁ k₂ hk
      by_contra hle
      have hge : σ.symm k₂ ≤ σ.symm k₁ := not_lt.mp hle
      rcases eq_or_lt_of_le hge with heqσ | hltσ
      · exact hk.ne (σ.symm.injective heqσ.symm)
      · exact hlt.not_gt (hord.1 (σ.symm k₂) (σ.symm k₁) hltσ)
    have hσ_refl : ∀ k : Fin K, σ k = k := fun k ↦
      le_antisymm (by simpa using hσ_symm_mono.id_le (σ k)) (hσ_mono.id_le k)
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext p k
      have h := congrFun (hA1 k) p
      simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, hσ_refl k, hα_one k, one_mul] at h
      exact h.symm
    · ext q k
      have h := congrFun (hA2 k) q
      simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, hσ_refl k, hβ_one k, one_mul] at h
      exact h.symm
    · ext r k
      have h := congrFun (h34_col k).1 r
      simp only [Matrix.col_apply, hσ_refl k] at h
      exact h.symm
    · ext s k
      have h := congrFun (h34_col k).2 s
      simp only [Matrix.col_apply, hσ_refl k] at h
      exact h.symm

/-! ### 4. Source Discrepancies for the Appendix B.2 Rank Condition -/

/-- Impossibility of the $4$-way Kruskal condition on the rank-$2K$ matrices
`(twoKFactorB1 A₁, twoKFactorB2 A₂, twoKFactorB3 A₃ A₄, twoKFactorB4 A₃ A₄)`:
because `twoKFactorB1` and `twoKFactorB2` duplicate each column $k$ at $K + k$, whenever $1 \le K$
both have Kruskal rank at most $1$, forcing the $4$-way Kruskal-rank sum to be at most
$4K + 2 < 4K + 3$ for all inputs. -/
theorem errata_low_rank_twoK_kRank_le {d₁ d₂ K : ℕ} (hK : 1 ≤ K)
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    (twoKFactorB1 A₁).kRank + (twoKFactorB2 A₂).kRank +
      (twoKFactorB3 A₃ A₄).kRank + (twoKFactorB4 A₃ A₄).kRank ≤ 4 * K + 2 := by
  have hcard : 2 ≤ Fintype.card (Fin (2 * K)) := by simpa using by omega
  let t0 : Fin (2 * K) := ⟨0, by omega⟩
  let tK : Fin (2 * K) := ⟨K, by omega⟩
  have hne : t0 ≠ tK := by intro h; have := congrArg Fin.val h; dsimp [t0, tK] at this; omega
  have hk1 : (twoKFactorB1 A₁).kRank ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ (twoKFactorB1 A₁).kRank := by omega
    have hmem := (Matrix.two_le_kRank_iff hcard).mp h2 |>.2 t0 tK hne
    have hcol : (twoKFactorB1 A₁).col t0 = (twoKFactorB1 A₁).col tK := by
      ext p
      have hl := twoKFactorB1_apply_left A₁ p ⟨0, hK⟩
      have hr := twoKFactorB1_apply_right A₁ p ⟨0, hK⟩
      dsimp [t0, tK]
      rw [hl]
      simpa using hr.symm
    exact hmem (hcol ▸ Submodule.subset_span rfl)
  have hk2 : (twoKFactorB2 A₂).kRank ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ (twoKFactorB2 A₂).kRank := by omega
    have hmem := (Matrix.two_le_kRank_iff hcard).mp h2 |>.2 t0 tK hne
    have hcol : (twoKFactorB2 A₂).col t0 = (twoKFactorB2 A₂).col tK := by
      ext q
      have hl := twoKFactorB2_apply_left A₂ q ⟨0, hK⟩
      have hr := twoKFactorB2_apply_right A₂ q ⟨0, hK⟩
      dsimp [t0, tK]
      rw [hl]
      simpa using hr.symm
    exact hmem (hcol ▸ Submodule.subset_span rfl)
  have hk3 : (twoKFactorB3 A₃ A₄).kRank ≤ 2 * K := by
    simpa using Matrix.kRank_le_card (twoKFactorB3 A₃ A₄)
  have hk4 : (twoKFactorB4 A₃ A₄).kRank ≤ 2 * K := by
    simpa using Matrix.kRank_le_card (twoKFactorB4 A₃ A₄)
  omega

/-- Source discrepancy counterexample for Appendix B.2 (`draft_arXiv.tex:1423-1430`): at
$d_1 = 3, d_2 = 6, K = 3$ (satisfying $1 \le K \le \min(d_1, d_2)$), there exist two distinct tuples
$(A_1, A_2, A_3, A_4)$ and $(A_1', A_2', A_3', A_4')$ inside $\mathcal{B}_{\mathrm{low}}^*$ (both
satisfying `IsScaledFactorMatrices`, `IsOrderedFactorMatrices`, and ordinary matrix-rank sum
$\mathrm{rank}(B_1) + \mathrm{rank}(B_2) + \mathrm{rank}(B_3) + \mathrm{rank}(B_4) = 1 + 2 + 6 + 6
= 15 = 4K + 3$) that induce the exact same tensor
`blockTensor4 A₁ A₂ A₃ A₄ = blockTensor4 A₁' A₂' A₃' A₄'` with $A_3 \neq A_3'$ and
$A_4 \neq A_4'$. -/
theorem errata_low_rank_ordinary_rank_counterexample :
    ∃ (A₁ : Matrix (Fin 3) (Fin 3) ℝ) (A₂ : Matrix (Fin 4) (Fin 3) ℝ)
      (A₃ : Matrix (Fin 6) (Fin 3) ℝ) (A₄ : Matrix (Fin 7) (Fin 3) ℝ)
      (A₁' : Matrix (Fin 3) (Fin 3) ℝ) (A₂' : Matrix (Fin 4) (Fin 3) ℝ)
      (A₃' : Matrix (Fin 6) (Fin 3) ℝ) (A₄' : Matrix (Fin 7) (Fin 3) ℝ),
      IsScaledFactorMatrices A₁ A₂ A₃ A₄ ∧
      IsOrderedFactorMatrices A₃ A₄ ∧
      IsScaledFactorMatrices A₁' A₂' A₃' A₄' ∧
      IsOrderedFactorMatrices A₃' A₄' ∧
      4 * 3 + 3 ≤
        (twoKFactorB1 A₁).rank + (twoKFactorB2 A₂).rank +
        (twoKFactorB3 A₃ A₄).rank + (twoKFactorB4 A₃ A₄).rank ∧
      4 * 3 + 3 ≤
        (twoKFactorB1 A₁').rank + (twoKFactorB2 A₂').rank +
        (twoKFactorB3 A₃' A₄').rank + (twoKFactorB4 A₃' A₄').rank ∧
      blockTensor4 A₁ A₂ A₃ A₄ = blockTensor4 A₁' A₂' A₃' A₄' ∧
      A₃ ≠ A₃' ∧ A₄ ≠ A₄' := by
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 0, 0, 0; 0, 0, 0]
  let A₂ : Matrix (Fin 4) (Fin 3) ℝ := !![1, 1, 1; 0, 0, 1; 0, 0, 0; 0, 0, 0]
  let A₃ : Matrix (Fin 6) (Fin 3) ℝ := !![
    1, 1, 1;
    1, -1, 0;
    0, 0, 1;
    0, 0, 0;
    0, 0, 0;
    1, -1, -10]
  let A₄ : Matrix (Fin 7) (Fin 3) ℝ := !![
    1, 1, 1;
    0, 0, 0;
    0, 0, 0;
    0, 0, 0;
    1, -1, 0;
    0, 0, 1;
    12, 8, 4]
  let A₃' : Matrix (Fin 6) (Fin 3) ℝ := !![
    1, 1, 1;
    2, -2, 0;
    0, 0, 1;
    0, 0, 0;
    0, 0, 0;
    2, -2, -10]
  let A₄' : Matrix (Fin 7) (Fin 3) ℝ := !![
    1, 1, 1;
    0, 0, 0;
    0, 0, 0;
    0, 0, 0;
    (1 / 2 : ℝ), -(1 / 2 : ℝ), 0;
    0, 0, 1;
    11, 9, 4]
  let B₁ := twoKFactorB1 A₁; let B₂ := twoKFactorB2 A₂
  let B₃ := twoKFactorB3 A₃ A₄; let B₄ := twoKFactorB4 A₃ A₄
  let B₃' := twoKFactorB3 A₃' A₄'; let B₄' := twoKFactorB4 A₃' A₄'
  have hr1 : 1 ≤ B₁.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    let e : Fin 1 → Fin 6 := ![0]
    have hli : LinearIndependent ℝ (B₁.col ∘ e) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 := congrFun hg 0
      simp only [Fin.sum_univ_one, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply, Pi.zero_apply, e, Matrix.cons_val_zero, B₁, twoKFactorB1, A₁,
        Matrix.of_apply, Matrix.cons_val_fin_one] at h0
      norm_num at h0
      intro k; fin_cases k; exact h0
    have hsub : Submodule.span ℝ (Set.range (B₁.col ∘ e)) ≤
        Submodule.span ℝ (Set.range B₁.col) :=
      Submodule.span_mono (Set.range_comp_subset_range _ _)
    have hfin := finrank_span_eq_card hli; rw [Fintype.card_fin] at hfin
    exact hfin.symm.trans_le (Submodule.finrank_mono hsub)
  have hr2 : 2 ≤ B₂.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    let e : Fin 2 → Fin 6 := ![0, 2]
    have hli : LinearIndependent ℝ (B₂.col ∘ e) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 := congrFun hg 0; have h1 := congrFun hg 1
      simp only [Fin.sum_univ_two, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.col_apply, Pi.zero_apply, e, Matrix.cons_val_zero,
        Matrix.cons_val_one, B₂, twoKFactorB2, A₂, Matrix.of_apply] at h0 h1
      norm_num at h0 h1
      intro k; fin_cases k <;> simp <;> linarith
    have hsub : Submodule.span ℝ (Set.range (B₂.col ∘ e)) ≤
        Submodule.span ℝ (Set.range B₂.col) :=
      Submodule.span_mono (Set.range_comp_subset_range _ _)
    have hfin := finrank_span_eq_card hli; rw [Fintype.card_fin] at hfin
    exact hfin.symm.trans_le (Submodule.finrank_mono hsub)
  have hr3 : B₃.rank = 6 := by
    have hli : LinearIndependent ℝ B₃.col := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hrow : ∀ r : Fin 6, (∑ t : Fin 6, g t * B₃ r t) = 0 := fun r ↦ by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          Pi.zero_apply] using congrFun hg r
      have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
      have h3 := hrow 3; have h4 := hrow 4; have h5 := hrow 5
      simp only [Fin.sum_univ_six, B₃, twoKFactorB3, A₃, A₄, Matrix.of_apply] at h0 h1 h2
      simp only [Fin.sum_univ_six, B₃, twoKFactorB3, A₃, A₄, Matrix.of_apply] at h3 h4 h5
      norm_num at h0 h1 h2 h3 h4 h5
      intro t; fin_cases t <;> dsimp <;> linarith
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  have hr4 : B₄.rank = 6 := by
    have hli : LinearIndependent ℝ B₄.col := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hrow : ∀ s : Fin 7, (∑ t : Fin 6, g t * B₄ s t) = 0 := fun s ↦ by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          Pi.zero_apply] using congrFun hg s
      have h0 := hrow 0
      have h1 := hrow (0 : Fin 6).succ
      have h2 := hrow (1 : Fin 6).succ
      have h3 := hrow (2 : Fin 6).succ
      have h4 := hrow (3 : Fin 6).succ
      have h5 := hrow (4 : Fin 6).succ
      simp only [Fin.sum_univ_six, B₄, twoKFactorB4, A₃, A₄, Matrix.of_apply,
        Fin.cases_zero] at h0
      simp only [Fin.sum_univ_six, B₄, twoKFactorB4, A₃, A₄, Matrix.of_apply,
        Fin.cases_succ] at h1 h2 h3 h4 h5
      norm_num at h0 h1 h2 h3 h4 h5
      intro t; fin_cases t <;> dsimp <;> linarith
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  have hr3' : B₃'.rank = 6 := by
    have hli : LinearIndependent ℝ B₃'.col := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hrow : ∀ r : Fin 6, (∑ t : Fin 6, g t * B₃' r t) = 0 := fun r ↦ by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          Pi.zero_apply] using congrFun hg r
      have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2
      have h3 := hrow 3; have h4 := hrow 4; have h5 := hrow 5
      simp only [Fin.sum_univ_six, B₃', twoKFactorB3, A₃', A₄', Matrix.of_apply] at h0 h1 h2
      simp only [Fin.sum_univ_six, B₃', twoKFactorB3, A₃', A₄', Matrix.of_apply] at h3 h4 h5
      norm_num at h0 h1 h2 h3 h4 h5
      intro t; fin_cases t <;> dsimp <;> linarith
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  have hr4' : B₄'.rank = 6 := by
    have hli : LinearIndependent ℝ B₄'.col := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hrow : ∀ s : Fin 7, (∑ t : Fin 6, g t * B₄' s t) = 0 := fun s ↦ by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          Pi.zero_apply] using congrFun hg s
      have h0 := hrow 0
      have h1 := hrow (0 : Fin 6).succ
      have h2 := hrow (1 : Fin 6).succ
      have h3 := hrow (2 : Fin 6).succ
      have h4 := hrow (3 : Fin 6).succ
      have h5 := hrow (4 : Fin 6).succ
      simp only [Fin.sum_univ_six, B₄', twoKFactorB4, A₃', A₄', Matrix.of_apply,
        Fin.cases_zero] at h0
      simp only [Fin.sum_univ_six, B₄', twoKFactorB4, A₃', A₄', Matrix.of_apply,
        Fin.cases_succ] at h1 h2 h3 h4 h5
      norm_num at h0 h1 h2 h3 h4 h5
      intro t; fin_cases t <;> dsimp <;> linarith
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨A₁, A₂, A₃, A₄, A₁, A₂, A₃', A₄', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp [A₁, A₂, A₃, A₄]
  · refine ⟨fun k₁ k₂ h ↦ ?_, fun k₁ k₂ ↦ ?_, fun k₁ k₂ h ↦ ?_⟩ <;>
      fin_cases k₁ <;> fin_cases k₂ <;>
      first | (dsimp at h; exact absurd h (by decide)) | norm_num [A₃, A₄]
  · intro k; fin_cases k <;> simp [A₁, A₂, A₃', A₄']
  · refine ⟨fun k₁ k₂ h ↦ ?_, fun k₁ k₂ ↦ ?_, fun k₁ k₂ h ↦ ?_⟩ <;>
      fin_cases k₁ <;> fin_cases k₂ <;>
      first | (dsimp at h; exact absurd h (by decide)) | norm_num [A₃', A₄']
  · change 4 * 3 + 3 ≤ B₁.rank + B₂.rank + B₃.rank + B₄.rank; omega
  · change 4 * 3 + 3 ≤ B₁.rank + B₂.rank + B₃'.rank + B₄'.rank; omega
  · have hcp : cpTensor4 A₁ A₂ A₃ A₄ = cpTensor4 A₁ A₂ A₃' A₄' := by
      funext p q r s
      simp only [cpTensor4_def, Finset.sum_apply, outerProd4_apply, Matrix.col_apply,
        Fin.sum_univ_three]
      have hA1 : A₁ p 1 = A₁ p 0 := by fin_cases p <;> simp [A₁]
      have hA2 : A₂ q 1 = A₂ q 0 := by fin_cases q <;> simp [A₂]
      have h32 : A₃' r 2 = A₃ r 2 := by fin_cases r <;> simp [A₃, A₃']
      have h42 : A₄' s 2 = A₄ s 2 := by fin_cases s <;> simp [A₄, A₄']
      have hr_plus : A₃ r 0 + A₃ r 1 = A₃' r 0 + A₃' r 1 := by
        fin_cases r <;> norm_num [A₃, A₃']
      have hr_minus : A₃' r 0 - A₃' r 1 = 2 * (A₃ r 0 - A₃ r 1) := by
        fin_cases r <;> norm_num [A₃, A₃']
      have hs_plus : A₄ s 0 + A₄ s 1 = A₄' s 0 + A₄' s 1 := by
        fin_cases s <;> norm_num [A₄, A₄']
      have hs_minus : 2 * (A₄' s 0 - A₄' s 1) = A₄ s 0 - A₄ s 1 := by
        fin_cases s <;> norm_num [A₄, A₄']
      have hpair :
          A₃ r 0 * A₄ s 0 + A₃ r 1 * A₄ s 1 = A₃' r 0 * A₄' s 0 + A₃' r 1 * A₄' s 1 := by
        linear_combination ((A₄ s 0 + A₄ s 1) / 2) * hr_plus +
          ((A₃' r 0 + A₃' r 1) / 2) * hs_plus -
          ((A₃ r 0 - A₃ r 1) / 2) * hs_minus -
          ((A₄' s 0 - A₄' s 1) / 2) * hr_minus
      rw [hA1, hA2, h32, h42]
      linear_combination (A₁ p 0 * A₂ q 0) * hpair
    rw [blockTensor4_def, blockTensor4_def, hcp]
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    norm_num [A₃, A₃'] at h10
  · intro h
    have h60 := congrFun (congrFun h 6) 0
    norm_num [A₄, A₄'] at h60

/-! ### 5. Joint Non-Vacuity Witness for Low-Rank Identifiability -/

/-- Joint non-vacuity witness for `low_rank_model_identifiable_of_kRank` at $K = 2, d_1 = 2,
d_2 = 2$: exhibits concrete factor matrices $(A_1, A_2, A_3, A_4)$ satisfying
`IsScaledFactorMatrices`, `IsOrderedFactorMatrices`, `IsIdentLowRankTensor 2`, and the $3$-way
Kruskal rank condition $\mathrm{kRank}(A_1) + \mathrm{kRank}(A_2) + \mathrm{kRank}(M) = 6 =
2K + 2$, together with unique factor recovery against all competing scaled, ordered tuples. -/
theorem exists_low_rank_identifiable_nonvacuity_witness :
    ∃ (A₁ : Matrix (Fin 2) (Fin 2) ℝ) (A₂ : Matrix (Fin 3) (Fin 2) ℝ)
      (A₃ : Matrix (Fin 2) (Fin 2) ℝ) (A₄ : Matrix (Fin 3) (Fin 2) ℝ),
      IsScaledFactorMatrices A₁ A₂ A₃ A₄ ∧
      IsOrderedFactorMatrices A₃ A₄ ∧
      2 * 2 + 2 ≤ A₁.kRank + A₂.kRank + (symSliceFactor A₃ A₄).kRank ∧
      IsIdentLowRankTensor 2 (blockTensor4 A₁ A₂ A₃ A₄) ∧
      ∀ A₁' A₂' A₃' A₄',
        IsScaledFactorMatrices A₁' A₂' A₃' A₄' →
        IsOrderedFactorMatrices A₃' A₄' →
        blockTensor4 A₁ A₂ A₃ A₄ = blockTensor4 A₁' A₂' A₃' A₄' →
        A₁ = A₁' ∧ A₂ = A₂' ∧ A₃ = A₃' ∧ A₄ = A₄' := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let A₂ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 0, 1; 0, 0]
  let A₃ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
  let A₄ : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 0, 1; 3, 2]
  have hscale : IsScaledFactorMatrices A₁ A₂ A₃ A₄ := by
    intro k; fin_cases k <;> simp [A₁, A₂, A₃, A₄]
  have hord : IsOrderedFactorMatrices A₃ A₄ := by
    refine ⟨fun k₁ k₂ h ↦ ?_, fun k₁ k₂ ↦ ?_, fun k₁ k₂ h ↦ ?_⟩ <;>
      fin_cases k₁ <;> fin_cases k₂ <;>
      first | (dsimp at h; exact absurd h (by decide)) | norm_num [A₃, A₄]
  have hk1 : A₁.kRank = 2 := by
    have hli : LinearIndependent ℝ A₁.col := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 := congrFun hg 0; have h1 := congrFun hg 1
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        Pi.zero_apply, A₁, Matrix.of_apply] at h0 h1
      norm_num at h0 h1; intro k; fin_cases k <;> simp <;> linarith
    simpa using (Matrix.kRank_eq_card_iff_linearIndependent (A := A₁)).mpr hli
  have hk2 : A₂.kRank = 2 := by
    have hli : LinearIndependent ℝ A₂.col := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 := congrFun hg 0; have h1 := congrFun hg 1
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        Pi.zero_apply, A₂, Matrix.of_apply] at h0 h1
      norm_num at h0 h1; intro k; fin_cases k <;> simp <;> linarith
    simpa using (Matrix.kRank_eq_card_iff_linearIndependent (A := A₂)).mpr hli
  have hkM : (symSliceFactor A₃ A₄).kRank = 2 := by
    have hli : LinearIndependent ℝ (symSliceFactor A₃ A₄).col := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 := congrFun hg (finProdFinEquiv ((0 : Fin 2), 0))
      have h1 := congrFun hg (finProdFinEquiv ((1 : Fin 2), 0))
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        Pi.zero_apply, symSliceFactor_apply_zero, A₃, A₄, Matrix.of_apply] at h0 h1
      norm_num at h0 h1; intro k; fin_cases k <;> simp <;> linarith
    simpa using (Matrix.kRank_eq_card_iff_linearIndependent (A := symSliceFactor A₃ A₄)).mpr hli
  have hkr : 2 * 2 + 2 ≤ A₁.kRank + A₂.kRank + (symSliceFactor A₃ A₄).kRank := by omega
  refine ⟨A₁, A₂, A₃, A₄, hscale, hord, hkr, ⟨A₁, A₂, A₃, A₄, rfl, hscale, hord⟩, ?_⟩
  intro A₁' A₂' A₃' A₄' hscale' hord' heq
  exact low_rank_model_identifiable_of_kRank (by omega) hscale hscale' hord hord' (fun _ ↦ hkr) heq

end Papers.arxiv_2307_06137

end
