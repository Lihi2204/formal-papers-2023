module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01688.ZeroOneOracle

import Mathlib.Tactic.FinCases

/-!
# Binary Quadratic Combinatorial Optimization under $\Gamma$-Uncertainty

Formalization of `\label{Prob:QuadUnc}` and `\label{Prob:RobQP}` from Section 4 of
`arXiv:2304.01688v1` (`Non_Linear_Objective_Functions_OR.tex`, lines 1922--1964):

- `Papers.arxiv_2304_01688.LowerTriPair`,
- `Papers.arxiv_2304_01688.card_lowerTriPair`,
- `Papers.arxiv_2304_01688.erratum_binaryQp_card_ne`,
- `Papers.arxiv_2304_01688.binaryQp_gammaCounterpart_eq_pseudoLin`,
- `Papers.arxiv_2304_01688.sInf_binaryQp_gammaCounterpart_eq_pseudoLin`,
- `Papers.arxiv_2304_01688.fin2_binaryQp_witness`.

## Formalization Notes

- **Binary QP coefficient count (`Non_Linear_Objective_Functions_OR.tex`, line 1931)**:
  the text states $m := n^2 - n(n+1)/2 = (n^2 - n)/2$ as the number of uncertain coefficients
  in `\eqref{Prob:QuadUnc}`, whereas $\mathcal{M} := \{(k, l) \in [n]^2 : l \le k\}$ has
  cardinality $n(n+1)/2 \neq n^2 - n(n+1)/2$ for every $n \ge 1$ (`card_lowerTriPair`,
  `erratum_binaryQp_card_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Private helpers -/

section Helpers

private lemma coe_min_ereal (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

private lemma isBinary_mul {a b : ℝ} (ha : Optimization.IsBinary a)
    (hb : Optimization.IsBinary b) : Optimization.IsBinary (a * b) := by
  rw [Optimization.isBinary_iff] at ha hb ⊢
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma discreteBudgetMax_one_eq_of_max {ι : Type*} [Fintype ι] {w : ι → ℝ} {i₀ : ι}
    (hmax : ∀ i : ι, w i ≤ w i₀) (hnonneg : 0 ≤ w i₀) :
    Optimization.discreteBudgetMax 1 w = w i₀ := by
  refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_)
    (by simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := w) (S := {i₀}) (by simp))
  rw [Finset.card_le_one] at hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using hnonneg
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ hS b hb a ha⟩,
      Finset.sum_singleton]
    exact hmax a

end Helpers

/-! ### Section 1: Binary quadratic combinatorial programming -/

section BinaryQP

/-- Lower-triangular index subtype $\{(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n : j \le i\}$
indexing the uncertain quadratic coefficients in `\eqref{Prob:QuadUnc}`. -/
abbrev LowerTriPair (n : ℕ) : Type := {p : Fin n × Fin n // p.2 ≤ p.1}

private def lowerTriStepEquiv (n : ℕ) : LowerTriPair (n + 1) ≃ LowerTriPair n ⊕ Fin (n + 1) where
  toFun p :=
    if h : p.1.1 = Fin.last n then Sum.inr p.1.2
    else
      have hlt : p.1.1.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.1.1.isLt)
        fun heq ↦ h (Fin.ext heq)
      Sum.inl ⟨(⟨p.1.1.val, hlt⟩, ⟨p.1.2.val, lt_of_le_of_lt p.2 hlt⟩), p.2⟩
  invFun s := match s with
    | Sum.inl q => ⟨(q.1.1.castSucc, q.1.2.castSucc), q.2⟩
    | Sum.inr j => ⟨(Fin.last n, j), Fin.le_last j⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv s := by
    rcases s with ⟨⟨⟨i, j⟩, hij⟩⟩ | j
    · have hne : i.castSucc ≠ Fin.last n := fun h ↦ by
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      dsimp only
      split_ifs with h
      · exact absurd h hne
      · rfl
    · simp

/-- Cardinality of `LowerTriPair n`: $|\mathcal{M}| = n(n + 1)/2$. -/
theorem card_lowerTriPair (n : ℕ) : Fintype.card (LowerTriPair n) = n * (n + 1) / 2 := by
  induction n with
  | zero =>
    have hempty : IsEmpty (LowerTriPair 0) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp [Fintype.card_eq_zero]
  | succ n ih =>
    rw [Fintype.card_congr (lowerTriStepEquiv n), Fintype.card_sum, Fintype.card_fin, ih]
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
    obtain ⟨k', hk'⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1))
    rw [hk, hk', Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos]
    have hmul : 2 * k' = 2 * k + 2 * (n + 1) := by linarith
    omega

/-- **Counterexample (`Non_Linear_Objective_Functions_OR.tex`, L1931)**: for every `n ≥ 1`,
the true cardinality `n * (n + 1) / 2` of `LowerTriPair n` differs from the printed formula
`n ^ 2 - n * (n + 1) / 2`. -/
theorem erratum_binaryQp_card_ne {n : ℕ} (hn : 1 ≤ n) :
    n * (n + 1) / 2 ≠ n ^ 2 - n * (n + 1) / 2 := by
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
  have hmul : 2 * k = n * n + n := by linarith
  have hsq : n ^ 2 = n * n := sq n
  omega

private lemma sum_lowerTriPair_eq {n : ℕ} (g : Fin n → Fin n → ℝ) :
    (∑ q : LowerTriPair n, g q.1.1 q.1.2) = ∑ i : Fin n, ∑ j ∈ Finset.Iic i, g i j := by
  classical
  have h1 : (∑ q : LowerTriPair n, g q.1.1 q.1.2) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 ≤ p.1), g p.1 p.2 :=
    (Finset.sum_subtype (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 ≤ p.1))
      (fun p ↦ by simp) (fun p ↦ g p.1 p.2)).symm
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  congr 1; ext j; simp [Finset.mem_Iic]

/-- **Binary QP oracle reduction (`\label{Prob:QuadUnc}`, L1922--1964)**:
for binary feasible vectors `x ∈ X ⊆ {0, 1}^n`, `0 ≤ Δp i j` on `j ≤ i`, and integer budget `Γ`,
the `gammaCounterpart` over `LowerTriPair n` equals the `Option (LowerTriPair n)` oracle
threshold infimum. -/
theorem binaryQp_gammaCounterpart_eq_pseudoLin {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : ∀ x ∈ X, ∀ i, Optimization.IsBinary (x i))
    (pBar Δp : Fin n → Fin n → ℝ) (hΔp : ∀ i j : Fin n, j ≤ i → 0 ≤ Δp i j) (Γ : ℕ) :
    gammaCounterpart X (fun (q : LowerTriPair n) x u ↦ u * (x q.1.1 * x q.1.2))
        (fun q ↦ Set.Icc (pBar q.1.1 q.1.2) (pBar q.1.1 q.1.2 + Δp q.1.1 q.1.2))
        (fun q ↦ pBar q.1.1 q.1.2) Γ =
      ⨅ k : Option (LowerTriPair n),
        ((Γ : EReal) * ((Option.elim k 0 (fun q : LowerTriPair n ↦ Δp q.1.1 q.1.2) : ℝ) : EReal) +
          ⨅ x ∈ X, (((∑ i : Fin n, ∑ j ∈ Finset.Iic i,
            (pBar i j + max 0 (Δp i j -
              Option.elim k 0 (fun q : LowerTriPair n ↦ Δp q.1.1 q.1.2))) *
              x i * x j : ℝ) : EReal))) := by
  let uBar' : LowerTriPair n → ℝ := fun q ↦ pBar q.1.1 q.1.2
  let Δu' : LowerTriPair n → ℝ := fun q ↦ Δp q.1.1 q.1.2
  let l' : (Fin n → ℝ) → LowerTriPair n → ℝ := fun x q ↦ x q.1.1 * x q.1.2
  have hΔu' : ∀ q : LowerTriPair n, 0 ≤ Δu' q := fun q ↦ hΔp q.1.1 q.1.2 q.2
  have hl' : ∀ x ∈ X, ∀ q : LowerTriPair n, Optimization.IsBinary (l' x q) :=
    fun x hx q ↦ isBinary_mul (hX x hx q.1.1) (hX x hx q.1.2)
  rw [gammaCounterpart_pseudoLin_eq uBar' hΔu' hl' Γ, pseudoLinCounterpart_apply]
  refine iInf_congr fun k ↦ congrArg (_ + ·) (iInf_congr fun x ↦ iInf_congr fun _ ↦ ?_)
  congr 1
  rw [← Finset.sum_add_distrib, ← sum_lowerTriPair_eq
    (fun i j ↦ (pBar i j + max 0 (Δp i j - Option.elim k 0 Δu')) * x i * x j)]
  exact Finset.sum_congr rfl fun q _ ↦ by simp [uBar', Δu', l', add_mul, mul_assoc]

/-- Real-valued `sInf` corollary of `binaryQp_gammaCounterpart_eq_pseudoLin` when `X` is
nonempty. -/
theorem sInf_binaryQp_gammaCounterpart_eq_pseudoLin {n : ℕ} {X : Set (Fin n → ℝ)}
    (hXne : X.Nonempty) (hX : ∀ x ∈ X, ∀ i, Optimization.IsBinary (x i))
    (pBar Δp : Fin n → Fin n → ℝ) (hΔp : ∀ i j : Fin n, j ≤ i → 0 ≤ Δp i j) (Γ : ℕ) :
    sInf ((fun x ↦ (∑ i : Fin n, ∑ j ∈ Finset.Iic i, pBar i j * x i * x j) +
        Optimization.discreteBudgetMax Γ (fun q : LowerTriPair n ↦
          Δp q.1.1 q.1.2 * (x q.1.1 * x q.1.2))) '' X) =
      ⨅ k : Option (LowerTriPair n),
        ((Γ : ℝ) * Option.elim k 0 (fun q : LowerTriPair n ↦ Δp q.1.1 q.1.2) +
          sInf ((fun x ↦ ∑ i : Fin n, ∑ j ∈ Finset.Iic i,
            (pBar i j + max 0 (Δp i j -
              Option.elim k 0 (fun q : LowerTriPair n ↦ Δp q.1.1 q.1.2))) *
              x i * x j) '' X)) := by
  let uBar' : LowerTriPair n → ℝ := fun q ↦ pBar q.1.1 q.1.2
  let Δu' : LowerTriPair n → ℝ := fun q ↦ Δp q.1.1 q.1.2
  let l' : (Fin n → ℝ) → LowerTriPair n → ℝ := fun x q ↦ x q.1.1 * x q.1.2
  have hΔu' : ∀ q : LowerTriPair n, 0 ≤ Δu' q := fun q ↦ hΔp q.1.1 q.1.2 q.2
  have hl' : ∀ x ∈ X, ∀ q : LowerTriPair n, Optimization.IsBinary (l' x q) :=
    fun x hx q ↦ isBinary_mul (hX x hx q.1.1) (hX x hx q.1.2)
  have h := sInf_gammaCounterpart_pseudoLin_eq hXne uBar' hΔu' hl' Γ
  have hsum_nom : ∀ x : Fin n → ℝ, (∑ q : LowerTriPair n, uBar' q * l' x q) =
      ∑ i : Fin n, ∑ j ∈ Finset.Iic i, pBar i j * x i * x j := fun x ↦ by
    rw [← sum_lowerTriPair_eq (fun i j ↦ pBar i j * x i * x j)]
    exact Finset.sum_congr rfl fun q _ ↦ by dsimp [uBar', l']; ring
  simp_rw [hsum_nom] at h
  refine h.trans (iInf_congr fun k ↦ congrArg (_ + ·) (congrArg sInf ?_))
  ext r
  refine ⟨?_, ?_⟩ <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
  · dsimp only
    rw [← sum_lowerTriPair_eq
        (fun i j ↦ (pBar i j + max 0 (Δp i j - Option.elim k 0 Δu')) * x i * x j),
      ← sum_lowerTriPair_eq (fun i j ↦ pBar i j * x i * x j), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by dsimp [uBar', Δu', l']; ring
  · dsimp only
    rw [← sum_lowerTriPair_eq
        (fun i j ↦ (pBar i j + max 0 (Δp i j - Option.elim k 0 Δu')) * x i * x j),
      ← sum_lowerTriPair_eq (fun i j ↦ pBar i j * x i * x j), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by dsimp [uBar', Δu', l']; ring

/-- Concrete non-vacuity witness for binary QP on `Fin 2` at budget `Γ = 1`: with
`X = {![1, 0], ![0, 1]}`, `pBar = ![![2, 0], ![1, 5]]`, and `Δp = ![![6, 0], ![0, 1]]`,
nominally `![1, 0]` has strictly smaller cost (`2 < 5`), whereas under `Γ = 1` robustness
`![0, 1]` attains `6` in both `gammaCounterpart` and the `Option (LowerTriPair 2)` oracle form. -/
theorem fin2_binaryQp_witness :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let pBar : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![1, 5]]
    let Δp : Fin 2 → Fin 2 → ℝ := ![![6, 0], ![0, 1]]
    (∀ x ∈ X, ∀ i : Fin 2, Optimization.IsBinary (x i)) ∧
      (∀ i j : Fin 2, j ≤ i → 0 ≤ Δp i j) ∧
      gammaCounterpart X (fun (q : LowerTriPair 2) x u ↦ u * (x q.1.1 * x q.1.2))
        (fun q ↦ Set.Icc (pBar q.1.1 q.1.2) (pBar q.1.1 q.1.2 + Δp q.1.1 q.1.2))
        (fun q ↦ pBar q.1.1 q.1.2) 1 = 6 ∧
      (⨅ k : Option (LowerTriPair 2),
        ((1 : EReal) * ((Option.elim k 0 (fun q : LowerTriPair 2 ↦ Δp q.1.1 q.1.2) : ℝ) : EReal) +
          ⨅ x ∈ X, (((∑ i : Fin 2, ∑ j ∈ Finset.Iic i,
            (pBar i j + max 0 (Δp i j -
              Option.elim k 0 (fun q : LowerTriPair 2 ↦ Δp q.1.1 q.1.2))) *
              x i * x j : ℝ) : EReal)))) = 6 := by
  intro X pBar Δp
  have hX : ∀ x ∈ X, ∀ i : Fin 2, Optimization.IsBinary (x i) := by
    rintro x (rfl | rfl) i <;> fin_cases i <;> simp [Optimization.isBinary_iff]
  have hΔp : ∀ i j : Fin 2, j ≤ i → 0 ≤ Δp i j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [Δp]
  let l' : (Fin 2 → ℝ) → LowerTriPair 2 → ℝ := fun x q ↦ x q.1.1 * x q.1.2
  have hdev : ∀ x ∈ X, ∀ q : LowerTriPair 2,
      gammaDeviation (fun y u ↦ u * l' y q)
        (Set.Icc (pBar q.1.1 q.1.2) (pBar q.1.1 q.1.2 + Δp q.1.1 q.1.2))
        (pBar q.1.1 q.1.2) x = ((Δp q.1.1 q.1.2 * l' x q : ℝ) : EReal) := by
    intro x hx q
    have hsup : gammaTermSup (fun y u ↦ u * l' y q)
        (Set.Icc (pBar q.1.1 q.1.2) (pBar q.1.1 q.1.2 + Δp q.1.1 q.1.2)) x =
        (((pBar q.1.1 q.1.2 + Δp q.1.1 q.1.2) * l' x q : ℝ) : EReal) := by
      refine le_antisymm ?_ (le_gammaTermSup (fun y u ↦ u * l' y q)
        (U := Set.Icc (pBar q.1.1 q.1.2) (pBar q.1.1 q.1.2 + Δp q.1.1 q.1.2))
        ⟨le_add_of_nonneg_right (hΔp q.1.1 q.1.2 q.2), le_rfl⟩ x)
      rw [gammaTermSup_apply]
      refine iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_
      exact mul_le_mul_of_nonneg_right hu.2 (isBinary_mul (hX x hx q.1.1) (hX x hx q.1.2)).nonneg
    rw [gammaDeviation_apply, hsup, ← EReal.coe_sub]; congr 1; ring
  have hgamma : gammaCounterpart X (fun (q : LowerTriPair 2) x u ↦ u * (x q.1.1 * x q.1.2))
      (fun q ↦ Set.Icc (pBar q.1.1 q.1.2) (pBar q.1.1 q.1.2 + Δp q.1.1 q.1.2))
      (fun q ↦ pBar q.1.1 q.1.2) 1 = 6 := by
    rw [gammaCounterpart_apply]
    have hpt : ∀ x ∈ X, (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (LowerTriPair 2) ↦
        S.card ≤ 1), gammaSubsetObj (fun q y u ↦ u * l' y q)
        (fun q ↦ Set.Icc (pBar q.1.1 q.1.2) (pBar q.1.1 q.1.2 + Δp q.1.1 q.1.2))
        (fun q ↦ pBar q.1.1 q.1.2) S x) =
        (((∑ q : LowerTriPair 2, pBar q.1.1 q.1.2 * l' x q) +
          Optimization.discreteBudgetMax 1 (fun q : LowerTriPair 2 ↦
            Δp q.1.1 q.1.2 * l' x q) : ℝ) : EReal) := fun x hx ↦ by
      have huBar : ∀ q : LowerTriPair 2,
          pBar q.1.1 q.1.2 ∈ Set.Icc (pBar q.1.1 q.1.2) (pBar q.1.1 q.1.2 + Δp q.1.1 q.1.2) :=
        fun q ↦ ⟨le_rfl, le_add_of_nonneg_right (hΔp q.1.1 q.1.2 q.2)⟩
      have hfin : ∀ q : LowerTriPair 2, gammaDeviation (fun y u ↦ u * l' y q)
          (Set.Icc (pBar q.1.1 q.1.2) (pBar q.1.1 q.1.2 + Δp q.1.1 q.1.2))
          (pBar q.1.1 q.1.2) x ≠ ⊤ := fun q ↦ by rw [hdev x hx q]; exact EReal.coe_ne_top _
      rw [gammaSubsetObj_sup_eq_coe_discreteBudgetMax_of_ne_top huBar 1 hfin]
      refine congrArg Real.toEReal (congrArg (_ + ·) (congrArg (Optimization.discreteBudgetMax 1)
        (funext fun q ↦ by rw [hdev x hx q, EReal.toReal_coe])))
    have hsum1 : (∑ q : LowerTriPair 2, pBar q.1.1 q.1.2 * l' ![1, 0] q) = 2 := by
      dsimp [l']; simp_rw [← mul_assoc]
      rw [sum_lowerTriPair_eq
        (fun i j ↦ pBar i j * (![1, 0] : Fin 2 → ℝ) i * (![1, 0] : Fin 2 → ℝ) j),
        Fin.sum_univ_two]
      have ha : ∑ j ∈ Finset.Iic (0 : Fin 2),
          pBar 0 j * (![1, 0] : Fin 2 → ℝ) 0 * (![1, 0] : Fin 2 → ℝ) j = 2 := by
        rw [Finset.sum_eq_single 0 (fun b _ hne ↦ by fin_cases b <;> simp_all) (by simp)]
        norm_num [pBar]
      have hb : ∑ j ∈ Finset.Iic (1 : Fin 2),
          pBar 1 j * (![1, 0] : Fin 2 → ℝ) 1 * (![1, 0] : Fin 2 → ℝ) j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp
      rw [ha, hb, add_zero]
    have hsum2 : (∑ q : LowerTriPair 2, pBar q.1.1 q.1.2 * l' ![0, 1] q) = 5 := by
      dsimp [l']; simp_rw [← mul_assoc]
      rw [sum_lowerTriPair_eq
        (fun i j ↦ pBar i j * (![0, 1] : Fin 2 → ℝ) i * (![0, 1] : Fin 2 → ℝ) j),
        Fin.sum_univ_two]
      have ha : ∑ j ∈ Finset.Iic (0 : Fin 2),
          pBar 0 j * (![0, 1] : Fin 2 → ℝ) 0 * (![0, 1] : Fin 2 → ℝ) j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp
      have hb : ∑ j ∈ Finset.Iic (1 : Fin 2),
          pBar 1 j * (![0, 1] : Fin 2 → ℝ) 1 * (![0, 1] : Fin 2 → ℝ) j = 5 := by
        rw [Finset.sum_eq_single 1 (fun b _ hne ↦ by fin_cases b <;> simp_all) (by simp)]
        norm_num [pBar]
      rw [ha, hb, zero_add]
    have h1 : Optimization.discreteBudgetMax 1
        (fun q : LowerTriPair 2 ↦ Δp q.1.1 q.1.2 * l' ![1, 0] q) = 6 := by
      rw [discreteBudgetMax_one_eq_of_max (i₀ := ⟨(0, 0), le_rfl⟩)]
      · norm_num [Δp, l']
      · rintro ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [Δp, l']
      · norm_num [Δp, l']
    have h2 : Optimization.discreteBudgetMax 1
        (fun q : LowerTriPair 2 ↦ Δp q.1.1 q.1.2 * l' ![0, 1] q) = 1 := by
      rw [discreteBudgetMax_one_eq_of_max (i₀ := ⟨(1, 1), le_rfl⟩)]
      · norm_num [Δp, l']
      · rintro ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [Δp, l']
      · norm_num [Δp, l']
    rw [iInf_pair, hpt _ (Or.inl rfl), hpt _ (Or.inr rfl), hsum1, hsum2, h1, h2, ← coe_min_ereal]
    exact congrArg Real.toEReal (by norm_num)
  have horacle := (binaryQp_gammaCounterpart_eq_pseudoLin hX pBar Δp hΔp 1).symm.trans hgamma
  simpa using And.intro hX (And.intro hΔp (And.intro hgamma horacle))

end BinaryQP

end Papers.arxiv_2304_01688
