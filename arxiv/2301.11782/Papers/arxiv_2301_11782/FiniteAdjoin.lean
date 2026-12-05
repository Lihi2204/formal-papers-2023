module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Broucke, Athanasios Kouroupis,
   Karl-Mikael Perfekt, "A note on Bohr’s theorem for Beurling integer systems",
   arXiv:2301.11782, https://arxiv.org/abs/2301.11782v1, DOI:
   https://doi.org/10.1007/s00208-023-02756-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.Beurling.Zeta

import Mathlib.Data.Finsupp.Encodable

/-!
# Adjoining Finitely Many Beurling Primes and Diophantine Approximation

This module formalizes the measure-theoretic Diophantine approximation results for Beurling prime
and integer systems from `D12.tex`, covering gap-exponent bounds,
single-prime adjoining (generalizing the paper's standing $C > 0$ convention on the primed integer
sequence to arbitrary $C \in \mathbb{R}$, and deriving the unprimed bound whenever $0 \le C'$),
finite-tuple adjoining and coordinatewise perturbation, the metric bound on the Beurling
irrationality measure, and non-vacuity on the classical primes.

## Main declarations

- `Papers.arxiv_2301_11782.neg_one_le_of_hasPolyGap`,
  `Papers.arxiv_2301_11782.integerSeq_le_of_subset`,
  `Papers.arxiv_2301_11782.unprimed_gap_le_of_subset`,
  `Papers.arxiv_2301_11782.satisfiesBohrCondition_zetaFreqSeq_iff_exists_hasPolyGap`
- `Papers.arxiv_2301_11782.ae_adjoin_hasPolyGap_of_isPrimeSet`,
  `Papers.arxiv_2301_11782.ae_adjoin_hasPolyGap`
- `Papers.arxiv_2301_11782.ae_adjoin_fin_satisfiesBohrCondition_of_hasPolyGap`,
  `Papers.arxiv_2301_11782.ae_ordinaryPrimeSet_union_satisfiesBohrCondition`,
  `Papers.arxiv_2301_11782.exists_fin_isPrimeSet_satisfiesBohrCondition`
- `Papers.arxiv_2301_11782.ae_irrationalityMeasure_le_two_mul_zetaAbscissa_of_isPrimeSet`,
  `Papers.arxiv_2301_11782.ae_irrationalityMeasure_le_two_mul_zetaAbscissa`,
  `Papers.arxiv_2301_11782.exists_isPrimeSeq_hasPolyGap_zetaAbscissa_lt_top`

## Source correspondence

- `D12.tex`, Equation `(4)` (`\eqref{BCalt}`):
  `Papers.arxiv_2301_11782.satisfiesBohrCondition_zetaFreqSeq_iff_exists_hasPolyGap`.
- `D12.tex`, Lemma 2.1:
  `Papers.arxiv_2301_11782.ae_adjoin_hasPolyGap_of_isPrimeSet`,
  `Papers.arxiv_2301_11782.ae_adjoin_hasPolyGap`.
- `D12.tex`, Theorem 1.1 and Section 2 finite-tuple
  perturbation (`\label{primesae}` proof):
  `Papers.arxiv_2301_11782.ae_adjoin_fin_satisfiesBohrCondition_of_hasPolyGap`,
  `Papers.arxiv_2301_11782.ae_ordinaryPrimeSet_union_satisfiesBohrCondition`,
  `Papers.arxiv_2301_11782.exists_fin_isPrimeSet_satisfiesBohrCondition`.
- `D12.tex`, Proposition 3.1:
  `Papers.arxiv_2301_11782.ae_irrationalityMeasure_le_two_mul_zetaAbscissa_of_isPrimeSet`,
  `Papers.arxiv_2301_11782.ae_irrationalityMeasure_le_two_mul_zetaAbscissa`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11782

open PaperLib.Beurling Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Gap Exponent Bounds, Sub-Semigroup Monotonicity, and Bohr–PolyGap Equivalence -/

/-- Any sequence $\nu : \mathbb{N} \to \mathbb{R}$ satisfying `Beurling.HasPolyGap` with exponent
$C \in \mathbb{R}$ necessarily satisfies $-1 \le C$. -/
theorem neg_one_le_of_hasPolyGap {ν : ℕ → ℝ} {c C : ℝ} (hgap : HasPolyGap ν c C) : -1 ≤ C := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp ((tendsto_rpow_atTop (by linarith : 0 < -C - 1)).comp
    ((tendsto_atTop_of_rpow_gap hgap.strictMono hgap.one_le_zero hgap.c_pos hgap.gap_le).comp
      (tendsto_add_atTop_nat 1))) (1 / c)).exists
  have hν0 : 0 < ν n :=
    zero_lt_one.trans_le (hgap.one_le_zero.trans (hgap.strictMono.monotone (Nat.zero_le n)))
  have hν1 : 0 < ν (n + 1) := hν0.trans (hgap.strictMono (Nat.lt_succ_self n))
  have hpow : (ν (n + 1)) ^ (-C) = (ν (n + 1)) ^ (-C - 1) * ν (n + 1) := by
    rw [← Real.rpow_add_one hν1.ne']; ring_nf
  have hge : ν (n + 1) ≤ c * (ν (n + 1)) ^ (-C) := by
    rw [hpow, ← mul_assoc]; exact le_mul_of_one_le_left hν1.le ((div_le_iff₀' hgap.c_pos).mp hn)
  linarith [hgap.gap_le n]

/-- Enlarging a nonempty Beurling prime set $P_1 \subseteq P_2$ decreases or preserves the $n$-th
Beurling integer: $\nu_{P_2, n} \le \nu_{P_1, n}$ for all $n \in \mathbb{N}$. -/
theorem integerSeq_le_of_subset {P₁ P₂ : Set ℝ} (hP₁ : IsPrimeSet P₁) (hne₁ : P₁.Nonempty)
    (hP₂ : IsPrimeSet P₂) (hne₂ : P₂.Nonempty) (hsub : P₁ ⊆ P₂) (n : ℕ) :
    integerSeq hP₂ hne₂ n ≤ integerSeq hP₁ hne₁ n := by
  let idx : ℕ → ℕ := fun k ↦ (integerOrderIsoNat hP₂ hne₂).symm
    ⟨integerSeq hP₁ hne₁ k, integers_mono hsub (integerSeq_mem_integers hP₁ hne₁ k)⟩
  have hmono : StrictMono idx := fun _ _ hab ↦
    (integerOrderIsoNat hP₂ hne₂).symm.strictMono (integerSeq_strictMono hP₁ hne₁ hab)
  refine ((integerSeq_strictMono hP₂ hne₂).monotone (hmono.id_le n)).trans_eq ?_
  rw [← coe_integerOrderIsoNat_apply, OrderIso.apply_symm_apply]

/-- When $P_1 \subseteq P_2$ and $0 \le C$, a polynomial gap bound
$\nu_{P_2, n+1} - \nu_{P_2, n} \ge c \nu_{P_2, n+1}^{-C}$ implies the unprimed bound
$\nu_{P_2, n+1} - \nu_{P_2, n} \ge c \nu_{P_1, n+1}^{-C}$. -/
theorem unprimed_gap_le_of_subset {P₁ P₂ : Set ℝ} (hP₁ : IsPrimeSet P₁) (hne₁ : P₁.Nonempty)
    (hP₂ : IsPrimeSet P₂) (hne₂ : P₂.Nonempty) (hsub : P₁ ⊆ P₂) {c C : ℝ} (hC : 0 ≤ C)
    (hgap : HasPolyGap (integerSeq hP₂ hne₂) c C) (n : ℕ) :
    c * (integerSeq hP₁ hne₁ (n + 1)) ^ (-C) ≤
      integerSeq hP₂ hne₂ (n + 1) - integerSeq hP₂ hne₂ n :=
  (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (integerSeq_pos hP₂ hne₂ (n + 1))
      (integerSeq_le_of_subset hP₁ hne₁ hP₂ hne₂ hsub (n + 1)) (neg_nonpos.mpr hC))
    hgap.c_pos.le).trans (hgap.gap_le n)

/-- For any nonempty Beurling prime set $P$, the logarithmic frequency sequence
`Beurling.zetaFreqSeq` satisfies Bohr's condition if and only if `Beurling.integerSeq` satisfies
`Beurling.HasPolyGap` for some $c, C \in \mathbb{R}$. -/
theorem satisfiesBohrCondition_zetaFreqSeq_iff_exists_hasPolyGap {P : Set ℝ}
    (hP : IsPrimeSet P) (hne : P.Nonempty) :
    SatisfiesBohrCondition (zetaFreqSeq hP hne) ↔
      ∃ c C : ℝ, HasPolyGap (integerSeq hP hne) c C := by
  rw [funext (zetaFreqSeq_def hP hne),
    satisfiesBohrCondition_log_iff_rpow (integerSeq_strictMono hP hne) (one_le_integerSeq hP hne 0)]
  refine ⟨fun ⟨c₁, hc₁, c₂, _, hgap⟩ ↦
    ⟨c₁, c₂, hc₁, integerSeq_strictMono hP hne, one_le_integerSeq hP hne 0, hgap⟩, ?_⟩
  rintro ⟨c, C, hgap⟩
  refine ⟨c, hgap.c_pos, max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun n ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (one_le_integerSeq hP hne (n + 1)) (neg_le_neg (le_max_left C 1)))
    hgap.c_pos.le).trans (hgap.gap_le n)

private lemma tsum_prod_ennreal_mul_lt_top {α β : Type*} {F : α → ℝ≥0∞} {G : β → ℝ≥0∞}
    (hF : (∑' a, F a) < ⊤) (hG : (∑' b, G b) < ⊤) : (∑' p : α × β, F p.1 * G p.2) < ⊤ := by
  rw [tsum_prod (f := fun a b ↦ F a * G b)]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]; exact ENNReal.mul_lt_top hF hG

private lemma one_div_ceil_add_one_le {x : ℝ} (hx : 0 < x) : 1 / ((⌈1 / x⌉₊ : ℝ) + 1) ≤ x :=
  (div_le_iff₀ (by positivity)).mpr
    (by linarith [(div_lt_iff₀ hx).mp ((Nat.le_ceil (1 / x)).trans_lt (lt_add_one _))])

private lemma coe_toReal_zetaAbscissa {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (hσ : zetaAbscissa P < ⊤) : ((zetaAbscissa P).toReal : EReal) = zetaAbscissa P :=
  EReal.coe_toReal hσ.ne fun hbot ↦
    EReal.coe_ne_bot (0 : ℝ) (le_antisymm (hbot ▸ zetaAbscissa_nonneg hP hne) bot_le)

/-! ### 2. Adjoining Almost Any Single Prime Preserves Polynomial Gaps -/

private lemma log_mem_span_of_mem_integers {P : Set ℝ} (hP : IsPrimeSet P) {x : ℝ}
    (hx : x ∈ integers P) : Real.log x ∈ Submodule.span ℚ (Real.log '' P) := by
  rw [mem_integers_iff] at hx; induction hx using Submonoid.closure_induction with
  | mem p hp => exact Submodule.subset_span ⟨p, hp, rfl⟩
  | one => rw [Real.log_one]; exact Submodule.zero_mem _
  | mul a b ha_mem hb_mem ha hb =>
    rw [Real.log_mul (hP.pos_of_mem_integers (mem_integers_iff.mpr ha_mem)).ne'
      (hP.pos_of_mem_integers (mem_integers_iff.mpr hb_mem)).ne']; exact Submodule.add_mem _ ha hb

private noncomputable def goodIndep (P₀ : Set ℝ) {N : ℕ} (q : Fin N → ℝ) : Prop :=
  ∀ (r₀ : P₀ →₀ ℚ) (r : Fin N → ℚ), (r₀ ≠ 0 ∨ r ≠ 0) →
    Finsupp.linearCombination ℚ (fun p : P₀ ↦ Real.log p.1) r₀ +
      ∑ i : Fin N, r i • Real.log (q i) ≠ 0

private lemma goodIndep_zero {P₀ : Set ℝ} (hP₀ : IsPrimeSet P₀) (q : Fin 0 → ℝ) :
    goodIndep P₀ q := fun r₀ r hne_r hsum ↦ by
  have hr₀ : r₀ ≠ 0 := hne_r.resolve_right (not_not.mpr (Subsingleton.elim r 0))
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hsum
  exact hr₀ (hP₀.linearIndependent_log (by rw [hsum, map_zero]))

private lemma goodIndep_insertNth_zero {P₀ : Set ℝ} {N : ℕ} {y : Fin N → ℝ} {x : ℝ}
    (hgood_y : goodIndep P₀ y)
    (hlog : Real.log x ∉ Submodule.span ℚ (Real.log '' (P₀ ∪ Set.range y))) :
    goodIndep P₀ (Fin.insertNth (α := fun _ : Fin (N + 1) ↦ ℝ) 0 x y) := by
  set S := Submodule.span ℚ (Real.log '' (P₀ ∪ Set.range y)); intro r₀ r hne hsum
  rw [Fin.sum_univ_succ, Fin.insertNth_apply_same] at hsum
  simp_rw [show ∀ j : Fin N, Fin.insertNth (α := fun _ : Fin (N + 1) ↦ ℝ) 0 x y j.succ = y j from
    fun j ↦ Fin.insertNth_apply_succAbove (α := fun _ : Fin (N + 1) ↦ ℝ) 0 x y j] at hsum
  have hr0 : r 0 = 0 := by
    by_contra hr0_ne
    have hmem_r₀ : Finsupp.linearCombination ℚ (fun p : P₀ ↦ Real.log p.1) r₀ ∈ S := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact Submodule.sum_mem S fun p _ ↦ Submodule.smul_mem S _
        (Submodule.subset_span ⟨p.1, Or.inl p.2, rfl⟩)
    have hmem_y : ∑ j : Fin N, r j.succ • Real.log (y j) ∈ S :=
      Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S _
        (Submodule.subset_span ⟨y j, Or.inr ⟨j, rfl⟩, rfl⟩)
    have hsmul : r 0 • Real.log x ∈ S := by
      rw [eq_neg_of_add_eq_zero_right (by linarith :
        (Finsupp.linearCombination ℚ (fun p : P₀ ↦ Real.log p.1) r₀ +
          ∑ j : Fin N, r j.succ • Real.log (y j)) + r 0 • Real.log x = 0)]
      exact Submodule.neg_mem S (Submodule.add_mem S hmem_r₀ hmem_y)
    have hmem := Submodule.smul_mem S (r 0)⁻¹ hsmul
    rw [smul_smul, inv_mul_cancel₀ hr0_ne, one_smul] at hmem; exact hlog hmem
  rw [hr0, zero_smul, zero_add] at hsum
  refine hgood_y r₀ (fun j ↦ r j.succ) (hne.imp_right fun hr hsucc ↦ hr ?_) hsum
  ext i; cases i using Fin.cases with | zero => exact hr0 | succ j => exact congrFun hsucc j

private lemma range_insertNth_zero {N : ℕ} (x : ℝ) (y : Fin N → ℝ) :
    Set.range (Fin.insertNth (α := fun _ : Fin (N + 1) ↦ ℝ) 0 x y) = Set.range y ∪ {x} := by
  ext z; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  refine ⟨?_, by rintro (⟨j, rfl⟩ | rfl); exacts [⟨j.succ, by simp⟩, ⟨0, by simp⟩]⟩
  rintro ⟨i, rfl⟩; cases i using Fin.cases with
  | zero => exact Or.inr (by simp)
  | succ j => exact Or.inl ⟨j, by simp⟩

private lemma isPrimeSet_of_goodIndep {P₀ : Set ℝ} (hP₀ : IsPrimeSet P₀) {N : ℕ}
    {q : Fin N → ℝ} (hq1 : ∀ i, 1 < q i) (hgood : goodIndep P₀ q) :
    IsPrimeSet (P₀ ∪ Set.range q) := by
  classical
  have hq_inj : Function.Injective q := fun i j heq ↦ by
    by_contra hij
    refine hgood 0 (Pi.single i 1 - Pi.single j 1)
      (Or.inr fun h ↦ by simpa [hij] using congrFun h i) ?_
    simp only [map_zero, zero_add, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_single i (fun k hk ↦ by simp [Pi.single_eq_of_ne hk]),
      Fintype.sum_eq_single j (fun k hk ↦ by simp [Pi.single_eq_of_ne hk])]; simp [heq]
  have hq_notP : ∀ i : Fin N, q i ∉ P₀ := fun i hp ↦
    hgood (Finsupp.single ⟨q i, hp⟩ 1) (Pi.single i (-1))
      (Or.inl (Finsupp.single_ne_zero.mpr one_ne_zero)) (by
        rw [Fintype.sum_eq_single i (fun k hk ↦ by simp [Pi.single_eq_of_ne hk])]
        simp [Finsupp.linearCombination_single])
  refine isPrimeSet_iff.mpr ⟨by rintro p (hp | ⟨i, rfl⟩); exacts [hP₀.one_lt hp, hq1 i],
    fun x ↦ ((hP₀.finite_inter_Ioc x).union (Set.finite_range q)).subset
      fun p ⟨hp, h1, hx⟩ ↦ hp.imp (fun h ↦ ⟨h, h1, hx⟩) id,
    linearIndependent_iff'.mpr fun s g hsum p₀ hp₀ ↦ ?_⟩
  by_contra hgp₀
  let r₀ : P₀ →₀ ℚ :=
    ∑ p ∈ s.attach, if hp : p.1.1 ∈ P₀ then Finsupp.single ⟨p.1.1, hp⟩ (g p.1) else 0
  let r : Fin N → ℚ := fun i ↦ ∑ p ∈ s, if p.1 = q i then g p else 0
  have hne : r₀ ≠ 0 ∨ r ≠ 0 := by
    by_cases hp₀P : p₀.1 ∈ P₀
    · refine Or.inl fun hr₀ ↦ hgp₀ ?_
      have happ := congrArg (Finsupp.lapply (R := ℚ) (⟨p₀.1, hp₀P⟩ : P₀)) hr₀
      simp only [r₀, map_sum, map_zero, Finsupp.lapply_apply] at happ
      rw [Finset.sum_eq_single ⟨p₀, hp₀⟩] at happ
      · simpa [hp₀P] using happ
      · intro p _ hp_ne; split_ifs with hpP
        · simp only [Finsupp.single_apply, ite_eq_right_iff]; intro heq
          have hp_eq : p = ⟨p₀, hp₀⟩ :=
            Subtype.ext (Subtype.ext (congrArg (Subtype.val : P₀ → ℝ) heq))
          exact absurd hp_eq hp_ne
        · rfl
      · exact fun h ↦ absurd (Finset.mem_attach _ _) h
    · obtain ⟨i, hi⟩ := p₀.2.resolve_left hp₀P
      refine Or.inr fun hr ↦ hgp₀ ?_
      have happ := congrFun hr i; simp only [r, Pi.zero_apply] at happ
      rwa [Finset.sum_eq_single p₀ (fun p _ hp ↦ ite_eq_right fun h ↦ hp (Subtype.ext (h.trans hi)))
        (fun h ↦ absurd hp₀ h), ite_eq_left hi.symm] at happ
  refine hgood r₀ r hne ?_
  have hsum1 : Finsupp.linearCombination ℚ (fun p : P₀ ↦ Real.log p.1) r₀ =
      ∑ p ∈ s, if p.1 ∈ P₀ then g p • Real.log p.1 else 0 := by
    simp only [r₀, map_sum, ← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp [Finsupp.linearCombination_single]
  have hsum2 : ∑ i : Fin N, r i • Real.log (q i) =
      ∑ p ∈ s, if p.1 ∉ P₀ then g p • Real.log p.1 else 0 := by
    simp_rw [r, Finset.sum_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs with hpP
    · exact Finset.sum_eq_zero fun i _ ↦ by
        rw [ite_eq_right fun h : p.1 = q i ↦ hq_notP i (h ▸ hpP), zero_smul]
    · obtain ⟨i₀, hi₀⟩ := p.2.resolve_left hpP
      rw [Fintype.sum_eq_single i₀ fun i hi ↦ by
        rw [ite_eq_right fun h : p.1 = q i ↦ hi (hq_inj (hi₀.trans h)).symm, zero_smul]]
      rw [ite_eq_left hi₀.symm, hi₀]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hsum; split_ifs <;> simp

private lemma isPrimeSet_union_singleton_of_log_notMem_span {P : Set ℝ} (hP : IsPrimeSet P)
    {q' : ℝ} (hq' : 1 < q') (hlog : Real.log q' ∉ Submodule.span ℚ (Real.log '' P)) :
    IsPrimeSet (P ∪ {q'}) := by
  let y : Fin 0 → ℝ := Fin.elim0
  have hy_empty : Set.range y = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ Fin.elim0 i
  have hP' := isPrimeSet_of_goodIndep hP
    (fun i ↦ Fin.cases (by simpa using hq') (fun j ↦ Fin.elim0 j) i)
    (goodIndep_insertNth_zero (goodIndep_zero hP y) (by rwa [hy_empty, Set.union_empty]))
  rwa [range_insertNth_zero, hy_empty, Set.empty_union] at hP'

private lemma volume_log_mem_span_eq_zero {P : Set ℝ} (hP : IsPrimeSet P) :
    volume {q' : ℝ | 1 < q' ∧ Real.log q' ∈ Submodule.span ℚ (Real.log '' P)} = 0 := by
  let L : Set ℝ := Real.log '' P
  have : Countable L := (hP.countable.image Real.log).to_subtype
  have hspan_cnt : (Submodule.span ℚ L : Set ℝ).Countable := by
    refine (Set.countable_range (fun c : L →₀ ℚ ↦ (c.sum fun i a ↦ (a : ℝ) * i.1 : ℝ))).mono ?_
    intro x hx
    rw [SetLike.mem_coe, ← Subtype.range_coe (s := L),
      Finsupp.mem_span_range_iff_exists_finsupp] at hx
    obtain ⟨c, rfl⟩ := hx; exact ⟨c, by simp only [Finsupp.sum, Rat.smul_def]⟩
  refine ((hspan_cnt.image Real.exp).mono ?_).measure_zero volume
  exact fun q' ⟨hq'1, hq'm⟩ ↦ ⟨Real.log q', hq'm, Real.exp_log (zero_lt_one.trans hq'1)⟩

private lemma abs_sub_mul_pow_le_abs_pow_sub {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    |u - v| * u ^ k ≤ |u ^ (k + 1) - v ^ (k + 1)| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : |u - v| * u ^ (k + 1) ≤ |u ^ (k + 1) - v ^ (k + 1)| * u := by
      rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ih hu
    refine hmul.trans ?_
    rcases le_total v u with hvu | huv
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _)),
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu _))]
      nlinarith [mul_le_mul_of_nonneg_right hvu (pow_nonneg hv (k + 1)), pow_succ' v (k + 1),
        pow_succ u (k + 1)]
    · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu huv _)),
        abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu huv _))]
      nlinarith [mul_le_mul_of_nonneg_right huv (pow_nonneg hv (k + 1)), pow_succ' v (k + 1),
        pow_succ u (k + 1)]

private lemma mem_diophantine_Icc_of_pow_sub_le {x₀ B₀ δ q' w A : ℝ} (hx₀ : 1 < x₀)
    (hδ : 0 < δ) (hq' : q' ∈ Set.Icc x₀ B₀) (hw : 0 ≤ w) (hA : 0 ≤ A) (k : ℕ)
    (hclose : |(q') ^ (k + 1) - w| ≤ (q') ^ (((k + 1 : ℕ) : ℝ) * (1 - δ)) * A) :
    q' ∈ Set.Icc
      (w ^ (1 / ((k + 1 : ℕ) : ℝ)) -
        (if 1 ≤ δ * ((k + 1 : ℕ) : ℝ) then x₀ ^ (1 - δ * ((k + 1 : ℕ) : ℝ)) else B₀) * A)
      (w ^ (1 / ((k + 1 : ℕ) : ℝ)) +
        (if 1 ≤ δ * ((k + 1 : ℕ) : ℝ) then x₀ ^ (1 - δ * ((k + 1 : ℕ) : ℝ)) else B₀) * A) := by
  set j : ℝ := ((k + 1 : ℕ) : ℝ); have hj_pos : 0 < j := by positivity
  have hq'_gt : 1 < q' := hx₀.trans_le hq'.1; have hq'_pos : 0 < q' := zero_lt_one.trans hq'_gt
  let v : ℝ := w ^ (1 / j)
  have hv_pow : v ^ (k + 1) = w := by
    rw [← Real.rpow_natCast v (k + 1), ← Real.rpow_mul hw, one_div_mul_cancel hj_pos.ne',
      Real.rpow_one]
  have hdiv : |q' - v| ≤ (q') ^ (1 - δ * j) * A := by
    refine ((le_div_iff₀ (pow_pos hq'_pos k)).mpr
      ((hv_pow ▸ abs_sub_mul_pow_le_abs_pow_sub hq'_pos.le (Real.rpow_nonneg hw _) k).trans
        hclose)).trans_eq ?_
    rw [mul_div_right_comm, ← Real.rpow_natCast q' k, ← Real.rpow_sub hq'_pos]
    congr 2; simp only [j]; push_cast; ring
  have hg_le : (q') ^ (1 - δ * j) ≤ (if 1 ≤ δ * j then x₀ ^ (1 - δ * j) else B₀) := by
    split_ifs with h1
    · exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hx₀) hq'.1 (by linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le hq'_gt.le (by nlinarith : 1 - δ * j ≤ 1)).trans
        ((Real.rpow_one q').trans_le hq'.2)
  have habs := abs_le.mp (hdiv.trans (mul_le_mul_of_nonneg_right hg_le hA))
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

private lemma exists_pow_mul_mem_integers_union_singleton {P : Set ℝ} {q' z : ℝ}
    (hz : z ∈ integers (P ∪ {q'})) : ∃ (a : ℕ) (y : ℝ), y ∈ integers P ∧ z = (q') ^ a * y := by
  rw [mem_integers_iff] at hz
  induction hz using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with hpP | rfl
    · exact ⟨0, p, subset_integers P hpP, by simp⟩
    · exact ⟨1, 1, one_mem_integers P, by simp⟩
  | one => exact ⟨0, 1, one_mem_integers P, by simp⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨a₁, y₁, hy₁, rfl⟩ := ih₁; obtain ⟨a₂, y₂, hy₂, rfl⟩ := ih₂
    exact ⟨a₁ + a₂, y₁ * y₂, (integers P).mul_mem hy₁ hy₂, by rw [pow_add]; ring⟩

private lemma integerSeq_succ_le_mul_prime {P : Set ℝ} (hP : IsPrimeSet P) {q' : ℝ}
    (hq' : q' ∈ P) (hne : P.Nonempty) (n : ℕ) :
    integerSeq hP hne (n + 1) ≤ q' * integerSeq hP hne n := by
  obtain ⟨r, hr⟩ : q' * integerSeq hP hne n ∈ Set.range (integerSeq hP hne) := by
    rw [range_integerSeq hP hne]
    exact (integers P).mul_mem (subset_integers P hq') (integerSeq_mem_integers hP hne n)
  have hnr : n < r := (integerSeq_strictMono hP hne).lt_iff_lt.mp
    (hr.symm ▸ lt_mul_of_one_lt_left (integerSeq_pos hP hne n) (hP.one_lt hq'))
  exact ((integerSeq_strictMono hP hne).monotone (Nat.succ_le_of_lt hnr)).trans_eq hr

private lemma diophantine_prod_le_abs_sub {q' z₁ z₂ u v c₀ δ σ_c : ℝ} {d k : ℕ}
    (hq' : 1 < q') (hc₀ : 0 < c₀) (hδ : 0 < δ) (hσ : 0 ≤ σ_c) (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hz₁ : z₁ = (q') ^ d * u) (hz₂ : z₂ = (q') ^ (d + (k + 1)) * v)
    (hdio : c₀ * (q') ^ (((k + 1 : ℕ) : ℝ) * (1 - δ)) *
        u ^ (-(σ_c + δ)) * v ^ (-(σ_c + δ)) ≤ |(q') ^ (k + 1) - u / v|) :
    c₀ * z₁ ^ (-(σ_c + δ)) * z₂ ^ (1 - (σ_c + δ)) ≤ |z₂ - z₁| := by
  set C₀ : ℝ := σ_c + δ; set j : ℝ := ((k + 1 : ℕ) : ℝ)
  have hq'_pos : 0 < q' := zero_lt_one.trans hq'
  have hdiff : (q') ^ d * v * |(q') ^ (k + 1) - u / v| = |z₂ - z₁| := by
    rw [← abs_of_pos (mul_pos (pow_pos hq'_pos d) hv_pos), ← abs_mul]
    congr 1; rw [hz₁, hz₂, pow_add]; field_simp [hv_pos.ne']; ring
  have hz₁_pow : z₁ ^ (-C₀) = (q') ^ ((d : ℝ) * (-C₀)) * u ^ (-C₀) := by
    rw [hz₁, Real.mul_rpow (pow_nonneg hq'_pos.le d) hu_pos.le, ← Real.rpow_natCast q' d,
      ← Real.rpow_mul hq'_pos.le]
  have hz₂_pow : z₂ ^ (1 - C₀) =
      (q') ^ (((d + (k + 1) : ℕ) : ℝ) * (1 - C₀)) * (v * v ^ (-C₀)) := by
    rw [hz₂, Real.mul_rpow (pow_nonneg hq'_pos.le _) hv_pos.le, ← Real.rpow_natCast q',
      ← Real.rpow_mul hq'_pos.le, show v ^ (1 - C₀) = v ^ (1 + -C₀) by ring_nf,
      Real.rpow_add hv_pos, Real.rpow_one]
  have hexp_le : (q') ^ ((d : ℝ) * (-C₀) + ((d + (k + 1) : ℕ) : ℝ) * (1 - C₀)) ≤
      (q') ^ ((d : ℝ) + j * (1 - δ)) :=
    Real.rpow_le_rpow_of_exponent_le hq'.le (by simp only [C₀, j]; push_cast; nlinarith)
  calc c₀ * z₁ ^ (-C₀) * z₂ ^ (1 - C₀)
      = c₀ * (q') ^ ((d : ℝ) * (-C₀) + ((d + (k + 1) : ℕ) : ℝ) * (1 - C₀)) *
          (u ^ (-C₀) * v * v ^ (-C₀)) := by rw [hz₁_pow, hz₂_pow, Real.rpow_add hq'_pos]; ring
    _ ≤ c₀ * (q') ^ ((d : ℝ) + j * (1 - δ)) * (u ^ (-C₀) * v * v ^ (-C₀)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hc₀.le) (by positivity)
    _ = (q') ^ d * v * (c₀ * (q') ^ (j * (1 - δ)) * u ^ (-C₀) * v ^ (-C₀)) := by
        rw [Real.rpow_add hq'_pos, Real.rpow_natCast]; ring
    _ ≤ |z₂ - z₁| := hdiff ▸ mul_le_mul_of_nonneg_left hdio (by positivity)

private lemma hasPolyGap_union_singleton_of_diophantine {P : Set ℝ} (hP : IsPrimeSet P)
    (hne : P.Nonempty) {c C : ℝ} (hgap : HasPolyGap (integerSeq hP hne) c C)
    {ε q' c₀ : ℝ} (hε : 0 < ε) (hq' : 1 < q') (hc₀ : 0 < c₀) (hP' : IsPrimeSet (P ∪ {q'}))
    (hdio : ∀ m l k : ℕ, c₀ * (q') ^ (((k + 1 : ℕ) : ℝ) * (1 - ε / 6)) *
        (integerSeq hP hne m) ^ (-((zetaAbscissa P).toReal + ε / 6)) *
        (integerSeq hP hne l) ^ (-((zetaAbscissa P).toReal + ε / 6)) ≤
      |(q') ^ (k + 1) - integerSeq hP hne m / integerSeq hP hne l|) :
    ∃ c' : ℝ, 0 < c' ∧ HasPolyGap (integerSeq hP' ⟨q', Or.inr rfl⟩) c'
      (max C (2 * (zetaAbscissa P).toReal - 1 + ε)) := by
  let hne' : (P ∪ {q'}).Nonempty := ⟨q', Or.inr rfl⟩
  set ν := integerSeq hP hne; set ν' := integerSeq hP' hne'
  set σ_c : ℝ := (zetaAbscissa P).toReal; set δ : ℝ := ε / 6; set C₀ : ℝ := σ_c + δ
  set C' : ℝ := max C (2 * σ_c - 1 + ε)
  have hσ_nn : 0 ≤ σ_c := EReal.toReal_nonneg (zetaAbscissa_nonneg hP hne)
  have hδ_pos : 0 < δ := div_pos hε (by norm_num); have hq'_pos : 0 < q' := zero_lt_one.trans hq'
  let κ : ℝ := min 1 ((q') ^ (C₀ - 1)); let c' : ℝ := min c (c₀ * κ)
  have hc'_pos : 0 < c' :=
    lt_min hgap.c_pos (mul_pos hc₀ (lt_min zero_lt_one (Real.rpow_pos_of_pos hq'_pos _)))
  refine ⟨c', hc'_pos, hc'_pos, integerSeq_strictMono hP' hne',
    one_le_integerSeq hP' hne' 0, fun n ↦ ?_⟩
  have hν'1_ge : 1 ≤ ν' (n + 1) := one_le_integerSeq hP' hne' (n + 1)
  have hν'1_pos : 0 < ν' (n + 1) := integerSeq_pos hP' hne' (n + 1)
  have hν'n_pos : 0 < ν' n := integerSeq_pos hP' hne' n
  have hν'_lt : ν' n < ν' (n + 1) := integerSeq_strictMono hP' hne' (Nat.lt_succ_self n)
  have hrpow_C : (ν' (n + 1)) ^ (-C') ≤ (ν' (n + 1)) ^ (-C) :=
    Real.rpow_le_rpow_of_exponent_le hν'1_ge (neg_le_neg (le_max_left _ _))
  have hrpow_C₀ : (ν' (n + 1)) ^ (-C') ≤ (ν' (n + 1)) ^ (-C₀) * (ν' (n + 1)) ^ (1 - C₀) := by
    have : 2 * C₀ - 1 ≤ C' :=
      (by dsimp [C₀, δ]; linarith : 2 * C₀ - 1 ≤ 2 * σ_c - 1 + ε).trans (le_max_right _ _)
    exact (Real.rpow_le_rpow_of_exponent_le hν'1_ge (by linarith : -C' ≤ 1 - 2 * C₀)).trans_eq
      (by rw [← Real.rpow_add hν'1_pos]; congr 1; ring)
  have hexp : ∀ r : ℕ, ∃ a m : ℕ, ν' r = (q') ^ a * ν m := fun r ↦ by
    obtain ⟨a, y, hy, heq⟩ :=
      exists_pow_mul_mem_integers_union_singleton (integerSeq_mem_integers hP' hne' r)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, ν m = y := by rw [← Set.mem_range, range_integerSeq hP hne]; exact hy
    exact ⟨a, m, heq⟩
  obtain ⟨a, m, ha_eq⟩ := hexp (n + 1); obtain ⟨b, l, hb_eq⟩ := hexp n
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
    have hν'n_rpow : κ * (ν' (n + 1)) ^ (1 - C₀) ≤ (ν' n) ^ (1 - C₀) := by
      rcases le_or_gt 0 (1 - C₀) with h1C | h1C
      · have hr1 := Real.rpow_le_rpow (div_pos hν'1_pos hq'_pos).le
          ((div_le_iff₀' hq'_pos).mpr (integerSeq_succ_le_mul_prime hP' (Or.inr rfl) hne' n)) h1C
        rw [Real.div_rpow hν'1_pos.le hq'_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hq'_pos.le, show -(1 - C₀) = C₀ - 1 by ring, mul_comm] at hr1
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.rpow_nonneg hν'1_pos.le _)).trans hr1
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (Real.rpow_nonneg hν'1_pos.le _)).trans
          ((one_mul _).trans_le (Real.rpow_le_rpow_of_nonpos hν'n_pos hν'_lt.le h1C.le))
    have hd := diophantine_prod_le_abs_sub hq' hc₀ hδ_pos hσ_nn
      (integerSeq_pos hP hne m) (integerSeq_pos hP hne l) ha_eq hb_eq (hdio m l k)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hν'_lt)] at hd
    calc c' * (ν' (n + 1)) ^ (-C')
        ≤ (c₀ * (ν' (n + 1)) ^ (-C₀)) * (κ * (ν' (n + 1)) ^ (1 - C₀)) := by
          linarith [mul_le_mul (min_le_right c (c₀ * κ)) hrpow_C₀
            (Real.rpow_nonneg hν'1_pos.le _) (by positivity)]
      _ ≤ c₀ * (ν' (n + 1)) ^ (-C₀) * (ν' n) ^ (1 - C₀) :=
          mul_le_mul_of_nonneg_left hν'n_rpow (by positivity)
      _ ≤ ν' (n + 1) - ν' n := hd
  · have hlm_lt : l < m := (integerSeq_strictMono hP hne).lt_iff_lt.mp
      (lt_of_mul_lt_mul_left (ha_eq ▸ hb_eq ▸ hν'_lt) (pow_nonneg hq'_pos.le a))
    obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hl_le : ν l ≤ ν m₀ := (integerSeq_strictMono hP hne).monotone (Nat.le_of_lt_succ hlm_lt)
    have hqa_rpow : ((q') ^ a) ^ (-C) ≤ (q') ^ a :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hq'.le)
        (by linarith [neg_one_le_of_hasPolyGap hgap])).trans_eq (Real.rpow_one _)
    calc c' * (ν' (n + 1)) ^ (-C')
        ≤ c * (((q') ^ a) ^ (-C) * (ν (m₀ + 1)) ^ (-C)) := by
          rw [← Real.mul_rpow (pow_nonneg hq'_pos.le a) (integerSeq_pos hP hne (m₀ + 1)).le,
            ← ha_eq]
          exact mul_le_mul (min_le_left _ _) hrpow_C (Real.rpow_nonneg hν'1_pos.le _) hgap.c_pos.le
      _ ≤ (q') ^ a * (c * (ν (m₀ + 1)) ^ (-C)) := by
          nlinarith [mul_le_mul_of_nonneg_right hqa_rpow
            (Real.rpow_nonneg (integerSeq_pos hP hne (m₀ + 1)).le (-C)), hgap.c_pos]
      _ ≤ ν' (n + 1) - ν' n := by
          rw [ha_eq, hb_eq, ← mul_sub]
          exact mul_le_mul_of_nonneg_left (by linarith [hgap.gap_le m₀]) (pow_nonneg hq'_pos.le a)
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = b + (k + 1) := ⟨a - b - 1, by omega⟩
    have hc'_le_c₀ : c' ≤ c₀ :=
      (min_le_right _ _).trans (mul_le_of_le_one_right hc₀.le (min_le_left _ _))
    have hν'n_rpow : (ν' (n + 1)) ^ (-C₀) ≤ (ν' n) ^ (-C₀) :=
      Real.rpow_le_rpow_of_nonpos hν'n_pos hν'_lt.le
        (neg_nonpos.mpr (add_pos_of_nonneg_of_pos hσ_nn hδ_pos).le)
    have hd := diophantine_prod_le_abs_sub hq' hc₀ hδ_pos hσ_nn
      (integerSeq_pos hP hne l) (integerSeq_pos hP hne m) hb_eq ha_eq (hdio l m k)
    rw [abs_of_pos (sub_pos.mpr hν'_lt)] at hd
    calc c' * (ν' (n + 1)) ^ (-C')
        ≤ c₀ * ((ν' (n + 1)) ^ (-C₀) * (ν' (n + 1)) ^ (1 - C₀)) :=
          mul_le_mul hc'_le_c₀ hrpow_C₀ (Real.rpow_nonneg hν'1_pos.le _) hc₀.le
      _ ≤ c₀ * (ν' n) ^ (-C₀) * (ν' (n + 1)) ^ (1 - C₀) := by
          linarith [mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hν'n_rpow (Real.rpow_nonneg hν'1_pos.le (1 - C₀))) hc₀.le]
      _ ≤ ν' (n + 1) - ν' n := hd

private lemma summable_integers_rpow_neg {P : Set ℝ} (hP : IsPrimeSet P) {τ : ℝ}
    (hτ : zetaAbscissa P < (τ : EReal)) : Summable (fun x : integers P ↦ (x : ℝ) ^ (-τ)) := by
  have hs_re : zetaAbscissa P < (((τ : ℝ) : ℂ).re : EReal) := by simpa using hτ
  refine (summable_norm_integers_cpow_neg hP hs_re).congr fun x ↦ ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (hP.pos_of_mem_integers x.2), Complex.neg_re,
    Complex.ofReal_re]

private lemma ae_Icc_adjoin_hasPolyGap {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    {c C : ℝ} (hgap : HasPolyGap (integerSeq hP hne) c C) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∀ᵐ q' ∂(volume.restrict (Set.Icc (1 + 1 / ((K : ℝ) + 1)) ((K : ℝ) + 2))),
      ∃ (hP' : IsPrimeSet (P ∪ {q'})) (c' : ℝ), 0 < c' ∧
        HasPolyGap (integerSeq hP' ⟨q', Or.inr rfl⟩) c'
          (max C (2 * (zetaAbscissa P).toReal - 1 + ε)) := by
  let x₀ : ℝ := 1 + 1 / ((K : ℝ) + 1); let B₀ : ℝ := (K : ℝ) + 2
  have hx₀ : 1 < x₀ := lt_add_of_pos_right 1 (by positivity)
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; positivity
  set ν := integerSeq hP hne; set σ_c : ℝ := (zetaAbscissa P).toReal
  set δ : ℝ := ε / 6; set C₀ : ℝ := σ_c + δ
  have hδ_pos : 0 < δ := div_pos hε (by norm_num)
  have habsc_eq := coe_toReal_zetaAbscissa hP hne (zetaAbscissa_lt_top_of_hasPolyGap hP hne hgap)
  have hsum_a : Summable (fun m : ℕ ↦ (ν m) ^ (-C₀)) :=
    ((integerOrderIsoNat hP hne).toEquiv.summable_iff.mpr
      (summable_integers_rpow_neg hP (τ := C₀)
        (habsc_eq ▸ EReal.coe_lt_coe_iff.mpr (by linarith)))).congr fun _ ↦ by simp [ν]
  let g : ℕ → ℝ := fun k ↦
    if 1 ≤ δ * ((k + 1 : ℕ) : ℝ) then x₀ ^ (1 - δ * ((k + 1 : ℕ) : ℝ)) else B₀
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
    dsimp [g]; split_ifs; exacts [Real.rpow_nonneg (zero_lt_one.trans hx₀).le _, hB₀_pos.le]
  have hsum_g : Summable g := by
    let N₀ : ℕ := ⌊1 / δ⌋₊ + 1
    rw [← summable_nat_add_iff N₀]
    refine ((summable_geometric_of_lt_one (Real.rpow_nonneg (zero_lt_one.trans hx₀).le _)
      (Real.rpow_lt_one_of_one_lt_of_neg hx₀ (neg_lt_zero.mpr hδ_pos))).mul_left
        (x₀ ^ (1 - δ * ((N₀ + 1 : ℕ) : ℝ)))).congr fun k ↦ ?_
    have hcond : 1 ≤ δ * ((k + N₀ + 1 : ℕ) : ℝ) := by
      have hgt : 1 / δ < (N₀ : ℝ) := by push_cast [N₀]; exact Nat.lt_floor_add_one _
      push_cast; nlinarith [(div_lt_iff₀' hδ_pos).mp hgt, Nat.cast_nonneg (α := ℝ) k]
    dsimp [g]; rw [ite_eq_left hcond, ← Real.rpow_natCast (x₀ ^ (-δ)) k,
      ← Real.rpow_mul (zero_lt_one.trans hx₀).le, ← Real.rpow_add (zero_lt_one.trans hx₀)]
    congr 1; push_cast; ring
  let rad : ℕ × ℕ × ℕ → ℝ := fun p ↦ g p.2.2 * (ν p.1) ^ (-C₀) * (ν p.2.1) ^ (-C₀)
  let center : ℕ × ℕ × ℕ → ℝ := fun p ↦ (ν p.1 / ν p.2.1) ^ (1 / ((p.2.2 + 1 : ℕ) : ℝ))
  let Ω : ℕ × ℕ × ℕ → Set ℝ := fun p ↦ Set.Icc (center p - rad p) (center p + rad p)
  have htsum_ne_top : (∑' p : ℕ × ℕ × ℕ, volume (Ω p)) ≠ ⊤ := by
    have hta : (∑' m : ℕ, ENNReal.ofReal ((ν m) ^ (-C₀))) < ⊤ :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ Real.rpow_nonneg (integerSeq_pos hP hne m).le _) hsum_a) ▸ ENNReal.ofReal_lt_top
    have htg2 : (∑' k : ℕ, 2 * ENNReal.ofReal (g k)) < ⊤ := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hg_nn hsum_g]
      exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top
    have hvol : ∀ p : ℕ × ℕ × ℕ, volume (Ω p) = ENNReal.ofReal ((ν p.1) ^ (-C₀)) *
        (ENNReal.ofReal ((ν p.2.1) ^ (-C₀)) * (2 * ENNReal.ofReal (g p.2.2))) := fun p ↦ by
      rw [Real.volume_Icc, show center p + rad p - (center p - rad p) = 2 * rad p by ring,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_mul
        (mul_nonneg (hg_nn _) (Real.rpow_nonneg (integerSeq_pos hP hne p.1).le _)),
        ENNReal.ofReal_mul (hg_nn _)]; ring
    simp_rw [hvol]
    exact (tsum_prod_ennreal_mul_lt_top hta (tsum_prod_ennreal_mul_lt_top hta htg2)).ne
  have hspan_ae : ∀ᵐ q' ∂volume, ¬ (1 < q' ∧ Real.log q' ∈ Submodule.span ℚ (Real.log '' P)) :=
    ae_iff.mpr (by simpa using volume_log_mem_span_eq_zero hP)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ae_finite_setOfPred_mem htsum_ne_top, hspan_ae] with q' hfin hnot_span hq'_mem
  have hq'1 : 1 < q' := hx₀.trans_le hq'_mem.1; have hq'_pos : 0 < q' := zero_lt_one.trans hq'1
  have hlog : Real.log q' ∉ Submodule.span ℚ (Real.log '' P) := fun hm ↦ hnot_span ⟨hq'1, hm⟩
  have hP' := isPrimeSet_union_singleton_of_log_notMem_span hP hq'1 hlog
  let ratio : ℕ × ℕ × ℕ → ℝ := fun p ↦
    |(q') ^ (p.2.2 + 1) - ν p.1 / ν p.2.1| /
      ((q') ^ (((p.2.2 + 1 : ℕ) : ℝ) * (1 - δ)) * (ν p.1) ^ (-C₀) * (ν p.2.1) ^ (-C₀))
  have hratio_pos : ∀ p : ℕ × ℕ × ℕ, 0 < ratio p := fun p ↦ by
    have hne_div : (q') ^ (p.2.2 + 1) ≠ ν p.1 / ν p.2.1 := fun heq ↦ hlog <| by
      have hlog_eq := congrArg Real.log heq
      rw [Real.log_pow,
        Real.log_div (integerSeq_pos hP hne p.1).ne' (integerSeq_pos hP hne p.2.1).ne'] at hlog_eq
      have hsmul : ((p.2.2 + 1 : ℕ) : ℚ) • Real.log q' ∈ Submodule.span ℚ (Real.log '' P) := by
        rw [Rat.smul_def, Rat.cast_natCast, hlog_eq]
        exact Submodule.sub_mem _
          (log_mem_span_of_mem_integers hP (integerSeq_mem_integers hP hne p.1))
          (log_mem_span_of_mem_integers hP (integerSeq_mem_integers hP hne p.2.1))
      have hmem := Submodule.smul_mem _ ((p.2.2 + 1 : ℕ) : ℚ)⁻¹ hsmul
      rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), one_smul] at hmem
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne_div))
      (mul_pos (mul_pos (Real.rpow_pos_of_pos hq'_pos _)
        (Real.rpow_pos_of_pos (integerSeq_pos hP hne p.1) _))
        (Real.rpow_pos_of_pos (integerSeq_pos hP hne p.2.1) _))
  let F : Finset (ℕ × ℕ × ℕ) := hfin.toFinset
  let c₀ : ℝ := min 1 (if hF : F.Nonempty then F.inf' hF ratio else 1)
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]; refine lt_min zero_lt_one ?_; split_ifs with hF
    · exact (Finset.lt_inf'_iff hF).mpr fun p _ ↦ hratio_pos p
    · exact zero_lt_one
  have hdio : ∀ m l k : ℕ,
      c₀ * (q') ^ (((k + 1 : ℕ) : ℝ) * (1 - δ)) * (ν m) ^ (-C₀) * (ν l) ^ (-C₀) ≤
        |(q') ^ (k + 1) - ν m / ν l| := fun m l k ↦ by
    let p : ℕ × ℕ × ℕ := (m, l, k)
    have hden_pos := mul_pos (mul_pos (Real.rpow_pos_of_pos hq'_pos (((k + 1 : ℕ) : ℝ) * (1 - δ)))
      (Real.rpow_pos_of_pos (integerSeq_pos hP hne m) (-C₀)))
      (Real.rpow_pos_of_pos (integerSeq_pos hP hne l) (-C₀))
    have hc₀_le : c₀ ≤ ratio p := by
      by_cases hpF : p ∈ F
      · exact (min_le_right _ _).trans
          ((dite_eq_left ⟨p, hpF⟩).trans_le (Finset.inf'_le ratio hpF))
      · by_contra! hgt
        have hclose : |(q') ^ (k + 1) - ν m / ν l| ≤
            (q') ^ (((k + 1 : ℕ) : ℝ) * (1 - δ)) * ((ν m) ^ (-C₀) * (ν l) ^ (-C₀)) := by
          linarith [(div_le_one hden_pos).mp (hgt.le.trans (min_le_left _ _))]
        have hmem_Ω : q' ∈ Ω p := by
          simpa only [Ω, center, rad, g, p, mul_assoc] using
            mem_diophantine_Icc_of_pow_sub_le hx₀ hδ_pos hq'_mem
              (div_pos (integerSeq_pos hP hne m) (integerSeq_pos hP hne l)).le
              (mul_nonneg (Real.rpow_nonneg (integerSeq_pos hP hne m).le _)
                (Real.rpow_nonneg (integerSeq_pos hP hne l).le _)) k hclose
        exact hpF (hfin.mem_toFinset.mpr hmem_Ω)
    linarith [(le_div_iff₀ hden_pos).mp hc₀_le]
  obtain ⟨c', hc', hgap'⟩ :=
    hasPolyGap_union_singleton_of_diophantine hP hne hgap hε hq'1 hc₀_pos hP' hdio
  exact ⟨hP', c', hc', hgap'⟩

/-- For any nonempty Beurling prime set $P$ whose Beurling integers satisfy `Beurling.HasPolyGap`
with constants $c > 0$ and $C \in \mathbb{R}$, and any $\varepsilon > 0$, Lebesgue-almost-every
$q' > 1$ yields a Beurling prime set $P \cup \{q'\}$ whose Beurling integers satisfy
`Beurling.HasPolyGap` with exponent $\max(C, 2\sigma_c(\zeta_P) - 1 + \varepsilon)$. -/
theorem ae_adjoin_hasPolyGap_of_isPrimeSet {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    {c C : ℝ} (hgap : HasPolyGap (integerSeq hP hne) c C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ q' ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∃ (hP' : IsPrimeSet (P ∪ {q'})) (c' : ℝ),
      0 < c' ∧ HasPolyGap (integerSeq hP' ⟨q', Or.inr rfl⟩) c'
        (max C (2 * (zetaAbscissa P).toReal - 1 + ε)) := by
  have hcov : Set.Ioi (1 : ℝ) = ⋃ K : ℕ, Set.Icc (1 + 1 / ((K : ℝ) + 1)) ((K : ℝ) + 2) := by
    ext q'; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Icc]
    refine ⟨fun hq' ↦ ⟨max ⌈1 / (q' - 1)⌉₊ ⌈q'⌉₊, ?_,
      by linarith [(Nat.le_ceil q').trans (Nat.cast_le.mpr (le_max_right ⌈1 / (q' - 1)⌉₊ ⌈q'⌉₊))]⟩,
      fun ⟨K, h1, _⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((K : ℝ) + 1) by positivity]⟩
    have hle : 1 / (((max ⌈1 / (q' - 1)⌉₊ ⌈q'⌉₊ : ℕ) : ℝ) + 1) ≤ 1 / ((⌈1 / (q' - 1)⌉₊ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by linarith [Nat.cast_le (α := ℝ).mpr (le_max_left ⌈1 / (q' - 1)⌉₊ ⌈q'⌉₊)])
    linarith [hle.trans (one_div_ceil_add_one_le (sub_pos.mpr hq'))]
  rw [hcov, ae_restrict_iUnion_iff]; exact fun K ↦ ae_Icc_adjoin_hasPolyGap hP hne hgap hε K

/-- For any Beurling prime sequence $q : \mathbb{N} \to \mathbb{R}$ whose Beurling integers satisfy
`Beurling.HasPolyGap` with constants $c > 0$ and $C \in \mathbb{R}$ and any $\varepsilon > 0$,
Lebesgue-almost-every $q' > 1$ yields a Beurling prime set $\mathrm{range}(q) \cup \{q'\}$ whose
Beurling integers $\nu'$ satisfy `Beurling.HasPolyGap` with exponent
$C' = \max(C, 2\sigma_c(\zeta_q) - 1 + \varepsilon)$, together with the unprimed bound
$\nu'_{n+1} - \nu'_n \ge c' \nu_{n+1}^{-C'}$ whenever $0 \le C'$. -/
theorem ae_adjoin_hasPolyGap {q : ℕ → ℝ} (hq : IsPrimeSeq q) {c C : ℝ}
    (hgap : HasPolyGap (integerSeq hq.isPrimeSet_range (Set.range_nonempty q)) c C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ q' ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∃ (hP' : IsPrimeSet (Set.range q ∪ {q'})) (c' : ℝ),
      0 < c' ∧ HasPolyGap (integerSeq hP' ⟨q', Or.inr rfl⟩) c'
        (max C (2 * (zetaAbscissa (Set.range q)).toReal - 1 + ε)) ∧
      (0 ≤ max C (2 * (zetaAbscissa (Set.range q)).toReal - 1 + ε) → ∀ n : ℕ,
        c' * (integerSeq hq.isPrimeSet_range (Set.range_nonempty q) (n + 1)) ^
            (-max C (2 * (zetaAbscissa (Set.range q)).toReal - 1 + ε)) ≤
          integerSeq hP' ⟨q', Or.inr rfl⟩ (n + 1) - integerSeq hP' ⟨q', Or.inr rfl⟩ n) := by
  filter_upwards [ae_adjoin_hasPolyGap_of_isPrimeSet hq.isPrimeSet_range (Set.range_nonempty q)
    hgap hε] with q' ⟨hP', c', hc', hgap'⟩
  exact ⟨hP', c', hc', hgap', fun hC' n ↦ unprimed_gap_le_of_subset hq.isPrimeSet_range
    (Set.range_nonempty q) hP' ⟨q', Or.inr rfl⟩ Set.subset_union_left hC' hgap' n⟩

/-! ### 3. Finite-Tuple Adjoining and Perturbation -/

private noncomputable def evalInt (P₀ : Set ℝ) {N : ℕ}
    (α : integers P₀ × (Fin N → ℕ)) (q : Fin N → ℝ) : ℝ :=
  (α.1 : ℝ) * ∏ i : Fin N, (q i) ^ (α.2 i)

private def goodTupleSet (P₀ : Set ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  {q : Fin N → ℝ | (∀ i, 1 < q i) → goodIndep P₀ q ∧ ∃ k M : ℕ,
    ∀ α β : integers P₀ × (Fin N → ℕ), evalInt P₀ α q < evalInt P₀ β q →
      (1 / ((k : ℝ) + 1)) * ((evalInt P₀ β q) ^ (M + 1))⁻¹ ≤ evalInt P₀ β q - evalInt P₀ α q}

private lemma measurableSet_forall_one_lt (N : ℕ) :
    MeasurableSet {q : Fin N → ℝ | ∀ i, 1 < q i} := by
  rw [show {q : Fin N → ℝ | ∀ i, 1 < q i} = ⋂ i : Fin N, {q | 1 < q i} by ext; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)

private lemma measurableSet_goodTupleSet {P₀ : Set ℝ} (hP₀ : IsPrimeSet P₀) (N : ℕ) :
    MeasurableSet (goodTupleSet P₀ N) := by
  have : Countable P₀ := hP₀.countable.to_subtype
  have : Countable (integers P₀) := hP₀.countable_integers.to_subtype
  have hm_ind : MeasurableSet {q : Fin N → ℝ | goodIndep P₀ q} := by
    rw [show {q : Fin N → ℝ | goodIndep P₀ q} = ⋂ p : (P₀ →₀ ℚ) × (Fin N → ℚ),
      {q | (p.1 ≠ 0 ∨ p.2 ≠ 0) → Finsupp.linearCombination ℚ (fun x : P₀ ↦ Real.log x.1) p.1 +
        ∑ i : Fin N, p.2 i • Real.log (q i) ≠ 0} by ext; simp [goodIndep]]
    refine MeasurableSet.iInter fun p ↦ ?_; by_cases hp : p.1 ≠ 0 ∨ p.2 ≠ 0
    · simp only [hp, true_implies, Rat.smul_def]
      exact (measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_const.add
        (Finset.measurable_sum _ fun i _ ↦
          measurable_const.mul (Real.measurable_log.comp (measurable_pi_apply i))))
    · simp [hp]
  have hm_eval : ∀ α : integers P₀ × (Fin N → ℕ), Measurable (evalInt P₀ α) := fun _ ↦
    measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const _)
  let gapSet : Set (Fin N → ℝ) := {q | ∃ k M : ℕ, ∀ α β : integers P₀ × (Fin N → ℕ),
    evalInt P₀ α q < evalInt P₀ β q →
      (1 / ((k : ℝ) + 1)) * ((evalInt P₀ β q) ^ (M + 1))⁻¹ ≤ evalInt P₀ β q - evalInt P₀ α q}
  have hm_gap : MeasurableSet gapSet := by
    rw [show gapSet = ⋃ p : ℕ × ℕ,
      ⋂ γ : (integers P₀ × (Fin N → ℕ)) × (integers P₀ × (Fin N → ℕ)),
        ({q | evalInt P₀ γ.1 q < evalInt P₀ γ.2 q}ᶜ ∪
          {q | (1 / ((p.1 : ℝ) + 1)) * ((evalInt P₀ γ.2 q) ^ (p.2 + 1))⁻¹ ≤
            evalInt P₀ γ.2 q - evalInt P₀ γ.1 q}) by
      ext; simp [gapSet, Prod.forall, imp_iff_not_or]]
    exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iInter fun γ ↦
      (measurableSet_lt (hm_eval γ.1) (hm_eval γ.2)).compl.union
        (measurableSet_le (measurable_const.mul (((hm_eval γ.2).pow_const _).inv))
          ((hm_eval γ.2).sub (hm_eval γ.1)))
  rw [show goodTupleSet P₀ N = {q | ∀ i, 1 < q i}ᶜ ∪ ({q | goodIndep P₀ q} ∩ gapSet) by
    ext; simp [goodTupleSet, gapSet, imp_iff_not_or]]
  exact (measurableSet_forall_one_lt N).compl.union (hm_ind.inter hm_gap)

private lemma range_evalInt {P₀ : Set ℝ} {N : ℕ} (q : Fin N → ℝ) :
    Set.range (fun α : integers P₀ × (Fin N → ℕ) ↦ evalInt P₀ α q) =
      (integers (P₀ ∪ Set.range q) : Set ℝ) := by
  classical
  ext z; simp only [Set.mem_range, SetLike.mem_coe]
  refine ⟨fun ⟨⟨x₀, e⟩, h⟩ ↦ h ▸ (integers (P₀ ∪ Set.range q)).mul_mem
    (integers_mono Set.subset_union_left x₀.2) ((integers (P₀ ∪ Set.range q)).prod_mem fun i _ ↦
      (integers (P₀ ∪ Set.range q)).pow_mem (subset_integers _ (Or.inr ⟨i, rfl⟩)) (e i)),
    fun hz ↦ ?_⟩
  rw [mem_integers_iff] at hz
  induction hz using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with hpP | ⟨i, rfl⟩
    · exact ⟨(⟨p, subset_integers P₀ hpP⟩, 0), by simp [evalInt]⟩
    · exact ⟨(1, Pi.single i 1), by
        simp only [evalInt, Submonoid.coe_one, one_mul]
        rw [Fintype.prod_eq_single i (fun j hj ↦ by simp [Pi.single_eq_of_ne hj])]; simp⟩
  | one => exact ⟨(1, 0), by simp [evalInt]⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨α₁, rfl⟩ := ih₁; obtain ⟨α₂, rfl⟩ := ih₂
    exact ⟨(α₁.1 * α₂.1, α₁.2 + α₂.2), by
      simp only [evalInt, Submonoid.coe_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring⟩

private lemma consecutive_gap_iff_forall_range {ν : ℕ → ℝ} (hmono : StrictMono ν) (c C : ℝ) :
    (∀ n : ℕ, c * (ν (n + 1)) ^ (-C) ≤ ν (n + 1) - ν n) ↔
      ∀ u ∈ Set.range ν, ∀ v ∈ Set.range ν, u < v → c * v ^ (-C) ≤ v - u :=
  ⟨fun h _ ⟨i, h₁⟩ _ ⟨j, h₂⟩ hij ↦ by
    subst h₁ h₂; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (by have := hmono.lt_iff_lt.mp hij; omega : j ≠ 0)
    linarith [h m, hmono.monotone (Nat.le_of_lt_succ (hmono.lt_iff_lt.mp hij))],
   fun h n ↦ h (ν n) ⟨n, rfl⟩ (ν (n + 1)) ⟨n + 1, rfl⟩ (hmono (Nat.lt_succ_self n))⟩

private lemma mem_goodTupleSet_of_hasPolyGap {P₀ : Set ℝ} {N : ℕ} {q : Fin N → ℝ}
    (hgood : goodIndep P₀ q) (hP : IsPrimeSet (P₀ ∪ Set.range q)) (hne : P₀.Nonempty)
    {c C : ℝ} (hgap : HasPolyGap (integerSeq hP (hne.mono Set.subset_union_left)) c C) :
    q ∈ goodTupleSet P₀ N := fun _ ↦ by
  let hne' := hne.mono (Set.subset_union_left (t := Set.range q))
  let k : ℕ := ⌈1 / c⌉₊; let M : ℕ := ⌈max C 0⌉₊
  have hC_le : C ≤ ((M + 1 : ℕ) : ℝ) := by
    have : C ≤ (M : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _); push_cast; linarith
  have hcons : ∀ n : ℕ, (1 / ((k : ℝ) + 1)) *
      (integerSeq hP hne' (n + 1)) ^ (-((M + 1 : ℕ) : ℝ)) ≤
        integerSeq hP hne' (n + 1) - integerSeq hP hne' n := fun n ↦
    (mul_le_mul (one_div_ceil_add_one_le hgap.c_pos)
      (Real.rpow_le_rpow_of_exponent_le (one_le_integerSeq hP hne' (n + 1)) (neg_le_neg hC_le))
      (Real.rpow_nonneg (integerSeq_pos hP hne' (n + 1)).le _) hgap.c_pos.le).trans (hgap.gap_le n)
  refine ⟨hgood, k, M, fun α β hlt ↦ ?_⟩
  have hmem : ∀ γ, evalInt P₀ γ q ∈ Set.range (integerSeq hP hne') := fun γ ↦ by
    rw [range_integerSeq hP hne', ← range_evalInt q]; exact ⟨γ, rfl⟩
  have hv_pos : 0 < evalInt P₀ β q :=
    hP.pos_of_mem_integers (by rw [← SetLike.mem_coe, ← range_integerSeq hP hne']; exact hmem β)
  rw [show ((evalInt P₀ β q) ^ (M + 1))⁻¹ = (evalInt P₀ β q) ^ (-((M + 1 : ℕ) : ℝ)) by
    rw [Real.rpow_neg hv_pos.le, Real.rpow_natCast]]
  exact (consecutive_gap_iff_forall_range (integerSeq_strictMono hP hne') _ _).mp hcons
    _ (hmem α) _ (hmem β) hlt

private lemma hasPolyGap_of_mem_goodTupleSet {P₀ : Set ℝ} (hP₀ : IsPrimeSet P₀)
    (hne : P₀.Nonempty) {N : ℕ} {q : Fin N → ℝ} (hq_mem : q ∈ goodTupleSet P₀ N)
    (hq1 : ∀ i, 1 < q i) : ∃ (hP : IsPrimeSet (P₀ ∪ Set.range q)) (c C : ℝ),
      goodIndep P₀ q ∧ HasPolyGap (integerSeq hP (hne.mono Set.subset_union_left)) c C := by
  obtain ⟨hgood, k, M, hpair⟩ := hq_mem hq1; have hP := isPrimeSet_of_goodIndep hP₀ hq1 hgood
  let hne' := hne.mono (Set.subset_union_left (t := Set.range q))
  refine ⟨hP, 1 / ((k : ℝ) + 1), ((M + 1 : ℕ) : ℝ), hgood,
    by positivity, integerSeq_strictMono hP hne', one_le_integerSeq hP hne' 0, ?_⟩
  rw [consecutive_gap_iff_forall_range (integerSeq_strictMono hP hne')]
  intro u hu v hv huv; rw [range_integerSeq hP hne', ← range_evalInt q] at hu hv
  obtain ⟨α, rfl⟩ := hu; obtain ⟨β, rfl⟩ := hv
  have hv_pos : 0 < evalInt P₀ β q :=
    hP.pos_of_mem_integers (by rw [← SetLike.mem_coe, ← range_evalInt q]; exact ⟨β, rfl⟩)
  rw [Real.rpow_neg hv_pos.le, Real.rpow_natCast]; exact hpair α β huv

private lemma ae_goodTupleSet {P₀ : Set ℝ} (hP₀ : IsPrimeSet P₀) (hne : P₀.Nonempty)
    {c₀ C₀ : ℝ} (hgap₀ : HasPolyGap (integerSeq hP₀ hne) c₀ C₀) (N : ℕ) :
    ∀ᵐ q ∂(volume : Measure (Fin N → ℝ)), q ∈ goodTupleSet P₀ N := by
  induction N with
  | zero =>
    refine Eventually.of_forall fun q ↦ ?_
    have hrange0 : Set.range q = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ Fin.elim0 i
    have hset0 : P₀ ∪ Set.range q = P₀ := by rw [hrange0, Set.union_empty]
    have hP' : IsPrimeSet (P₀ ∪ Set.range q) := hset0.symm ▸ hP₀
    have heq : integerSeq hP' (hne.mono Set.subset_union_left) = integerSeq hP₀ hne :=
      eq_integerSeq hP₀ hne (integerSeq_strictMono hP' _)
        ((range_integerSeq hP' _).trans (by rw [hset0]))
    exact mem_goodTupleSet_of_hasPolyGap (goodIndep_zero hP₀ q) hP' hne (heq.symm ▸ hgap₀)
  | succ N ih =>
    let Φ : (Fin N → ℝ) × ℝ ≃ᵐ (Fin (N + 1) → ℝ) := MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving Φ (volume.prod volume) volume :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) 0).symm).comp
        Measure.measurePreserving_swap
    have hs := measurableSet_goodTupleSet hP₀ (N + 1)
    rw [← hmp.map_eq, ae_map_iff (p := (· ∈ goodTupleSet P₀ (N + 1))) Φ.measurable.aemeasurable hs,
      Measure.ae_prod_iff_ae_ae (hs.preimage Φ.measurable)]
    filter_upwards [ih] with y hy; by_cases hy1 : ∀ j : Fin N, 1 < y j
    · obtain ⟨hPy, cy, Cy, hgood_y, hgap_y⟩ := hasPolyGap_of_mem_goodTupleSet hP₀ hne hy hy1
      have hae_span : ∀ᵐ x ∂volume,
          ¬ (1 < x ∧ Real.log x ∈ Submodule.span ℚ (Real.log '' (P₀ ∪ Set.range y))) :=
        ae_iff.mpr (by simpa using volume_log_mem_span_eq_zero hPy)
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
        (ae_adjoin_hasPolyGap_of_isPrimeSet hPy (hne.mono Set.subset_union_left) hgap_y
          zero_lt_one), hae_span] with x hx_gap hx_span
      set ins : Fin (N + 1) → ℝ := Fin.insertNth (α := fun _ : Fin (N + 1) ↦ ℝ) 0 x y
      change ins ∈ goodTupleSet P₀ (N + 1); by_cases hx1 : 1 < x
      · obtain ⟨hP_all, c', _, hgap'⟩ := hx_gap hx1
        have hset_eq : P₀ ∪ Set.range ins = (P₀ ∪ Set.range y) ∪ {x} := by
          rw [range_insertNth_zero, Set.union_assoc]
        have hP_ins : IsPrimeSet (P₀ ∪ Set.range ins) := hset_eq.symm ▸ hP_all
        have heq : integerSeq hP_ins (hne.mono Set.subset_union_left) =
            integerSeq hP_all ⟨x, Or.inr rfl⟩ :=
          eq_integerSeq hP_all ⟨x, Or.inr rfl⟩ (integerSeq_strictMono hP_ins _)
            ((range_integerSeq hP_ins _).trans (by rw [hset_eq]))
        exact mem_goodTupleSet_of_hasPolyGap
          (goodIndep_insertNth_zero hgood_y fun hm ↦ hx_span ⟨hx1, hm⟩)
          hP_ins hne (heq.symm ▸ hgap')
      · exact fun hall ↦ absurd (by simpa [ins] using hall 0) hx1
    · refine Eventually.of_forall fun x hall ↦ False.elim (hy1 fun j ↦ ?_)
      have hj := hall j.succ; rwa [show Φ (y, x) j.succ = y j from
        Fin.insertNth_apply_succAbove (α := fun _ : Fin (N + 1) ↦ ℝ) 0 x y j] at hj

/-- If $P_0$ is a nonempty Beurling prime set whose integer sequence satisfies
`Beurling.HasPolyGap` with constants $c_0 > 0$ and $C_0 \in \mathbb{R}$, then for every
$N \in \mathbb{N}$ and Lebesgue-almost-every $q \in (1, \infty)^N$, $P_0 \cup \mathrm{range}(q)$
is a Beurling prime set whose logarithmic frequency sequence satisfies Bohr's condition. -/
theorem ae_adjoin_fin_satisfiesBohrCondition_of_hasPolyGap {P₀ : Set ℝ} (hP₀ : IsPrimeSet P₀)
    (hne₀ : P₀.Nonempty) {c₀ C₀ : ℝ} (hgap₀ : HasPolyGap (integerSeq hP₀ hne₀) c₀ C₀) (N : ℕ) :
    ∀ᵐ q ∂(volume.restrict {q : Fin N → ℝ | ∀ i, 1 < q i}), ∃ hP : IsPrimeSet (P₀ ∪ Set.range q),
      SatisfiesBohrCondition (zetaFreqSeq hP (hne₀.mono Set.subset_union_left)) := by
  rw [ae_restrict_iff' (measurableSet_forall_one_lt N)]
  filter_upwards [ae_goodTupleSet hP₀ hne₀ hgap₀ N] with q hq_mem hq1
  obtain ⟨hP, c, C, _, hgap⟩ := hasPolyGap_of_mem_goodTupleSet hP₀ hne₀ hq_mem hq1
  exact ⟨hP, (satisfiesBohrCondition_zetaFreqSeq_iff_exists_hasPolyGap hP _).mpr ⟨c, C, hgap⟩⟩

/-- For every $N \in \mathbb{N}$ and Lebesgue-almost-every $q \in (1, \infty)^N$, adjoining the
range of $q$ to the classical rational primes $P_{\mathrm{ord}}$ produces a Beurling prime set
whose logarithmic Beurling integer frequency sequence satisfies Bohr's condition. -/
theorem ae_ordinaryPrimeSet_union_satisfiesBohrCondition (N : ℕ) :
    ∀ᵐ q ∂(volume.restrict {q : Fin N → ℝ | ∀ i, 1 < q i}),
      ∃ hP : IsPrimeSet (ordinaryPrimeSet ∪ Set.range q),
        SatisfiesBohrCondition
          (zetaFreqSeq hP (ordinaryPrimeSet_nonempty.mono Set.subset_union_left)) :=
  ae_adjoin_fin_satisfiesBohrCondition_of_hasPolyGap isPrimeSet_ordinaryPrimeSet
    ordinaryPrimeSet_nonempty hasPolyGap_ordinaryPrimeSet N

/-- Every strictly increasing finite tuple $q : \mathrm{Fin}\,N \to (1, \infty)$ can be perturbed
within any prescribed positive coordinatewise radii $r_i > 0$ to a strictly increasing tuple $q'$
in $(1, \infty)^N$ whose range is a Beurling prime set satisfying Bohr's condition. -/
theorem exists_fin_isPrimeSet_satisfiesBohrCondition (N : ℕ) {q : Fin N → ℝ}
    (hq_mono : StrictMono q) (hq_gt : ∀ i, 1 < q i) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ q' : Fin N → ℝ, StrictMono q' ∧ (∀ i, 1 < q' i) ∧ (∀ i, |q i - q' i| ≤ r i) ∧
      ∃ hP' : IsPrimeSet (Set.range q'),
        ∀ hne : (Set.range q').Nonempty, SatisfiesBohrCondition (zetaFreqSeq hP' hne) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hemp : Set.range q = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ Fin.elim0 i
    exact ⟨q, hq_mono, hq_gt, fun i ↦ Fin.elim0 i, hemp.symm ▸ isPrimeSet_empty,
      fun ⟨_, ⟨i, _⟩⟩ ↦ Fin.elim0 i⟩
  have hne_u : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
  let δ₁ : ℝ := Finset.univ.inf' hne_u fun i ↦ min (r i) ((q i - 1) / 2)
  let δ₂ : ℝ := if hp : pairs.Nonempty then pairs.inf' hp fun p ↦ (q p.2 - q p.1) / 2 else 1
  let δ : ℝ := min δ₁ δ₂
  have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff hne_u).mpr fun i _ ↦
    lt_min (hr i) (div_pos (sub_pos.mpr (hq_gt i)) zero_lt_two)
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hp
    · exact (Finset.lt_inf'_iff hp).mpr fun p hp_mem ↦
        div_pos (sub_pos.mpr (hq_mono (Finset.mem_filter.mp hp_mem).2)) zero_lt_two
    · exact zero_lt_one
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hδ_le_i : ∀ i : Fin N, δ ≤ min (r i) ((q i - 1) / 2) := fun i ↦
    (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  let B : Set (Fin N → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (q i - δ) (q i + δ)
  have hB_sub : B ⊆ {q' : Fin N → ℝ | ∀ i, 1 < q' i} := fun q' hq'B i ↦ by
    linarith [(hq'B i (Set.mem_univ i)).1, (hδ_le_i i).trans (min_le_right _ _), hq_gt i]
  have hvol_B : volume B ≠ 0 := by
    rw [Real.volume_pi_Ioo]; refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    rw [show q i + δ - (q i - δ) = 2 * δ by ring]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hexists : ∃ q' ∈ B, ∃ hP : IsPrimeSet (ordinaryPrimeSet ∪ Set.range q'),
      SatisfiesBohrCondition
        (zetaFreqSeq hP (ordinaryPrimeSet_nonempty.mono Set.subset_union_left)) := by
    by_contra! hall
    have hsub_null : B ⊆ {q' : Fin N → ℝ | ¬ ∃ hP : IsPrimeSet (ordinaryPrimeSet ∪ Set.range q'),
        SatisfiesBohrCondition
          (zetaFreqSeq hP (ordinaryPrimeSet_nonempty.mono Set.subset_union_left))} :=
      fun q' hq'B ⟨hP, hb⟩ ↦ hall q' hq'B hP hb
    have hres_zero : (volume.restrict {q' : Fin N → ℝ | ∀ i, 1 < q' i}) B = 0 :=
      measure_mono_null hsub_null (ae_iff.mp (ae_ordinaryPrimeSet_union_satisfiesBohrCondition N))
    rw [Measure.restrict_apply' (measurableSet_forall_one_lt N),
      Set.inter_eq_self_of_subset_left hB_sub] at hres_zero; exact hvol_B hres_zero
  obtain ⟨q', hq'B, hP_all, hbohr_all⟩ := hexists
  refine ⟨q', fun i j hij ↦ ?_, hB_sub hq'B, fun i ↦ ?_, hP_all.mono Set.subset_union_right, ?_⟩
  · have hp_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hδ_le : δ ≤ (q j - q i) / 2 :=
      (min_le_right _ _).trans ((dite_eq_left ⟨(i, j), hp_mem⟩).trans_le (Finset.inf'_le _ hp_mem))
    linarith [(hq'B i (Set.mem_univ i)).2, (hq'B j (Set.mem_univ j)).1]
  · have hδ_le : δ ≤ r i := (hδ_le_i i).trans (min_le_left _ _)
    exact abs_le.mpr ⟨by linarith [(hq'B i (Set.mem_univ i)).2],
      by linarith [(hq'B i (Set.mem_univ i)).1]⟩
  · intro hne'; let hP' := hP_all.mono Set.subset_union_right
    obtain ⟨c, C, hgap_all⟩ :=
      (satisfiesBohrCondition_zetaFreqSeq_iff_exists_hasPolyGap hP_all _).mp hbohr_all
    exact (satisfiesBohrCondition_zetaFreqSeq_iff_exists_hasPolyGap hP' hne').mpr
      ⟨c, C, hgap_all.of_subset hP' hne' hP_all _ Set.subset_union_right⟩

/-! ### 4. Metric Bound on the Beurling Irrationality Measure and Non-Vacuity -/

private lemma ae_Icc_mem_approxExponentSet {P : Set ℝ} (hP : IsPrimeSet P) (hne : P.Nonempty)
    (hσ : zetaAbscissa P < ⊤) (K m : ℕ) : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) ((K : ℝ) + 1) →
      (⟨2 * (zetaAbscissa P).toReal + 1 / ((m : ℝ) + 1), add_nonneg (mul_nonneg zero_le_two
        (EReal.toReal_nonneg (zetaAbscissa_nonneg hP hne))) (by positivity)⟩ : ℝ≥0) ∈
          approxExponentSet P x := by
  have : Countable (integers P) := hP.countable_integers.to_subtype
  set σ_c : ℝ := (zetaAbscissa P).toReal
  have hσ_nn : 0 ≤ σ_c := EReal.toReal_nonneg (zetaAbscissa_nonneg hP hne)
  let ε : ℝ := 1 / ((m : ℝ) + 1); have hε_pos : 0 < ε := by positivity
  let r : ℝ≥0 := ⟨2 * σ_c + ε, add_nonneg (mul_nonneg zero_le_two hσ_nn) hε_pos.le⟩
  have hr_pos : 0 < r :=
    NNReal.coe_pos.mp (add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two hσ_nn) hε_pos)
  set τ : ℝ := σ_c + ε / 3
  have hτ_pos : 0 < τ := add_pos_of_nonneg_of_pos hσ_nn (div_pos hε_pos (by norm_num))
  have hsum_τ := summable_integers_rpow_neg hP (τ := τ) (coe_toReal_zetaAbscissa hP hne hσ ▸
    EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right σ_c (div_pos hε_pos (by norm_num))))
  let A : integers P × integers P → Set ℝ := fun q ↦ Set.Icc (0 : ℝ) ((K : ℝ) + 1) ∩
    Set.Ioo ((q.1 : ℝ) / (q.2 : ℝ) - (q.2 : ℝ) ^ (-(r : ℝ)))
      ((q.1 : ℝ) / (q.2 : ℝ) + (q.2 : ℝ) ^ (-(r : ℝ)))
  let F : integers P → ℝ≥0∞ := fun μ ↦ ENNReal.ofReal (2 * ((K : ℝ) + 2) ^ τ * (μ : ℝ) ^ (-τ))
  let G : integers P → ℝ≥0∞ := fun ν ↦ ENNReal.ofReal ((ν : ℝ) ^ (-τ))
  have hvol_le : ∀ q : integers P × integers P, volume (A q) ≤ F q.1 * G q.2 := fun q ↦ by
    have hμ_pos := hP.pos_of_mem_integers q.1.2; have hν_ge := hP.one_le_of_mem_integers q.2.2
    have hν_pos : 0 < (q.2 : ℝ) := zero_lt_one.trans_le hν_ge
    rcases lt_or_ge (((K : ℝ) + 2) * (q.2 : ℝ)) (q.1 : ℝ) with hbig | hle
    · have hemp : A q = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨hx, hlt, _⟩ ↦ by
        linarith [hx.2, (lt_div_iff₀ hν_pos).mpr hbig, Real.rpow_le_one_of_one_le_of_nonpos hν_ge
          (neg_nonpos.mpr (NNReal.coe_pos.mpr hr_pos).le)]
      rw [hemp, measure_empty]; exact bot_le
    · have hK2_pos : 0 < (K : ℝ) + 2 := by positivity
      have hμ_bound : (q.2 : ℝ) ^ (-τ) ≤ ((K : ℝ) + 2) ^ τ * (q.1 : ℝ) ^ (-τ) := by
        have hr1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hμ_pos hle (neg_nonpos.mpr hτ_pos.le))
          (Real.rpow_nonneg hK2_pos.le τ)
        rwa [Real.mul_rpow hK2_pos.le hν_pos.le, ← mul_assoc, ← Real.rpow_add hK2_pos,
          add_neg_cancel, Real.rpow_zero, one_mul] at hr1
      have hr_2τ : (q.2 : ℝ) ^ (-(r : ℝ)) ≤ (q.2 : ℝ) ^ (-τ) * (q.2 : ℝ) ^ (-τ) :=
        (Real.rpow_le_rpow_of_exponent_le hν_ge
          (by change -(2 * σ_c + ε) ≤ -(2 * (σ_c + ε / 3)); linarith)).trans_eq
          (by rw [← Real.rpow_add hν_pos]; congr 1; ring)
      have hν_rpow : 2 * (q.2 : ℝ) ^ (-(r : ℝ)) ≤
          (2 * ((K : ℝ) + 2) ^ τ * (q.1 : ℝ) ^ (-τ)) * (q.2 : ℝ) ^ (-τ) := by
        nlinarith [mul_le_mul_of_nonneg_right hμ_bound (Real.rpow_nonneg hν_pos.le (-τ)),
          Real.rpow_nonneg hν_pos.le (-τ)]
      exact (measure_mono Set.inter_subset_right).trans ((by rw [Real.volume_Ioo]; congr 1; ring :
        volume _ = ENNReal.ofReal (2 * (q.2 : ℝ) ^ (-(r : ℝ)))).trans_le
        ((ENNReal.ofReal_le_ofReal hν_rpow).trans_eq (ENNReal.ofReal_mul (by positivity))))
  have htG : (∑' ν : integers P, G ν) < ⊤ :=
    (ENNReal.ofReal_tsum_of_nonneg (fun ν ↦ Real.rpow_nonneg (hP.pos_of_mem_integers ν.2).le _)
      hsum_τ) ▸ ENNReal.ofReal_lt_top
  have htF : (∑' μ : integers P, F μ) < ⊤ := by
    rw [show (∑' μ : integers P, F μ) = ENNReal.ofReal (∑' μ : integers P,
      2 * ((K : ℝ) + 2) ^ τ * (μ : ℝ) ^ (-τ)) from (ENNReal.ofReal_tsum_of_nonneg
        (fun μ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hP.pos_of_mem_integers μ.2).le _))
        (hsum_τ.mul_left _)).symm]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_finite_setOfPred_mem
    (((tsum_le_tsum hvol_le).trans_lt (tsum_prod_ennreal_mul_lt_top htF htG)).ne)] with x hfin hx
  refine mem_approxExponentSet_iff.mpr ⟨hr_pos, hfin.subset fun q hq ↦ ⟨hx, ?_⟩⟩
  have habs := abs_sub_lt_iff.mp (Set.mem_ofPred_eq.mp hq)
  exact ⟨by linarith [habs.2], by linarith [habs.1]⟩

/-- For any Beurling prime set $P$ with $\sigma_c(\zeta_P) < \infty$, Lebesgue-almost-every
$x \in \mathbb{R}$ satisfies $\mu_P(x) \le 2\sigma_c(\zeta_P)$. -/
theorem ae_irrationalityMeasure_le_two_mul_zetaAbscissa_of_isPrimeSet {P : Set ℝ}
    (hP : IsPrimeSet P) (hσ : zetaAbscissa P < ⊤) :
    ∀ᵐ x ∂volume, irrationalityMeasure P x ≤ 2 * ENNReal.ofReal (zetaAbscissa P).toReal := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun _ ↦ by simp
  · filter_upwards [eventually_countable_forall.mpr fun p : ℕ × ℕ ↦
      ae_Icc_mem_approxExponentSet hP hne hσ p.1 p.2] with x hx_all
    rcases lt_or_ge x 0 with hx_neg | hx_nn
    · rw [irrationalityMeasure_of_neg hP hx_neg]; exact bot_le
    · set σ_c : ℝ := (zetaAbscissa P).toReal
      have hσ_nn : 0 ≤ σ_c := EReal.toReal_nonneg (zetaAbscissa_nonneg hP hne)
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; let m : ℕ := ⌈1 / (ε : ℝ)⌉₊
      obtain ⟨r_m, hr_mem, hr_val⟩ : ∃ r_m : ℝ≥0,
          r_m ∈ approxExponentSet P x ∧ (r_m : ℝ) = 2 * σ_c + 1 / ((m : ℝ) + 1) :=
        ⟨_, hx_all (⌊x⌋₊, m) ⟨hx_nn, (Nat.lt_floor_add_one x).le⟩, rfl⟩
      calc irrationalityMeasure P x
          ≤ (r_m : ℝ≥0∞) := by rw [irrationalityMeasure_def]; exact sInf_le ⟨r_m, hr_mem, rfl⟩
        _ = 2 * ENNReal.ofReal σ_c + ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
            rw [← ENNReal.ofReal_coe_nnreal, hr_val,
              ENNReal.ofReal_add (mul_nonneg zero_le_two hσ_nn) (by positivity),
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        _ ≤ 2 * ENNReal.ofReal σ_c + (ε : ℝ≥0∞) := by
            gcongr; exact (ENNReal.ofReal_le_ofReal
              (one_div_ceil_add_one_le (NNReal.coe_pos.mpr hε))).trans_eq ENNReal.ofReal_coe_nnreal

/-- For every Beurling prime sequence $q : \mathbb{N} \to \mathbb{R}$ with
$\sigma_c(\zeta_q) < \infty$, Lebesgue-almost-every $x \in \mathbb{R}$ satisfies
$\mu_q(x) \le 2\sigma_c(\zeta_q)$. -/
theorem ae_irrationalityMeasure_le_two_mul_zetaAbscissa {q : ℕ → ℝ} (hq : IsPrimeSeq q)
    (hσ : zetaAbscissa (Set.range q) < ⊤) : ∀ᵐ x ∂volume, irrationalityMeasure (Set.range q) x ≤
      2 * ENNReal.ofReal (zetaAbscissa (Set.range q)).toReal :=
  ae_irrationalityMeasure_le_two_mul_zetaAbscissa_of_isPrimeSet hq.isPrimeSet_range hσ

/-- Non-vacuity witness confirming that a genuine Beurling prime sequence simultaneously satisfies
`Beurling.HasPolyGap` and has finite Beurling zeta convergence abscissa. -/
theorem exists_isPrimeSeq_hasPolyGap_zetaAbscissa_lt_top :
    ∃ (q : ℕ → ℝ) (hq : IsPrimeSeq q) (c C : ℝ),
      HasPolyGap (integerSeq hq.isPrimeSet_range (Set.range_nonempty q)) c C ∧
        zetaAbscissa (Set.range q) < ⊤ := by
  let q : ℕ → ℝ := fun n ↦ (Nat.nth Nat.Prime n : ℝ); have hq := isPrimeSeq_nth_prime
  have hrange : Set.range q = ordinaryPrimeSet := by
    ext x; simp only [q, Set.mem_range, mem_ordinaryPrimeSet_iff]
    exact ⟨fun ⟨n, hx⟩ ↦ ⟨Nat.nth Nat.Prime n, Nat.prime_nth_prime n, hx⟩,
      fun ⟨p, hp, hx⟩ ↦ ⟨Nat.count Nat.Prime p, by rw [Nat.nth_count hp, hx]⟩⟩
  have heq : integerSeq hq.isPrimeSet_range (Set.range_nonempty q) =
      integerSeq isPrimeSet_ordinaryPrimeSet ordinaryPrimeSet_nonempty :=
    eq_integerSeq _ _ (integerSeq_strictMono hq.isPrimeSet_range _)
      ((range_integerSeq hq.isPrimeSet_range _).trans (by rw [hrange]))
  have hgap : HasPolyGap (integerSeq hq.isPrimeSet_range (Set.range_nonempty q)) 1 0 :=
    heq.symm ▸ hasPolyGap_ordinaryPrimeSet
  exact ⟨q, hq, 1, 0, hgap, zetaAbscissa_lt_top_of_hasPolyGap _ _ hgap⟩

end Papers.arxiv_2301_11782
