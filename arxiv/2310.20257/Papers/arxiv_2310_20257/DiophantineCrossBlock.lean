module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Aistleitner, Lorenz Frühwirth,
   Joscha Prochno, "Diophantine conditions in the law of the iterated logarithm for lacunary
   systems", arXiv:2310.20257, https://arxiv.org/abs/2310.20257, DOI:
   https://doi.org/10.1007/s00440-024-01272-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecificLimits.LacunaryDifference
public import Papers.arxiv_2310_20257.Construction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lacunarity, Zygmund Bounds, and Non-Dyadic / Cross-Block Diophantine Estimates

This module formalizes the Hadamard lacunarity of `(nSeq R ε (k + 1))_{k ∈ ℕ}`, the two-term
Diophantine counting function `diophantineCount` (`L(N, a, b, c)`), Zygmund's uniform difference
bound (Lemma 3), and the non-dyadic `(i)` and cross-block dyadic `(ii)` regimes of Lemma 2 in
Section 2 of Christoph Aistleitner, Lorenz Frühwirth, and Joscha Prochno, *Diophantine conditions
in the law of the iterated logarithm for lacunary systems*
(`arXiv:2310.20257`, `LiL_Lacunary.tex`).

## Main declarations

* `Papers.arxiv_2310_20257.isLacunarySeq_nSeq_succ`,
  `Papers.arxiv_2310_20257.injOn_nSeq_Ici_one`:
  Hadamard lacunarity (`Real.IsLacunarySeq`, ratio `3 / 2`) of `k ↦ (nSeq R ε (k + 1) : ℝ)` and
  injectivity of `nSeq R ε` on `Set.Ici 1`.
* `Papers.arxiv_2310_20257.diophantineCount`, `Papers.arxiv_2310_20257.diophantineCount_def`,
  `Papers.arxiv_2310_20257.diophantineCount_swap`,
  `Papers.arxiv_2310_20257.diophantineCount_le_self_of_injOn`,
  `Papers.arxiv_2310_20257.diophantineCount_self_zero_of_injOn`: two-term linear Diophantine
  solution counter `L(N, a, b, c) = #{1 ≤ k, l ≤ N : a n_k - b n_l = c}` and its symmetry,
  trivial `≤ N`, and diagonal `= N` laws.
* `Papers.arxiv_2310_20257.finite_offDiag_Ici_one_sub_eq_of_lacunary`,
  `Papers.arxiv_2310_20257.ncard_offDiag_Ici_one_sub_eq_le_of_lacunary`,
  `Papers.arxiv_2310_20257.card_filter_Icc_one_offDiag_sub_eq_le_of_lacunary`,
  `Papers.arxiv_2310_20257.diophantineCount_nSeq_self_le`: two-sided (`c : ℤ`) Zygmund uniform
  difference bounds and equal-coefficient (`a = b`, `c ≠ 0`) bound for `nSeq`.
* `Papers.arxiv_2310_20257.exists_ncard_crossBlock_nSeq_le`,
  `Papers.arxiv_2310_20257.exists_sum_offDiag_block_nSeq_le`,
  `Papers.arxiv_2310_20257.exists_ncard_nSeq_le_of_div_ne_two_zpow`,
  `Papers.arxiv_2310_20257.exists_diophantineCount_nSeq_le_of_div_ne_two_zpow`: parts `(i)` and
  `(ii)` of Lemma 2.

## Source correspondence

* `arXiv:2310.20257`, `LiL_Lacunary.tex`, Section 1–2:
  - `\label{had}` & `\label{nk_def}`: `isLacunarySeq_nSeq_succ`, `injOn_nSeq_Ici_one`.
  - `\label{L_def}`: `diophantineCount`, `diophantineCount_def`, `diophantineCount_swap`,
    `diophantineCount_le_self_of_injOn`, `diophantineCount_self_zero_of_injOn`.
  - `\label{zyg_lemma}` (Lemma 3): `finite_offDiag_Ici_one_sub_eq_of_lacunary`,
    `ncard_offDiag_Ici_one_sub_eq_le_of_lacunary`,
    `card_filter_Icc_one_offDiag_sub_eq_le_of_lacunary`, `diophantineCount_nSeq_self_le`.
  - `\label{lemma_dio}` (Lemma 2(i)–(ii)): `exists_ncard_nSeq_le_of_div_ne_two_zpow`,
    `exists_diophantineCount_nSeq_le_of_div_ne_two_zpow`, `exists_ncard_crossBlock_nSeq_le`,
    `exists_sum_offDiag_block_nSeq_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_20257

private lemma card_filter_add_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    s.card = (s.filter p).card + (s.filter fun x ↦ ¬ p x).card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : s = s.filter p ∪ s.filter (fun x ↦ ¬ p x) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : p x <;> simp [h]
  conv_lhs => rw [hunion]
  exact Finset.card_union_of_disjoint hdisj

private lemma card_prod_self_swap (S : Finset ℕ) (n : ℕ → ℕ) (a b : ℕ) (c : ℤ) :
    ((S ×ˢ S).filter fun p ↦ (a : ℤ) * (n p.1 : ℤ) - (b : ℤ) * (n p.2 : ℤ) = c).card =
      ((S ×ˢ S).filter fun p ↦ (b : ℤ) * (n p.1 : ℤ) - (a : ℤ) * (n p.2 : ℤ) = -c).card := by
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
  · rintro ⟨k, l⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by dsimp at hp ⊢; linarith [hp.2]⟩
  · rintro ⟨l, k⟩ hp
    refine ⟨(k, l), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by dsimp at hp ⊢; linarith [hp.2]⟩

private lemma finite_ncard_of_swap {S T : Set (ℕ × ℕ)} (hfin : T.Finite)
    (hmaps : ∀ p ∈ S, p.swap ∈ T) :
    S.Finite ∧ S.ncard ≤ T.ncard := by
  have hinj : Set.InjOn Prod.swap S := fun _ _ _ _ h ↦ Prod.swap_injective h
  refine ⟨Set.Finite.of_finite_image
    (hfin.subset (by rintro q ⟨p, hp, rfl⟩; exact hmaps p hp)) hinj,
    Set.ncard_le_ncard_of_injOn Prod.swap hmaps hinj hfin⟩

private lemma finset_card_le_ncard {α : Type*} {F : Finset α} {S : Set α}
    (hfin : S.Finite) (hsub : (F : Set α) ⊆ S) : F.card ≤ S.ncard := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub hfin

/-! ### Section 1: Hadamard lacunarity of the 1-shifted constructed sequence -/

/-- For `2 ≤ R` and `0 ≤ ε`, the 1-shifted constructed sequence `k ↦ (nSeq R ε (k + 1) : ℝ)` is
Hadamard lacunary (`Real.IsLacunarySeq`, with growth factor `3 / 2 > 1`). -/
theorem isLacunarySeq_nSeq_succ {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε) :
    Real.IsLacunarySeq (fun k : ℕ ↦ (nSeq R ε (k + 1) : ℝ)) :=
  Real.isLacunarySeq_iff.mpr
    ⟨fun k ↦ Nat.cast_pos.mpr (nSeq_pos R ε (Nat.le_add_left 1 k)),
      3 / 2, by norm_num, fun k ↦ three_halves_mul_nSeq_le_succ hR hε0 (Nat.le_add_left 1 k)⟩

/-- For `2 ≤ R` and `0 ≤ ε`, `nSeq R ε` is injective on `Set.Ici 1`. -/
theorem injOn_nSeq_Ici_one {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε) :
    Set.InjOn (nSeq R ε) (Set.Ici 1) :=
  (strictMonoOn_nSeq hR hε0).injOn

/-! ### Section 2: Two-variable Diophantine counting function `diophantineCount` -/

/-- Counting function `L(N, a, b, c) = #{(k, l) ∈ {1, ..., N}² : a n_k - b n_l = c}` for solutions
of two-term linear Diophantine equations over a sequence `n : ℕ → ℕ`. -/
def diophantineCount (n : ℕ → ℕ) (N a b : ℕ) (c : ℤ) : ℕ :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
    (a : ℤ) * (n p.1 : ℤ) - (b : ℤ) * (n p.2 : ℤ) = c).card

/-- Unfolding equation for `diophantineCount`. -/
theorem diophantineCount_def (n : ℕ → ℕ) (N a b : ℕ) (c : ℤ) :
    diophantineCount n N a b c =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
        (a : ℤ) * (n p.1 : ℤ) - (b : ℤ) * (n p.2 : ℤ) = c).card := by
  rfl

@[simp, grind =]
theorem diophantineCount_zero_left (n : ℕ → ℕ) (a b : ℕ) (c : ℤ) :
    diophantineCount n 0 a b c = 0 := by
  simp [diophantineCount]

/-- Monotonicity of `diophantineCount` in the index horizon `N`. -/
theorem diophantineCount_mono (n : ℕ → ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (a b : ℕ) (c : ℤ) :
    diophantineCount n N₁ a b c ≤ diophantineCount n N₂ a b c := by
  rw [diophantineCount_def, diophantineCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.product_subset_product (Finset.Icc_subset_Icc_right hN)
      (Finset.Icc_subset_Icc_right hN)))

/-- Sign-swap symmetry `L(N, a, b, c) = L(N, b, a, -c)` obtained by exchanging `(k, l)` and
`(a, b)`. -/
theorem diophantineCount_swap (n : ℕ → ℕ) (N a b : ℕ) (c : ℤ) :
    diophantineCount n N a b c = diophantineCount n N b a (-c) := by
  rw [diophantineCount_def, diophantineCount_def]
  exact card_prod_self_swap (Finset.Icc 1 N) n a b c

/-- Trivial upper bound `diophantineCount n N a b c ≤ N` whenever `1 ≤ b` and `n` is injective on
`Set.Ici 1`. -/
theorem diophantineCount_le_self_of_injOn {n : ℕ → ℕ} (hinj : Set.InjOn n (Set.Ici 1))
    (N a : ℕ) {b : ℕ} (hb : 1 ≤ b) (c : ℤ) :
    diophantineCount n N a b c ≤ N := by
  rw [diophantineCount_def]
  have hle : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
      (a : ℤ) * (n p.1 : ℤ) - (b : ℤ) * (n p.2 : ℤ) = c).card ≤ (Finset.Icc 1 N).card := by
    refine Finset.card_le_card_of_injOn Prod.fst
      (fun p hp ↦ Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) ?_
    rintro ⟨k₁, l₁⟩ hp₁ ⟨k₂, l₂⟩ hp₂ hfst
    dsimp at hfst; subst hfst
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      at hp₁ hp₂
    dsimp at hp₁ hp₂
    have hb0 : (b : ℤ) ≠ 0 := by positivity
    have hnl : n l₁ = n l₂ :=
      Nat.cast_injective (mul_left_cancel₀ hb0 (by linarith [hp₁.2, hp₂.2]))
    exact Prod.ext rfl (hinj hp₁.1.2.1 hp₂.1.2.1 hnl)
  exact hle.trans_eq (by rw [Nat.card_Icc]; omega)

/-- Diagonal identity `diophantineCount n N a a 0 = N` for `1 ≤ a` and `n` injective on
`Set.Ici 1`, showing that excluding `(a, c) = (b, 0)` is necessary for sublinear bounds. -/
theorem diophantineCount_self_zero_of_injOn {n : ℕ → ℕ} (hinj : Set.InjOn n (Set.Ici 1))
    (N : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    diophantineCount n N a a 0 = N := by
  rw [diophantineCount_def]
  have hset : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
      (a : ℤ) * (n p.1 : ℤ) - (a : ℤ) * (n p.2 : ℤ) = 0) =
      (Finset.Icc 1 N).image (fun k ↦ (k, k)) := by
    ext ⟨k, l⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
      Prod.mk.injEq]
    refine ⟨fun ⟨⟨⟨hk1, hkN⟩, ⟨hl1, _⟩⟩, hsub⟩ ↦ ?_, fun ⟨j, ⟨hj1, hjN⟩, h1, h2⟩ ↦
      by subst h1 h2; exact ⟨⟨⟨hj1, hjN⟩, ⟨hj1, hjN⟩⟩, sub_self _⟩⟩
    have ha0 : (a : ℤ) ≠ 0 := by positivity
    exact ⟨k, ⟨hk1, hkN⟩, rfl,
      hinj hk1 hl1 (Nat.cast_injective (mul_left_cancel₀ ha0 (by linarith)))⟩
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_Icc]
  omega

/-! ### Section 3: Zygmund's uniform difference lemma (`c : ℤ`) and equal coefficients `a = b` -/

/-- Two-sided (`c : ℤ`) 1-indexed Zygmund off-diagonal finiteness for Hadamard lacunary natural
sequences. -/
theorem finite_offDiag_Ici_one_sub_eq_of_lacunary {m : ℕ → ℕ} {q : ℝ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < m k)
    (hstep : ∀ k ≥ 1, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) (c : ℤ) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}.Finite := by
  rcases le_or_gt 0 c with hc | hc
  · exact Nat.finite_offDiag_Ici_one_intCast_sub_eq_of_mul_le hq hpos hstep hc
  · exact (finite_ncard_of_swap
      (Nat.finite_offDiag_Ici_one_intCast_sub_eq_of_mul_le (c := -c) hq hpos hstep (by omega))
      (fun ⟨_, _⟩ hp ↦ ⟨hp.2.1, hp.1, Ne.symm hp.2.2.1, by dsimp at hp ⊢; linarith [hp.2.2.2]⟩)).1

/-- Two-sided (`c : ℤ`) 1-indexed Zygmund off-diagonal uniform bound
`ncard ≤ Real.zygmundDiffBound q` for Hadamard lacunary natural sequences. -/
theorem ncard_offDiag_Ici_one_sub_eq_le_of_lacunary {m : ℕ → ℕ} {q : ℝ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < m k)
    (hstep : ∀ k ≥ 1, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) (c : ℤ) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}.ncard ≤
      Real.zygmundDiffBound q := by
  rw [Real.zygmundDiffBound_def]
  rcases le_or_gt 0 c with hc | hc
  · exact Nat.ncard_offDiag_Ici_one_intCast_sub_eq_le_of_mul_le hq hpos hstep hc
  · exact (finite_ncard_of_swap
      (Nat.finite_offDiag_Ici_one_intCast_sub_eq_of_mul_le (c := -c) hq hpos hstep (by omega))
      (fun ⟨_, _⟩ hp ↦ ⟨hp.2.1, hp.1, Ne.symm hp.2.2.1,
        by dsimp at hp ⊢; linarith [hp.2.2.2]⟩)).2.trans
      (Nat.ncard_offDiag_Ici_one_intCast_sub_eq_le_of_mul_le (c := -c) hq hpos hstep (by omega))

/-- Two-sided (`c : ℤ`) finite-horizon Zygmund bound on `Finset.Icc 1 N ×ˢ Finset.Icc 1 N` for
1-indexed Hadamard lacunary natural sequences. -/
theorem card_filter_Icc_one_offDiag_sub_eq_le_of_lacunary {m : ℕ → ℕ} {q : ℝ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < m k)
    (hstep : ∀ k ≥ 1, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) (N : ℕ) (c : ℤ) :
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
      p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c).card ≤ Real.zygmundDiffBound q := by
  refine (finset_card_le_ncard
    (finite_offDiag_Ici_one_sub_eq_of_lacunary hq hpos hstep c) ?_).trans
    (ncard_offDiag_Ici_one_sub_eq_le_of_lacunary hq hpos hstep c)
  rintro ⟨k, l⟩ hp
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  exact ⟨hp.1.1.1, hp.1.2.1, hp.2.1, hp.2.2⟩

/-- Equal-coefficient Diophantine bound
`diophantineCount (nSeq R ε) N a a c ≤ Real.zygmundDiffBound (3 / 2)` whenever `2 ≤ R`, `0 ≤ ε`,
`1 ≤ a`, and `c ≠ 0`. -/
theorem diophantineCount_nSeq_self_le {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (N : ℕ) {a : ℕ} (ha : 1 ≤ a) {c : ℤ} (hc : c ≠ 0) :
    diophantineCount (nSeq R ε) N a a c ≤ Real.zygmundDiffBound (3 / 2) := by
  rw [diophantineCount_def]
  refine (Finset.card_le_card ?_).trans
    (card_filter_Icc_one_offDiag_sub_eq_le_of_lacunary (m := nSeq R ε) (q := 3 / 2)
      (by norm_num) (fun k hk ↦ nSeq_pos R ε hk)
      (fun k hk ↦ three_halves_mul_nSeq_le_succ hR hε0 hk) N (c / (a : ℤ)))
  rintro ⟨k, l⟩ hp
  rw [Finset.mem_filter] at hp ⊢
  dsimp at hp ⊢
  refine ⟨hp.1, fun hkl ↦ hc (by subst hkl; linarith [hp.2]), ?_⟩
  have ha0 : (a : ℤ) ≠ 0 := by positivity
  have hmul : (a : ℤ) * ((nSeq R ε k : ℤ) - (nSeq R ε l : ℤ)) = c := by linarith [hp.2]
  rw [← hmul, Int.mul_ediv_cancel_left _ ha0]

/-! ### Section 4a: Cross-block Diophantine solutions (Lemma 2(ii)) -/

private lemma add_le_two_pow_add (x y : ℕ) : 2 ^ x + y ≤ 2 ^ (x + y) := by
  induction y with
  | zero => simp
  | succ y ih =>
    have h1 : 1 ≤ 2 ^ (x + y) := Nat.one_le_two_pow
    have h2 : 2 ^ (x + (y + 1)) = 2 ^ (x + y) + 2 ^ (x + y) := by
      rw [← Nat.add_assoc, pow_succ]; ring
    omega

private lemma superScale_mul_two_pow_le_of_lt {i₁ i₂ : ℕ} (_hi₁ : 1 ≤ i₁) (hlt : i₁ < i₂) :
    superScale i₁ * 2 ^ i₂ ≤ superScale i₂ := by
  set j := i₂ - 1
  have hi₂_eq : i₂ = j + 1 := by omega
  have hi₁_le : i₁ ≤ j := by omega
  have hj4_step : j ^ 4 + (j + 1) ≤ (j + 1) ^ 4 := by
    have : (j + 1) ^ 4 = j ^ 4 + 4 * j ^ 3 + 6 * j ^ 2 + 4 * j + 1 := by ring
    omega
  have hexp : 2 ^ (i₁ ^ 4) + i₂ ≤ 2 ^ (i₂ ^ 4) := by
    calc
      2 ^ (i₁ ^ 4) + i₂ ≤ 2 ^ (j ^ 4) + (j + 1) := by
        rw [hi₂_eq]
        exact Nat.add_le_add_right
          (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hi₁_le 4)) _
      _ ≤ 2 ^ (j ^ 4 + (j + 1)) := add_le_two_pow_add (j ^ 4) (j + 1)
      _ ≤ 2 ^ (i₂ ^ 4) := by rw [hi₂_eq]; exact Nat.pow_le_pow_right (by decide) hj4_step
  rw [superScale_def, superScale_def, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) hexp

private lemma two_mul_nSeq_lt_of_blockIndex_lt {R k l : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    {a b : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hlt : blockIndex R k < blockIndex R l) (hi₂ : a + 1 ≤ blockIndex R l) :
    2 * a * nSeq R ε k < b * nSeq R ε l := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hl0 : l ≠ 0 := Nat.ne_of_gt hl
  have hkl : k < l :=
    lt_of_mem_block_of_lt hlt (mem_block_blockIndex hR hk) (mem_block_blockIndex hR hl)
  have hm₁ : subBlockIndex R ε k < 2 ^ k := subBlockIndex_lt_two_pow hR hε0 hk
  have hbase_lt : 2 ^ k + subBlockIndex R ε k < 2 ^ l + subBlockIndex R ε l := by
    have hpow : 2 ^ (k + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hkl)
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    omega
  have h2a : 2 * a ≤ 2 ^ blockIndex R l :=
    (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le).trans
      ((pow_succ' 2 a).symm.trans_le (Nat.pow_le_pow_right (by decide) hi₂))
  have hscale : 2 * a * superScale (blockIndex R k) ≤ superScale (blockIndex R l) :=
    (mul_comm (2 * a) _).trans_le ((Nat.mul_le_mul_left _ h2a).trans
      (superScale_mul_two_pow_le_of_lt (one_le_blockIndex hR hk) hlt))
  rw [nSeq_def, nSeq_def]; simp only [hk0, hl0, ↓reduceIte]
  exact ((mul_assoc _ _ _).symm.trans_le (Nat.mul_le_mul_right _ hscale)).trans_lt
    ((Nat.mul_lt_mul_of_pos_left hbase_lt (superScale_pos _)).trans_le
      (by simpa using Nat.mul_le_mul_right _ hb))

private lemma two_mul_nSeq_le_of_blockIndex_gt {R k l : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    {a b : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hgt : blockIndex R l < blockIndex R k) (hi₁ : R + b + 5 ≤ blockIndex R k) :
    2 * b * nSeq R ε l ≤ a * nSeq R ε k := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk; have hl0 : l ≠ 0 := Nat.ne_of_gt hl
  set i₁ := blockIndex R k; set i₂ := blockIndex R l; set j := i₁ - 1
  have hj_ge : R + b + 4 ≤ j := by omega
  have hi₁_eq : i₁ = j + 1 := by omega
  have hi₂_le : i₂ ≤ j := by omega
  have hl_le : l ≤ 2 * R ^ j := (le_two_mul_pow_blockIndex hR hl).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hi₂_le))
  have hm₂ : subBlockIndex R ε l < 2 ^ l := subBlockIndex_lt_two_pow hR hε0 hl
  have hbase_le : 2 ^ l + subBlockIndex R ε l ≤ 2 ^ (2 * R ^ j + 1) := by
    have h2 : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [pow_succ]; ring
    exact (by omega : 2 ^ l + subBlockIndex R ε l ≤ 2 ^ (l + 1)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hscale_le : superScale i₂ ≤ superScale j := by
    rcases eq_or_lt_of_le hi₂_le with heq | hlt
    · rw [heq]
    · exact (strictMono_superScale hlt).le
  have hexp_bound : 2 ^ (j ^ 4) + 2 * R ^ j + b + 2 ≤ 2 ^ (i₁ ^ 4) := by
    have hRpow : R ^ j ≤ 2 ^ (R * j) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le j
    have hp1 : 2 * R ^ j ≤ 2 ^ (R * j + b + 3) := (Nat.mul_le_mul_left 2 hRpow).trans
      ((pow_succ' 2 _).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have hp2 : b + 2 ≤ 2 ^ (R * j + b + 3) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hdouble1 : 2 ^ (R * j + b + 3) + 2 ^ (R * j + b + 3) = 2 ^ (R * j + b + 4) := by
      rw [show R * j + b + 4 = (R * j + b + 3) + 1 by omega, pow_succ]; ring
    have hpoly : R * j + b + 4 ≤ j ^ 4 := by
      have hj2 : R * j + b + 4 ≤ j ^ 2 := by nlinarith
      have hsq : j ^ 4 = j ^ 2 * j ^ 2 := by ring
      nlinarith [show 1 ≤ j ^ 2 by nlinarith]
    have hp_j4 : 2 * R ^ j + b + 2 ≤ 2 ^ (j ^ 4) :=
      (by omega : 2 * R ^ j + b + 2 ≤ 2 ^ (R * j + b + 4)).trans
        (Nat.pow_le_pow_right (by decide) hpoly)
    have hj4_step : j ^ 4 + 1 ≤ (j + 1) ^ 4 := by
      have : (j + 1) ^ 4 = j ^ 4 + 4 * j ^ 3 + 6 * j ^ 2 + 4 * j + 1 := by ring
      omega
    have hdouble2 : 2 ^ (j ^ 4) + 2 ^ (j ^ 4) = 2 ^ (j ^ 4 + 1) := by rw [pow_succ]; ring
    rw [hi₁_eq]
    exact (by omega : 2 ^ (j ^ 4) + 2 * R ^ j + b + 2 ≤ 2 ^ (j ^ 4 + 1)).trans
      (Nat.pow_le_pow_right (by decide) hj4_step)
  rw [nSeq_def, nSeq_def]; simp only [hl0, hk0, ↓reduceIte]
  have hk_pos : 1 ≤ 2 ^ k + subBlockIndex R ε k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have h1 : 2 * b * (superScale i₂ * (2 ^ l + subBlockIndex R ε l)) ≤
      2 ^ (2 ^ (j ^ 4) + 2 * R ^ j + b + 2) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
      (Nat.mul_le_mul hscale_le hbase_le)).trans_eq ?_
    rw [superScale_def, show 2 * 2 ^ b * (2 ^ (2 ^ (j ^ 4)) * 2 ^ (2 * R ^ j + 1)) =
      2 ^ 1 * 2 ^ b * 2 ^ (2 ^ (j ^ 4)) * 2 ^ (2 * R ^ j + 1) by ring,
      ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  have h2 : 2 ^ (2 ^ (j ^ 4) + 2 * R ^ j + b + 2) ≤
      superScale i₁ * (2 ^ k + subBlockIndex R ε k) := by
    rw [superScale_def]
    exact (Nat.pow_le_pow_right (by decide) hexp_bound).trans (Nat.le_mul_of_pos_right _ hk_pos)
  exact (h1.trans h2).trans (by simpa using Nat.mul_le_mul_right _ ha)

private lemma finite_and_ncard_le_of_fst_mul_le {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    {a b K₀ M : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hM : 1 ≤ M) {c : ℤ} (hc : 0 ≤ c)
    {S : Set (ℕ × ℕ)}
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c)
    (hbound : ∀ p ∈ S, K₀ < p.1 → (a : ℤ) * (nSeq R ε p.1 : ℤ) ≤ (M : ℤ) * c) :
    S.Finite ∧ S.ncard ≤ K₀ + ⌊Real.log (M : ℝ) / Real.log (3 / 2)⌋₊ + 1 := by
  have hinj_n : Set.InjOn (nSeq R ε) (Set.Ici 1) := injOn_nSeq_Ici_one hR hε0
  have hinj_fst : Set.InjOn Prod.fst S := by
    rintro ⟨k₁, l₁⟩ hp₁ ⟨k₂, l₂⟩ hp₂ hfst
    dsimp at hfst; subst hfst
    have h₁ := hS (k₁, l₁) hp₁; have h₂ := hS (k₁, l₂) hp₂; dsimp at h₁ h₂
    have hb0 : (b : ℤ) ≠ 0 := by positivity
    exact Prod.ext rfl (hinj_n h₁.2.1 h₂.2.1
      (Nat.cast_injective (mul_left_cancel₀ hb0 (by linarith [h₁.2.2, h₂.2.2]))))
  set A : ℝ := if c = 0 then 1 else (c : ℝ) / (a : ℝ)
  have ha_real : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hA_pos : 0 < A := by
    dsimp [A]; split_ifs with hc0
    · exact zero_lt_one
    · exact div_pos (Int.cast_pos.mpr (by omega)) ha_real
  have hM_ge : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hLac : ∀ k ≥ 1, 0 < (nSeq R ε k : ℝ) ∧
      (3 / 2 : ℝ) * (nSeq R ε k : ℝ) ≤ (nSeq R ε (k + 1) : ℝ) :=
    fun k hk ↦ ⟨Nat.cast_pos.mpr (nSeq_pos R ε hk), three_halves_mul_nSeq_le_succ hR hε0 hk⟩
  let U₀ : Set ℕ := (Finset.Icc 1 K₀ : Set ℕ)
  let U₁ : Set ℕ := {k : ℕ | 1 ≤ k ∧ A ≤ (nSeq R ε k : ℝ) ∧ (nSeq R ε k : ℝ) ≤ (M : ℝ) * A}
  have hfin_U : (U₀ ∪ U₁).Finite := (Finset.finite_toSet _).union
    (Real.finite_setOf_ge_and_le_mul_le_of_mul_le (by norm_num) hA_pos hM_ge hLac)
  have hmaps : ∀ p ∈ S, p.1 ∈ U₀ ∪ U₁ := by
    rintro ⟨k, l⟩ hp
    have hp' := hS (k, l) hp; dsimp at hp' ⊢
    rcases le_or_gt k K₀ with hle | hgt
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hp'.1, hle⟩))
    · have hle_int := hbound (k, l) hp hgt; dsimp at hle_int
      have hc0 : c ≠ 0 := by
        rintro rfl
        have := nSeq_pos R ε hp'.1
        have : (0 : ℤ) < (a : ℤ) * (nSeq R ε k : ℤ) := by positivity
        linarith
      have hA_eq : A = (c : ℝ) / (a : ℝ) := by simp [A, hc0]
      refine Or.inr ⟨hp'.1, ?_, ?_⟩
      · rw [hA_eq, div_le_iff₀ ha_real]
        have hnl_nn : (0 : ℤ) ≤ (b : ℤ) * (nSeq R ε l : ℤ) := by positivity
        have hge_int : c ≤ (a : ℤ) * (nSeq R ε k : ℤ) := by linarith [hp'.2.2]
        have hge : (c : ℝ) ≤ (a : ℝ) * (nSeq R ε k : ℝ) := by exact_mod_cast hge_int
        linarith
      · rw [hA_eq, ← mul_div_assoc, le_div_iff₀ ha_real]
        have hle_r : (a : ℝ) * (nSeq R ε k : ℝ) ≤ (M : ℝ) * (c : ℝ) := by exact_mod_cast hle_int
        linarith
  refine ⟨Set.Finite.of_finite_image
    (hfin_U.subset (by rintro k ⟨p, hp, rfl⟩; exact hmaps p hp)) hinj_fst, ?_⟩
  have hU₀ : U₀.ncard = K₀ := by rw [Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hU₁ : U₁.ncard ≤ ⌊Real.log (M : ℝ) / Real.log (3 / 2)⌋₊ + 1 :=
    Real.ncard_setOf_ge_and_le_mul_le_of_mul_le (by norm_num) hA_pos hM_ge hLac
  have h1 := Set.ncard_le_ncard_of_injOn Prod.fst hmaps hinj_fst hfin_U
  have h2 := Set.ncard_union_le U₀ U₁
  omega

private lemma crossBlock_nonneg_bound {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {c : ℤ} (hc : 0 ≤ c) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ blockIndex R p.1 ≠ blockIndex R p.2 ∧
      (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c}.Finite ∧
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ blockIndex R p.1 ≠ blockIndex R p.2 ∧
      (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c}.ncard ≤
      blockEnd R (R + a + b + 4) + ⌊Real.log (2 : ℝ) / Real.log (3 / 2)⌋₊ + 1 := by
  refine finite_and_ncard_le_of_fst_mul_le hR hε0 ha hb (by decide : 1 ≤ 2) hc
    (fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.2⟩) ?_
  rintro ⟨k, l⟩ ⟨hk1, hl1, hne, hdiff⟩ hk_gt
  dsimp at hk1 hl1 hne hdiff hk_gt ⊢
  have hi₁_ge : R + a + b + 5 ≤ blockIndex R k := by
    by_contra hlt
    have hk_mem := (mem_block_iff.mp (mem_block_blockIndex hR hk1)).2.2
    have hbe_le := monotone_blockEnd R (by omega : blockIndex R k ≤ R + a + b + 4)
    omega
  rcases lt_trichotomy (blockIndex R k) (blockIndex R l) with hlt | heq | hgt
  · have hlt_int : 2 * (a : ℤ) * (nSeq R ε k : ℤ) < (b : ℤ) * (nSeq R ε l : ℤ) := by
      exact_mod_cast two_mul_nSeq_lt_of_blockIndex_lt hR hε0 hb hk1 hl1 hlt (by omega)
    have hpos_int : (0 : ℤ) < (a : ℤ) * (nSeq R ε k : ℤ) := by
      have := nSeq_pos R ε hk1; positivity
    linarith
  · exact absurd heq hne
  · have hle_int : 2 * (b : ℤ) * (nSeq R ε l : ℤ) ≤ (a : ℤ) * (nSeq R ε k : ℤ) := by
      exact_mod_cast two_mul_nSeq_le_of_blockIndex_gt hR hε0 ha hk1 hl1 hgt (by omega)
    linarith

/-- Uniform finiteness and `O(1)` cardinality bound for cross-block Diophantine solutions
(`blockIndex R k ≠ blockIndex R l`), valid for all `1 ≤ a`, `1 ≤ b`, and uniformly in all
`c : ℤ` (covering Lemma 2(ii) in full generality). -/
theorem exists_ncard_crossBlock_nSeq_le {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ C : ℕ, ∀ c : ℤ,
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ blockIndex R p.1 ≠ blockIndex R p.2 ∧
        (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c}.Finite ∧
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ blockIndex R p.1 ≠ blockIndex R p.2 ∧
        (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c}.ncard ≤ C := by
  refine ⟨blockEnd R (R + a + b + 4) + blockEnd R (R + b + a + 4) +
    ⌊Real.log (2 : ℝ) / Real.log (3 / 2)⌋₊ + 1, fun c ↦ ?_⟩
  rcases le_or_gt 0 c with hc | hc
  · obtain ⟨hfin, hle⟩ := crossBlock_nonneg_bound hR hε0 ha hb hc
    exact ⟨hfin, by omega⟩
  · obtain ⟨hfin, hle⟩ := crossBlock_nonneg_bound hR hε0 hb ha (c := -c) (by omega)
    obtain ⟨hfinS, hleS⟩ := finite_ncard_of_swap hfin
      (S := {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ blockIndex R p.1 ≠ blockIndex R p.2 ∧
        (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c})
      (fun ⟨_, _⟩ ⟨hk1, hl1, hne, hdiff⟩ ↦ ⟨hl1, hk1, hne.symm, by dsimp at hdiff ⊢; linarith⟩)
    exact ⟨hfinS, by omega⟩

/-- Finite-prefix off-diagonal block sum formulation of Lemma 2(ii): for `2 ≤ R`, `0 ≤ ε`,
`1 ≤ a`, and `1 ≤ b`, there exists `C : ℕ` independent of `I` and `c` bounding
`∑ (i₁, i₂) ∈ (Icc 1 I).offDiag, #{(k, l) ∈ Δ_{i₁} × Δ_{i₂} : a n_k - b n_l = c}`. -/
theorem exists_sum_offDiag_block_nSeq_le {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ C : ℕ, ∀ (I : ℕ) (c : ℤ),
      (∑ idx ∈ (Finset.Icc 1 I).offDiag,
        ((block R idx.1 ×ˢ block R idx.2).filter fun p ↦
          (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c).card) ≤ C := by
  obtain ⟨C, hC⟩ := exists_ncard_crossBlock_nSeq_le hR hε0 ha hb
  refine ⟨C, fun I c ↦ ?_⟩
  let g : ℕ × ℕ → Finset (ℕ × ℕ) := fun idx ↦
    (block R idx.1 ×ˢ block R idx.2).filter fun p ↦
      (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c
  have hdisj : ((Finset.Icc 1 I).offDiag : Set (ℕ × ℕ)).PairwiseDisjoint g := by
    rintro ⟨i₁, i₂⟩ _ ⟨j₁, j₂⟩ _ hne
    change Disjoint (g (i₁, i₂)) (g (j₁, j₂))
    rw [Finset.disjoint_left]
    rintro ⟨k, l⟩ h1 h2
    rw [Finset.mem_filter, Finset.mem_product] at h1 h2
    dsimp at h1 h2
    exact hne (Prod.ext
      ((blockIndex_eq_of_mem_block hR h1.1.1).symm.trans (blockIndex_eq_of_mem_block hR h2.1.1))
      ((blockIndex_eq_of_mem_block hR h1.1.2).symm.trans (blockIndex_eq_of_mem_block hR h2.1.2)))
  rw [← Finset.card_biUnion hdisj]
  refine (finset_card_le_ncard (hC c).1 ?_).trans (hC c).2
  rintro ⟨k, l⟩ hp
  rw [Finset.mem_coe, Finset.mem_biUnion] at hp
  rcases hp with ⟨⟨i₁, i₂⟩, hidx, hmem⟩
  rw [Finset.mem_offDiag] at hidx
  rw [Finset.mem_filter, Finset.mem_product] at hmem
  exact ⟨one_le_of_mem_block hmem.1.1, one_le_of_mem_block hmem.1.2, by
    rw [blockIndex_eq_of_mem_block hR hmem.1.1, blockIndex_eq_of_mem_block hR hmem.1.2]
    exact hidx.2.2, hmem.2⟩

/-! ### Section 4b: Non-dyadic ratio Diophantine solutions (Lemma 2(i)) -/

private lemma blockIndex_le_self {R k : ℕ} (hR : 2 ≤ R) (hk : 1 ≤ k) :
    blockIndex R k ≤ k := by
  set i := blockIndex R k
  have hi : 1 ≤ i := one_le_blockIndex hR hk
  have hpow : R ^ (i - 1) ≤ k := pow_blockIndex_sub_one_le hR hk
  rcases eq_or_lt_of_le hi with _ | hi2
  · omega
  · set m := i - 2
    have hm_le : m + 2 ≤ 2 ^ (m + 1) := by
      have := Nat.lt_two_pow_self (n := m)
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
      omega
    calc
      i = m + 2 := by omega
      _ ≤ 2 ^ (i - 1) := by rwa [show i - 1 = m + 1 by omega]
      _ ≤ R ^ (i - 1) := Nat.pow_le_pow_left hR _
      _ ≤ k := hpow

private lemma two_mul_sq_le_four_pow {M : ℕ} (hM : 2 ≤ M) : 2 * M ^ 2 ≤ 4 ^ M := by
  induction M, hM using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    calc
      2 * (m + 1) ^ 2 ≤ 4 * (2 * m ^ 2) := by nlinarith
      _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (m + 1) := (pow_succ' 4 m).symm

private lemma mul_le_two_pow_of_ge {M t : ℕ} (hM : 2 ≤ M) (ht : 2 * M ≤ t) :
    M * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    calc
      M * (2 * M) = 2 * M ^ 2 := by ring
      _ ≤ 4 ^ M := two_mul_sq_le_four_pow hM
      _ = 2 ^ (2 * M) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  | succ s hs ih =>
    have hs_pos : 1 ≤ s := by omega
    calc
      M * (s + 1) ≤ 2 * (M * s) := by nlinarith
      _ ≤ 2 * 2 ^ s := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (s + 1) := (pow_succ' 2 s).symm

private lemma max_le_two_mul_abs_dyadic_sub_of_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hne : ∀ d : ℕ, a * 2 ^ d ≠ b) {k l : ℕ} (hlk : l ≤ k) :
    ((max (a * 2 ^ k) (b * 2 ^ l) : ℕ) : ℤ) ≤
      (2 * a * b : ℤ) * |(a : ℤ) * (2 ^ k : ℤ) - (b : ℤ) * (2 ^ l : ℤ)| := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk
  have hne_int : (a : ℤ) * (2 ^ d : ℤ) - (b : ℤ) ≠ 0 := by
    intro h0
    exact hne d (by exact_mod_cast sub_eq_zero.mp h0)
  have habs_ge1 : (1 : ℤ) ≤ |(a : ℤ) * (2 ^ d : ℤ) - (b : ℤ)| := Int.one_le_abs hne_int
  have hcore : ((max (a * 2 ^ d) b : ℕ) : ℤ) ≤
      (2 * a * b : ℤ) * |(a : ℤ) * (2 ^ d : ℤ) - (b : ℤ)| := by
    rcases le_or_gt (a * 2 ^ d) (2 * a * b) with hle | hgt
    · have hmax_int : ((max (a * 2 ^ d) b : ℕ) : ℤ) ≤ (2 * a * b : ℤ) := by
        exact_mod_cast max_le hle (by nlinarith)
      exact hmax_int.trans (by
        simpa using Int.mul_le_mul_of_nonneg_left habs_ge1 (by positivity : (0 : ℤ) ≤ 2 * a * b))
    · have hb_lt : 2 * b < a * 2 ^ d := by nlinarith
      rw [max_eq_left (by omega)]
      push_cast
      have hpos_diff : 0 ≤ (a : ℤ) * (2 ^ d : ℤ) - (b : ℤ) := by
        have : (b : ℤ) ≤ (a : ℤ) * (2 ^ d : ℤ) := by exact_mod_cast (by omega : b ≤ a * 2 ^ d)
        linarith
      rw [abs_of_nonneg hpos_diff]
      have hab_ge1 : (1 : ℤ) ≤ (a : ℤ) * (b : ℤ) := by nlinarith
      have hb_lt_int : 2 * (b : ℤ) < (a : ℤ) * (2 ^ d : ℤ) := by exact_mod_cast hb_lt
      nlinarith
  have hfactor : |(a : ℤ) * (2 ^ (l + d) : ℤ) - (b : ℤ) * (2 ^ l : ℤ)| =
      (2 ^ l : ℤ) * |(a : ℤ) * (2 ^ d : ℤ) - (b : ℤ)| := by
    have hrew : (a : ℤ) * (2 ^ (l + d) : ℤ) - (b : ℤ) * (2 ^ l : ℤ) =
        (2 ^ l : ℤ) * ((a : ℤ) * (2 ^ d : ℤ) - (b : ℤ)) := by rw [pow_add]; ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 ^ l : ℤ))]
  have hmax_fac : max (a * 2 ^ (l + d)) (b * 2 ^ l) = 2 ^ l * max (a * 2 ^ d) b := by
    rw [show a * 2 ^ (l + d) = 2 ^ l * (a * 2 ^ d) by rw [pow_add]; ring,
      show b * 2 ^ l = 2 ^ l * b from mul_comm _ _, Nat.mul_max_mul_left]
  rw [hmax_fac, Nat.cast_mul, hfactor, Nat.cast_pow, Nat.cast_ofNat]
  exact (Int.mul_le_mul_of_nonneg_left hcore (by positivity)).trans_eq (by ring)

private lemma max_le_two_mul_abs_dyadic_sub {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : ∀ r : ℤ, (a : ℝ) / (b : ℝ) ≠ (2 : ℝ) ^ r) (k l : ℕ) :
    ((max (a * 2 ^ k) (b * 2 ^ l) : ℕ) : ℤ) ≤
      (2 * a * b : ℤ) * |(a : ℤ) * (2 ^ k : ℤ) - (b : ℤ) * (2 ^ l : ℤ)| := by
  have hne_left : ∀ d : ℕ, a * 2 ^ d ≠ b := fun d heq ↦ hab (-(d : ℤ)) (by
    have hb_eq : (b : ℝ) = (a : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast heq.symm
    have hpow_ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
    rw [zpow_neg, zpow_natCast, div_eq_iff (Nat.cast_ne_zero.mpr (by omega)), hb_eq]
    field_simp [hpow_ne])
  have hne_right : ∀ d : ℕ, b * 2 ^ d ≠ a := fun d heq ↦ hab (d : ℤ) (by
    have ha_eq : (a : ℝ) = (b : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast heq.symm
    rw [zpow_natCast, div_eq_iff (Nat.cast_ne_zero.mpr (by omega)), ha_eq, mul_comm])
  rcases le_total l k with hlk | hkl
  · exact max_le_two_mul_abs_dyadic_sub_of_le ha hb hne_left hlk
  · rw [max_comm, abs_sub_comm, show (2 * a * b : ℤ) = (2 * b * a : ℤ) by ring]
    exact max_le_two_mul_abs_dyadic_sub_of_le hb ha hne_right hkl

private lemma mul_nSeq_le_eight_mul_abs_of_sameBlock {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : ∀ r : ℤ, (a : ℝ) / (b : ℝ) ≠ (2 : ℝ) ^ r)
    {k l : ℕ} (hk : 16 * a * b < k) (hl : 16 * a * b < l)
    (hbi : blockIndex R k = blockIndex R l) :
    (a : ℤ) * (nSeq R ε k : ℤ) ≤
      (8 * a * b : ℤ) * |(a : ℤ) * (nSeq R ε k : ℤ) - (b : ℤ) * (nSeq R ε l : ℤ)| := by
  have ⟨hk1, hl1⟩ : 1 ≤ k ∧ 1 ≤ l := ⟨by nlinarith, by nlinarith⟩
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk1; have hl0 : l ≠ 0 := Nat.ne_of_gt hl1
  set m₁ := subBlockIndex R ε k; set m₂ := subBlockIndex R ε l
  have hm₁_pow : 8 * a * b * m₁ ≤ 2 ^ k := (Nat.mul_le_mul_left _
    ((subBlockIndex_le_blockIndex hR hε0 hk1).trans (blockIndex_le_self hR hk1))).trans
    (mul_le_two_pow_of_ge (by nlinarith) (by nlinarith))
  have hm₂_pow : 8 * a * b * m₂ ≤ 2 ^ l := (Nat.mul_le_mul_left _
    ((subBlockIndex_le_blockIndex hR hε0 hl1).trans (blockIndex_le_self hR hl1))).trans
    (mul_le_two_pow_of_ge (by nlinarith) (by nlinarith))
  set W : ℕ := max (a * 2 ^ k) (b * 2 ^ l)
  have hpert1 : 8 * a * b * (a * m₁) ≤ W := (by ring : 8 * a * b * (a * m₁) =
    a * (8 * a * b * m₁)).trans_le ((Nat.mul_le_mul_left a hm₁_pow).trans (le_max_left _ _))
  have hpert2 : 8 * a * b * (b * m₂) ≤ W := (by ring : 8 * a * b * (b * m₂) =
    b * (8 * a * b * m₂)).trans_le ((Nat.mul_le_mul_left b hm₂_pow).trans (le_max_right _ _))
  have hpert_int : (4 * a * b : ℤ) * ((a : ℤ) * (m₁ : ℤ) + (b : ℤ) * (m₂ : ℤ)) ≤ (W : ℤ) := by
    have : 2 * (4 * a * b * (a * m₁ + b * m₂)) ≤ 2 * W := by linarith
    exact_mod_cast (by omega : 4 * a * b * (a * m₁ + b * m₂) ≤ W)
  have hdyad : (W : ℤ) ≤ (2 * a * b : ℤ) * |(a : ℤ) * (2 ^ k : ℤ) - (b : ℤ) * (2 ^ l : ℤ)| :=
    max_le_two_mul_abs_dyadic_sub ha hb hab k l
  set X : ℤ := (a : ℤ) * (2 ^ k : ℤ) - (b : ℤ) * (2 ^ l : ℤ)
  set Y : ℤ := (a : ℤ) * ((2 ^ k : ℤ) + (m₁ : ℤ)) - (b : ℤ) * ((2 ^ l : ℤ) + (m₂ : ℤ))
  have htri : |X| ≤ |Y| + ((a : ℤ) * (m₁ : ℤ) + (b : ℤ) * (m₂ : ℤ)) := by
    have hXY : X = Y - ((a : ℤ) * (m₁ : ℤ) - (b : ℤ) * (m₂ : ℤ)) := by ring
    have hrem : |(a : ℤ) * (m₁ : ℤ) - (b : ℤ) * (m₂ : ℤ)| ≤
        (a : ℤ) * (m₁ : ℤ) + (b : ℤ) * (m₂ : ℤ) :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    rw [hXY]; exact (abs_sub _ _).trans (by linarith)
  have hW_le : (W : ℤ) ≤ (4 * a * b : ℤ) * |Y| := by
    have hnn : (0 : ℤ) ≤ (4 * a * b : ℤ) := by positivity
    nlinarith [htri, hdyad]
  have hm₁_lt : m₁ < 2 ^ k := subBlockIndex_lt_two_pow hR hε0 hk1
  have ha_base : (a : ℤ) * ((2 ^ k : ℤ) + (m₁ : ℤ)) ≤ 2 * (W : ℤ) := by
    have hnat : a * (2 ^ k + m₁) ≤ 2 * W :=
      (by nlinarith : a * (2 ^ k + m₁) ≤ 2 * (a * 2 ^ k)).trans
        (Nat.mul_le_mul_left 2 (le_max_left _ _))
    exact_mod_cast hnat
  have hbase_bound : (a : ℤ) * ((2 ^ k : ℤ) + (m₁ : ℤ)) ≤ (8 * a * b : ℤ) * |Y| := by linarith
  have hnk_eq : nSeq R ε k = superScale (blockIndex R k) * (2 ^ k + m₁) := by
    rw [nSeq_def]; simp only [hk0, ↓reduceIte]; rfl
  have hnl_eq : nSeq R ε l = superScale (blockIndex R k) * (2 ^ l + m₂) := by
    rw [nSeq_def]; simp only [hl0, ↓reduceIte, ← hbi]; rfl
  rw [hnk_eq, hnl_eq]
  set S_scale : ℤ := (superScale (blockIndex R k) : ℤ)
  have hS_nn : 0 ≤ S_scale := by positivity
  have hrew_lhs : (a : ℤ) * ((superScale (blockIndex R k) * (2 ^ k + m₁) : ℕ) : ℤ) =
      S_scale * ((a : ℤ) * ((2 ^ k : ℤ) + (m₁ : ℤ))) := by push_cast; ring
  have hrew_rhs : |(a : ℤ) * ((superScale (blockIndex R k) * (2 ^ k + m₁) : ℕ) : ℤ) -
      (b : ℤ) * ((superScale (blockIndex R k) * (2 ^ l + m₂) : ℕ) : ℤ)| = S_scale * |Y| := by
    have hfac : (a : ℤ) * ((superScale (blockIndex R k) * (2 ^ k + m₁) : ℕ) : ℤ) -
        (b : ℤ) * ((superScale (blockIndex R k) * (2 ^ l + m₂) : ℕ) : ℤ) = S_scale * Y := by
      push_cast; ring
    rw [hfac, abs_mul, abs_of_nonneg hS_nn]
  rw [hrew_rhs, hrew_lhs]
  exact (Int.mul_le_mul_of_nonneg_left hbase_bound hS_nn).trans_eq (by ring)

private lemma nonDyadic_nonneg_bound {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : ∀ r : ℤ, (a : ℝ) / (b : ℝ) ≠ (2 : ℝ) ^ r) :
    ∃ C : ℕ, ∀ c : ℤ, 0 ≤ c →
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c}.Finite ∧
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c}.ncard ≤ C := by
  obtain ⟨C_cross, hC_cross⟩ := exists_ncard_crossBlock_nSeq_le hR hε0 ha hb
  set K₁ : ℕ := 16 * a * b
  set M₁ : ℕ := 8 * a * b
  refine ⟨C_cross + K₁ + (K₁ + ⌊Real.log (M₁ : ℝ) / Real.log (3 / 2)⌋₊ + 1), fun c hc ↦ ?_⟩
  let S_all : Set (ℕ × ℕ) := {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
    (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c}
  let S_cross : Set (ℕ × ℕ) := {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
    blockIndex R p.1 ≠ blockIndex R p.2 ∧
    (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c}
  let S_low : Set (ℕ × ℕ) := {p : ℕ × ℕ | p ∈ S_all ∧ p.2 ≤ K₁}
  let S_high : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | p ∈ S_all ∧ blockIndex R p.1 = blockIndex R p.2 ∧ K₁ < p.2}
  have hcov : S_all ⊆ S_cross ∪ (S_low ∪ S_high) := by
    rintro ⟨k, l⟩ hp
    by_cases hbi : blockIndex R k = blockIndex R l
    · rcases le_or_gt l K₁ with hle | hgt
      · exact Or.inr (Or.inl ⟨hp, hle⟩)
      · exact Or.inr (Or.inr ⟨hp, hbi, hgt⟩)
    · exact Or.inl ⟨hp.1, hp.2.1, hbi, hp.2.2⟩
  have hinj_n : Set.InjOn (nSeq R ε) (Set.Ici 1) := injOn_nSeq_Ici_one hR hε0
  have hinj_snd : Set.InjOn Prod.snd S_low := by
    rintro ⟨k₁, l₁⟩ ⟨hp₁, _⟩ ⟨k₂, l₂⟩ ⟨hp₂, _⟩ hsnd
    dsimp at hsnd; subst hsnd; dsimp [S_all] at hp₁ hp₂
    have ha0 : (a : ℤ) ≠ 0 := by positivity
    exact Prod.ext (hinj_n hp₁.1 hp₂.1
      (Nat.cast_injective (mul_left_cancel₀ ha0 (by linarith [hp₁.2.2, hp₂.2.2])))) rfl
  have hmaps_low : ∀ p ∈ S_low, p.2 ∈ (Finset.Icc 1 K₁ : Set ℕ) :=
    fun ⟨_, _⟩ ⟨hp, hle⟩ ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hp.2.1, hle⟩)
  have hfin_Icc : (Finset.Icc 1 K₁ : Set ℕ).Finite := Finset.finite_toSet _
  have hfin_low : S_low.Finite := Set.Finite.of_finite_image
    (hfin_Icc.subset (by rintro l ⟨p, hp, rfl⟩; exact hmaps_low p hp)) hinj_snd
  have hle_low : S_low.ncard ≤ K₁ :=
    (Set.ncard_le_ncard_of_injOn Prod.snd hmaps_low hinj_snd hfin_Icc).trans_eq
      (by rw [Set.ncard_coe_finset, Nat.card_Icc]; omega)
  obtain ⟨hfin_high, hle_high⟩ :=
    finite_and_ncard_le_of_fst_mul_le (S := S_high) hR hε0 ha hb (M := M₁) (K₀ := K₁)
      (by dsimp [M₁]; nlinarith) hc (fun p hp ↦ hp.1) (by
        rintro ⟨k, l⟩ ⟨hp, hbi, hl_gt⟩ hk_gt
        dsimp [S_all] at hp hbi hl_gt hk_gt ⊢
        have hle := mul_nSeq_le_eight_mul_abs_of_sameBlock hR hε0 ha hb hab hk_gt hl_gt hbi
        rwa [hp.2.2, abs_of_nonneg hc] at hle)
  have hfin_union : (S_cross ∪ (S_low ∪ S_high)).Finite :=
    (hC_cross c).1.union (hfin_low.union hfin_high)
  refine ⟨hfin_union.subset hcov, ?_⟩
  have h1 := Set.ncard_le_ncard hcov hfin_union
  have h2 := Set.ncard_union_le S_cross (S_low ∪ S_high)
  have h3 := Set.ncard_union_le S_low S_high
  have hcross_le : S_cross.ncard ≤ C_cross := (hC_cross c).2
  change S_all.ncard ≤ C_cross + K₁ + (K₁ + ⌊Real.log (M₁ : ℝ) / Real.log (3 / 2)⌋₊ + 1)
  omega

/-- Lemma 2(i): when `(a : ℝ) / (b : ℝ)` is not an integer power of `2` (`1 ≤ a`, `1 ≤ b`), the
global Diophantine solution set `{(k, l) : k ≥ 1, l ≥ 1, a n_k - b n_l = c}` is finite and has
uniformly `O(1)` cardinality across all `c : ℤ`. -/
theorem exists_ncard_nSeq_le_of_div_ne_two_zpow {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : ∀ r : ℤ, (a : ℝ) / (b : ℝ) ≠ (2 : ℝ) ^ r) :
    ∃ C : ℕ, ∀ c : ℤ,
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c}.Finite ∧
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c}.ncard ≤ C := by
  have hba : ∀ r : ℤ, (b : ℝ) / (a : ℝ) ≠ (2 : ℝ) ^ r := fun r hr ↦
    hab (-r) (by rw [zpow_neg, ← hr, inv_div])
  obtain ⟨C₁, hC₁⟩ := nonDyadic_nonneg_bound hR hε0 ha hb hab
  obtain ⟨C₂, hC₂⟩ := nonDyadic_nonneg_bound hR hε0 hb ha hba
  refine ⟨max C₁ C₂, fun c ↦ ?_⟩
  rcases le_or_gt 0 c with hc | hc
  · obtain ⟨hfin, hle⟩ := hC₁ c hc
    exact ⟨hfin, hle.trans (le_max_left _ _)⟩
  · obtain ⟨hfin, hle⟩ := hC₂ (-c) (by omega)
    obtain ⟨hfinS, hleS⟩ := finite_ncard_of_swap hfin
      (S := {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
        (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c})
      (fun ⟨_, _⟩ ⟨hk1, hl1, hdiff⟩ ↦ ⟨hl1, hk1, by dsimp at hdiff ⊢; linarith⟩)
    exact ⟨hfinS, hleS.trans (hle.trans (le_max_right _ _))⟩

/-- Finite-horizon `diophantineCount` consequence of Lemma 2(i): when `(a : ℝ) / (b : ℝ)` is not
an integer power of `2` (`1 ≤ a`, `1 ≤ b`), `diophantineCount (nSeq R ε) N a b c` is uniformly
bounded across all `N : ℕ` and all `c : ℤ`. -/
theorem exists_diophantineCount_nSeq_le_of_div_ne_two_zpow {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : ∀ r : ℤ, (a : ℝ) / (b : ℝ) ≠ (2 : ℝ) ^ r) :
    ∃ C : ℕ, ∀ (N : ℕ) (c : ℤ), diophantineCount (nSeq R ε) N a b c ≤ C := by
  obtain ⟨C, hC⟩ := exists_ncard_nSeq_le_of_div_ne_two_zpow hR hε0 ha hb hab
  refine ⟨C, fun N c ↦ ?_⟩
  rw [diophantineCount_def]
  refine (finset_card_le_ncard (hC c).1 ?_).trans (hC c).2
  rintro ⟨k, l⟩ hp
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  exact ⟨hp.1.1.1, hp.1.2.1, hp.2⟩


end Papers.arxiv_2310_20257
