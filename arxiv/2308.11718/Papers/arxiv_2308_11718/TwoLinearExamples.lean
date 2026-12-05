module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dillon Snyder, "Products of $p$-Adic
   Valuation Trees", arXiv:2308.11718, https://arxiv.org/abs/2308.11718v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11718.TwoLinearTrees

/-!
# Section 4 Examples: Scaled Linear and Quadratic Product Trees

This module formalizes the worked numerical examples from Section 4 of Dillon Snyder, "Products of
$p$-Adic Valuation Trees" (`arXiv:2308.11718v1`, `CC BY 4.0`), in Lean under standard Lean axioms.

## Main declarations

- `example_4_2_digits`, `example_4_2_tree`: $3$-adic valuation tree of
  $\frac{3}{2}(n + 6) = \frac{3}{2} n + 9$.
- `example_4_4_digits`, `example_4_4_tree`: $5$-adic valuation tree of
  $(5n - 4)(n + 23) = 5n^2 + 111n - 92$.
- `example_4_5_digits`, `example_4_5_tree`: $2$-adic valuation tree of
  $(n - 16)(5n - 2) = 5n^2 - 82n + 32$.
- `example_4_6_digits`, `example_4_6_tree`: $2$-adic valuation tree of
  $\frac{3}{2}(n - 9)(3n + 1) = \frac{9}{2} n^2 - 39 n - \frac{27}{2}$.

## Source correspondence

- Example 4.2: `example_4_2_digits`, `example_4_2_tree`.
- Example 4.4: `example_4_4_digits`, `example_4_4_tree`.
- Example 4.5: `example_4_5_digits`, `example_4_5_tree`.
- Example 4.6: `example_4_6_digits`, `example_4_6_tree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_11718

section Section4Examples

/-! ### Worked examples from Section 4 -/

private lemma padicValRat_three_half_three : padicValRat 3 (3 / 2 : ℚ) = 1 := by
  rw [show (3 / 2 : ℚ) = ((3 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) by norm_num,
    padicValRat.div (by norm_num) (by norm_num), padicValRat.of_int, padicValRat.of_int]
  have h3 : padicValInt 3 3 = 1 := by
    have := (ratExtVal_intCast_eq_iff_dvd (p := 3) 3 1).mpr ⟨by decide, by decide⟩
    rw [ratExtVal_intCast_of_ne_zero 3 (by decide),
      show ((1 : ℕ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_inj] at this
    exact_mod_cast this
  rw [h3, padicValInt.eq_zero_of_not_dvd (by decide)]; norm_num

/-- Base-$3$ digit expansion of $-6 \in \mathbb{Z}_3$ and $3$-adic valuation $\nu_3(3/2) = 1$ for
$f(n) = \frac{3}{2}(n + 6) = \frac{3}{2} n + 9$. -/
theorem example_4_2_digits :
    let hmem : ‖(-((6 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[3])‖ ≤ 1 :=
      (norm_neg_div_le_one_iff_not_dvd (p := 3) (a := 1) (b := 6)
        (by decide) (by decide)).mpr (by decide)
    let α := linearRootPadicInt 3 1 6 hmem
    [α.digit 0, α.digit 1, α.digit 2, α.digit 3, α.digit 4] = [0, 1, 2, 2, 2] ∧
      [α.appr 0, α.appr 1, α.appr 2, α.appr 3, α.appr 4] = [0, 0, 3, 21, 75] ∧
      padicValRat 3 (3 / 2 : ℚ) = 1 := by
  intro hmem α
  have h := linearRoot_digits5 α 0 3 21 75 237
    (linearRoot_appr_eq_of_dvd (by decide) (by decide) hmem (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
  norm_num only at h; exact ⟨h.1, h.2, padicValRat_three_half_three⟩

/-- Concrete $3$-adic valuation tree of $f(n) = \frac{3}{2}(n + 6) = \frac{3}{2} n + 9$ at levels
$0$ through $5$, matching the tree of $n + 6$ with terminating valuations shifted by $+1$. -/
theorem example_4_2_tree :
    let S := fun n : ℕ ↦ (3 / 2 : ℚ) * (n : ℚ) + 9
    nonTerminatingTreeNodes S 3 0 = {0} ∧
    (terminatingTreeNodes S 3 1 = {1, 2} ∧ nonTerminatingTreeNodes S 3 1 = {0} ∧
      IsTerminatingWithVal S 3 1 1 1 ∧ IsTerminatingWithVal S 3 1 2 1) ∧
    (terminatingTreeNodes S 3 2 = {0, 6} ∧ nonTerminatingTreeNodes S 3 2 = {3} ∧
      IsTerminatingWithVal S 3 2 0 2 ∧ IsTerminatingWithVal S 3 2 6 2) ∧
    (terminatingTreeNodes S 3 3 = {3, 12} ∧ nonTerminatingTreeNodes S 3 3 = {21} ∧
      IsTerminatingWithVal S 3 3 3 3 ∧ IsTerminatingWithVal S 3 3 12 3) ∧
    (terminatingTreeNodes S 3 4 = {21, 48} ∧ nonTerminatingTreeNodes S 3 4 = {75} ∧
      IsTerminatingWithVal S 3 4 21 4 ∧ IsTerminatingWithVal S 3 4 48 4) ∧
    (terminatingTreeNodes S 3 5 = {75, 156} ∧ nonTerminatingTreeNodes S 3 5 = {237} ∧
      IsTerminatingWithVal S 3 5 75 5 ∧ IsTerminatingWithVal S 3 5 156 5) := by
  intro S; rw [show S = fun n : ℕ ↦ (3 / 2 : ℚ) * linearSeq 1 6 n by
    ext n; dsimp only [S]; rw [linearSeq_apply]; push_cast; ring]
  have hmem : ‖(-((6 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[3])‖ ≤ 1 :=
    (norm_neg_div_le_one_iff_not_dvd (p := 3) (a := 1) (b := 6) (by decide) (by decide)).mpr
      (by decide)
  have ⟨hd, ha, _⟩ := example_4_2_digits; simp only [List.cons.injEq, and_true] at hd ha
  have hc_ne : (3 / 2 : ℚ) ≠ 0 := by norm_num
  have hnt_eq := (treeNodes_eq_of_const_mul (S := linearSeq 1 6) (p := 3) hc_ne).2.2.2.2
  have lvl := fun {k u d} (j₁ j₂ : ℕ) hu hd' hj₁ hj₂ h1 h2 h12 ↦ by
    have h := linear_level_p3 (a := 1) (b := 6) (by decide) (by decide) hmem hc_ne
      (k := k) (u := u) (d := d) (j₁ := j₁) (j₂ := j₂) hu hd' hj₁ hj₂ h1 h2 h12
    simp only [padicValRat_three_half_three] at h; exact h
  have hl1 := lvl 1 2 ha.1 hd.1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl2 := lvl 0 2 ha.2.1 hd.2.1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl3 := lvl 0 1 ha.2.2.1 hd.2.2.1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl4 := lvl 0 1 ha.2.2.2.1 hd.2.2.2.1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl5 := lvl 0 1 ha.2.2.2.2 hd.2.2.2.2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at hl1 hl2 hl3 hl4 hl5
  exact ⟨by rw [← hnt_eq 0, nonTerminatingTreeNodes_linearSeq (by decide) (by decide) hmem 0, ha.1],
    hl1, hl2, hl3, hl4, hl5⟩

private lemma terminatingTreeNodes_p2_eq (S : ℕ → ℚ) {k : ℕ} {s t : Set ℕ}
    (hnt : nonTerminatingTreeNodes S 2 k = s)
    (ht : ∀ w ∈ t, w ∈ treeNodes S 2 (k + 1) ∧ IsTerminatingNode S 2 (k + 1) w)
    (hnt' : ∀ c ∈ s, ∀ j < 2, c + j * 2 ^ k ∈ t ∨
      IsNonTerminatingNode S 2 (k + 1) (c + j * 2 ^ k)) :
    terminatingTreeNodes S 2 (k + 1) = t := by
  ext w; rw [mem_terminatingTreeNodes_iff, treeNodes_succ, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨c, hct, hcnt, j, hj, hw⟩, hwt⟩ ↦ ?_, fun hw ↦ ht w hw⟩
  subst hw; exact (hnt' c (hnt ▸ ⟨hct, hcnt⟩) j hj).resolve_right
    (fun h ↦ (isNonTerminatingNode_iff_not_isTerminatingNode.mp h) hwt)

private lemma quadProd_p2_lt {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hgcd₁ : Int.gcd a₁ b₁ = 1) (hgcd₂ : Int.gcd a₂ b₂ = 1)
    (h₁ : ‖(-(b₁ : ℚ) / (a₁ : ℚ) : ℚ_[2])‖ ≤ 1) (h₂ : ‖(-(b₂ : ℚ) / (a₂ : ℚ) : ℚ_[2])‖ ≤ 1)
    (hne : -(b₁ : ℚ) / (a₁ : ℚ) ≠ -(b₂ : ℚ) / (a₂ : ℚ)) {k u d : ℕ}
    (hk : k < (linearRootPadicInt 2 a₁ b₁ h₁ - linearRootPadicInt 2 a₂ b₂ h₂).valuation)
    (hu : (linearRootPadicInt 2 a₁ b₁ h₁).appr k = u)
    (hd : (linearRootPadicInt 2 a₁ b₁ h₁).digit k = d) :
    let S := quadProdSeq a₁ b₁ a₂ b₂
    nonTerminatingTreeNodes S 2 k = {u} ∧
      terminatingTreeNodes S 2 (k + 1) = {u + (1 - d) * 2 ^ k} ∧
      IsTerminatingWithVal S 2 (k + 1) (u + (1 - d) * 2 ^ k) (2 * (k : ℤ)) := by
  intro S; have hq := (quadProd_tree_of_distinct_padicInt_roots (p := 2) ha₁ ha₂ hgcd₁ hgcd₂
    h₁ h₂ hne).2.1 k hk
  have hd2 : d < 2 := hd ▸ (linearRootPadicInt 2 a₁ b₁ h₁).digit_lt k
  have nt : nonTerminatingTreeNodes S 2 k = {u} := hu ▸ hq.1
  have hs := hq.2 u (by rw [nt]; rfl)
  have htv := hs.2.1 (1 - d) (by omega) (by rw [hd]; omega)
  refine ⟨nt, terminatingTreeNodes_p2_eq S nt (fun w hw ↦ by
      rw [Set.mem_singleton_iff] at hw; subst hw; exact ⟨htv.1.1, htv.2.isTerminatingNode⟩)
    (fun c hc j hj ↦ by
      rw [Set.mem_singleton_iff] at hc; subst c
      rcases (by omega : j = d ∨ j = 1 - d) with rfl | rfl
      exacts [Or.inr (by simpa [hu, hd] using hs.2.2.1.1.2), Or.inl rfl]), htv.2⟩

private lemma quadProd_p2_eq {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hgcd₁ : Int.gcd a₁ b₁ = 1) (hgcd₂ : Int.gcd a₂ b₂ = 1)
    (h₁ : ‖(-(b₁ : ℚ) / (a₁ : ℚ) : ℚ_[2])‖ ≤ 1) (h₂ : ‖(-(b₂ : ℚ) / (a₂ : ℚ) : ℚ_[2])‖ ≤ 1)
    (hne : -(b₁ : ℚ) / (a₁ : ℚ) ≠ -(b₂ : ℚ) / (a₂ : ℚ)) {r u : ℕ}
    (hr : (linearRootPadicInt 2 a₁ b₁ h₁ - linearRootPadicInt 2 a₂ b₂ h₂).valuation = r)
    (hu : (linearRootPadicInt 2 a₁ b₁ h₁).appr r = u) :
    let S := quadProdSeq a₁ b₁ a₂ b₂
    nonTerminatingTreeNodes S 2 r = {u} ∧ terminatingTreeNodes S 2 (r + 1) = ∅ := by
  intro S; have hq0 := quadProd_tree_of_distinct_padicInt_roots (p := 2) ha₁ ha₂ hgcd₁ hgcd₂
    h₁ h₂ hne
  have hq := hq0.2.2.1; rw [hr] at hq
  have nt : nonTerminatingTreeNodes S 2 r = {u} := hu ▸ hq.1
  refine ⟨nt, terminatingTreeNodes_p2_eq S nt (fun _ h ↦ h.elim) (fun c hc j hj ↦ by
    rw [Set.mem_singleton_iff] at hc; subst c; right; have hs := hq.2 u (by rw [nt]; rfl)
    have h1 := (linearRootPadicInt 2 a₁ b₁ h₁).digit_lt r
    have h2 := (linearRootPadicInt 2 a₂ b₂ h₂).digit_lt r
    have hne12 := hq0.1.2.2.1; rw [hr] at hne12
    rcases (by omega : j = (linearRootPadicInt 2 a₁ b₁ h₁).digit r ∨
        j = (linearRootPadicInt 2 a₂ b₂ h₂).digit r) with rfl | rfl
    exacts [by simpa [hu, hr] using hs.2.2.1.1.2, by simpa [hu, hr] using hs.2.2.2.1.1.2])⟩

private lemma quadProd_p2_ge {a₁ b₁ a₂ b₂ : ℤ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hgcd₁ : Int.gcd a₁ b₁ = 1) (hgcd₂ : Int.gcd a₂ b₂ = 1)
    (h₁ : ‖(-(b₁ : ℚ) / (a₁ : ℚ) : ℚ_[2])‖ ≤ 1) (h₂ : ‖(-(b₂ : ℚ) / (a₂ : ℚ) : ℚ_[2])‖ ≤ 1)
    (hne : -(b₁ : ℚ) / (a₁ : ℚ) ≠ -(b₂ : ℚ) / (a₂ : ℚ)) {r k u₁ u₂ d₁ d₂ : ℕ}
    (hr : (linearRootPadicInt 2 a₁ b₁ h₁ - linearRootPadicInt 2 a₂ b₂ h₂).valuation = r)
    (hk : r + 1 ≤ k) (hu₁ : (linearRootPadicInt 2 a₁ b₁ h₁).appr k = u₁)
    (hu₂ : (linearRootPadicInt 2 a₂ b₂ h₂).appr k = u₂)
    (hd₁ : (linearRootPadicInt 2 a₁ b₁ h₁).digit k = d₁)
    (hd₂ : (linearRootPadicInt 2 a₂ b₂ h₂).digit k = d₂) :
    let S := quadProdSeq a₁ b₁ a₂ b₂
    nonTerminatingTreeNodes S 2 k = {u₁, u₂} ∧
      terminatingTreeNodes S 2 (k + 1) = {u₁ + (1 - d₁) * 2 ^ k, u₂ + (1 - d₂) * 2 ^ k} ∧
      IsTerminatingWithVal S 2 (k + 1) (u₁ + (1 - d₁) * 2 ^ k) ((k : ℤ) + (r : ℤ)) ∧
      IsTerminatingWithVal S 2 (k + 1) (u₂ + (1 - d₂) * 2 ^ k) ((k : ℤ) + (r : ℤ)) := by
  intro S; have hq := (quadProd_tree_of_distinct_padicInt_roots (p := 2) ha₁ ha₂ hgcd₁ hgcd₂
    h₁ h₂ hne).2.2.2.1 k (hr ▸ hk); rw [hr] at hq
  have hd1l : d₁ < 2 := hd₁ ▸ (linearRootPadicInt 2 a₁ b₁ h₁).digit_lt k
  have hd2l : d₂ < 2 := hd₂ ▸ (linearRootPadicInt 2 a₂ b₂ h₂).digit_lt k
  have nt : nonTerminatingTreeNodes S 2 k = {u₁, u₂} := by rw [← hu₁, ← hu₂]; exact hq.1
  have s1 := (hq.2.2 u₁ (by rw [nt]; exact Or.inl rfl)).1 hu₁.symm
  have s2 := (hq.2.2 u₂ (by rw [nt]; exact Or.inr rfl)).2 hu₂.symm
  have t1 := s1.1 (1 - d₁) (by omega) (by rw [hd₁]; omega)
  have t2 := s2.1 (1 - d₂) (by omega) (by rw [hd₂]; omega)
  refine ⟨nt, terminatingTreeNodes_p2_eq S nt (fun w hw ↦ by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl
      exacts [⟨t1.1.1, t1.2.isTerminatingNode⟩, ⟨t2.1.1, t2.2.isTerminatingNode⟩])
    (fun c hc j hj ↦ by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hc; rcases hc with rfl | rfl
      · rcases (by omega : j = d₁ ∨ j = 1 - d₁) with rfl | rfl
        exacts [Or.inr (by simpa [hu₁, hd₁] using s1.2.1.1.2), Or.inl (Or.inl rfl)]
      · rcases (by omega : j = d₂ ∨ j = 1 - d₂) with rfl | rfl
        exacts [Or.inr (by simpa [hu₂, hd₂] using s2.2.1.1.2), Or.inl (Or.inr rfl)]), t1.2, t2.2⟩

private lemma linearRoot_digits4 {p : ℕ} [Fact p.Prime] (α : ℤ_[p]) (a₁ a₂ a₃ a₄ : ℕ)
    (h4 : α.appr 4 = a₄) (h1 : a₄ % p ^ 1 = a₁) (h2 : a₄ % p ^ 2 = a₂)
    (h3 : a₄ % p ^ 3 = a₃) :
    [α.digit 0, α.digit 1, α.digit 2, α.digit 3] =
      [a₁, (a₂ - a₁) / p ^ 1, (a₃ - a₂) / p ^ 2, (a₄ - a₃) / p ^ 3] ∧
      [α.appr 0, α.appr 1, α.appr 2, α.appr 3, α.appr 4] = [0, a₁, a₂, a₃, a₄] := by
  have ha0 : α.appr 0 = 0 := by simp
  have ha1 : α.appr 1 = a₁ := (α.appr_mod_pow (by decide : 1 ≤ 4)).symm.trans (by rw [h4]; exact h1)
  have ha2 : α.appr 2 = a₂ := (α.appr_mod_pow (by decide : 2 ≤ 4)).symm.trans (by rw [h4]; exact h2)
  have ha3 : α.appr 3 = a₃ := (α.appr_mod_pow (by decide : 3 ≤ 4)).symm.trans (by rw [h4]; exact h3)
  simp [PadicInt.digit_def, ha0, ha1, ha2, ha3, h4]

/-- $5$-adic digit data for $f(n) = (5n - 4)(n + 23) = 5n^2 + 111n - 92$: $4/5 \notin \mathbb{Z}_5$
and $-23 \in \mathbb{Z}_5$ has initial digits $[2, 0, 4, 4]$. -/
theorem example_4_4_digits :
    let inst5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    ¬ ‖(-((-4 : ℤ) : ℚ) / ((5 : ℤ) : ℚ) : ℚ_[5])‖ ≤ 1 ∧
      ∃ hmem : ‖(-((23 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[5])‖ ≤ 1,
        let α := linearRootPadicInt 5 1 23 hmem
        [α.digit 0, α.digit 1, α.digit 2, α.digit 3] = [2, 0, 4, 4] ∧
          [α.appr 0, α.appr 1, α.appr 2, α.appr 3, α.appr 4] = [0, 2, 2, 102, 602] := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmem : ‖(-((23 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[5])‖ ≤ 1 :=
    (norm_neg_div_le_one_iff_not_dvd (p := 5) (a := 1) (b := 23) (by decide) (by decide)).mpr
      (by decide)
  refine ⟨by rw [norm_neg_div_le_one_iff_not_dvd (by decide) (by decide)]; decide, hmem, ?_⟩
  have h := linearRoot_digits4 (linearRootPadicInt 5 1 23 hmem) 2 2 102 602
    (linearRoot_appr_eq_of_dvd (by decide) (by decide) hmem (by decide) (by decide))
    (by decide) (by decide) (by decide)
  norm_num only at h; exact h

/-- Concrete $5$-adic valuation tree of $f(n) = (5n - 4)(n + 23) = 5n^2 + 111n - 92$ at levels
$0$ through $4$. -/
theorem example_4_4_tree :
    let S := quadProdSeq 5 (-4) 1 23
    (∀ n : ℕ, S n = 5 * (n : ℚ) ^ 2 + 111 * (n : ℚ) - 92) ∧
    nonTerminatingTreeNodes S 5 0 = {0} ∧
    (terminatingTreeNodes S 5 1 = {0, 1, 3, 4} ∧ nonTerminatingTreeNodes S 5 1 = {2} ∧
      ∀ t ∈ terminatingTreeNodes S 5 1, IsTerminatingWithVal S 5 1 t 0) ∧
    (terminatingTreeNodes S 5 2 = {7, 12, 17, 22} ∧ nonTerminatingTreeNodes S 5 2 = {2} ∧
      ∀ t ∈ terminatingTreeNodes S 5 2, IsTerminatingWithVal S 5 2 t 1) ∧
    (terminatingTreeNodes S 5 3 = {2, 27, 52, 77} ∧ nonTerminatingTreeNodes S 5 3 = {102} ∧
      ∀ t ∈ terminatingTreeNodes S 5 3, IsTerminatingWithVal S 5 3 t 2) ∧
    (terminatingTreeNodes S 5 4 = {102, 227, 352, 477} ∧ nonTerminatingTreeNodes S 5 4 = {602} ∧
      ∀ t ∈ terminatingTreeNodes S 5 4, IsTerminatingWithVal S 5 4 t 3) := by
  intro S; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hnot, hmem, hd, ha⟩ := example_4_4_digits
  simp only [List.cons.injEq, and_true] at hd ha
  have hcomm : S = quadProdSeq 1 23 5 (-4) := quadProdSeq_comm 5 (-4) 1 23
  obtain ⟨_, _, _, hterm, hnt, htv, _⟩ := quadProd_tree_of_second_notMem_padicInt
    (p := 5) (a₁ := 1) (b₁ := 23) (by decide) (by decide) hnot
  rw [← hcomm] at hterm hnt htv; let α := linearRootPadicInt 5 1 23 hmem
  have lvl : ∀ {k u d : ℕ} (j0 j1 j2 j3 : ℕ) (ts : Set ℕ), α.appr k = u → α.digit k = d →
      ts = {u + j0 * 5 ^ k, u + j1 * 5 ^ k, u + j2 * 5 ^ k, u + j3 * 5 ^ k} →
      j0 < 5 → j1 < 5 → j2 < 5 → j3 < 5 → j0 ≠ d → j1 ≠ d → j2 ≠ d → j3 ≠ d →
      (∀ j < 5, j ≠ d → j = j0 ∨ j = j1 ∨ j = j2 ∨ j = j3) →
      terminatingTreeNodes S 5 (k + 1) = ts ∧
        nonTerminatingTreeNodes S 5 (k + 1) = {u + d * 5 ^ k} ∧
        ∀ t ∈ terminatingTreeNodes S 5 (k + 1), IsTerminatingWithVal S 5 (k + 1) t (k : ℤ) :=
    fun {k u d} j0 j1 j2 j3 ts hu hd' hts h0 h1 h2 h3 n0 n1 n2 n3 hall ↦ by
      have ht_eq : terminatingTreeNodes S 5 (k + 1) = ts := by
        ext t
        rw [← hterm (k + 1), terminatingTreeNodes_linearSeq_succ (by decide) (by decide) hmem k,
          Set.mem_ofPred_eq, hts]; simp only [α, hu, hd', Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨j, hj, hjne, ht⟩ ↦ by
            subst ht; rcases hall j hj hjne with rfl | rfl | rfl | rfl <;> simp,
          fun ht ↦ by rcases ht with rfl | rfl | rfl | rfl; exacts
            [⟨j0, h0, n0, rfl⟩, ⟨j1, h1, n1, rfl⟩, ⟨j2, h2, n2, rfl⟩, ⟨j3, h3, n3, rfl⟩]⟩
      refine ⟨ht_eq, by rw [← hnt (k + 1), nonTerminatingTreeNodes_linearSeq (by decide) (by decide)
          hmem (k + 1), PadicInt.appr_succ_eq_add_digit_mul_pow α k, hu, hd'], fun t ht ↦ ?_⟩
      rw [← hterm (k + 1), terminatingTreeNodes_linearSeq_succ (by decide) (by decide) hmem k] at ht
      rcases ht with ⟨j, hj, hjne, rfl⟩
      exact (htv _ _ _).mp (linearSeq_child_terminating (by decide) (by decide) hmem k j hj hjne)
  have h1 := lvl 0 1 3 4 {0, 1, 3, 4} ha.1 hd.1 (by norm_num)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun j hj hjne ↦ by omega)
  have h2 := lvl 1 2 3 4 {7, 12, 17, 22} ha.2.1 hd.2.1 (by norm_num)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun j hj hjne ↦ by omega)
  have h3 := lvl 0 1 2 3 {2, 27, 52, 77} ha.2.2.1 hd.2.2.1 (by norm_num)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun j hj hjne ↦ by omega)
  have h4 := lvl 0 1 2 3 {102, 227, 352, 477} ha.2.2.2.1 hd.2.2.2 (by norm_num) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun j hj hjne ↦ by omega)
  norm_num only at h1 h2 h3 h4
  exact ⟨fun n ↦ by dsimp only [S]; rw [quadProdSeq_apply, linearSeq_apply, linearSeq_apply]
                    push_cast; ring,
    by rw [← hnt 0, nonTerminatingTreeNodes_linearSeq (by decide) (by decide) hmem 0, ha.1],
    h1, h2, h3, h4⟩

/-- $2$-adic digit expansions and valuation $r = 1$ for
$f(n) = (n - 16)(5n - 2) = 5n^2 - 82n + 32$. -/
theorem example_4_5_digits :
    let h₁ : ‖(-((-16 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[2])‖ ≤ 1 :=
      (norm_neg_div_le_one_iff_not_dvd (p := 2) (a := 1) (b := -16) (by decide) (by decide)).mpr
        (by decide)
    let h₂ : ‖(-((-2 : ℤ) : ℚ) / ((5 : ℤ) : ℚ) : ℚ_[2])‖ ≤ 1 :=
      (norm_neg_div_le_one_iff_not_dvd (p := 2) (a := 5) (b := -2) (by decide) (by decide)).mpr
        (by decide)
    let α₁ := linearRootPadicInt 2 1 (-16) h₁; let α₂ := linearRootPadicInt 2 5 (-2) h₂
    [α₁.digit 0, α₁.digit 1, α₁.digit 2, α₁.digit 3] = [0, 0, 0, 0] ∧
      [α₁.appr 0, α₁.appr 1, α₁.appr 2, α₁.appr 3, α₁.appr 4] = [0, 0, 0, 0, 0] ∧
      [α₂.digit 0, α₂.digit 1, α₂.digit 2, α₂.digit 3] = [0, 1, 0, 1] ∧
      [α₂.appr 0, α₂.appr 1, α₂.appr 2, α₂.appr 3, α₂.appr 4] = [0, 0, 2, 2, 10] ∧
      (α₁ - α₂).valuation = 1 := by
  intro h₁ h₂ α₁ α₂
  have h1 := linearRoot_digits4 α₁ 0 0 0 0
    (linearRoot_appr_eq_of_dvd (by decide) (by decide) h₁ (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h2 := linearRoot_digits4 α₂ 0 2 2 10
    (linearRoot_appr_eq_of_dvd (by decide) (by decide) h₂ (by decide) (by decide))
    (by decide) (by decide) (by decide)
  norm_num only at h1 h2
  have hq := quadProd_tree_of_distinct_padicInt_roots (p := 2) (a₁ := 1) (b₁ := -16) (a₂ := 5)
    (b₂ := -2) (by decide) (by decide) (by decide) (by decide) h₁ h₂ (by norm_num)
  have hr1 : (α₁ - α₂).valuation = 1 := (hq.1.2.2.2 1 ⟨by
    have a1 := h1.2; have a2 := h2.2; simp only [List.cons.injEq, and_true] at a1 a2
    rw [a1.2.1, a2.2.1], by
    have a1 := h1.2; have a2 := h2.2; simp only [List.cons.injEq, and_true] at a1 a2
    rw [a1.2.2.1, a2.2.2.1]; decide⟩).symm
  exact ⟨h1.1, h1.2, h2.1, h2.2, hr1⟩

/-- Concrete $2$-adic valuation tree of $f(n) = (n - 16)(5n - 2) = 5n^2 - 82n + 32$ at levels
$0$ through $4$. -/
theorem example_4_5_tree :
    let S := quadProdSeq 1 (-16) 5 (-2)
    (∀ n : ℕ, S n = 5 * (n : ℚ) ^ 2 - 82 * (n : ℚ) + 32) ∧
    nonTerminatingTreeNodes S 2 0 = {0} ∧
    (terminatingTreeNodes S 2 1 = {1} ∧ nonTerminatingTreeNodes S 2 1 = {0} ∧
      IsTerminatingWithVal S 2 1 1 0) ∧
    (terminatingTreeNodes S 2 2 = ∅ ∧ nonTerminatingTreeNodes S 2 2 = {0, 2}) ∧
    (terminatingTreeNodes S 2 3 = {4, 6} ∧ nonTerminatingTreeNodes S 2 3 = {0, 2} ∧
      IsTerminatingWithVal S 2 3 4 3 ∧ IsTerminatingWithVal S 2 3 6 3) ∧
    (terminatingTreeNodes S 2 4 = {8, 2} ∧ nonTerminatingTreeNodes S 2 4 = {0, 10} ∧
      IsTerminatingWithVal S 2 4 8 4 ∧ IsTerminatingWithVal S 2 4 2 4) := by
  intro S
  have h₁ : ‖(-((-16 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[2])‖ ≤ 1 :=
    (norm_neg_div_le_one_iff_not_dvd (p := 2) (a := 1) (b := -16) (by decide) (by decide)).mpr
      (by decide)
  have h₂ : ‖(-((-2 : ℤ) : ℚ) / ((5 : ℤ) : ℚ) : ℚ_[2])‖ ≤ 1 :=
    (norm_neg_div_le_one_iff_not_dvd (p := 2) (a := 5) (b := -2) (by decide) (by decide)).mpr
      (by decide)
  obtain ⟨hd1, ha1, hd2, ha2, hr1⟩ := example_4_5_digits
  simp only [List.cons.injEq, and_true] at hd1 ha1 hd2 ha2
  have hl0 := quadProd_p2_lt (a₁ := 1) (b₁ := -16) (a₂ := 5) (b₂ := -2) (by decide) (by decide)
    (by decide) (by decide) h₁ h₂ (by norm_num) (by omega) ha1.1 hd1.1
  have hl1 := quadProd_p2_eq (a₁ := 1) (b₁ := -16) (a₂ := 5) (b₂ := -2) (by decide) (by decide)
    (by decide) (by decide) h₁ h₂ (by norm_num) hr1 ha1.2.1
  have hl2 := quadProd_p2_ge (a₁ := 1) (b₁ := -16) (a₂ := 5) (b₂ := -2) (by decide) (by decide)
    (by decide) (by decide) h₁ h₂ (by norm_num) hr1 (by omega) ha1.2.2.1 ha2.2.2.1
    hd1.2.2.1 hd2.2.2.1
  have hl3 := quadProd_p2_ge (a₁ := 1) (b₁ := -16) (a₂ := 5) (b₂ := -2) (by decide) (by decide)
    (by decide) (by decide) h₁ h₂ (by norm_num) hr1 (by omega) ha1.2.2.2.1 ha2.2.2.2.1
    hd1.2.2.2 hd2.2.2.2
  have hl4 := ((quadProd_tree_of_distinct_padicInt_roots (p := 2) (a₁ := 1) (b₁ := -16)
    (a₂ := 5) (b₂ := -2) (by decide) (by decide) (by decide) (by decide) h₁ h₂
    (by norm_num)).2.2.2.1 4 (by omega)).1
  rw [ha1.2.2.2.2, ha2.2.2.2.2] at hl4; norm_num only at hl0 hl1 hl2 hl3
  exact ⟨fun n ↦ by dsimp only [S]; rw [quadProdSeq_apply, linearSeq_apply, linearSeq_apply]
                    push_cast; ring,
    hl0.1, ⟨hl0.2.1, hl1.1, hl0.2.2⟩, ⟨hl1.2, hl2.1⟩,
    ⟨hl2.2.1, hl3.1, hl2.2.2.1, hl2.2.2.2⟩, ⟨hl3.2.1, hl4, hl3.2.2.1, hl3.2.2.2⟩⟩

/-- $2$-adic digit expansions, valuation $r = 2$, and scaling valuation $\nu_2(3/2) = -1$ for
$f(n) = \frac{3}{2}(n - 9)(3n + 1) = \frac{9}{2}n^2 - 39n - \frac{27}{2}$. -/
theorem example_4_6_digits :
    let h₁ : ‖(-((-9 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[2])‖ ≤ 1 :=
      (norm_neg_div_le_one_iff_not_dvd (p := 2) (a := 1) (b := -9) (by decide) (by decide)).mpr
        (by decide)
    let h₂ : ‖(-((1 : ℤ) : ℚ) / ((3 : ℤ) : ℚ) : ℚ_[2])‖ ≤ 1 :=
      (norm_neg_div_le_one_iff_not_dvd (p := 2) (a := 3) (b := 1) (by decide) (by decide)).mpr
        (by decide)
    let α₁ := linearRootPadicInt 2 1 (-9) h₁; let α₂ := linearRootPadicInt 2 3 1 h₂
    [α₁.digit 0, α₁.digit 1, α₁.digit 2, α₁.digit 3] = [1, 0, 0, 1] ∧
      [α₁.appr 0, α₁.appr 1, α₁.appr 2, α₁.appr 3, α₁.appr 4] = [0, 1, 1, 1, 9] ∧
      [α₂.digit 0, α₂.digit 1, α₂.digit 2, α₂.digit 3] = [1, 0, 1, 0] ∧
      [α₂.appr 0, α₂.appr 1, α₂.appr 2, α₂.appr 3, α₂.appr 4] = [0, 1, 1, 5, 5] ∧
      (α₁ - α₂).valuation = 2 ∧ padicValRat 2 (3 / 2 : ℚ) = -1 := by
  intro h₁ h₂ α₁ α₂
  have h1 := linearRoot_digits4 α₁ 1 1 1 9
    (linearRoot_appr_eq_of_dvd (by decide) (by decide) h₁ (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h2 := linearRoot_digits4 α₂ 1 1 5 5
    (linearRoot_appr_eq_of_dvd (by decide) (by decide) h₂ (by decide) (by decide))
    (by decide) (by decide) (by decide)
  norm_num only at h1 h2
  have hq := quadProd_tree_of_distinct_padicInt_roots (p := 2) (a₁ := 1) (b₁ := -9) (a₂ := 3)
    (b₂ := 1) (by decide) (by decide) (by decide) (by decide) h₁ h₂ (by norm_num)
  have hr2 : (α₁ - α₂).valuation = 2 := (hq.1.2.2.2 2 ⟨by
    have a1 := h1.2; have a2 := h2.2; simp only [List.cons.injEq, and_true] at a1 a2
    rw [a1.2.2.1, a2.2.2.1], by
    have a1 := h1.2; have a2 := h2.2; simp only [List.cons.injEq, and_true] at a1 a2
    rw [a1.2.2.2.1, a2.2.2.2.1]; decide⟩).symm
  have hv32 : padicValRat 2 (3 / 2 : ℚ) = -1 := by
    rw [show (3 / 2 : ℚ) = ((3 : ℤ) : ℚ) / ((2 : ℤ) : ℚ) by norm_num,
      padicValRat.div (by norm_num) (by norm_num), padicValRat.of_int, padicValRat.of_int]
    have h2' : padicValInt 2 2 = 1 := by
      have := (ratExtVal_intCast_eq_iff_dvd (p := 2) 2 1).mpr ⟨by decide, by decide⟩
      rw [ratExtVal_intCast_of_ne_zero 2 (by decide),
        show ((1 : ℕ) : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) from rfl, WithTop.coe_inj] at this
      exact_mod_cast this
    rw [padicValInt.eq_zero_of_not_dvd (by decide), h2']; norm_num
  exact ⟨h1.1, h1.2, h2.1, h2.2, hr2, hv32⟩

/-- Concrete $2$-adic valuation tree of $f(n) = \frac{3}{2}(n - 9)(3n + 1) = \frac{9}{2}n^2 - 39n
- \frac{27}{2}$ at levels $0$ through $4$. -/
theorem example_4_6_tree :
    let S := fun n : ℕ ↦ (9 / 2 : ℚ) * (n : ℚ) ^ 2 - 39 * (n : ℚ) - 27 / 2
    nonTerminatingTreeNodes S 2 0 = {0} ∧
    (terminatingTreeNodes S 2 1 = {0} ∧ nonTerminatingTreeNodes S 2 1 = {1} ∧
      IsTerminatingWithVal S 2 1 0 (-1)) ∧
    (terminatingTreeNodes S 2 2 = {3} ∧ nonTerminatingTreeNodes S 2 2 = {1} ∧
      IsTerminatingWithVal S 2 2 3 1) ∧
    (terminatingTreeNodes S 2 3 = ∅ ∧ nonTerminatingTreeNodes S 2 3 = {1, 5}) ∧
    (terminatingTreeNodes S 2 4 = {1, 13} ∧ nonTerminatingTreeNodes S 2 4 = {9, 5} ∧
      IsTerminatingWithVal S 2 4 1 4 ∧ IsTerminatingWithVal S 2 4 13 4) := by
  intro S
  rw [show S = fun n : ℕ ↦ (3 / 2 : ℚ) * quadProdSeq 1 (-9) 3 1 n by
    ext n; dsimp only [S]; rw [quadProdSeq_apply, linearSeq_apply, linearSeq_apply]
    push_cast; ring]
  have h₁ : ‖(-((-9 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) : ℚ_[2])‖ ≤ 1 :=
    (norm_neg_div_le_one_iff_not_dvd (p := 2) (a := 1) (b := -9) (by decide) (by decide)).mpr
      (by decide)
  have h₂ : ‖(-((1 : ℤ) : ℚ) / ((3 : ℤ) : ℚ) : ℚ_[2])‖ ≤ 1 :=
    (norm_neg_div_le_one_iff_not_dvd (p := 2) (a := 3) (b := 1) (by decide) (by decide)).mpr
      (by decide)
  obtain ⟨hd1, ha1, hd2, ha2, hr2, hv32⟩ := example_4_6_digits
  simp only [List.cons.injEq, and_true] at hd1 ha1 hd2 ha2
  have hc_ne : (3 / 2 : ℚ) ≠ 0 := by norm_num
  obtain ⟨_, _, _, hterm, hnt, htv, _, _⟩ :=
    const_mul_quadProd_tree (p := 2) (a₁ := 1) (b₁ := -9) (a₂ := 3) (b₂ := 1) hc_ne
  have hl0 := quadProd_p2_lt (a₁ := 1) (b₁ := -9) (a₂ := 3) (b₂ := 1) (by decide) (by decide)
    (by decide) (by decide) h₁ h₂ (by norm_num) (by omega) ha1.1 hd1.1
  have hl1 := quadProd_p2_lt (a₁ := 1) (b₁ := -9) (a₂ := 3) (b₂ := 1) (by decide) (by decide)
    (by decide) (by decide) h₁ h₂ (by norm_num) (by omega) ha1.2.1 hd1.2.1
  have hl2 := quadProd_p2_eq (a₁ := 1) (b₁ := -9) (a₂ := 3) (b₂ := 1) (by decide) (by decide)
    (by decide) (by decide) h₁ h₂ (by norm_num) hr2 ha1.2.2.1
  have hl3 := quadProd_p2_ge (a₁ := 1) (b₁ := -9) (a₂ := 3) (b₂ := 1) (by decide) (by decide)
    (by decide) (by decide) h₁ h₂ (by norm_num) hr2 (by omega) ha1.2.2.2.1 ha2.2.2.2.1
    hd1.2.2.2 hd2.2.2.2
  have hl4 := ((quadProd_tree_of_distinct_padicInt_roots (p := 2) (a₁ := 1) (b₁ := -9)
    (a₂ := 3) (b₂ := 1) (by decide) (by decide) (by decide) (by decide) h₁ h₂
    (by norm_num)).2.2.2.1 4 (by omega)).1
  rw [ha1.2.2.2.2, ha2.2.2.2.2] at hl4
  simp only [← hterm, ← hnt] at hl0 hl1 hl2 hl3 hl4
  have hv0 := (htv 1 0 0).mpr (by simpa using hl0.2.2)
  have hv3 := (htv 2 3 2).mpr (by simpa using hl1.2.2)
  have hv1 := (htv 4 1 5).mpr (by simpa using hl3.2.2.1)
  have hv13 := (htv 4 13 5).mpr (by simpa using hl3.2.2.2)
  rw [hv32] at hv0 hv3 hv1 hv13; norm_num only at hl0 hl1 hl2 hl3 hv0 hv3 hv1 hv13
  exact ⟨hl0.1, ⟨hl0.2.1, hl1.1, hv0⟩, ⟨hl1.2.1, hl2.1, hv3⟩, ⟨hl2.2, hl3.1⟩,
    ⟨hl3.2.1, hl4, hv1, hv13⟩⟩

end Section4Examples

end Papers.arxiv_2308_11718
