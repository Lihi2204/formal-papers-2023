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

public import Papers.arxiv_2308_04676.ChenLength

/-!
# Even-$q$ Generalized Boolean Function Golay Complementary Sets (`arXiv:2308.04676v1`, Lemma 3.1)

This module proves the Golay complementary set property for Chen's flexible-length even-$q$
generalized Boolean function construction in Section 3 of Hongyang Xiao and Xiwang Cao, *"New
Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based on
Extended Boolean Functions"* (`arXiv:2308.04676v1`).

## Main declarations

* `Papers.arxiv_2308_04676.chen_even_q_gcs`: Chen's family `chenGCS` is a $q$-ary Golay
  complementary set of order $2^{k+1}$ and length
  $L = 2^{m-1} + \sum_{\alpha=1}^{k-1} a_\alpha 2^{\pi(m-k+\alpha)-1} + 2^v$ whenever $q$ is a
  nonzero even integer and $\pi$ satisfies the permutation hypotheses.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Section 3):
  - Lemma 3.1 (`\label{2}`, lines 158–176): `chen_even_q_gcs`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

section EvenQGBF

private def chenMemberEval (q m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (c₂ : Fin k → Fin (m - k) → ZMod q) (c₁ : Fin m → ZMod q) (c₀ : ZMod q)
    (n : Fin (2 ^ (k + 1))) (i : ℕ) : ZMod q :=
  chenMemberGBF q m k hm hk π c₂ c₁ c₀ n
    (fun s ↦ bitZMod q (qDigits 2 m i s))

private lemma chen_case2_diff {r m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (c₂ : Fin k → Fin (m - k) → ZMod (2 * r)) (c₁ : Fin m → ZMod (2 * r)) (c₀ : ZMod (2 * r))
    (n : Fin (2 ^ (k + 1))) (i j : ℕ) (s₁ : Fin (m - k)) (hs₁ : 1 ≤ s₁.val)
    (hagree_top : ∀ α : Fin k,
      qDigit 2 i (π ⟨m - k + α.val, by omega⟩).val =
        qDigit 2 j (π ⟨m - k + α.val, by omega⟩).val)
    (hagree_prev : ∀ t : Fin (m - k), t.val < s₁.val →
      qDigit 2 i (π ⟨t.val, by omega⟩).val =
        qDigit 2 j (π ⟨t.val, by omega⟩).val)
    (hne_s₁ : qDigit 2 i (π ⟨s₁.val, by omega⟩).val ≠
      qDigit 2 j (π ⟨s₁.val, by omega⟩).val) :
    let s_star := π ⟨s₁.val - 1, by omega⟩
    let i' := qShiftDigit 2 m i s_star 1
    let j' := qShiftDigit 2 m j s_star 1
    (chenMemberEval (2 * r) m k hm hk π c₂ c₁ c₀ n i' -
     chenMemberEval (2 * r) m k hm hk π c₂ c₁ c₀ n j') =
    (chenMemberEval (2 * r) m k hm hk π c₂ c₁ c₀ n i -
     chenMemberEval (2 * r) m k hm hk π c₂ c₁ c₀ n j) +
      (r : ZMod (2 * r)) := by
  intro s_star i' j'
  have hhalf : ((2 * r) / 2 : ℕ) = r := by omega
  let xi : Fin m → ZMod 2 := qDigits 2 m i
  let xj : Fin m → ZMod 2 := qDigits 2 m j
  let xi' : Fin m → ZMod 2 := qDigits 2 m i'
  let xj' : Fin m → ZMod 2 := qDigits 2 m j'
  have hxi_eq : ∀ t : Fin m, xi t = qDigit 2 i t.val :=
    fun t ↦ by simp only [xi, qDigits_def]
  have hxj_eq : ∀ t : Fin m, xj t = qDigit 2 j t.val :=
    fun t ↦ by simp only [xj, qDigits_def]
  have hxi'_self : xi' s_star = xi s_star + 1 := by
    simp only [xi', xi, qDigits_def]
    exact qDigit_qShiftDigit_self (by decide) s_star 1
  have hxj'_self : xj' s_star = xj s_star + 1 := by
    simp only [xj', xj, qDigits_def]
    exact qDigit_qShiftDigit_self (by decide) s_star 1
  have hxi'_ne : ∀ t : Fin m, t ≠ s_star → xi' t = xi t := fun t ht ↦ by
    simp only [xi', xi, qDigits_def]
    exact qDigit_qShiftDigit_ne (by decide) ht 1
  have hxj'_ne : ∀ t : Fin m, t ≠ s_star → xj' t = xj t := fun t ht ↦ by
    simp only [xj', xj, qDigits_def]
    exact qDigit_qShiftDigit_ne (by decide) ht 1
  have hagree_star : xi s_star = xj s_star := by
    rw [hxi_eq, hxj_eq]
    exact hagree_prev ⟨s₁.val - 1, by omega⟩ (by dsimp; omega)
  have hagree'_star : xi' s_star = xj' s_star := by
    rw [hxi'_self, hxj'_self, hagree_star]
  have hagree'_all : ∀ t : Fin m, xi t = xj t → xi' t = xj' t := by
    intro t ht
    by_cases hts : t = s_star
    · exact hts ▸ hagree'_star
    · rw [hxi'_ne t hts, hxj'_ne t hts, ht]
  have hlin_eq : (∑ t : Fin m, c₁ t * bitZMod (2 * r) (xi' t)) -
      (∑ t : Fin m, c₁ t * bitZMod (2 * r) (xj' t)) =
      (∑ t : Fin m, c₁ t * bitZMod (2 * r) (xi t)) -
      (∑ t : Fin m, c₁ t * bitZMod (2 * r) (xj t)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hts : t = s_star
    · subst hts
      rw [hagree_star, hagree'_star, sub_self, sub_self]
    · rw [hxi'_ne t hts, hxj'_ne t hts]
  have hcross_eq : (∑ α : Fin k, ∑ s : Fin (m - k),
      c₂ α s * bitZMod (2 * r) (xi' (π ⟨m - k + α.val, by omega⟩)) *
        bitZMod (2 * r) (xi' (π ⟨s.val, by omega⟩))) -
      (∑ α : Fin k, ∑ s : Fin (m - k),
      c₂ α s * bitZMod (2 * r) (xj' (π ⟨m - k + α.val, by omega⟩)) *
        bitZMod (2 * r) (xj' (π ⟨s.val, by omega⟩))) =
      (∑ α : Fin k, ∑ s : Fin (m - k),
      c₂ α s * bitZMod (2 * r) (xi (π ⟨m - k + α.val, by omega⟩)) *
        bitZMod (2 * r) (xi (π ⟨s.val, by omega⟩))) -
      (∑ α : Fin k, ∑ s : Fin (m - k),
      c₂ α s * bitZMod (2 * r) (xj (π ⟨m - k + α.val, by omega⟩)) *
        bitZMod (2 * r) (xj (π ⟨s.val, by omega⟩))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs₁_lt : s₁.val < m - k := s₁.isLt
    have htop_ne : π ⟨m - k + α.val, by omega⟩ ≠ s_star := fun heq ↦ by
      have hv := Fin.mk.inj (π.injective heq)
      omega
    have htop1 : xi (π ⟨m - k + α.val, by omega⟩) = xj (π ⟨m - k + α.val, by omega⟩) := by
      rw [hxi_eq, hxj_eq]
      exact hagree_top α
    rw [hxi'_ne _ htop_ne, hxj'_ne _ htop_ne]
    by_cases hs : π ⟨s.val, by omega⟩ = s_star
    · rw [hs, hagree_star, hagree'_star, htop1, sub_self, sub_self]
    · rw [hxi'_ne _ hs, hxj'_ne _ hs]
  have hd1_eq : (∑ α : Fin k,
      bitZMod (2 * r) (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩) *
        bitZMod (2 * r) (xi' (π ⟨m - k + α.val, by omega⟩))) -
      (∑ α : Fin k,
      bitZMod (2 * r) (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩) *
        bitZMod (2 * r) (xj' (π ⟨m - k + α.val, by omega⟩))) =
      (∑ α : Fin k,
      bitZMod (2 * r) (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩) *
        bitZMod (2 * r) (xi (π ⟨m - k + α.val, by omega⟩))) -
      (∑ α : Fin k,
      bitZMod (2 * r) (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩) *
        bitZMod (2 * r) (xj (π ⟨m - k + α.val, by omega⟩))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have h1 : xi (π ⟨m - k + α.val, by omega⟩) = xj (π ⟨m - k + α.val, by omega⟩) := by
      rw [hxi_eq, hxj_eq]
      exact hagree_top α
    rw [h1, hagree'_all _ h1, sub_self, sub_self]
  have hd2_eq : bitZMod (2 * r) (xi' (π ⟨0, hm⟩)) - bitZMod (2 * r) (xj' (π ⟨0, hm⟩)) =
      bitZMod (2 * r) (xi (π ⟨0, hm⟩)) - bitZMod (2 * r) (xj (π ⟨0, hm⟩)) := by
    have h01 : xi (π ⟨0, hm⟩) = xj (π ⟨0, hm⟩) := by
      rw [hxi_eq, hxj_eq]
      exact hagree_prev ⟨0, by omega⟩ (by dsimp; omega)
    rw [h01, hagree'_all _ h01, sub_self, sub_self]
  have hquad_eq : ((r : ZMod (2 * r)) *
      ((∑ s : Fin (m - k - 1),
        bitZMod (2 * r) (xi' (π ⟨s.val, by omega⟩)) *
          bitZMod (2 * r) (xi' (π ⟨s.val + 1, by omega⟩))) -
       (∑ s : Fin (m - k - 1),
        bitZMod (2 * r) (xj' (π ⟨s.val, by omega⟩)) *
          bitZMod (2 * r) (xj' (π ⟨s.val + 1, by omega⟩))))) =
      ((r : ZMod (2 * r)) *
      ((∑ s : Fin (m - k - 1),
        bitZMod (2 * r) (xi (π ⟨s.val, by omega⟩)) *
          bitZMod (2 * r) (xi (π ⟨s.val + 1, by omega⟩))) -
       (∑ s : Fin (m - k - 1),
        bitZMod (2 * r) (xj (π ⟨s.val, by omega⟩)) *
          bitZMod (2 * r) (xj (π ⟨s.val + 1, by omega⟩))))) + (r : ZMod (2 * r)) := by
    have hs₁_lt : s₁.val < m - k := s₁.isLt
    let s₀ : Fin (m - k - 1) := ⟨s₁.val - 1, by omega⟩
    have hs₀_succ : (⟨s₀.val + 1, by omega⟩ : Fin m) = ⟨s₁.val, by omega⟩ := by
      ext; dsimp [s₀]; omega
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hsplit_s : ∀ s : Fin (m - k - 1),
        (bitZMod (2 * r) (xi' (π ⟨s.val, by omega⟩)) *
          bitZMod (2 * r) (xi' (π ⟨s.val + 1, by omega⟩)) -
         bitZMod (2 * r) (xj' (π ⟨s.val, by omega⟩)) *
          bitZMod (2 * r) (xj' (π ⟨s.val + 1, by omega⟩))) =
        (bitZMod (2 * r) (xi (π ⟨s.val, by omega⟩)) *
          bitZMod (2 * r) (xi (π ⟨s.val + 1, by omega⟩)) -
         bitZMod (2 * r) (xj (π ⟨s.val, by omega⟩)) *
          bitZMod (2 * r) (xj (π ⟨s.val + 1, by omega⟩))) +
        (if s = s₀ then
          (bitZMod (2 * r) (xi s_star + 1) - bitZMod (2 * r) (xi s_star)) *
            (bitZMod (2 * r) (xi (π ⟨s₁.val, by omega⟩)) -
             bitZMod (2 * r) (xj (π ⟨s₁.val, by omega⟩)))
        else 0) := by
      intro s
      by_cases hs : s = s₀
      · rcases hs with rfl
        have hp1 : π ⟨s₀.val, by omega⟩ = s_star := rfl
        have hp2 : π ⟨s₀.val + 1, by omega⟩ = π ⟨s₁.val, by omega⟩ := by rw [hs₀_succ]
        have hne_succ : π ⟨s₁.val, by omega⟩ ≠ s_star := fun heq ↦ by
          have hv := Fin.mk.inj (π.injective heq); omega
        rw [hp1, hp2, hxi'_self, hxj'_self, hxi'_ne _ hne_succ, hxj'_ne _ hne_succ,
          hagree_star, ite_eq_left rfl]
        ring
      · rw [ite_eq_right hs, add_zero]
        have hne1 : π ⟨s.val, by omega⟩ ≠ s_star := fun heq ↦
          hs (Fin.ext (by dsimp [s₀]; exact Fin.mk.inj (π.injective heq)))
        rw [hxi'_ne _ hne1, hxj'_ne _ hne1]
        by_cases hne2 : π ⟨s.val + 1, by omega⟩ = s_star
        · have hv := Fin.mk.inj (π.injective hne2)
          have h1 : xi (π ⟨s.val, by omega⟩) = xj (π ⟨s.val, by omega⟩) := by
            rw [hxi_eq, hxj_eq]
            exact hagree_prev ⟨s.val, by omega⟩ (by dsimp; omega)
          rw [hne2, h1, hagree_star, hagree'_star, sub_self, sub_self]
        · rw [hxi'_ne _ hne2, hxj'_ne _ hne2]
    simp_rw [hsplit_s, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_add]
    have hne_s₁_x : xi (π ⟨s₁.val, by omega⟩) ≠ xj (π ⟨s₁.val, by omega⟩) := by
      rw [hxi_eq, hxj_eq]; exact hne_s₁
    rw [half_mul_bit_flip (r := r) (xi s_star) hne_s₁_x]
  simp only [chenMemberEval, chenMemberGBF_apply, chenBaseGBF_apply, hhalf]
  change _ = _
  linear_combination hquad_eq + hcross_eq + hlin_eq +
    (r : ZMod (2 * r)) * hd1_eq +
    (r : ZMod (2 * r)) *
      bitZMod (2 * r) (qDigits 2 (k + 1) n.val ⟨k, by omega⟩) * hd2_eq

/-- For a nonzero even integer $q$, integers $1 \le k \le m$ and $0 \le v \le m - k$, and a
permutation $\pi$ of $\{0, \dots, m - 1\}$ that is strictly increasing on $\{m - k, \dots, m - 1\}$
with $\pi(m - 1) = m - 1$, preserves $\{0, \dots, v - 1\}$ when $v > 0$, and keeps predecessors of
path vertices below top vertices whenever the vertex itself lies below, the generalized Boolean
function family `chenGCS` forms a Golay complementary set of order $2^{k+1}$ and length
$L = 2^{m-1} + \sum_{\alpha=0}^{k-2} a_\alpha 2^{\pi(m - k + \alpha)} + 2^v$. -/
theorem chen_even_q_gcs {q m k v : ℕ} [NeZero q] (hq_even : Even q)
    (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hk : k ≤ m) (hv : v ≤ m - k)
    (π : Equiv.Perm (Fin m))
    (hπ1 : (∀ a b : Fin k, a < b → π ⟨m - k + a.val, by omega⟩ < π ⟨m - k + b.val, by omega⟩) ∧
      π ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩)
    (hπ2 : 0 < v → ∀ s : Fin m, s.val < v ↔ (π s).val < v)
    (hπ3 : ∀ α : Fin (k - 1), ∀ t : Fin (m - k), 1 ≤ t.val →
      π ⟨t.val, by omega⟩ < π ⟨m - k + α.val, by omega⟩ →
      π ⟨t.val - 1, by omega⟩ < π ⟨m - k + α.val, by omega⟩)
    (c₂ : Fin k → Fin (m - k) → ZMod q) (c₁ : Fin m → ZMod q) (c₀ : ZMod q)
    (a : Fin (k - 1) → Fin 2) :
    IsGolayComplementarySet q (2 ^ (k + 1)) (chenLength m k v hk π a)
      (chenGCS q m k v hm hk π c₂ c₁ c₀ a) := by
  obtain ⟨r, hr_eq⟩ := hq_even
  have hq0 : q ≠ 0 := NeZero.ne q
  have hq_eq : q = 2 * r := by omega
  have hr1 : 1 ≤ r := by omega
  have hhalf_val : q / 2 = r := by omega
  let L := chenLength m k v hk π a
  have hLm : L ≤ 2 ^ m := chenLength_le_pow hk1 hk hv π hπ1 a
  rw [isGolayComplementarySet_iff]
  intro τ hτ hτL
  have hpos_only : ∀ τ' : ℕ, 0 < τ' → τ' < L →
      setAutoCorr q (2 ^ (k + 1)) L (chenGCS q m k v hm hk π c₂ c₁ c₀ a)
        (τ' : ℤ) = 0 := by
    intro τ' hτ'0 hτ'L
    rw [setAutoCorr_def, setCrossCorr_def]
    have hterm_n : ∀ n : Fin (2 ^ (k + 1)),
        aperiodicCrossCorr q L
          (chenGCS q m k v hm hk π c₂ c₁ c₀ a n)
          (chenGCS q m k v hm hk π c₂ c₁ c₀ a n) (τ' : ℤ) =
        ∑ i ∈ Finset.range (L - τ'),
          if h : i + τ' < L then
            phaseChar q
              (chenMemberEval q m k hm hk π c₂ c₁ c₀ n i -
               chenMemberEval q m k hm hk π c₂ c₁ c₀ n (i + τ'))
          else 0 := by
      intro n
      rw [aperiodicCrossCorr_of_nonneg _ _ (Int.natCast_nonneg τ')]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if h : i + τ' < L then
        phaseChar q
          (chenGCS q m k v hm hk π c₂ c₁ c₀ a n ⟨i, _⟩ -
           chenGCS q m k v hm hk π c₂ c₁ c₀ a n ⟨i + τ', h⟩)
      else 0) = _
      split_ifs with h
      · simp only [chenGCS_apply, gbfSeq_def, chenMemberEval]
      · rfl
    simp_rw [hterm_n]
    let P : ℕ → Prop := fun i ↦
      (∀ α : Fin k, qDigit 2 i (π ⟨m - k + α.val, by omega⟩).val =
        qDigit 2 (i + τ') (π ⟨m - k + α.val, by omega⟩).val) ∧
      qDigit 2 i (π ⟨0, hm⟩).val =
        qDigit 2 (i + τ') (π ⟨0, hm⟩).val
    let S₁ := (Finset.range (L - τ')).filter (fun i ↦ ¬ P i)
    let S₂ := (Finset.range (L - τ')).filter P
    have hsplit_i : ∀ n : Fin (2 ^ (k + 1)),
        (∑ i ∈ Finset.range (L - τ'),
          if h : i + τ' < L then
            phaseChar q
              (chenMemberEval q m k hm hk π c₂ c₁ c₀ n i -
               chenMemberEval q m k hm hk π c₂ c₁ c₀ n (i + τ'))
          else 0) =
        (∑ i ∈ S₁,
          phaseChar q
            (chenMemberEval q m k hm hk π c₂ c₁ c₀ n i -
             chenMemberEval q m k hm hk π c₂ c₁ c₀ n (i + τ'))) +
        (∑ i ∈ S₂,
          phaseChar q
            (chenMemberEval q m k hm hk π c₂ c₁ c₀ n i -
             chenMemberEval q m k hm hk π c₂ c₁ c₀ n (i + τ'))) := by
      intro n
      rw [← Finset.sum_filter_not_add_sum_filter (Finset.range (L - τ')) P]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rw [dite_eq_left (by omega)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rw [dite_eq_left (by omega)]
    simp_rw [hsplit_i, Finset.sum_add_distrib]
    have hsum1 : (∑ n : Fin (2 ^ (k + 1)), ∑ i ∈ S₁,
        phaseChar q
          (chenMemberEval q m k hm hk π c₂ c₁ c₀ n i -
           chenMemberEval q m k hm hk π c₂ c₁ c₀ n (i + τ'))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hi
      let j := i + τ'
      let xi : Fin m → ZMod 2 := qDigits 2 m i
      let xj : Fin m → ZMod 2 := qDigits 2 m j
      have hxi_eq : ∀ t : Fin m, xi t = qDigit 2 i t.val :=
        fun t ↦ by simp only [xi, qDigits_def]
      have hxj_eq : ∀ t : Fin m, xj t = qDigit 2 j t.val :=
        fun t ↦ by simp only [xj, qDigits_def]
      have hcase1 : (∃ α : Fin k, xi (π ⟨m - k + α.val, by omega⟩) ≠
          xj (π ⟨m - k + α.val, by omega⟩)) ∨
          xi (π ⟨0, hm⟩) ≠ xj (π ⟨0, hm⟩) := by
        have hnot := hi.2
        dsimp only [P] at hnot
        push Not at hnot
        by_cases hall : ∀ α : Fin k, xi (π ⟨m - k + α.val, by omega⟩) =
            xj (π ⟨m - k + α.val, by omega⟩)
        · right
          rw [hxi_eq, hxj_eq]
          exact hnot (fun α ↦ by have hα := hall α; rwa [hxi_eq, hxj_eq] at hα)
        · push Not at hall
          exact Or.inl hall
      have hex_s : ∃ s : Fin (k + 1),
          (∀ n : Fin (2 ^ (k + 1)),
            chenMemberEval q m k hm hk π c₂ c₁ c₀
              ⟨qShiftDigit 2 (k + 1) n.val s 1,
                qShiftDigit_lt (by decide) s 1⟩ i -
            chenMemberEval q m k hm hk π c₂ c₁ c₀
              ⟨qShiftDigit 2 (k + 1) n.val s 1,
                qShiftDigit_lt (by decide) s 1⟩ j =
            (chenMemberEval q m k hm hk π c₂ c₁ c₀ n i -
             chenMemberEval q m k hm hk π c₂ c₁ c₀ n j) +
              (r : ZMod q)) := by
        rcases hcase1 with ⟨α, hne⟩ | hne
        · refine ⟨⟨α.val, by omega⟩, fun n ↦ ?_⟩
          simp only [chenMemberEval, chenMemberGBF_apply, hhalf_val]
          have hdig_eq : ∀ α' : Fin k,
              qDigits 2 (k + 1)
                (qShiftDigit 2 (k + 1) n.val ⟨α.val, by omega⟩ 1)
                ⟨α'.val, by omega⟩ =
              if α' = α then
                qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩ + 1
              else
                qDigits 2 (k + 1) n.val ⟨α'.val, by omega⟩ := by
            intro α'
            rw [qDigits_def, qDigits_def]
            by_cases hα : α' = α
            · subst hα
              rw [ite_eq_left rfl]
              exact qDigit_qShiftDigit_self (by decide) ⟨α'.val, by omega⟩ 1
            · have hne' : (⟨α'.val, by omega⟩ : Fin (k + 1)) ≠ ⟨α.val, by omega⟩ :=
                fun h ↦ hα (Fin.ext (Fin.mk.inj h))
              rw [ite_eq_right hα]
              exact qDigit_qShiftDigit_ne (by decide) hne' 1
          have hlast_eq : qDigits 2 (k + 1)
              (qShiftDigit 2 (k + 1) n.val ⟨α.val, by omega⟩ 1)
              ⟨k, by omega⟩ =
              qDigits 2 (k + 1) n.val ⟨k, by omega⟩ := by
            rw [qDigits_def, qDigits_def]
            have hne' : (⟨k, by omega⟩ : Fin (k + 1)) ≠ ⟨α.val, by omega⟩ :=
              fun h ↦ absurd (Fin.mk.inj h) (by omega)
            exact qDigit_qShiftDigit_ne (by decide) hne' 1
          simp_rw [hdig_eq, hlast_eq]
          have hsum_split : (∑ α' : Fin k,
              bitZMod q (if α' = α then
                qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩ + 1
              else qDigits 2 (k + 1) n.val ⟨α'.val, by omega⟩) *
                bitZMod q (xi (π ⟨m - k + α'.val, by omega⟩))) -
              (∑ α' : Fin k,
              bitZMod q (if α' = α then
                qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩ + 1
              else qDigits 2 (k + 1) n.val ⟨α'.val, by omega⟩) *
                bitZMod q (xj (π ⟨m - k + α'.val, by omega⟩))) =
              ((∑ α' : Fin k,
                bitZMod q (qDigits 2 (k + 1) n.val ⟨α'.val, by omega⟩) *
                  bitZMod q (xi (π ⟨m - k + α'.val, by omega⟩))) -
               (∑ α' : Fin k,
                bitZMod q (qDigits 2 (k + 1) n.val ⟨α'.val, by omega⟩) *
                  bitZMod q (xj (π ⟨m - k + α'.val, by omega⟩)))) +
              (bitZMod q (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩ + 1) -
               bitZMod q (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩)) *
                (bitZMod q (xi (π ⟨m - k + α.val, by omega⟩)) -
                 bitZMod q (xj (π ⟨m - k + α.val, by omega⟩))) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            have hterm_eq : ∀ α' : Fin k,
                (bitZMod q (if α' = α then
                  qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩ + 1
                else qDigits 2 (k + 1) n.val ⟨α'.val, by omega⟩) *
                  bitZMod q (xi (π ⟨m - k + α'.val, by omega⟩)) -
                 bitZMod q (if α' = α then
                  qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩ + 1
                else qDigits 2 (k + 1) n.val ⟨α'.val, by omega⟩) *
                  bitZMod q (xj (π ⟨m - k + α'.val, by omega⟩))) =
                (bitZMod q (qDigits 2 (k + 1) n.val ⟨α'.val, by omega⟩) *
                  bitZMod q (xi (π ⟨m - k + α'.val, by omega⟩)) -
                 bitZMod q (qDigits 2 (k + 1) n.val ⟨α'.val, by omega⟩) *
                  bitZMod q (xj (π ⟨m - k + α'.val, by omega⟩))) +
                (if α' = α then
                  (bitZMod q (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩ + 1) -
                   bitZMod q (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩)) *
                  (bitZMod q (xi (π ⟨m - k + α.val, by omega⟩)) -
                   bitZMod q (xj (π ⟨m - k + α.val, by omega⟩)))
                else 0) := by
              intro α'
              by_cases hα : α' = α
              · subst hα; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
              · rw [ite_eq_right hα, ite_eq_right hα, add_zero]
            simp_rw [hterm_eq, Finset.sum_add_distrib]
            simp [Finset.sum_ite_eq']
          have hflip : (r : ZMod q) *
              ((bitZMod q (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩ + 1) -
                bitZMod q (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩)) *
               (bitZMod q (xi (π ⟨m - k + α.val, by omega⟩)) -
                bitZMod q (xj (π ⟨m - k + α.val, by omega⟩)))) = (r : ZMod q) := by
            subst hq_eq
            exact half_mul_bit_flip _ hne
          change _ = _
          linear_combination (r : ZMod q) * hsum_split + hflip
        · refine ⟨⟨k, by omega⟩, fun n ↦ ?_⟩
          simp only [chenMemberEval, chenMemberGBF_apply, hhalf_val]
          have hdig_eq : ∀ α' : Fin k,
              qDigits 2 (k + 1)
                (qShiftDigit 2 (k + 1) n.val ⟨k, by omega⟩ 1)
                ⟨α'.val, by omega⟩ =
              qDigits 2 (k + 1) n.val ⟨α'.val, by omega⟩ := by
            intro α'
            rw [qDigits_def, qDigits_def]
            have hne' : (⟨α'.val, by omega⟩ : Fin (k + 1)) ≠ ⟨k, by omega⟩ :=
              fun h ↦ absurd (Fin.mk.inj h) (by omega)
            exact qDigit_qShiftDigit_ne (by decide) hne' 1
          have hlast_eq : qDigits 2 (k + 1)
              (qShiftDigit 2 (k + 1) n.val ⟨k, by omega⟩ 1)
              ⟨k, by omega⟩ =
              qDigits 2 (k + 1) n.val ⟨k, by omega⟩ + 1 := by
            rw [qDigits_def, qDigits_def]
            exact qDigit_qShiftDigit_self (by decide) ⟨k, by omega⟩ 1
          simp_rw [hdig_eq, hlast_eq]
          have hflip : (r : ZMod q) *
              ((bitZMod q (qDigits 2 (k + 1) n.val ⟨k, by omega⟩ + 1) -
                bitZMod q (qDigits 2 (k + 1) n.val ⟨k, by omega⟩)) *
               (bitZMod q (xi (π ⟨0, hm⟩)) - bitZMod q (xj (π ⟨0, hm⟩)))) = (r : ZMod q) := by
            subst hq_eq
            exact half_mul_bit_flip _ hne
          change _ = _
          linear_combination hflip
      rcases hex_s with ⟨s, hs⟩
      refine sum_eq_zero_of_involution Finset.univ _
        (fun n ↦ ⟨qShiftDigit 2 (k + 1) n.val s 1,
          qShiftDigit_lt (by decide) s 1⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro n _
        apply Fin.ext
        dsimp only
        rw [qShiftDigit_add (by decide)]
        have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        rw [h11, qShiftDigit_zero n.isLt]
      · intro n _
        change phaseChar q
          (chenMemberEval q m k hm hk π c₂ c₁ c₀
            ⟨qShiftDigit 2 (k + 1) n.val s 1, _⟩ i -
           chenMemberEval q m k hm hk π c₂ c₁ c₀
            ⟨qShiftDigit 2 (k + 1) n.val s 1, _⟩ j) = _
        rw [hs n, phaseChar_add]
        have hhalf : phaseChar q (r : ZMod q) = -1 := by
          subst hq_eq
          exact phaseChar_half_eq_neg_one hr1
        rw [hhalf, mul_neg_one]
    have hsum2 : (∑ n : Fin (2 ^ (k + 1)), ∑ i ∈ S₂,
        phaseChar q
          (chenMemberEval q m k hm hk π c₂ c₁ c₀ n i -
           chenMemberEval q m k hm hk π c₂ c₁ c₀ n (i + τ'))) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hs₁_of : ∀ i ∈ S₂, { s₁ : Fin (m - k) //
          1 ≤ s₁.val ∧
          (∀ t : Fin (m - k), t.val < s₁.val →
            qDigit 2 i (π ⟨t.val, by omega⟩).val =
              qDigit 2 (i + τ') (π ⟨t.val, by omega⟩).val) ∧
          qDigit 2 i (π ⟨s₁.val, by omega⟩).val ≠
            qDigit 2 (i + τ') (π ⟨s₁.val, by omega⟩).val } := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rcases hi with ⟨hiL, ⟨hagree_top, hagree_0⟩⟩
        let j := i + τ'
        have hij : i < j := by omega
        have hi2m : i < 2 ^ m := lt_of_lt_of_le (by omega) hLm
        have hj2m : j < 2 ^ m := lt_of_lt_of_le (by omega) hLm
        have hlt_km : k < m := by
          by_contra hge
          have hkm_eq : k = m := by omega
          subst hkm_eq
          have hdig_all : ∀ s : Fin k, qDigit 2 i s.val =
              qDigit 2 j s.val := by
            intro s
            have hπ_bij : ∀ t : Fin k, ∃ α : Fin k, π ⟨k - k + α.val, by omega⟩ = t := by
              intro t
              refine ⟨⟨(π.symm t).val, (π.symm t).isLt⟩, ?_⟩
              have hidx : (⟨k - k + (π.symm t).val, by omega⟩ : Fin k) = π.symm t := by
                ext; dsimp; omega
              rw [hidx, π.apply_symm_apply]
            obtain ⟨α, rfl⟩ := hπ_bij s
            exact hagree_top α
          have hij_eq := eq_of_qDigit_eq (q := 2) (by decide) (fun q ↦ by
            by_cases hqk : q < k
            · exact hdig_all ⟨q, hqk⟩
            · rw [qDigit_eq_zero_of_lt
                (lt_of_lt_of_le hi2m (Nat.pow_le_pow_right (by decide) (by omega))),
                qDigit_eq_zero_of_lt
                (lt_of_lt_of_le hj2m (Nat.pow_le_pow_right (by decide) (by omega)))])
          omega
        let bad := (Finset.univ : Finset (Fin (m - k))).filter
          (fun s ↦ qDigit 2 i (π ⟨s.val, by omega⟩).val ≠
            qDigit 2 j (π ⟨s.val, by omega⟩).val)
        have hbad_ne : bad.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall : ∀ s : Fin (m - k), qDigit 2 i (π ⟨s.val, by omega⟩).val =
              qDigit 2 j (π ⟨s.val, by omega⟩).val := fun s ↦ by
            by_contra hne
            have hmem : s ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            rw [hempty] at hmem
            exact Finset.notMem_empty s hmem
          have hdig_all : ∀ t : Fin m, qDigit 2 i t.val =
              qDigit 2 j t.val := by
            intro t
            obtain ⟨s, hs⟩ := π.surjective t
            rw [← hs]
            by_cases hsmk : s.val < m - k
            · exact hall ⟨s.val, hsmk⟩
            · have hα : s.val - (m - k) < k := by have := s.isLt; omega
              have hs_eq : s = ⟨m - k + (s.val - (m - k)), by omega⟩ := by ext; dsimp; omega
              rw [hs_eq]
              exact hagree_top ⟨s.val - (m - k), hα⟩
          have hij_eq := eq_of_qDigit_eq (q := 2) (by decide) (fun q ↦ by
            by_cases hqm : q < m
            · exact hdig_all ⟨q, hqm⟩
            · rw [qDigit_eq_zero_of_lt
                (lt_of_lt_of_le hi2m (Nat.pow_le_pow_right (by decide) (by omega))),
                qDigit_eq_zero_of_lt
                (lt_of_lt_of_le hj2m (Nat.pow_le_pow_right (by decide) (by omega)))])
          omega
        let s₁ := bad.min' hbad_ne
        have hs₁_mem := Finset.mem_filter.mp (Finset.min'_mem bad hbad_ne)
        have hs₁_pos : 1 ≤ s₁.val := by
          by_contra h0
          have hs0 : (⟨s₁.val, by omega⟩ : Fin m) = ⟨0, hm⟩ := by ext; dsimp; omega
          have hne0 := hs₁_mem.2
          rw [hs0] at hne0
          exact hne0 hagree_0
        have hprev : ∀ t : Fin (m - k), t.val < s₁.val →
            qDigit 2 i (π ⟨t.val, by omega⟩).val =
              qDigit 2 (i + τ') (π ⟨t.val, by omega⟩).val := by
          intro t hts
          by_contra hne
          have hle := Finset.min'_le bad t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          exact absurd (lt_of_lt_of_le hts hle) (lt_irrefl _)
        exact ⟨s₁, hs₁_pos, hprev, hs₁_mem.2⟩
      let sStar_of : ∀ (i : ℕ) (_ : i ∈ S₂), Fin m := fun i hi ↦
        π ⟨(hs₁_of i hi).1.val - 1, by have := (hs₁_of i hi).1.isLt; omega⟩
      let σ : ℕ → ℕ := fun i ↦
        if hi : i ∈ S₂ then qShiftDigit 2 m i (sStar_of i hi) 1 else i
      have hσ_shift : ∀ (i : ℕ) (hi : i ∈ S₂),
          σ i = qShiftDigit 2 m i (sStar_of i hi) 1 ∧
          qDigit 2 i (sStar_of i hi).val =
            qDigit 2 (i + τ') (sStar_of i hi).val ∧
          qShiftDigit 2 m (i + τ') (sStar_of i hi) 1 = σ i + τ' := by
        intro i hi
        rcases (hs₁_of i hi).2 with ⟨hs₁_pos, hprev, _⟩
        have hs₁_lt : (hs₁_of i hi).1.val < m - k := (hs₁_of i hi).1.isLt
        have hσ_eq : σ i = qShiftDigit 2 m i (sStar_of i hi) 1 := by
          dsimp only [σ]; rw [dite_eq_left hi]
        have hlt_pred : (⟨(hs₁_of i hi).1.val - 1, by omega⟩ : Fin (m - k)).val <
            (hs₁_of i hi).1.val := by
          change (hs₁_of i hi).1.val - 1 < (hs₁_of i hi).1.val; omega
        have hagree_star : qDigit 2 i (sStar_of i hi).val =
            qDigit 2 (i + τ') (sStar_of i hi).val :=
          hprev ⟨(hs₁_of i hi).1.val - 1, by omega⟩ hlt_pred
        have hiL : i < L - τ' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hi2m : i < 2 ^ m := lt_of_lt_of_le (by omega) hLm
        have hj2m : i + τ' < 2 ^ m := lt_of_lt_of_le (by omega) hLm
        have hj'_eq : qShiftDigit 2 m (i + τ') (sStar_of i hi) 1 =
            σ i + τ' := by
          have hint := qShiftDigit_sub_eq_of_qDigit_eq
            hi2m hj2m (sStar_of i hi) hagree_star 1
          rw [← hσ_eq] at hint
          omega
        exact ⟨hσ_eq, hagree_star, hj'_eq⟩
      have hσ_mem : ∀ i ∈ S₂, σ i ∈ S₂ := by
        intro i hi
        rcases hσ_shift i hi with ⟨hσ_eq, hagree_star, hj'_eq⟩
        rcases (hs₁_of i hi).2 with ⟨hs₁_pos, hprev, _⟩
        have hiL : i < L - τ' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hagree_top := (Finset.mem_filter.mp hi).2.1
        have hj'_lt : qShiftDigit 2 m (i + τ') (sStar_of i hi) 1 < L :=
          chen_case2_shift_lt hk1 hk hv π hπ1 hπ2 hπ3 a i (i + τ') (by omega) (by omega)
            (hs₁_of i hi).1 hs₁_pos hagree_top hprev
        have hi'_range : σ i ∈ Finset.range (L - τ') := Finset.mem_range.mpr (by omega)
        have hi'_P : P (σ i) := by
          dsimp only [P]
          rw [← hj'_eq, hσ_eq]
          refine ⟨fun α ↦ ?_, ?_⟩
          · by_cases hα : π ⟨m - k + α.val, by omega⟩ = sStar_of i hi
            · rw [hα, qDigit_qShiftDigit_self (by decide),
                qDigit_qShiftDigit_self (by decide), hagree_star]
            · rw [qDigit_qShiftDigit_ne (by decide) hα,
                qDigit_qShiftDigit_ne (by decide) hα]
              exact hagree_top α
          · by_cases h0 : π ⟨0, hm⟩ = sStar_of i hi
            · rw [h0, qDigit_qShiftDigit_self (by decide),
                qDigit_qShiftDigit_self (by decide), hagree_star]
            · rw [qDigit_qShiftDigit_ne (by decide) h0,
                qDigit_qShiftDigit_ne (by decide) h0]
              exact (Finset.mem_filter.mp hi).2.2
        exact Finset.mem_filter.mpr ⟨hi'_range, hi'_P⟩
      have hσ_s₁ : ∀ (i : ℕ) (hi : i ∈ S₂),
          (hs₁_of (σ i) (hσ_mem i hi)).1 = (hs₁_of i hi).1 := by
        intro i hi
        have hi' := hσ_mem i hi
        rcases hσ_shift i hi with ⟨hσ_eq, hagree_star, hj'_eq⟩
        rcases (hs₁_of i hi).2 with ⟨hs₁_pos, hprev, hne_s₁⟩
        rcases (hs₁_of (σ i) hi').2 with ⟨_, hprev', hne_s₁'⟩
        set s₁ := (hs₁_of i hi).1
        set s₁' := (hs₁_of (σ i) hi').1
        have hs₁_lt : s₁.val < m - k := s₁.isLt
        have hnot_lt1 : ¬ (s₁'.val < s₁.val) := by
          intro hlt
          have h1 := hprev s₁' hlt
          have hne' := hne_s₁'
          rw [← hj'_eq, hσ_eq] at hne'
          by_cases hs' : π ⟨s₁'.val, by omega⟩ = sStar_of i hi
          · rw [hs', qDigit_qShiftDigit_self (by decide),
              qDigit_qShiftDigit_self (by decide), hagree_star] at hne'
            exact hne' rfl
          · rw [qDigit_qShiftDigit_ne (by decide) hs',
              qDigit_qShiftDigit_ne (by decide) hs'] at hne'
            exact hne' h1
        have hnot_lt2 : ¬ (s₁.val < s₁'.val) := by
          intro hlt
          have h1 := hprev' s₁ hlt
          rw [← hj'_eq, hσ_eq] at h1
          have hs_ne : π ⟨s₁.val, by omega⟩ ≠ sStar_of i hi := fun heq ↦ by
            have hv := Fin.mk.inj (π.injective heq); omega
          rw [qDigit_qShiftDigit_ne (by decide) hs_ne,
            qDigit_qShiftDigit_ne (by decide) hs_ne] at h1
          exact hne_s₁ h1
        exact Fin.ext (by omega)
      refine sum_eq_zero_of_involution S₂ _ σ hσ_mem ?_ ?_
      · intro i hi
        have hi' := hσ_mem i hi
        have hs_eq : sStar_of (σ i) hi' = sStar_of i hi := by
          dsimp only [sStar_of]
          congr 1
          exact Fin.ext (by dsimp; rw [hσ_s₁ i hi])
        have hi2m : i < 2 ^ m :=
          lt_of_lt_of_le (by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega) hLm
        rw [(hσ_shift (σ i) hi').1, hs_eq, (hσ_shift i hi).1,
          qShiftDigit_add (by decide)]
        have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        rw [h11, qShiftDigit_zero hi2m]
      · intro i hi
        rcases hσ_shift i hi with ⟨hσ_eq, _, hj'_eq⟩
        rcases (hs₁_of i hi).2 with ⟨hs₁_pos, hprev, hne_s₁⟩
        rw [← hj'_eq, hσ_eq]
        have hdiff_q : chenMemberEval q m k hm hk π c₂ c₁ c₀ n
            (qShiftDigit 2 m i (sStar_of i hi) 1) -
           chenMemberEval q m k hm hk π c₂ c₁ c₀ n
            (qShiftDigit 2 m (i + τ') (sStar_of i hi) 1) =
          (chenMemberEval q m k hm hk π c₂ c₁ c₀ n i -
           chenMemberEval q m k hm hk π c₂ c₁ c₀ n (i + τ')) +
            (r : ZMod q) := by
          clear hterm_n hsplit_i hsum1
          subst hq_eq
          exact chen_case2_diff hm hk π c₂ c₁ c₀ n i (i + τ') (hs₁_of i hi).1 hs₁_pos
            (Finset.mem_filter.mp hi).2.1 hprev hne_s₁
        rw [hdiff_q, phaseChar_add]
        have hhalf : phaseChar q (r : ZMod q) = -1 := by
          clear hterm_n hsplit_i hsum1 hdiff_q
          subst hq_eq
          exact phaseChar_half_eq_neg_one hr1
        rw [hhalf, mul_neg_one]
    rw [hsum1, hsum2, add_zero]
  have hneg_only : ∀ τ' : ℕ, 0 < τ' → τ' < L →
      setAutoCorr q (2 ^ (k + 1)) L (chenGCS q m k v hm hk π c₂ c₁ c₀ a)
        (-(τ' : ℤ)) = 0 := by
    intro τ' hτ'0 hτ'L
    rw [setAutoCorr_neg, hpos_only τ' hτ'0 hτ'L, star_zero]
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg] at hτL
    have hτeq : τ = -((-τ).toNat : ℤ) := by omega
    rw [hτeq]
    exact hneg_only (-τ).toNat (by omega) (by omega)
  · exact absurd rfl hτ
  · rw [abs_of_pos hpos] at hτL
    have hτeq : τ = (τ.toNat : ℤ) := by omega
    have hpos' : 0 < τ.toNat := by omega
    rw [hτeq]
    exact hpos_only τ.toNat hpos' (by omega)

end EvenQGBF

end Papers.arxiv_2308_04676
