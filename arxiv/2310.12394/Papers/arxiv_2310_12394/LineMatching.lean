module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Josh Ascher, Kirk Pruhs, "An
   $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line",
   arXiv:2310.12394, https://arxiv.org/abs/2310.12394. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2310_12394.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1D Optimal Matching, Lemma `lemma:DPQ`, Islands, and Bijection Bound (`arXiv:2310.12394`)

Self-contained proofs of all 1-dimensional optimal matching properties on $\mathbb{R}$ used in
Stephen Arndt, Josh Ascher, and Kirk Pruhs,
*"An $O(\log n)$-Competitive Posted-Price Algorithm for Online Matching on the Line"*
(`arXiv:2310.12394`).

## Main definitions

* `optPermCost`, `optSubsetCost`, `optPrefixCost`: minimum-cost 1D matchings on $\mathbb{R}$.
* `InLeftIsland`, `InRightIsland`, `InStationaryIsland`: the optimal-matching island
  decomposition of the real line (`main.tex:341-350`).

## Main results

* `optPermCost_eq_sum_of_monotone`: sorted pairing minimizes 1D matching cost on $\mathbb{R}$.
* `optPermCost_del_sub_le_of_le`, `optPermCost_del_sub_le_of_gt`: Lemma `lemma:DPQ`
  (`main.tex:527-536`).
* `inLeftIsland_iff_exists_optMatching_edge`, `inRightIsland_iff_exists_optMatching_edge`,
  `inStationaryIsland_iff_no_optMatching_edge`, `islands_on_avail_interval`: invariance and
  Left-Stationary-Right ordering of islands across all optimal matchings (`main.tex:350,451`).
* `exists_bijection_cost_le`: symmetric-difference path bijection bound used in Lemma
  `lemma:costMi` (`main.tex:595-605`) and Lemma `lemma:greedy_edge` (`main.tex:706-721`).
-/

public section

namespace Papers.arxiv_2310_12394

/-! ### 1D Optimal Matching on `ℝ` and Lemma `lemma:DPQ` -/

section OptimalMatching

/-- Cost of matching two `m`-element real sequences via permutation `π`. -/
@[expose] public def matchingCost {m : ℕ} (p q : Fin m → ℝ) (π : Equiv.Perm (Fin m)) : ℝ :=
  ∑ k : Fin m, |p k - q (π k)|

/-- Minimum cost of a bijection matching two `m`-element real sequences. -/
public noncomputable def optPermCost {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (matchingCost p q)

/-- Optimal matching cost is bounded above by the cost of any permutation. -/
public theorem optPermCost_le {m : ℕ} (p q : Fin m → ℝ) (π : Equiv.Perm (Fin m)) :
    optPermCost p q ≤ matchingCost p q π :=
  Finset.inf'_le (matchingCost p q) (Finset.mem_univ π)

/-- Optimal matching cost is achieved by some permutation. -/
public theorem exists_optPermCost_eq {m : ℕ} (p q : Fin m → ℝ) :
    ∃ π : Equiv.Perm (Fin m), matchingCost p q π = optPermCost p q := by
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (matchingCost p q) with ⟨π, _, hπ⟩
  exact ⟨π, hπ.symm⟩

/-- Optimal matching cost is nonnegative. -/
public theorem optPermCost_nonneg {m : ℕ} (p q : Fin m → ℝ) : 0 ≤ optPermCost p q := by
  rcases exists_optPermCost_eq p q with ⟨π, hπ⟩
  rw [← hπ]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Elementary 1D uncrossing inequality: for `a ≤ b` and `c ≤ d`, pairing monotonically
never exceeds crossing. -/
public theorem abs_sub_add_abs_sub_le_cross {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    |a - c| + |b - d| ≤ |a - d| + |b - c| := by
  rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb <;>
    rcases le_total a d with had | hda <;> rcases le_total b c with hbc | hcb
  all_goals
    try rw [abs_of_nonpos (sub_nonpos.mpr hac)]
    try rw [abs_of_nonneg (sub_nonneg.mpr hca)]
    try rw [abs_of_nonpos (sub_nonpos.mpr hbd)]
    try rw [abs_of_nonneg (sub_nonneg.mpr hdb)]
    try rw [abs_of_nonpos (sub_nonpos.mpr had)]
    try rw [abs_of_nonneg (sub_nonneg.mpr hda)]
    try rw [abs_of_nonpos (sub_nonpos.mpr hbc)]
    try rw [abs_of_nonneg (sub_nonneg.mpr hcb)]
    linarith

/-- Strict 1D uncrossing inequality: if two edges strictly cross at `x` in opposite directions,
uncrossing strictly reduces the sum of lengths. -/
public theorem abs_sub_add_abs_sub_lt_cross {a b c d x : ℝ}
    (ha : a < x) (hd : x < d) (hc : c < x) (hb : x < b) :
    |a - c| + |b - d| < |a - d| + |b - c| := by
  have h1 : |a - d| = d - a := by rw [abs_sub_comm, abs_of_pos (by linarith)]
  have h2 : |b - c| = b - c := abs_of_pos (by linarith)
  rw [h1, h2]
  rcases le_total a c with hac | hca <;> rcases le_total b d with hbd | hdb
  · rw [abs_sub_comm a c, abs_of_nonneg (by linarith), abs_sub_comm b d,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_sub_comm a c, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith), abs_sub_comm b d, abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- For monotone sequences `p, q : Fin m → ℝ`, every permutation has cost at least the
identity pairing (`main.tex:539`). -/
public theorem sum_abs_sub_le_matchingCost {m : ℕ} {p q : Fin m → ℝ}
    (hp : Monotone p) (hq : Monotone q) (π : Equiv.Perm (Fin m)) :
    ∑ k : Fin m, |p k - q k| ≤ matchingCost p q π := by
  induction m with
  | zero =>
    simp [matchingCost]
  | succ m ih =>
    let last : Fin (m + 1) := Fin.last m
    let i : Fin (m + 1) := π.symm last
    let j : Fin (m + 1) := π last
    let σ : Equiv.Perm (Fin (m + 1)) := (Equiv.swap i last).trans π
    have hσ_last : σ last = last := by simp [σ, i]
    have hstep : matchingCost p q σ ≤ matchingCost p q π := by
      by_cases hi : i = last
      · have hσeq : σ = π := by simp [σ, hi]
        rw [hσeq]
      · have hi_lt : i < last := lt_of_le_of_ne (Fin.le_last i) hi
        have hj_ne : j ≠ last := by
          intro hjl
          apply hi
          have : π.symm (π last) = π.symm last := congrArg π.symm hjl
          simpa [i] using this.symm
        have hj_lt : j < last := lt_of_le_of_ne (Fin.le_last j) hj_ne
        have hσ_i : σ i = j := by simp [σ, j]
        have hσ_other : ∀ k : Fin (m + 1), k ≠ i → k ≠ last → σ k = π k := by
          intro k hki hkl
          simp [σ, Equiv.swap_apply_of_ne_of_ne hki hkl]
        have hpair : |p i - q (σ i)| + |p last - q (σ last)| ≤
            |p i - q (π i)| + |p last - q (π last)| := by
          rw [hσ_i, hσ_last]
          have hπi : π i = last := by simp [i]
          rw [hπi]
          exact abs_sub_add_abs_sub_le_cross (hp (le_of_lt hi_lt)) (hq (le_of_lt hj_lt))
        have hsum_eq : ∀ f : Fin (m + 1) → ℝ,
            ∑ k : Fin (m + 1), f k =
              f i + f last + ∑ k ∈ (Finset.univ.erase last).erase i, f k := by
          intro f
          have hi_mem : i ∈ Finset.univ.erase last := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
            ← Finset.add_sum_erase _ _ hi_mem]
          ring
        unfold matchingCost
        rw [hsum_eq (fun k ↦ |p k - q (σ k)|), hsum_eq (fun k ↦ |p k - q (π k)|)]
        have hrest : ∑ k ∈ (Finset.univ.erase last).erase i, |p k - q (σ k)| =
            ∑ k ∈ (Finset.univ.erase last).erase i, |p k - q (π k)| := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hkl : k ≠ last := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [hσ_other k hki hkl]
        linarith
    have hσ_lt : ∀ k : Fin m, (σ k.castSucc).1 < m := by
      intro k
      have hne : σ k.castSucc ≠ last := by
        intro heq
        have := σ.injective (heq.trans hσ_last.symm)
        exact Fin.castSucc_ne_last k this
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ k.castSucc).2)
        (fun hval ↦ hne (Fin.ext hval))
    have hσ_symm_last : σ.symm last = last := by
      have := congrArg σ.symm hσ_last
      simpa using this.symm
    have hσ_symm_lt : ∀ k : Fin m, (σ.symm k.castSucc).1 < m := by
      intro k
      have hne : σ.symm k.castSucc ≠ last := by
        intro heq
        have := σ.symm.injective (heq.trans hσ_symm_last.symm)
        exact Fin.castSucc_ne_last k this
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ.symm k.castSucc).2)
        (fun hval ↦ hne (Fin.ext hval))
    let σ' : Equiv.Perm (Fin m) :=
      { toFun := fun k ↦ ⟨(σ k.castSucc).1, hσ_lt k⟩
        invFun := fun k ↦ ⟨(σ.symm k.castSucc).1, hσ_symm_lt k⟩
        left_inv := fun k ↦ by
          ext
          have h1 : (⟨(σ k.castSucc).1, hσ_lt k⟩ : Fin m).castSucc = σ k.castSucc := by
            ext; rfl
          simp [h1]
        right_inv := fun k ↦ by
          ext
          have h1 : (⟨(σ.symm k.castSucc).1, hσ_symm_lt k⟩ : Fin m).castSucc =
              σ.symm k.castSucc := by
            ext; rfl
          simp [h1] }
    have hih := ih (p := fun k : Fin m ↦ p k.castSucc) (q := fun k : Fin m ↦ q k.castSucc)
      (fun a b hab ↦ hp (Fin.castSucc_le_castSucc_iff.mpr hab))
      (fun a b hab ↦ hq (Fin.castSucc_le_castSucc_iff.mpr hab)) σ'
    have hcostσ : matchingCost p q σ =
        matchingCost (fun k : Fin m ↦ p k.castSucc) (fun k : Fin m ↦ q k.castSucc) σ' +
          |p last - q last| := by
      unfold matchingCost
      rw [Fin.sum_univ_castSucc, hσ_last]
      congr 1
    calc ∑ k : Fin (m + 1), |p k - q k|
        = (∑ k : Fin m, |p k.castSucc - q k.castSucc|) + |p last - q last| :=
          Fin.sum_univ_castSucc _
      _ ≤ matchingCost (fun k : Fin m ↦ p k.castSucc) (fun k : Fin m ↦ q k.castSucc) σ' +
            |p last - q last| := by linarith
      _ = matchingCost p q σ := hcostσ.symm
      _ ≤ matchingCost p q π := hstep

/-- For monotone sequences on `ℝ`, the optimal matching cost equals `∑ k, |p k - q k|`
(`main.tex:541`). -/
public theorem optPermCost_eq_sum_of_monotone {m : ℕ} {p q : Fin m → ℝ}
    (hp : Monotone p) (hq : Monotone q) :
    optPermCost p q = ∑ k : Fin m, |p k - q k| := by
  apply le_antisymm
  · exact optPermCost_le p q 1
  · rcases exists_optPermCost_eq p q with ⟨π, hπ⟩
    rw [← hπ]
    exact sum_abs_sub_le_matchingCost hp hq π

/-- Optimal matching cost is symmetric in its two point sequences. -/
public theorem optPermCost_comm {m : ℕ} (p q : Fin m → ℝ) :
    optPermCost p q = optPermCost q p := by
  have hle : ∀ a b : Fin m → ℝ, optPermCost a b ≤ optPermCost b a := by
    intro a b
    rcases exists_optPermCost_eq b a with ⟨π, hπ⟩
    rw [← hπ]
    refine le_trans (optPermCost_le a b π.symm) (le_of_eq ?_)
    unfold matchingCost
    rw [← Equiv.sum_comp π (fun k ↦ |a k - b (π.symm k)|)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [abs_sub_comm]
  exact le_antisymm (hle p q) (hle q p)

/-- Lemma `lemma:DPQ` (`main.tex:527-536`), Case `g ≤ h`: deleting `p_g` and `q_h` from monotone
sequences `p, q` increases `D(P, Q)` by at most `(p_h - p_g) - |p_h - q_h|`. -/
public theorem optPermCost_del_sub_le_of_le {m : ℕ} {p q : Fin (m + 1) → ℝ}
    (hp : Monotone p) (hq : Monotone q) {g h : Fin (m + 1)} (hgh : g ≤ h) :
    optPermCost (p ∘ g.succAbove) (q ∘ h.succAbove) - optPermCost p q ≤
      (p h - p g) - |p h - q h| := by
  have hp' : Monotone (p ∘ g.succAbove) := hp.comp g.strictMono_succAbove.monotone
  have hq' : Monotone (q ∘ h.succAbove) := hq.comp h.strictMono_succAbove.monotone
  rw [optPermCost_eq_sum_of_monotone hp' hq', optPermCost_eq_sum_of_monotone hp hq]
  have hsum_q : ∑ k : Fin (m + 1), |p k - q k| =
      (∑ k : Fin m, |p (h.succAbove k) - q (h.succAbove k)|) + |p h - q h| := by
    rw [Fin.sum_univ_succAbove (fun k ↦ |p k - q k|) h, add_comm]
  rw [hsum_q]
  have hdiff :
      (∑ k : Fin m, |(p ∘ g.succAbove) k - (q ∘ h.succAbove) k|) -
        ((∑ k : Fin m, |p (h.succAbove k) - q (h.succAbove k)|) + |p h - q h|) =
      (∑ k : Fin m, (|p (g.succAbove k) - q (h.succAbove k)| -
        |p (h.succAbove k) - q (h.succAbove k)|)) - |p h - q h| := by
    rw [Finset.sum_sub_distrib]
    simp only [Function.comp_apply]
    ring
  rw [hdiff]
  have hstep :
      ∑ k : Fin m, (|p (g.succAbove k) - q (h.succAbove k)| -
        |p (h.succAbove k) - q (h.succAbove k)|) ≤
      ∑ k : Fin m, (p (g.succAbove k) - p (h.succAbove k)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hle : h.succAbove k ≤ g.succAbove k := by
      unfold Fin.succAbove
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact Fin.castSucc_le_succ k
      · exfalso
        exact h1 (lt_of_lt_of_le h2 hgh)
      · exact le_rfl
    have hple : p (h.succAbove k) ≤ p (g.succAbove k) := hp hle
    have htri : |p (g.succAbove k) - q (h.succAbove k)| ≤
        |p (g.succAbove k) - p (h.succAbove k)| + |p (h.succAbove k) - q (h.succAbove k)| :=
      abs_sub_le _ _ _
    rw [abs_of_nonneg (sub_nonneg.mpr hple)] at htri
    linarith
  have htel : ∑ k : Fin m, (p (g.succAbove k) - p (h.succAbove k)) = p h - p g := by
    have h1 : (∑ k : Fin m, p (g.succAbove k)) + p g = ∑ k : Fin (m + 1), p k := by
      rw [Fin.sum_univ_succAbove p g, add_comm]
    have h2 : (∑ k : Fin m, p (h.succAbove k)) + p h = ∑ k : Fin (m + 1), p k := by
      rw [Fin.sum_univ_succAbove p h, add_comm]
    rw [Finset.sum_sub_distrib]
    linarith
  linarith

/-- Lemma `lemma:DPQ` (`main.tex:527-536`), Case `g > h`: deleting `p_g` and `q_h` from monotone
sequences `p, q` increases `D(P, Q)` by at most `(q_g - q_h) - |q_g - p_g|`. -/
public theorem optPermCost_del_sub_le_of_gt {m : ℕ} {p q : Fin (m + 1) → ℝ}
    (hp : Monotone p) (hq : Monotone q) {g h : Fin (m + 1)} (hhg : h < g) :
    optPermCost (p ∘ g.succAbove) (q ∘ h.succAbove) - optPermCost p q ≤
      (q g - q h) - |q g - p g| := by
  rw [optPermCost_comm (p ∘ g.succAbove) (q ∘ h.succAbove), optPermCost_comm p q]
  exact optPermCost_del_sub_le_of_le hq hp (le_of_lt hhg)

/-- Companion symmetric bound for `h ≤ g` in terms of `p_g - p_h` (used to simplify
`lemma:ec_invariant` in Case `a > b`). -/
public theorem optPermCost_del_sub_le_of_ge {m : ℕ} {p q : Fin (m + 1) → ℝ}
    (hp : Monotone p) (hq : Monotone q) {g h : Fin (m + 1)} (hhg : h ≤ g) :
    optPermCost (p ∘ g.succAbove) (q ∘ h.succAbove) - optPermCost p q ≤
      (p g - p h) - |p h - q h| := by
  have hp' : Monotone (p ∘ g.succAbove) := hp.comp g.strictMono_succAbove.monotone
  have hq' : Monotone (q ∘ h.succAbove) := hq.comp h.strictMono_succAbove.monotone
  rw [optPermCost_eq_sum_of_monotone hp' hq', optPermCost_eq_sum_of_monotone hp hq]
  have hsum_q : ∑ k : Fin (m + 1), |p k - q k| =
      (∑ k : Fin m, |p (h.succAbove k) - q (h.succAbove k)|) + |p h - q h| := by
    rw [Fin.sum_univ_succAbove (fun k ↦ |p k - q k|) h, add_comm]
  rw [hsum_q]
  have hdiff :
      (∑ k : Fin m, |(p ∘ g.succAbove) k - (q ∘ h.succAbove) k|) -
        ((∑ k : Fin m, |p (h.succAbove k) - q (h.succAbove k)|) + |p h - q h|) =
      (∑ k : Fin m, (|p (g.succAbove k) - q (h.succAbove k)| -
        |p (h.succAbove k) - q (h.succAbove k)|)) - |p h - q h| := by
    rw [Finset.sum_sub_distrib]
    simp only [Function.comp_apply]
    ring
  rw [hdiff]
  have hstep :
      ∑ k : Fin m, (|p (g.succAbove k) - q (h.succAbove k)| -
        |p (h.succAbove k) - q (h.succAbove k)|) ≤
      ∑ k : Fin m, (p (h.succAbove k) - p (g.succAbove k)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hle : g.succAbove k ≤ h.succAbove k := by
      unfold Fin.succAbove
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact Fin.castSucc_le_succ k
      · exfalso
        exact h1 (lt_of_lt_of_le h2 hhg)
      · exact le_rfl
    have hple : p (g.succAbove k) ≤ p (h.succAbove k) := hp hle
    have htri : |p (g.succAbove k) - q (h.succAbove k)| ≤
        |p (g.succAbove k) - p (h.succAbove k)| + |p (h.succAbove k) - q (h.succAbove k)| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (p (g.succAbove k)) (p (h.succAbove k)),
      abs_of_nonneg (sub_nonneg.mpr hple)] at htri
    linarith
  have htel : ∑ k : Fin m, (p (h.succAbove k) - p (g.succAbove k)) = p g - p h := by
    have h1 : (∑ k : Fin m, p (g.succAbove k)) + p g = ∑ k : Fin (m + 1), p k := by
      rw [Fin.sum_univ_succAbove p g, add_comm]
    have h2 : (∑ k : Fin m, p (h.succAbove k)) + p h = ∑ k : Fin (m + 1), p k := by
      rw [Fin.sum_univ_succAbove p h, add_comm]
    rw [Finset.sum_sub_distrib]
    linarith
  linarith

/-- Cast invariance of `orderEmbOfFin`. -/
private theorem orderEmbOfFin_cast {n m₁ m₂ : ℕ} (P : Finset (Fin n))
    (h₁ : P.card = m₁) (h₂ : P.card = m₂) (k : Fin m₁) :
    P.orderEmbOfFin h₂ (finCongr (h₁.symm.trans h₂) k) = P.orderEmbOfFin h₁ k := by
  subst h₁
  subst h₂
  rfl

/-- Optimal matching cost `D(P, Q)` between two equal-size subsets of servers in `S`. -/
public noncomputable def optSubsetCost {n : ℕ} (S : ServerConfig n)
    (P Q : Finset (Fin n)) (h : P.card = Q.card) : ℝ :=
  optPermCost (fun k : Fin P.card ↦ S.loc (P.orderEmbOfFin rfl k))
    (fun k : Fin P.card ↦ S.loc (Q.orderEmbOfFin h.symm k))

/-- `optSubsetCost` equals the sorted-pairing sum `∑ k, |s_{P(k)} - s_{Q(k)}|`. -/
public theorem optSubsetCost_eq_sum {n : ℕ} (S : ServerConfig n)
    (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    optSubsetCost S P Q h =
      ∑ k : Fin P.card, |S.loc (P.orderEmbOfFin rfl k) - S.loc (Q.orderEmbOfFin h.symm k)| :=
  optPermCost_eq_sum_of_monotone
    (S.strictMono.monotone.comp (P.orderEmbOfFin rfl).monotone)
    (S.strictMono.monotone.comp (Q.orderEmbOfFin h.symm).monotone)

/-- `optSubsetCost` expressed using arbitrary cardinalities `hP : P.card = m`, `hQ : Q.card = m`. -/
public theorem optSubsetCost_eq_sum_of_card {n m : ℕ} (S : ServerConfig n)
    (P Q : Finset (Fin n)) (hP : P.card = m) (hQ : Q.card = m) :
    optSubsetCost S P Q (hP.trans hQ.symm) =
      ∑ k : Fin m, |S.loc (P.orderEmbOfFin hP k) - S.loc (Q.orderEmbOfFin hQ k)| := by
  rw [optSubsetCost_eq_sum]
  let e : Fin m ≃ Fin P.card := finCongr hP.symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : P.orderEmbOfFin rfl (e k) = P.orderEmbOfFin hP k :=
    orderEmbOfFin_cast P hP rfl k
  have h2 : Q.orderEmbOfFin (hP.trans hQ.symm).symm (e k) = Q.orderEmbOfFin hQ k :=
    orderEmbOfFin_cast Q hQ (hP.trans hQ.symm).symm k
  rw [h1, h2]

/-- `optSubsetCost` is nonnegative. -/
public theorem optSubsetCost_nonneg {n : ℕ} (S : ServerConfig n)
    (P Q : Finset (Fin n)) (h : P.card = Q.card) : 0 ≤ optSubsetCost S P Q h :=
  optPermCost_nonneg _ _

/-- `optSubsetCost` is symmetric in `P` and `Q`. -/
public theorem optSubsetCost_comm {n : ℕ} (S : ServerConfig n)
    (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    optSubsetCost S P Q h = optSubsetCost S Q P h.symm := by
  rw [optSubsetCost_eq_sum, optSubsetCost_eq_sum]
  let e : Fin P.card ≃ Fin Q.card := finCongr h
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : Q.orderEmbOfFin rfl (e k) = Q.orderEmbOfFin h.symm k :=
    orderEmbOfFin_cast Q h.symm rfl k
  have h2 : P.orderEmbOfFin h (e k) = P.orderEmbOfFin rfl k :=
    orderEmbOfFin_cast P rfl h k
  rw [h1, h2, abs_sub_comm]

/-- Any bijection `e : P ≃ Q` yields an upper bound on `optSubsetCost S P Q h`. -/
public theorem optSubsetCost_le_of_equiv {n : ℕ} (S : ServerConfig n)
    (P Q : Finset (Fin n)) (h : P.card = Q.card) (e : P ≃ Q) :
    optSubsetCost S P Q h ≤ ∑ x : P, |S.loc x.1 - S.loc (e x).1| := by
  let eP : Fin P.card ≃ P := (P.orderIsoOfFin rfl).toEquiv
  let eQ : Fin P.card ≃ Q := (Q.orderIsoOfFin h.symm).toEquiv
  let π : Equiv.Perm (Fin P.card) := (eP.trans e).trans eQ.symm
  refine le_trans (optPermCost_le _ _ π) (le_of_eq ?_)
  unfold matchingCost
  rw [← Equiv.sum_comp eP (fun x : P ↦ |S.loc x.1 - S.loc (e x).1|)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hQ : (Q.orderEmbOfFin h.symm (π k) : Fin n) = (e (eP k)).1 := by
    change (eQ (eQ.symm (e (eP k)))).1 = (e (eP k)).1
    simp
  have hP : (P.orderEmbOfFin rfl k : Fin n) = (eP k).1 := rfl
  dsimp only
  rw [hP, hQ]

/-- Helper connecting `orderEmbOfFin` of `P.erase (P.orderEmbOfFin hcard g)` to `g.succAbove`. -/
public theorem orderEmbOfFin_erase {n m : ℕ} (P : Finset (Fin n)) (hcard : P.card = m + 1)
    (g : Fin (m + 1)) :
    ∀ k : Fin m,
      (P.erase (P.orderEmbOfFin hcard g)).orderEmbOfFin
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem P hcard g), hcard]; rfl) k =
      P.orderEmbOfFin hcard (g.succAbove k) := by
  let x := P.orderEmbOfFin hcard g
  have hx : x ∈ P := Finset.orderEmbOfFin_mem P hcard g
  have hcard' : (P.erase x).card = m := by
    rw [Finset.card_erase_of_mem hx, hcard]; rfl
  let f : Fin m ↪o Fin n := g.succAboveOrderEmb.trans (P.orderEmbOfFin hcard)
  have hrange : Set.range f = (P.erase x : Set (Fin n)) := by
    ext y
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨?_, Finset.orderEmbOfFin_mem P hcard (g.succAbove k)⟩
      intro heq
      have := (P.orderEmbOfFin hcard).injective heq
      exact Fin.succAbove_ne g k this
    · rintro ⟨hne, hyP⟩
      have hmem : y ∈ Set.range (P.orderEmbOfFin hcard) := by
        rwa [Finset.range_orderEmbOfFin]
      rcases hmem with ⟨j, rfl⟩
      have hjg : j ≠ g := fun heq ↦ hne (by simp [x, heq])
      rcases Fin.exists_succAbove_eq hjg with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
  have heq_emb : (P.erase x).orderEmbOfFin hcard' = f :=
    (Finset.orderEmbOfFin_unique' hcard' fun k ↦ by
      have : f k ∈ Set.range f := ⟨k, rfl⟩
      rwa [hrange] at this).symm
  intro k
  exact congrArg (fun (e : Fin m ↪o Fin n) ↦ e k) heq_emb

/-- Lemma `lemma:DPQ` specialized to server subsets `P, Q ⊆ Fin n`, Case `g ≤ h`. -/
public theorem optSubsetCost_erase_sub_le_of_le {n m : ℕ} (S : ServerConfig n)
    (P Q : Finset (Fin n)) (hP : P.card = m + 1) (hQ : Q.card = m + 1)
    {g h : Fin (m + 1)} (hgh : g ≤ h) :
    optSubsetCost S (P.erase (P.orderEmbOfFin hP g)) (Q.erase (Q.orderEmbOfFin hQ h))
        (by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem P hP g),
            Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem Q hQ h), hP, hQ]) -
      optSubsetCost S P Q (hP.trans hQ.symm) ≤
      (S.loc (P.orderEmbOfFin hP h) - S.loc (P.orderEmbOfFin hP g)) -
        |S.loc (P.orderEmbOfFin hP h) - S.loc (Q.orderEmbOfFin hQ h)| := by
  let p : Fin (m + 1) → ℝ := fun k ↦ S.loc (P.orderEmbOfFin hP k)
  let q : Fin (m + 1) → ℝ := fun k ↦ S.loc (Q.orderEmbOfFin hQ k)
  have hp : Monotone p := S.strictMono.monotone.comp (P.orderEmbOfFin hP).monotone
  have hq : Monotone q := S.strictMono.monotone.comp (Q.orderEmbOfFin hQ).monotone
  have h1 : optSubsetCost S P Q (hP.trans hQ.symm) = optPermCost p q := by
    rw [optSubsetCost_eq_sum_of_card S P Q hP hQ, optPermCost_eq_sum_of_monotone hp hq]
  have hP' : (P.erase (P.orderEmbOfFin hP g)).card = m := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem P hP g), hP]; rfl
  have hQ' : (Q.erase (Q.orderEmbOfFin hQ h)).card = m := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem Q hQ h), hQ]; rfl
  have h2 : optSubsetCost S (P.erase (P.orderEmbOfFin hP g)) (Q.erase (Q.orderEmbOfFin hQ h))
      (hP'.trans hQ'.symm) = optPermCost (p ∘ g.succAbove) (q ∘ h.succAbove) := by
    rw [optSubsetCost_eq_sum_of_card S _ _ hP' hQ',
      optPermCost_eq_sum_of_monotone (hp.comp g.strictMono_succAbove.monotone)
        (hq.comp h.strictMono_succAbove.monotone)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [orderEmbOfFin_erase P hP g k, orderEmbOfFin_erase Q hQ h k]
    rfl
  rw [h1, h2]
  exact optPermCost_del_sub_le_of_le hp hq hgh

/-- Companion symmetric bound on server subsets for `h ≤ g`. -/
public theorem optSubsetCost_erase_sub_le_of_ge {n m : ℕ} (S : ServerConfig n)
    (P Q : Finset (Fin n)) (hP : P.card = m + 1) (hQ : Q.card = m + 1)
    {g h : Fin (m + 1)} (hhg : h ≤ g) :
    optSubsetCost S (P.erase (P.orderEmbOfFin hP g)) (Q.erase (Q.orderEmbOfFin hQ h))
        (by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem P hP g),
            Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem Q hQ h), hP, hQ]) -
      optSubsetCost S P Q (hP.trans hQ.symm) ≤
      (S.loc (P.orderEmbOfFin hP g) - S.loc (P.orderEmbOfFin hP h)) -
        |S.loc (P.orderEmbOfFin hP h) - S.loc (Q.orderEmbOfFin hQ h)| := by
  let p : Fin (m + 1) → ℝ := fun k ↦ S.loc (P.orderEmbOfFin hP k)
  let q : Fin (m + 1) → ℝ := fun k ↦ S.loc (Q.orderEmbOfFin hQ k)
  have hp : Monotone p := S.strictMono.monotone.comp (P.orderEmbOfFin hP).monotone
  have hq : Monotone q := S.strictMono.monotone.comp (Q.orderEmbOfFin hQ).monotone
  have h1 : optSubsetCost S P Q (hP.trans hQ.symm) = optPermCost p q := by
    rw [optSubsetCost_eq_sum_of_card S P Q hP hQ, optPermCost_eq_sum_of_monotone hp hq]
  have hP' : (P.erase (P.orderEmbOfFin hP g)).card = m := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem P hP g), hP]; rfl
  have hQ' : (Q.erase (Q.orderEmbOfFin hQ h)).card = m := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem Q hQ h), hQ]; rfl
  have h2 : optSubsetCost S (P.erase (P.orderEmbOfFin hP g)) (Q.erase (Q.orderEmbOfFin hQ h))
      (hP'.trans hQ'.symm) = optPermCost (p ∘ g.succAbove) (q ∘ h.succAbove) := by
    rw [optSubsetCost_eq_sum_of_card S _ _ hP' hQ',
      optPermCost_eq_sum_of_monotone (hp.comp g.strictMono_succAbove.monotone)
        (hq.comp h.strictMono_succAbove.monotone)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [orderEmbOfFin_erase P hP g k, orderEmbOfFin_erase Q hQ h k]
    rfl
  rw [h1, h2]
  exact optPermCost_del_sub_le_of_ge hp hq hhg

end OptimalMatching

/-! ### Optimal matching cost for a prefix of requests `OPT(t)` -/

section OptPrefix

/-- Cost of matching `t` requests `r : Fin t → ℝ` to `n` servers `s : Fin n → ℝ` via an injection
`φ : Fin t ↪ Fin n`. -/
@[expose] public def injMatchCost {n t : ℕ} (s : Fin n → ℝ) (r : Fin t → ℝ)
    (φ : Fin t ↪ Fin n) : ℝ :=
  ∑ j : Fin t, |r j - s (φ j)|

/-- Expansion of `injMatchCost` as the sum of pairwise distances. -/
public theorem injMatchCost_eq_sum {n t : ℕ} (s : Fin n → ℝ) (r : Fin t → ℝ)
    (φ : Fin t ↪ Fin n) : injMatchCost s r φ = ∑ j : Fin t, |r j - s (φ j)| := rfl

/-- Optimal offline cost `OPT(t)` of matching `t ≤ n` requests `r` to distinct servers in `s`. -/
public noncomputable def optPrefixCost {n t : ℕ} (s : Fin n → ℝ) (r : Fin t → ℝ)
    (ht : t ≤ n) : ℝ :=
  Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨Fin.castLEEmb ht⟩)
    (injMatchCost s r)

/-- Any injective assignment upper-bounds `optPrefixCost`. -/
public theorem optPrefixCost_le {n t : ℕ} (s : Fin n → ℝ) (r : Fin t → ℝ) (ht : t ≤ n)
    (φ : Fin t ↪ Fin n) : optPrefixCost s r ht ≤ injMatchCost s r φ :=
  Finset.inf'_le (injMatchCost s r) (Finset.mem_univ φ)

/-- `optPrefixCost` is attained by some optimal injection `φ : Fin t ↪ Fin n`. -/
public theorem exists_optPrefixCost_eq {n t : ℕ} (s : Fin n → ℝ) (r : Fin t → ℝ) (ht : t ≤ n) :
    ∃ φ : Fin t ↪ Fin n, injMatchCost s r φ = optPrefixCost s r ht := by
  rcases Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.mpr ⟨Fin.castLEEmb ht⟩) (injMatchCost s r) with ⟨φ, _, hφ⟩
  exact ⟨φ, hφ.symm⟩

/-- `optPrefixCost` is nonnegative. -/
public theorem optPrefixCost_nonneg {n t : ℕ} (s : Fin n → ℝ) (r : Fin t → ℝ) (ht : t ≤ n) :
    0 ≤ optPrefixCost s r ht := by
  rcases exists_optPrefixCost_eq s r ht with ⟨φ, hφ⟩
  rw [← hφ]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `optPrefixCost` for an empty request prefix is zero. -/
@[simp] public theorem optPrefixCost_zero {n : ℕ} (s : Fin n → ℝ) (r : Fin 0 → ℝ) :
    optPrefixCost s r (Nat.zero_le n) = 0 := by
  apply le_antisymm
  · refine le_trans (optPrefixCost_le s r (Nat.zero_le n) (Fin.castLEEmb (Nat.zero_le n))) ?_
    simp [injMatchCost]
  · exact optPrefixCost_nonneg s r (Nat.zero_le n)

/-- Adding requests cannot decrease `optPrefixCost`. -/
public theorem optPrefixCost_mono {n t₁ t₂ : ℕ} (s : Fin n → ℝ) (r : Fin t₂ → ℝ)
    (h12 : t₁ ≤ t₂) (h2n : t₂ ≤ n) :
    optPrefixCost s (fun i : Fin t₁ ↦ r (Fin.castLE h12 i)) (le_trans h12 h2n) ≤
      optPrefixCost s r h2n := by
  rcases exists_optPrefixCost_eq s r h2n with ⟨φ, hφ⟩
  rw [← hφ]
  let φ' : Fin t₁ ↪ Fin n := (Fin.castLEEmb h12).trans φ
  refine le_trans (optPrefixCost_le s (fun i ↦ r (Fin.castLE h12 i)) (le_trans h12 h2n) φ') ?_
  unfold injMatchCost
  have hsub : Finset.univ.image (Fin.castLE h12) ⊆ (Finset.univ : Finset (Fin t₂)) :=
    Finset.subset_univ _
  have hsum : ∑ j : Fin t₁, |r (Fin.castLE h12 j) - s (φ' j)| =
      ∑ j ∈ Finset.univ.image (Fin.castLE h12), |r j - s (φ j)| := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective h12 hab)]
    rfl
  rw [hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)

/-- Optimal offline cost when `t = n` equals `optPermCost`. -/
public theorem optPrefixCost_eq_optPermCost {n : ℕ} (s r : Fin n → ℝ) :
    optPrefixCost s r le_rfl = optPermCost r s := by
  apply le_antisymm
  · rcases exists_optPermCost_eq r s with ⟨π, hπ⟩
    rw [← hπ]
    exact optPrefixCost_le s r le_rfl π.toEmbedding
  · rcases exists_optPrefixCost_eq s r le_rfl with ⟨φ, hφ⟩
    rw [← hφ]
    let π : Equiv.Perm (Fin n) :=
      Equiv.ofBijective φ (Finite.injective_iff_bijective.mp φ.injective)
    exact optPermCost_le r s π

/-- If `t` requests arrive at pairwise distinct servers, then `optPrefixCost = 0`. -/
public theorem optPrefixCost_eq_zero_of_injective {n t : ℕ} (S : ServerConfig n)
    (req : Fin t → Fin n) (ht : t ≤ n) (hinj : Function.Injective req) :
    optPrefixCost S.loc (S.loc ∘ req) ht = 0 := by
  apply le_antisymm
  · refine le_trans (optPrefixCost_le S.loc (S.loc ∘ req) ht ⟨req, hinj⟩) ?_
    simp [injMatchCost]
  · exact optPrefixCost_nonneg _ _ _

/-- Under `UnitSeparated`, if two requests arrive at the same server, then `1 ≤ optPrefixCost`. -/
public theorem one_le_optPrefixCost_of_not_injective {n t : ℕ} {S : ServerConfig n}
    (hsep : S.UnitSeparated) (req : Fin t → Fin n) (ht : t ≤ n)
    (hninj : ¬ Function.Injective req) :
    1 ≤ optPrefixCost S.loc (S.loc ∘ req) ht := by
  rcases exists_optPrefixCost_eq S.loc (S.loc ∘ req) ht with ⟨φ, hφ⟩
  rw [← hφ]
  have hex : ∃ j : Fin t, φ j ≠ req j := by
    by_contra hall
    push Not at hall
    apply hninj
    intro a b hab
    exact φ.injective (by rw [hall a, hall b, hab])
  rcases hex with ⟨j, hj⟩
  have h1 : 1 ≤ |S.loc (req j) - S.loc (φ j)| := S.one_le_dist_of_ne hsep hj.symm
  exact le_trans h1
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (S.loc (req k) - S.loc (φ k)))
      (Finset.mem_univ j))

end OptPrefix

/-! ### Island Decomposition (`main.tex:341-350`) -/

section Islands

variable {n : ℕ}

/-- Number of servers in `A` strictly to the left of `x`. -/
public noncomputable def countLt (S : ServerConfig n) (A : Finset (Fin n)) (x : ℝ) : ℕ :=
  (A.filter (fun i ↦ S.loc i < x)).card

/-- Number of servers in `A` to the left of or at `x`. -/
public noncomputable def countLe (S : ServerConfig n) (A : Finset (Fin n)) (x : ℝ) : ℕ :=
  (A.filter (fun i ↦ S.loc i ≤ x)).card

/-- `countLt ≤ countLe`. -/
public theorem countLt_le_countLe (S : ServerConfig n) (A : Finset (Fin n)) (x : ℝ) :
    countLt S A x ≤ countLe S A x := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, le_of_lt hi.2⟩

/-- `countLe` exceeds `countLt` by at most `1` (since servers have distinct coordinates). -/
public theorem countLe_le_countLt_add_one (S : ServerConfig n) (A : Finset (Fin n)) (x : ℝ) :
    countLe S A x ≤ countLt S A x + 1 := by
  classical
  have hsub : A.filter (fun i ↦ S.loc i ≤ x) ⊆
      A.filter (fun i ↦ S.loc i < x) ∪ A.filter (fun i ↦ S.loc i = x) := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter] at hi ⊢
    rcases lt_or_eq_of_le hi.2 with hlt | heq
    · exact Or.inl ⟨hi.1, hlt⟩
    · exact Or.inr ⟨hi.1, heq⟩
  have hcard_eq : (A.filter (fun i ↦ S.loc i = x)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact S.strictMono.injective
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  calc countLe S A x
      ≤ (A.filter (fun i ↦ S.loc i < x) ∪ A.filter (fun i ↦ S.loc i = x)).card :=
        Finset.card_le_card hsub
    _ ≤ countLt S A x + (A.filter (fun i ↦ S.loc i = x)).card := Finset.card_union_le _ _
    _ ≤ countLt S A x + 1 := Nat.add_le_add_left hcard_eq _

/-- If `x` is not the coordinate of any server in `A`, then `countLt = countLe`. -/
public theorem countLt_eq_countLe_of_not_mem (S : ServerConfig n) (A : Finset (Fin n)) {x : ℝ}
    (hx : ∀ i ∈ A, S.loc i ≠ x) : countLt S A x = countLe S A x := by
  unfold countLt countLe
  congr 1
  ext i
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hi, hlt⟩ ↦ ⟨hi, le_of_lt hlt⟩,
    fun ⟨hi, hle⟩ ↦ ⟨hi, lt_of_le_of_ne hle (hx i hi)⟩⟩

/-- `0 < countLt S A x` iff some server in `A` lies strictly to the left of `x`. -/
public theorem countLt_pos_iff (S : ServerConfig n) (A : Finset (Fin n)) (x : ℝ) :
    0 < countLt S A x ↔ ∃ s ∈ A, S.loc s < x := by
  unfold countLt
  rw [Finset.card_pos]
  exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩,
    fun ⟨s, hsA, hslt⟩ ↦ ⟨s, Finset.mem_filter.mpr ⟨hsA, hslt⟩⟩⟩

/-- `countLt S A x < A.card` iff some server in `A` lies at or to the right of `x`. -/
public theorem countLt_lt_card_iff (S : ServerConfig n) (A : Finset (Fin n)) (x : ℝ) :
    countLt S A x < A.card ↔ ∃ s ∈ A, x ≤ S.loc s := by
  unfold countLt
  constructor
  · intro hlt
    have hsd := Finset.card_sdiff_add_card_inter A (A.filter (fun s ↦ S.loc s < x))
    have hinter : A ∩ A.filter (fun s ↦ S.loc s < x) = A.filter (fun s ↦ S.loc s < x) :=
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter] at hsd
    have hpos : 0 < (A \ A.filter (fun s ↦ S.loc s < x)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨s, hs⟩
    rcases Finset.mem_sdiff.mp hs with ⟨hsA, hsnot⟩
    refine ⟨s, hsA, not_lt.mp fun hlt' ↦ hsnot (Finset.mem_filter.mpr ⟨hsA, hlt'⟩)⟩
  · rintro ⟨s, hsA, hxs⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
    have hmem : s ∈ A.filter (fun u ↦ S.loc u < x) := heq.symm ▸ hsA
    linarith [(Finset.mem_filter.mp hmem).2]

/-- `countLe S A x ≤ A.card`. -/
public theorem countLe_le_card (S : ServerConfig n) (A : Finset (Fin n)) (x : ℝ) :
    countLe S A x ≤ A.card :=
  Finset.card_filter_le _ _

/-- `countLe S A x < A.card` iff some server in `A` lies strictly to the right of `x`. -/
public theorem countLe_lt_card_iff (S : ServerConfig n) (A : Finset (Fin n)) (x : ℝ) :
    countLe S A x < A.card ↔ ∃ s ∈ A, x < S.loc s := by
  unfold countLe
  constructor
  · intro hlt
    have hsd := Finset.card_sdiff_add_card_inter A (A.filter (fun s ↦ S.loc s ≤ x))
    have hinter : A ∩ A.filter (fun s ↦ S.loc s ≤ x) = A.filter (fun s ↦ S.loc s ≤ x) :=
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter] at hsd
    have hpos : 0 < (A \ A.filter (fun s ↦ S.loc s ≤ x)).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨s, hs⟩
    rcases Finset.mem_sdiff.mp hs with ⟨hsA, hsnot⟩
    refine ⟨s, hsA, not_le.mp fun hle ↦ hsnot (Finset.mem_filter.mpr ⟨hsA, hle⟩)⟩
  · rintro ⟨s, hsA, hxs⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
    have hmem : s ∈ A.filter (fun u ↦ S.loc u ≤ x) := heq.symm ▸ hsA
    linarith [(Finset.mem_filter.mp hmem).2]

/-- `countLt` is monotone in `x`. -/
public theorem countLt_mono (S : ServerConfig n) (A : Finset (Fin n)) {x y : ℝ} (hxy : x ≤ y) :
    countLt S A x ≤ countLt S A y :=
  Finset.card_le_card fun _ hs ↦
    Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hs).1, lt_of_lt_of_le (Finset.mem_filter.mp hs).2 hxy⟩

/-- `countLe` is monotone in `x`. -/
public theorem countLe_mono (S : ServerConfig n) (A : Finset (Fin n)) {x y : ℝ} (hxy : x ≤ y) :
    countLe S A x ≤ countLe S A y :=
  Finset.card_le_card fun _ hs ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, le_trans (Finset.mem_filter.mp hs).2 hxy⟩

/-- If `x < y`, then `countLe S A x ≤ countLt S A y`. -/
public theorem countLe_le_countLt_of_lt (S : ServerConfig n) (A : Finset (Fin n)) {x y : ℝ}
    (hxy : x < y) : countLe S A x ≤ countLt S A y :=
  Finset.card_le_card fun _ hs ↦
    Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hs).1, lt_of_le_of_lt (Finset.mem_filter.mp hs).2 hxy⟩

/-- If no server of `A` lies in `[x, y)`, then `countLt S A x = countLt S A y`. -/
public theorem countLt_eq_of_no_mem_Ico (S : ServerConfig n) (A : Finset (Fin n)) {x y : ℝ}
    (hxy : x ≤ y) (hno : ∀ s ∈ A, ¬ (x ≤ S.loc s ∧ S.loc s < y)) :
    countLt S A x = countLt S A y := by
  unfold countLt
  congr 1
  ext s
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hs, hslt⟩ ↦ ⟨hs, lt_of_lt_of_le hslt hxy⟩, fun ⟨hs, hslt⟩ ↦ ⟨hs, ?_⟩⟩
  by_contra hge
  exact hno s hs ⟨not_lt.mp hge, hslt⟩

/-- If some server of `A` lies in `[x, y]`, then `countLt S A x < countLe S A y`. -/
public theorem countLt_lt_countLe_of_mem_Icc (S : ServerConfig n) (A : Finset (Fin n)) {x y : ℝ}
    (hxy : x ≤ y) {w : Fin n} (hwA : w ∈ A) (hxw : x ≤ S.loc w) (hwy : S.loc w ≤ y) :
    countLt S A x < countLe S A y := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun s hs ↦ ?_, fun heq ↦ ?_⟩)
  · rcases Finset.mem_filter.mp hs with ⟨hsA, hslt⟩
    exact Finset.mem_filter.mpr ⟨hsA, le_of_lt (lt_of_lt_of_le hslt hxy)⟩
  · have hmem : w ∈ A.filter (fun s ↦ S.loc s ≤ y) := Finset.mem_filter.mpr ⟨hwA, hwy⟩
    rw [← heq] at hmem
    linarith [(Finset.mem_filter.mp hmem).2]

/-- `countLt S A x` characterization via `orderEmbOfFin`. -/
public theorem countLt_le_iff {S : ServerConfig n} {A : Finset (Fin n)} {m : ℕ}
    (hcard : A.card = m) {k : Fin m} {x : ℝ} :
    k.1 < countLt S A x ↔ S.loc (A.orderEmbOfFin hcard k) < x := by
  classical
  let e : Fin m ↪o Fin n := A.orderEmbOfFin hcard
  have hcard_eq : countLt S A x = (Finset.univ.filter (fun j : Fin m ↦ S.loc (e j) < x)).card := by
    unfold countLt
    symm
    refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem A hcard j, (Finset.mem_filter.mp hj).2⟩
    · intro a _ b _ hab
      exact e.injective hab
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiA, hlt⟩
      have hmem : i ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
      rcases hmem with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩, rfl⟩
  rw [hcard_eq]
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hsub : Finset.univ.filter (fun j : Fin m ↦ S.loc (e j) < x) ⊆ Finset.Iio k := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra hjk
      push Not at hjk
      have : x ≤ S.loc (e j) := le_trans hge (S.strictMono.monotone (e.monotone hjk))
      linarith [(Finset.mem_filter.mp hj).2]
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega
  · intro hlt
    have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun j : Fin m ↦ S.loc (e j) < x) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      exact lt_of_le_of_lt (S.strictMono.monotone (e.monotone (Finset.mem_Iic.mp hj))) hlt
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega

/-- `countLe S A x` characterization via `orderEmbOfFin`. -/
public theorem countLe_le_iff {S : ServerConfig n} {A : Finset (Fin n)} {m : ℕ}
    (hcard : A.card = m) {k : Fin m} {x : ℝ} :
    k.1 < countLe S A x ↔ S.loc (A.orderEmbOfFin hcard k) ≤ x := by
  classical
  let e : Fin m ↪o Fin n := A.orderEmbOfFin hcard
  have hcard_eq : countLe S A x = (Finset.univ.filter (fun j : Fin m ↦ S.loc (e j) ≤ x)).card := by
    unfold countLe
    symm
    refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr
        ⟨Finset.orderEmbOfFin_mem A hcard j, (Finset.mem_filter.mp hj).2⟩
    · intro a _ b _ hab
      exact e.injective hab
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiA, hle⟩
      have hmem : i ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
      rcases hmem with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩, rfl⟩
  rw [hcard_eq]
  constructor
  · intro hlt
    by_contra hgt
    push Not at hgt
    have hsub : Finset.univ.filter (fun j : Fin m ↦ S.loc (e j) ≤ x) ⊆ Finset.Iio k := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra hjk
      push Not at hjk
      have : x < S.loc (e j) := lt_of_lt_of_le hgt (S.strictMono.monotone (e.monotone hjk))
      linarith [(Finset.mem_filter.mp hj).2]
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega
  · intro hle_x
    have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun j : Fin m ↦ S.loc (e j) ≤ x) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      exact le_trans (S.strictMono.monotone (e.monotone (Finset.mem_Iic.mp hj))) hle_x
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega

/-- Left island predicate (`main.tex:344-345`): strictly more available servers than imaginary
servers lie to the left of `x`. -/
public def InLeftIsland (S : ServerConfig n) (Sρ Sι : Finset (Fin n)) (x : ℝ) : Prop :=
  countLt S Sι x < countLt S Sρ x

/-- Right island predicate (`main.tex:346-347`): strictly more imaginary servers lie to the left
of or at `x` than available servers to the left of `x`. -/
public def InRightIsland (S : ServerConfig n) (Sρ Sι : Finset (Fin n)) (x : ℝ) : Prop :=
  countLt S Sρ x < countLe S Sι x

/-- Stationary island predicate (`main.tex:348`): disjoint from left and right islands. -/
public def InStationaryIsland (S : ServerConfig n) (Sρ Sι : Finset (Fin n)) (x : ℝ) : Prop :=
  ¬ InLeftIsland S Sρ Sι x ∧ ¬ InRightIsland S Sρ Sι x

/-- Semantic characterization of `InLeftIsland`. -/
public theorem inLeftIsland_iff (S : ServerConfig n) (Sρ Sι : Finset (Fin n)) (x : ℝ) :
    InLeftIsland S Sρ Sι x ↔ countLt S Sι x < countLt S Sρ x := Iff.rfl

/-- Semantic characterization of `InRightIsland`. -/
public theorem inRightIsland_iff (S : ServerConfig n) (Sρ Sι : Finset (Fin n)) (x : ℝ) :
    InRightIsland S Sρ Sι x ↔ countLt S Sρ x < countLe S Sι x := Iff.rfl

/-- Constructor for `InStationaryIsland` from the negation of left and right islands. -/
public theorem inStationaryIsland_of_not_left_right (S : ServerConfig n)
    (Sρ Sι : Finset (Fin n)) {x : ℝ}
    (hL : ¬ InLeftIsland S Sρ Sι x) (hR : ¬ InRightIsland S Sρ Sι x) :
    InStationaryIsland S Sρ Sι x :=
  ⟨hL, hR⟩

/-- Left and right islands are disjoint for every point `x`. -/
public theorem not_inRightIsland_of_inLeftIsland (S : ServerConfig n) (Sρ Sι : Finset (Fin n))
    (x : ℝ) (hL : InLeftIsland S Sρ Sι x) : ¬ InRightIsland S Sρ Sι x := by
  unfold InLeftIsland InRightIsland at *
  have hstep := countLe_le_countLt_add_one S Sι x
  omega

/-- Stationary island is equivalent to `countLt S Sι x = countLt S Sρ x` and
`countLe S Sι x = countLt S Sρ x`. -/
public theorem inStationaryIsland_iff (S : ServerConfig n) (Sρ Sι : Finset (Fin n)) (x : ℝ) :
    InStationaryIsland S Sρ Sι x ↔
      countLt S Sι x = countLt S Sρ x ∧ countLe S Sι x = countLt S Sρ x := by
  unfold InStationaryIsland InLeftIsland InRightIsland
  have hle := countLt_le_countLe S Sι x
  omega

/-- A point in a stationary island cannot coincide with any imaginary server. -/
public theorem not_mem_imag_of_inStationaryIsland (S : ServerConfig n) (Sρ Sι : Finset (Fin n))
    {x : ℝ} (hS : InStationaryIsland S Sρ Sι x) : ∀ i ∈ Sι, S.loc i ≠ x := by
  intro i hi heq
  rcases (inStationaryIsland_iff S Sρ Sι x).mp hS with ⟨h1, h2⟩
  have hlt : countLt S Sι x < countLe S Sι x := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, le_of_lt hj.2⟩
    · intro heq_set
      have hmem : i ∈ Sι.filter (fun j ↦ S.loc j ≤ x) :=
        Finset.mem_filter.mpr ⟨hi, le_of_eq heq⟩
      rw [← heq_set] at hmem
      linarith [(Finset.mem_filter.mp hmem).2]
  omega

/-- Characterization of the three islands inside an interval `(s_{\rho(i)}, s_{\rho(i+1)})`
between adjacent available servers: Left Island is `x ≤ s_{\iota(i)}`, Stationary Island is
`s_{\iota(i)} < x < s_{\iota(i+1)}`, and Right Island is `s_{\iota(i+1)} ≤ x`
(`main.tex:451`, Left → Stationary → Right order). -/
public theorem islands_on_avail_interval {m : ℕ} (S : ServerConfig n)
    (Sρ Sι : Finset (Fin n)) (hρ : Sρ.card = m) (hι : Sι.card = m)
    {i : ℕ} (hi : i + 1 < m) {x : ℝ}
    (hxL : S.loc (Sρ.orderEmbOfFin hρ ⟨i, Nat.lt_of_succ_lt hi⟩) < x)
    (hxR : x < S.loc (Sρ.orderEmbOfFin hρ ⟨i + 1, hi⟩)) :
    (InLeftIsland S Sρ Sι x ↔ x ≤ S.loc (Sι.orderEmbOfFin hι ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
    (InStationaryIsland S Sρ Sι x ↔
      S.loc (Sι.orderEmbOfFin hι ⟨i, Nat.lt_of_succ_lt hi⟩) < x ∧
      x < S.loc (Sι.orderEmbOfFin hι ⟨i + 1, hi⟩)) ∧
    (InRightIsland S Sρ Sι x ↔ S.loc (Sι.orderEmbOfFin hι ⟨i + 1, hi⟩) ≤ x) := by
  have hcρ : countLt S Sρ x = i + 1 := by
    have hge : i < countLt S Sρ x :=
      (countLt_le_iff (S := S) (A := Sρ) hρ (k := ⟨i, Nat.lt_of_succ_lt hi⟩)).mpr hxL
    have hlt : ¬ (i + 1 < countLt S Sρ x) := by
      rw [countLt_le_iff (S := S) (A := Sρ) hρ (k := ⟨i + 1, hi⟩)]
      exact not_lt.mpr (le_of_lt hxR)
    omega
  have hL : InLeftIsland S Sρ Sι x ↔
      x ≤ S.loc (Sι.orderEmbOfFin hι ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    unfold InLeftIsland
    rw [hcρ, ← not_le, Nat.add_one_le_iff,
      countLt_le_iff (S := S) (A := Sι) hι (k := ⟨i, Nat.lt_of_succ_lt hi⟩), not_lt]
  have hR : InRightIsland S Sρ Sι x ↔
      S.loc (Sι.orderEmbOfFin hι ⟨i + 1, hi⟩) ≤ x := by
    unfold InRightIsland
    rw [hcρ, countLe_le_iff (S := S) (A := Sι) hι (k := ⟨i + 1, hi⟩)]
  have hS : InStationaryIsland S Sρ Sι x ↔
      S.loc (Sι.orderEmbOfFin hι ⟨i, Nat.lt_of_succ_lt hi⟩) < x ∧
      x < S.loc (Sι.orderEmbOfFin hι ⟨i + 1, hi⟩) := by
    unfold InStationaryIsland
    rw [hL, hR, not_le, not_le]
  exact ⟨hL, hS, hR⟩

/-- In any optimal matching `M : Sι ≃ Sρ` (achieving `optSubsetCost S Sρ Sι hcard`), no two edges
strictly cross `x` in opposite directions (`main.tex:350`). -/
public theorem optMatching_no_opposite_cross {S : ServerConfig n}
    {Sρ Sι : Finset (Fin n)} {hcard : Sρ.card = Sι.card}
    {M : Sι ≃ Sρ}
    (hopt : ∑ j : Sι, |S.loc j.1 - S.loc (M j).1| = optSubsetCost S Sρ Sι hcard)
    {x : ℝ} {j₁ j₂ : Sι}
    (h1 : S.loc (M j₁).1 < x ∧ x < S.loc j₁.1)
    (h2 : S.loc j₂.1 < x ∧ x < S.loc (M j₂).1) : False := by
  classical
  have hne : j₁ ≠ j₂ := by
    intro heq
    subst heq
    linarith
  let M' : Sι ≃ Sρ := (Equiv.swap j₁ j₂).trans M
  have hle : optSubsetCost S Sρ Sι hcard ≤ ∑ j : Sι, |S.loc j.1 - S.loc (M' j).1| := by
    have hcomm := optSubsetCost_le_of_equiv S Sι Sρ hcard.symm M'
    rwa [optSubsetCost_comm S Sι Sρ hcard.symm] at hcomm
  have hlt : ∑ j : Sι, |S.loc j.1 - S.loc (M' j).1| < ∑ j : Sι, |S.loc j.1 - S.loc (M j).1| := by
    have hsum_eq : ∀ f : Sι → ℝ,
        ∑ j : Sι, f j = f j₁ + f j₂ + ∑ j ∈ (Finset.univ.erase j₂).erase j₁, f j := by
      intro f
      have hj1 : j₁ ∈ Finset.univ.erase j₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₂),
        ← Finset.add_sum_erase _ _ hj1]
      ring
    rw [hsum_eq (fun j ↦ |S.loc j.1 - S.loc (M' j).1|),
      hsum_eq (fun j ↦ |S.loc j.1 - S.loc (M j).1|)]
    have hrest : ∑ j ∈ (Finset.univ.erase j₂).erase j₁, |S.loc j.1 - S.loc (M' j).1| =
        ∑ j ∈ (Finset.univ.erase j₂).erase j₁, |S.loc j.1 - S.loc (M j).1| := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      have hj2 : j ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [M', Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    have hM'1 : M' j₁ = M j₂ := by simp [M']
    have hM'2 : M' j₂ = M j₁ := by simp [M']
    rw [hM'1, hM'2, hrest]
    have hcross := abs_sub_add_abs_sub_lt_cross h2.1 h2.2 h1.1 h1.2
    linarith [abs_sub_comm (S.loc j₁.1) (S.loc (M j₁).1),
      abs_sub_comm (S.loc j₂.1) (S.loc (M j₁).1),
      abs_sub_comm (S.loc j₁.1) (S.loc (M j₂).1)]
  linarith

/-- Flow balance across any point `x ∉ Sρ ∪ Sι` for any bijection `M : Sι ≃ Sρ`. -/
private theorem bijection_crossing_balance {S : ServerConfig n}
    {Sρ Sι : Finset (Fin n)} (M : Sι ≃ Sρ) {x : ℝ}
    (hxρ : ∀ i ∈ Sρ, S.loc i ≠ x) (hxι : ∀ i ∈ Sι, S.loc i ≠ x) :
    ((Finset.univ.filter (fun j : Sι ↦ S.loc (M j).1 < x ∧ x < S.loc j.1)).card : ℤ) -
      ((Finset.univ.filter (fun j : Sι ↦ S.loc j.1 < x ∧ x < S.loc (M j).1)).card : ℤ) =
    (countLt S Sρ x : ℤ) - (countLt S Sι x : ℤ) := by
  classical
  let Lρ : Finset Sι := Finset.univ.filter (fun j : Sι ↦ S.loc (M j).1 < x)
  let Lι : Finset Sι := Finset.univ.filter (fun j : Sι ↦ S.loc j.1 < x)
  have hcardρ : Lρ.card = countLt S Sρ x := by
    unfold countLt
    refine Finset.card_bij (fun j _ ↦ (M j).1) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(M j).2, (Finset.mem_filter.mp hj).2⟩
    · intro a _ b _ hab
      exact M.injective (Subtype.ext hab)
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiρ, hlt⟩
      refine ⟨M.symm ⟨i, hiρ⟩, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hlt⟩
  have hcardι : Lι.card = countLt S Sι x := by
    unfold countLt
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiι, hlt⟩
      exact ⟨⟨i, hiι⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  have hs1 : Finset.univ.filter (fun j : Sι ↦ S.loc (M j).1 < x ∧ x < S.loc j.1) = Lρ \ Lι := by
    ext j
    simp only [Lρ, Lι, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, le_of_lt h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 (hxι j.1 j.2).symm⟩⟩
  have hs2 : Finset.univ.filter (fun j : Sι ↦ S.loc j.1 < x ∧ x < S.loc (M j).1) = Lι \ Lρ := by
    ext j
    simp only [Lρ, Lι, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, le_of_lt h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 (hxρ (M j).1 (M j).2).symm⟩⟩
  rw [hs1, hs2, ← hcardρ, ← hcardι]
  have h1 : (Lρ \ Lι).card + (Lρ ∩ Lι).card = Lρ.card := Finset.card_sdiff_add_card_inter Lρ Lι
  have h2 : (Lι \ Lρ).card + (Lρ ∩ Lι).card = Lι.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter Lι Lρ
  omega

/-- A non-server point `x` lies in a Left Island iff some edge of an arbitrary optimal matching `M`
crosses `x` right-to-left (`main.tex:344-350`). -/
public theorem inLeftIsland_iff_exists_optMatching_edge {S : ServerConfig n}
    {Sρ Sι : Finset (Fin n)} {hcard : Sρ.card = Sι.card}
    {M : Sι ≃ Sρ}
    (hopt : ∑ j : Sι, |S.loc j.1 - S.loc (M j).1| = optSubsetCost S Sρ Sι hcard)
    {x : ℝ} (hxρ : ∀ i ∈ Sρ, S.loc i ≠ x) (hxι : ∀ i ∈ Sι, S.loc i ≠ x) :
    InLeftIsland S Sρ Sι x ↔ ∃ j : Sι, S.loc (M j).1 < x ∧ x < S.loc j.1 := by
  have hbal := bijection_crossing_balance M hxρ hxι
  unfold InLeftIsland
  constructor
  · intro hlt
    have hpos :
        0 < (Finset.univ.filter (fun j : Sι ↦ S.loc (M j).1 < x ∧ x < S.loc j.1)).card := by
      omega
    rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  · rintro ⟨j₁, hj₁⟩
    have hzero :
        (Finset.univ.filter (fun j : Sι ↦ S.loc j.1 < x ∧ x < S.loc (M j).1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j₂ _ hj₂
      exact optMatching_no_opposite_cross hopt hj₁ hj₂
    have hpos :
        0 < (Finset.univ.filter (fun j : Sι ↦ S.loc (M j).1 < x ∧ x < S.loc j.1)).card :=
      Finset.card_pos.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩
    omega

/-- A non-server point `x` lies in a Right Island iff some edge of an arbitrary optimal matching `M`
crosses `x` left-to-right (`main.tex:346-350`). -/
public theorem inRightIsland_iff_exists_optMatching_edge {S : ServerConfig n}
    {Sρ Sι : Finset (Fin n)} {hcard : Sρ.card = Sι.card}
    {M : Sι ≃ Sρ}
    (hopt : ∑ j : Sι, |S.loc j.1 - S.loc (M j).1| = optSubsetCost S Sρ Sι hcard)
    {x : ℝ} (hxρ : ∀ i ∈ Sρ, S.loc i ≠ x) (hxι : ∀ i ∈ Sι, S.loc i ≠ x) :
    InRightIsland S Sρ Sι x ↔ ∃ j : Sι, S.loc j.1 < x ∧ x < S.loc (M j).1 := by
  have hbal := bijection_crossing_balance M hxρ hxι
  unfold InRightIsland
  rw [← countLt_eq_countLe_of_not_mem S Sι hxι]
  constructor
  · intro hlt
    have hpos :
        0 < (Finset.univ.filter (fun j : Sι ↦ S.loc j.1 < x ∧ x < S.loc (M j).1)).card := by
      omega
    rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  · rintro ⟨j₂, hj₂⟩
    have hzero :
        (Finset.univ.filter (fun j : Sι ↦ S.loc (M j).1 < x ∧ x < S.loc j.1)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j₁ _ hj₁
      exact optMatching_no_opposite_cross hopt hj₁ hj₂
    have hpos :
        0 < (Finset.univ.filter (fun j : Sι ↦ S.loc j.1 < x ∧ x < S.loc (M j).1)).card :=
      Finset.card_pos.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂⟩⟩
    omega

/-- A non-server point `x` lies in a Stationary Island iff no edge of any optimal matching `M`
strictly crosses `x` (`main.tex:348-350`). -/
public theorem inStationaryIsland_iff_no_optMatching_edge {S : ServerConfig n}
    {Sρ Sι : Finset (Fin n)} {hcard : Sρ.card = Sι.card}
    {M : Sι ≃ Sρ}
    (hopt : ∑ j : Sι, |S.loc j.1 - S.loc (M j).1| = optSubsetCost S Sρ Sι hcard)
    {x : ℝ} (hxρ : ∀ i ∈ Sρ, S.loc i ≠ x) (hxι : ∀ i ∈ Sι, S.loc i ≠ x) :
    InStationaryIsland S Sρ Sι x ↔
      ∀ j : Sι, ¬ (S.loc (M j).1 < x ∧ x < S.loc j.1) ∧
                ¬ (S.loc j.1 < x ∧ x < S.loc (M j).1) := by
  unfold InStationaryIsland
  rw [inLeftIsland_iff_exists_optMatching_edge hopt hxρ hxι,
    inRightIsland_iff_exists_optMatching_edge hopt hxρ hxι]
  constructor
  · intro ⟨h1, h2⟩ j
    exact ⟨fun hj ↦ h1 ⟨j, hj⟩, fun hj ↦ h2 ⟨j, hj⟩⟩
  · intro h
    exact ⟨fun ⟨j, hj⟩ ↦ (h j).1 hj, fun ⟨j, hj⟩ ↦ (h j).2 hj⟩

end Islands

/-! ### Symmetric-Difference Matching Bijection Lemma (`lemma:costMi` & `lemma:greedy_edge`) -/

section MatchingBijection

/-- Given two injective matchings `f, g : Fin t ↪ Fin n` of the same `t` requests `r` to `n`
servers `s`, there exists a bijection `M` between the two sets of unmatched servers whose total
distance cost is at most the sum of the two matching costs. Used for both Lemma `lemma:costMi`
(`main.tex:595-605`) and Lemma `lemma:greedy_edge` (`main.tex:706-721`). -/
public theorem exists_bijection_cost_le {n t : ℕ} (s : Fin n → ℝ) (r : Fin t → ℝ)
    (f g : Fin t ↪ Fin n) :
    ∃ M : (Finset.univ \ Finset.univ.image g : Finset (Fin n)) ≃
          (Finset.univ \ Finset.univ.image f : Finset (Fin n)),
      ∑ b : (Finset.univ \ Finset.univ.image g : Finset (Fin n)), |s b.1 - s (M b).1| ≤
        (∑ q : Fin t, |r q - s (f q)|) + ∑ q : Fin t, |r q - s (g q)| := by
  classical
  induction t with
  | zero =>
    refine ⟨Equiv.subtypeEquivRight (fun x ↦ by simp), ?_⟩
    simp
  | succ t ih =>
    let f₀ : Fin t ↪ Fin n := (Fin.castSuccEmb (n := t)).trans f
    let g₀ : Fin t ↪ Fin n := (Fin.castSuccEmb (n := t)).trans g
    let r₀ : Fin t → ℝ := fun q ↦ r q.castSucc
    rcases ih r₀ f₀ g₀ with ⟨M₀, hM₀⟩
    let A₀ : Finset (Fin n) := Finset.univ \ Finset.univ.image f₀
    let B₀ : Finset (Fin n) := Finset.univ \ Finset.univ.image g₀
    let A : Finset (Fin n) := Finset.univ \ Finset.univ.image f
    let B : Finset (Fin n) := Finset.univ \ Finset.univ.image g
    let aStar : Fin n := f (Fin.last t)
    let bStar : Fin n := g (Fin.last t)
    have haStar : aStar ∈ A₀ := by
      simp only [A₀, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
      intro q hq
      exact Fin.castSucc_ne_last q (f.injective hq)
    have hbStar : bStar ∈ B₀ := by
      simp only [B₀, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
      intro q hq
      exact Fin.castSucc_ne_last q (g.injective hq)
    have hA_eq : A = A₀.erase aStar := by
      ext x
      simp only [A, A₀, aStar, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
        Finset.mem_image, true_and, not_exists, f₀, Function.Embedding.trans_apply,
        Fin.castSuccEmb_apply]
      constructor
      · intro h
        exact ⟨fun heq ↦ h (Fin.last t) heq.symm, fun q hq ↦ h q.castSucc hq⟩
      · rintro ⟨hne, hprev⟩ q hq
        refine Fin.lastCases ?_ (fun j ↦ ?_) q hq
        · intro hlast; exact hne hlast.symm
        · intro hcast; exact hprev j hcast
    have hB_eq : B = B₀.erase bStar := by
      ext x
      simp only [B, B₀, bStar, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
        Finset.mem_image, true_and, not_exists, g₀, Function.Embedding.trans_apply,
        Fin.castSuccEmb_apply]
      constructor
      · intro h
        exact ⟨fun heq ↦ h (Fin.last t) heq.symm, fun q hq ↦ h q.castSucc hq⟩
      · rintro ⟨hne, hprev⟩ q hq
        refine Fin.lastCases ?_ (fun j ↦ ?_) q hq
        · intro hlast; exact hne hlast.symm
        · intro hcast; exact hprev j hcast
    have hB_sub : ∀ x : B, x.1 ∈ B₀ := by
      rintro ⟨v, hv⟩
      rw [hB_eq, Finset.mem_erase] at hv
      exact hv.2
    have hB_ne : ∀ x : B, x.1 ≠ bStar := by
      rintro ⟨v, hv⟩
      rw [hB_eq, Finset.mem_erase] at hv
      exact hv.1
    have hA_sub : ∀ y : A, y.1 ∈ A₀ := by
      rintro ⟨v, hv⟩
      rw [hA_eq, Finset.mem_erase] at hv
      exact hv.2
    have hA_ne : ∀ y : A, y.1 ≠ aStar := by
      rintro ⟨v, hv⟩
      rw [hA_eq, Finset.mem_erase] at hv
      exact hv.1
    let b0 : B₀ := M₀.symm ⟨aStar, haStar⟩
    let a1 : A₀ := M₀ ⟨bStar, hbStar⟩
    let Mswap : B₀ ≃ A₀ := (Equiv.swap ⟨bStar, hbStar⟩ b0).trans M₀
    have hMswap_star : Mswap ⟨bStar, hbStar⟩ = ⟨aStar, haStar⟩ := by
      simp [Mswap, b0]
    have hMswap_mem : ∀ x : B, (Mswap ⟨x.1, hB_sub x⟩).1 ∈ A := by
      intro x
      rw [hA_eq, Finset.mem_erase]
      refine ⟨?_, (Mswap ⟨x.1, hB_sub x⟩).2⟩
      intro heq
      have hsub : Mswap ⟨x.1, hB_sub x⟩ = ⟨aStar, haStar⟩ := Subtype.ext heq
      have hinj := Mswap.injective (hsub.trans hMswap_star.symm)
      exact hB_ne x (congrArg Subtype.val hinj)
    have hMswap_symm_mem : ∀ y : A, (Mswap.symm ⟨y.1, hA_sub y⟩).1 ∈ B := by
      intro y
      rw [hB_eq, Finset.mem_erase]
      refine ⟨?_, (Mswap.symm ⟨y.1, hA_sub y⟩).2⟩
      intro heq
      have hsub : Mswap.symm ⟨y.1, hA_sub y⟩ = ⟨bStar, hbStar⟩ := Subtype.ext heq
      have happly := congrArg Mswap hsub
      simp only [Equiv.apply_symm_apply, hMswap_star] at happly
      exact hA_ne y (congrArg Subtype.val happly)
    let M : B ≃ A :=
      { toFun := fun x ↦ ⟨(Mswap ⟨x.1, hB_sub x⟩).1, hMswap_mem x⟩
        invFun := fun y ↦ ⟨(Mswap.symm ⟨y.1, hA_sub y⟩).1, hMswap_symm_mem y⟩
        left_inv := fun x ↦ by ext; simp
        right_inv := fun y ↦ by ext; simp }
    refine ⟨M, ?_⟩
    have hsumB : ∑ x : B, |s x.1 - s (M x).1| =
        ∑ x ∈ Finset.univ.erase (⟨bStar, hbStar⟩ : B₀), |s x.1 - s (Mswap x).1| := by
      refine Finset.sum_bij (fun x _ ↦ ⟨x.1, hB_sub x⟩) ?_ ?_ ?_ ?_
      · intro x _
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hB_ne x (congrArg Subtype.val heq), Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ heq
        exact Subtype.ext (congrArg (Subtype.val : B₀ → Fin n) heq)
      · intro x hx
        have hne : x.1 ≠ bStar := fun heq ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext heq)
        have hxB : x.1 ∈ B := by rw [hB_eq]; exact Finset.mem_erase.mpr ⟨hne, x.2⟩
        exact ⟨⟨x.1, hxB⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intro x _; rfl
    have hstep_cost :
        ∑ x ∈ Finset.univ.erase (⟨bStar, hbStar⟩ : B₀), |s x.1 - s (Mswap x).1| ≤
          (∑ x : B₀, |s x.1 - s (M₀ x).1|) + |s aStar - s bStar| := by
      by_cases hsame : (⟨bStar, hbStar⟩ : B₀) = b0
      · have hMswap_eq : Mswap = M₀ := by simp [Mswap, hsame]
        rw [hMswap_eq]
        have hle1 : ∑ x ∈ Finset.univ.erase (⟨bStar, hbStar⟩ : B₀), |s x.1 - s (M₀ x).1| ≤
            ∑ x : B₀, |s x.1 - s (M₀ x).1| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ ↦ abs_nonneg _)
        linarith [abs_nonneg (s aStar - s bStar)]
      · have hb0_mem : b0 ∈ Finset.univ.erase (⟨bStar, hbStar⟩ : B₀) :=
          Finset.mem_erase.mpr ⟨Ne.symm hsame, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hb0_mem]
        have hM₀_split : ∑ x : B₀, |s x.1 - s (M₀ x).1| =
            |s bStar - s a1.1| + |s b0.1 - s aStar| +
              ∑ x ∈ (Finset.univ.erase (⟨bStar, hbStar⟩ : B₀)).erase b0,
                |s x.1 - s (M₀ x).1| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨bStar, hbStar⟩ : B₀)),
            ← Finset.add_sum_erase _ _ hb0_mem]
          have hMb0 : (M₀ b0).1 = aStar := by simp [b0]
          rw [hMb0]
          ring
        rw [hM₀_split]
        have hrest :
            ∑ x ∈ (Finset.univ.erase (⟨bStar, hbStar⟩ : B₀)).erase b0, |s x.1 - s (Mswap x).1| =
            ∑ x ∈ (Finset.univ.erase (⟨bStar, hbStar⟩ : B₀)).erase b0, |s x.1 - s (M₀ x).1| := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxb0 : x ≠ b0 := (Finset.mem_erase.mp hx).1
          have hxbS : x ≠ ⟨bStar, hbStar⟩ :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [Mswap, Equiv.swap_apply_of_ne_of_ne hxbS hxb0]
        rw [hrest]
        have hMswap_b0 : Mswap b0 = a1 := by simp [Mswap, a1]
        rw [hMswap_b0]
        have htri1 : |s b0.1 - s a1.1| ≤ |s b0.1 - s aStar| + |s aStar - s a1.1| :=
          abs_sub_le _ _ _
        have htri2 : |s aStar - s a1.1| ≤ |s aStar - s bStar| + |s bStar - s a1.1| :=
          abs_sub_le _ _ _
        linarith
    have htri_last :
        |s aStar - s bStar| ≤ |r (Fin.last t) - s aStar| + |r (Fin.last t) - s bStar| := by
      have := abs_sub_le (s aStar) (r (Fin.last t)) (s bStar)
      rwa [abs_sub_comm (s aStar) (r (Fin.last t))] at this
    rw [hsumB, Fin.sum_univ_castSucc (fun q ↦ |r q - s (f q)|),
      Fin.sum_univ_castSucc (fun q ↦ |r q - s (g q)|)]
    have hf0 : ∑ q : Fin t, |r q.castSucc - s (f q.castSucc)| =
        ∑ q : Fin t, |r₀ q - s (f₀ q)| := rfl
    have hg0 : ∑ q : Fin t, |r q.castSucc - s (g q.castSucc)| =
        ∑ q : Fin t, |r₀ q - s (g₀ q)| := rfl
    linarith

end MatchingBijection

end Papers.arxiv_2310_12394
