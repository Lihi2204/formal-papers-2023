module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Stefanie Gerke, Gregory
   Gutin, Anders Yeo, Yacong Zhou, "Bounds on Maximum Weight Directed Cut", arXiv:2304.10202,
   https://arxiv.org/abs/2304.10202, DOI: https://doi.org/10.1137/23m1567394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Tournament
public import Papers.arxiv_2304_10202.Defs

/-!
# Tight Bounds on Maximum Weight Directed Cuts for Given $\theta(D)$ (`arXiv:2304.10202`)

Formalization of Section 2.2 (`main.tex`, lines 324–509) of Ai,
Gerke, Gutin, Yeo, and Zhou, *Bounds on Maximum Weight Directed Cut* (`arXiv:2304.10202`),
under standard Lean axioms:

- **Lemma 2.7** (, lines 346–403): `lFun_theta_mul_totalWeight_le_mac`.
- **Lemma 2.8** (, lines 406–425): `quadCutFun`, `quadCutFun_opt_le_value`,
  `quadCutFun_le_of_le_half`, `quadCutFun_max_of_le_half`, `quadCutFun_at_top`,
  `quadCutFun_le_of_half_lt`, `quadCutFun_max_of_gt_half`, `quadCutFun_max_of_gt_half_lt_one`.
- **Theorem 2.9** (, lines 427–497): `circRegTournament`,
  `twoTournamentDigraph`, `twoTournamentWeight`, `dicutWeight_twoTournamentDigraph_compl`,
  `exists_digraph_mac_lt_one_add_eps_mul_lFun`, `exists_digraph_mac_eq_theta_mul_totalWeight`.
- **Definition 2.10 & Theorem 2.11** (, , lines 499–508):
  `fTheta_eq_lFun`, `fTheta_zero`, `fTheta_one_third`, `fTheta_one`, `continuousOn_lFun`,
  `continuousOn_fTheta`.

## Formalization Notes

In Lemma 2.8 (, line 408), the second clause states $1/2 < Q < 1$, whereas its
proof (line 424) and use in Theorem 2.9 (line 496, when $1/2 \le \theta < 1$) hold for all
$Q > 1/2$; both `quadCutFun_max_of_gt_half_lt_one` and `quadCutFun_max_of_gt_half` are proved.
-/

public section

namespace Papers.arxiv_2304_10202

open Finset

/-! ### Biased Random-Cut Lower Bound in Terms of $\theta(D)$ -/

section LowerBound
variable {V : Type*}

private lemma sum_imbalance_eq_dicutWeight_sub [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : V → V → ℝ) (X : Finset V) :
    ∑ x ∈ X, imbalance D w x = dicutWeight D w X Xᶜ - dicutWeight D w Xᶜ X := by
  classical
  have hout : ∑ x ∈ X, outWeight D w x = dicutWeight D w X X + dicutWeight D w X Xᶜ := by
    rw [show ∑ x ∈ X, outWeight D w x = dicutWeight D w X univ by
      simp only [outWeight_eq_sum, dicutWeight_eq_sum],
      ← union_compl X, dicutWeight_union_right D w X disjoint_compl_right]
  have hin : ∑ x ∈ X, inWeight D w x = dicutWeight D w X X + dicutWeight D w Xᶜ X := by
    rw [show ∑ x ∈ X, inWeight D w x = dicutWeight D w univ X by
      simp only [inWeight_eq_sum, dicutWeight_eq_sum]; exact sum_comm,
      ← union_compl X, dicutWeight_union_left D w disjoint_compl_right X]
  simp only [imbalance_def, sum_sub_distrib]; linarith

private lemma sum_prod_bernoulli_arc [Fintype V] [DecidableEq V] (p : V → ℝ)
    {u v : V} (huv : u ≠ v) :
    ∑ X : Finset V,
        (if u ∈ X ∧ v ∈ Xᶜ then (∏ x ∈ X, p x) * (∏ y ∈ Xᶜ, (1 - p y)) else 0) =
      p u * (1 - p v) := by
  let f : V → ℝ := fun x ↦ if x = v then 0 else p x
  let g : V → ℝ := fun y ↦ if y = u then 0 else 1 - p y
  have hterm : ∀ X : Finset V,
      (if u ∈ X ∧ v ∈ Xᶜ then (∏ x ∈ X, p x) * (∏ y ∈ Xᶜ, (1 - p y)) else 0) =
        (∏ x ∈ X, f x) * (∏ y ∈ Xᶜ, g y) := fun X ↦ by
    by_cases h : u ∈ X ∧ v ∈ Xᶜ
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; congr 1
      · refine prod_congr rfl fun x hx ↦ ?_
        dsimp [f]
        split_ifs with hxv
        · exact absurd (hxv ▸ hx) (mem_compl.mp h.2)
        · rfl
      · refine prod_congr rfl fun y hy ↦ ?_
        dsimp [g]
        split_ifs with hyu
        · exact absurd (hyu ▸ h.1) (mem_compl.mp hy)
        · rfl
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
      by_cases hu : u ∈ X
      · have hv : v ∈ X := by by_contra hv'; exact h ⟨hu, mem_compl.mpr hv'⟩
        rw [prod_eq_zero hv (by simp [f]), zero_mul]
      · rw [prod_eq_zero (mem_compl.mpr hu) (by simp [g]), mul_zero]
  simp_rw [hterm]
  rw [← Fintype.prod_add, ← mul_prod_erase univ _ (mem_univ u),
    ← mul_prod_erase (univ.erase u) _ (mem_erase.mpr ⟨huv.symm, mem_univ v⟩)]
  have hrest : ∏ a ∈ (univ.erase u).erase v, (f a + g a) = 1 :=
    prod_eq_one fun a ha ↦ by simp [f, g, (mem_erase.mp ha).1, (mem_erase.mp (mem_erase.mp ha).2).1]
  simp [f, g, huv, huv.symm, hrest]

private lemma dicutWeight_eq_univ_sum [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (w : V → V → ℝ) (X Y : Finset V) :
    dicutWeight D w X Y =
      ∑ u : V, ∑ v : V, if u ∈ X ∧ v ∈ Y then (if D.Adj u v then w u v else 0) else 0 := by
  rw [dicutWeight_eq_sum, show X = univ.filter (· ∈ X) by ext; simp, sum_filter]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ X
  · rw [show Y = univ.filter (· ∈ Y) by ext; simp, sum_filter]; simp [hu]
  · simp [hu]

/-- Every finite loopless weighted digraph $D$ with nonnegative arc weights has a directed cut of
weight at least $l(\theta(D)) \cdot w(D)$. -/
theorem lFun_theta_mul_totalWeight_le_mac [Fintype V] {D : Digraph V} {w : V → V → ℝ}
    (hloop : D.IsLoopless) (hw : IsNonnegArcWeight D w) :
    lFun (theta D w) * totalWeight D w ≤ mac D w := by
  classical
  rcases (totalWeight_nonneg hw).eq_or_lt with hW0 | hW
  · rw [← hW0, mul_zero]; exact mac_nonneg D w
  have hrPlus : theta D w * totalWeight D w = rPlus D w := by
    rw [theta_def, div_mul_cancel₀ _ hW.ne']
  let Rpos : Finset V := univ.filter (fun x : V ↦ 0 < imbalance D w x)
  have hr_diff : dicutWeight D w Rpos Rposᶜ - dicutWeight D w Rposᶜ Rpos = rPlus D w := by
    rw [rPlus_eq_sum_filter_pos, sum_imbalance_eq_dicutWeight_sub]
  by_cases hθ_ge : 1 / 3 ≤ theta D w
  · rw [lFun_of_ge hθ_ge, hrPlus]
    linarith [dicutWeight_nonneg hw Rposᶜ Rpos, dicutWeight_compl_le_mac D w Rpos]
  · push Not at hθ_ge
    set θ : ℝ := theta D w
    have hθ0 : 0 ≤ θ := theta_nonneg hw
    let pBar : ℝ := θ / (2 * (1 - 2 * θ))
    have hpBar0 : 0 ≤ pBar := div_nonneg hθ0 (by linarith)
    have hpBar_lt : pBar < 1 / 2 := by dsimp [pBar]; rw [div_lt_iff₀ (by linarith)]; linarith
    let prob : V → ℝ := fun x ↦ if x ∈ Rpos then 1 / 2 + pBar else 1 / 2 - pBar
    let cutProb : Finset V → ℝ := fun X ↦ (∏ x ∈ X, prob x) * (∏ y ∈ Xᶜ, (1 - prob y))
    have hexp_le_mac : ∑ X : Finset V, cutProb X * dicutWeight D w X Xᶜ ≤ mac D w := by
      have hcut0 : ∀ X, 0 ≤ cutProb X := fun X ↦
        mul_nonneg (prod_nonneg fun _ _ ↦ by dsimp [prob]; split_ifs <;> linarith)
          (prod_nonneg fun _ _ ↦ sub_nonneg.mpr (by dsimp [prob]; split_ifs <;> linarith))
      have hcut_sum : ∑ X : Finset V, cutProb X = 1 := by
        dsimp [cutProb]; rw [← Fintype.prod_add]; simp
      calc ∑ X : Finset V, cutProb X * dicutWeight D w X Xᶜ
          ≤ ∑ X : Finset V, cutProb X * mac D w := sum_le_sum fun X _ ↦
            mul_le_mul_of_nonneg_left (dicutWeight_compl_le_mac D w X) (hcut0 X)
        _ = mac D w := by rw [← sum_mul, hcut_sum, one_mul]
    have hexp_eq : ∑ X : Finset V, cutProb X * dicutWeight D w X Xᶜ =
        ∑ u : V, ∑ v : V, prob u * (1 - prob v) * (if D.Adj u v then w u v else 0) := by
      have h1 : ∀ X : Finset V, cutProb X * dicutWeight D w X Xᶜ = ∑ u : V, ∑ v : V,
          if u ∈ X ∧ v ∈ Xᶜ then cutProb X * (if D.Adj u v then w u v else 0) else 0 := fun X ↦ by
        rw [dicutWeight_eq_univ_sum, mul_sum]; refine sum_congr rfl fun u _ ↦ ?_
        rw [mul_sum]; refine sum_congr rfl fun v _ ↦ ?_; split_ifs <;> ring
      simp_rw [h1]; rw [sum_comm]; refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_comm]; refine sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : D.Adj u v
      · have hpull : (∑ X : Finset V, if u ∈ X ∧ v ∈ Xᶜ then cutProb X * w u v else 0) =
            (∑ X : Finset V, if u ∈ X ∧ v ∈ Xᶜ then cutProb X else 0) * w u v := by
          rw [sum_mul]; refine sum_congr rfl fun X _ ↦ ?_; split_ifs <;> ring
        simp only [hadj, ite_true, hpull]
        rw [sum_prod_bernoulli_arc prob (hloop.ne_of_adj hadj)]
      · simp [hadj]
    have hexp_decomp : ∑ X : Finset V, cutProb X * dicutWeight D w X Xᶜ =
        (1 / 4 - pBar ^ 2) * totalWeight D w +
          (2 * pBar ^ 2 + pBar) * dicutWeight D w Rpos Rposᶜ +
          (2 * pBar ^ 2 - pBar) * dicutWeight D w Rposᶜ Rpos := by
      have hpt : ∀ u v : V, prob u * (1 - prob v) = (1 / 4 - pBar ^ 2) +
          (2 * pBar ^ 2 + pBar) * (if u ∈ Rpos ∧ v ∈ Rposᶜ then 1 else 0) +
          (2 * pBar ^ 2 - pBar) * (if u ∈ Rposᶜ ∧ v ∈ Rpos then 1 else 0) := fun u v ↦ by
        by_cases hu : u ∈ Rpos <;> by_cases hv : v ∈ Rpos <;> simp [prob, hu, hv] <;> ring
      rw [hexp_eq, totalWeight_eq_sum, dicutWeight_eq_univ_sum D w Rpos Rposᶜ,
        dicutWeight_eq_univ_sum D w Rposᶜ Rpos]
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      rw [hpt u v]; split_ifs <;> ring
    have hid : (1 / 4 - pBar ^ 2) + 2 * pBar ^ 2 * θ + pBar * θ = lFun θ := by
      rw [lFun_of_lt hθ_ge]
      have hp : 2 * (1 - 2 * θ) * pBar = θ := mul_div_cancel₀ θ (by linarith)
      apply mul_right_cancel₀ (show 4 * (1 - 2 * θ) ≠ 0 by linarith)
      have hrhs : (1 / 4 + θ ^ 2 / (4 * (1 - 2 * θ))) * (4 * (1 - 2 * θ)) =
          (1 - 2 * θ) + θ ^ 2 := by
        rw [add_mul, div_mul_cancel₀ _ (by linarith)]; ring
      rw [hrhs]
      generalize hp_eq : pBar = p at hp ⊢
      linear_combination -(2 * (1 - 2 * θ) * p - θ) * hp
    have hRpos_eq : dicutWeight D w Rpos Rposᶜ =
        θ * totalWeight D w + dicutWeight D w Rposᶜ Rpos := by linarith
    have hexp_lb : lFun θ * totalWeight D w ≤ ∑ X : Finset V, cutProb X * dicutWeight D w X Xᶜ := by
      rw [← hid, hexp_decomp, hRpos_eq]
      have : 0 ≤ 4 * pBar ^ 2 * dicutWeight D w Rposᶜ Rpos :=
        mul_nonneg (by positivity) (dicutWeight_nonneg hw Rposᶜ Rpos)
      linarith
    exact hexp_lb.trans hexp_le_mac

end LowerBound

/-! ### Constrained Maximization of the Quadratic Cut Function -/

section QuadCutFun

/-- Quadratic cut-weight function $g(x, y) = Q x y + x(k - x)/2 + y(k - y)/2$ parametrizing
directed cuts across two regular tournaments of order $k$ linked with arc weight $Q$. -/
noncomputable def quadCutFun (Q k x y : ℝ) : ℝ :=
  Q * x * y + x * (k - x) / 2 + y * (k - y) / 2

/-- Definitional expansion of `quadCutFun`. -/
lemma quadCutFun_def (Q k x y : ℝ) :
    quadCutFun Q k x y = Q * x * y + x * (k - x) / 2 + y * (k - y) / 2 := by rw [quadCutFun]

/-- Value of `quadCutFun Q k` at $(\frac{k}{2(1 - Q)}, \frac{k}{2(1 - Q)})$ whenever $Q \ne 1$. -/
theorem quadCutFun_opt_le_value {Q : ℝ} (hQ : Q ≠ 1) (k : ℝ) :
    quadCutFun Q k (k / (2 * (1 - Q))) (k / (2 * (1 - Q))) = k ^ 2 / (4 * (1 - Q)) := by
  rw [quadCutFun_def]; have : 1 - Q ≠ 0 := sub_ne_zero.mpr hQ.symm; grind

private lemma quadCutFun_opt_sub_eq {Q : ℝ} (hQ : Q ≠ 1) (k x y : ℝ) :
    k ^ 2 / (4 * (1 - Q)) - quadCutFun Q k x y =
      (1 - Q) / 2 * ((x - k / (2 * (1 - Q))) ^ 2 + (y - k / (2 * (1 - Q))) ^ 2) +
        Q / 2 * ((x - k / (2 * (1 - Q))) - (y - k / (2 * (1 - Q)))) ^ 2 := by
  rw [quadCutFun_def]; have : 1 - Q ≠ 0 := sub_ne_zero.mpr hQ.symm; grind

/-- For $0 \le Q \le 1/2$, $k > 0$, and $x, y \in \mathbb{R}$, `quadCutFun Q k x y` is bounded
above by $k^2 / (4(1 - Q))$ and the maximizer coordinate $k / (2(1 - Q))$ lies in $[0, k]$. -/
theorem quadCutFun_le_of_le_half {Q k : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 2) (hk : 0 < k)
    (x y : ℝ) :
    quadCutFun Q k x y ≤ k ^ 2 / (4 * (1 - Q)) ∧ k / (2 * (1 - Q)) ∈ Set.Icc 0 k := by
  have h1Q : 1 / 2 ≤ 1 - Q := by linarith
  refine ⟨?_, div_nonneg hk.le (by positivity), by rw [div_le_iff₀ (by positivity)]; nlinarith⟩
  have hdiff := quadCutFun_opt_sub_eq (by linarith : Q ≠ 1) k x y
  have : 0 ≤ (1 - Q) / 2 * ((x - k / (2 * (1 - Q))) ^ 2 + (y - k / (2 * (1 - Q))) ^ 2) +
      Q / 2 * ((x - k / (2 * (1 - Q))) - (y - k / (2 * (1 - Q)))) ^ 2 := by positivity
  linarith

/-- Complete maximization of $g(x, y) = Q x y + x(k - x)/2 + y(k - y)/2$ over $[0, k]^2$ in the
regime $0 < Q \le 1/2$: the unique maximum on $[0, k]^2$ is attained at
$x = y = \frac{k}{2(1 - Q)}$ with value $\frac{k^2}{4(1 - Q)}$. -/
theorem quadCutFun_max_of_le_half {Q k : ℝ} (hQ0 : 0 < Q) (hQ : Q ≤ 1 / 2) (hk : 0 < k) :
    k / (2 * (1 - Q)) ∈ Set.Icc 0 k ∧
      quadCutFun Q k (k / (2 * (1 - Q))) (k / (2 * (1 - Q))) = k ^ 2 / (4 * (1 - Q)) ∧
      (∀ x ∈ Set.Icc 0 k, ∀ y ∈ Set.Icc 0 k, quadCutFun Q k x y ≤ k ^ 2 / (4 * (1 - Q))) ∧
      (∀ x ∈ Set.Icc 0 k, ∀ y ∈ Set.Icc 0 k,
        quadCutFun Q k x y = k ^ 2 / (4 * (1 - Q)) ↔
          x = k / (2 * (1 - Q)) ∧ y = k / (2 * (1 - Q))) := by
  have h1Q : 0 < (1 - Q) / 2 := by linarith
  have hne : Q ≠ 1 := by linarith
  refine ⟨(quadCutFun_le_of_le_half hQ0.le hQ hk 0 0).2, quadCutFun_opt_le_value hne k,
    fun x _ y _ ↦ (quadCutFun_le_of_le_half hQ0.le hQ hk x y).1, fun x _ y _ ↦
      ⟨fun heq ↦ ?_, fun ⟨hxk, hyk⟩ ↦ by rw [hxk, hyk]; exact quadCutFun_opt_le_value hne k⟩⟩
  have hdiff := quadCutFun_opt_sub_eq hne k x y
  rw [heq, sub_self] at hdiff
  have : 0 ≤ Q / 2 * ((x - k / (2 * (1 - Q))) - (y - k / (2 * (1 - Q)))) ^ 2 := by positivity
  have : 0 ≤ (1 - Q) / 2 * ((x - k / (2 * (1 - Q))) ^ 2 + (y - k / (2 * (1 - Q))) ^ 2) := by
    positivity
  have hsum0 := (mul_eq_zero.mp (by linarith : (1 - Q) / 2 *
    ((x - k / (2 * (1 - Q))) ^ 2 + (y - k / (2 * (1 - Q))) ^ 2) = 0)).resolve_left h1Q.ne'
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))⟩

/-- Value of `quadCutFun Q k` at the upper corner $(k, k)$. -/
@[simp]
theorem quadCutFun_at_top (Q k : ℝ) : quadCutFun Q k k k = Q * k ^ 2 := by
  rw [quadCutFun_def]; ring

/-- For $Q > 1/2$, `quadCutFun Q k` is bounded above by $Q k^2$ on $[0, k]^2$, with equality if
and only if $x = k$ and $y = k$. -/
theorem quadCutFun_le_of_half_lt {Q k x y : ℝ} (hQ : 1 / 2 < Q)
    (hx : x ∈ Set.Icc 0 k) (hy : y ∈ Set.Icc 0 k) :
    quadCutFun Q k x y ≤ Q * k ^ 2 ∧ (quadCutFun Q k x y = Q * k ^ 2 ↔ x = k ∧ y = k) := by
  rcases hx with ⟨hx0, hxk⟩; rcases hy with ⟨hy0, hyk⟩
  have hax : 0 ≤ k - x := sub_nonneg.mpr hxk
  have hay : 0 ≤ k - y := sub_nonneg.mpr hyk
  have hQsub : 0 < Q - 1 / 2 := sub_pos.mpr hQ
  have hQpos : 0 < Q := by linarith
  have ht1 : 0 ≤ (Q - 1 / 2) * ((k - x) * y + (k - y) * x) := by positivity
  have ht2 : 0 ≤ (x - y) ^ 2 / 2 := by positivity
  have ht3 : 0 ≤ Q * (k - x) * (k - y) := by positivity
  have hident : Q * k ^ 2 - quadCutFun Q k x y =
      (Q - 1 / 2) * ((k - x) * y + (k - y) * x) + (x - y) ^ 2 / 2 + Q * (k - x) * (k - y) := by
    rw [quadCutFun_def]; ring
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨hxk', hyk'⟩ ↦ by rw [hxk', hyk']; simp⟩⟩
  rw [heq, sub_self] at hident
  have hxy : x = y := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  subst hxy
  have hkx_prod : Q * ((k - x) * (k - x)) = 0 := by rw [← mul_assoc]; linarith
  have hkx : x = k := by
    linarith [sq_eq_zero_iff.mp (show (k - x) ^ 2 = 0 by
      have := (mul_eq_zero.mp hkx_prod).resolve_left hQpos.ne'; nlinarith)]
  exact ⟨hkx, hkx⟩

/-- Complete maximization of $g(x, y) = Q x y + x(k - x)/2 + y(k - y)/2$ over $[0, k]^2$ for all
$Q > 1/2$: the unique maximum on $[0, k]^2$ is attained at $(k, k)$ with value $Q k^2$. -/
theorem quadCutFun_max_of_gt_half {Q k : ℝ} (hQ : 1 / 2 < Q) (hk : 0 < k) :
    k ∈ Set.Icc 0 k ∧ quadCutFun Q k k k = Q * k ^ 2 ∧
      (∀ x ∈ Set.Icc 0 k, ∀ y ∈ Set.Icc 0 k, quadCutFun Q k x y ≤ Q * k ^ 2) ∧
      (∀ x ∈ Set.Icc 0 k, ∀ y ∈ Set.Icc 0 k,
        quadCutFun Q k x y = Q * k ^ 2 ↔ x = k ∧ y = k) :=
  ⟨⟨hk.le, le_rfl⟩, quadCutFun_at_top Q k,
    fun _ hx _ hy ↦ (quadCutFun_le_of_half_lt hQ hx hy).1,
    fun _ hx _ hy ↦ (quadCutFun_le_of_half_lt hQ hx hy).2⟩

/-- Maximization of $g(x, y) = Q x y + x(k - x)/2 + y(k - y)/2$ over $[0, k]^2$ in the interval
$1/2 < Q < 1$: the unique maximum on $[0, k]^2$ is attained at $(k, k)$ with value $Q k^2$. -/
theorem quadCutFun_max_of_gt_half_lt_one {Q k : ℝ} (hQ : Q ∈ Set.Ioo (1 / 2) 1) (hk : 0 < k) :
    k ∈ Set.Icc 0 k ∧ quadCutFun Q k k k = Q * k ^ 2 ∧
      (∀ x ∈ Set.Icc 0 k, ∀ y ∈ Set.Icc 0 k, quadCutFun Q k x y ≤ Q * k ^ 2) ∧
      (∀ x ∈ Set.Icc 0 k, ∀ y ∈ Set.Icc 0 k,
        quadCutFun Q k x y = Q * k ^ 2 ↔ x = k ∧ y = k) :=
  quadCutFun_max_of_gt_half hQ.1 hk

end QuadCutFun

/-! ### Circulant Regular Tournaments and the Two-Tournament Extremal Family -/

section TwoTournamentFamily

/-- Circulant $m$-regular tournament on `Fin (2 * m + 1)`, with an arc from `i` to `j` iff
the cyclic forward distance `(j - i) mod (2 * m + 1)` lies in `{1, ..., m}`. -/
def circRegTournament (m : ℕ) : Digraph (Fin (2 * m + 1)) where
  Adj i j := (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ∈ Icc 1 m

@[simp]
theorem circRegTournament_adj (m : ℕ) (i j : Fin (2 * m + 1)) :
    (circRegTournament m).Adj i j ↔
      (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) ∈ Icc 1 m := by rw [circRegTournament]

/-- Decidable adjacency on `circRegTournament m`. -/
instance instDecidableRelCircRegTournamentAdj (m : ℕ) :
    DecidableRel (circRegTournament m).Adj :=
  fun i j ↦ decidable_of_iff _ (circRegTournament_adj m i j).symm

private lemma circDist_eq (m : ℕ) (i j : Fin (2 * m + 1)) :
    (j.1 + (2 * m + 1) - i.1) % (2 * m + 1) =
      if i.1 ≤ j.1 then j.1 - i.1 else j.1 + (2 * m + 1) - i.1 := by
  split_ifs with hij
  · rw [show j.1 + (2 * m + 1) - i.1 = (j.1 - i.1) + (2 * m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The circulant digraph `circRegTournament m` is a tournament on `Fin (2 * m + 1)`. -/
theorem isTournament_circRegTournament (m : ℕ) : (circRegTournament m).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [circRegTournament_adj, circDist_eq, mem_Icc]; split_ifs <;> omega
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    rw [circRegTournament_adj, circRegTournament_adj, circDist_eq m i j, circDist_eq m j i,
      mem_Icc, mem_Icc]
    split_ifs <;> omega

/-- Every vertex of `circRegTournament m` has outdegree `m`. -/
theorem outDegree_circRegTournament (m : ℕ) (i : Fin (2 * m + 1)) :
    (circRegTournament m).outDegree i = m := by
  rw [Digraph.outDegree_eq_card_filter]
  have hi_lt : i.1 < 2 * m + 1 := i.isLt
  have hbij : #(Icc 1 m) = #{w : Fin (2 * m + 1) | (circRegTournament m).Adj i w} := by
    refine card_bij
      (fun r hr ↦ (⟨if i.1 + r < 2 * m + 1 then i.1 + r else i.1 + r - (2 * m + 1),
        by rw [mem_Icc] at hr; split_ifs <;> omega⟩ : Fin (2 * m + 1)))
      (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun j hj ↦ ?_)
    · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
      rw [circRegTournament_adj, circDist_eq, mem_Icc]; rw [mem_Icc] at hr
      dsimp only; split_ifs <;> omega
    · have hval := congrArg Fin.val h
      dsimp only at hval; rw [mem_Icc] at hr₁ hr₂; split_ifs at hval <;> omega
    · rw [mem_filter] at hj; have hadj := hj.2; rw [circRegTournament_adj, circDist_eq] at hadj
      refine ⟨if i.1 ≤ j.1 then j.1 - i.1 else j.1 + (2 * m + 1) - i.1, hadj, ?_⟩
      ext; rw [mem_Icc] at hadj; dsimp only; split_ifs <;> omega
  rw [← hbij]; simp

/-- Every vertex of `circRegTournament m` has indegree `m`. -/
theorem inDegree_circRegTournament (m : ℕ) (i : Fin (2 * m + 1)) :
    (circRegTournament m).inDegree i = m := by
  have hsum := (isTournament_circRegTournament m).outDegree_add_inDegree i
  rw [outDegree_circRegTournament, Fintype.card_fin] at hsum; omega

/-- In the unit-weighted regular tournament `circRegTournament m`, every subset `S` of size `x`
sends $x (2m + 1 - x) / 2$ arcs to its complement. -/
theorem dicutWeight_circRegTournament_compl (m : ℕ) (S : Finset (Fin (2 * m + 1))) :
    dicutWeight (circRegTournament m) (fun _ _ ↦ 1) S Sᶜ =
      (#S : ℝ) * ((2 * m + 1 : ℝ) - (#S : ℝ)) / 2 := by
  have hdiff : dicutWeight (circRegTournament m) (fun _ _ ↦ 1) S Sᶜ -
      dicutWeight (circRegTournament m) (fun _ _ ↦ 1) Sᶜ S = 0 := by
    rw [← sum_imbalance_eq_dicutWeight_sub]; refine sum_eq_zero fun v _ ↦ ?_
    rw [imbalance_def, outWeight_eq_sum, inWeight_eq_sum]
    simp only [sum_boole, ← Digraph.outDegree_eq_card_filter, ← Digraph.inDegree_eq_card_filter,
      outDegree_circRegTournament, inDegree_circRegTournament, sub_self]
  have hsum : dicutWeight (circRegTournament m) (fun _ _ ↦ 1) S Sᶜ +
      dicutWeight (circRegTournament m) (fun _ _ ↦ 1) Sᶜ S =
        (#S : ℝ) * ((2 * m + 1 : ℝ) - (#S : ℝ)) := by
    rw [dicutWeight_eq_sum, dicutWeight_eq_sum, sum_comm (s := Sᶜ), ← sum_add_distrib]
    have hconst : ∀ u ∈ S,
        ((∑ v ∈ Sᶜ, if (circRegTournament m).Adj u v then (1 : ℝ) else 0) +
         ∑ v ∈ Sᶜ, if (circRegTournament m).Adj v u then (1 : ℝ) else 0) =
        ∑ v ∈ Sᶜ, (1 : ℝ) := fun u hu ↦ by
      rw [← sum_add_distrib]; refine sum_congr rfl fun v hv ↦ ?_
      have hne : u ≠ v := fun heq ↦ mem_compl.mp hv (heq ▸ hu)
      have ht := (isTournament_circRegTournament m).adj_iff_not_adj hne
      by_cases hadj : (circRegTournament m).Adj u v
      · simp only [hadj, ht.mp hadj, ite_true, ite_false, add_zero]
      · have hrev : (circRegTournament m).Adj v u := by by_contra hn; exact hadj (ht.mpr hn)
        simp only [hadj, hrev, ite_true, ite_false, zero_add]
    rw [sum_congr rfl hconst]
    simp only [sum_const, nsmul_eq_mul, mul_one, card_compl, Fintype.card_fin]
    rw [Nat.cast_sub (by simpa using S.card_le_univ)]; push_cast; ring
  linarith

private def twoTournamentSum (m : ℕ) : Digraph (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) where
  Adj u v := match u, v with
    | .inl a₁, .inl a₂ => (circRegTournament m).Adj a₁ a₂
    | .inr b₁, .inr b₂ => (circRegTournament m).Adj b₁ b₂
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False

private instance instDecidableRelTwoTournamentSumAdj (m : ℕ) :
    DecidableRel (twoTournamentSum m).Adj
  | .inl a₁, .inl a₂ => instDecidableRelCircRegTournamentAdj m a₁ a₂
  | .inr b₁, .inr b₂ => instDecidableRelCircRegTournamentAdj m b₁ b₂
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isFalse not_false

private lemma twoTournamentSum_adj_inl_inl (m : ℕ) (a₁ a₂ : Fin (2 * m + 1)) :
    (twoTournamentSum m).Adj (.inl a₁) (.inl a₂) ↔ (circRegTournament m).Adj a₁ a₂ := Iff.rfl
private lemma twoTournamentSum_adj_inr_inr (m : ℕ) (b₁ b₂ : Fin (2 * m + 1)) :
    (twoTournamentSum m).Adj (.inr b₁) (.inr b₂) ↔ (circRegTournament m).Adj b₁ b₂ := Iff.rfl
private lemma twoTournamentSum_adj_inl_inr (m : ℕ) (a b : Fin (2 * m + 1)) :
    (twoTournamentSum m).Adj (.inl a) (.inr b) ↔ True := Iff.rfl
private lemma twoTournamentSum_adj_inr_inl (m : ℕ) (b a : Fin (2 * m + 1)) :
    (twoTournamentSum m).Adj (.inr b) (.inl a) ↔ False := Iff.rfl

private def twoTournamentSumWeight (m : ℕ) (Q : ℝ) :
    (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) → (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) → ℝ
  | .inl _, .inr _ => Q
  | _, _ => 1

private def twoTournamentEquiv (m : ℕ) :
    (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) ≃ Fin (2 * (2 * m + 1)) :=
  finSumFinEquiv.trans (finCongr (two_mul (2 * m + 1)).symm)

/-- Extremal digraph $D_k$ ($k = 2m + 1$) on `Fin (2 * (2 * m + 1))` formed by two vertex-disjoint
copies of `circRegTournament m` together with all $k^2$ directed arcs from the first tournament
to the second. -/
def twoTournamentDigraph (m : ℕ) : Digraph (Fin (2 * (2 * m + 1))) :=
  (twoTournamentSum m).mapEquiv (twoTournamentEquiv m)

/-- Arc-weight assignment on `twoTournamentDigraph m` giving weight `1` to arcs inside each copy of
`circRegTournament m` and weight `Q` to all arcs from the first copy to the second. -/
def twoTournamentWeight (m : ℕ) (Q : ℝ) :
    Fin (2 * (2 * m + 1)) → Fin (2 * (2 * m + 1)) → ℝ :=
  pushWeight (twoTournamentEquiv m) (twoTournamentSumWeight m Q)

/-- Vertex set $A_k$ of the first regular tournament copy inside `twoTournamentDigraph m`. -/
def leftTournamentFinset (m : ℕ) : Finset (Fin (2 * (2 * m + 1))) :=
  univ.map ⟨fun a ↦ twoTournamentEquiv m (.inl a),
    (twoTournamentEquiv m).injective.comp Sum.inl_injective⟩

/-- Vertex set $B_k$ of the second regular tournament copy inside `twoTournamentDigraph m`. -/
def rightTournamentFinset (m : ℕ) : Finset (Fin (2 * (2 * m + 1))) :=
  univ.map ⟨fun b ↦ twoTournamentEquiv m (.inr b),
    (twoTournamentEquiv m).injective.comp Sum.inr_injective⟩

/-- The two-tournament digraph `twoTournamentDigraph m` is loopless. -/
theorem isLoopless_twoTournamentDigraph (m : ℕ) : (twoTournamentDigraph m).IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro v hadj; rw [twoTournamentDigraph] at hadj
  have h := (Digraph.mapEquiv_adj (twoTournamentSum m) (twoTournamentEquiv m) v v).mp hadj
  rcases hsym : (twoTournamentEquiv m).symm v with a | b <;> rw [hsym] at h <;>
    exact (isTournament_circRegTournament m).isLoopless.not_adj_self _ h

/-- For $Q \ge 0$, `twoTournamentWeight m Q` is nonnegative on all arcs of `twoTournamentDigraph m`.
-/
theorem isNonnegArcWeight_twoTournamentWeight (m : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    IsNonnegArcWeight (twoTournamentDigraph m) (twoTournamentWeight m Q) := by
  rw [twoTournamentDigraph, twoTournamentWeight]
  refine isNonnegArcWeight_mapEquiv (twoTournamentEquiv m) ?_
  rw [isNonnegArcWeight_iff]; rintro (a₁ | b₁) (a₂ | b₂) _ <;> simp [twoTournamentSumWeight, hQ]

private lemma outWeight_twoTournamentSum (m : ℕ) (Q : ℝ) :
    (∀ a, outWeight (twoTournamentSum m) (twoTournamentSumWeight m Q) (.inl a) =
      (m : ℝ) + (2 * m + 1 : ℝ) * Q) ∧
    (∀ b, outWeight (twoTournamentSum m) (twoTournamentSumWeight m Q) (.inr b) = (m : ℝ)) := by
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · rw [outWeight_eq_sum, Fintype.sum_sum_type]
    simp only [twoTournamentSum_adj_inl_inl, twoTournamentSum_adj_inl_inr, twoTournamentSumWeight,
      ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_boole, ← Digraph.outDegree_eq_card_filter, outDegree_circRegTournament]
    push_cast; ring
  · rw [outWeight_eq_sum, Fintype.sum_sum_type]
    simp only [twoTournamentSum_adj_inr_inl, twoTournamentSum_adj_inr_inr, twoTournamentSumWeight,
      ite_false, sum_const_zero, zero_add,
      sum_boole, ← Digraph.outDegree_eq_card_filter, outDegree_circRegTournament]

/-- Total arc weight $w(D_k) = k^2 - k + Q k^2$ of `twoTournamentDigraph m` with $k = 2m + 1$. -/
theorem totalWeight_twoTournamentDigraph (m : ℕ) (Q : ℝ) :
    totalWeight (twoTournamentDigraph m) (twoTournamentWeight m Q) =
      (2 * m + 1 : ℝ) ^ 2 - (2 * m + 1 : ℝ) + Q * (2 * m + 1 : ℝ) ^ 2 := by
  obtain ⟨hl, hr⟩ := outWeight_twoTournamentSum m Q
  rw [twoTournamentDigraph, twoTournamentWeight, totalWeight_mapEquiv, ← sum_outWeight,
    Fintype.sum_sum_type]
  simp only [hl, hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Positive vertex imbalance $r^+(D_k) = Q k^2$ of `twoTournamentDigraph m` ($k = 2m + 1$)
whenever $Q \ge 0$. -/
theorem rPlus_twoTournamentDigraph (m : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    rPlus (twoTournamentDigraph m) (twoTournamentWeight m Q) = Q * (2 * m + 1 : ℝ) ^ 2 := by
  obtain ⟨hol, hor⟩ := outWeight_twoTournamentSum m Q
  rw [twoTournamentDigraph, twoTournamentWeight, rPlus_mapEquiv, rPlus_def, Fintype.sum_sum_type]
  have hkQ : 0 ≤ (2 * m + 1 : ℝ) * Q := by positivity
  have h1 : ∀ a, max (imbalance (twoTournamentSum m) (twoTournamentSumWeight m Q) (.inl a)) 0 =
      (2 * m + 1 : ℝ) * Q := fun a ↦ by
    have hin : inWeight (twoTournamentSum m) (twoTournamentSumWeight m Q) (.inl a) = (m : ℝ) := by
      rw [inWeight_eq_sum, Fintype.sum_sum_type]
      simp only [twoTournamentSum_adj_inl_inl, twoTournamentSum_adj_inr_inl, twoTournamentSumWeight,
        ite_false, sum_const_zero, add_zero,
        sum_boole, ← Digraph.inDegree_eq_card_filter, inDegree_circRegTournament]
    rw [imbalance_def, hol, hin,
      show (m : ℝ) + (2 * m + 1 : ℝ) * Q - (m : ℝ) = (2 * m + 1 : ℝ) * Q by ring, max_eq_left hkQ]
  have h2 : ∀ b, max (imbalance (twoTournamentSum m) (twoTournamentSumWeight m Q) (.inr b)) 0 =
      0 := fun b ↦ by
    have hin : inWeight (twoTournamentSum m) (twoTournamentSumWeight m Q) (.inr b) =
        (2 * m + 1 : ℝ) * Q + (m : ℝ) := by
      rw [inWeight_eq_sum, Fintype.sum_sum_type]
      simp only [twoTournamentSum_adj_inl_inr, twoTournamentSum_adj_inr_inr, twoTournamentSumWeight,
        ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_boole, ← Digraph.inDegree_eq_card_filter, inDegree_circRegTournament]
      push_cast; ring
    rw [imbalance_def, hor, hin]; exact max_eq_right (by linarith)
  simp only [h1, h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

private lemma twoTournament_params {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    let k : ℝ := (2 * m + 1 : ℝ)
    let Q : ℝ := θ * (1 - 1 / k) / (1 - θ)
    0 ≤ Q ∧
      totalWeight (twoTournamentDigraph m) (twoTournamentWeight m Q) = k * (k - 1) / (1 - θ) ∧
      0 < totalWeight (twoTournamentDigraph m) (twoTournamentWeight m Q) ∧
      theta (twoTournamentDigraph m) (twoTournamentWeight m Q) = θ := by
  intro k Q
  have hk3 : (3 : ℝ) ≤ k := by dsimp [k]; norm_cast; omega
  have h1k : 0 < 1 - 1 / k := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hQ0 : 0 ≤ Q := div_nonneg (mul_nonneg hθ0 h1k.le) h1θ.le
  have hk0 : k ≠ 0 := by linarith
  have h1θ0 : 1 - θ ≠ 0 := h1θ.ne'
  have hW : totalWeight (twoTournamentDigraph m) (twoTournamentWeight m Q) =
      k * (k - 1) / (1 - θ) := by
    rw [totalWeight_twoTournamentDigraph]
    change k ^ 2 - k + (θ * (1 - 1 / k) / (1 - θ)) * k ^ 2 = k * (k - 1) / (1 - θ)
    field_simp [hk0, h1θ0]; ring
  have hW_pos : 0 < totalWeight (twoTournamentDigraph m) (twoTournamentWeight m Q) :=
    hW.symm ▸ div_pos (by nlinarith) h1θ
  refine ⟨hQ0, hW, hW_pos, ?_⟩
  rw [theta_def, rPlus_twoTournamentDigraph m hQ0, hW]
  change (θ * (1 - 1 / k) / (1 - θ)) * k ^ 2 / (k * (k - 1) / (1 - θ)) = θ
  have hk1 : k - 1 ≠ 0 := by linarith
  field_simp [hk0, hk1, h1θ0]

/-- Relative imbalance $\theta(D_k) = \theta$ of `twoTournamentDigraph m` for $m \ge 1$,
$0 \le \theta < 1$, and $Q = \theta (1 - 1 / (2m + 1)) / (1 - \theta)$. -/
theorem theta_twoTournamentDigraph {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    theta (twoTournamentDigraph m)
        (twoTournamentWeight m (θ * (1 - 1 / (2 * m + 1 : ℝ)) / (1 - θ))) = θ :=
  (twoTournament_params hm hθ0 hθ1).2.2.2

private lemma sum_finset_sum_type {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X : Finset (α ⊕ β)) (f : α ⊕ β → ℝ) :
    ∑ u ∈ X, f u = (∑ a ∈ univ.filter (fun a ↦ Sum.inl a ∈ X), f (.inl a)) +
      (∑ b ∈ univ.filter (fun b ↦ Sum.inr b ∈ X), f (.inr b)) := by
  rw [show X = univ.filter (· ∈ X) by ext; simp, sum_filter, Fintype.sum_sum_type]
  simp only [mem_filter, mem_univ, true_and, sum_filter]

/-- Cut weight of any directed cut $(X, X^c)$ in `twoTournamentDigraph m` in terms of
$x = |X \cap A_k|$ and $y = |X^c \cap B_k|$. -/
theorem dicutWeight_twoTournamentDigraph_compl (m : ℕ) (Q : ℝ)
    (X : Finset (Fin (2 * (2 * m + 1)))) :
    dicutWeight (twoTournamentDigraph m) (twoTournamentWeight m Q) X Xᶜ =
      quadCutFun Q (2 * m + 1 : ℝ) (#(X ∩ leftTournamentFinset m) : ℝ)
        (#(Xᶜ ∩ rightTournamentFinset m) : ℝ) := by
  let e := twoTournamentEquiv m
  let Y : Finset (Fin (2 * m + 1) ⊕ Fin (2 * m + 1)) := univ.filter (fun u ↦ e u ∈ X)
  have hYX : Y.map e.toEmbedding = X := by
    ext v; obtain ⟨u, rfl⟩ := e.surjective v; simp [Y]
  have hYXc : Yᶜ.map e.toEmbedding = Xᶜ := by
    ext v; obtain ⟨u, rfl⟩ := e.surjective v; simp [Y]
  have hd : dicutWeight (twoTournamentDigraph m) (twoTournamentWeight m Q) X Xᶜ =
      dicutWeight (twoTournamentSum m) (twoTournamentSumWeight m Q) Y Yᶜ := by
    rw [twoTournamentDigraph, twoTournamentWeight, ← dicutWeight_mapEquiv _ _ e Y Yᶜ, hYX, hYXc]
  let SA : Finset (Fin (2 * m + 1)) := univ.filter (fun a ↦ Sum.inl a ∈ Y)
  let SB : Finset (Fin (2 * m + 1)) := univ.filter (fun b ↦ Sum.inr b ∈ Yᶜ)
  have hcardA : #(X ∩ leftTournamentFinset m) = #SA := by
    rw [← card_map ⟨fun a ↦ e (.inl a), e.injective.comp Sum.inl_injective⟩]; congr 1; ext v
    simp only [leftTournamentFinset, SA, Y, mem_inter, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hv, a, ha⟩ ↦ ⟨a, ha.symm ▸ hv, ha⟩, fun ⟨a, ha, h⟩ ↦ ⟨h ▸ ha, a, h⟩⟩
  have hcardB : #(Xᶜ ∩ rightTournamentFinset m) = #SB := by
    rw [← card_map ⟨fun b ↦ e (.inr b), e.injective.comp Sum.inr_injective⟩]; congr 1; ext v
    simp only [rightTournamentFinset, SB, Y, mem_inter, mem_compl, mem_map, mem_filter, mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hv, b, hb⟩ ↦ ⟨b, hb.symm ▸ hv, hb⟩, fun ⟨b, hb, h⟩ ↦ ⟨h ▸ hb, b, h⟩⟩
  rw [hd, hcardA, hcardB, dicutWeight_eq_sum, sum_finset_sum_type]
  have hcomplA : univ.filter (fun a : Fin (2 * m + 1) ↦ Sum.inl a ∈ Yᶜ) = SAᶜ := by ext a; simp [SA]
  have hcomplB : univ.filter (fun b : Fin (2 * m + 1) ↦ Sum.inr b ∈ Y) = SBᶜ := by ext b; simp [SB]
  have hL : (∑ a ∈ SA, ∑ v ∈ Yᶜ, if (twoTournamentSum m).Adj (.inl a) v then
      twoTournamentSumWeight m Q (.inl a) v else 0) =
      (#SA : ℝ) * ((2 * m + 1 : ℝ) - (#SA : ℝ)) / 2 + Q * (#SA : ℝ) * (#SB : ℝ) := by
    simp_rw [sum_finset_sum_type Yᶜ]; rw [sum_add_distrib, hcomplA]
    simp only [twoTournamentSum_adj_inl_inl, twoTournamentSum_adj_inl_inr, twoTournamentSumWeight,
      ite_true, sum_const, nsmul_eq_mul, ← dicutWeight_eq_sum, dicutWeight_circRegTournament_compl]
    change _ + (#SA : ℝ) * ((#SB : ℝ) * Q) = _; ring
  have hR : (∑ b ∈ univ.filter (fun b ↦ Sum.inr b ∈ Y), ∑ v ∈ Yᶜ,
      if (twoTournamentSum m).Adj (.inr b) v then
        twoTournamentSumWeight m Q (.inr b) v else 0) =
      (#SB : ℝ) * ((2 * m + 1 : ℝ) - (#SB : ℝ)) / 2 := by
    rw [hcomplB]; simp_rw [sum_finset_sum_type Yᶜ]; rw [sum_add_distrib]
    simp only [twoTournamentSum_adj_inr_inl, twoTournamentSum_adj_inr_inr, twoTournamentSumWeight,
      ite_false, sum_const_zero, zero_add, ← dicutWeight_eq_sum]
    rw [show dicutWeight (circRegTournament m) (fun _ _ ↦ 1) SBᶜ SB =
        dicutWeight (circRegTournament m) (fun _ _ ↦ 1) SBᶜ SBᶜᶜ by rw [compl_compl],
      dicutWeight_circRegTournament_compl, card_compl, Fintype.card_fin,
      Nat.cast_sub (by simpa using SB.card_le_univ)]
    push_cast; ring
  rw [hL, hR, quadCutFun_def]; ring

private lemma twoTournament_inter_Icc (m : ℕ) (X : Finset (Fin (2 * (2 * m + 1)))) :
    (#(X ∩ leftTournamentFinset m) : ℝ) ∈ Set.Icc 0 (2 * m + 1 : ℝ) ∧
      (#(Xᶜ ∩ rightTournamentFinset m) : ℝ) ∈ Set.Icc 0 (2 * m + 1 : ℝ) := by
  have hL : #(leftTournamentFinset m) = 2 * m + 1 := by simp [leftTournamentFinset]
  have hR : #(rightTournamentFinset m) = 2 * m + 1 := by simp [rightTournamentFinset]
  exact ⟨⟨Nat.cast_nonneg _, by exact_mod_cast (card_le_card inter_subset_right).trans hL.le⟩,
    ⟨Nat.cast_nonneg _, by exact_mod_cast (card_le_card inter_subset_right).trans hR.le⟩⟩

private lemma mac_twoTournamentDigraph_eq_of_half_lt (m : ℕ) {Q : ℝ} (hQ : 1 / 2 < Q) :
    mac (twoTournamentDigraph m) (twoTournamentWeight m Q) = Q * (2 * m + 1 : ℝ) ^ 2 := by
  refine le_antisymm ?_ ?_
  · rw [mac_le_iff]; intro X; rw [dicutWeight_twoTournamentDigraph_compl]
    exact (quadCutFun_le_of_half_lt hQ (twoTournament_inter_Icc m X).1
      (twoTournament_inter_Icc m X).2).1
  · have hval : dicutWeight (twoTournamentDigraph m) (twoTournamentWeight m Q)
        (leftTournamentFinset m) (leftTournamentFinset m)ᶜ = Q * (2 * m + 1 : ℝ) ^ 2 := by
      have hsub : rightTournamentFinset m ⊆ (leftTournamentFinset m)ᶜ := by
        intro v hv; rw [mem_compl]; rcases mem_map.mp hv with ⟨b, _, rfl⟩
        rintro hvL; rcases mem_map.mp hvL with ⟨a, _, heq⟩
        exact Sum.inl_ne_inr ((twoTournamentEquiv m).injective heq)
      rw [dicutWeight_twoTournamentDigraph_compl, inter_self, inter_eq_right.mpr hsub]
      simp only [leftTournamentFinset, rightTournamentFinset, card_map, card_univ, Fintype.card_fin]
      push_cast; exact quadCutFun_at_top Q (2 * m + 1 : ℝ)
    exact hval ▸ dicutWeight_compl_le_mac _ _ (leftTournamentFinset m)

private lemma lFun_eq_sq_div_of_le_one_third {θ : ℝ} (hθ : θ ≤ 1 / 3) :
    lFun θ = (1 - θ) ^ 2 / (4 * (1 - 2 * θ)) := by
  rcases hθ.lt_or_eq with hlt | rfl
  · rw [lFun_of_lt hlt]
    rw [div_add_div _ _ (by norm_num) (by linarith),
      div_eq_div_iff (by linarith) (by linarith)]
    ring
  · rw [lFun_one_third]; norm_num

/-- For every $\theta \in [0, 1/3]$ and every $\varepsilon > 0$, there exists a finite loopless
weighted digraph $D$ with positive total weight and $\theta(D) = \theta$ satisfying
$\mathrm{mac}(D) < w(D) \cdot (1 + \varepsilon) l(\theta)$. -/
theorem exists_digraph_mac_lt_one_add_eps_mul_lFun {θ ε : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 3) (hε : 0 < ε) :
    ∃ (n : ℕ) (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ),
      D.IsLoopless ∧ IsNonnegArcWeight D w ∧ 0 < totalWeight D w ∧
        theta D w = θ ∧ mac D w < totalWeight D w * ((1 + ε) * lFun θ) := by
  let m : ℕ := Nat.floor (1 / ε) + 1
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  set k : ℝ := (2 * m + 1 : ℝ)
  set Q : ℝ := θ * (1 - 1 / k) / (1 - θ)
  have hp := twoTournament_params hm hθ0 (by linarith)
  have hk3 : (3 : ℝ) ≤ k := by dsimp [k]; norm_cast; omega
  have h1θ : 0 < 1 - θ := by linarith
  have h12θ : 0 < 1 - 2 * θ := by linarith
  have hQ_half : Q ≤ 1 / 2 := by
    dsimp [Q]; rw [div_le_iff₀ h1θ]
    have hθk : 0 ≤ θ / k := div_nonneg hθ0 (by linarith)
    nlinarith [show θ * (1 - 1 / k) = θ - θ / k by ring]
  refine ⟨2 * (2 * m + 1), twoTournamentDigraph m, twoTournamentWeight m Q,
    isLoopless_twoTournamentDigraph m, isNonnegArcWeight_twoTournamentWeight m hp.1,
    hp.2.2.1, hp.2.2.2, ?_⟩
  have hmac : mac (twoTournamentDigraph m) (twoTournamentWeight m Q) ≤ k ^ 2 / (4 * (1 - Q)) := by
    rw [mac_le_iff]; intro X; rw [dicutWeight_twoTournamentDigraph_compl]
    exact (quadCutFun_le_of_le_half hp.1 hQ_half (by linarith) _ _).1
  have hub_le : k ^ 2 / (4 * (1 - Q)) ≤
      (k * (k - 1) / (1 - θ)) * (k / (k - 1) * lFun θ) := by
    rw [lFun_eq_sq_div_of_le_one_third hθ]
    have hk0 : k ≠ 0 := by linarith
    have hk1 : k - 1 ≠ 0 := by linarith
    have h1θ0 : 1 - θ ≠ 0 := h1θ.ne'
    have h120 : 1 - 2 * θ ≠ 0 := h12θ.ne'
    have hprod : (1 - θ) * (1 - Q) = 1 - 2 * θ + θ / k := by
      change (1 - θ) * (1 - θ * (1 - 1 / k) / (1 - θ)) = 1 - 2 * θ + θ / k
      field_simp [hk0, h1θ0]; ring
    have hrhs : (k * (k - 1) / (1 - θ)) * (k / (k - 1) * ((1 - θ) ^ 2 / (4 * (1 - 2 * θ)))) =
        k ^ 2 * (1 - θ) / (4 * (1 - 2 * θ)) := by field_simp [hk1, h1θ0, h120]
    rw [hrhs, div_le_div_iff₀ (by linarith) (by positivity)]
    have hθk : 0 ≤ θ / k := div_nonneg hθ0 (by linarith)
    nlinarith
  have hratio_lt : k / (k - 1) < 1 + ε := by
    have hm_gt : 1 / ε < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (1 / ε)
    have h1 : 1 < (k - 1) * ε := (div_lt_iff₀ hε).mp (hm_gt.trans_le (by dsimp [k]; linarith))
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hlFun_pos : 0 < lFun θ := by rw [lFun_eq_sq_div_of_le_one_third hθ]; positivity
  calc mac (twoTournamentDigraph m) (twoTournamentWeight m Q)
      ≤ k ^ 2 / (4 * (1 - Q)) := hmac
    _ ≤ (k * (k - 1) / (1 - θ)) * (k / (k - 1) * lFun θ) := hub_le
    _ < (k * (k - 1) / (1 - θ)) * ((1 + ε) * lFun θ) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hratio_lt hlFun_pos) (hp.2.1 ▸ hp.2.2.1)
    _ = totalWeight (twoTournamentDigraph m) (twoTournamentWeight m Q) * ((1 + ε) * lFun θ) := by
        rw [hp.2.1]

/-- For every $\theta \in (1/3, 1]$, there exists a finite loopless weighted digraph $D$ with
positive total weight and $\theta(D) = \theta$ attaining equality
$\mathrm{mac}(D) = \theta \cdot w(D) = l(\theta) \cdot w(D)$. -/
theorem exists_digraph_mac_eq_theta_mul_totalWeight {θ : ℝ} (hθ : 1 / 3 < θ) (hθ1 : θ ≤ 1) :
    ∃ (n : ℕ) (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ),
      D.IsLoopless ∧ IsNonnegArcWeight D w ∧ 0 < totalWeight D w ∧
        theta D w = θ ∧ mac D w = θ * totalWeight D w ∧ mac D w = lFun θ * totalWeight D w := by
  have hlFun : lFun θ = θ := lFun_of_ge hθ.le
  rcases hθ1.lt_or_eq with hlt1 | rfl
  · let m : ℕ := Nat.floor (2 * θ / (3 * θ - 1)) + 1
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    set k : ℝ := (2 * m + 1 : ℝ)
    set Q : ℝ := θ * (1 - 1 / k) / (1 - θ)
    have hp := twoTournament_params hm (by linarith) hlt1
    have hk3 : (3 : ℝ) ≤ k := by dsimp [k]; norm_cast; omega
    have hm_gt : 2 * θ / (3 * θ - 1) < (m : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one (2 * θ / (3 * θ - 1))
    have hk_gt : 2 * θ / (3 * θ - 1) < k :=
      hm_gt.trans (by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) m])
    have hQ_gt : 1 / 2 < Q := by
      dsimp [Q]; rw [lt_div_iff₀ (sub_pos.mpr hlt1)]
      have hmul : 2 * θ < (3 * θ - 1) * k := by
        linarith [(div_lt_iff₀ (show 0 < 3 * θ - 1 by linarith)).mp hk_gt]
      have hk1 : θ * (1 - 1 / k) = θ * (k - 1) / k := by
        have hk0 : k ≠ 0 := by linarith
        field_simp
      rw [hk1, lt_div_iff₀ (by linarith)]; linarith
    have hmac_eq : mac (twoTournamentDigraph m) (twoTournamentWeight m Q) =
        θ * totalWeight (twoTournamentDigraph m) (twoTournamentWeight m Q) := by
      have hr : rPlus (twoTournamentDigraph m) (twoTournamentWeight m Q) =
          θ * totalWeight (twoTournamentDigraph m) (twoTournamentWeight m Q) := by
        have hθ_eq := hp.2.2.2; rw [theta_def, div_eq_iff hp.2.2.1.ne'] at hθ_eq; exact hθ_eq
      rw [mac_twoTournamentDigraph_eq_of_half_lt m hQ_gt, ← rPlus_twoTournamentDigraph m hp.1, hr]
    exact ⟨2 * (2 * m + 1), twoTournamentDigraph m, twoTournamentWeight m Q,
      isLoopless_twoTournamentDigraph m, isNonnegArcWeight_twoTournamentWeight m hp.1,
      hp.2.2.1, hp.2.2.2, hmac_eq, by rw [hlFun, hmac_eq]⟩
  · let D1 : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    let w1 : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    have hdec : DecidableRel D1.Adj := fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))
    have hloop1 : D1.IsLoopless := by
      rw [Digraph.isLoopless_iff]; rintro v ⟨rfl, h⟩; exact Fin.zero_ne_one h
    have hw1 : IsNonnegArcWeight D1 w1 := isNonnegArcWeight_iff.mpr fun _ _ _ ↦ zero_le_one
    have hW1 : totalWeight D1 w1 = 1 := by
      rw [totalWeight_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [D1, w1]
    have hr1 : rPlus D1 w1 = 1 := by
      rw [rPlus_def, Fin.sum_univ_two, imbalance_def, imbalance_def]
      simp only [outWeight_eq_sum, inWeight_eq_sum, Fin.sum_univ_two, D1, w1]; norm_num
    have hmac1 : mac D1 w1 = 1 := by
      refine le_antisymm (hW1 ▸ mac_le_totalWeight hw1) ?_
      have hd : dicutWeight D1 w1 {0} ({0}ᶜ : Finset (Fin 2)) = 1 := by
        rw [dicutWeight_eq_univ_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [D1, w1]
      exact hd ▸ dicutWeight_compl_le_mac D1 w1 {0}
    exact ⟨2, D1, w1, hloop1, hw1, by linarith, by rw [theta_def, hr1, hW1, div_one],
      by rw [hmac1, hW1, mul_one], by rw [hmac1, hlFun, hW1, mul_one]⟩

end TwoTournamentFamily

/-! ### Exact Determination of the Extremal Function $f(\theta)$ -/

section ExtremalFunction

/-- For every $\theta \in [0, 1]$, the extremal directed-cut ratio $f(\theta)$ equals $l(\theta)$.
-/
theorem fTheta_eq_lFun {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : fTheta θ = lFun θ := by
  rw [fTheta_def]
  let S : Set ℝ := {g : ℝ | ∀ (n : ℕ) (D : Digraph (Fin n)) (w : Fin n → Fin n → ℝ),
    D.IsLoopless → IsNonnegArcWeight D w → 0 < totalWeight D w → theta D w = θ →
      g * totalWeight D w ≤ mac D w}
  have hl_mem : lFun θ ∈ S :=
    fun _ D w hloop hw _ hθ ↦ hθ ▸ lFun_theta_mul_totalWeight_le_mac hloop hw
  have hub : ∀ g ∈ S, g ≤ lFun θ := by
    intro g hg
    by_cases hgt3 : 1 / 3 < θ
    · obtain ⟨n, D, w, hloop, hw, hW, hθ, _, hmac⟩ :=
        exists_digraph_mac_eq_theta_mul_totalWeight hgt3 h1
      exact le_of_mul_le_mul_right ((hg n D w hloop hw hW hθ).trans_eq hmac) hW
    · push Not at hgt3; by_contra hlt; push Not at hlt
      have hl_pos : 0 < lFun θ := by
        rw [lFun_eq_sq_div_of_le_one_third hgt3]
        have h1θ : 0 < 1 - θ := by linarith
        have h12θ : 0 < 1 - 2 * θ := by linarith
        positivity
      obtain ⟨n, D, w, hloop, hw, hW, hθ, hmac_lt⟩ :=
        exists_digraph_mac_lt_one_add_eps_mul_lFun h0 hgt3 (div_pos (sub_pos.mpr hlt) hl_pos)
      have hle := hg n D w hloop hw hW hθ
      have h1ε : (1 + (g - lFun θ) / lFun θ) * lFun θ = g := by
        have : lFun θ ≠ 0 := hl_pos.ne'; grind
      rw [h1ε, mul_comm] at hmac_lt; linarith
  exact le_antisymm (csSup_le ⟨lFun θ, hl_mem⟩ hub) (le_csSup ⟨lFun θ, hub⟩ hl_mem)

/-- At $\theta = 0$, the extremal directed-cut ratio equals $f(0) = 1/4$. -/
@[simp]
theorem fTheta_zero : fTheta 0 = 1 / 4 := by
  rw [fTheta_eq_lFun le_rfl zero_le_one, lFun_zero]

/-- At the transition threshold $\theta = 1/3$, the extremal directed-cut ratio equals
$f(1/3) = 1/3$. -/
theorem fTheta_one_third : fTheta (1 / 3) = 1 / 3 := by
  rw [fTheta_eq_lFun (by norm_num) (by norm_num), lFun_one_third]

/-- At $\theta = 1$, the extremal directed-cut ratio equals $f(1) = 1$. -/
@[simp]
theorem fTheta_one : fTheta 1 = 1 := by
  rw [fTheta_eq_lFun zero_le_one le_rfl, lFun_of_ge (by norm_num)]

/-- The bound function $l(\theta)$ is continuous on $[0, 1]$. -/
theorem continuousOn_lFun : ContinuousOn lFun (Set.Icc 0 1) := by
  rw [(Set.Icc_union_Icc_eq_Icc (a := (0 : ℝ)) (b := 1 / 3) (c := 1) (by norm_num)
    (by norm_num)).symm]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine ContinuousOn.congr ?_ (fun θ hθ ↦ lFun_eq_sq_div_of_le_one_third hθ.2)
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦ ?_
    have : θ ≤ 1 / 3 := hθ.2; linarith
  · exact ContinuousOn.congr continuousOn_id fun _ hθ ↦ lFun_of_ge hθ.1

/-- The extremal directed-cut ratio $f(\theta)$ is continuous on $[0, 1]$. -/
theorem continuousOn_fTheta : ContinuousOn fTheta (Set.Icc 0 1) :=
  continuousOn_lFun.congr fun _ hθ ↦ fTheta_eq_lFun hθ.1 hθ.2

end ExtremalFunction

end Papers.arxiv_2304_10202
