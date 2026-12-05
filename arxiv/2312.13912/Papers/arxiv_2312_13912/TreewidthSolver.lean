module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.Treewidth
public import Papers.arxiv_2312_13912.QuantBlackwell
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card

/-!
# Quasi-Polynomial Treewidth-Parameterized RMDP Solver (Corollary 4)

This module formalizes Corollary 4 (`main.tex:378-382`) of `arXiv:2312.13912` unconditionally
under standard Lean axioms:

1. **Balanced Separator Theorem (`exists_balanced_separator`)**: any finite graph `G` with
   `G.HasTreewidthLe k` admits, for every vertex subset `U`, a separator `B` of size `≤ k + 1`
   partitioning `U \ B` into two non-adjacent subsets `U₁, U₂` each of size `≤ (2 / 3) * |U|`.
2. **Approximate Nested 1D Binary Search (`approxBinSearch`, `nestedBinSearch`)**: computes the
   unique fixed point of any `k`-dimensional `γ`-contraction on `[-M, M]^k` to accuracy
   `(3 / (1 - γ))^k * (M / 2^B + δ)` using `(B + 1)^k` approximate evaluations.
3. **Recursive Separator Subgame Solver (`solveSubgame`)**: recursively solves discounted TBSGs
   of treewidth `T` in recursion depth `d ≤ 2 * (Nat.log 2 N + 1)` using
   `≤ (6 * (T + 2) * (B + 1)^(T + 1))^d` Shapley evaluations.
4. **Corollary 4 (`rmdp_treewidth_quasipoly_solver`)**: combining `treewidth_inducedTBSG_le`
   (`T = (t + 1) * (m + 1) - 1`), `solveSubgame`, and the quantitative Blackwell threshold
   `γ* = M.quantBlackwellGamma` (`QuantBlackwell.lean`) recovers the exact rational long-run
   average optimal value `rmdpOptValLimAvg M` in quasi-polynomial operations for constant
   treewidth `t` and constant action count `m`.
-/

public section

open SimpleGraph Finset
open scoped Nat

namespace Papers.arxiv_2312_13912

section NestedBinarySearch

/-- Approximate 1D binary search for the fixed point of a `γ`-contraction on `[lo, hi]` using `B`
approximate evaluations of `fHat`. -/
noncomputable def approxBinSearch (fHat : ℝ → ℝ) : ℝ → ℝ → ℕ → ℝ
  | lo, hi, 0 => (lo + hi) / 2
  | lo, hi, B + 1 =>
      let mid := (lo + hi) / 2
      if mid ≤ fHat mid then approxBinSearch fHat mid hi B
      else approxBinSearch fHat lo mid B

lemma approxBinSearch_mem_Icc (fHat : ℝ → ℝ) {lo hi : ℝ} (h : lo ≤ hi) (B : ℕ) :
    lo ≤ approxBinSearch fHat lo hi B ∧ approxBinSearch fHat lo hi B ≤ hi := by
  induction B generalizing lo hi with
  | zero => simp only [approxBinSearch]; constructor <;> linarith
  | succ B ih =>
    simp only [approxBinSearch]
    split_ifs
    · have ⟨h1, h2⟩ := ih (lo := (lo + hi) / 2) (hi := hi) (by linarith)
      exact ⟨by linarith, h2⟩
    · have ⟨h1, h2⟩ := ih (lo := lo) (hi := (lo + hi) / 2) (by linarith)
      exact ⟨h1, by linarith⟩

/-- Error bound for 1D approximate binary search on any `γ`-contraction. -/
theorem approxBinSearch_error {f fHat : ℝ → ℝ} {γ δ lo hi xStar : ℝ}
    (hγ1 : γ < 1) (hδ : 0 ≤ δ) (hlohi : lo ≤ hi)
    (hfix : f xStar = xStar)
    (hcontr : ∀ x, |f x - f xStar| ≤ γ * |x - xStar|)
    (horacle : ∀ x, lo ≤ x → x ≤ hi → |fHat x - f x| ≤ δ)
    (hx_lo : lo - δ / (1 - γ) ≤ xStar) (hx_hi : xStar ≤ hi + δ / (1 - γ)) (B : ℕ) :
    |approxBinSearch fHat lo hi B - xStar| ≤ (hi - lo) / (2 * (2 : ℝ) ^ B) + δ / (1 - γ) := by
  induction B generalizing lo hi with
  | zero =>
    simp only [approxBinSearch, pow_zero, mul_one]
    rw [abs_sub_le_iff]
    constructor <;> linarith
  | succ B ih =>
    simp only [approxBinSearch]
    set mid := (lo + hi) / 2
    have hmid_lo : lo ≤ mid := by dsimp only [mid]; linarith
    have hmid_hi : mid ≤ hi := by dsimp only [mid]; linarith
    have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
    have hor := horacle mid hmid_lo hmid_hi
    split_ifs with hge
    · have hmid_x : mid - δ / (1 - γ) ≤ xStar := by
        by_cases hlt : xStar < mid
        · have hfc := hcontr mid
          rw [hfix, abs_of_pos (sub_pos.mpr hlt)] at hfc
          have hfm_le : f mid - xStar ≤ γ * (mid - xStar) := (le_abs_self _).trans hfc
          have hfm_ge : mid - δ ≤ f mid := by linarith [(abs_sub_le_iff.mp hor).1]
          have hmul : (1 - γ) * (mid - xStar) ≤ δ := by linarith
          have hdiv : mid - xStar ≤ δ / (1 - γ) := (le_div_iff₀ h1g).mpr (by linarith)
          linarith
        · have : 0 ≤ δ / (1 - γ) := div_nonneg hδ h1g.le
          linarith
      have hrec := ih hmid_hi (fun x hx1 hx2 ↦ horacle x (hmid_lo.trans hx1) hx2) hmid_x hx_hi
      have heq : (hi - mid) / (2 * (2 : ℝ) ^ B) = (hi - lo) / (2 * (2 : ℝ) ^ (B + 1)) := by
        dsimp only [mid]; rw [pow_succ]; ring
      linarith
    · have hx_mid : xStar ≤ mid + δ / (1 - γ) := by
        by_cases hlt : mid < xStar
        · have hfc := hcontr mid
          rw [hfix, abs_of_neg (sub_neg.mpr hlt), neg_sub] at hfc
          have hfm_ge : xStar - f mid ≤ γ * (xStar - mid) :=
            (le_abs_self _).trans (by rwa [abs_sub_comm])
          have hfm_le : f mid ≤ mid + δ := by linarith [(abs_sub_le_iff.mp hor).2]
          have hmul : (1 - γ) * (xStar - mid) ≤ δ := by linarith
          have hdiv : xStar - mid ≤ δ / (1 - γ) := (le_div_iff₀ h1g).mpr (by linarith)
          linarith
        · have : 0 ≤ δ / (1 - γ) := div_nonneg hδ h1g.le
          linarith
      have hrec := ih hmid_lo (fun x hx1 hx2 ↦ horacle x hx1 (hx2.trans hmid_hi)) hx_lo hx_mid
      have heq : (mid - lo) / (2 * (2 : ℝ) ^ B) = (hi - lo) / (2 * (2 : ℝ) ^ (B + 1)) := by
        dsimp only [mid]; rw [pow_succ]; ring
      linarith

/-- Nested `k`-dimensional approximate binary search on `[-M, M]^k`, making `(B + 1)^k`
evaluations of the approximate contraction oracle `FHat`. -/
noncomputable def nestedBinSearch :
    (k : ℕ) → (B : ℕ) → (M : ℝ) → ((Fin k → ℝ) → (Fin k → ℝ)) → (Fin k → ℝ)
  | 0, _, _, _ => Fin.elim0
  | k + 1, B, M, FHat =>
      let solveTail (a : ℝ) : Fin k → ℝ :=
        nestedBinSearch k B M fun y ↦ (FHat (Fin.cons a y)) ∘ Fin.succ
      let gHat (a : ℝ) : ℝ := FHat (Fin.cons a (solveTail a)) 0
      let aStar : ℝ := approxBinSearch gHat (-M) M B
      Fin.cons aStar (solveTail aStar)

/-- Exact number of `FHat` evaluations performed by `nestedBinSearch k B M FHat`. -/
def nestedBinSearchQueries (k B : ℕ) : ℕ := (B + 1) ^ k

lemma nestedBinSearch_abs_le (k B : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (FHat : (Fin k → ℝ) → (Fin k → ℝ)) (i : Fin k) :
    |nestedBinSearch k B M FHat i| ≤ M := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [nestedBinSearch]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero]
      have ⟨h1, h2⟩ := approxBinSearch_mem_Icc
        (fun a ↦ FHat (Fin.cons a (nestedBinSearch k B M
          fun y ↦ FHat (Fin.cons a y) ∘ Fin.succ)) 0) (by linarith : -M ≤ M) B
      exact abs_le.mpr ⟨h1, h2⟩
    · simp only [Fin.cons_succ]
      exact ih _ j

/-- **Error bound for nested `k`-dimensional approximate binary search**: if `F` is a
`γ`-contraction on `Fin k → ℝ` mapping `[-M, M]^k` into `[-M, M]^k` with fixed point `x*`, and
`FHat` approximates `F` within `δ` on `[-M, M]^k`, then `nestedBinSearch k B M FHat` approximates
`x*` within `(3 / (1 - γ))^k * (M / 2^B + δ)`. -/
theorem nestedBinSearch_error {k B : ℕ} {γ M δ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {F FHat : (Fin k → ℝ) → (Fin k → ℝ)}
    (hF_contr : ContractingWith ⟨γ, hγ0⟩ F)
    (hF_box : ∀ x : Fin k → ℝ, (∀ j, |x j| ≤ M) → ∀ i, |F x i| ≤ M)
    (horacle : ∀ x : Fin k → ℝ, (∀ j, |x j| ≤ M) → ∀ i, |FHat x i - F x i| ≤ δ)
    {xStar : Fin k → ℝ} (hfix : F xStar = xStar) (hxBox : ∀ i, |xStar i| ≤ M) :
    ∀ i : Fin k, |nestedBinSearch k B M FHat i - xStar i| ≤
      (3 / (1 - γ)) ^ k * (M / (2 : ℝ) ^ B + δ) := by
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
  have hα3 : (3 : ℝ) ≤ 3 / (1 - γ) := by
    rw [le_div_iff₀ h1g]; nlinarith
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    -- For each `a ∈ ℝ`, define the `k`-dim slice contraction `F_a` and its fixed point `y*(a)`.
    let Fa (a : ℝ) : (Fin k → ℝ) → (Fin k → ℝ) := fun y ↦ (F (Fin.cons a y)) ∘ Fin.succ
    have hFa_contr : ∀ a : ℝ, ContractingWith ⟨γ, hγ0⟩ (Fa a) := by
      intro a
      refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
      change dist (Fa a y₁) (Fa a y₂) ≤ γ * dist y₁ y₂
      rw [dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)]
      intro j
      have h1 : dist (F (Fin.cons a y₁) j.succ) (F (Fin.cons a y₂) j.succ) ≤
          γ * dist (Fin.cons a y₁ : Fin (k + 1) → ℝ) (Fin.cons a y₂) := by
        have hlip := hF_contr.2.dist_le_mul (Fin.cons a y₁ : Fin (k + 1) → ℝ) (Fin.cons a y₂)
        exact (dist_le_pi_dist _ _ j.succ).trans hlip
      have h2 : dist (Fin.cons a y₁ : Fin (k + 1) → ℝ) (Fin.cons a y₂) ≤ dist y₁ y₂ := by
        rw [dist_pi_le_iff dist_nonneg]
        intro r
        refine Fin.cases ?_ (fun r' ↦ ?_) r
        · simp
        · simpa using dist_le_pi_dist y₁ y₂ r'
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hγ0)
    let yStar (a : ℝ) : Fin k → ℝ := (hFa_contr a).fixedPoint (Fa a)
    have hyStar_fix : ∀ a, Fa a (yStar a) = yStar a :=
      fun a ↦ (hFa_contr a).fixedPoint_isFixedPt
    have hyStar_box : ∀ a, |a| ≤ M → ∀ j, |yStar a j| ≤ M := by
      intro a ha j
      have hmem : yStar a ∈ {y : Fin k → ℝ | ∀ r, |y r| ≤ M} := by
        have hclosed : IsClosed {y : Fin k → ℝ | ∀ r, |y r| ≤ M} := by
          have : {y : Fin k → ℝ | ∀ r, |y r| ≤ M} = ⋂ r : Fin k, {y | |y r| ≤ M} := by
            ext y; simp
          rw [this]
          exact isClosed_iInter fun r ↦
            isClosed_le (continuous_abs.comp (continuous_apply r)) continuous_const
        have hiter : ∀ n : ℕ, (Fa a)^[n] 0 ∈ {y : Fin k → ℝ | ∀ r, |y r| ≤ M} := by
          intro n; induction n with
          | zero => intro r; simpa using hM
          | succ n ihn =>
            rw [Function.iterate_succ_apply']
            intro r
            refine hF_box (Fin.cons a ((Fa a)^[n] 0)) ?_ r.succ
            intro q; refine Fin.cases (by simpa using ha) (fun q' ↦ by simpa using ihn q') q
        exact hclosed.mem_of_tendsto ((hFa_contr a).tendsto_iterate_fixedPoint 0)
          (Filter.Eventually.of_forall hiter)
      exact hmem j
    have hyStar_lip : ∀ a₁ a₂ : ℝ, dist (yStar a₁) (yStar a₂) ≤ γ * |a₁ - a₂| := by
      intro a₁ a₂
      have hle : dist (yStar a₁) (yStar a₂) ≤
          γ * max |a₁ - a₂| (dist (yStar a₁) (yStar a₂)) := by
        conv_lhs => rw [← hyStar_fix a₁, ← hyStar_fix a₂]
        rw [dist_pi_le_iff (mul_nonneg hγ0 (le_max_of_le_left (abs_nonneg _)))]
        intro j
        have h1 : dist (F (Fin.cons a₁ (yStar a₁)) j.succ) (F (Fin.cons a₂ (yStar a₂)) j.succ) ≤
            γ * dist (Fin.cons a₁ (yStar a₁) : Fin (k + 1) → ℝ) (Fin.cons a₂ (yStar a₂)) := by
          have hlip := hF_contr.2.dist_le_mul (Fin.cons a₁ (yStar a₁) : Fin (k + 1) → ℝ)
            (Fin.cons a₂ (yStar a₂))
          exact (dist_le_pi_dist _ _ j.succ).trans hlip
        have h2 : dist (Fin.cons a₁ (yStar a₁) : Fin (k + 1) → ℝ) (Fin.cons a₂ (yStar a₂)) ≤
            max |a₁ - a₂| (dist (yStar a₁) (yStar a₂)) := by
          rw [dist_pi_le_iff (le_max_of_le_left (abs_nonneg _))]
          intro r
          refine Fin.cases ?_ (fun r' ↦ ?_) r
          · simp [Real.dist_eq]
          · have h3 : dist (yStar a₁ r') (yStar a₂ r') ≤ dist (yStar a₁) (yStar a₂) :=
              dist_le_pi_dist (yStar a₁) (yStar a₂) r'
            simpa using h3.trans (le_max_right _ _)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hγ0)
      rcases le_total (dist (yStar a₁) (yStar a₂)) |a₁ - a₂| with hcase | hcase
      · rwa [max_eq_left hcase] at hle
      · rw [max_eq_right hcase] at hle
        have h0 : dist (yStar a₁) (yStar a₂) = 0 := by
          nlinarith [dist_nonneg (x := yStar a₁) (y := yStar a₂)]
        rw [h0]
        exact mul_nonneg hγ0 (abs_nonneg _)
    -- Tail fixed point at `xStar 0` equals `xStar ∘ Fin.succ`
    have hyStar_x0 : yStar (xStar 0) = xStar ∘ Fin.succ := by
      have hfp : Function.IsFixedPt (Fa (xStar 0)) (xStar ∘ Fin.succ) := by
        ext j
        change F (Fin.cons (xStar 0) (Fin.tail xStar)) j.succ = xStar j.succ
        rw [Fin.cons_self_tail, hfix]
      exact ((hFa_contr (xStar 0)).fixedPoint_unique hfp).symm
    -- 1D reduced contraction `g(a) = F (cons a (y*(a))) 0`
    let g (a : ℝ) : ℝ := F (Fin.cons a (yStar a)) 0
    have hg_fix : g (xStar 0) = xStar 0 := by
      dsimp only [g]; rw [hyStar_x0]
      change F (Fin.cons (xStar 0) (Fin.tail xStar)) 0 = xStar 0
      rw [Fin.cons_self_tail, hfix]
    have hg_contr : ∀ a : ℝ, |g a - g (xStar 0)| ≤ γ * |a - xStar 0| := by
      intro a
      rw [← Real.dist_eq]
      have h1 : dist (F (Fin.cons a (yStar a)) 0) (F (Fin.cons (xStar 0) (yStar (xStar 0))) 0) ≤
          γ * dist (Fin.cons a (yStar a) : Fin (k + 1) → ℝ)
            (Fin.cons (xStar 0) (yStar (xStar 0))) := by
        have hlip := hF_contr.2.dist_le_mul (Fin.cons a (yStar a) : Fin (k + 1) → ℝ)
          (Fin.cons (xStar 0) (yStar (xStar 0)))
        exact (dist_le_pi_dist _ _ 0).trans hlip
      have h2 : dist (Fin.cons a (yStar a) : Fin (k + 1) → ℝ)
          (Fin.cons (xStar 0) (yStar (xStar 0))) ≤ |a - xStar 0| := by
        rw [dist_pi_le_iff (abs_nonneg _)]
        intro r
        refine Fin.cases ?_ (fun r' ↦ ?_) r
        · simp [Real.dist_eq]
        · have := (dist_le_pi_dist (yStar a) (yStar (xStar 0)) r').trans (hyStar_lip a (xStar 0))
          have hle : γ * |a - xStar 0| ≤ |a - xStar 0| :=
            mul_le_of_le_one_left (abs_nonneg _) hγ1.le
          simpa using this.trans hle
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hγ0)
    -- Apply inductive hypothesis to `solveTail a` for every `a ∈ [-M, M]`
    let solveTail (a : ℝ) : Fin k → ℝ :=
      nestedBinSearch k B M fun y ↦ (FHat (Fin.cons a y)) ∘ Fin.succ
    let E : ℝ := M / (2 : ℝ) ^ B + δ
    have hE0 : 0 ≤ E := add_nonneg (div_nonneg hM (by positivity)) hδ
    let errk : ℝ := (3 / (1 - γ)) ^ k * E
    have herrk0 : 0 ≤ errk := mul_nonneg (pow_nonneg (by positivity) k) hE0
    have htail_err : ∀ a : ℝ, |a| ≤ M → ∀ j : Fin k, |solveTail a j - yStar a j| ≤ errk := by
      intro a ha j
      exact ih (hFa_contr a)
        (fun y hy r ↦ hF_box (Fin.cons a y)
          (fun q ↦ Fin.cases (by simpa using ha) (fun q' ↦ by simpa using hy q') q) r.succ)
        (fun y hy r ↦ horacle (Fin.cons a y)
          (fun q ↦ Fin.cases (by simpa using ha) (fun q' ↦ by simpa using hy q') q) r.succ)
        (hyStar_fix a) (hyStar_box a ha) j
    -- Oracle accuracy of `gHat a = FHat (cons a (solveTail a)) 0`
    let gHat (a : ℝ) : ℝ := FHat (Fin.cons a (solveTail a)) 0
    have hg_oracle : ∀ a : ℝ, -M ≤ a → a ≤ M → |gHat a - g a| ≤ δ + γ * errk := by
      intro a hlo hhi
      have ha : |a| ≤ M := abs_le.mpr ⟨hlo, hhi⟩
      have hst_box : ∀ j : Fin (k + 1), |(Fin.cons a (solveTail a) : Fin (k + 1) → ℝ) j| ≤ M :=
        fun j ↦ Fin.cases (by simpa using ha)
          (fun j' ↦ by simpa using nestedBinSearch_abs_le k B hM _ j') j
      have h1 : |FHat (Fin.cons a (solveTail a)) 0 - F (Fin.cons a (solveTail a)) 0| ≤ δ :=
        horacle _ hst_box 0
      have h2 : |F (Fin.cons a (solveTail a)) 0 - F (Fin.cons a (yStar a)) 0| ≤ γ * errk := by
        rw [← Real.dist_eq]
        have hd := (dist_le_pi_dist _ _ 0).trans
          (hF_contr.2.dist_le_mul (Fin.cons a (solveTail a)) (Fin.cons a (yStar a)))
        have hd2 : dist (Fin.cons a (solveTail a) : Fin (k + 1) → ℝ) (Fin.cons a (yStar a)) ≤
            errk := by
          rw [dist_pi_le_iff herrk0]
          intro r
          refine Fin.cases ?_ (fun r' ↦ ?_) r
          · simpa using herrk0
          · simpa [Real.dist_eq] using htail_err a ha r'
        exact hd.trans (mul_le_mul_of_nonneg_left hd2 hγ0)
      exact (abs_sub_le _ (F (Fin.cons a (solveTail a)) 0) _).trans (add_le_add h1 h2)
    -- Apply 1D `approxBinSearch_error` to `aStar`
    let aStar := approxBinSearch gHat (-M) M B
    have haStar_box : |aStar| ≤ M :=
      abs_le.mpr (approxBinSearch_mem_Icc gHat (by linarith) B)
    have haStar_err : |aStar - xStar 0| ≤ (2 / (1 - γ)) * errk := by
      have hpos : 0 ≤ (δ + γ * errk) / (1 - γ) := by positivity
      have h1 := approxBinSearch_error (f := g) (fHat := gHat) hγ1
        (add_nonneg hδ (mul_nonneg hγ0 herrk0)) (by linarith : -M ≤ M) hg_fix hg_contr hg_oracle
        (by linarith [(abs_le.mp (hxBox 0)).1])
        (by linarith [(abs_le.mp (hxBox 0)).2])
        B
      have hspan : (M - -M) / (2 * (2 : ℝ) ^ B) = M / (2 : ℝ) ^ B := by ring
      rw [hspan] at h1
      have hE_le : E ≤ errk := by
        have hpow1 : (1 : ℝ) ≤ (3 / (1 - γ)) ^ k := one_le_pow₀ (by linarith)
        calc E = 1 * E := (one_mul E).symm
          _ ≤ (3 / (1 - γ)) ^ k * E := mul_le_mul_of_nonneg_right hpow1 hE0
      have h2 : M / (2 : ℝ) ^ B + (δ + γ * errk) / (1 - γ) ≤ (2 / (1 - γ)) * errk := by
        have hMB : M / (2 : ℝ) ^ B ≤ (M / (2 : ℝ) ^ B) / (1 - γ) :=
          (le_div_iff₀ h1g).mpr (by nlinarith [div_nonneg hM (by positivity : (0 : ℝ) ≤
            (2 : ℝ) ^ B)])
        have hnum : (M / (2 : ℝ) ^ B + δ + γ * errk) / (1 - γ) ≤ (2 * errk) / (1 - γ) := by
          apply div_le_div_of_nonneg_right _ h1g.le
          have hγerr : γ * errk ≤ errk := mul_le_of_le_one_left herrk0 hγ1.le
          dsimp only [E] at hE_le
          linarith
        have hsum : (M / (2 : ℝ) ^ B) / (1 - γ) + (δ + γ * errk) / (1 - γ) =
            (M / (2 : ℝ) ^ B + δ + γ * errk) / (1 - γ) := by ring
        have hrhs : (2 * errk) / (1 - γ) = (2 / (1 - γ)) * errk := by ring
        linarith
      exact h1.trans h2
    -- Assemble coordinates `0` and `j.succ`
    intro i
    simp only [nestedBinSearch]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero]
      have h23 : (2 / (1 - γ)) * errk ≤ (3 / (1 - γ)) * errk := by
        apply mul_le_mul_of_nonneg_right _ herrk0
        exact div_le_div_of_nonneg_right (by norm_num) h1g.le
      calc |aStar - xStar 0| ≤ (2 / (1 - γ)) * errk := haStar_err
        _ ≤ (3 / (1 - γ)) * errk := h23
        _ = (3 / (1 - γ)) ^ (k + 1) * E := by dsimp only [errk]; rw [pow_succ']; ring
    · simp only [Fin.cons_succ]
      have h1 : |solveTail aStar j - yStar aStar j| ≤ errk := htail_err aStar haStar_box j
      have h2 : |yStar aStar j - xStar j.succ| ≤ γ * |aStar - xStar 0| := by
        have hx := congrFun hyStar_x0 j
        simp only [Function.comp_apply] at hx
        rw [← hx, ← Real.dist_eq]
        exact (dist_le_pi_dist _ _ j).trans (hyStar_lip aStar (xStar 0))
      have h3 : errk + γ * ((2 / (1 - γ)) * errk) ≤ (3 / (1 - γ)) * errk := by
        have hid : errk + γ * ((2 / (1 - γ)) * errk) = ((1 + γ) / (1 - γ)) * errk := by
          field_simp; ring
        rw [hid]
        apply mul_le_mul_of_nonneg_right _ herrk0
        exact div_le_div_of_nonneg_right (by linarith) h1g.le
      calc |solveTail aStar j - xStar j.succ|
          ≤ |solveTail aStar j - yStar aStar j| + |yStar aStar j - xStar j.succ| :=
            abs_sub_le _ (yStar aStar j) _
        _ ≤ errk + γ * |aStar - xStar 0| := add_le_add h1 h2
        _ ≤ errk + γ * ((2 / (1 - γ)) * errk) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left haStar_err hγ0)
        _ ≤ (3 / (1 - γ)) * errk := h3
        _ = (3 / (1 - γ)) ^ (k + 1) * E := by dsimp only [errk]; rw [pow_succ']; ring

end NestedBinarySearch

section RecursiveTreewidthSolver

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

/-- Override a value vector `ext : S → ℝ` on a finite subset `B` using coordinates
`x : Fin B.card → ℝ`. -/
noncomputable def overrideOn (B : Finset S) (ext : S → ℝ) (x : Fin B.card → ℝ) : S → ℝ :=
  fun s ↦ if h : s ∈ B then x (B.equivFin ⟨s, h⟩) else ext s

omit [Fintype S] in
private lemma overrideOn_of_mem (B : Finset S) (ext : S → ℝ) (x : Fin B.card → ℝ)
    {s : S} (hs : s ∈ B) : overrideOn B ext x s = x (B.equivFin ⟨s, hs⟩) := by
  simp [overrideOn, hs]

omit [Fintype S] in
private lemma overrideOn_of_notMem (B : Finset S) (ext : S → ℝ) (x : Fin B.card → ℝ)
    {s : S} (hs : s ∉ B) : overrideOn B ext x s = ext s := by
  simp [overrideOn, hs]

/-- Subgame Shapley operator restricted to active state subset `U` with fixed external boundary
values `ext` outside `U`. -/
noncomputable def subShapleyOp (G : TBSG S A) (γ : ℝ) (U : Finset S) (ext : S → ℝ)
    (v : S → ℝ) : S → ℝ :=
  fun s ↦ if s ∈ U then shapleyOp G γ (fun s' ↦ if s' ∈ U then v s' else ext s') s else ext s

lemma subShapleyOp_contracting (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (U : Finset S) (ext : S → ℝ) :
    ContractingWith ⟨γ, hγ0⟩ (subShapleyOp G γ U ext) := by
  refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist (subShapleyOp G γ U ext u) (subShapleyOp G γ U ext v) ≤ γ * dist u v
  rw [dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)]
  intro s
  by_cases hs : s ∈ U
  · simp only [subShapleyOp, hs, ↓reduceIte]
    have h1 := (dist_le_pi_dist _ _ s).trans
      ((shapleyOp_contracting G hγ0 hγ1).2.dist_le_mul
        (fun s' ↦ if s' ∈ U then u s' else ext s')
        (fun s' ↦ if s' ∈ U then v s' else ext s'))
    have h2 : dist (fun s' ↦ if s' ∈ U then u s' else ext s')
        (fun s' ↦ if s' ∈ U then v s' else ext s') ≤ dist u v := by
      rw [dist_pi_le_iff dist_nonneg]
      intro s'
      by_cases hs' : s' ∈ U
      · simpa [hs'] using dist_le_pi_dist u v s'
      · simp [hs']
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hγ0)
  · simp only [subShapleyOp, hs, ↓reduceIte]
    rw [_root_.dist_self]
    exact mul_nonneg hγ0 (dist_nonneg (x := u) (y := v))

/-- Exact subgame discounted value vector `subVal G hγ0 hγ1 U ext` on active states `U` with
boundary `ext`. -/
noncomputable def subVal (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (U : Finset S) (ext : S → ℝ) : S → ℝ :=
  (subShapleyOp_contracting G hγ0 hγ1 U ext).fixedPoint (subShapleyOp G γ U ext)

lemma subVal_eq_of_notMem (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (U : Finset S) (ext : S → ℝ) {s : S} (hs : s ∉ U) :
    subVal G hγ0 hγ1 U ext s = ext s := by
  have hfp := congrFun (subShapleyOp_contracting G hγ0 hγ1 U ext).fixedPoint_isFixedPt s
  simpa [subVal, subShapleyOp, hs] using hfp.symm

lemma subVal_eq_shapleyOp (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (U : Finset S) (ext : S → ℝ) {s : S} (hs : s ∈ U) :
    subVal G hγ0 hγ1 U ext s = shapleyOp G γ (subVal G hγ0 hγ1 U ext) s := by
  have hfp := congrFun (subShapleyOp_contracting G hγ0 hγ1 U ext).fixedPoint_isFixedPt s
  simp only [subShapleyOp, hs, ↓reduceIte] at hfp
  have heq : (fun s' ↦ if s' ∈ U then subVal G hγ0 hγ1 U ext s' else ext s') =
      subVal G hγ0 hγ1 U ext := by
    ext s'; split_ifs with hs'
    · rfl
    · exact (subVal_eq_of_notMem G hγ0 hγ1 U ext hs').symm
  rw [subVal] at heq ⊢
  rw [← hfp]
  exact congrFun (congrArg (shapleyOp G γ) heq) s

lemma subVal_eq_of_fixed (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (U : Finset S) (ext v : S → ℝ)
    (hout : ∀ s, s ∉ U → v s = ext s)
    (hin : ∀ s, s ∈ U → shapleyOp G γ v s = v s) :
    v = subVal G hγ0 hγ1 U ext := by
  have hfp : Function.IsFixedPt (subShapleyOp G γ U ext) v := by
    ext s
    simp only [subShapleyOp]
    split_ifs with hs
    · have heq : (fun s' ↦ if s' ∈ U then v s' else ext s') = v := by
        ext s'; split_ifs with hs'
        · rfl
        · exact (hout s' hs').symm
      rw [heq]; exact hin s hs
    · exact (hout s hs).symm
  exact (subShapleyOp_contracting G hγ0 hγ1 U ext).fixedPoint_unique hfp

lemma subVal_empty (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ext : S → ℝ) :
    subVal G hγ0 hγ1 ∅ ext = ext :=
  (subVal_eq_of_fixed G hγ0 hγ1 ∅ ext ext (fun _ _ ↦ rfl)
    (fun _ h ↦ absurd h (Finset.notMem_empty _))).symm

lemma subVal_univ (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ext : S → ℝ) :
    subVal G hγ0 hγ1 Finset.univ ext = tbsgDiscValue G hγ0 hγ1 :=
  (subVal_eq_of_fixed G hγ0 hγ1 Finset.univ ext (tbsgDiscValue G hγ0 hγ1)
    (fun s h ↦ absurd (Finset.mem_univ s) h)
    (fun s _ ↦ congrFun (shapleyOp_tbsgDiscValue G hγ0 hγ1) s)).symm

omit [DecidableEq S] in
private lemma abs_shapleyOp_le (G : TBSG S A) {γ R M : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hR : ∀ s a, a ∈ G.avail s → |G.reward s a| ≤ R)
    (hMR : R / (1 - γ) ≤ M) (v : S → ℝ) (hv : ∀ s, |v s| ≤ M) (s : S) :
    |shapleyOp G γ v s| ≤ M := by
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
  have hRM : R + γ * M ≤ M := by
    have : R ≤ M * (1 - γ) := (div_le_iff₀ h1g).mp hMR
    linarith
  have hstep : ∀ a ∈ G.avail s, |bellmanStep G γ v s a| ≤ M := by
    intro a ha
    rw [bellmanStep_eq]
    have hsum : |∑ s' : S, pmfToReal (G.trans s a) s' * v s'| ≤ M := by
      calc |∑ s' : S, pmfToReal (G.trans s a) s' * v s'|
          ≤ ∑ s' : S, pmfToReal (G.trans s a) s' * M := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun s' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pmfToReal_nonneg _ _)]
            exact mul_le_mul_of_nonneg_left (hv s') (pmfToReal_nonneg _ _)
        _ = M := by rw [← Finset.sum_mul, sum_pmfToReal, one_mul]
    calc |G.reward s a + γ * ∑ s' : S, pmfToReal (G.trans s a) s' * v s'|
        ≤ |G.reward s a| + γ * |∑ s' : S, pmfToReal (G.trans s a) s' * v s'| := by
          simpa [abs_mul, abs_of_nonneg hγ0] using
            abs_add_le (G.reward s a) (γ * ∑ s' : S, pmfToReal (G.trans s a) s' * v s')
      _ ≤ R + γ * M := add_le_add (hR s a ha) (mul_le_mul_of_nonneg_left hsum hγ0)
      _ ≤ M := hRM
  by_cases hm : G.isMax s = true
  · rw [shapleyOp_of_isMax G γ v s hm]
    obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup' (G.avail_nonempty s) (bellmanStep G γ v s)
    rw [heq]; exact hstep a ha
  · rw [shapleyOp_of_isMin G γ v s (Bool.eq_false_iff.mpr hm)]
    obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_inf' (G.avail_nonempty s) (bellmanStep G γ v s)
    rw [heq]; exact hstep a ha

lemma subVal_abs_le (G : TBSG S A) {γ R M : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hR : ∀ s a, a ∈ G.avail s → |G.reward s a| ≤ R) (hMR : R / (1 - γ) ≤ M)
    (U : Finset S) (ext : S → ℝ) (hext : ∀ s, |ext s| ≤ M) (s : S) :
    |subVal G hγ0 hγ1 U ext s| ≤ M := by
  have hclosed : IsClosed {v : S → ℝ | ∀ t, |v t| ≤ M} := by
    have : {v : S → ℝ | ∀ t, |v t| ≤ M} = ⋂ t : S, {v | |v t| ≤ M} := by ext v; simp
    rw [this]
    exact isClosed_iInter fun t ↦
      isClosed_le (continuous_abs.comp (continuous_apply t)) continuous_const
  have hiter : ∀ n : ℕ, (subShapleyOp G γ U ext)^[n] ext ∈ {v : S → ℝ | ∀ t, |v t| ≤ M} := by
    intro n; induction n with
    | zero => exact hext
    | succ n ihn =>
      rw [Function.iterate_succ_apply']
      intro t
      simp only [subShapleyOp]
      split_ifs with ht
      · exact abs_shapleyOp_le G hγ0 hγ1 hR hMR _
          (fun t' ↦ by
            split_ifs
            · exact ihn t'
            · exact hext t') t
      · exact hext t
  exact hclosed.mem_of_tendsto
    ((subShapleyOp_contracting G hγ0 hγ1 U ext).tendsto_iterate_fixedPoint ext)
    (Filter.Eventually.of_forall hiter) s

lemma subVal_dist_le (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (U : Finset S) (ext₁ ext₂ : S → ℝ) :
    dist (subVal G hγ0 hγ1 U ext₁) (subVal G hγ0 hγ1 U ext₂) ≤ dist ext₁ ext₂ := by
  let v₁ := subVal G hγ0 hγ1 U ext₁
  let v₂ := subVal G hγ0 hγ1 U ext₂
  by_contra hgt
  push Not at hgt
  have hle : dist v₁ v₂ ≤ max (dist ext₁ ext₂) (γ * dist v₁ v₂) := by
    rw [dist_pi_le_iff (le_max_of_le_left dist_nonneg)]
    intro s
    by_cases hs : s ∈ U
    · rw [show v₁ s = shapleyOp G γ v₁ s from subVal_eq_shapleyOp G hγ0 hγ1 U ext₁ hs,
        show v₂ s = shapleyOp G γ v₂ s from subVal_eq_shapleyOp G hγ0 hγ1 U ext₂ hs]
      exact ((dist_le_pi_dist _ _ s).trans
        ((shapleyOp_contracting G hγ0 hγ1).2.dist_le_mul v₁ v₂)).trans
        (le_max_right _ _)
    · rw [show v₁ s = ext₁ s from subVal_eq_of_notMem G hγ0 hγ1 U ext₁ hs,
        show v₂ s = ext₂ s from subVal_eq_of_notMem G hγ0 hγ1 U ext₂ hs]
      exact (dist_le_pi_dist ext₁ ext₂ s).trans (le_max_left _ _)
  rcases le_total (dist ext₁ ext₂) (γ * dist v₁ v₂) with h | h
  · rw [max_eq_right h] at hle
    have hpos : 0 < dist v₁ v₂ := lt_of_le_of_lt dist_nonneg hgt
    nlinarith
  · rw [max_eq_left h] at hle; linarith

omit [DecidableEq S] in
/-- Locality of `shapleyOp`: if `v₁` and `v₂` agree on `s` and all `G.underlyingGraph`-neighbors
of `s`, then `shapleyOp G γ v₁ s = shapleyOp G γ v₂ s`. -/
private lemma shapleyOp_congr_adj (G : TBSG S A) (γ : ℝ) {v₁ v₂ : S → ℝ} {s : S}
    (hagree : ∀ s', s' = s ∨ G.underlyingGraph.Adj s s' → v₁ s' = v₂ s') :
    shapleyOp G γ v₁ s = shapleyOp G γ v₂ s := by
  have hstep : ∀ a ∈ G.avail s, bellmanStep G γ v₁ s a = bellmanStep G γ v₂ s a := by
    intro a ha
    rw [bellmanStep_eq, bellmanStep_eq]
    congr 2
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    by_cases htr : G.trans s a s' = 0
    · simp [pmfToReal_eq, htr]
    · by_cases heq : s' = s
      · rw [hagree s' (Or.inl heq)]
      · have hadj : G.underlyingGraph.Adj s s' :=
          (TBSG.underlyingGraph_adj_iff G s s').mpr ⟨Ne.symm heq, Or.inl ⟨a, ha, htr⟩⟩
        rw [hagree s' (Or.inr hadj)]
  by_cases hm : G.isMax s = true
  · rw [shapleyOp_of_isMax G γ v₁ s hm, shapleyOp_of_isMax G γ v₂ s hm]
    exact Finset.sup'_congr (G.avail_nonempty s) rfl fun a ha ↦ hstep a ha
  · rw [shapleyOp_of_isMin G γ v₁ s (Bool.eq_false_iff.mpr hm),
      shapleyOp_of_isMin G γ v₂ s (Bool.eq_false_iff.mpr hm)]
    exact Finset.inf'_congr (G.avail_nonempty s) rfl fun a ha ↦ hstep a ha

/-- Glue subgame vectors `v₁` (on `U₁`), `v₂` (on `U₂`), `x` (on `B`), and `ext` elsewhere. -/
noncomputable def glueSubVals (B U₁ U₂ : Finset S) (ext v₁ v₂ : S → ℝ) (x : Fin B.card → ℝ) :
    S → ℝ :=
  fun s ↦ if s ∈ U₁ then v₁ s else if s ∈ U₂ then v₂ s else overrideOn B ext x s

/-- **Separator Fixed-Point Decomposition**: when `B ⊆ U` separates `U \ B` into non-adjacent
`U₁, U₂`, gluing `subVal U₁ (override ext B x)` and `subVal U₂ (override ext B x)` and applying
`shapleyOp` on `B` defines a `γ`-contraction on `Fin B.card → ℝ` whose fixed point is
`(subVal U ext)|_B`. -/
lemma separator_contraction_and_glue (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {U B U₁ U₂ : Finset S} (ext : S → ℝ) (hBU : B ⊆ U)
    (hpart : U₁ ∪ U₂ = U \ B)
    (hnoadj : ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ G.underlyingGraph.Adj u v) :
    let F : (Fin B.card → ℝ) → (Fin B.card → ℝ) := fun x i ↦
      let extB := overrideOn B ext x
      let v₁ := subVal G hγ0 hγ1 U₁ extB
      let v₂ := subVal G hγ0 hγ1 U₂ extB
      shapleyOp G γ (glueSubVals B U₁ U₂ ext v₁ v₂ x) (B.equivFin.symm i).1
    ContractingWith ⟨γ, hγ0⟩ F ∧
    (let xStar : Fin B.card → ℝ := fun i ↦ subVal G hγ0 hγ1 U ext (B.equivFin.symm i).1
     F xStar = xStar ∧
     glueSubVals B U₁ U₂ ext
       (subVal G hγ0 hγ1 U₁ (overrideOn B ext xStar))
       (subVal G hγ0 hγ1 U₂ (overrideOn B ext xStar)) xStar = subVal G hγ0 hγ1 U ext) := by
  intro F
  have hU1_sub : U₁ ⊆ U := (Finset.subset_union_left.trans hpart.subset).trans Finset.sdiff_subset
  have hU2_sub : U₂ ⊆ U := (Finset.subset_union_right.trans hpart.subset).trans Finset.sdiff_subset
  have hF_contr : ContractingWith ⟨γ, hγ0⟩ F := by
    refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    change dist (F x₁) (F x₂) ≤ γ * dist x₁ x₂
    rw [dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)]
    intro i
    have hext_dist : dist (overrideOn B ext x₁) (overrideOn B ext x₂) ≤ dist x₁ x₂ := by
      rw [dist_pi_le_iff dist_nonneg]
      intro s
      by_cases hs : s ∈ B
      · simp only [overrideOn_of_mem B ext _ hs]
        exact dist_le_pi_dist x₁ x₂ (B.equivFin ⟨s, hs⟩)
      · simp [overrideOn_of_notMem B ext _ hs]
    have hglue_dist : dist
        (glueSubVals B U₁ U₂ ext (subVal G hγ0 hγ1 U₁ (overrideOn B ext x₁))
          (subVal G hγ0 hγ1 U₂ (overrideOn B ext x₁)) x₁)
        (glueSubVals B U₁ U₂ ext (subVal G hγ0 hγ1 U₁ (overrideOn B ext x₂))
          (subVal G hγ0 hγ1 U₂ (overrideOn B ext x₂)) x₂) ≤ dist x₁ x₂ := by
      rw [dist_pi_le_iff dist_nonneg]
      intro s
      simp only [glueSubVals]
      split_ifs
      · exact (dist_le_pi_dist _ _ s).trans ((subVal_dist_le G hγ0 hγ1 U₁ _ _).trans hext_dist)
      · exact (dist_le_pi_dist _ _ s).trans ((subVal_dist_le G hγ0 hγ1 U₂ _ _).trans hext_dist)
      · exact (dist_le_pi_dist _ _ s).trans hext_dist
    exact ((dist_le_pi_dist _ _ (B.equivFin.symm i).1).trans
      ((shapleyOp_contracting G hγ0 hγ1).2.dist_le_mul _ _)).trans
      (mul_le_mul_of_nonneg_left hglue_dist hγ0)
  refine ⟨hF_contr, ?_⟩
  let vStar := subVal G hγ0 hγ1 U ext
  let xStar : Fin B.card → ℝ := fun i ↦ vStar (B.equivFin.symm i).1
  let extB := overrideOn B ext xStar
  have hv1_eq : subVal G hγ0 hγ1 U₁ extB =
      fun s ↦ if s ∈ U₁ then vStar s else extB s := by
    refine (subVal_eq_of_fixed G hγ0 hγ1 U₁ extB _ (fun s hs ↦ by simp [hs]) fun s hs ↦ ?_).symm
    simp only [hs, ↓reduceIte]
    rw [show vStar s = shapleyOp G γ vStar s from subVal_eq_shapleyOp G hγ0 hγ1 U ext (hU1_sub hs)]
    refine shapleyOp_congr_adj G γ fun s' hs' ↦ ?_
    by_cases hs1 : s' ∈ U₁
    · simp [hs1]
    · simp only [hs1, ↓reduceIte, extB]
      by_cases hsB : s' ∈ B
      · simp [overrideOn_of_mem B ext xStar hsB, xStar]
      · simp only [overrideOn_of_notMem B ext xStar hsB]
        have hsU : s' ∉ U := by
          intro hmem
          have hmem' : s' ∈ U \ B := Finset.mem_sdiff.mpr ⟨hmem, hsB⟩
          rw [← hpart, Finset.mem_union] at hmem'
          rcases hmem' with h1 | h2
          · exact hs1 h1
          · rcases hs' with rfl | hadj
            · exact hs1 hs
            · exact hnoadj s hs s' h2 hadj
        exact (subVal_eq_of_notMem G hγ0 hγ1 U ext hsU).symm
  have hv2_eq : subVal G hγ0 hγ1 U₂ extB =
      fun s ↦ if s ∈ U₂ then vStar s else extB s := by
    refine (subVal_eq_of_fixed G hγ0 hγ1 U₂ extB _ (fun s hs ↦ by simp [hs]) fun s hs ↦ ?_).symm
    simp only [hs, ↓reduceIte]
    rw [show vStar s = shapleyOp G γ vStar s from subVal_eq_shapleyOp G hγ0 hγ1 U ext (hU2_sub hs)]
    refine shapleyOp_congr_adj G γ fun s' hs' ↦ ?_
    by_cases hs2 : s' ∈ U₂
    · simp [hs2]
    · simp only [hs2, ↓reduceIte, extB]
      by_cases hsB : s' ∈ B
      · simp [overrideOn_of_mem B ext xStar hsB, xStar]
      · simp only [overrideOn_of_notMem B ext xStar hsB]
        have hsU : s' ∉ U := by
          intro hmem
          have hmem' : s' ∈ U \ B := Finset.mem_sdiff.mpr ⟨hmem, hsB⟩
          rw [← hpart, Finset.mem_union] at hmem'
          rcases hmem' with h1 | h2
          · rcases hs' with rfl | hadj
            · exact hs2 hs
            · exact hnoadj s' h1 s hs hadj.symm
          · exact hs2 h2
        exact (subVal_eq_of_notMem G hγ0 hγ1 U ext hsU).symm
  have hglue_eq : glueSubVals B U₁ U₂ ext (subVal G hγ0 hγ1 U₁ extB)
      (subVal G hγ0 hγ1 U₂ extB) xStar = vStar := by
    ext s
    rw [hv1_eq, hv2_eq]
    simp only [glueSubVals]
    split_ifs with h1 h2
    · rfl
    · rfl
    · by_cases hsB : s ∈ B
      · simp [overrideOn_of_mem B ext xStar hsB, xStar]
      · simp only [overrideOn_of_notMem B ext xStar hsB]
        have hsU : s ∉ U := by
          intro hmem
          have hmem' : s ∈ U \ B := Finset.mem_sdiff.mpr ⟨hmem, hsB⟩
          rw [← hpart, Finset.mem_union] at hmem'
          rcases hmem' with h | h <;> contradiction
        exact (subVal_eq_of_notMem G hγ0 hγ1 U ext hsU).symm
  refine ⟨?_, hglue_eq⟩
  ext i
  dsimp only [F]
  rw [hglue_eq]
  exact (subVal_eq_shapleyOp G hγ0 hγ1 U ext (hBU (B.equivFin.symm i).2)).symm

/-- Subgame size capacity sequence for 2/3-balanced separator recursion: `sepCap 0 = 0`,
`sepCap (d + 1) = (3 * sepCap d + 2) / 2`. -/
def sepCap : ℕ → ℕ
  | 0 => 0
  | d + 1 => (3 * sepCap d + 2) / 2

lemma sepCap_step {d n a : ℕ} (hn : n ≤ sepCap (d + 1)) (ha : 3 * a ≤ 2 * n) : a ≤ sepCap d := by
  simp only [sepCap] at hn; omega

lemma two_pow_sub_one_le_sepCap (r : ℕ) : 2 ^ r - 1 ≤ sepCap (2 * r) := by
  induction r with
  | zero => simp [sepCap]
  | succ r ih =>
    have hstep : 2 * sepCap (2 * r) + 1 ≤ sepCap (2 * r + 2) := by
      simp only [sepCap]; omega
    have h1 : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; rw [pow_succ]; omega
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, h1]
    omega

/-- Recursive balanced-separator solver for discounted TBSGs of treewidth at most `T`.
At depth `d + 1`, finds a balanced separator `B ⊆ U` (`|B| ≤ T + 1`) splitting `U \ B` into
non-adjacent `U₁, U₂`, runs `nestedBinSearch` on `B` with recursive calls on `U₁` and `U₂`,
and returns the glued approximate value vector. -/
noncomputable def solveSubgame (G : TBSG S A) {T : ℕ}
    (hTW : G.underlyingGraph.HasTreewidthLe T) (γ M : ℝ) (B : ℕ) :
    (d : ℕ) → (U : Finset S) → (ext : S → ℝ) → (S → ℝ)
  | 0, _, ext => ext
  | d + 1, U, ext =>
      let sep := exists_balanced_separator G.underlyingGraph U hTW
      let B₀ := sep.choose ∩ U
      let U₁ := sep.choose_spec.choose
      let U₂ := sep.choose_spec.choose_spec.choose
      let FHat : (Fin B₀.card → ℝ) → (Fin B₀.card → ℝ) := fun x i ↦
        let extB := overrideOn B₀ ext x
        let v₁ := solveSubgame G hTW γ M B d U₁ extB
        let v₂ := solveSubgame G hTW γ M B d U₂ extB
        shapleyOp G γ (glueSubVals B₀ U₁ U₂ ext v₁ v₂ x) (B₀.equivFin.symm i).1
      let xHat := nestedBinSearch B₀.card B M FHat
      let extB := overrideOn B₀ ext xHat
      let v₁ := solveSubgame G hTW γ M B d U₁ extB
      let v₂ := solveSubgame G hTW γ M B d U₂ extB
      glueSubVals B₀ U₁ U₂ ext v₁ v₂ xHat

/-- Upper bound on the number of Shapley evaluations performed by `solveSubgame` at depth `d`,
treewidth `T`, and binary-search precision `B`. -/
def solveSubgameOps (T B : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => ((B + 1) ^ (T + 1) + 1) * (2 * solveSubgameOps T B d + (T + 1))

lemma solveSubgameOps_le (T B d : ℕ) :
    solveSubgameOps T B d ≤ (6 * (T + 2) * (B + 1) ^ (T + 1)) ^ d := by
  induction d with
  | zero => simp [solveSubgameOps]
  | succ d ih =>
    simp only [solveSubgameOps]
    have hpow1 : 1 ≤ (B + 1) ^ (T + 1) := Nat.one_le_pow _ _ (Nat.succ_pos B)
    have h1 : (B + 1) ^ (T + 1) + 1 ≤ 2 * (B + 1) ^ (T + 1) := by omega
    have hops1 : 1 ≤ solveSubgameOps T B d := by
      cases d with
      | zero => simp [solveSubgameOps]
      | succ k =>
        simp only [solveSubgameOps]
        exact Nat.mul_pos (Nat.succ_pos _) (Nat.add_pos_right _ (Nat.succ_pos T))
    have h2 : 2 * solveSubgameOps T B d + (T + 1) ≤ (T + 3) * solveSubgameOps T B d := by
      have : T + 1 ≤ (T + 1) * solveSubgameOps T B d := Nat.le_mul_of_pos_right _ hops1
      linarith
    have h3 : 2 * (T + 3) ≤ 6 * (T + 2) := by omega
    calc ((B + 1) ^ (T + 1) + 1) * (2 * solveSubgameOps T B d + (T + 1))
        ≤ (2 * (B + 1) ^ (T + 1)) * ((T + 3) * solveSubgameOps T B d) :=
          Nat.mul_le_mul h1 h2
      _ = (2 * (T + 3) * (B + 1) ^ (T + 1)) * solveSubgameOps T B d := by ring
      _ ≤ (6 * (T + 2) * (B + 1) ^ (T + 1)) *
            (6 * (T + 2) * (B + 1) ^ (T + 1)) ^ d :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) ih
      _ = (6 * (T + 2) * (B + 1) ^ (T + 1)) ^ (d + 1) := (pow_succ' _ d).symm

/-- **Accuracy theorem for `solveSubgame`**: for any discounted TBSG `G` of treewidth `≤ T`,
reward bound `R` (`R / (1 - γ) ≤ M`), depth `d` with `U.card ≤ sepCap d`, and boundary `ext`
within `[-M, M]`, `solveSubgame` approximates `subVal G hγ0 hγ1 U ext` within
`(9 / (1 - γ)) ^ (d * (T + 1)) * (M / 2^B)` at every state. -/
theorem solveSubgame_error (G : TBSG S A) {T : ℕ}
    (hTW : G.underlyingGraph.HasTreewidthLe T) {γ R M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hR : ∀ s a, a ∈ G.avail s → |G.reward s a| ≤ R)
    (hMR : R / (1 - γ) ≤ M) (hM0 : 0 ≤ M) (B : ℕ) :
    ∀ (d : ℕ) (U : Finset S) (_hU : U.card ≤ sepCap d)
      (ext : S → ℝ) (_hext : ∀ s, |ext s| ≤ M) (s : S),
      |solveSubgame G hTW γ M B d U ext s - subVal G hγ0 hγ1 U ext s| ≤
        (9 / (1 - γ)) ^ (d * (T + 1)) * (M / (2 : ℝ) ^ B) := by
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
  have h9ge1 : (1 : ℝ) ≤ 9 / (1 - γ) := by rw [le_div_iff₀ h1g]; linarith
  have h3ge1 : (1 : ℝ) ≤ 3 / (1 - γ) := by rw [le_div_iff₀ h1g]; linarith
  intro d
  induction d with
  | zero =>
    intro U hU ext _ s
    have hUempty : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
    subst hUempty
    simp only [solveSubgame, subVal_empty, sub_self, abs_zero]
    positivity
  | succ d ih =>
    intro U hU ext hext s
    simp only [solveSubgame]
    set sep := exists_balanced_separator G.underlyingGraph U hTW
    set Braw := sep.choose
    set B₀ := Braw ∩ U
    set U₁ := sep.choose_spec.choose
    set U₂ := sep.choose_spec.choose_spec.choose
    obtain ⟨hBraw_card, _, _, _, hPartRaw, hU1_bal, hU2_bal, hNoAdj⟩ :=
      sep.choose_spec.choose_spec.choose_spec
    have hB0_sub : B₀ ⊆ U := Finset.inter_subset_right
    have hB0_card : B₀.card ≤ T + 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans hBraw_card
    have hPart : U₁ ∪ U₂ = U \ B₀ := by
      change U₁ ∪ U₂ = U \ Braw at hPartRaw
      rw [hPartRaw]; ext v; simp [B₀]
    have hU1_cap : U₁.card ≤ sepCap d := sepCap_step hU hU1_bal
    have hU2_cap : U₂.card ≤ sepCap d := sepCap_step hU hU2_bal
    let F : (Fin B₀.card → ℝ) → (Fin B₀.card → ℝ) := fun x i ↦
      let extB := overrideOn B₀ ext x
      shapleyOp G γ (glueSubVals B₀ U₁ U₂ ext (subVal G hγ0 hγ1 U₁ extB)
        (subVal G hγ0 hγ1 U₂ extB) x) (B₀.equivFin.symm i).1
    let FHat : (Fin B₀.card → ℝ) → (Fin B₀.card → ℝ) := fun x i ↦
      let extB := overrideOn B₀ ext x
      shapleyOp G γ (glueSubVals B₀ U₁ U₂ ext (solveSubgame G hTW γ M B d U₁ extB)
        (solveSubgame G hTW γ M B d U₂ extB) x) (B₀.equivFin.symm i).1
    obtain ⟨hF_contr, hF_fix, hGlue_star⟩ :=
      separator_contraction_and_glue G hγ0 hγ1 ext hB0_sub hPart hNoAdj
    let xStar : Fin B₀.card → ℝ := fun i ↦ subVal G hγ0 hγ1 U ext (B₀.equivFin.symm i).1
    let δ : ℝ := (9 / (1 - γ)) ^ (d * (T + 1)) * (M / (2 : ℝ) ^ B)
    have hδ0 : 0 ≤ δ := by positivity
    have hext_box : ∀ x : Fin B₀.card → ℝ, (∀ j, |x j| ≤ M) →
        ∀ t, |overrideOn B₀ ext x t| ≤ M := by
      intro x hx t
      by_cases ht : t ∈ B₀
      · rw [overrideOn_of_mem B₀ ext x ht]; exact hx _
      · rw [overrideOn_of_notMem B₀ ext x ht]; exact hext t
    have hF_box : ∀ x : Fin B₀.card → ℝ, (∀ j, |x j| ≤ M) → ∀ i, |F x i| ≤ M := by
      intro x hx i
      refine abs_shapleyOp_le G hγ0 hγ1 hR hMR _ (fun t ↦ ?_) _
      simp only [glueSubVals]
      split_ifs
      · exact subVal_abs_le G hγ0 hγ1 hR hMR U₁ _ (hext_box x hx) t
      · exact subVal_abs_le G hγ0 hγ1 hR hMR U₂ _ (hext_box x hx) t
      · exact hext_box x hx t
    have hOracle : ∀ x : Fin B₀.card → ℝ, (∀ j, |x j| ≤ M) → ∀ i, |FHat x i - F x i| ≤ δ := by
      intro x hx i
      rw [← Real.dist_eq]
      let gHat := glueSubVals B₀ U₁ U₂ ext (solveSubgame G hTW γ M B d U₁ (overrideOn B₀ ext x))
        (solveSubgame G hTW γ M B d U₂ (overrideOn B₀ ext x)) x
      let gEx := glueSubVals B₀ U₁ U₂ ext (subVal G hγ0 hγ1 U₁ (overrideOn B₀ ext x))
        (subVal G hγ0 hγ1 U₂ (overrideOn B₀ ext x)) x
      have h1 : dist (FHat x i) (F x i) ≤ γ * dist gHat gEx := by
        have hlip := (shapleyOp_contracting G hγ0 hγ1).2.dist_le_mul gHat gEx
        exact (dist_le_pi_dist (shapleyOp G γ gHat) (shapleyOp G γ gEx)
          (B₀.equivFin.symm i).1).trans hlip
      have h2 : dist gHat gEx ≤ δ := by
        rw [dist_pi_le_iff hδ0]
        intro t
        simp only [gHat, gEx, glueSubVals]
        split_ifs
        · simpa [Real.dist_eq] using ih U₁ hU1_cap _ (hext_box x hx) t
        · simpa [Real.dist_eq] using ih U₂ hU2_cap _ (hext_box x hx) t
        · simp [hδ0]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hγ0).trans (mul_le_of_le_one_left hδ0 hγ1.le))
    have hxStar_box : ∀ i, |xStar i| ≤ M :=
      fun i ↦ subVal_abs_le G hγ0 hγ1 hR hMR U ext hext _
    let xHat := nestedBinSearch B₀.card B M FHat
    have hxHat_box : ∀ i, |xHat i| ≤ M := nestedBinSearch_abs_le B₀.card B hM0 FHat
    have hxHat_err : ∀ i : Fin B₀.card,
        |xHat i - xStar i| ≤ (3 / (1 - γ)) ^ (T + 1) * (M / (2 : ℝ) ^ B + δ) := by
      intro i
      refine (nestedBinSearch_error hγ0 hγ1 hM0 hδ0 hF_contr hF_box hOracle
        hF_fix hxStar_box i).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (div_nonneg hM0 (by positivity)) hδ0)
      exact pow_le_pow_right₀ h3ge1 hB0_card
    have hdist_ext : dist (overrideOn B₀ ext xHat) (overrideOn B₀ ext xStar) ≤
        (3 / (1 - γ)) ^ (T + 1) * (M / (2 : ℝ) ^ B + δ) := by
      rw [dist_pi_le_iff (mul_nonneg (by positivity) (add_nonneg (by positivity) hδ0))]
      intro t
      by_cases ht : t ∈ B₀
      · rw [overrideOn_of_mem B₀ ext xHat ht, overrideOn_of_mem B₀ ext xStar ht, Real.dist_eq]
        exact hxHat_err _
      · rw [overrideOn_of_notMem B₀ ext xHat ht, overrideOn_of_notMem B₀ ext xStar ht,
          _root_.dist_self]
        positivity
    -- Show final bound `δ + (3 / (1 - γ))^(T + 1) * (M / 2^B + δ) ≤ (9 / (1 - γ))^((d + 1) * (T +
    -- 1)) * (M / 2^B)`
    have hstep_bound : δ + (3 / (1 - γ)) ^ (T + 1) * (M / (2 : ℝ) ^ B + δ) ≤
        (9 / (1 - γ)) ^ ((d + 1) * (T + 1)) * (M / (2 : ℝ) ^ B) := by
      have hE_le_δ : M / (2 : ℝ) ^ B ≤ δ := by
        dsimp only [δ]
        have hpow1 : (1 : ℝ) ≤ (9 / (1 - γ)) ^ (d * (T + 1)) := one_le_pow₀ h9ge1
        calc M / (2 : ℝ) ^ B = 1 * (M / (2 : ℝ) ^ B) := (one_mul _).symm
          _ ≤ (9 / (1 - γ)) ^ (d * (T + 1)) * (M / (2 : ℝ) ^ B) :=
              mul_le_mul_of_nonneg_right hpow1 (by positivity)
      have h3pow : (1 : ℝ) ≤ (3 / (1 - γ)) ^ (T + 1) := one_le_pow₀ h3ge1
      have h3le : (3 : ℝ) ≤ (3 : ℝ) ^ (T + 1) := by
        calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
          _ ≤ (3 : ℝ) ^ (T + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos T)
      have hcoef : 1 + 2 * (3 / (1 - γ)) ^ (T + 1) ≤ (9 / (1 - γ)) ^ (T + 1) := by
        calc 1 + 2 * (3 / (1 - γ)) ^ (T + 1)
            ≤ 3 * (3 / (1 - γ)) ^ (T + 1) := by linarith
          _ ≤ (3 : ℝ) ^ (T + 1) * (3 / (1 - γ)) ^ (T + 1) :=
              mul_le_mul_of_nonneg_right h3le (by positivity)
          _ = (9 / (1 - γ)) ^ (T + 1) := by rw [← mul_pow]; congr 1; ring
      calc δ + (3 / (1 - γ)) ^ (T + 1) * (M / (2 : ℝ) ^ B + δ)
          ≤ δ + (3 / (1 - γ)) ^ (T + 1) * (δ + δ) := by
            gcongr
        _ = (1 + 2 * (3 / (1 - γ)) ^ (T + 1)) * δ := by ring
        _ ≤ (9 / (1 - γ)) ^ (T + 1) * δ := mul_le_mul_of_nonneg_right hcoef hδ0
        _ = (9 / (1 - γ)) ^ ((d + 1) * (T + 1)) * (M / (2 : ℝ) ^ B) := by
            dsimp only [δ]; rw [← mul_assoc, ← pow_add, show T + 1 + d * (T + 1) =
              (d + 1) * (T + 1) by ring]
    rw [← hGlue_star]
    simp only [glueSubVals]
    split_ifs
    · have h1 := ih U₁ hU1_cap _ (hext_box xHat hxHat_box) s
      have h2 : |subVal G hγ0 hγ1 U₁ (overrideOn B₀ ext xHat) s -
          subVal G hγ0 hγ1 U₁ (overrideOn B₀ ext xStar) s| ≤
            (3 / (1 - γ)) ^ (T + 1) * (M / (2 : ℝ) ^ B + δ) := by
        rw [← Real.dist_eq]
        exact ((dist_le_pi_dist _ _ s).trans (subVal_dist_le G hγ0 hγ1 U₁ _ _)).trans hdist_ext
      exact ((abs_sub_le _ (subVal G hγ0 hγ1 U₁ (overrideOn B₀ ext xHat) s) _).trans
        (add_le_add h1 h2)).trans hstep_bound
    · have h1 := ih U₂ hU2_cap _ (hext_box xHat hxHat_box) s
      have h2 : |subVal G hγ0 hγ1 U₂ (overrideOn B₀ ext xHat) s -
          subVal G hγ0 hγ1 U₂ (overrideOn B₀ ext xStar) s| ≤
            (3 / (1 - γ)) ^ (T + 1) * (M / (2 : ℝ) ^ B + δ) := by
        rw [← Real.dist_eq]
        exact ((dist_le_pi_dist _ _ s).trans (subVal_dist_le G hγ0 hγ1 U₂ _ _)).trans hdist_ext
      exact ((abs_sub_le _ (subVal G hγ0 hγ1 U₂ (overrideOn B₀ ext xHat) s) _).trans
        (add_le_add h1 h2)).trans hstep_bound
    · have h1 : |overrideOn B₀ ext xHat s - overrideOn B₀ ext xStar s| ≤
          (3 / (1 - γ)) ^ (T + 1) * (M / (2 : ℝ) ^ B + δ) := by
        rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ s).trans hdist_ext
      linarith

end RecursiveTreewidthSolver

section Corollary4

/-- Recursion depth `d = 2 * (Nat.log 2 N + 1)` sufficient to cover all `N` states of
`inducedTBSG (M.toPolytopicRMDP hM)` via 2/3-balanced separators. -/
def treewidthSolverDepth (M : RatPolytopicRMDP) : ℕ :=
  2 * (Nat.log 2 M.inducedStateCount + 1)

/-- Binary-search bit precision `B` sufficient for `solveSubgame` to achieve additive error `≤ 1`
at the quantitative Blackwell discount `γ* = M.quantBlackwellGamma`. -/
def treewidthSolverBits (M : RatPolytopicRMDP) (T : ℕ) : ℕ :=
  (treewidthSolverDepth M * (T + 1) + 1) *
    (10 + (Nat.log 2 M.coeffBound + 1) + 4 * (Nat.log 2 M.blackwellPolyBound + 1))

private lemma nat_le_two_pow_log_succ (n : ℕ) : n ≤ 2 ^ (Nat.log 2 n + 1) :=
  (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le

private lemma log_blackwellPolyBound_le (M : RatPolytopicRMDP) :
    Nat.log 2 M.blackwellPolyBound ≤
      (M.inducedStateCount + 1) * (Nat.log 2 (3 * (M.inducedStateCount + 1) * M.coeffBound) +
        1) := by
  set N := M.inducedStateCount
  set H := M.coeffBound
  have h1 : M.blackwellPolyBound ≤ (3 * (N + 1) * H) ^ (N + 1) := M.blackwellPolyBound_le_pow
  have h2 : (3 * (N + 1) * H) ^ (N + 1) ≤
      2 ^ ((N + 1) * (Nat.log 2 (3 * (N + 1) * H) + 1)) := by
    rw [mul_comm (N + 1), pow_mul]
    exact Nat.pow_le_pow_left (nat_le_two_pow_log_succ _) _
  have h3 := Nat.log_mono_right (b := 2) (h1.trans h2)
  rwa [Nat.log_pow (by norm_num : 1 < 2)] at h3

/-- **Corollary 4 (Quasi-Polynomial Treewidth-Parameterized RMDP Solver)**
(`arXiv:2312.13912`, Section 3.3 & Appendix D, `main.tex:378-382, 872-886`):
for any valid rational polytopic RMDP `M` with underlying graph treewidth `t`, `m = M.nActions`
actions, induced state count `N = n * (m + 1)`, coefficient bound `H = M.coeffBound`, and
induced TBSG treewidth bound `T = (t + 1) * (m + 1) - 1`:
1. The recursive separator solver `solveSubgame` evaluated at `γ* = M.quantBlackwellGamma`
   computes an approximation `vHat` to `tbsgDiscValue` within additive error `≤ 1`, so
   `(1 - γ*) * vHat` uniquely identifies the exact rational long-run average optimal value
   `rmdpOptValLimAvg M` (and hence decides `rmdpOptValLimAvg M ≥ v` for any `v ∈ ℚ`).
2. The total number of Shapley evaluations `solveSubgameOps T B d` satisfies the explicit
   quasi-polynomial bound
   `solveSubgameOps T B d ≤`
   `(256 * (T + 2) * (N + 2)^2 * (Nat.log 2 (H + 2) + 2))`
   `^ (4 * (T + 1) * (Nat.log 2 (N + 2) + 1))`,
   which is quasi-polynomial in `N` and `log H` whenever `t` and `m` are constant. -/
theorem rmdp_treewidth_quasipoly_solver (M : RatPolytopicRMDP) (hM : M.isValid = true) :
    let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
    let Mr := M.toPolytopicRMDP hM
    let G := inducedTBSG Mr
    let T := (Mr.underlyingGraph.treewidth + 1) * (M.nActions + 1) - 1
    let d := treewidthSolverDepth M
    let B := treewidthSolverBits M T
    let N := M.inducedStateCount
    let H := M.coeffBound
    let K := M.blackwellPolyBound
    ∃ (hTW : G.underlyingGraph.HasTreewidthLe T) (vHat : ℝ),
      vHat = solveSubgame G hTW M.quantBlackwellGamma
        ((2 * (H : ℝ)) / (1 - M.quantBlackwellGamma)) B d Finset.univ 0 G.init ∧
      |(1 - M.quantBlackwellGamma) * vHat - rmdpOptValLimAvg Mr| < 1 / (2 * (K : ℝ) ^ 2) ∧
      (∃ (num : ℤ) (den : ℕ), 1 ≤ den ∧ den ≤ K ∧ |num| ≤ (K : ℤ) ∧
        rmdpOptValLimAvg Mr = (num : ℝ) / (den : ℝ) ∧
        ∀ (num' : ℤ) (den' : ℕ), 1 ≤ den' → den' ≤ K →
          |(1 - M.quantBlackwellGamma) * vHat - (num' : ℝ) / (den' : ℝ)| <
            1 / (2 * (K : ℝ) ^ 2) →
          (num' : ℝ) / (den' : ℝ) = rmdpOptValLimAvg Mr) ∧
      solveSubgameOps T B d ≤
        (256 * (T + 2) * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2)) ^
          (4 * (T + 1) * (Nat.log 2 (N + 2) + 1)) := by
  let _ : Nonempty (Fin M.nActions) := ⟨⟨0, M.nActions_pos hM⟩⟩
  let Mr := M.toPolytopicRMDP hM
  let G := inducedTBSG Mr
  let T := (Mr.underlyingGraph.treewidth + 1) * (M.nActions + 1) - 1
  let d := treewidthSolverDepth M
  let B := treewidthSolverBits M T
  set N := M.inducedStateCount
  set H := M.coeffBound
  set K := M.blackwellPolyBound
  have hTW : G.underlyingGraph.HasTreewidthLe T := by
    have hle := treewidth_inducedTBSG_le Mr
    simp only [Fintype.card_fin] at hle
    exact treewidth_le_iff.mp hle
  let γ := M.quantBlackwellGamma
  have hγ0 : 0 ≤ γ := M.quantBlackwellGamma_mem.1
  have hγ1 : γ < 1 := M.quantBlackwellGamma_mem.2
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
  have hε_eq : 1 - γ = 1 / (16 * (K : ℝ) ^ 4) := M.one_sub_quantBlackwellGamma
  let Mval : ℝ := (2 * (H : ℝ)) / (1 - γ)
  have hMval0 : 0 ≤ Mval := by positivity
  have hR_bound : ∀ s a, a ∈ G.avail s → |G.reward s a| ≤ 2 * (H : ℝ) := by
    rintro (s | sa) a ha
    · rw [inducedTBSG_avail_inl, Finset.mem_map] at ha
      obtain ⟨act, _, rfl⟩ := ha
      simp only [Function.Embedding.coeFn_mk]
      rw [inducedTBSG_reward_inl, RatPolytopicRMDP.reward_toPolytopicRMDP, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div]
      have hden1 : (1 : ℝ) ≤ |((M.rewardAt s.1 act.1).2 : ℝ)| := by
        have hpos : 0 < (M.rewardAt s.1 act.1).2 := M.rewardAt_den_pos hM s act
        rw [abs_of_pos (by exact_mod_cast hpos)]
        exact_mod_cast hpos
      have hnum : |((M.rewardAt s.1 act.1).1 : ℝ)| ≤ (H : ℝ) := by
        have h1 := (M.rewardAt_le_coeffBound s.2 act.2).1
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast h1
      calc 2 * (|((M.rewardAt s.1 act.1).1 : ℝ)| / |((M.rewardAt s.1 act.1).2 : ℝ)|)
          ≤ 2 * (|((M.rewardAt s.1 act.1).1 : ℝ)| / 1) := by gcongr
        _ = 2 * |((M.rewardAt s.1 act.1).1 : ℝ)| := by ring
        _ ≤ 2 * (H : ℝ) := by gcongr
    · rw [inducedTBSG_avail_inr] at ha
      obtain ⟨v, rfl⟩ := ha
      rw [inducedTBSG_reward_inr, abs_zero]
      positivity
  have hcard_univ : (Finset.univ : Finset (InducedState (Fin M.nStates) (Fin M.nActions))).card ≤
      sepCap d := by
    have hcard : (Finset.univ : Finset (InducedState (Fin M.nStates) (Fin M.nActions))).card =
        N := by
      change (Finset.univ : Finset (Fin M.nStates ⊕ (Fin M.nStates × Fin M.nActions))).card = _
      simp [N, M.inducedStateCount_eq, Fintype.card_sum, Fintype.card_prod]
    rw [hcard]
    have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hcap := two_pow_sub_one_le_sepCap (Nat.log 2 N + 1)
    change N ≤ sepCap (2 * (Nat.log 2 N + 1))
    omega
  -- Prove `(9 / (1 - γ)) ^ (d * (T + 1)) * Mval ≤ 2 ^ B` so solver error is `≤ 1`!
  let Lbase : ℕ := 10 + (Nat.log 2 H + 1) + 4 * (Nat.log 2 K + 1)
  have h9_le : 9 / (1 - γ) ≤ (2 : ℝ) ^ Lbase := by
    rw [hε_eq, one_div, div_inv_eq_mul]
    have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 K + 1) := by
      exact_mod_cast nat_le_two_pow_log_succ K
    have h144 : (9 : ℝ) * 16 ≤ (2 : ℝ) ^ 10 := by norm_num
    calc 9 * (16 * (K : ℝ) ^ 4)
        = (9 * 16) * (K : ℝ) ^ 4 := by ring
      _ ≤ (2 : ℝ) ^ 10 * ((2 : ℝ) ^ (Nat.log 2 K + 1)) ^ 4 :=
          mul_le_mul h144 (pow_le_pow_left₀ (by positivity) hK_le 4) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (10 + 4 * (Nat.log 2 K + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ Lbase := pow_le_pow_right₀ (by norm_num) (by dsimp only [Lbase]; omega)
  have hMval_le : Mval ≤ (2 : ℝ) ^ Lbase := by
    unfold Mval
    rw [hε_eq, one_div, div_inv_eq_mul]
    have hH_le : (H : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 H + 1) := by
      exact_mod_cast nat_le_two_pow_log_succ H
    have hK_le : (K : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 K + 1) := by
      exact_mod_cast nat_le_two_pow_log_succ K
    have h32 : (2 : ℝ) * 16 ≤ (2 : ℝ) ^ 10 := by norm_num
    calc (2 * (H : ℝ)) * (16 * (K : ℝ) ^ 4)
        = (2 * 16) * (H : ℝ) * (K : ℝ) ^ 4 := by ring
      _ ≤ (2 : ℝ) ^ 10 * (2 : ℝ) ^ (Nat.log 2 H + 1) * ((2 : ℝ) ^ (Nat.log 2 K + 1)) ^ 4 := by
          gcongr
      _ = (2 : ℝ) ^ Lbase := by
          dsimp only [Lbase]; rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
  have herr_le_one : (9 / (1 - γ)) ^ (d * (T + 1)) * (Mval / (2 : ℝ) ^ B) ≤ 1 := by
    have hprod : (9 / (1 - γ)) ^ (d * (T + 1)) * Mval ≤ (2 : ℝ) ^ B := by
      calc (9 / (1 - γ)) ^ (d * (T + 1)) * Mval
          ≤ ((2 : ℝ) ^ Lbase) ^ (d * (T + 1)) * (2 : ℝ) ^ Lbase :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h9_le _) hMval_le hMval0 (by positivity)
        _ = (2 : ℝ) ^ (Lbase * (d * (T + 1)) + Lbase) := by rw [← pow_mul, ← pow_add]
        _ = (2 : ℝ) ^ B := by
            congr 1; dsimp only [B, treewidthSolverBits, Lbase]; ring
    rw [mul_div_assoc', div_le_one (by positivity)]
    exact hprod
  let vHat := solveSubgame G hTW γ Mval B d Finset.univ 0 G.init
  have hvHat_err : |vHat - tbsgDiscValue G hγ0 hγ1 G.init| ≤ 1 := by
    rw [← subVal_univ G hγ0 hγ1 0]
    exact (solveSubgame_error G hTW hγ0 hγ1 hR_bound le_rfl hMval0 B d Finset.univ
      hcard_univ 0 (fun _ ↦ by simpa using hMval0) G.init).trans herr_le_one
  obtain ⟨hprox, huniq⟩ := rat_approx_recovers_exact_limAvg M hM vHat hvHat_err
  -- Establish the explicit quasi-polynomial operation count bound
  have hops_bound : solveSubgameOps T B d ≤
      (256 * (T + 2) * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2)) ^
        (4 * (T + 1) * (Nat.log 2 (N + 2) + 1)) := by
    have hlogK := log_blackwellPolyBound_le M
    have hlog_prod : Nat.log 2 (3 * (N + 1) * H) ≤
        2 + (Nat.log 2 (N + 1) + 1) + (Nat.log 2 H + 1) := by
      have h1 : 3 * (N + 1) * H ≤ 2 ^ (2 + (Nat.log 2 (N + 1) + 1) + (Nat.log 2 H + 1)) := by
        calc 3 * (N + 1) * H
            ≤ 2 ^ 2 * 2 ^ (Nat.log 2 (N + 1) + 1) * 2 ^ (Nat.log 2 H + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (nat_le_two_pow_log_succ _))
                (nat_le_two_pow_log_succ _)
          _ = 2 ^ (2 + (Nat.log 2 (N + 1) + 1) + (Nat.log 2 H + 1)) := by
              rw [← pow_add, ← pow_add]
      have h2 := Nat.log_mono_right (b := 2) h1
      rwa [Nat.log_pow (by norm_num : 1 < 2)] at h2
    have hlogN1 : Nat.log 2 (N + 1) ≤ N + 1 := Nat.log_le_self 2 (N + 1)
    have hlogN : Nat.log 2 N ≤ Nat.log 2 (N + 2) := Nat.log_mono_right (by omega)
    have hlogH : Nat.log 2 H ≤ Nat.log 2 (H + 2) := Nat.log_mono_right (by omega)
    have hLbase_le : Lbase ≤ 16 * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2) := by
      have h1 : Nat.log 2 (3 * (N + 1) * H) + 1 ≤
          (N + 2) + (Nat.log 2 (H + 2) + 2) + 4 := by omega
      have h2 : (N + 1) * (Nat.log 2 (3 * (N + 1) * H) + 1) ≤
          (N + 2) * (3 * (N + 2) * (Nat.log 2 (H + 2) + 2)) := by
        have ha : (N + 2) + (Nat.log 2 (H + 2) + 2) + 4 ≤
            3 * (N + 2) * (Nat.log 2 (H + 2) + 2) := by nlinarith
        exact Nat.mul_le_mul (by omega) (h1.trans ha)
      have h3 : 4 * (Nat.log 2 K + 1) ≤ 12 * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2) + 4 := by
        have hK3 : Nat.log 2 K ≤ 3 * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2) := by
          calc Nat.log 2 K ≤ (N + 1) * (Nat.log 2 (3 * (N + 1) * H) + 1) := hlogK
            _ ≤ (N + 2) * (3 * (N + 2) * (Nat.log 2 (H + 2) + 2)) := h2
            _ = 3 * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2) := by ring
        have hmul4 : 4 * (3 * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2)) =
            12 * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2) := by ring
        linarith
      have h4 : 10 + (Nat.log 2 H + 1) + 4 ≤ 4 * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2) := by
        have hN2 : 4 ≤ (N + 2) ^ 2 := by nlinarith
        have h16 : 16 * (Nat.log 2 (H + 2) + 2) ≤ 4 * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2) :=
          Nat.mul_le_mul_right _ (by linarith)
        omega
      dsimp only [Lbase]
      linarith
    have hd_le : d ≤ 2 * (Nat.log 2 (N + 2) + 1) := by
      change 2 * (Nat.log 2 N + 1) ≤ 2 * (Nat.log 2 (N + 2) + 1)
      omega
    have hB1_le : B + 1 ≤ 49 * (T + 2) * (N + 2) ^ 3 * (Nat.log 2 (H + 2) + 2) := by
      have hd_lin : d ≤ 2 * (N + 2) := by
        have hlt : Nat.log 2 (N + 2) < N + 2 := Nat.log_lt_self 2 (by omega)
        omega
      have hfac1 : d * (T + 1) + 1 ≤ 3 * (T + 2) * (N + 2) := by nlinarith
      have hB_le : B ≤ (3 * (T + 2) * (N + 2)) * (16 * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2)) :=
        Nat.mul_le_mul hfac1 hLbase_le
      have h48 : (3 * (T + 2) * (N + 2)) * (16 * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2)) =
          48 * (T + 2) * (N + 2) ^ 3 * (Nat.log 2 (H + 2) + 2) := by ring
      have h1_le : 1 ≤ (T + 2) * (N + 2) ^ 3 * (Nat.log 2 (H + 2) + 2) :=
        Nat.succ_le_of_lt (by positivity)
      linarith
    set Base := 256 * (T + 2) * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2)
    have hB1_sq : B + 1 ≤ Base ^ 2 := by
      have hN_le : N + 2 ≤ Base := by
        have h1 : N + 2 ≤ (N + 2) ^ 2 := by nlinarith
        have h2 : 1 ≤ 256 * (T + 2) := by omega
        have h3 : 1 ≤ Nat.log 2 (H + 2) + 2 := by omega
        calc N + 2 = 1 * (N + 2) * 1 := by ring
          _ ≤ (256 * (T + 2)) * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul h2 h1) h3
          _ = Base := rfl
      have h1 : 49 * (T + 2) * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2) ≤ Base := by
        dsimp only [Base]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (by norm_num : 49 ≤ 256)))
      calc B + 1 ≤ 49 * (T + 2) * (N + 2) ^ 3 * (Nat.log 2 (H + 2) + 2) := hB1_le
        _ = (49 * (T + 2) * (N + 2) ^ 2 * (Nat.log 2 (H + 2) + 2)) * (N + 2) := by ring
        _ ≤ Base * Base := Nat.mul_le_mul h1 hN_le
        _ = Base ^ 2 := (sq Base).symm
    have h6B1 : 6 * (T + 2) * (B + 1) ≤ Base ^ 2 := by
      have h1 : 6 * (T + 2) * (49 * (T + 2) * (N + 2) ^ 3 * (Nat.log 2 (H + 2) + 2)) ≤
          Base ^ 2 := by
        have ha : 294 ≤ 256 ^ 2 := by norm_num
        have hb : (N + 2) ^ 3 ≤ (N + 2) ^ 4 := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
        have hc : Nat.log 2 (H + 2) + 2 ≤ (Nat.log 2 (H + 2) + 2) ^ 2 := by
          rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
        calc 6 * (T + 2) * (49 * (T + 2) * (N + 2) ^ 3 * (Nat.log 2 (H + 2) + 2))
            = 294 * (T + 2) ^ 2 * (N + 2) ^ 3 * (Nat.log 2 (H + 2) + 2) := by ring
          _ ≤ 256 ^ 2 * (T + 2) ^ 2 * (N + 2) ^ 4 * (Nat.log 2 (H + 2) + 2) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) hb) hc
          _ = Base ^ 2 := by dsimp only [Base]; ring
      exact (Nat.mul_le_mul_left _ hB1_le).trans h1
    have hinner2 : 6 * (T + 2) * (B + 1) ^ (T + 1) ≤ Base ^ (2 * (T + 1)) := by
      rw [pow_succ', ← mul_assoc]
      calc (6 * (T + 2) * (B + 1)) * (B + 1) ^ T
          ≤ Base ^ 2 * (Base ^ 2) ^ T :=
            Nat.mul_le_mul h6B1 (Nat.pow_le_pow_left hB1_sq T)
        _ = (Base ^ 2) ^ (T + 1) := (pow_succ' _ T).symm
        _ = Base ^ (2 * (T + 1)) := by rw [← pow_mul]
    have hBase1 : 1 ≤ Base := Nat.succ_le_of_lt (by dsimp only [Base]; positivity)
    calc solveSubgameOps T B d
        ≤ (6 * (T + 2) * (B + 1) ^ (T + 1)) ^ d := solveSubgameOps_le T B d
      _ ≤ (Base ^ (2 * (T + 1))) ^ d := Nat.pow_le_pow_left hinner2 d
      _ = Base ^ (2 * (T + 1) * d) := (pow_mul Base _ d).symm
      _ ≤ Base ^ (4 * (T + 1) * (Nat.log 2 (N + 2) + 1)) := by
          refine Nat.pow_le_pow_right hBase1 ?_
          have : 2 * (T + 1) * d ≤ 2 * (T + 1) * (2 * (Nat.log 2 (N + 2) + 1)) :=
            Nat.mul_le_mul_left _ hd_le
          linarith
  exact ⟨hTW, vHat, rfl, hprox, huniq, hops_bound⟩

end Corollary4

end Papers.arxiv_2312_13912
