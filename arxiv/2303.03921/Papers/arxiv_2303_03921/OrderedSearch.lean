module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Nadezhda Voronova, "Approximate
   degree lower bounds for oracle identification problems", arXiv:2303.03921,
   https://arxiv.org/abs/2303.03921. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03921.Defs
public import Papers.arxiv_2303_03921.NoisyBinarySearch
public import Papers.arxiv_2303_03921.PackagedGoodBase
public import Papers.arxiv_2303_03921.ParityLowerBound
public import Papers.arxiv_2303_03921.RobustPoly
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Degree and Quantum Query Lower Bounds for Ordered Search (`OS_{2^n}`)

This module formalizes Section 3.3, Section 3.5, Appendix B, and the Ordered Search theorems from
the Introduction of Mark Bun and Nadezhda Voronova, "Approximate degree lower bounds for oracle
identification problems" (arXiv:2303.03921), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Claim `clm:os-ub`** (`exists_goodBase_os_approx`): good base `R_OS` of size
  `O(n^2 log log n)` admitting degree-`O(log n log log n)` `(1/6)`-approximating polynomials for
  all `GT_i` with probability `≥ 2 / 3`.
- **Claim `clm:os2-ub`** (`exists_goodBase_osPlus_approx`): good base `R_OS++` of size
  `O(n^2 log n)` (`≤ O(n^3 log n)`) admitting degree-`O(log n)` `(1/6)`-approximating polynomials
  for all `GT_i` with probability `≥ 2 / 3`, via the FRPU noisy binary search walk.
- **Corollary `cor:os2-lb`** (`goodBaseOSPlus_pur_inapprox_prob`): `PUR[R_OS++]_r` cannot be
  approximated to error `< 1/2` in degree `≤ ⌊n / (16 log₂ n) - 1⌋₊` with probability `≥ 2 / 3`.
- **Theorem `thm:os2-lb`** (`orderedSearch_partialApproxDegree_lb`) and constant-error corollary
  (`orderedSearch_partialApproxDegreeStd_lb`):
  `adeg_{1/2 - γ}(OS_{2^n}) + log₂(1/γ) ≥ c * n / (log₂ n)^2`.
- **Corollary `cor:os-ue-lb`** (`orderedSearch_quantum_query_lb`): every quantum query algorithm
  computing `OS_{2^n}` with error `≤ 1/2 - γ` requires `T + log₂(1/γ) ≥ c * n / (log₂ n)^2`.
-/

public section

namespace Papers.arxiv_2303_03921

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators

/-! ### Prefix Templates and Most-Significant Differing Bit Key -/

/-- Prefix template `1^a 0^{n - a}` of length `n`. -/
def prefixTemplate (n a : ℕ) : BitString n :=
  fun k => decide (k.1 < a)

/-- The canonical comparison key `k*(i, x) : Fin n` for `n ≥ 1`: the least index where `x` and `i`
differ, or `n - 1` when `x = i`. -/
def firstDiffKey {n : ℕ} (hn : 0 < n) (i x : BitString n) : Fin n :=
  if h : (univ.filter fun j : Fin n => x j ≠ i j).Nonempty then
    (univ.filter fun j : Fin n => x j ≠ i j).min' h
  else ⟨n - 1, by omega⟩

/-- For every `a < n`, `x` and `i` agree on the prefix `1^a 0^{n - a}` iff `a ≤ firstDiffKey`. -/
theorem prefix_agree_iff_le_firstDiffKey {n : ℕ} (hn : 0 < n) (i x : BitString n) {a : ℕ}
    (ha : a < n) :
    (∀ k : Fin n, prefixTemplate n a k = true → x k = i k) ↔ a ≤ (firstDiffKey hn i x).1 := by
  simp only [prefixTemplate, decide_eq_true_eq, firstDiffKey]
  split_ifs with hne
  · set k₀ := (univ.filter fun j : Fin n => x j ≠ i j).min' hne
    have hk₀_mem := mem_filter.mp (min'_mem _ hne)
    constructor
    · intro hpre
      by_contra hlt
      exact hk₀_mem.2 (hpre k₀ (by omega))
    · intro hle k hka
      by_contra hne_k
      have hmin : k₀ ≤ k := min'_le _ k (mem_filter.mpr ⟨mem_univ k, hne_k⟩)
      have : k₀.1 ≤ k.1 := hmin
      omega
  · simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    constructor
    · intro _; dsimp only; omega
    · intro _ k _
      by_contra hne_k
      exact hne (mem_univ k) hne_k

/-- `GT_i(x)` is determined directly by comparing `x` and `i` at `firstDiffKey hn i x`. -/
theorem greaterThan_eq_at_firstDiffKey {n : ℕ} (hn : 0 < n) (i x : BitString n) :
    greaterThan i x = !(x (firstDiffKey hn i x) && !i (firstDiffKey hn i x)) := by
  simp only [greaterThan_eq_decide, firstDiffKey]
  split_ifs with hne
  · set k₀ := (univ.filter fun j : Fin n => x j ≠ i j).min' hne
    have hk₀_diff : x k₀ ≠ i k₀ := (mem_filter.mp (min'_mem _ hne)).2
    have hpre : ∀ j : Fin n, j.1 < k₀.1 → x j = i j := by
      intro j hj
      by_contra hne_j
      have hmin : k₀ ≤ j := min'_le _ j (mem_filter.mpr ⟨mem_univ j, hne_j⟩)
      have : k₀.1 ≤ j.1 := hmin
      omega
    have hiff := toNatMSB_le_iff_of_first_diff k₀ hpre hk₀_diff
    cases hx : x k₀ <;> cases hi : i k₀
    · exact absurd (hx.trans hi.symm) hk₀_diff
    · simp [hiff, hx, hi]
    · simp [hiff, hx, hi]
    · exact absurd (hx.trans hi.symm) hk₀_diff
  · simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have hxeqi : x = i := funext fun j => by
      by_contra hne_j; exact hne (mem_univ j) hne_j
    subst hxeqi
    cases x ⟨n - 1, by omega⟩ <;> simp

/-! ### Claim `clm:os-ub`: Degree `O(log n log log n)` Approximating Polynomials for `GT_i` -/

/-- Single-package template family for `R_OS`: `α` copies of each prefix template `1^a 0^{n-a}`
(`a < n`), with `α = Nat.clog 2 (12 * Nat.clog 2 n + 12)`. -/
def osPkgTemplates (n : ℕ) :
    Fin (n * Nat.clog 2 (12 * Nat.clog 2 n + 12)) → BitString n :=
  fun u => prefixTemplate n (finProdFinEquiv.symm u).1.1

/-- The good base `R_OS` of Claim `clm:os-ub`, of size `O(n^2 log log n)`. -/
def goodBaseOS (n : ℕ) : GoodBase n :=
  packagedGoodBase n (72 * (2 * n + 4))
    (n * Nat.clog 2 (12 * Nat.clog 2 n + 12)) (osPkgTemplates n)

/-- Binary-search tree on one `R_OS` package narrowing `[lo, hi]` in `steps` rounds. -/
private def osBinSearchGo {n : ℕ} (hn : 0 < n)
    (r_pkg : ∀ u : Fin (n * Nat.clog 2 (12 * Nat.clog 2 n + 12)),
      TemplateSet (osPkgTemplates n u))
    (i : BitString n) :
    (steps lo hi : ℕ) → hi < n →
      DecisionTree (Fin n ⊕ Fin (n * Nat.clog 2 (12 * Nat.clog 2 n + 12))) Bool
  | 0, lo, hi, _hhi =>
    .node (.inl ⟨min lo (n - 1), by omega⟩)
      (.leaf true)
      (.leaf (i ⟨min lo (n - 1), by omega⟩))
  | steps + 1, lo, hi, hhi =>
    if hlt : lo < hi then
      let mid := (lo + hi + 1) / 2
      have hmid_lt : mid < n := by omega
      let α := Nat.clog 2 (12 * Nat.clog 2 n + 12)
      let idx : Fin α → Fin n ⊕ Fin (n * α) :=
        fun c => .inr (finProdFinEquiv (⟨mid, hmid_lt⟩, c))
      let exp : Fin α → Bool :=
        fun c => innerProdMod2 (r_pkg (finProdFinEquiv (⟨mid, hmid_lt⟩, c))).1 i
      allMatchTree α idx exp
        (osBinSearchGo hn r_pkg i steps lo (mid - 1) (by omega))
        (osBinSearchGo hn r_pkg i steps mid hi hhi)
    else
      .node (.inl ⟨min lo (n - 1), by omega⟩)
        (.leaf true)
        (.leaf (i ⟨min lo (n - 1), by omega⟩))

private lemma depth_osBinSearchGo {n : ℕ} (hn : 0 < n)
    (r_pkg : ∀ u : Fin (n * Nat.clog 2 (12 * Nat.clog 2 n + 12)),
      TemplateSet (osPkgTemplates n u))
    (i : BitString n) (steps lo hi : ℕ) (hhi : hi < n) :
    (osBinSearchGo hn r_pkg i steps lo hi hhi).depth ≤
      steps * Nat.clog 2 (12 * Nat.clog 2 n + 12) + 1 := by
  induction steps generalizing lo hi with
  | zero => simp [osBinSearchGo]
  | succ steps ih =>
    simp only [osBinSearchGo]
    split_ifs with hlt
    · refine (depth_allMatchTree _ _ _ _ _).trans ?_
      have h1 := ih lo ((lo + hi + 1) / 2 - 1) (by omega)
      have h2 := ih ((lo + hi + 1) / 2) hi hhi
      have hmax : max _ _ ≤ steps * Nat.clog 2 (12 * Nat.clog 2 n + 12) + 1 := max_le h1 h2
      nlinarith
    · simp

/-- Golden-path midpoints visited by exact binary search for `target` on `[lo, hi]`. -/
private def goldenPath (target : ℕ) : (steps lo hi : ℕ) → Finset ℕ
  | 0, _, _ => ∅
  | steps + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi + 1) / 2
      insert mid (if mid ≤ target then goldenPath target steps mid hi
        else goldenPath target steps lo (mid - 1))
    else ∅

private lemma card_goldenPath_le (target steps lo hi : ℕ) :
    #(goldenPath target steps lo hi) ≤ steps := by
  induction steps generalizing lo hi with
  | zero => simp [goldenPath]
  | succ steps ih =>
    simp only [goldenPath]
    split_ifs with hlt hle
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _ _))
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _ _))
    · simp

private lemma goldenPath_lt {target steps lo hi n : ℕ} (hhi : hi < n)
    {a : ℕ} (ha : a ∈ goldenPath target steps lo hi) : a < n := by
  induction steps generalizing lo hi with
  | zero => simp [goldenPath] at ha
  | succ steps ih =>
    simp only [goldenPath] at ha
    split_ifs at ha with hlt hle
    · rcases mem_insert.mp ha with rfl | ha'
      · omega
      · exact ih hhi ha'
    · rcases mem_insert.mp ha with rfl | ha'
      · omega
      · exact ih (by omega) ha'
    · simp at ha

private lemma eval_osBinSearchGo_of_golden {n : ℕ} (hn : 0 < n)
    (r_pkg : ∀ u : Fin (n * Nat.clog 2 (12 * Nat.clog 2 n + 12)),
      TemplateSet (osPkgTemplates n u))
    (i x : BitString n) (steps lo hi : ℕ) (hhi : hi < n)
    (hlo : lo ≤ (firstDiffKey hn i x).1) (hhi_ge : (firstDiffKey hn i x).1 ≤ hi)
    (hspan : hi - lo < 2 ^ steps)
    (hgood : ∀ a ∈ goldenPath (firstDiffKey hn i x).1 steps lo hi, ∀ ha : a < n,
      decide (∀ c : Fin (Nat.clog 2 (12 * Nat.clog 2 n + 12)),
        innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 x =
        innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 i) =
      decide (a ≤ (firstDiffKey hn i x).1)) :
    (osBinSearchGo hn r_pkg i steps lo hi hhi).eval
      (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x) = greaterThan i x := by
  induction steps generalizing lo hi with
  | zero =>
    have heq : lo = (firstDiffKey hn i x).1 := by simp at hspan; omega
    have hmin : min lo (n - 1) = (firstDiffKey hn i x).1 := by
      have := (firstDiffKey hn i x).2; omega
    simp only [osBinSearchGo, DecisionTree.eval, Sum.elim_inl]
    have hfin : (⟨min lo (n - 1), by omega⟩ : Fin n) = firstDiffKey hn i x := Fin.ext hmin
    rw [hfin, greaterThan_eq_at_firstDiffKey hn i x]
    cases x (firstDiffKey hn i x) <;> cases i (firstDiffKey hn i x) <;> rfl
  | succ steps ih =>
    simp only [osBinSearchGo]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      rw [eval_allMatchTree]
      set mid := (lo + hi + 1) / 2
      have hmid_lt : mid < n := by omega
      have hmid_mem : mid ∈ goldenPath (firstDiffKey hn i x).1 (steps + 1) lo hi := by
        simp [goldenPath, hlt, mid]
      have hmid_good := hgood mid hmid_mem hmid_lt
      have hiff : (∀ c : Fin (Nat.clog 2 (12 * Nat.clog 2 n + 12)),
          innerProdMod2 (r_pkg (finProdFinEquiv (⟨mid, hmid_lt⟩, c))).1 x =
          innerProdMod2 (r_pkg (finProdFinEquiv (⟨mid, hmid_lt⟩, c))).1 i) ↔
          mid ≤ (firstDiffKey hn i x).1 := by
        simpa only [decide_eq_decide] using hmid_good
      by_cases hle : mid ≤ (firstDiffKey hn i x).1
      · rw [ite_eq_left_iff.mpr fun h =>
          absurd (by simpa only [Sum.elim_inr] using hiff.mpr hle) h]
        refine ih mid hi hhi hle hhi_ge (by rw [pow_succ'] at hspan; omega) fun a ha halt => ?_
        exact hgood a (by simp [goldenPath, hlt, hle, mid, ha]) halt
      · rw [ite_eq_right_iff.mpr fun h =>
          absurd h (by simpa only [Sum.elim_inr] using mt hiff.mp hle)]
        refine ih lo (mid - 1) (by omega) hlo (by omega) (by rw [pow_succ'] at hspan; omega)
          fun a ha halt => ?_
        exact hgood a (by simp [goldenPath, hlt, hle, mid, ha]) halt
    · simp only [hlt, ↓reduceDIte, DecisionTree.eval, Sum.elim_inl]
      have heq : lo = (firstDiffKey hn i x).1 := by omega
      have hmin : min lo (n - 1) = (firstDiffKey hn i x).1 := by
        have := (firstDiffKey hn i x).2; omega
      have hfin : (⟨min lo (n - 1), by omega⟩ : Fin n) = firstDiffKey hn i x := Fin.ext hmin
      rw [hfin, greaterThan_eq_at_firstDiffKey hn i x]
      cases x (firstDiffKey hn i x) <;> cases i (firstDiffKey hn i x) <;> rfl

/-- **Claim `clm:os-ub` (Section 3.3)**: For every `n ≥ 1`, `goodBaseOS n` is a good base of size
`n + 72 * (2 * n + 4) * n * Nat.clog 2 (12 * Nat.clog 2 n + 12)` (`= O(n^2 log log n)`) such that
with probability at least `2 / 3` over `r ← (goodBaseOS n).uniform`, there exists a family of
polynomials `qPoly r i` of degree at most `Nat.clog 2 n * Nat.clog 2 (12 * Nat.clog 2 n + 12) + 1`
(`= O(log n log log n)`) approximating `GT_i(x)` to error `1 / 6` on `Y[R_OS](r, x)` simultaneously
for all `i, x ∈ {0, 1}^n`. -/
theorem exists_goodBase_os_approx {n : ℕ} (hn : 0 < n) :
    let B := goodBaseOS n
    let D := Nat.clog 2 n * Nat.clog 2 (12 * Nat.clog 2 n + 12) + 1
    ∃ qPoly : B.Sample → BitString n → BitString B.size → ℝ,
      (∀ r i, qPoly r i ∈ lowDegree ℝ (Fin B.size) D) ∧
      (2 / 3 : ℝ) ≤ (B.uniform.toOuterMeasure
        {r | ∀ (i x : BitString n),
          |qPoly r i (B.oracle r x) - bitVal ℝ (greaterThan i x)| ≤ 1 / 6}).toReal := by
  classical
  intro B D
  let k := Nat.clog 2 n
  let α := Nat.clog 2 (12 * k + 12)
  have hQcard : Fintype.card (BitString n) ≤ 2 ^ (n + 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine packagedGoodBase_newman_approx hQcard (osPkgTemplates n) greaterThan
    (fun r_pkg i => osBinSearchGo hn r_pkg i k 0 (n - 1) (by omega))
    (fun r_pkg i => depth_osBinSearchGo hn r_pkg i k 0 (n - 1) (by omega)) ?_
  intro i x
  let G := goldenPath (firstDiffKey hn i x).1 k 0 (n - 1)
  have hsub :
      {r_pkg : ∀ u : Fin (n * α), TemplateSet (osPkgTemplates n u) |
        (osBinSearchGo hn r_pkg i k 0 (n - 1) (by omega)).eval
          (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x) ≠ greaterThan i x} ⊆
      ⋃ a ∈ G, {r_pkg | ∃ ha : a < n,
        decide (∀ c : Fin α,
          innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 x =
          innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 i) ≠
        decide (a ≤ (firstDiffKey hn i x).1)} := by
    intro r_pkg hne
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnot
    apply hne
    refine eval_osBinSearchGo_of_golden hn r_pkg i x k 0 (n - 1) (by omega) (Nat.zero_le _)
      (by have := (firstDiffKey hn i x).2; omega)
      (by have : n ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) n; omega)
      fun a ha halt => hnot a ha halt
  have hmarg (a : ℕ) (haG : a ∈ G) :
      ((packagePMF (osPkgTemplates n)).toOuterMeasure
        {r_pkg | ∃ ha : a < n,
          decide (∀ c : Fin α,
            innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 x =
            innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 i) ≠
          decide (a ≤ (firstDiffKey hn i x).1)}).toReal ≤ (1 / 2 : ℝ) ^ α := by
    have ha : a < n := goldenPath_lt (by omega) haG
    let proj (r_pkg : ∀ u : Fin (n * α), TemplateSet (osPkgTemplates n u)) (c : Fin α) :
        TemplateSet (prefixTemplate n a) :=
      ⟨(r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1, by
        simpa [osPkgTemplates] using (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).2⟩
    have hmap_proj : (packagePMF (osPkgTemplates n)).map proj =
        Cslib.Probability.PMF.pi
          (fun _ : Fin α => PMF.uniformOfFintype (TemplateSet (prefixTemplate n a))) := by
      -- Factor `Fin (n * α)` into `(a, c)` vs the remaining coordinates via `Fintype.card` /
      -- `PMF.pi`
      have hcard_all : Fintype.card (∀ u : Fin (n * α), TemplateSet (osPkgTemplates n u)) =
          Fintype.card (Fin α → TemplateSet (prefixTemplate n a)) *
          Fintype.card (∀ u : {u : Fin (n * α) // (finProdFinEquiv.symm u).1.1 ≠ a},
            TemplateSet (osPkgTemplates n u.1)) := by
        let e : (∀ u : Fin (n * α), TemplateSet (osPkgTemplates n u)) ≃
            (Fin α → TemplateSet (prefixTemplate n a)) ×
            (∀ u : {u : Fin (n * α) // (finProdFinEquiv.symm u).1.1 ≠ a},
              TemplateSet (osPkgTemplates n u.1)) :=
          { toFun := fun r => (proj r, fun u => r u.1)
            invFun := fun p u =>
              if h : (finProdFinEquiv.symm u).1.1 = a then
                ⟨(p.1 (finProdFinEquiv.symm u).2).1, fun j hj => by
                  rw [osPkgTemplates, h] at hj
                  exact (p.1 (finProdFinEquiv.symm u).2).2 j hj⟩
              else p.2 ⟨u, h⟩
            left_inv := fun r => by
              funext u; apply Subtype.ext
              by_cases h : (finProdFinEquiv.symm u).1.1 = a
              · simp only [h, ↓reduceDIte, proj]
                have heq : finProdFinEquiv (⟨a, ha⟩, (finProdFinEquiv.symm u).2) = u := by
                  have h1 : (⟨a, ha⟩ : Fin n) = (finProdFinEquiv.symm u).1 := Fin.ext h.symm
                  rw [h1, Prod.mk.eta, Equiv.apply_symm_apply]
                rw [heq]
              · simp only [h, ↓reduceDIte]
            right_inv := fun ⟨p1, p2⟩ => by
              apply Prod.ext
              · funext c; apply Subtype.ext
                simp only [proj, Equiv.symm_apply_apply, ↓reduceDIte]
              · funext ⟨u, hu⟩; apply Subtype.ext; simp only [hu, ↓reduceDIte] }
        rw [Fintype.card_congr e, Fintype.card_prod]
      ext w
      have hpkg_unif : ∀ r, packagePMF (osPkgTemplates n) r =
          (Fintype.card (∀ u : Fin (n * α), TemplateSet (osPkgTemplates n u)) : ENNReal)⁻¹ :=
        packagePMF_apply_eq_inv (osPkgTemplates n)
      have hpi_unif : Cslib.Probability.PMF.pi
          (fun _ : Fin α => PMF.uniformOfFintype (TemplateSet (prefixTemplate n a))) w =
          (Fintype.card (Fin α → TemplateSet (prefixTemplate n a)) : ENNReal)⁻¹ := by
        simp only [Cslib.Probability.PMF.pi_apply, PMF.uniformOfFintype_apply,
          Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow, Finset.prod_const,
          card_univ]
      rw [PMF.map_apply, tsum_fintype, hpi_unif]
      simp_rw [hpkg_unif]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      have hfiber : #(univ.filter fun r => w = proj r) =
          Fintype.card (∀ u : {u : Fin (n * α) // (finProdFinEquiv.symm u).1.1 ≠ a},
            TemplateSet (osPkgTemplates n u.1)) := by
        refine Finset.card_bij (fun r _ u => r u.1) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro r₁ hr₁ r₂ hr₂ heq
          have hw1 : w = proj r₁ := (mem_filter.mp hr₁).2
          have hw2 : w = proj r₂ := (mem_filter.mp hr₂).2
          funext u
          by_cases h : (finProdFinEquiv.symm u).1.1 = a
          · apply Subtype.ext
            have hu : u = finProdFinEquiv (⟨a, ha⟩, (finProdFinEquiv.symm u).2) := by
              have h1 : (⟨a, ha⟩ : Fin n) = (finProdFinEquiv.symm u).1 := Fin.ext h.symm
              rw [h1, Prod.mk.eta, Equiv.apply_symm_apply]
            have hc := congrArg Subtype.val
              (congrFun (hw1.symm.trans hw2) (finProdFinEquiv.symm u).2)
            dsimp only [proj] at hc
            rw [← hu] at hc
            exact hc
          · exact congrFun heq ⟨u, h⟩
        · intro rest _
          let r : ∀ u : Fin (n * α), TemplateSet (osPkgTemplates n u) := fun u =>
            if h : (finProdFinEquiv.symm u).1.1 = a then
              ⟨(w (finProdFinEquiv.symm u).2).1, fun j hj => by
                rw [osPkgTemplates, h] at hj
                exact (w (finProdFinEquiv.symm u).2).2 j hj⟩
            else rest ⟨u, h⟩
          refine ⟨r, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
          · funext c; apply Subtype.ext
            simp only [proj, r, Equiv.symm_apply_apply, ↓reduceDIte]
          · funext ⟨u, hu⟩; simp only [r, hu, ↓reduceDIte]
      rw [hfiber, hcard_all, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
      have hne0 : (Fintype.card (∀ u : {u : Fin (n * α) // (finProdFinEquiv.symm u).1.1 ≠ a},
          TemplateSet (osPkgTemplates n u.1)) : ENNReal) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hnetop : (Fintype.card (∀ u : {u : Fin (n * α) // (finProdFinEquiv.symm u).1.1 ≠ a},
          TemplateSet (osPkgTemplates n u.1)) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [mul_comm ((Fintype.card (Fin α → TemplateSet (prefixTemplate n a)) : ENNReal)⁻¹),
        ← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul]
    have hpre_eq :
        (packagePMF (osPkgTemplates n)).toOuterMeasure
          {r_pkg | ∃ ha : a < n,
            decide (∀ c : Fin α,
              innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 x =
              innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 i) ≠
            decide (a ≤ (firstDiffKey hn i x).1)} =
        ((packagePMF (osPkgTemplates n)).map proj).toOuterMeasure
          {w | decide (∀ c : Fin α, innerProdMod2 (w c).1 x = innerProdMod2 (w c).1 i) ≠
            decide (∀ k : Fin n, prefixTemplate n a k = true → x k = i k)} := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
      have hmap_val (w) : ((packagePMF (osPkgTemplates n)).map proj) w =
          ∑ r, if w = proj r then packagePMF (osPkgTemplates n) r else 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
      have hsimp :
          ∑ w : Fin α → TemplateSet (prefixTemplate n a),
            Set.indicator {w | decide (∀ c : Fin α,
              innerProdMod2 (w c).1 x = innerProdMod2 (w c).1 i) ≠
              decide (∀ k : Fin n, prefixTemplate n a k = true → x k = i k)}
              ⇑((packagePMF (osPkgTemplates n)).map proj) w =
          ∑ r, Set.indicator {r_pkg | ∃ ha' : a < n,
              decide (∀ c : Fin α,
                innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha'⟩, c))).1 x =
                innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha'⟩, c))).1 i) ≠
              decide (a ≤ (firstDiffKey hn i x).1)}
            (packagePMF (osPkgTemplates n)) r := by
        calc ∑ w, Set.indicator _ ⇑((packagePMF (osPkgTemplates n)).map proj) w
            = ∑ w, ∑ r, if w = proj r ∧
                (decide (∀ c : Fin α, innerProdMod2 (w c).1 x = innerProdMod2 (w c).1 i) ≠
                  decide (∀ k : Fin n, prefixTemplate n a k = true → x k = i k))
                then packagePMF (osPkgTemplates n) r else 0 := by
              refine Finset.sum_congr rfl fun w _ => ?_
              by_cases hw : decide (∀ c : Fin α, innerProdMod2 (w c).1 x =
                innerProdMod2 (w c).1 i) ≠
                  decide (∀ k : Fin n, prefixTemplate n a k = true → x k = i k)
              · simp only [Set.indicator, Set.mem_ofPred_eq, eq_true hw, ↓reduceIte, hmap_val,
                  and_true]
              · simp only [Set.indicator, Set.mem_ofPred_eq, hw, ↓reduceIte, and_false,
                  Finset.sum_const_zero]
          _ = ∑ r, ∑ w, if w = proj r ∧
                (decide (∀ c : Fin α, innerProdMod2 (w c).1 x = innerProdMod2 (w c).1 i) ≠
                  decide (∀ k : Fin n, prefixTemplate n a k = true → x k = i k))
                then packagePMF (osPkgTemplates n) r else 0 := Finset.sum_comm
          _ = ∑ r, Set.indicator _ (packagePMF (osPkgTemplates n)) r := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_eq_single (proj r)]
              · have hiff := prefix_agree_iff_le_firstDiffKey hn i x ha
                have hdec : decide (∀ k : Fin n, prefixTemplate n a k = true → x k = i k) =
                    decide (a ≤ (firstDiffKey hn i x).1) := decide_eq_decide.mpr hiff
                have hrhs : (r ∈ {r_pkg | ∃ ha' : a < n,
                    decide (∀ c : Fin α,
                      innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha'⟩, c))).1 x =
                      innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha'⟩, c))).1 i) ≠
                    decide (a ≤ (firstDiffKey hn i x).1)}) ↔
                    (decide (∀ c : Fin α,
                      innerProdMod2 (proj r c).1 x = innerProdMod2 (proj r c).1 i) ≠
                      decide (∀ k : Fin n, prefixTemplate n a k = true → x k = i k)) := by
                  simp only [Set.mem_ofPred_eq, ha, exists_true_left, hdec, proj]
                by_cases hbad : decide (∀ c : Fin α,
                    innerProdMod2 (proj r c).1 x = innerProdMod2 (proj r c).1 i) ≠
                    decide (∀ k : Fin n, prefixTemplate n a k = true → x k = i k)
                · rw [Set.indicator_of_mem (hrhs.mpr hbad)]
                  simp only [eq_true hbad, and_true, ↓reduceIte]
                · rw [Set.indicator_of_notMem (mt hrhs.mp hbad)]
                  simp only [hbad, and_false, ↓reduceIte]
              · intro w _ hw; simp [hw]
              · simp
      exact hsimp.symm
    rw [hpre_eq, hmap_proj]
    exact prob_repeat_innerProd_err_le (prefixTemplate n a) x i
  calc ((packagePMF (osPkgTemplates n)).toOuterMeasure
          {r_pkg | (osBinSearchGo hn r_pkg i k 0 (n - 1) (by omega)).eval
            (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x) ≠ greaterThan i x}).toReal
      ≤ ((packagePMF (osPkgTemplates n)).toOuterMeasure
          (⋃ a ∈ G, {r_pkg | ∃ ha : a < n,
            decide (∀ c : Fin α,
              innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 x =
              innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 i) ≠
            decide (a ≤ (firstDiffKey hn i x).1)})).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono hsub)
    _ ≤ ∑ a ∈ G, ((packagePMF (osPkgTemplates n)).toOuterMeasure
          {r_pkg | ∃ ha : a < n,
            decide (∀ c : Fin α,
              innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 x =
              innerProdMod2 (r_pkg (finProdFinEquiv (⟨a, ha⟩, c))).1 i) ≠
            decide (a ≤ (firstDiffKey hn i x).1)}).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ G _
    _ ≤ ∑ _a ∈ G, (1 / 2 : ℝ) ^ α := Finset.sum_le_sum hmarg
    _ = (#G : ℝ) * (1 / 2 : ℝ) ^ α := by simp
    _ ≤ (k : ℝ) * (1 / 2 : ℝ) ^ α := by
        have hG : (#G : ℝ) ≤ k := by exact_mod_cast card_goldenPath_le _ k 0 (n - 1)
        gcongr
    _ ≤ 1 / 12 := by
        have h2α : (12 * k + 12 : ℝ) ≤ (2 : ℝ) ^ α := by
          exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (12 * k + 12)
        rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
        linarith

/-! ### Claim `clm:os2-ub`: Degree `O(log n)` Approximating Polynomials via FRPU Walk -/

/-- Number of FRPU steps used in `R_OS++` for `n`-bit inputs. -/
def osPlusSteps (n : ℕ) : ℕ :=
  3 * Nat.clog 2 n + 30

/-- Coordinate index within one `R_OS++` package: `(step, slot, threshold a, repeat c)`. -/
abbrev OSPlusCoord (n : ℕ) : Type :=
  Fin (osPlusSteps n) × Fin 3 × Fin n × Fin 5

/-- Equivalence between `OSPlusCoord n` and `Fin (osPlusSteps n * 3 * n * 5)`. -/
def osPlusCoordEquiv (n : ℕ) :
    OSPlusCoord n ≃ Fin (osPlusSteps n * 3 * n * 5) :=
  ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).prodCongr
        (Equiv.refl _)))).trans finProdFinEquiv

/-- Single-package template family for `R_OS++`: at each step `t < osPlusSteps n` and each of the
`3` comparison slots (`lo`, `hi`, `mid`), `5` independent copies of every prefix template
`1^a 0^{n-a}` (`a < n`). -/
def osPlusPkgTemplates (n : ℕ) : Fin (osPlusSteps n * 3 * n * 5) → BitString n :=
  fun u => prefixTemplate n ((osPlusCoordEquiv n).symm u).2.2.1.1

/-- The good base `R_OS++` of Claim `clm:os2-ub`, of size `O(n^2 log n) ≤ O(n^3 log n)`. -/
def goodBaseOSPlus (n : ℕ) : GoodBase n :=
  packagedGoodBase n (72 * (2 * n + 4)) (osPlusSteps n * 3 * n * 5) (osPlusPkgTemplates n)

/-- Build the decision tree for the remaining steps `stepIdx, …, osPlusSteps n - 1` of the FRPU
walk on a single `R_OS++` package. -/
private def osPlusFRPUTreeGo {n : ℕ} (hn : 0 < n)
    (r_pkg : ∀ u : Fin (osPlusSteps n * 3 * n * 5), TemplateSet (osPlusPkgTemplates n u))
    (i : BitString n) :
    (rem : ℕ) → rem ≤ osPlusSteps n → FRPUState (Nat.clog 2 n) →
      DecisionTree (Fin n ⊕ Fin (osPlusSteps n * 3 * n * 5)) Bool
  | 0, _, st =>
    .node (.inl ⟨min st.idx (n - 1), by omega⟩)
      (.leaf true)
      (.leaf (i ⟨min st.idx (n - 1), by omega⟩))
  | rem + 1, hrem, st =>
    let stepIdx : Fin (osPlusSteps n) := ⟨osPlusSteps n - (rem + 1), by omega⟩
    let mkTest (slot : Fin 3) (a : ℕ)
        (tF tT : DecisionTree (Fin n ⊕ Fin (osPlusSteps n * 3 * n * 5)) Bool) :
        DecisionTree (Fin n ⊕ Fin (osPlusSteps n * 3 * n * 5)) Bool :=
      if a = 0 then tT
      else if ha : a < n then
        allMatchTree 5
          (fun c => .inr (osPlusCoordEquiv n (stepIdx, slot, ⟨a, ha⟩, c)))
          (fun c => innerProdMod2 (r_pkg (osPlusCoordEquiv n (stepIdx, slot, ⟨a, ha⟩, c))).1 i)
          tF tT
      else tF
    mkTest 0 st.lo
      (mkTest 1 st.hi
        (mkTest 2 st.mid
          (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step false false false))
          (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step false false true)))
        (mkTest 2 st.mid
          (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step false true false))
          (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step false true true))))
      (mkTest 1 st.hi
        (mkTest 2 st.mid
          (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step true false false))
          (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step true false true)))
        (mkTest 2 st.mid
          (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step true true false))
          (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step true true true))))

private lemma depth_osPlusFRPUTreeGo {n : ℕ} (hn : 0 < n)
    (r_pkg : ∀ u : Fin (osPlusSteps n * 3 * n * 5), TemplateSet (osPlusPkgTemplates n u))
    (i : BitString n) (rem : ℕ) (hrem : rem ≤ osPlusSteps n) (st : FRPUState (Nat.clog 2 n)) :
    (osPlusFRPUTreeGo hn r_pkg i rem hrem st).depth ≤ 15 * rem + 1 := by
  induction rem generalizing st with
  | zero => simp [osPlusFRPUTreeGo]
  | succ rem ih =>
    have hmk (slot : Fin 3) (a : ℕ)
        (tF tT : DecisionTree (Fin n ⊕ Fin (osPlusSteps n * 3 * n * 5)) Bool) :
        (if a = 0 then tT
         else if ha : a < n then
           allMatchTree 5
             (fun c => .inr (osPlusCoordEquiv n (⟨osPlusSteps n - (rem +
               1), by omega⟩, slot, ⟨a, ha⟩, c)))
             (fun c => innerProdMod2 (r_pkg (osPlusCoordEquiv n
               (⟨osPlusSteps n - (rem + 1), by omega⟩, slot, ⟨a, ha⟩, c))).1 i)
             tF tT
         else tF).depth ≤ 5 + max tF.depth tT.depth := by
      split_ifs
      · exact (le_max_right tF.depth tT.depth).trans (Nat.le_add_left _ 5)
      · exact depth_allMatchTree 5 _ _ tF tT
      · exact (le_max_left tF.depth tT.depth).trans (Nat.le_add_left _ 5)
    simp only [osPlusFRPUTreeGo]
    refine (hmk 0 st.lo _ _).trans ?_
    have hmid (b0 b1 : Bool) :
        (if st.mid = 0 then osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 b1 true)
         else if ha : st.mid < n then
           allMatchTree 5
             (fun c => .inr (osPlusCoordEquiv n (⟨osPlusSteps n - (rem +
               1), by omega⟩, 2, ⟨st.mid, ha⟩, c)))
             (fun c => innerProdMod2 (r_pkg (osPlusCoordEquiv n
               (⟨osPlusSteps n - (rem + 1), by omega⟩, 2, ⟨st.mid, ha⟩, c))).1 i)
             (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 b1 false))
             (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 b1 true))
         else osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 b1 false)).depth ≤
          5 + (15 * rem + 1) := by
      refine (hmk 2 st.mid _ _).trans ?_
      have := ih (by omega) (st.step b0 b1 false)
      have := ih (by omega) (st.step b0 b1 true)
      omega
    have hhi (b0 : Bool) :
        (if st.hi = 0 then
           (if st.mid = 0 then osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 true true)
            else if ha : st.mid < n then
              allMatchTree 5
                (fun c => .inr (osPlusCoordEquiv n (⟨osPlusSteps n - (rem +
                  1), by omega⟩, 2, ⟨st.mid, ha⟩, c)))
                (fun c => innerProdMod2 (r_pkg (osPlusCoordEquiv n
                  (⟨osPlusSteps n - (rem + 1), by omega⟩, 2, ⟨st.mid, ha⟩, c))).1 i)
                (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 true false))
                (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 true true))
            else osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 true false))
         else if ha : st.hi < n then
           allMatchTree 5
             (fun c => .inr (osPlusCoordEquiv n (⟨osPlusSteps n - (rem +
               1), by omega⟩, 1, ⟨st.hi, ha⟩, c)))
             (fun c => innerProdMod2 (r_pkg (osPlusCoordEquiv n
               (⟨osPlusSteps n - (rem + 1), by omega⟩, 1, ⟨st.hi, ha⟩, c))).1 i)
             (if st.mid = 0 then osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 false true)
              else if ha : st.mid < n then
                allMatchTree 5
                  (fun c => .inr (osPlusCoordEquiv n (⟨osPlusSteps n - (rem +
                    1), by omega⟩, 2, ⟨st.mid, ha⟩, c)))
                  (fun c => innerProdMod2 (r_pkg (osPlusCoordEquiv n
                    (⟨osPlusSteps n - (rem + 1), by omega⟩, 2, ⟨st.mid, ha⟩, c))).1 i)
                  (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 false false))
                  (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 false true))
              else osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 false false))
             (if st.mid = 0 then osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 true true)
              else if ha : st.mid < n then
                allMatchTree 5
                  (fun c => .inr (osPlusCoordEquiv n (⟨osPlusSteps n - (rem +
                    1), by omega⟩, 2, ⟨st.mid, ha⟩, c)))
                  (fun c => innerProdMod2 (r_pkg (osPlusCoordEquiv n
                    (⟨osPlusSteps n - (rem + 1), by omega⟩, 2, ⟨st.mid, ha⟩, c))).1 i)
                  (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 true false))
                  (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 true true))
              else osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 true false))
         else
           (if st.mid = 0 then osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 false true)
            else if ha : st.mid < n then
              allMatchTree 5
                (fun c => .inr (osPlusCoordEquiv n (⟨osPlusSteps n - (rem +
                  1), by omega⟩, 2, ⟨st.mid, ha⟩, c)))
                (fun c => innerProdMod2 (r_pkg (osPlusCoordEquiv n
                  (⟨osPlusSteps n - (rem + 1), by omega⟩, 2, ⟨st.mid, ha⟩, c))).1 i)
                (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 false false))
                (osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 false true))
            else osPlusFRPUTreeGo hn r_pkg i rem (by omega) (st.step b0 false false))).depth ≤
          10 + (15 * rem + 1) := by
      refine (hmk 1 st.hi _ _).trans ?_
      have := hmid b0 false
      have := hmid b0 true
      omega
    have := hhi false
    have := hhi true
    omega

/-- One step's slice of a single `R_OS++` package. -/
private abbrev OSPlusStepSlice (n : ℕ) : Type :=
  ∀ s : Fin 3 × Fin n × Fin 5, TemplateSet (prefixTemplate n s.2.1.1)

/-- Uniform distribution on one FRPU step slice of `R_OS++`. -/
private noncomputable def osPlusStepPMF (n : ℕ) : PMF (OSPlusStepSlice n) :=
  Cslib.Probability.PMF.pi fun s => PMF.uniformOfFintype (TemplateSet (prefixTemplate n s.2.1.1))

/-- Equivalence factoring a single `R_OS++` package into `osPlusSteps n` independent step slices. -/
private def osPlusPkgEquivSteps (n : ℕ) :
    (∀ u : Fin (osPlusSteps n * 3 * n * 5), TemplateSet (osPlusPkgTemplates n u)) ≃
      (Fin (osPlusSteps n) → OSPlusStepSlice n) where
  toFun r stepIdx s :=
    ⟨(r (osPlusCoordEquiv n (stepIdx, s))).1, by
      simpa [osPlusPkgTemplates] using (r (osPlusCoordEquiv n (stepIdx, s))).2⟩
  invFun w u :=
    let c := (osPlusCoordEquiv n).symm u
    ⟨(w c.1 c.2).1, (w c.1 c.2).2⟩
  left_inv r := by
    funext u; apply Subtype.ext; dsimp only; rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv w := by
    funext stepIdx s; apply Subtype.ext; dsimp only
    have h1 : ((osPlusCoordEquiv n).symm (osPlusCoordEquiv n (stepIdx, s))).1 = stepIdx := by
      rw [Equiv.symm_apply_apply]
    have h2 : ((osPlusCoordEquiv n).symm (osPlusCoordEquiv n (stepIdx, s))).2 = s := by
      rw [Equiv.symm_apply_apply]
    rw [h1, h2]

private lemma map_osPlusPkgEquivSteps (n : ℕ) :
    (packagePMF (osPlusPkgTemplates n)).map (osPlusPkgEquivSteps n) =
      Cslib.Probability.PMF.pi (fun _ : Fin (osPlusSteps n) => osPlusStepPMF n) := by
  classical
  ext w
  have hcard :
      Fintype.card (∀ u : Fin (osPlusSteps n * 3 * n * 5), TemplateSet (osPlusPkgTemplates n u)) =
      (∏ s : Fin 3 × Fin n × Fin 5, Fintype.card (TemplateSet (prefixTemplate n s.2.1.1))) ^
        osPlusSteps n := by
    rw [Fintype.card_congr (osPlusPkgEquivSteps n), Fintype.card_fun, Fintype.card_fin,
      Fintype.card_pi]
  have hpi :
      Cslib.Probability.PMF.pi (fun _ : Fin (osPlusSteps n) => osPlusStepPMF n) w =
      (Fintype.card (∀ u : Fin (osPlusSteps n * 3 * n * 5),
        TemplateSet (osPlusPkgTemplates n u)) : ENNReal)⁻¹ := by
    simp only [Cslib.Probability.PMF.pi_apply, osPlusStepPMF, PMF.uniformOfFintype_apply, hcard,
      Nat.cast_pow, Nat.cast_prod, ENNReal.inv_pow, Finset.prod_const, card_univ, Fintype.card_fin]
    congr 1
    exact (ENNReal.prod_inv_distrib fun _ _ _ _ _ =>
      Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm
  have hpkg : ∀ r, packagePMF (osPlusPkgTemplates n) r =
      (Fintype.card (∀ u : Fin (osPlusSteps n * 3 * n * 5),
        TemplateSet (osPlusPkgTemplates n u)) : ENNReal)⁻¹ :=
    packagePMF_apply_eq_inv (osPlusPkgTemplates n)
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ((osPlusPkgEquivSteps n).symm w)]
  · simp [hpkg, hpi]
  · intro r _ hr
    have hne : w ≠ osPlusPkgEquivSteps n r := fun h => hr (by rw [h]; simp)
    simp [hne]
  · simp

/-- Evaluate one noisy prefix test `(slot, a)` from a step slice `w : OSPlusStepSlice n`. -/
private def osPlusEvalAns {n : ℕ} (i x : BitString n) (slot : Fin 3) (a : ℕ)
    (w : OSPlusStepSlice n) : Bool :=
  if a = 0 then true
  else if ha : a < n then
    decide (∀ c : Fin 5, innerProdMod2 (w (slot, ⟨a, ha⟩, c)).1 x =
      innerProdMod2 (w (slot, ⟨a, ha⟩, c)).1 i)
  else false

/-- Evaluate the triple `(ansLo, ansHi, ansMid)` for an FRPU state from a step slice. -/
private def osPlusEvalStep {n : ℕ} (i x : BitString n) (_t : ℕ) (st : FRPUState (Nat.clog 2 n))
    (w : OSPlusStepSlice n) : Bool × Bool × Bool :=
  (osPlusEvalAns i x 0 st.lo w, osPlusEvalAns i x 1 st.hi w, osPlusEvalAns i x 2 st.mid w)

/-- Right-to-left recursion stepping through `m` remaining FRPU rounds on `w : Fin T → β`. -/
private def osPlusStepRec {k T : ℕ} {β : Type*}
    (stepAns : FRPUState k → β → Bool × Bool × Bool) (w : Fin T → β) :
    (m : ℕ) → m ≤ T → FRPUState k → FRPUState k
  | 0, _, s => s
  | m + 1, hm, s =>
    let ans := stepAns s (w ⟨T - (m + 1), by omega⟩)
    osPlusStepRec stepAns w m (by omega) (s.step ans.1 ans.2.1 ans.2.2)

/-- Evaluating `osPlusFRPUTreeGo` from `rem` steps remaining matches stepping through the remaining
FRPU walk `frpuRun (osPlusEvalStep i x)` and reading the final basis bit. -/
private lemma eval_osPlusFRPUTreeGo_eq {n : ℕ} (hn : 0 < n)
    (r_pkg : ∀ u : Fin (osPlusSteps n * 3 * n * 5), TemplateSet (osPlusPkgTemplates n u))
    (i x : BitString n) :
    ∀ (rem : ℕ) (hrem : rem ≤ osPlusSteps n) (st : FRPUState (Nat.clog 2 n)),
      (osPlusFRPUTreeGo hn r_pkg i rem hrem st).eval
        (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x) =
      let stFinal := osPlusStepRec (osPlusEvalStep i x 0) (osPlusPkgEquivSteps n r_pkg) rem hrem st
      !(x ⟨min stFinal.idx (n - 1), by omega⟩ && !i ⟨min stFinal.idx (n - 1), by omega⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro hrem st
    simp only [osPlusFRPUTreeGo, osPlusStepRec, DecisionTree.eval, Sum.elim_inl]
    cases x ⟨min st.idx (n - 1), by omega⟩ <;> cases i ⟨min st.idx (n - 1), by omega⟩ <;> rfl
  | succ rem ih =>
    intro hrem st
    have hmk (slot : Fin 3) (a : ℕ)
        (tF tT : DecisionTree (Fin n ⊕ Fin (osPlusSteps n * 3 * n * 5)) Bool) :
        (if a = 0 then tT
         else if ha : a < n then
           allMatchTree 5
             (fun c => .inr (osPlusCoordEquiv n (⟨osPlusSteps n - (rem +
               1), by omega⟩, slot, ⟨a, ha⟩, c)))
             (fun c => innerProdMod2 (r_pkg (osPlusCoordEquiv n
               (⟨osPlusSteps n - (rem + 1), by omega⟩, slot, ⟨a, ha⟩, c))).1 i)
             tF tT
         else tF).eval (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x) =
        if osPlusEvalAns i x slot a (osPlusPkgEquivSteps n r_pkg ⟨osPlusSteps n - (rem +
          1), by omega⟩)
        then tT.eval (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x)
        else tF.eval (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x) := by
      simp only [osPlusEvalAns, osPlusPkgEquivSteps, Equiv.coe_fn_mk]
      by_cases h0 : a = 0
      · simp only [h0, ↓reduceIte]
      · by_cases ha : a < n
        · simp only [h0, ha, ↓reduceIte, ↓reduceDIte]
          rw [eval_allMatchTree]
          simp only [Sum.elim_inr]
          by_cases hall : ∀ c : Fin 5,
              innerProdMod2 (r_pkg (osPlusCoordEquiv n
                (⟨osPlusSteps n - (rem + 1), by omega⟩, slot, ⟨a, ha⟩, c))).1 x =
              innerProdMod2 (r_pkg (osPlusCoordEquiv n
                (⟨osPlusSteps n - (rem + 1), by omega⟩, slot, ⟨a, ha⟩, c))).1 i <;>
            simp [hall]
        · simp only [h0, ha, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
    simp only [osPlusFRPUTreeGo]
    rw [hmk 0 st.lo, hmk 1 st.hi, hmk 1 st.hi, hmk 2 st.mid, hmk 2 st.mid, hmk 2 st.mid,
      hmk 2 st.mid]
    dsimp only [osPlusStepRec, osPlusEvalStep]
    have hih := ih (by omega) (st.step
      (osPlusEvalAns i x 0 st.lo
        (osPlusPkgEquivSteps n r_pkg ⟨osPlusSteps n - (rem + 1), by omega⟩))
      (osPlusEvalAns i x 1 st.hi
        (osPlusPkgEquivSteps n r_pkg ⟨osPlusSteps n - (rem + 1), by omega⟩))
      (osPlusEvalAns i x 2 st.mid
        (osPlusPkgEquivSteps n r_pkg ⟨osPlusSteps n - (rem + 1), by omega⟩)))
    dsimp only at hih
    rw [← hih]
    cases osPlusEvalAns i x 0 st.lo
      (osPlusPkgEquivSteps n r_pkg ⟨osPlusSteps n - (rem + 1), by omega⟩) <;>
    cases osPlusEvalAns i x 1 st.hi
      (osPlusPkgEquivSteps n r_pkg ⟨osPlusSteps n - (rem + 1), by omega⟩) <;>
    cases osPlusEvalAns i x 2 st.mid
      (osPlusPkgEquivSteps n r_pkg ⟨osPlusSteps n - (rem + 1), by omega⟩) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]

/-- The right-to-left recursion `osPlusStepRec` matches `frpuRun` on `w`. -/
private lemma frpuStepRec_eq_frpuRun {k T : ℕ} {β : Type*}
    (stepAns : FRPUState k → β → Bool × Bool × Bool) (w : Fin T → β) :
    ∀ (t : ℕ) (ht : t ≤ T),
      osPlusStepRec stepAns w (T - t) (Nat.sub_le T t)
        (frpuRun (fun _ => stepAns) t (fun j => w ⟨j.1, by omega⟩)) =
      frpuRun (fun _ => stepAns) T w := by
  have hgen : ∀ (d : ℕ) (t : ℕ) (ht : t + d = T),
      osPlusStepRec stepAns w d (by omega)
        (frpuRun (fun _ => stepAns) t (fun j => w ⟨j.1, by omega⟩)) =
      frpuRun (fun _ => stepAns) T w := by
    intro d
    induction d with
    | zero =>
      intro t ht
      subst ht
      simp only [osPlusStepRec, Nat.add_zero]
      rfl
    | succ d ih =>
      intro t ht
      dsimp only [osPlusStepRec]
      have hidx : (⟨T - (d + 1), by omega⟩ : Fin T) = ⟨t, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      let st := frpuRun (fun _ => stepAns) t (fun j => w ⟨j.1, by omega⟩)
      have hstep : st.step
          (stepAns st (w ⟨t, by omega⟩)).1
          (stepAns st (w ⟨t, by omega⟩)).2.1
          (stepAns st (w ⟨t, by omega⟩)).2.2 =
          frpuRun (fun _ => stepAns) (t + 1) (fun j => w ⟨j.1, by omega⟩) := by
        simp [st, frpuRun_succ]
      rw [hstep]
      exact ih (t + 1) (by omega)
  intro t ht
  exact hgen (T - t) t (by omega)

/-- **Claim `clm:os2-ub` (Section 3.3 & Appendix B)**: For every `n ≥ 1`, `goodBaseOSPlus n` is a
good base of size `n + 72 * (2 * n + 4) * (3 * Nat.clog 2 n + 30) * 3 * n * 5` (`= O(n^2 log n)`,
hence `≤ O(n^3 log n)`) such that with probability at least `2 / 3` over
`r ← (goodBaseOSPlus n).uniform`, there exists a family of polynomials `qPoly r i` of degree at
most `45 * Nat.clog 2 n + 451` (`= O(log n)`) approximating `GT_i(x)` to error `1 / 6` on
`Y[R_OS++](r, x)` simultaneously for all `i, x ∈ {0, 1}^n`. -/
theorem exists_goodBase_osPlus_approx {n : ℕ} (hn : 0 < n) :
    let B := goodBaseOSPlus n
    let D := 45 * Nat.clog 2 n + 451
    ∃ qPoly : B.Sample → BitString n → BitString B.size → ℝ,
      (∀ r i, qPoly r i ∈ lowDegree ℝ (Fin B.size) D) ∧
      (2 / 3 : ℝ) ≤ (B.uniform.toOuterMeasure
        {r | ∀ (i x : BitString n),
          |qPoly r i (B.oracle r x) - bitVal ℝ (greaterThan i x)| ≤ 1 / 6}).toReal := by
  classical
  intro B D
  have hQcard : Fintype.card (BitString n) ≤ 2 ^ (n + 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine packagedGoodBase_newman_approx hQcard (osPlusPkgTemplates n) greaterThan
    (fun r_pkg i => osPlusFRPUTreeGo hn r_pkg i (osPlusSteps n) le_rfl (FRPUState.root _))
    (fun r_pkg i => (depth_osPlusFRPUTreeGo hn r_pkg i (osPlusSteps n) le_rfl _).trans
      (by simp only [D, osPlusSteps]; omega)) ?_
  intro i x
  let k := Nat.clog 2 n
  have hn_le : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  let targetKey : Fin (2 ^ k) :=
    ⟨(firstDiffKey hn i x).1, lt_of_lt_of_le (firstDiffKey hn i x).2 hn_le⟩
  -- Step-error bound under `osPlusStepPMF n`: union bound over the 3 slots gives `3 * (1/32) ≤
  -- 1/6`.
  have hstep_err : ∀ (t : ℕ) (st : FRPUState k),
      ((osPlusStepPMF n).toOuterMeasure
        {w | osPlusEvalStep i x t st w ≠
          (FRPUState.trueAns targetKey.1 st.lo,
           FRPUState.trueAns targetKey.1 st.hi,
           FRPUState.trueAns targetKey.1 st.mid)}).toReal ≤ 1 / 6 := by
    intro _t st
    have hsub :
        {w : OSPlusStepSlice n | osPlusEvalStep i x _t st w ≠
          (FRPUState.trueAns targetKey.1 st.lo,
           FRPUState.trueAns targetKey.1 st.hi,
           FRPUState.trueAns targetKey.1 st.mid)} ⊆
        {w | osPlusEvalAns i x 0 st.lo w ≠ FRPUState.trueAns targetKey.1 st.lo} ∪
        ({w | osPlusEvalAns i x 1 st.hi w ≠ FRPUState.trueAns targetKey.1 st.hi} ∪
         {w | osPlusEvalAns i x 2 st.mid w ≠ FRPUState.trueAns targetKey.1 st.mid}) := by
      intro w hw
      simp only [Set.mem_ofPred_eq, osPlusEvalStep, ne_eq, Prod.mk.injEq, not_and_or] at hw
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      rcases hw with h0 | h1 | h2
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    have hslot_err (slot : Fin 3) (a : ℕ) :
        ((osPlusStepPMF n).toOuterMeasure
          {w | osPlusEvalAns i x slot a w ≠ FRPUState.trueAns targetKey.1 a}).toReal ≤ 1 / 32 := by
      by_cases ha0 : a = 0
      · subst ha0
        have hempty : {w : OSPlusStepSlice n |
            osPlusEvalAns i x slot 0 w ≠ FRPUState.trueAns targetKey.1 0} = ∅ := by
          ext w; simp [osPlusEvalAns, FRPUState.trueAns_eq_decide]
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]; norm_num
      · by_cases halt : a < n
        · -- Project `osPlusStepPMF n` to the 5 coordinates `(slot, ⟨a, halt⟩, c)`
          let proj (w : OSPlusStepSlice n) (c : Fin 5) : TemplateSet (prefixTemplate n a) :=
            w (slot, ⟨a, halt⟩, c)
          have hmap_proj : (osPlusStepPMF n).map proj =
              Cslib.Probability.PMF.pi (fun _ : Fin 5 =>
                PMF.uniformOfFintype (TemplateSet (prefixTemplate n a))) := by
            let P (s : Fin 3 × Fin n × Fin 5) : Prop := s.1 = slot ∧ s.2.1.1 = a
            let e : OSPlusStepSlice n ≃
                (Fin 5 → TemplateSet (prefixTemplate n a)) ×
                (∀ s : {s : Fin 3 × Fin n × Fin 5 // ¬P s},
                  TemplateSet (prefixTemplate n s.1.2.1.1)) :=
              { toFun := fun w => (proj w, fun s => w s.1)
                invFun := fun p s =>
                  if h : P s then
                    ⟨(p.1 s.2.2).1, by simpa [h.2] using (p.1 s.2.2).2⟩
                  else p.2 ⟨s, h⟩
                left_inv := fun w => by
                  funext ⟨sl, a', c⟩; apply Subtype.ext
                  by_cases h : P (sl, a', c)
                  · simp only [h, ↓reduceDIte, proj]
                    obtain ⟨rfl, ha'⟩ := h
                    have heq : a' = ⟨a, halt⟩ := Fin.ext ha'
                    subst heq; rfl
                  · simp [h]
                right_inv := fun ⟨p1, p2⟩ => by
                  apply Prod.ext
                  · funext c; apply Subtype.ext; simp [proj, P]
                  · funext ⟨s, hs⟩; apply Subtype.ext; simp [hs] }
            have hcard_all : Fintype.card (OSPlusStepSlice n) =
                Fintype.card (Fin 5 → TemplateSet (prefixTemplate n a)) *
                Fintype.card (∀ s : {s : Fin 3 × Fin n × Fin 5 // ¬P s},
                  TemplateSet (prefixTemplate n s.1.2.1.1)) := by
              rw [Fintype.card_congr e, Fintype.card_prod]
            ext v
            have hstep_unif : ∀ w, osPlusStepPMF n w =
                (Fintype.card (OSPlusStepSlice n) : ENNReal)⁻¹ := by
              intro w
              simp only [osPlusStepPMF, Cslib.Probability.PMF.pi_apply, PMF.uniformOfFintype_apply,
                Fintype.card_pi, Nat.cast_prod]
              exact (ENNReal.prod_inv_distrib fun _ _ _ _ _ =>
                Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm
            have hpi_unif : Cslib.Probability.PMF.pi (fun _ : Fin 5 =>
                PMF.uniformOfFintype (TemplateSet (prefixTemplate n a))) v =
                (Fintype.card (Fin 5 → TemplateSet (prefixTemplate n a)) : ENNReal)⁻¹ := by
              simp only [Cslib.Probability.PMF.pi_apply, PMF.uniformOfFintype_apply,
                Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow,
                Finset.prod_const, card_univ]
            rw [PMF.map_apply, tsum_fintype, hpi_unif]
            simp_rw [hstep_unif]
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
            have hfiber : #(univ.filter fun w => v = proj w) =
                Fintype.card (∀ s : {s : Fin 3 × Fin n × Fin 5 // ¬P s},
                  TemplateSet (prefixTemplate n s.1.2.1.1)) := by
              refine Finset.card_bij (fun w _ s => w s.1) ?_ ?_ ?_
              · intro _ _; exact mem_univ _
              · intro w₁ hw₁ w₂ hw₂ heq
                have hv1 : v = proj w₁ := (mem_filter.mp hw₁).2
                have hv2 : v = proj w₂ := (mem_filter.mp hw₂).2
                funext ⟨sl, a', c⟩
                by_cases h : P (sl, a', c)
                · obtain ⟨rfl, ha'⟩ := h
                  have heq' : a' = ⟨a, halt⟩ := Fin.ext ha'
                  subst heq'
                  exact congrFun (hv1.symm.trans hv2) c
                · exact congrFun heq ⟨(sl, a', c), h⟩
              · intro rest _
                refine ⟨e.symm (v, rest), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
                · funext c; apply Subtype.ext; simp [e, proj, P]
                · funext ⟨s, hs⟩; apply Subtype.ext; simp [e, hs]
            rw [hfiber, hcard_all, Nat.cast_mul,
              ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
                (Or.inl (ENNReal.natCast_ne_top _)),
              mul_comm ((Fintype.card (Fin 5 → TemplateSet (prefixTemplate n a)) : ENNReal)⁻¹),
              ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
                (ENNReal.natCast_ne_top _), one_mul]
          have hpre_eq :
              (osPlusStepPMF n).toOuterMeasure
                {w | osPlusEvalAns i x slot a w ≠ FRPUState.trueAns targetKey.1 a} =
              ((osPlusStepPMF n).map proj).toOuterMeasure
                {v | decide (∀ c : Fin 5, innerProdMod2 (v c).1 x = innerProdMod2 (v c).1 i) ≠
                  decide (∀ j : Fin n, prefixTemplate n a j = true → x j = i j)} := by
            rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
            have hmap_val (v) : ((osPlusStepPMF n).map proj) v =
                ∑ w, if v = proj w then osPlusStepPMF n w else 0 := by
              rw [PMF.map_apply, tsum_fintype]
              exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
            symm
            calc ∑ v, Set.indicator _ ⇑((osPlusStepPMF n).map proj) v
                = ∑ v, ∑ w, if v = proj w ∧
                    (decide (∀ c : Fin 5, innerProdMod2 (v c).1 x = innerProdMod2 (v c).1 i) ≠
                      decide (∀ j : Fin n, prefixTemplate n a j = true → x j = i j))
                    then osPlusStepPMF n w else 0 := by
                  refine Finset.sum_congr rfl fun v _ => ?_
                  by_cases hv : decide (∀ c : Fin 5, innerProdMod2 (v c).1 x =
                    innerProdMod2 (v c).1 i) ≠
                      decide (∀ j : Fin n, prefixTemplate n a j = true → x j = i j)
                  · simp only [Set.indicator, Set.mem_ofPred_eq, eq_true hv, ↓reduceIte, hmap_val,
                      and_true]
                  · simp only [Set.indicator, Set.mem_ofPred_eq, hv, ↓reduceIte, and_false,
                      Finset.sum_const_zero]
              _ = ∑ w, ∑ v, if v = proj w ∧
                    (decide (∀ c : Fin 5, innerProdMod2 (v c).1 x = innerProdMod2 (v c).1 i) ≠
                      decide (∀ j : Fin n, prefixTemplate n a j = true → x j = i j))
                    then osPlusStepPMF n w else 0 := Finset.sum_comm
              _ = ∑ w, Set.indicator _ (osPlusStepPMF n) w := by
                  refine Finset.sum_congr rfl fun w _ => ?_
                  rw [Finset.sum_eq_single (proj w)]
                  · have hiff := prefix_agree_iff_le_firstDiffKey hn i x halt
                    have htrue : decide (∀ j : Fin n, prefixTemplate n a j = true → x j = i j) =
                        FRPUState.trueAns targetKey.1 a := by
                      simp [FRPUState.trueAns_eq_decide, targetKey, hiff]
                    simp [Set.indicator, osPlusEvalAns, ha0, halt, htrue, proj]
                  · intro v _ hv; simp [hv]
                  · simp
          rw [hpre_eq, hmap_proj]
          exact (prob_repeat_innerProd_err_le (α := 5) (prefixTemplate n a) x i).trans (by norm_num)
        · have hempty : {w : OSPlusStepSlice n |
              osPlusEvalAns i x slot a w ≠ FRPUState.trueAns targetKey.1 a} = ∅ := by
            ext w
            have hnotle : ¬(a ≤ targetKey.1) := by
              have := (firstDiffKey hn i x).2; simp only [targetKey]; omega
            simp [osPlusEvalAns, ha0, halt, FRPUState.trueAns_eq_decide, hnotle]
          rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]; norm_num
    have hunion (A B : Set (OSPlusStepSlice n)) :
        ((osPlusStepPMF n).toOuterMeasure (A ∪ B)).toReal ≤
          ((osPlusStepPMF n).toOuterMeasure A).toReal +
            ((osPlusStepPMF n).toOuterMeasure B).toReal :=
      (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
        (MeasureTheory.measure_union_le A B)).trans_eq
        (ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))
    have hmono := ENNReal.toReal_mono
      (Cslib.Probability.PMF.toOuterMeasure_ne_top (osPlusStepPMF n) _)
      (MeasureTheory.measure_mono hsub)
    have hu1 := hunion {w | osPlusEvalAns i x 0 st.lo w ≠ FRPUState.trueAns targetKey.1 st.lo}
      ({w | osPlusEvalAns i x 1 st.hi w ≠ FRPUState.trueAns targetKey.1 st.hi} ∪
       {w | osPlusEvalAns i x 2 st.mid w ≠ FRPUState.trueAns targetKey.1 st.mid})
    have hu2 := hunion {w | osPlusEvalAns i x 1 st.hi w ≠ FRPUState.trueAns targetKey.1 st.hi}
      {w | osPlusEvalAns i x 2 st.mid w ≠ FRPUState.trueAns targetKey.1 st.mid}
    linarith [hslot_err 0 st.lo, hslot_err 1 st.hi, hslot_err 2 st.mid, hmono, hu1, hu2]
  -- Apply `frpu_sequential_error_le` at `s = 0`!
  have hseq := frpu_sequential_error_le (k := k) (s := 0)
    (fun _ => osPlusStepPMF n) targetKey (osPlusEvalStep i x) hstep_err
  dsimp only at hseq
  rw [pow_zero, mul_one] at hseq
  -- Push the error event along `osPlusPkgEquivSteps n`
  have hpush_le :
      (packagePMF (osPlusPkgTemplates n)).toOuterMeasure
        {r_pkg | (osPlusFRPUTreeGo hn r_pkg i (osPlusSteps n) le_rfl (FRPUState.root _)).eval
          (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x) ≠ greaterThan i x} ≤
      (Cslib.Probability.PMF.pi (fun _ : Fin (osPlusSteps n) => osPlusStepPMF n)).toOuterMeasure
        {w | (frpuRun (osPlusEvalStep i x) (osPlusSteps n) w).idx ≠ targetKey.1} := by
    rw [← map_osPlusPkgEquivSteps n, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      tsum_fintype, tsum_fintype]
    let S : Set ((u : Fin (osPlusSteps n * 3 * n * 5)) →
        TemplateSet (osPlusPkgTemplates n u)) :=
      {r_pkg | (osPlusFRPUTreeGo hn r_pkg i (osPlusSteps n) le_rfl (FRPUState.root _)).eval
        (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x) ≠ greaterThan i x}
    rw [Fintype.sum_equiv (osPlusPkgEquivSteps n)
      (fun r_pkg => S.indicator (packagePMF (osPlusPkgTemplates n)) r_pkg)
      (fun w => S.indicator (packagePMF (osPlusPkgTemplates n))
        ((osPlusPkgEquivSteps n).symm w))
      (fun r_pkg => by simp)]
    refine Finset.sum_le_sum fun w _ => ?_
    have hprob_eq : ((packagePMF (osPlusPkgTemplates n)).map (osPlusPkgEquivSteps n)) w =
        packagePMF (osPlusPkgTemplates n) ((osPlusPkgEquivSteps n).symm w) := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ((osPlusPkgEquivSteps n).symm w)]
      · simp
      · intro r _ hr
        have hne : w ≠ osPlusPkgEquivSteps n r := fun h => hr (by rw [h]; simp)
        simp [hne]
      · simp
    by_cases hmem : (osPlusPkgEquivSteps n).symm w ∈ S
    · have hw_bad : (frpuRun (osPlusEvalStep i x) (osPlusSteps n) w).idx ≠ targetKey.1 := by
        intro heq
        apply hmem
        rw [eval_osPlusFRPUTreeGo_eq hn ((osPlusPkgEquivSteps n).symm w) i x (osPlusSteps n)
          le_rfl (FRPUState.root _)]
        dsimp only
        have hrun := frpuStepRec_eq_frpuRun (osPlusEvalStep i x 0) w 0 (Nat.zero_le _)
        simp only [Nat.sub_zero, frpuRun_zero] at hrun
        have hidx : min (osPlusStepRec (osPlusEvalStep i x 0)
            (osPlusPkgEquivSteps n ((osPlusPkgEquivSteps n).symm w)) (osPlusSteps n) le_rfl
            (FRPUState.root (Nat.clog 2 n))).idx (n - 1) = (firstDiffKey hn i x).1 := by
          rw [Equiv.apply_symm_apply, hrun,
            show (fun _ : ℕ => osPlusEvalStep i x 0) = osPlusEvalStep i x from rfl, heq]
          have := (firstDiffKey hn i x).2; simp only [targetKey]; omega
        have hfin : (⟨min (osPlusStepRec (osPlusEvalStep i x 0)
            (osPlusPkgEquivSteps n ((osPlusPkgEquivSteps n).symm w)) (osPlusSteps n) le_rfl
            (FRPUState.root (Nat.clog 2 n))).idx (n - 1), by omega⟩ : Fin n) =
            firstDiffKey hn i x := Fin.ext hidx
        rw [hfin, greaterThan_eq_at_firstDiffKey hn i x]
      simp [Set.indicator, hmem, hw_bad, hprob_eq]
    · simp [Set.indicator, hmem]
  have hT_eq : osPlusSteps n = 3 * k + 12 * 0 + 30 := by simp [osPlusSteps, k]
  have hseq' : ∀ T, T = 3 * k + 12 * 0 + 30 →
      ((Cslib.Probability.PMF.pi (fun _ : Fin T => osPlusStepPMF n)).toOuterMeasure
        {w | (frpuRun (osPlusEvalStep i x) T w).idx ≠ targetKey.1}).toReal ≤ 1 / 12 := by
    rintro T rfl; exact hseq
  refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hpush_le).trans ?_
  exact hseq' (osPlusSteps n) hT_eq

/-! ### Corollary `cor:os2-lb`, Theorem `thm:os2-lb`, and Corollary `cor:os-ue-lb` -/

/-- For `n ≥ 10000`, the size of `goodBaseOSPlus n` is at most `n ^ 4`. -/
theorem goodBaseOSPlus_size_le_pow_four {n : ℕ} (hn : 10000 ≤ n) :
    (goodBaseOSPlus n).size ≤ n ^ 4 := by
  have hclog : Nat.clog 2 n ≤ n :=
    Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  rw [goodBaseOSPlus, packagedGoodBase_size]
  simp only [osPlusSteps]
  have h1 : 72 * (2 * n + 4) ≤ 145 * n := by omega
  have h2 : 3 * Nat.clog 2 n + 30 ≤ 4 * n := by omega
  have h3 : (72 * (2 * n + 4)) * ((3 * Nat.clog 2 n + 30) * 3 * n * 5) ≤
      (145 * n) * ((4 * n) * 3 * n * 5) := by
    have ha : (3 * Nat.clog 2 n + 30) * 3 * n * 5 ≤ (4 * n) * 3 * n * 5 := by nlinarith
    exact Nat.mul_le_mul h1 ha
  have h4 : (145 * n) * ((4 * n) * 3 * n * 5) = 8700 * (n * n * n) := by ring
  have h5 : 10000 * (n * n * n) ≤ n ^ 4 := by
    rw [show n ^ 4 = n * (n * n * n) by ring]
    exact Nat.mul_le_mul_right _ hn
  have h6 : n ≤ n * n * n := by nlinarith
  omega

/-- **Corollary `cor:os2-lb` (Section 3.5)**: For every `n ≥ 10000`, with probability at least
`2 / 3` over `r ← (goodBaseOSPlus n).uniform`, every polynomial `p` of degree at most
`⌊n / (16 * log₂ n) - 1⌋₊` fails to approximate `PUR[R_OS++]_r` on `D[R_OS++]_r` to any error
`ε < 1 / 2`. -/
theorem goodBaseOSPlus_pur_inapprox_prob {n : ℕ} (hn : 10000 ≤ n) :
    let B := goodBaseOSPlus n
    let d := Nat.floor ((n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 1)
    (2 / 3 : ℝ) ≤ (B.uniform.toOuterMeasure
      {r | ∀ ε : ℝ, ε < 1 / 2 → ∀ p ∈ lowDegree ℝ (Fin B.size) d,
        ∃ y ∈ B.oracleDomain r, ε < |p y - bitVal ℝ (B.pur r y)|}).toReal := by
  intro B d
  have hgen := goodBase_pur_inapprox_prob (by omega : 2 ≤ n) B
  refine hgen.trans ?_
  have hdle : d ≤ Nat.floor ((n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) - 1) := by
    refine Nat.floor_mono ?_
    have hn_pos : (0 : ℝ) < n := by positivity
    have hB_pos : (0 : ℝ) < B.size := by
      have : 10000 ≤ B.size := by simp only [B, goodBaseOSPlus, packagedGoodBase_size]; omega
      positivity
    have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hlogB_pos : 0 < Real.logb 2 (B.size : ℝ) := by
      have : 1 < B.size := by simp only [B, goodBaseOSPlus, packagedGoodBase_size]; omega
      exact Real.logb_pos (by norm_num) (by exact_mod_cast this)
    have hlogB_le : Real.logb 2 (B.size : ℝ) ≤ 4 * Real.logb 2 (n : ℝ) := by
      have hpow : (B.size : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
        exact_mod_cast goodBaseOSPlus_size_le_pow_four hn
      calc Real.logb 2 (B.size : ℝ)
          ≤ Real.logb 2 ((n : ℝ) ^ (4 : ℕ)) := Real.logb_le_logb_of_le (by norm_num) hB_pos hpow
        _ = 4 * Real.logb 2 (n : ℝ) := by rw [Real.logb_pow]; norm_num
    have hdiv : (n : ℝ) / (16 * Real.logb 2 (n : ℝ)) ≤
      (n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun r hr ε hε p hp => hr ε hε p (lowDegree_mono hdle hp))

/-- **Theorem `thm:os2-lb` & Intro Theorem* (Ordered Search Approximate Degree Lower Bound)**:
There exist absolute constants `c > 0` and `n₀ : ℕ` such that for all `n ≥ n₀` and all
`γ ∈ (0, 1 / 2)`,
`(partialApproxDegree (1 / 2 - γ) (orderedSearchDomain n) (orderedSearch n) : ℝ) +
  Real.logb 2 (1 / γ) ≥ c * (n / (Real.logb 2 n) ^ 2)`. -/
theorem orderedSearch_partialApproxDegree_lb :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n ≥ n₀, ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
      c * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ≤
        (partialApproxDegree (1 / 2 - γ) (orderedSearchDomain n) (orderedSearch n) : ℝ) +
          Real.logb 2 (1 / γ) := by
  refine ⟨1 / 10000000, 100000, by norm_num, ?_⟩
  intro n hn γ hγ0 hγhalf
  let B := goodBaseOSPlus n
  let d := partialApproxDegree (1 / 2 - γ) (orderedSearchDomain n) (orderedSearch n)
  obtain ⟨f, hf_deg, hf_dom, hf_bd⟩ := exists_mem_lowDegree_partialApproxDegree
    (by linarith : (0 : ℝ) ≤ 1 / 2 - γ) (orderedSearchDomain n) (orderedSearch n)
  -- `|f y| ≤ 2` everywhere on `{0, 1}^{2^n}`
  have hf_abs : ∀ y : BitString (2 ^ n), |f y| ≤ 2 := fun y => by
    have hy := hf_bd y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Apply Sherstov's robust polynomial theorem at `η = 1/6`, `M = 2`, `δ = γ / 2`
  obtain ⟨P, hPdeg, hP⟩ := exists_robust_mvPolynomial_sixth hf_deg (M := 2) (δ := γ / 2)
    (by norm_num) hf_abs (by linarith)
  -- Union bound between `clm:os2-ub` and `cor:os2-lb` gives a good sample `r : B.Sample`
  obtain ⟨qPoly, hq_deg, hq_prob⟩ := exists_goodBase_osPlus_approx (by omega : 0 < n)
  have hlb_prob := goodBaseOSPlus_pur_inapprox_prob (by omega : 10000 ≤ n)
  let E₁ : Set B.Sample := {r | ∀ (i x : BitString n),
    |qPoly r i (B.oracle r x) - bitVal ℝ (greaterThan i x)| ≤ 1 / 6}
  let E₂ : Set B.Sample := {r | ∀ ε : ℝ, ε < 1 / 2 →
    ∀ p ∈ lowDegree ℝ (Fin B.size) (Nat.floor ((n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 1)),
      ∃ y ∈ B.oracleDomain r, ε < |p y - bitVal ℝ (B.pur r y)|}
  have hex_r : ∃ r : B.Sample, r ∈ E₁ ∧ r ∈ E₂ := by
    by_contra hnone
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun r h1 h2 => hnone ⟨r, h1, h2⟩
    have hsub : E₁ ⊆ E₂ᶜ := hdisj.subset_compl_right
    have hle := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top B.uniform E₂ᶜ)
      (MeasureTheory.measure_mono hsub)
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl B.uniform E₂
    linarith [hq_prob, hlb_prob]
  obtain ⟨r, hr1, hr2⟩ := hex_r
  -- Compose `P` with `qPoly r (ofNatMSB n j.1)`
  let D_P := 76 * (2 * d + Nat.ceil (Real.logb 2 (160 * 2 / (γ / 2))) + 1)
  let D_q := 45 * Nat.clog 2 n + 451
  let compPoly : BitString B.size → ℝ :=
    fun y => MvPolynomial.eval (fun j : Fin (2 ^ n) => qPoly r (ofNatMSB n j.1) y) P
  have hcomp_deg : compPoly ∈ lowDegree ℝ (Fin B.size) (D_P * D_q) :=
    eval_comp_mem_lowDegree hPdeg fun j => hq_deg r (ofNatMSB n j.1)
  have hcomp_approx : ∀ y ∈ B.oracleDomain r,
      |compPoly y - bitVal ℝ (B.pur r y)| ≤ 1 / 2 - γ / 2 := by
    rintro _ ⟨x, rfl⟩
    let Δ : Fin (2 ^ n) → ℝ := fun j =>
      qPoly r (ofNatMSB n j.1) (B.oracle r x) - bitVal ℝ (osVector x j)
    have hΔ : ∀ j : Fin (2 ^ n), |Δ j| ≤ 1 / 6 := fun j => by
      simpa only [Δ, osVector_eq_greaterThan] using hr1 (ofNatMSB n j.1) x
    have hP_err := hP (osVector x) Δ hΔ
    have hfun : (fun j : Fin (2 ^ n) => bitVal ℝ (osVector x j) + Δ j) =
        fun j => qPoly r (ofNatMSB n j.1) (B.oracle r x) := by
      funext j; simp only [Δ]; ring
    rw [hfun] at hP_err
    have hf_err := hf_dom (osVector x) ⟨x, rfl⟩
    simp only [orderedSearch_osVector] at hf_err
    rw [GoodBase.pur_oracle]
    have htri := abs_sub_le (compPoly (B.oracle r x)) (f (osVector x)) (bitVal ℝ (parity n x))
    linarith
  -- Therefore `D_P * D_q` must exceed `⌊n / (16 log₂ n) - 1⌋₊`
  have hgt : Nat.floor ((n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 1) < D_P * D_q := by
    by_contra hle
    push Not at hle
    obtain ⟨y, hy, herr⟩ :=
      hr2 (1 / 2 - γ / 2) (by linarith) compPoly (lowDegree_mono hle hcomp_deg)
    linarith [hcomp_approx y hy]
  -- Extract the algebraic lower bound on `d + log₂(1 / γ)`
  have hlogn_ge10 : (10 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (1024 : ℝ) ≤ n := by exact_mod_cast (by omega : 1024 ≤ n)
    norm_num; linarith
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hfloor_lt : (n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 2 < (D_P * D_q : ℝ) := by
    have h1 : (n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 1 <
        (Nat.floor ((n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 1) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((Nat.floor ((n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 1) + 1 : ℕ) : ℝ) ≤
        (D_P * D_q : ℝ) := by exact_mod_cast hgt
    push_cast at h2; linarith
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
    have hlt : (2 : ℝ) ^ (Nat.clog 2 n - 1) < n := by
      have h1 : 1 ≤ Nat.clog 2 n := by
        have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n); omega
      have hnat : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
      exact_mod_cast hnat
    have hlog := (Real.lt_logb_iff_rpow_lt (b := 2) (x := ((Nat.clog 2 n - 1 : ℕ) : ℝ))
      (by norm_num) (by positivity : (0 : ℝ) < n)).mpr (by rwa [Real.rpow_natCast])
    have h1 : 1 ≤ Nat.clog 2 n := by
      have := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n); omega
    rw [Nat.cast_sub h1, Nat.cast_one] at hlog
    linarith
  have hDq_le : (D_q : ℝ) ≤ 100 * Real.logb 2 (n : ℝ) := by
    simp only [D_q]; push_cast; linarith
  have hlogγ_ge1 : (1 : ℝ) ≤ Real.logb 2 (1 / γ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    rw [Real.rpow_one, le_div_iff₀ hγ0]; linarith
  have hceil_le : (Nat.ceil (Real.logb 2 (160 * 2 / (γ / 2))) : ℝ) ≤
      Real.logb 2 (1 / γ) + 11 := by
    have harg : 160 * 2 / (γ / 2) = 640 * (1 / γ) := by field_simp [hγ0.ne']; ring
    rw [harg, Real.logb_mul (by norm_num) (by positivity)]
    have h640 : Real.logb 2 640 ≤ 10 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
      norm_num
    have hnn : 0 ≤ Real.logb 2 640 + Real.logb 2 (1 / γ) := by
      have h640_pos : 0 ≤ Real.logb 2 640 :=
        Real.logb_nonneg (by norm_num) (by norm_num)
      linarith
    have hlt := Nat.ceil_lt_add_one hnn
    linarith
  have hDP_le : (D_P : ℝ) ≤ 1000 * ((d : ℝ) + Real.logb 2 (1 / γ)) := by
    simp only [D_P]; push_cast
    linarith [hceil_le, hlogγ_ge1]
  have hprod_le : (D_P * D_q : ℝ) ≤
      100000 * Real.logb 2 (n : ℝ) * ((d : ℝ) + Real.logb 2 (1 / γ)) := by
    calc (D_P * D_q : ℝ)
        ≤ (1000 * ((d : ℝ) + Real.logb 2 (1 / γ))) * (100 * Real.logb 2 (n : ℝ)) :=
          mul_le_mul hDP_le hDq_le (by positivity) (by positivity)
      _ = 100000 * Real.logb 2 (n : ℝ) * ((d : ℝ) + Real.logb 2 (1 / γ)) := by ring
  -- Also `2 ≤ n / (32 * log₂ n)` since `n ≥ 100000` (`log₂ n < n / 64`, proved via `log₂ n ≤ n /
  -- 1000`?
  -- Even simpler: `n / (32 * log₂ n) ≥ 2` iff `64 * log₂ n ≤ n`, and `Real.log x ≤ x`!)
  have h2le : (2 : ℝ) ≤ (n : ℝ) / (32 * Real.logb 2 (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at h1
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
        simpa using this
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr h2
    have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) / 1000 + 9 := by
      have hsub : Real.log ((n : ℝ) / 1000) ≤ (n : ℝ) / 1000 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at hsub
      have h1000 : Real.log 1000 ≤ 10 := by
        refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
        calc (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlogb_le : Real.logb 2 (n : ℝ) ≤ 2 * ((n : ℝ) / 1000 + 9) := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) / 1000 + 9 := by positivity
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith
    have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmain : (n : ℝ) / (32 * Real.logb 2 (n : ℝ)) ≤
      100000 * Real.logb 2 (n : ℝ) * ((d : ℝ) + Real.logb 2 (1 / γ)) := by
    have : (n : ℝ) / (16 * Real.logb 2 (n : ℝ)) = 2 * ((n : ℝ) / (32 * Real.logb 2 (n : ℝ))) := by
      field_simp [hlogn_pos.ne']; ring
    linarith [hfloor_lt, hprod_le, h2le]
  have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < 100000 * Real.logb 2 (n : ℝ))).mpr
    (by linarith : (n : ℝ) / (32 * Real.logb 2 (n : ℝ)) ≤
      ((d : ℝ) + Real.logb 2 (1 / γ)) * (100000 * Real.logb 2 (n : ℝ)))
  have hsimp : (n : ℝ) / (32 * Real.logb 2 (n : ℝ)) / (100000 * Real.logb 2 (n : ℝ)) =
      (1 / 3200000 : ℝ) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) := by
    field_simp [hlogn_pos.ne']; ring
  rw [hsimp] at hdiv
  have hnn : (0 : ℝ) ≤ (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 := by positivity
  linarith

/-- **Constant-error (`ε = 1/3`) approximate degree lower bound for Ordered Search**:
`adeg_{1/3}(OS_{2^n}) = Ω(n / (log₂ n)^2)`. -/
theorem orderedSearch_partialApproxDegreeStd_lb :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n ≥ n₀,
      c * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ≤
        (partialApproxDegreeStd (orderedSearchDomain n) (orderedSearch n) : ℝ) := by
  obtain ⟨c, n₀, hc, hlb⟩ := orderedSearch_partialApproxDegree_lb
  -- Pick `n₁ ≥ max n₀ 1000` large enough that `log₂ 6 ≤ (c / 2) * n / (log₂ n)^2`.
  have hlim : ∃ n₁ : ℕ, n₀ ≤ n₁ ∧ 2 ≤ n₁ ∧
      ∀ n ≥ n₁, Real.logb 2 6 ≤ (c / 2) * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) := by
    have hlog6 : Real.logb 2 6 ≤ 3 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
    -- For `n ≥ 2`, `log₂ n ≤ 2 * n^(1/4)`? Even simpler: `log₂ n ≤ 4 * (n : ℝ)^(1/4)`!
    -- Or even simpler: `log₂ n = log n / log 2 ≤ 2 * (4 * (n^(1/4))) = 8 * n^(1/4)`, so `(log₂ n)^2
    -- ≤ 64 * sqrt n`,
    -- hence `n / (log₂ n)^2 ≥ sqrt n / 64`!
    let K : ℕ := max (max n₀ 4) (Nat.ceil ((64 * 6 / c) ^ 2) + 1)
    refine ⟨K, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (by decide : 2 ≤ 4) (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
    intro n hn
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at h1
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
        simpa using this
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr h2
    have hn_pos : (0 : ℝ) < n := by
      have : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      positivity
    have hlog_quarter : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hn_pos] at h
      linarith
    have hlogb_le : Real.logb 2 (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith [Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ)]
    have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by
        have : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
        exact_mod_cast (by omega : 1 < n))
    have hsq : (Real.logb 2 (n : ℝ)) ^ 2 ≤ 64 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      calc (Real.logb 2 (n : ℝ)) ^ 2
          ≤ (8 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlogb_pos.le hlogb_le 2
        _ = 64 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 64 * (n : ℝ) ^ ((1 / 4 : ℝ) * 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        _ = 64 * (n : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    have hratio : (n : ℝ) ^ (1 / 2 : ℝ) / 64 ≤ (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      nlinarith [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
    have hsqrt_ge : 64 * 6 / c ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hK_le : ((64 * 6 / c) ^ 2 : ℝ) ≤ (n : ℝ) := by
        have h1 : (Nat.ceil ((64 * 6 / c) ^ 2) : ℝ) ≤ n := by
          exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
        exact (Nat.le_ceil _).trans h1
      have hsq_rpow := Real.rpow_le_rpow (by positivity) hK_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hlhs : (((64 * 6 / c) ^ (2 : ℕ)) : ℝ) ^ (1 / 2 : ℝ) = 64 * 6 / c := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    have hge3 : (3 : ℝ) ≤ (c / 2) * ((n : ℝ) ^ (1 / 2 : ℝ) / 64) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : (0 : ℝ) ≤ c / 128)
      have hsimp : (c / 128) * (64 * 6 / c) = 3 := by field_simp [hc.ne']; ring
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ c / 2)
    linarith
  obtain ⟨n₁, hn₀₁, _, hsmall⟩ := hlim
  refine ⟨c / 2, n₁, by linarith, fun n hn => ?_⟩
  have h1 := hlb n (le_trans hn₀₁ hn) (1 / 6) (by norm_num) (by norm_num)
  have h2 : (1 / 2 - 1 / 6 : ℝ) = 1 / 3 := by norm_num
  have h3 : (1 / (1 / 6 : ℝ)) = 6 := by norm_num
  rw [h2, h3] at h1
  linarith [hsmall n hn]

/-- **Corollary `cor:os-ue-lb` (Introduction)**: Every `T`-query quantum algorithm computing
`OS_{2^n}` on `orderedSearchDomain n` with error at most `1 / 2 - γ` (`0 < γ < 1 / 2`) satisfies
`T + log₂(1 / γ) ≥ c * n / (log₂ n)^2`. -/
theorem orderedSearch_quantum_query_lb :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n ≥ n₀, ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
      ∀ {W : Type*} [Fintype W]
        (U : ℕ → Quantum.State (2 ^ n) W →ₗᵢ[ℂ] Quantum.State (2 ^ n) W)
        {ψ₀ : Quantum.State (2 ^ n) W} (_hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
        (S : Finset (Fin (2 ^ n) × Bool × W)),
        (∀ y ∈ orderedSearchDomain n,
          |Quantum.measureProb (Quantum.run U ψ₀ y T) S - bitVal ℝ (orderedSearch n y)| ≤
            1 / 2 - γ) →
        c * ((n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ≤ (T : ℝ) + Real.logb 2 (1 / γ) := by
  obtain ⟨c, n₀, hc, hlb⟩ := orderedSearch_partialApproxDegree_lb
  refine ⟨c / 2, n₀, by linarith, fun n hn γ hγ0 hγhalf W _ U ψ₀ hψ₀ T S hacc => ?_⟩
  have hdeg := partialApproxDegree_le_two_mul_quantum (by linarith : (0 : ℝ) ≤ 1 / 2 - γ)
    U hψ₀ T S hacc
  have hdegR : (partialApproxDegree (1 / 2 - γ) (orderedSearchDomain n) (orderedSearch n) : ℝ) ≤
      2 * (T : ℝ) := by exact_mod_cast hdeg
  have h1 := hlb n hn γ hγ0 hγhalf
  have hlog_pos : 0 ≤ Real.logb 2 (1 / γ) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hγ0).mpr (by linarith))
  linarith

end Papers.arxiv_2303_03921
