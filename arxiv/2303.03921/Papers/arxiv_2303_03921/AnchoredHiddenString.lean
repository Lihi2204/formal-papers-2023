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
public import Papers.arxiv_2303_03921.PackagedGoodBase
public import Papers.arxiv_2303_03921.ParityLowerBound
public import Papers.arxiv_2303_03921.RobustPoly
import CslibFrontier.Probability.PMF.Event
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Degree Lower Bounds for Anchored Hidden String (`AHS`)

This module formalizes Section 4.2 and the Anchored Hidden String lower bounds in Section 4.3 of
Mark Bun and Nadezhda Voronova, "Approximate degree lower bounds for oracle identification
problems" (arXiv:2303.03921), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Claim `clm:ahs-ub`** (`exists_goodBase_ahs_approx`): good base `R_AHS` of size `O(n^3)`
  admitting degree-`4` `(1/6)`-approximating polynomials for all anchored substring indicators
  `φ_{i, s}` simultaneously with probability `≥ 2 / 3`.
- **Corollary `cor:ahs-lb`** (`goodBaseAHS_pur_inapprox_prob`): `PUR[R_AHS]_r` cannot be
  approximated to error `< 1 / 2` in degree `≤ ⌊n / (16 log₂ n) - 1⌋₊` with probability `≥ 2 / 3`.
- **Theorem `thm:ahs-lb`** (`anchoredHiddenString_partialApproxDegree_lb`) and constant-error
  corollary (`anchoredHiddenString_partialApproxDegreeStd_lb`):
  `adeg_{1/2 - γ}(AHS_N) + log₂(1 / γ) ≥ c * n / log₂ n`.
-/

public section

namespace Papers.arxiv_2303_03921

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators

/-! ### Claim `clm:ahs-ub`: Degree-4 Approximating Polynomials for Anchored Substrings -/

/-- Interval template `0^i 1^{len} 0^{n - i - len}` of length `n`. -/
def intervalTemplate (n i len : ℕ) : BitString n :=
  fun k => decide (i ≤ k.1 ∧ k.1 < i + len)

/-- Coordinate index within one `R_AHS` package: `(start i, length len, repeat c)`. -/
abbrev AHSCoord (n : ℕ) : Type :=
  Fin n × Fin (n + 1) × Fin 4

/-- Equivalence `AHSCoord n ≃ Fin (n * (n + 1) * 4)`. -/
def ahsCoordEquiv (n : ℕ) : AHSCoord n ≃ Fin (n * (n + 1) * 4) :=
  ((Equiv.prodAssoc _ _ _).symm.trans
    (finProdFinEquiv.prodCongr (Equiv.refl _))).trans finProdFinEquiv

/-- Single-package template family for `R_AHS`: `4` copies of every contiguous interval template. -/
def ahsPkgTemplates (n : ℕ) : Fin (n * (n + 1) * 4) → BitString n :=
  fun u =>
    let c := (ahsCoordEquiv n).symm u
    intervalTemplate n c.1.1 c.2.1.1

/-- The good base `R_AHS` of Claim `clm:ahs-ub`, of size `n + 72 * (2 * n + 4) * (n * (n + 1) * 4)`
(`= O(n^3)`). -/
def goodBaseAHS (n : ℕ) : GoodBase n :=
  packagedGoodBase n (72 * (2 * n + 4)) (n * (n + 1) * 4) (ahsPkgTemplates n)

/-- Pad an anchored query `(i, len, s)` with zeros outside `[i, i + len)` to an `n`-bit string. -/
private def padAnchored {n : ℕ} (q : AnchoredQuery n) : BitString n :=
  fun j =>
    if h : q.1.1 ≤ j.1 ∧ j.1 < q.1.1 + q.2.1.1 then q.2.2 ⟨j.1 - q.1.1, by omega⟩ else false

private lemma agree_intervalTemplate_padAnchored_iff {n : ℕ} (q : AnchoredQuery n)
    (x : BitString n) :
    (∀ j : Fin n, intervalTemplate n q.1.1 q.2.1.1 j = true → x j = padAnchored q j) ↔
      isAnchoredSubstring q x = true := by
  simp only [intervalTemplate, decide_eq_true_eq, isAnchoredSubstring_eq_true_iff]
  constructor
  · intro h j
    have hlt : q.1.1 + j.1 < n := by have := q.2.1.2; omega
    have hj := h ⟨q.1.1 + j.1, hlt⟩ ⟨Nat.le_add_right _ _, by dsimp only; omega⟩
    have hpad : padAnchored q ⟨q.1.1 + j.1, hlt⟩ = q.2.2 j := by
      have hcond : q.1.1 ≤ q.1.1 + j.1 ∧ q.1.1 + j.1 < q.1.1 + q.2.1.1 :=
        ⟨Nat.le_add_right _ _, by omega⟩
      dsimp only [padAnchored]
      split_ifs
      exact congrArg q.2.2 (Fin.ext (by dsimp only; omega))
    rwa [hpad] at hj
  · intro h j hj
    have hpad : padAnchored q j = q.2.2 ⟨j.1 - q.1.1, by omega⟩ := by
      dsimp only [padAnchored]
      split_ifs
      rfl
    rw [hpad, ← h ⟨j.1 - q.1.1, by omega⟩]
    exact congrArg x (Fin.ext (by dsimp only; omega))

/-- **Claim `clm:ahs-ub` (Section 4.2)**: For every `n : ℕ`, `goodBaseAHS n` is a good base of size
`O(n^3)` such that with probability at least `2 / 3` over `r ← (goodBaseAHS n).uniform`, there
exists a family of degree-`4` polynomials `qPoly r q` approximating every anchored substring
indicator `φ_{i, s}(x)` to error `1 / 6` on `Y[R_AHS](r, x)` simultaneously for all `q, x`. -/
theorem exists_goodBase_ahs_approx (n : ℕ) :
    let B := goodBaseAHS n
    ∃ qPoly : B.Sample → AnchoredQuery n → BitString B.size → ℝ,
      (∀ r q, qPoly r q ∈ lowDegree ℝ (Fin B.size) 4) ∧
      (2 / 3 : ℝ) ≤ (B.uniform.toOuterMeasure
        {r | ∀ (q : AnchoredQuery n) (x : BitString n),
          |qPoly r q (B.oracle r x) - bitVal ℝ (isAnchoredSubstring q x)| ≤ 1 / 6}).toReal := by
  classical
  intro B
  have hQcard : Fintype.card (AnchoredQuery n) ≤ 2 ^ (n + 2) := by
    rw [card_anchoredQuery n]
    exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  let pkgTree (r_pkg : ∀ u : Fin (n * (n + 1) * 4), TemplateSet (ahsPkgTemplates n u))
      (q : AnchoredQuery n) : DecisionTree (Fin n ⊕ Fin (n * (n + 1) * 4)) Bool :=
    allMatchTree 4
      (fun c => .inr (ahsCoordEquiv n (q.1, ⟨q.2.1.1, by omega⟩, c)))
      (fun c => innerProdMod2 (r_pkg (ahsCoordEquiv n (q.1, ⟨q.2.1.1, by omega⟩, c))).1
        (padAnchored q))
      (.leaf false) (.leaf true)
  refine packagedGoodBase_newman_approx hQcard (ahsPkgTemplates n) isAnchoredSubstring pkgTree
    (fun r_pkg q => (depth_allMatchTree 4 _ _ _ _).trans (by simp)) ?_
  intro q x
  let lenFin : Fin (n + 1) := ⟨q.2.1.1, by omega⟩
  let τ := intervalTemplate n q.1.1 q.2.1.1
  let proj (r_pkg : ∀ u : Fin (n * (n + 1) * 4), TemplateSet (ahsPkgTemplates n u)) (c : Fin 4) :
      TemplateSet τ :=
    ⟨(r_pkg (ahsCoordEquiv n (q.1, lenFin, c))).1, by
      simpa [ahsPkgTemplates, τ, lenFin] using (r_pkg (ahsCoordEquiv n (q.1, lenFin, c))).2⟩
  have hmap_proj : (packagePMF (ahsPkgTemplates n)).map proj =
      Cslib.Probability.PMF.pi (fun _ : Fin 4 => PMF.uniformOfFintype (TemplateSet τ)) := by
    let P (u : Fin (n * (n + 1) * 4)) : Prop :=
      ((ahsCoordEquiv n).symm u).1 = q.1 ∧ ((ahsCoordEquiv n).symm u).2.1 = lenFin
    let e : (∀ u : Fin (n * (n + 1) * 4), TemplateSet (ahsPkgTemplates n u)) ≃
        (Fin 4 → TemplateSet τ) ×
        (∀ u : {u : Fin (n * (n + 1) * 4) // ¬P u}, TemplateSet (ahsPkgTemplates n u.1)) :=
      { toFun := fun r => (proj r, fun u => r u.1)
        invFun := fun p u =>
          if h : P u then
            ⟨(p.1 ((ahsCoordEquiv n).symm u).2.2).1, by
              simpa [ahsPkgTemplates, τ, lenFin, h.1, h.2] using
                (p.1 ((ahsCoordEquiv n).symm u).2.2).2⟩
          else p.2 ⟨u, h⟩
        left_inv := fun r => by
          funext u; apply Subtype.ext
          by_cases h : P u
          · simp only [h, ↓reduceDIte, proj]
            have hu : ahsCoordEquiv n (q.1, lenFin, ((ahsCoordEquiv n).symm u).2.2) = u := by
              rw [← h.1, ← h.2]; simp
            rw [hu]
          · simp [h]
        right_inv := fun ⟨p1, p2⟩ => by
          apply Prod.ext
          · funext c; apply Subtype.ext; simp [proj, P]
          · funext ⟨u, hu⟩; apply Subtype.ext; simp [hu] }
    have hcard_all :
        Fintype.card (∀ u : Fin (n * (n + 1) * 4), TemplateSet (ahsPkgTemplates n u)) =
        Fintype.card (Fin 4 → TemplateSet τ) *
        Fintype.card (∀ u : {u : Fin (n * (n + 1) * 4) // ¬P u},
          TemplateSet (ahsPkgTemplates n u.1)) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    ext w
    have hpkg_unif : ∀ r, packagePMF (ahsPkgTemplates n) r =
        (Fintype.card (∀ u : Fin (n * (n + 1) * 4),
          TemplateSet (ahsPkgTemplates n u)) : ENNReal)⁻¹ :=
      packagePMF_apply_eq_inv (ahsPkgTemplates n)
    have hpi_unif :
        Cslib.Probability.PMF.pi (fun _ : Fin 4 => PMF.uniformOfFintype (TemplateSet τ)) w =
        (Fintype.card (Fin 4 → TemplateSet τ) : ENNReal)⁻¹ := by
      simp only [Cslib.Probability.PMF.pi_apply, PMF.uniformOfFintype_apply,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.inv_pow, Finset.prod_const,
        card_univ]
    rw [PMF.map_apply, tsum_fintype, hpi_unif]
    simp_rw [hpkg_unif]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hfiber : #(univ.filter fun r => w = proj r) =
        Fintype.card (∀ u : {u : Fin (n * (n + 1) * 4) // ¬P u},
          TemplateSet (ahsPkgTemplates n u.1)) := by
      refine Finset.card_bij (fun r _ u => r u.1) (fun _ _ => mem_univ _) ?_ ?_
      · intro r₁ hr₁ r₂ hr₂ heq
        have hw1 : w = proj r₁ := (mem_filter.mp hr₁).2
        have hw2 : w = proj r₂ := (mem_filter.mp hr₂).2
        funext u
        by_cases h : P u
        · apply Subtype.ext
          have hu : u = ahsCoordEquiv n (q.1, lenFin, ((ahsCoordEquiv n).symm u).2.2) := by
            rw [← h.1, ← h.2]; simp
          have hc := congrArg Subtype.val
            (congrFun (hw1.symm.trans hw2) ((ahsCoordEquiv n).symm u).2.2)
          dsimp only [proj] at hc
          rw [← hu] at hc
          exact hc
        · exact congrFun heq ⟨u, h⟩
      · intro rest _
        refine ⟨e.symm (w, rest), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · funext c; apply Subtype.ext; simp [e, proj, P]
        · funext ⟨u, hu⟩; apply Subtype.ext; simp [e, hu]
    rw [hfiber, hcard_all, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm ((Fintype.card (Fin 4 → TemplateSet τ) : ENNReal)⁻¹),
      ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
  have hpre_eq :
      (packagePMF (ahsPkgTemplates n)).toOuterMeasure
        {r_pkg | (pkgTree r_pkg q).eval (Sum.elim x fun u => innerProdMod2 (r_pkg u).1 x) ≠
          isAnchoredSubstring q x} =
      ((packagePMF (ahsPkgTemplates n)).map proj).toOuterMeasure
        {w | decide (∀ c : Fin 4, innerProdMod2 (w c).1 x = innerProdMod2 (w c).1 (padAnchored q)) ≠
          decide (∀ j : Fin n, τ j = true → x j = padAnchored q j)} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
    have hmap_val (w) : ((packagePMF (ahsPkgTemplates n)).map proj) w =
        ∑ r, if w = proj r then packagePMF (ahsPkgTemplates n) r else 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    symm
    calc ∑ w, Set.indicator _ ⇑((packagePMF (ahsPkgTemplates n)).map proj) w
        = ∑ w, ∑ r, if w = proj r ∧
            (decide (∀ c : Fin 4,
              innerProdMod2 (w c).1 x = innerProdMod2 (w c).1 (padAnchored q)) ≠
              decide (∀ j : Fin n, τ j = true → x j = padAnchored q j))
            then packagePMF (ahsPkgTemplates n) r else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hw : decide (∀ c : Fin 4,
              innerProdMod2 (w c).1 x = innerProdMod2 (w c).1 (padAnchored q)) ≠
              decide (∀ j : Fin n, τ j = true → x j = padAnchored q j)
          · simp only [Set.indicator, Set.mem_ofPred_eq, eq_true hw, ↓reduceIte, hmap_val, and_true]
          · simp only [Set.indicator, Set.mem_ofPred_eq, hw, ↓reduceIte, and_false,
              Finset.sum_const_zero]
      _ = ∑ r, ∑ w, if w = proj r ∧
            (decide (∀ c : Fin 4,
              innerProdMod2 (w c).1 x = innerProdMod2 (w c).1 (padAnchored q)) ≠
              decide (∀ j : Fin n, τ j = true → x j = padAnchored q j))
            then packagePMF (ahsPkgTemplates n) r else 0 := Finset.sum_comm
      _ = ∑ r, Set.indicator _ (packagePMF (ahsPkgTemplates n)) r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single (proj r)]
          · have heval : (pkgTree r q).eval (Sum.elim x fun u => innerProdMod2 (r u).1 x) =
                decide (∀ c : Fin 4,
                  innerProdMod2 (proj r c).1 x = innerProdMod2 (proj r c).1 (padAnchored q)) := by
              simp only [pkgTree, eval_allMatchTree, Sum.elim_inr, DecisionTree.eval, proj, lenFin]
              split_ifs with h <;> simp [h]
            have htarget : decide (∀ j : Fin n, τ j = true → x j = padAnchored q j) =
                isAnchoredSubstring q x := by
              have hiff := agree_intervalTemplate_padAnchored_iff q x
              cases hq : isAnchoredSubstring q x <;> simp [τ, hiff, hq]
            simp [Set.indicator, heval, htarget]
          · intro w _ hw; simp [hw]
          · simp
  rw [hpre_eq, hmap_proj]
  exact (prob_repeat_innerProd_err_le (α := 4) τ x (padAnchored q)).trans (by norm_num)

/-! ### Corollary `cor:ahs-lb` and Theorem `thm:ahs-lb` -/

/-- For `n ≥ 1200`, the size of `goodBaseAHS n` is at most `n ^ 4`. -/
theorem goodBaseAHS_size_le_pow_four {n : ℕ} (hn : 1200 ≤ n) :
    (goodBaseAHS n).size ≤ n ^ 4 := by
  simp only [goodBaseAHS, packagedGoodBase_size]
  have h1 : 72 * (2 * n + 4) ≤ 145 * n := by omega
  have h2 : n * (n + 1) * 4 ≤ 8 * n * n := by nlinarith
  have h3 : 72 * (2 * n + 4) * (n * (n + 1) * 4) ≤ (145 * n) * (8 * n * n) :=
    Nat.mul_le_mul h1 h2
  nlinarith

/-- **Corollary `cor:ahs-lb` (Section 4.3)**: For every `n ≥ 1200`, with probability at least
`2 / 3` over `r ← (goodBaseAHS n).uniform`, every polynomial `p` of degree at most
`⌊n / (16 * log₂ n) - 1⌋₊` fails to approximate `PUR[R_AHS]_r` on `D[R_AHS]_r` to any error
`ε < 1 / 2`. -/
theorem goodBaseAHS_pur_inapprox_prob {n : ℕ} (hn : 1200 ≤ n) :
    let B := goodBaseAHS n
    let d := Nat.floor ((n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 1)
    (2 / 3 : ℝ) ≤ (B.uniform.toOuterMeasure
      {r | ∀ ε : ℝ, ε < 1 / 2 → ∀ p ∈ lowDegree ℝ (Fin B.size) d,
        ∃ y ∈ B.oracleDomain r, ε < |p y - bitVal ℝ (B.pur r y)|}).toReal := by
  intro B d
  refine (goodBase_pur_inapprox_prob (by omega : 2 ≤ n) B).trans ?_
  have hdle : d ≤ Nat.floor ((n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) - 1) := by
    refine Nat.floor_mono ?_
    have hB_pos : (0 : ℝ) < B.size := by
      have : 1200 ≤ B.size := by simp only [B, goodBaseAHS, packagedGoodBase_size]; omega
      positivity
    have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hlogB_pos : 0 < Real.logb 2 (B.size : ℝ) := by
      have : 1 < B.size := by simp only [B, goodBaseAHS, packagedGoodBase_size]; omega
      exact Real.logb_pos (by norm_num) (by exact_mod_cast this)
    have hlogB_le : Real.logb 2 (B.size : ℝ) ≤ 4 * Real.logb 2 (n : ℝ) := by
      have hpow : (B.size : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
        exact_mod_cast goodBaseAHS_size_le_pow_four hn
      calc Real.logb 2 (B.size : ℝ)
          ≤ Real.logb 2 ((n : ℝ) ^ (4 : ℕ)) :=
            Real.logb_le_logb_of_le (by norm_num) hB_pos hpow
        _ = 4 * Real.logb 2 (n : ℝ) := by rw [Real.logb_pow]; norm_num
    have hdiv : (n : ℝ) / (16 * Real.logb 2 (n : ℝ)) ≤
        (n : ℝ) / (4 * Real.logb 2 (B.size : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun r hr ε hε p hp => hr ε hε p (lowDegree_mono hdle hp))

/-- **Theorem `thm:ahs-lb` (Section 4.3)**: There exist absolute constants `c > 0` and `n₀ : ℕ`
such that for all `n ≥ n₀` and all `γ ∈ (0, 1 / 2)`,
`c * (n / log₂ n) ≤ adeg_{1 / 2 - γ}(AHS_{2^{n+2} - n - 4}) + log₂(1 / γ)`. -/
theorem anchoredHiddenString_partialApproxDegree_lb :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n ≥ n₀, ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
      c * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (partialApproxDegree (1 / 2 - γ)
          (anchoredHiddenStringDomain n) (anchoredHiddenString n) : ℝ) +
          Real.logb 2 (1 / γ) := by
  refine ⟨1 / 128000, 100000, by norm_num, ?_⟩
  intro n hn γ hγ0 hγhalf
  let B := goodBaseAHS n
  let d := partialApproxDegree (1 / 2 - γ) (anchoredHiddenStringDomain n) (anchoredHiddenString n)
  obtain ⟨f, hf_deg, hf_dom, hf_bd⟩ := exists_mem_lowDegree_partialApproxDegree
    (by linarith : (0 : ℝ) ≤ 1 / 2 - γ) (anchoredHiddenStringDomain n) (anchoredHiddenString n)
  have hf_abs : ∀ y, |f y| ≤ 2 := fun y =>
    abs_le.mpr ⟨by linarith [(hf_bd y).1], by linarith [(hf_bd y).2]⟩
  obtain ⟨P, hPdeg, hP⟩ := exists_robust_mvPolynomial_sixth hf_deg (M := 2) (δ := γ / 2)
    (by norm_num) hf_abs (by linarith)
  obtain ⟨qPoly, hq_deg, hq_prob⟩ := exists_goodBase_ahs_approx n
  have hlb_prob := goodBaseAHS_pur_inapprox_prob (by omega : 1200 ≤ n)
  let E₁ : Set B.Sample := {r | ∀ (q : AnchoredQuery n) (x : BitString n),
    |qPoly r q (B.oracle r x) - bitVal ℝ (isAnchoredSubstring q x)| ≤ 1 / 6}
  let E₂ : Set B.Sample := {r | ∀ ε : ℝ, ε < 1 / 2 →
    ∀ p ∈ lowDegree ℝ (Fin B.size) (Nat.floor ((n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 1)),
      ∃ y ∈ B.oracleDomain r, ε < |p y - bitVal ℝ (B.pur r y)|}
  have hex_r : ∃ r : B.Sample, r ∈ E₁ ∧ r ∈ E₂ := by
    by_contra hnone
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun r h1 h2 => hnone ⟨r, h1, h2⟩
    have hle := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top B.uniform E₂ᶜ)
      (MeasureTheory.measure_mono hdisj.subset_compl_right)
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl B.uniform E₂
    linarith [hq_prob, hlb_prob]
  obtain ⟨r, hr1, hr2⟩ := hex_r
  let D_P := 76 * (2 * d + Nat.ceil (Real.logb 2 (160 * 2 / (γ / 2))) + 1)
  let compPoly : BitString B.size → ℝ :=
    fun y => MvPolynomial.eval (fun idx => qPoly r ((equivAnchoredFin n).symm idx) y) P
  have hcomp_deg : compPoly ∈ lowDegree ℝ (Fin B.size) (D_P * 4) :=
    eval_comp_mem_lowDegree hPdeg fun idx => hq_deg r ((equivAnchoredFin n).symm idx)
  have hcomp_approx : ∀ y ∈ B.oracleDomain r,
      |compPoly y - bitVal ℝ (B.pur r y)| ≤ 1 / 2 - γ / 2 := by
    rintro _ ⟨x, rfl⟩
    let Δ : Fin (2 ^ (n + 2) - n - 4) → ℝ := fun idx =>
      qPoly r ((equivAnchoredFin n).symm idx) (B.oracle r x) - bitVal ℝ (ahsVector x idx)
    have hΔ : ∀ idx, |Δ idx| ≤ 1 / 6 := fun idx => by
      simpa only [Δ, ahsVector_apply] using hr1 ((equivAnchoredFin n).symm idx) x
    have hP_err := hP (ahsVector x) Δ hΔ
    have hfun : (fun idx => bitVal ℝ (ahsVector x idx) + Δ idx) =
        fun idx => qPoly r ((equivAnchoredFin n).symm idx) (B.oracle r x) := by
      funext idx; simp only [Δ]; ring
    rw [hfun] at hP_err
    have hf_err := hf_dom (ahsVector x) ⟨x, rfl⟩
    simp only [anchoredHiddenString_ahsVector] at hf_err
    rw [GoodBase.pur_oracle]
    have htri := abs_sub_le (compPoly (B.oracle r x)) (f (ahsVector x)) (bitVal ℝ (parity n x))
    linarith
  have hgt : Nat.floor ((n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 1) < D_P * 4 := by
    by_contra hle
    push Not at hle
    obtain ⟨y, hy, herr⟩ :=
      hr2 (1 / 2 - γ / 2) (by linarith) compPoly (lowDegree_mono hle hcomp_deg)
    linarith [hcomp_approx y hy]
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hfloor_lt : (n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 2 < (D_P * 4 : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 1)
    have h2 : ((Nat.floor ((n : ℝ) / (16 * Real.logb 2 (n : ℝ)) - 1) + 1 : ℕ) : ℝ) ≤
        (D_P * 4 : ℝ) := by exact_mod_cast hgt
    push_cast at h2; linarith
  have hlogγ_ge1 : (1 : ℝ) ≤ Real.logb 2 (1 / γ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one, le_div_iff₀ hγ0]
    linarith
  have hceil_le :
      (Nat.ceil (Real.logb 2 (160 * 2 / (γ / 2))) : ℝ) ≤ Real.logb 2 (1 / γ) + 11 := by
    have harg : 160 * 2 / (γ / 2) = 640 * (1 / γ) := by field_simp [hγ0.ne']; ring
    rw [harg, Real.logb_mul (by norm_num) (by positivity)]
    have h640 : Real.logb 2 640 ≤ 10 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
    have h640_nn : 0 ≤ Real.logb 2 640 := Real.logb_nonneg (by norm_num) (by norm_num)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 640 + Real.logb 2 (1 / γ) by linarith)]
  have hDP4_le : (D_P * 4 : ℝ) ≤ 4000 * ((d : ℝ) + Real.logb 2 (1 / γ)) := by
    simp only [D_P]; push_cast; linarith [hceil_le, hlogγ_ge1]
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
      have hsub := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 1000)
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
      rw [Real.logb, div_le_iff₀ (by linarith)]; nlinarith
    have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmain : (n : ℝ) / (32 * Real.logb 2 (n : ℝ)) ≤ 4000 * ((d : ℝ) + Real.logb 2 (1 / γ)) := by
    have : (n : ℝ) / (16 * Real.logb 2 (n : ℝ)) = 2 * ((n : ℝ) / (32 * Real.logb 2 (n : ℝ))) := by
      field_simp [hlogn_pos.ne']; ring
    linarith [hfloor_lt, hDP4_le, h2le]
  have hdiv : (1 / 128000 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) =
      (n : ℝ) / (32 * Real.logb 2 (n : ℝ)) / 4000 := by
    field_simp [hlogn_pos.ne']; ring
  linarith [hmain, hdiv]

/-- Constant-error (`ε = 1 / 3`) approximate degree lower bound for Anchored Hidden String:
`adeg_{1/3}(AHS_{2^{n+2}-n-4}) = Ω(n / log₂ n)`. -/
theorem anchoredHiddenString_partialApproxDegreeStd_lb :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n ≥ n₀,
      c * ((n : ℝ) / Real.logb 2 (n : ℝ)) ≤
        (partialApproxDegreeStd (anchoredHiddenStringDomain n) (anchoredHiddenString n) : ℝ) := by
  obtain ⟨c, n₀, hc, hlb⟩ := anchoredHiddenString_partialApproxDegree_lb
  let K : ℕ := max (max n₀ 4) (Nat.ceil ((8 * 6 / c) ^ 2) + 1)
  refine ⟨c / 2, K, by linarith, fun n hn => ?_⟩
  have hn_n0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h1 := hlb n hn_n0 (1 / 6) (by norm_num) (by norm_num)
  have h2 : (1 / 2 - 1 / 6 : ℝ) = 1 / 3 := by norm_num
  have h3 : (1 / (1 / 6 : ℝ)) = 6 := by norm_num
  rw [h2, h3] at h1
  have hlog6 : Real.logb 2 6 ≤ 3 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hlogb_le : Real.logb 2 (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hlog_half : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ))
      rw [Real.log_rpow hn_pos] at h; linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        rw [Real.exp_neg] at h1
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
        simpa using this
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr h2
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
  have hratio : (n : ℝ) ^ (1 / 2 : ℝ) / 4 ≤ (n : ℝ) / Real.logb 2 (n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hlogb_pos]
    have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
  have hsqrt_ge : 8 * 6 / c ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hK_le : ((8 * 6 / c) ^ 2 : ℝ) ≤ (n : ℝ) := by
      have hle : (Nat.ceil ((8 * 6 / c) ^ 2) : ℝ) ≤ n := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
      exact (Nat.le_ceil _).trans hle
    have hsq := Real.rpow_le_rpow (by positivity) hK_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hlhs : (((8 * 6 / c) ^ (2 : ℕ)) : ℝ) ^ (1 / 2 : ℝ) = 8 * 6 / c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hge3 : (3 : ℝ) ≤ (c / 2) * ((n : ℝ) / Real.logb 2 (n : ℝ)) := by
    have hmul1 : (c / 8) * (8 * 6 / c) = 6 := by field_simp [hc.ne']
    have hmul2 := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : (0 : ℝ) ≤ c / 8)
    have hmul3 := mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ c / 2)
    linarith
  linarith

end Papers.arxiv_2303_03921
