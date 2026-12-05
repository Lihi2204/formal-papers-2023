module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.MkProtocolDist
public import Papers.arxiv_2312_03076.SubaddSplit
public import Papers.arxiv_2312_03076.SubaddPrune
public import Papers.arxiv_2312_03076.SubaddReduce
public import Papers.arxiv_2312_03076.Trimming
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subadditivity of Marginal Information: Subadditivity of Marginal Information

This module formalizes Section 4 (`subadd.tex`) and Theorem 1.7 (`main.tex:154-156`) of Iyer and
Rao, *XOR Lemmas for Communication via Marginal Information* (arXiv:2312.03076):

* `thm_subadditivity` (`thm:subadditivity`, `subadd.tex:4-10`): subadditivity of marginal
  information for a 2-fold XOR $f \oplus g$ under an independent input distribution, with the
  floored logarithm $\log_2 \max(1, M / I)$ (see `## Formalization Notes` in `README.md`).
* `thm_single_shot_marg_bound` (`lem:single-shot-marg-bound`, `main.tex:154-156`): reducing
  an $n$-fold XOR protocol distribution to a single-coordinate protocol distribution preserving
  the round count $r$ and every message alphabet $M_j$ for $j > 1$.
* `thm_subadditivity_literal_false` and `thm_single_shot_marg_bound_literal_false`: compiling
  counterexamples showing that the unfloored $\log_2(\mathsf{M}_I / I)$ and
  $\log_2(\mathsf{M}_I / (n I))$ bounds fail when $\mathsf{M}_I / (n I) \to 0^+$.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SubadditivityTheorems

universe u

/-- **Theorem (`thm:subadditivity`, `subadd.tex:4-10`, floored-log repair)**:
Let $f(x_1 y_1)$ and $g(x_2 y_2)$ be Boolean functions and let $p(xym)$ be an $r$-round ($r \ge 1$)
protocol distribution with $p(x_1 y_1 x_2 y_2) = \mu_1(x_1 y_1) \mu_2(x_2 y_2)$ and
$\mathsf{M}_I(p, f \oplus g) \le M_{\mathrm{val}}$ for $I \ge 1$ and $M_{\mathrm{val}} \ge 0$.
Then for every $\gamma \in [1/3, 2/3]$, there exist $r$-round protocol distributions
$p_1(x_1 y_1 m^{(1)})$ and $p_2(x_2 y_2 m^{(2)})$ with $p_1(x_1 y_1) = \mu_1(x_1 y_1)$ and
$p_2(x_2 y_2) = \mu_2(x_2 y_2)$ such that
$$\min\{\mathsf{M}_I(p_1, f) - \gamma M_{\mathrm{val}},\;
  \mathsf{M}_I(p_2, g) - (1 - \gamma) M_{\mathrm{val}}\}
  \le 3 I \log_2 \max(1, M_{\mathrm{val}} / I) + 754 I.$$
Note: `p₁` and `p₂` use `SplitM1 Y₂ M` and `SplitM2 X₁ M`, so for every $j > 1$ their $j$-th
message alphabet is literally identical to `M j`. -/
theorem thm_subadditivity {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type u}
    [∀ j, Finite (M j)] [∀ j, Nonempty (M j)]
    {X₁ X₂ Y₁ Y₂ : Type u} [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {μ₁ : PMF (X₁ × Y₁)} {μ₂ : PMF (X₂ × Y₂)}
    {p : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)}
    (hp : IsProtocolDist p) (hp_xy : margXY p = prodInputDist μ₁ μ₂)
    (f : X₁ → Y₁ → Bool) (g : X₂ → Y₂ → Bool)
    {I γ M_val : ℝ} (hI : 1 ≤ I) (hγ_lo : 1 / 3 ≤ γ) (hγ_hi : γ ≤ 2 / 3) (hM_nn : 0 ≤ M_val)
    (hM_ub : marginalInfo I p (fun x y => xor (f x.1 y.1) (g x.2 y.2)) ≤ (M_val : EReal)) :
    ∃ (p₁ : PMF (X₁ × Y₁ × Transcript (SplitM1 Y₂ M)))
      (p₂ : PMF (X₂ × Y₂ × Transcript (SplitM2 X₁ M))),
      IsProtocolDist p₁ ∧ IsProtocolDist p₂ ∧
      margXY p₁ = μ₁ ∧ margXY p₂ = μ₂ ∧
      (marginalInfo I p₁ f ≤
          ((γ * M_val + 3 * I * Real.logb 2 (max 1 (M_val / I)) + 754 * I : ℝ) : EReal) ∨
       marginalInfo I p₂ g ≤
          (((1 - γ) * M_val + 3 * I * Real.logb 2 (max 1 (M_val / I)) + 754 * I : ℝ) : EReal)) := by
  classical
  have := fun j => Fintype.ofFinite (M j)
  have hI_pos : 0 < I := by linarith
  -- Nonemptiness of `X₁, Y₂` from `μ₁, μ₂`.
  have : Nonempty X₁ := let ⟨⟨x₁, _⟩, _⟩ := μ₁.support_nonempty; ⟨x₁⟩
  have : Nonempty Y₁ := let ⟨⟨_, y₁⟩, _⟩ := μ₁.support_nonempty; ⟨y₁⟩
  have : Nonempty X₂ := let ⟨⟨x₂, _⟩, _⟩ := μ₂.support_nonempty; ⟨x₂⟩
  have : Nonempty Y₂ := let ⟨⟨_, y₂⟩, _⟩ := μ₂.support_nonempty; ⟨y₂⟩
  -- Pick a rectangular `q` with `marginalInfoDist I q p (f ⊕ g) ≤ (M_val + 1 : EReal)`.
  have hlt : marginalInfo I p (fun x y => xor (f x.1 y.1) (g x.2 y.2)) < ((M_val +
    1 : ℝ) : EReal) :=
    lt_of_le_of_lt hM_ub (EReal.coe_lt_coe_iff.mpr (by linarith))
  obtain ⟨v, ⟨q, hq_rect, rfl⟩, hv_lt⟩ := sInf_lt_iff.mp hlt
  have hq_ub : marginalInfoDist I q p (fun x y => xor (f x.1 y.1) (g x.2 y.2)) ≤
      ((M_val + 1 : ℝ) : EReal) := hv_lt.le
  rw [hp_xy] at hq_rect
  set hfg : (X₁ × X₂) → (Y₁ × Y₂) → Bool := fun x y => xor (f x.1 y.1) (g x.2 y.2)
  set M1 : ℝ := M_val + 1
  -- Extract `q.support ⊆ p.support` and `condAdv q hfg m ≠ 0` on `q.support`.
  have hq_pt := marginalInfoDist_le_iff.mp hq_ub
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ ht =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hq_pt x y m ht).1))
  -- Define `p₁, p₂, q₁, q₂`.
  let p₁ := splitP1 hr μ₁ p q
  let p₂ := splitP2 μ₂ p q
  let q₁ := splitQ1 q
  let q₂ := splitQ2 q
  refine ⟨p₁, p₂, isProtocolDist_splitP1 hr μ₁ p q, isProtocolDist_splitP2 μ₂ p q,
    margXY_splitP1 hr μ₁ p q, margXY_splitP2 μ₂ p q, ?_⟩
  -- Build maximizing `w`-determined set `G` (`eqn:gmax`) using `exists_max_splitAdvObjective`.
  obtain ⟨G, hG_max⟩ := exists_max_splitAdvObjective q hfg deltaConst
  -- Pointwise cost of `q₁` and `q₂` at `w = (x₁, y₂, m)` (`eqn:subadd1`).
  have h15_14 : ((15 : ℝ) / 14) ^ (15 : ℕ) ≤ 3 := by norm_num
  have hdelta_pow : (1 - deltaConst) ^ (-12 * I / deltaConst) ≤ (3 : ℝ) ^ (12 * I) := by
    have h1 : 1 - deltaConst = (14 : ℝ) / 15 := by norm_num [deltaConst_eq_val]
    have h2 : -12 * I / deltaConst = -(15 : ℝ) * (12 * I) := by
      norm_num [deltaConst_eq_val]; ring
    rw [h1, h2, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 14 / 15),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 14 / 15), ← Real.inv_rpow (by norm_num),
      show ((14 : ℝ) / 15)⁻¹ = (15 : ℝ) / 14 by norm_num,
      show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) h15_14 (by positivity)
  let term1 (x₁ : X₁) (y₁ : Y₁) (y₂ : Y₂) (m : Transcript M) : ℝ :=
    |∑ y₁' : Y₁, ((margYW q (y₁', x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal) *
      boolSign (f x₁ y₁')| ^ (-12 * I / deltaConst) *
    ((q₁ (x₁, y₁, toM1 y₂ m)).toReal / (p₁ (x₁, y₁, toM1 y₂ m)).toReal) ^ I *
    (condXGivenYM q₁ x₁ y₁ (toM1 y₂ m) / condXGivenY μ₁ x₁ y₁) *
    (condYGivenXM q₁ x₁ y₁ (toM1 y₂ m) / condYGivenX μ₁ x₁ y₁)
  let term2 (x₁ : X₁) (x₂ : X₂) (y₂ : Y₂) (m : Transcript M) : ℝ :=
    |∑ x₂' : X₂, ((margXW q (x₂', x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal) *
      boolSign (g x₂' y₂)| ^ (-12 * I / deltaConst) *
    ((q₂ (x₂, y₂, toM2 x₁ m)).toReal / (p₂ (x₂, y₂, toM2 x₁ m)).toReal) ^ I *
    (condXGivenYM q₂ x₂ y₂ (toM2 x₁ m) / condXGivenY μ₂ x₂ y₂) *
    (condYGivenXM q₂ x₂ y₂ (toM2 x₁ m) / condYGivenX μ₂ x₂ y₂)
  -- Key product bound (`eqn:subadd1`): for all `((x₁, x₂), (y₁, y₂), m) ∈ q.support` with `(x₁, y₂,
  -- m) ∈ G`,
  -- `term1 x₁ y₁ y₂ m * term2 x₁ x₂ y₂ m ≤ 2 ^ M1 * (3 * probGivenM q G m) ^ (12 * I)`.
  have hprod_bound : ∀ x₁ x₂ y₁ y₂ m, ((x₁, x₂), (y₁, y₂), m) ∈ q.support → (x₁, y₂, m) ∈ G →
      term1 x₁ y₁ y₂ m * term2 x₁ x₂ y₂ m ≤
        (2 : ℝ) ^ M1 * ((3 : ℝ) * probGivenM q G m) ^ (12 * I) := by
    intro x₁ x₂ y₁ y₂ m hmem hwG
    have hids := subadd_identities hr hp hp_xy hq_rect hsupp f g hmem
    have hq_pos : 0 < (q ((x₁, x₂), (y₁, y₂), m)).toReal := (pmf_toReal_pos_iff q _).mpr hmem
    have hp_pos : 0 < (p ((x₁, x₂), (y₁, y₂), m)).toReal :=
      (pmf_toReal_pos_iff p _).mpr (hsupp hmem)
    have hw_pos : 0 < (margW q (x₁, y₂, m)).toReal :=
      lt_of_lt_of_le hq_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (PMF.le_map_apply q (fun t => (t.1.1, t.2.1.2, t.2.2)) ((x₁, x₂), (y₁, y₂), m)))
    have ⟨_, hadv_ne, hterm_le⟩ := hq_pt (x₁, x₂) (y₁, y₂) m hmem
    have hap := adv_preserving_split q f g
      (by norm_num [deltaConst_eq_val]) (by norm_num [deltaConst_eq_val]) hG_max hwG hw_pos
    dsimp only at hap
    -- Show `|condAdvGivenW q hfg x₁ y₂ m| > 0`.
    have hG_pos : 0 < probGivenM q G m := by
      simp_rw [probGivenM_eq]
      have hnum : (margW q (x₁, y₂, m)).toReal ≤
          ∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G then (margW q (a, b, m)).toReal else 0 := by
        have hle := Finset.single_le_sum
          (f := fun b : Y₂ => if (x₁, b, m) ∈ G then (margW q (x₁, b, m)).toReal else 0)
          (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ y₂)
        exact le_trans (by simpa [hwG] using hle)
          (Finset.single_le_sum (fun _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ x₁))
      have hm_pos : 0 < (margM q m).toReal :=
        lt_of_lt_of_le hq_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
          (PMF.le_map_apply q (fun t => t.2.2) ((x₁, x₂), (y₁, y₂), m)))
      exact div_pos (lt_of_lt_of_le hw_pos hnum) hm_pos
    have hadv_m_pos : 0 < |condAdv q hfg m| := abs_pos.mpr hadv_ne
    have hbase_pos : 0 < (1 - deltaConst) * probGivenM q G m ^ (-deltaConst) *
        |condAdv q hfg m| :=
      mul_pos (mul_pos (by norm_num [deltaConst_eq_val]) (Real.rpow_pos_of_pos hG_pos _)) hadv_m_pos
    have hadv_w_pos : 0 < |condAdvGivenW q hfg x₁ y₂ m| :=
      lt_of_lt_of_le hbase_pos hap
    -- Rewrite `condAdvGivenW` to match `hids.2.2.2`!
    have hadv_w_eq :
        |∑ y₁' : Y₁, ((margYW q (y₁', x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal) *
          boolSign (f x₁ y₁')| *
        |∑ x₂' : X₂, ((margXW q (x₂', x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal) *
          boolSign (g x₂' y₂)| = |condAdvGivenW q hfg x₁ y₂ m| := by
      rw [hids.2.2.2]
      congr 1
      simp_rw [condAdvGivenW_eq]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · refine Finset.sum_congr rfl fun x₂' _ => Finset.sum_congr rfl fun y₁' _ => ?_
        rw [Finset.sum_eq_single y₂]
        · simp [hfg]
        · intro y₂' _ hy₂'; simp [hy₂']
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro x₁' _ hx₁'
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [hx₁']
      · intro hc; exact absurd (Finset.mem_univ _) hc
    -- Multiply `term1 * term2` and apply `hids` + `hap` + `hterm_le`!
    have hrew : term1 x₁ y₁ y₂ m * term2 x₁ x₂ y₂ m =
        |condAdvGivenW q hfg x₁ y₂ m| ^ (-12 * I / deltaConst) *
        ((q ((x₁, x₂), (y₁, y₂), m)).toReal / (p ((x₁, x₂), (y₁, y₂), m)).toReal) ^ I *
        (condXGivenYM q (x₁, x₂) (y₁, y₂) m / condXGivenY (margXY p) (x₁, x₂) (y₁, y₂)) *
        (condYGivenXM q (x₁, x₂) (y₁, y₂) m / condYGivenX (margXY p) (x₁, x₂) (y₁, y₂)) := by
      have h1 := hids.1; have h2 := hids.2.1; have h3 := hids.2.2.1
      rw [margXY_splitP1, margXY_splitP2] at h2 h3
      calc
        term1 x₁ y₁ y₂ m * term2 x₁ x₂ y₂ m =
            (|∑ y₁' : Y₁, ((margYW q (y₁', x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal) *
                boolSign (f x₁ y₁')| ^ (-12 * I / deltaConst) *
              |∑ x₂' : X₂, ((margXW q (x₂', x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal) *
                boolSign (g x₂' y₂)| ^ (-12 * I / deltaConst)) *
            (((q₁ (x₁, y₁, toM1 y₂ m)).toReal / (p₁ (x₁, y₁, toM1 y₂ m)).toReal) ^ I *
              ((q₂ (x₂, y₂, toM2 x₁ m)).toReal / (p₂ (x₂, y₂, toM2 x₁ m)).toReal) ^ I) *
            ((condXGivenYM q₁ x₁ y₁ (toM1 y₂ m) / condXGivenY μ₁ x₁ y₁) *
              (condXGivenYM q₂ x₂ y₂ (toM2 x₁ m) / condXGivenY μ₂ x₂ y₂)) *
            ((condYGivenXM q₁ x₁ y₁ (toM1 y₂ m) / condYGivenX μ₁ x₁ y₁) *
              (condYGivenXM q₂ x₂ y₂ (toM2 x₁ m) / condYGivenX μ₂ x₂ y₂)) := by
          dsimp [term1, term2]; ring
        _ = _ := by
          rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hadv_w_eq,
            ← Real.mul_rpow (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
            h1, h2, h3]
    rw [hrew]
    have hadv_rpow : |condAdvGivenW q hfg x₁ y₂ m| ^ (-12 * I / deltaConst) ≤
        |condAdv q hfg m| ^ (-12 * I / deltaConst) * ((3 : ℝ) * probGivenM q G m) ^ (12 * I) := by
      have hinv := inv_anti₀ hbase_pos hap
      have hstep := Real.rpow_le_rpow (inv_nonneg.mpr hadv_w_pos.le) hinv
        (by norm_num [deltaConst_eq_val]; linarith : (0 : ℝ) ≤ 12 * I / deltaConst)
      have hlhs : |condAdvGivenW q hfg x₁ y₂ m| ^ (-12 * I / deltaConst) =
          (|condAdvGivenW q hfg x₁ y₂ m|⁻¹) ^ (12 * I / deltaConst) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul hadv_w_pos.le]; ring_nf
      rw [hlhs]
      have hrhs_eq : (((1 - deltaConst) * probGivenM q G m ^ (-deltaConst) * |condAdv q hfg m|)⁻¹) ^
          (12 * I / deltaConst) =
          |condAdv q hfg m| ^ (-12 * I / deltaConst) *
            ((1 - deltaConst) ^ (-12 * I / deltaConst) * probGivenM q G m ^ (12 * I)) := by
        have h1d_nn : (0 : ℝ) ≤ (1 - deltaConst)⁻¹ :=
          inv_nonneg.mpr (by norm_num [deltaConst_eq_val])
        have hGm_inv_nn : (0 : ℝ) ≤ (probGivenM q G m ^ (-deltaConst))⁻¹ :=
          inv_nonneg.mpr (Real.rpow_nonneg hG_pos.le _)
        have h12_nn : (0 : ℝ) ≤ ((1 - deltaConst) * probGivenM q G m ^ (-deltaConst))⁻¹ := by
          rw [mul_inv]; exact mul_nonneg h1d_nn hGm_inv_nn
        rw [mul_inv, Real.mul_rpow h12_nn (inv_nonneg.mpr hadv_m_pos.le),
          mul_inv, Real.mul_rpow h1d_nn hGm_inv_nn,
          ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num [deltaConst_eq_val]),
          ← Real.rpow_neg_one, ← Real.rpow_mul (Real.rpow_nonneg hG_pos.le _),
          ← Real.rpow_mul hG_pos.le, ← Real.rpow_neg_one, ← Real.rpow_mul hadv_m_pos.le]
        have hδ : deltaConst * (12 * I / deltaConst) = 12 * I := by
          norm_num [deltaConst_eq_val]; ring
        have he1 : (-deltaConst) * ((-1 : ℝ) * (12 * I / deltaConst)) = 12 * I := by
          calc
            (-deltaConst) * ((-1 : ℝ) * (12 * I / deltaConst)) =
                deltaConst * (12 * I / deltaConst) := by ring
            _ = 12 * I := hδ
        have he2 : (-1 : ℝ) * (12 * I / deltaConst) = -12 * I / deltaConst := by ring
        rw [he1, he2]; ring
      rw [hrhs_eq] at hstep
      refine hstep.trans ?_
      rw [Real.mul_rpow (by norm_num) hG_pos.le]
      have hmul := mul_le_mul_of_nonneg_right hdelta_pow (Real.rpow_nonneg hG_pos.le (12 * I))
      exact mul_le_mul_of_nonneg_left hmul (by positivity)
    have hlog_pow :
        (condXGivenYM q (x₁, x₂) (y₁, y₂) m / condXGivenY (margXY p) (x₁, x₂) (y₁, y₂)) *
        (condYGivenXM q (x₁, x₂) (y₁, y₂) m / condYGivenX (margXY p) (x₁, x₂) (y₁, y₂)) *
        ((q ((x₁, x₂), (y₁, y₂), m)).toReal / (p ((x₁, x₂), (y₁, y₂), m)).toReal) ^ I *
        |condAdv q hfg m| ^ (-12 * I / deltaConst) ≤ (2 : ℝ) ^ M1 := by
      have hle2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hterm_le
      have harg_pos : 0 < (condXGivenYM q (x₁, x₂) (y₁, y₂) m / condXGivenY (margXY p) (x₁, x₂) (y₁,
        y₂)) *
          (condYGivenXM q (x₁, x₂) (y₁, y₂) m / condYGivenX (margXY p) (x₁, x₂) (y₁, y₂)) *
          ((q ((x₁, x₂), (y₁, y₂), m)).toReal / (p ((x₁, x₂), (y₁, y₂), m)).toReal) ^ I *
          |condAdv q hfg m| ^ (-12 * I / deltaConst) := by
        have hμ_pos : 0 < (margXY p ((x₁, x₂), (y₁, y₂))).toReal :=
          lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply p (fun t => (t.1, t.2.1)) ((x₁, x₂), (y₁, y₂), m)))
        have hym_pos : 0 < (margYM q ((y₁, y₂), m)).toReal :=
          lt_of_lt_of_le hq_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply q (fun t => (t.2.1, t.2.2)) ((x₁, x₂), (y₁, y₂), m)))
        have hxm_pos : 0 < (margXM q ((x₁, x₂), m)).toReal :=
          lt_of_lt_of_le hq_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply q (fun t => (t.1, t.2.2)) ((x₁, x₂), (y₁, y₂), m)))
        have hμy_pos : 0 < ((margXY p).map Prod.snd (y₁, y₂)).toReal :=
          lt_of_lt_of_le hμ_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply (margXY p) Prod.snd ((x₁, x₂), (y₁, y₂))))
        have hμx_pos : 0 < ((margXY p).map Prod.fst (x₁, x₂)).toReal :=
          lt_of_lt_of_le hμ_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply (margXY p) Prod.fst ((x₁, x₂), (y₁, y₂))))
        simp_rw [condXGivenYM_eq_div, condYGivenXM_eq_div, condXGivenY_eq_div,
          condYGivenX_eq_div]; positivity
      rwa [Real.rpow_logb (by norm_num) (by norm_num) harg_pos] at hle2
    calc
      _ ≤ (|condAdv q hfg m| ^ (-12 * I / deltaConst) * ((3 : ℝ) * probGivenM q G m) ^ (12 * I)) *
          ((q ((x₁, x₂), (y₁, y₂), m)).toReal / (p ((x₁, x₂), (y₁, y₂), m)).toReal) ^ I *
          (condXGivenYM q (x₁, x₂) (y₁, y₂) m / condXGivenY (margXY p) (x₁, x₂) (y₁, y₂)) *
          (condYGivenXM q (x₁, x₂) (y₁, y₂) m / condYGivenX (margXY p) (x₁, x₂) (y₁, y₂)) := by
        have h1 := mul_le_mul_of_nonneg_right hadv_rpow (by positivity : (0 : ℝ) ≤
          ((q ((x₁, x₂), (y₁, y₂), m)).toReal / (p ((x₁, x₂), (y₁, y₂), m)).toReal) ^ I)
        have h2 := mul_le_mul_of_nonneg_right h1
          (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) : (0 : ℝ) ≤
            condXGivenYM q (x₁, x₂) (y₁, y₂) m / condXGivenY (margXY p) (x₁, x₂) (y₁, y₂))
        exact mul_le_mul_of_nonneg_right h2
          (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) : (0 : ℝ) ≤
            condYGivenXM q (x₁, x₂) (y₁, y₂) m / condYGivenX (margXY p) (x₁, x₂) (y₁, y₂))
      _ = ((condXGivenYM q (x₁, x₂) (y₁, y₂) m / condXGivenY (margXY p) (x₁, x₂) (y₁, y₂)) *
          (condYGivenXM q (x₁, x₂) (y₁, y₂) m / condYGivenX (margXY p) (x₁, x₂) (y₁, y₂)) *
          ((q ((x₁, x₂), (y₁, y₂), m)).toReal / (p ((x₁, x₂), (y₁, y₂), m)).toReal) ^ I *
          |condAdv q hfg m| ^ (-12 * I / deltaConst)) *
          ((3 : ℝ) * probGivenM q G m) ^ (12 * I) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlog_pow (by positivity)
  -- Define `L ⊆ G` (`subadd.tex:125-130`) using `sup_{y₁} term1` and `sup_{x₂} term2`.
  let cost1 (x₁ : X₁) (y₂ : Y₂) (m : Transcript M) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun y₁ : Y₁ =>
      if ((x₁, y₁, toM1 y₂ m) ∈ q₁.support) then term1 x₁ y₁ y₂ m else 0)
  let cost2 (x₁ : X₁) (y₂ : Y₂) (m : Transcript M) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun x₂ : X₂ =>
      if ((x₂, y₂, toM2 x₁ m) ∈ q₂.support) then term2 x₁ x₂ y₂ m else 0)
  let L : Set (X₁ × Y₂ × Transcript M) :=
    { w | w ∈ G ∧ (cost1 w.1 w.2.1 w.2.2) ^ (1 / γ) ≤ (cost2 w.1 w.2.1 w.2.2) ^ (1 / (1 - γ)) }
  let U : Set (Transcript M) :=
    { m | (1 / 2 : ℝ) ≤
      (∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ L then (margW q (x₁, y₂, m)).toReal else 0) /
      (∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ G then (margW q (x₁, y₂, m)).toReal else 0) }
  -- Helper: `cost1 w * cost2 w ≤ 2 ^ M1 * (3 * probGivenM q G m) ^ (12 * I)` for `w ∈ G` with `q(w)
  -- > 0`!
  have hcost_prod : ∀ x₁ y₂ m, (x₁, y₂, m) ∈ G → 0 < (margW q (x₁, y₂, m)).toReal →
      cost1 x₁ y₂ m * cost2 x₁ y₂ m ≤ (2 : ℝ) ^ M1 * ((3 : ℝ) * probGivenM q G m) ^ (12 * I) := by
    intro x₁ y₂ m hwG hw_pos
    obtain ⟨y₁, _, hy₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun y₁ : Y₁ => if ((x₁, y₁, toM1 y₂ m) ∈ q₁.support) then term1 x₁ y₁ y₂ m else 0)
    obtain ⟨x₂, _, hx₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x₂ : X₂ => if ((x₂, y₂, toM2 x₁ m) ∈ q₂.support) then term2 x₁ x₂ y₂ m else 0)
    have hG_nn : 0 ≤ probGivenM q G m := div_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      ENNReal.toReal_nonneg
    dsimp only [cost1, cost2]; rw [hy₁, hx₂]
    split_ifs with h1 h2
    · -- Show `((x₁, x₂), (y₁, y₂), m) ∈ q.support` from `cor_multiplicativity`!
      have hq1_pos : 0 < (margYW q (y₁, x₁, y₂, m)).toReal := by
        rw [← splitQ1_apply hr]; exact (pmf_toReal_pos_iff _ _).mpr h1
      have hq2_pos : 0 < (margXW q (x₂, x₁, y₂, m)).toReal := by
        rw [← splitQ2_apply]; exact (pmf_toReal_pos_iff _ _).mpr h2
      have hq_mem : ((x₁, x₂), (y₁, y₂), m) ∈ q.support := by
        rw [← pmf_toReal_pos_iff]
        have hm := (cor_multiplicativity hq_rect (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) (m :=
          m)).1
        have hpos : 0 < (q ((x₁, x₂), (y₁, y₂), m)).toReal / (margW q (x₁, y₂, m)).toReal := by
          rw [hm]; exact mul_pos (div_pos hq1_pos hw_pos) (div_pos hq2_pos hw_pos)
        exact (div_pos_iff_of_pos_right hw_pos).mp hpos
      exact hprod_bound x₁ x₂ y₁ y₂ m hq_mem hwG
    · rw [mul_zero]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    · rw [zero_mul]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    · rw [mul_zero]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  -- Helper: `(M_val + 1)` log adjustment: `γ * (M_val + 1) + 3 * I * log₂(max 1 ((M_val+1)/I)) +
  -- 750 * I`
  -- `≤ γ * M_val + 3 * I * log₂(max 1 (M_val / I)) + 754 * I`.
  have hM1_adj : ∀ c : ℝ, c ≤ 1 →
      c * M1 + 3 * I * Real.logb 2 (max 1 (M1 / I)) + 750 * I ≤
        c * M_val + 3 * I * Real.logb 2 (max 1 (M_val / I)) + 754 * I := by
    intro c hc
    have hmax_le : max 1 (M1 / I) ≤ 2 * max 1 (M_val / I) := by
      have h1 : M1 / I = M_val / I + 1 / I := by dsimp [M1]; ring
      have h2 : (1 / I : ℝ) ≤ 1 := by rw [div_le_one hI_pos]; exact hI
      exact max_le (by linarith [le_max_left (1 : ℝ) (M_val / I)])
        (by linarith [le_max_left (1 : ℝ) (M_val / I), le_max_right (1 : ℝ) (M_val / I)])
    have hlog_le : Real.logb 2 (max 1 (M1 / I)) ≤ Real.logb 2 (max 1 (M_val / I)) + 1 := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hmax_le
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at this
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 3 * I)
    dsimp [M1] at *; nlinarith
  -- Equivalences `e1 : Transcript (SplitM1 Y₂ M) ≃ Y₂ × Transcript M` and
  -- `e2 : Transcript (SplitM2 X₁ M) ≃ X₁ × Transcript M`.
  let e1 : Transcript (SplitM1 Y₂ M) ≃ Y₂ × Transcript M :=
    { toFun := fromM1 hr
      invFun := fun z => toM1 z.1 z.2
      left_inv := toM1_fromM1 hr
      right_inv := fun ⟨y₂, m⟩ => fromM1_toM1 hr y₂ m }
  let e2 : Transcript (SplitM2 X₁ M) ≃ X₁ × Transcript M :=
    { toFun := fromM2
      invFun := fun z => toM2 z.1 z.2
      left_inv := toM2_fromM2
      right_inv := fun ⟨x₁, m⟩ => fromM2_toM2 x₁ m }
  -- Case split on `q(U) ≥ 1/2` vs `q(U) < 1/2`!
  by_cases hU : (1 / 2 : ℝ) ≤ ∑ m : Transcript M, if m ∈ U then (margM q m).toReal else 0
  · -- Coordinate 1 via `subadd_reduce_coord` on `mapTranscript e1 q₁`, `mapTranscript e1 p₁`!
    left
    have hq1_e1_rect : IsRectangularDist μ₁ (mapTranscript e1 q₁) :=
      isRectangularDist_mapTranscript e1 (isRectangularDist_splitQ1 hr hq_rect)
    have hp1_e1_xy : margXY (mapTranscript e1 p₁) = μ₁ := by
      rw [margXY_mapTranscript, margXY_splitP1]
    have hsupp1 : (mapTranscript e1 q₁).support ⊆ (mapTranscript e1 p₁).support := by
      intro ⟨x₁, y₁, ⟨y₂, m⟩⟩ hmem
      have hq1_pos : 0 < (q₁ (x₁, y₁, toM1 y₂ m)).toReal := by
        have := (pmf_toReal_pos_iff _ _).mpr hmem
        rwa [show (y₂, m) = e1 (toM1 y₂ m) from (fromM1_toM1 hr y₂ m).symm,
          mapTranscript_apply] at this
      rw [splitQ1_apply hr, margYW_apply_toReal] at hq1_pos
      have hne_x2 : ∃ x₂ : X₂, ((x₁, x₂), (y₁, y₂), m) ∈ q.support := by
        by_contra hall; push Not at hall
        have h0 : ∑ x₂ : X₂, (q ((x₁, x₂), (y₁, y₂), m)).toReal = 0 :=
          Finset.sum_eq_zero fun x₂ _ => by
            rw [(q.apply_eq_zero_iff _).mpr (hall x₂), ENNReal.toReal_zero]
        linarith
      obtain ⟨x₂, hx₂⟩ := hne_x2
      have hprod_p := splitP1_mul_splitP2_eq hr hp hp_xy hsupp hx₂
      have hp_pos : 0 < (p ((x₁, x₂), (y₁, y₂), m)).toReal :=
        (pmf_toReal_pos_iff _ _).mpr (hsupp hx₂)
      have hw_pos : 0 < (margW q (x₁, y₂, m)).toReal :=
        lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hx₂)
          (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply q (fun t => (t.1.1, t.2.1.2, t.2.2)) ((x₁, x₂), (y₁, y₂), m)))
      have hp1_pos : 0 < (p₁ (x₁, y₁, toM1 y₂ m)).toReal := by
        by_contra hle
        have h0 : (p₁ (x₁, y₁, toM1 y₂ m)).toReal = 0 :=
          le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
        dsimp [p₁] at h0; rw [h0, zero_mul] at hprod_p; nlinarith
      rw [← pmf_toReal_pos_iff, show (y₂, m) = e1 (toM1 y₂ m) from (fromM1_toM1 hr y₂ m).symm,
        mapTranscript_apply]
      exact hp1_pos
    have hW_eq : ∀ x₁ y₂ m, (coordMargW (mapTranscript e1 q₁) (x₁, y₂, m)).toReal =
        (margW q (x₁, y₂, m)).toReal := fun x₁ y₂ m => by
      rw [coordMargW_apply_toReal, margW_apply_toReal, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [show (y₂, m) = e1 (toM1 y₂ m) from (fromM1_toM1 hr y₂ m).symm,
        mapTranscript_apply, splitQ1_apply hr, margYW_apply_toReal]
    have hM0_eq : ∀ m, (coordMargM0 (mapTranscript e1 q₁) m).toReal = (margM q m).toReal :=
      fun m => by
      rw [coordMargM0_apply_toReal, margM_apply_toReal]
      simp_rw [hW_eq, margW_apply_toReal, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm
    obtain ⟨r₁', hr₁'_rect, hr₁'_ub⟩ := subadd_reduce_coord (A := X₁) (B := Y₁) (W₀ := Y₂) (M₀ :=
      Transcript M)
      hp1_e1_xy hq1_e1_rect hsupp1 f hI hγ_lo hγ_hi (by linarith : 0 ≤ M1)
      (G := G) (L := L) (U := U) (fun _ hw => hw.1)
      (by simpa [hM0_eq] using hU)
      (fun m hmU hm_pos => by
        rw [hM0_eq] at hm_pos
        -- `G` maximizes `splitAdvObjective` against `Set.univ`, where `|condAdv q hfg m| > 0`!
        have hne_m : ∃ x y, (x, y, m) ∈ q.support := by
          by_contra hall; push Not at hall
          have h0 : (margM q m).toReal = 0 := by
            rw [margM_apply_toReal]
            exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
              rw [(q.apply_eq_zero_iff _).mpr (hall x y), ENNReal.toReal_zero]
          linarith
        obtain ⟨x, y, hxy_m⟩ := hne_m
        have hadv_ne : condAdv q hfg m ≠ 0 := (hq_pt x y m hxy_m).2.1
        have hG_pos : 0 < probGivenM q G m := by
          have hU_obj := hG_max m Set.univ
          have hpU : probGivenM q Set.univ m = 1 := by
            simp_rw [probGivenM_eq]
            have hsumW : (∑ a : X₁, ∑ b : Y₂, (margW q (a, b, m)).toReal) = (margM q m).toReal := by
              rw [margM_apply_toReal]; simp only [margW_apply_toReal, Fintype.sum_prod_type]
              calc
                ∑ a : X₁, ∑ b : Y₂, ∑ c : X₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal
                  = ∑ a : X₁, ∑ c : X₂, ∑ b : Y₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            simp [hsumW, div_self hm_pos.ne']
          have hpos_obj : 0 < splitAdvObjective q hfg deltaConst m G := by
            refine lt_of_lt_of_le ?_ hU_obj
            simp_rw [splitAdvObjective_eq]; rw [hpU, Real.one_rpow, one_mul]
            -- `condAdvGivenMG q hfg Set.univ m = condAdv q hfg m`
            have hcU : condAdvGivenMG q hfg Set.univ m = condAdv q hfg m := by
              simp_rw [condAdvGivenMG_eq, condAdv_eq_sum, condXYGivenM_eq_div]
              have hsumW : (∑ a : X₁, ∑ b : Y₂, (margW q (a, b, m)).toReal) =
                (margM q m).toReal := by
                rw [margM_apply_toReal]; simp only [margW_apply_toReal, Fintype.sum_prod_type]
                calc
                  ∑ a : X₁, ∑ b : Y₂, ∑ c : X₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal
                    = ∑ a : X₁, ∑ c : X₂, ∑ b : Y₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              simp only [Set.mem_univ, ↓reduceIte, hsumW]
              rw [div_eq_iff hm_pos.ne']
              simp_rw [condAdvGivenW_eq]; simp_rw [Fintype.sum_prod_type]
              calc
                ∑ a : X₁, ∑ b : Y₂, (margW q (a, b, m)).toReal *
                    ∑ c : X₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal / (margW q (a, b,
                      m)).toReal *
                      boolSign (hfg (a, c) (d, b))
                  = ∑ a : X₁, ∑ b : Y₂, ∑ c : X₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal *
                      boolSign (hfg (a, c) (d, b)) := by
                    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
                    by_cases hwb : (margW q (a, b, m)).toReal = 0
                    · have hq0 : (q ((a, c), (d, b), m)).toReal = 0 := by
                        have hle : (q ((a, c), (d, b), m)).toReal ≤ (margW q (a, b, m)).toReal :=
                          ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                            (PMF.le_map_apply q (fun t => (t.1.1, t.2.1.2, t.2.2))
                              ((a, c), (d, b), m))
                        linarith [ENNReal.toReal_nonneg (a := q ((a, c), (d, b), m))]
                      simp [hwb, hq0]
                    · field_simp [hwb]
                _ = ∑ a : X₁, ∑ c : X₂, ∑ d : Y₁, ∑ b : Y₂, (q ((a, c), (d, b), m)).toReal *
                      boolSign (hfg (a, c) (d, b)) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = (∑ a : X₁, ∑ c : X₂, ∑ d : Y₁, ∑ b : Y₂,
                      (q ((a, c), (d, b), m)).toReal / (margM q m).toReal *
                        boolSign (hfg (a, c) (d, b))) * (margM q m).toReal := by
                    simp_rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
                    field_simp [hm_pos.ne']
            rw [hcU]; exact abs_pos.mpr hadv_ne
          by_contra hle
          have h0 : probGivenM q G m = 0 := le_antisymm (le_of_not_gt hle) (div_nonneg
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            ENNReal.toReal_nonneg)
          simp_rw [splitAdvObjective_eq] at hpos_obj
          rw [h0, Real.zero_rpow (by norm_num [deltaConst_eq_val]), zero_mul] at hpos_obj; linarith
        have hG_eq : coordProbGivenM0 (mapTranscript e1 q₁) G m = probGivenM q G m := by
          simp_rw [coordProbGivenM0_eq, probGivenM_eq]; simp_rw [hW_eq, hM0_eq]
        rw [hG_eq]; refine ⟨hG_pos, ?_⟩
        dsimp only [U, Set.mem_ofPred_eq] at hmU
        simpa only [hW_eq] using hmU)
      (fun x₁ y₁ y₂ m hmem hmU hwL => by
        have hq1_pos : 0 < (q₁ (x₁, y₁, toM1 y₂ m)).toReal := by
          have := (pmf_toReal_pos_iff _ _).mpr hmem
          rwa [show (y₂, m) = e1 (toM1 y₂ m) from (fromM1_toM1 hr y₂ m).symm,
            mapTranscript_apply] at this
        have hmem1 : (x₁, y₁, toM1 y₂ m) ∈ q₁.support := (pmf_toReal_pos_iff _ _).mp hq1_pos
        have hw_pos : 0 < (margW q (x₁, y₂, m)).toReal := by
          rw [splitQ1_apply hr, margYW_apply_toReal] at hq1_pos
          rw [margW_apply_toReal]
          have hle : ∑ x₂ : X₂, (q ((x₁, x₂), (y₁, y₂), m)).toReal ≤
              ∑ x₂ : X₂, ∑ y₁' : Y₁, (q ((x₁, x₂), (y₁', y₂), m)).toReal :=
            Finset.sum_le_sum fun x₂ _ =>
              Finset.single_le_sum (f := fun y₁' : Y₁ => (q ((x₁, x₂), (y₁', y₂), m)).toReal)
                (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y₁)
          linarith
        have hG_eq : coordProbGivenM0 (mapTranscript e1 q₁) G m = probGivenM q G m := by
          simp_rw [coordProbGivenM0_eq, probGivenM_eq]; simp_rw [hW_eq, hM0_eq]
        have hadv_eq : coordCondAdvW (mapTranscript e1 q₁) f x₁ y₂ m =
            ∑ y₁' : Y₁, ((margYW q (y₁', x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal) *
              boolSign (f x₁ y₁') := by
          simp_rw [coordCondAdvW_eq]
          refine Finset.sum_congr rfl fun y₁' _ => ?_
          rw [hW_eq, show (y₂, m) = e1 (toM1 y₂ m) from (fromM1_toM1 hr y₂ m).symm,
            mapTranscript_apply, splitQ1_apply hr]
          simp only [e1, Equiv.coe_fn_mk, fromM1_toM1]
        have hterm_eq :
            |coordCondAdvW (mapTranscript e1 q₁) f x₁ y₂ m| ^ (-12 * I / deltaConst) *
              ((mapTranscript e1 q₁ (x₁, y₁, (y₂, m))).toReal /
                (mapTranscript e1 p₁ (x₁, y₁, (y₂, m))).toReal) ^ I *
              (condXGivenYM (mapTranscript e1 q₁) x₁ y₁ (y₂, m) / condXGivenY μ₁ x₁ y₁) *
              (condYGivenXM (mapTranscript e1 q₁) x₁ y₁ (y₂, m) / condYGivenX μ₁ x₁ y₁) =
            term1 x₁ y₁ y₂ m := by
          have hm1 : (y₂, m) = e1 (toM1 y₂ m) := (fromM1_toM1 hr y₂ m).symm
          have hYM : (margYM (mapTranscript e1 q₁) (y₁, e1 (toM1 y₂ m))).toReal =
              (margYM q₁ (y₁, toM1 y₂ m)).toReal := by
            rw [margYM_apply_toReal, margYM_apply_toReal]
            exact Finset.sum_congr rfl fun _ _ => mapTranscript_apply e1 q₁ _ _ _
          have hXM : (margXM (mapTranscript e1 q₁) (x₁, e1 (toM1 y₂ m))).toReal =
              (margXM q₁ (x₁, toM1 y₂ m)).toReal := by
            rw [margXM_apply_toReal, margXM_apply_toReal]
            exact Finset.sum_congr rfl fun _ _ => mapTranscript_apply e1 q₁ _ _ _
          dsimp [term1]
          rw [hadv_eq, hm1, mapTranscript_apply, mapTranscript_apply]
          simp_rw [condXGivenYM_eq_div, condYGivenXM_eq_div]
          rw [mapTranscript_apply, hYM, hXM]
        -- Extract `term1 ≤ cost1 ≤ (cost1 * cost2)^γ ≤ ...`!
        have hterm1_nn : 0 ≤ term1 x₁ y₁ y₂ m := by
          dsimp [term1]
          exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _))
            (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
            (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        have hc1_le : term1 x₁ y₁ y₂ m ≤ cost1 x₁ y₂ m := by
          have hsup := Finset.le_sup' (f := fun y₁' : Y₁ =>
            if ((x₁, y₁', toM1 y₂ m) ∈ q₁.support) then term1 x₁ y₁' y₂ m else 0)
            (Finset.mem_univ y₁)
          dsimp only [cost1]
          exact le_trans (by simp [hmem1]) hsup
        have hc1_nn : 0 ≤ cost1 x₁ y₂ m := le_trans hterm1_nn hc1_le
        have hc2_nn : 0 ≤ cost2 x₁ y₂ m := by
          obtain ⟨x₂, _, hx₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun x₂ : X₂ => if ((x₂, y₂, toM2 x₁ m) ∈ q₂.support) then term2 x₁ x₂ y₂ m else 0)
          dsimp only [cost2]; rw [hx₂]
          split_ifs
          · dsimp [term2]
            exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _))
              (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
              (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
          · exact le_rfl
        have hc1_pow : cost1 x₁ y₂ m ≤ (cost1 x₁ y₂ m * cost2 x₁ y₂ m) ^ γ := by
          have h1 : (cost1 x₁ y₂ m) ^ (1 - γ) ≤ (cost2 x₁ y₂ m) ^ γ := by
            have := Real.rpow_le_rpow (by positivity) hwL.2 (by nlinarith : 0 ≤ γ * (1 - γ))
            rw [← Real.rpow_mul hc1_nn, ← Real.rpow_mul hc2_nn] at this
            have he1 : 1 / γ * (γ * (1 - γ)) = 1 - γ := by field_simp [show γ ≠ 0 by linarith]
            have he2 : 1 / (1 - γ) * (γ * (1 - γ)) = γ := by field_simp [show 1 - γ ≠ 0 by linarith]
            rwa [he1, he2] at this
          rw [Real.mul_rpow hc1_nn hc2_nn]
          calc
            cost1 x₁ y₂ m = cost1 x₁ y₂ m ^ γ * cost1 x₁ y₂ m ^ (1 - γ) := by
              rw [← Real.rpow_add_of_nonneg hc1_nn (by linarith) (by linarith), add_sub_cancel,
                Real.rpow_one]
            _ ≤ cost1 x₁ y₂ m ^ γ * cost2 x₁ y₂ m ^ γ :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc1_nn γ)
        have hGm_nn : 0 ≤ probGivenM q G m := div_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          ENNReal.toReal_nonneg
        have hcost_le : term1 x₁ y₁ y₂ m ≤
            (2 : ℝ) ^ (γ * M1) * ((3 : ℝ) * probGivenM q G m) ^ (12 * γ * I) := by
          calc
            term1 x₁ y₁ y₂ m ≤ cost1 x₁ y₂ m := hc1_le
            _ ≤ (cost1 x₁ y₂ m * cost2 x₁ y₂ m) ^ γ := hc1_pow
            _ ≤ ((2 : ℝ) ^ M1 * ((3 : ℝ) * probGivenM q G m) ^ (12 * I)) ^ γ :=
                Real.rpow_le_rpow (mul_nonneg hc1_nn hc2_nn) (hcost_prod x₁ y₂ m hwL.1 hw_pos)
                  (by linarith)
            _ = _ := by
                rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by linarith)]
                ring_nf
        have hne_adv : coordCondAdvW (mapTranscript e1 q₁) f x₁ y₂ m ≠ 0 := by
          intro h0
          -- `q₁(x₁, y₁, toM1 y₂ m) > 0` implies `∃ x₂`, so `((x₁, x₂), (y₁, y₂), m) ∈ q.support`!
          rw [splitQ1_apply hr, margYW_apply_toReal] at hq1_pos
          have hne_x2 : ∃ x₂ : X₂, ((x₁, x₂), (y₁, y₂), m) ∈ q.support := by
            by_contra hall; push Not at hall
            have hsum0 : ∑ x₂ : X₂, (q ((x₁, x₂), (y₁, y₂), m)).toReal = 0 :=
              Finset.sum_eq_zero fun x₂ _ => by
                rw [(q.apply_eq_zero_iff _).mpr (hall x₂), ENNReal.toReal_zero]
            linarith
          obtain ⟨x₂, hx₂⟩ := hne_x2
          have hids := subadd_identities hr hp hp_xy hq_rect hsupp f g hx₂
          rw [hadv_eq] at h0
          have h0' := hids.2.2.2; rw [h0, abs_zero, zero_mul] at h0'
          have hap := adv_preserving_split q f g (by norm_num [deltaConst_eq_val])
            (by norm_num [deltaConst_eq_val])
            hG_max hwL.1 hw_pos
          -- `condAdvGivenW q hfg x₁ y₂ m = 0` contradicts `hap` and `condAdv q hfg m ≠ 0`!
          have hEqW : |condAdvGivenW q hfg x₁ y₂ m| = 0 := by
            rw [← h0'.symm]
            congr 1; simp_rw [condAdvGivenW_eq]; simp_rw [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single x₁]
            · refine Finset.sum_congr rfl fun x₂' _ => Finset.sum_congr rfl fun y₁' _ => ?_
              rw [Finset.sum_eq_single y₂]; · simp [hfg]
              · intro y₂' _ hy₂'; simp [hy₂']
              · intro hc; exact absurd (Finset.mem_univ _) hc
            · intro x₁' _ hx₁'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [hx₁']
            · intro hc; exact absurd (Finset.mem_univ _) hc
          have hadv_m_ne : condAdv q hfg m ≠ 0 := (hq_pt (x₁, x₂) (y₁, y₂) m hx₂).2.1
          have hG_pos' : 0 < probGivenM q G m := by
            simp_rw [probGivenM_eq]
            have hm_pos : 0 < (margM q m).toReal :=
              lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hx₂)
                (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                  (PMF.le_map_apply q (fun t => t.2.2) ((x₁, x₂), (y₁, y₂), m)))
            have hnum : (margW q (x₁, y₂, m)).toReal ≤
                ∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G then (margW q (a, b, m)).toReal else 0 := by
              have hle := Finset.single_le_sum
                (f := fun b : Y₂ => if (x₁, b, m) ∈ G then (margW q (x₁, b, m)).toReal else 0)
                (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ y₂)
              exact le_trans (by simpa [hwL.1] using hle)
                (Finset.single_le_sum (fun _ _ =>
                  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
                  (Finset.mem_univ x₁))
            exact div_pos (lt_of_lt_of_le hw_pos hnum) hm_pos
          dsimp only at hap
          have hpos_lhs : 0 < (1 -
            deltaConst) * probGivenM q G m ^ (-deltaConst) * |condAdv q hfg m| :=
            mul_pos (mul_pos (by norm_num [deltaConst_eq_val]) (Real.rpow_pos_of_pos hG_pos' _))
              (abs_pos.mpr hadv_m_ne)
          linarith
        refine ⟨hne_adv, ?_⟩
        rw [hterm_eq, hG_eq]; exact hcost_le)
    -- Map `r₁'` back along `e1.symm`!
    have hr1_rect : IsRectangularDist μ₁ (mapTranscript e1.symm r₁') :=
      isRectangularDist_mapTranscript e1.symm hr₁'_rect
    have hr1_eq : marginalInfoDist I (mapTranscript e1.symm r₁') p₁ f =
        marginalInfoDist I r₁' (mapTranscript e1 p₁) f := by
      have hp1_id : mapTranscript e1.symm (mapTranscript e1 p₁) = p₁ := by
        ext ⟨x, y, m⟩
        refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
        conv_lhs => rw [show m = e1.symm (e1 m) from (e1.symm_apply_apply m).symm]
        rw [mapTranscript_apply, mapTranscript_apply]
      conv_lhs => rw [← hp1_id]
      exact marginalInfoDist_mapTranscript e1.symm I r₁' (mapTranscript e1 p₁) f
    refine (marginalInfo_le_marginalInfoDist (by rwa [margXY_splitP1])).trans ?_
    rw [hr1_eq]
    exact hr₁'_ub.trans (EReal.coe_le_coe_iff.mpr (hM1_adj γ (by linarith)))
  · -- Coordinate 2 via `subadd_reduce_coord` on `mapTranscript e2 (swapDist q₂)`,
    -- `mapTranscript e2 (swapDist p₂)`!
    right
    let q₂s := mapTranscript e2 (swapDist q₂)
    let p₂s := mapTranscript e2 (swapDist p₂)
    have hq2s_rect : IsRectangularDist (μ₂.map Prod.swap) q₂s :=
      isRectangularDist_mapTranscript e2
        (isRectangularDist_swapDist (isRectangularDist_splitQ2 hq_rect))
    have hp2s_xy : margXY p₂s = μ₂.map Prod.swap := by
      rw [margXY_mapTranscript, margXY_swapDist, margXY_splitP2]
    have hsupp2 : q₂s.support ⊆ p₂s.support := by
      intro ⟨y₂, x₂, ⟨x₁, m⟩⟩ hmem
      have hq2_pos : 0 < (q₂ (x₂, y₂, toM2 x₁ m)).toReal := by
        have := (pmf_toReal_pos_iff _ _).mpr hmem
        rwa [show (x₁, m) = e2 (toM2 x₁ m) from (fromM2_toM2 x₁ m).symm,
          mapTranscript_apply, swapDist_apply] at this
      rw [splitQ2_apply, margXW_apply_toReal] at hq2_pos
      have hne_y1 : ∃ y₁ : Y₁, ((x₁, x₂), (y₁, y₂), m) ∈ q.support := by
        by_contra hall; push Not at hall
        have hsum0 : ∑ y₁ : Y₁, (q ((x₁, x₂), (y₁, y₂), m)).toReal = 0 :=
          Finset.sum_eq_zero fun y₁ _ => by
            rw [(q.apply_eq_zero_iff _).mpr (hall y₁), ENNReal.toReal_zero]
        linarith
      obtain ⟨y₁, hy₁⟩ := hne_y1
      have hprod_p := splitP1_mul_splitP2_eq hr hp hp_xy hsupp hy₁
      have hp_pos : 0 < (p ((x₁, x₂), (y₁, y₂), m)).toReal :=
        (pmf_toReal_pos_iff _ _).mpr (hsupp hy₁)
      have hw_pos : 0 < (margW q (x₁, y₂, m)).toReal :=
        lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hy₁)
          (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
            (PMF.le_map_apply q (fun t => (t.1.1, t.2.1.2, t.2.2)) ((x₁, x₂), (y₁, y₂), m)))
      have hp2_pos : 0 < (p₂ (x₂, y₂, toM2 x₁ m)).toReal := by
        by_contra hle
        have h0 : (p₂ (x₂, y₂, toM2 x₁ m)).toReal = 0 :=
          le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
        dsimp [p₂] at h0; rw [h0, mul_zero] at hprod_p; nlinarith
      rw [← pmf_toReal_pos_iff, show (x₁, m) = e2 (toM2 x₁ m) from (fromM2_toM2 x₁ m).symm,
        mapTranscript_apply, swapDist_apply]
      exact hp2_pos
    let G2 : Set (Y₂ × X₁ × Transcript M) := { w | (w.2.1, w.1, w.2.2) ∈ G }
    let L2 : Set (Y₂ × X₁ × Transcript M) := { w | (w.2.1, w.1, w.2.2) ∈ G \ L }
    let U2 : Set (Transcript M) := Uᶜ
    have hW_eq : ∀ y₂ x₁ m, (coordMargW q₂s (y₂, x₁, m)).toReal = (margW q (x₁, y₂, m)).toReal :=
      fun y₂ x₁ m => by
        rw [coordMargW_apply_toReal, margW_apply_toReal]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [show (x₁, m) = e2 (toM2 x₁ m) from (fromM2_toM2 x₁ m).symm,
          show q₂s = mapTranscript e2 (swapDist q₂) from rfl,
          mapTranscript_apply, swapDist_apply, splitQ2_apply, margXW_apply_toReal]
    have hM0_eq : ∀ m, (coordMargM0 q₂s m).toReal = (margM q m).toReal := fun m => by
      rw [coordMargM0_apply_toReal, margM_apply_toReal]
      simp_rw [hW_eq, margW_apply_toReal, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x₂ _ => Finset.sum_comm
    have hU2_mass : (1 / 2 : ℝ) ≤
      ∑ m : Transcript M, if m ∈ U2 then (coordMargM0 q₂s m).toReal else 0 := by
      simp_rw [hM0_eq]
      have htot : (∑ m : Transcript M, if m ∈ U then (margM q m).toReal else 0) +
          (∑ m : Transcript M, if m ∈ U2 then (margM q m).toReal else 0) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc
          _ = ∑ m : Transcript M, (margM q m).toReal :=
            Finset.sum_congr rfl fun m _ => by by_cases hm : m ∈ U <;> simp [U2, hm]
          _ = 1 := PMF.sum_toReal _
      linarith
    obtain ⟨r₂', hr₂'_rect, hr₂'_ub⟩ := subadd_reduce_coord (A := Y₂) (B := X₂) (W₀ := X₁) (M₀ :=
      Transcript M)
      hp2s_xy hq2s_rect hsupp2 (swapBoolFn g) hI
      (by linarith : 1 / 3 ≤ 1 - γ) (by linarith : 1 - γ ≤ 2 / 3) (by linarith : 0 ≤ M1)
      (G := G2) (L := L2) (U := U2) (fun _ hw => hw.1) (by convert hU2_mass)
      (fun m hmU2 hm_pos => by
        rw [hM0_eq] at hm_pos
        have hne_m : ∃ x y, (x, y, m) ∈ q.support := by
          by_contra hall; push Not at hall
          have h0 : (margM q m).toReal = 0 := by
            rw [margM_apply_toReal]
            exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
              rw [(q.apply_eq_zero_iff _).mpr (hall x y), ENNReal.toReal_zero]
          linarith
        obtain ⟨x, y, hxy_m⟩ := hne_m
        have hadv_ne : condAdv q hfg m ≠ 0 := (hq_pt x y m hxy_m).2.1
        have hG_pos : 0 < probGivenM q G m := by
          have hU_obj := hG_max m Set.univ
          have hpU : probGivenM q Set.univ m = 1 := by
            simp_rw [probGivenM_eq]
            have hsumW : (∑ a : X₁, ∑ b : Y₂, (margW q (a, b, m)).toReal) = (margM q m).toReal := by
              rw [margM_apply_toReal]; simp only [margW_apply_toReal, Fintype.sum_prod_type]
              calc
                ∑ a : X₁, ∑ b : Y₂, ∑ c : X₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal
                  = ∑ a : X₁, ∑ c : X₂, ∑ b : Y₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            simp [hsumW, div_self hm_pos.ne']
          have hpos_obj : 0 < splitAdvObjective q hfg deltaConst m G := by
            refine lt_of_lt_of_le ?_ hU_obj
            simp_rw [splitAdvObjective_eq]; rw [hpU, Real.one_rpow, one_mul]
            have hcU : condAdvGivenMG q hfg Set.univ m = condAdv q hfg m := by
              simp_rw [condAdvGivenMG_eq, condAdv_eq_sum, condXYGivenM_eq_div]
              have hsumW : (∑ a : X₁, ∑ b : Y₂, (margW q (a, b, m)).toReal) =
                (margM q m).toReal := by
                rw [margM_apply_toReal]; simp only [margW_apply_toReal, Fintype.sum_prod_type]
                calc
                  ∑ a : X₁, ∑ b : Y₂, ∑ c : X₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal
                    = ∑ a : X₁, ∑ c : X₂, ∑ b : Y₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              simp only [Set.mem_univ, ↓reduceIte, hsumW]
              rw [div_eq_iff hm_pos.ne']
              simp_rw [condAdvGivenW_eq]; simp_rw [Fintype.sum_prod_type]
              calc
                ∑ a : X₁, ∑ b : Y₂, (margW q (a, b, m)).toReal *
                    ∑ c : X₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal / (margW q (a, b,
                      m)).toReal *
                      boolSign (hfg (a, c) (d, b))
                  = ∑ a : X₁, ∑ b : Y₂, ∑ c : X₂, ∑ d : Y₁, (q ((a, c), (d, b), m)).toReal *
                      boolSign (hfg (a, c) (d, b)) := by
                    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
                    by_cases hwb : (margW q (a, b, m)).toReal = 0
                    · have hq0 : (q ((a, c), (d, b), m)).toReal = 0 := by
                        have hle : (q ((a, c), (d, b), m)).toReal ≤ (margW q (a, b, m)).toReal :=
                          ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                            (PMF.le_map_apply q (fun t => (t.1.1, t.2.1.2, t.2.2))
                              ((a, c), (d, b), m))
                        linarith [ENNReal.toReal_nonneg (a := q ((a, c), (d, b), m))]
                      simp [hwb, hq0]
                    · field_simp [hwb]
                _ = ∑ a : X₁, ∑ c : X₂, ∑ d : Y₁, ∑ b : Y₂, (q ((a, c), (d, b), m)).toReal *
                      boolSign (hfg (a, c) (d, b)) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = (∑ a : X₁, ∑ c : X₂, ∑ d : Y₁, ∑ b : Y₂,
                      (q ((a, c), (d, b), m)).toReal / (margM q m).toReal *
                        boolSign (hfg (a, c) (d, b))) * (margM q m).toReal := by
                    simp_rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
                    field_simp [hm_pos.ne']
            rw [hcU]; exact abs_pos.mpr hadv_ne
          by_contra hle
          have h0 : probGivenM q G m = 0 := le_antisymm (le_of_not_gt hle) (div_nonneg
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            ENNReal.toReal_nonneg)
          simp_rw [splitAdvObjective_eq] at hpos_obj
          rw [h0, Real.zero_rpow (by norm_num [deltaConst_eq_val]), zero_mul] at hpos_obj; linarith
        have hG_eq : coordProbGivenM0 q₂s G2 m = probGivenM q G m := by
          simp_rw [coordProbGivenM0_eq, probGivenM_eq]; simp_rw [hW_eq, hM0_eq, G2]
          dsimp; rw [Finset.sum_comm]
        rw [hG_eq]; refine ⟨hG_pos, ?_⟩
        -- Since `m ∉ U`, `q(L | m, G) < 1/2`, so `q(G \ L | m, G) ≥ 1/2`!
        have hnotU : (∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ L then (margW q (x₁, y₂,
          m)).toReal else 0) /
            (∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ G then (margW q (x₁, y₂,
              m)).toReal else 0) < 1 / 2 :=
          lt_of_not_ge hmU2
        have hqGm_pos : 0 < ∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ G then (margW q (x₁, y₂,
          m)).toReal else 0 :=
          (div_pos_iff_of_pos_right hm_pos).mp hG_pos
        have hsum_split :
            (∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ L then (margW q (x₁, y₂, m)).toReal else 0) +
            (∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ G \ L then (margW q (x₁, y₂,
              m)).toReal else 0) =
            ∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ G then (margW q (x₁, y₂, m)).toReal else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          by_cases hG' : (x₁, y₂, m) ∈ G
          · by_cases hL' : (x₁, y₂, m) ∈ L <;> simp [hG', hL']
          · have hL' : (x₁, y₂, m) ∉ L := fun h => hG' h.1
            simp [hG', hL']
        have hswap_L2 : (∑ y₂ : Y₂, ∑ x₁ : X₁, if (y₂, x₁, m) ∈ L2 then (coordMargW q₂s (y₂, x₁,
          m)).toReal else 0) =
            ∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ G \ L then (margW q (x₁, y₂,
              m)).toReal else 0 := by
          simp_rw [hW_eq, L2]; dsimp; rw [Finset.sum_comm]
        have hswap_G2 : (∑ y₂ : Y₂, ∑ x₁ : X₁, if (y₂, x₁, m) ∈ G2 then (coordMargW q₂s (y₂, x₁,
          m)).toReal else 0) =
            ∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ G then (margW q (x₁, y₂, m)).toReal else 0 := by
          simp_rw [hW_eq, G2]; dsimp; rw [Finset.sum_comm]
        have h1 : (∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ L then (margW q (x₁, y₂,
          m)).toReal else 0) /
            (∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ G then (margW q (x₁, y₂, m)).toReal else 0) +
            (∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ G \ L then (margW q (x₁, y₂,
              m)).toReal else 0) /
            (∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ G then (margW q (x₁, y₂, m)).toReal else 0) =
              1 := by
          rw [← add_div, hsum_split, div_self hqGm_pos.ne']
        have hge : (1 / 2 : ℝ) ≤
            (∑ x₁ : X₁, ∑ y₂ : Y₂, if (x₁, y₂, m) ∈ G \ L then (margW q (x₁, y₂,
              m)).toReal else 0) /
            (∑ x₁ : X₁, ∑ y₂ : Y₂,
              if (x₁, y₂, m) ∈ G then (margW q (x₁, y₂, m)).toReal else 0) := by
          linarith
        refine hge.trans_eq (congrArg₂ (· / ·) ?_ ?_)
        · convert hswap_L2.symm
        · convert hswap_G2.symm)
      (fun y₂ x₂ x₁ m hmem _ hwL2 => by
        have hq2_pos : 0 < (q₂ (x₂, y₂, toM2 x₁ m)).toReal := by
          have := (pmf_toReal_pos_iff _ _).mpr hmem
          rwa [show (x₁, m) = e2 (toM2 x₁ m) from (fromM2_toM2 x₁ m).symm,
            mapTranscript_apply, swapDist_apply] at this
        have hmem2 : (x₂, y₂, toM2 x₁ m) ∈ q₂.support := (pmf_toReal_pos_iff _ _).mp hq2_pos
        have hw_pos : 0 < (margW q (x₁, y₂, m)).toReal := by
          rw [splitQ2_apply, margXW_apply_toReal] at hq2_pos
          rw [margW_apply_toReal]
          have hle : ∑ y₁ : Y₁, (q ((x₁, x₂), (y₁, y₂), m)).toReal ≤
              ∑ x₂' : X₂, ∑ y₁ : Y₁, (q ((x₁, x₂'), (y₁, y₂), m)).toReal :=
            Finset.single_le_sum
              (f := fun x₂' : X₂ => ∑ y₁ : Y₁, (q ((x₁, x₂'), (y₁, y₂), m)).toReal)
              (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
              (Finset.mem_univ x₂)
          linarith
        have hG_eq : coordProbGivenM0 q₂s G2 m = probGivenM q G m := by
          simp_rw [coordProbGivenM0_eq, probGivenM_eq]; simp_rw [hW_eq, hM0_eq,
            G2]; dsimp; rw [Finset.sum_comm]
        have hadv_eq : coordCondAdvW q₂s (swapBoolFn g) y₂ x₁ m =
            ∑ x₂' : X₂, ((margXW q (x₂', x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal) *
              boolSign (g x₂' y₂) := by
          simp_rw [coordCondAdvW_eq, swapBoolFn_apply]
          refine Finset.sum_congr rfl fun x₂' _ => ?_
          rw [hW_eq, show (x₁, m) = e2 (toM2 x₁ m) from (fromM2_toM2 x₁ m).symm,
            mapTranscript_apply, swapDist_apply, splitQ2_apply]
        have hterm_eq :
            |coordCondAdvW q₂s (swapBoolFn g) y₂ x₁ m| ^ (-12 * I / deltaConst) *
              ((q₂s (y₂, x₂, (x₁, m))).toReal / (p₂s (y₂, x₂, (x₁, m))).toReal) ^ I *
              (condXGivenYM q₂s y₂ x₂ (x₁, m) / condXGivenY (μ₂.map Prod.swap) y₂ x₂) *
              (condYGivenXM q₂s y₂ x₂ (x₁, m) / condYGivenX (μ₂.map Prod.swap) y₂ x₂) =
            term2 x₁ x₂ y₂ m := by
          have hm2 : (x₁, m) = e2 (toM2 x₁ m) := (fromM2_toM2 x₁ m).symm
          have hYM : (margYM q₂s (x₂, e2 (toM2 x₁ m))).toReal =
            (margXM q₂ (x₂, toM2 x₁ m)).toReal := by
            rw [margYM_apply_toReal, margXM_apply_toReal]
            exact Finset.sum_congr rfl fun _ _ => by
              rw [show q₂s =
                mapTranscript e2 (swapDist q₂) from rfl, mapTranscript_apply, swapDist_apply]
          have hXM : (margXM q₂s (y₂, e2 (toM2 x₁ m))).toReal =
            (margYM q₂ (y₂, toM2 x₁ m)).toReal := by
            rw [margXM_apply_toReal, margYM_apply_toReal]
            exact Finset.sum_congr rfl fun _ _ => by
              rw [show q₂s =
                mapTranscript e2 (swapDist q₂) from rfl, mapTranscript_apply, swapDist_apply]
          have hμs : ((μ₂.map Prod.swap) (y₂, x₂)).toReal = (μ₂ (x₂, y₂)).toReal := by
            rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x₂]
            · simp
            · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha.symm]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          have hpx_eq : condXGivenY (μ₂.map Prod.swap) y₂ x₂ = condYGivenX μ₂ x₂ y₂ := by
            simp_rw [condXGivenY_eq_div, condYGivenX_eq_div]; rw [hμs]
            have : (μ₂.map Prod.swap).map Prod.snd = μ₂.map Prod.fst := by
              simp [PMF.map_comp, Function.comp_def]
            rw [this]
          have hpy_eq : condYGivenX (μ₂.map Prod.swap) y₂ x₂ = condXGivenY μ₂ x₂ y₂ := by
            simp_rw [condYGivenX_eq_div, condXGivenY_eq_div]; rw [hμs]
            have : (μ₂.map Prod.swap).map Prod.fst = μ₂.map Prod.snd := by
              simp [PMF.map_comp, Function.comp_def]
            rw [this]
          dsimp [term2]
          rw [hadv_eq, hm2, show q₂s = mapTranscript e2 (swapDist q₂) from rfl,
            show p₂s = mapTranscript e2 (swapDist p₂) from rfl,
            mapTranscript_apply, mapTranscript_apply, swapDist_apply, swapDist_apply,
            hpx_eq, hpy_eq]
          simp_rw [condXGivenYM_eq_div, condYGivenXM_eq_div]
          rw [mapTranscript_apply, swapDist_apply, hYM, hXM]; ring
        have hterm2_nn : 0 ≤ term2 x₁ x₂ y₂ m := by
          dsimp [term2]
          exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _))
            (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
            (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        have hc2_le : term2 x₁ x₂ y₂ m ≤ cost2 x₁ y₂ m := by
          have hsup := Finset.le_sup' (f := fun x₂' : X₂ =>
            if ((x₂', y₂, toM2 x₁ m) ∈ q₂.support) then term2 x₁ x₂' y₂ m else 0)
            (Finset.mem_univ x₂)
          dsimp only [cost2]
          exact le_trans (by simp [hmem2]) hsup
        have hc2_nn : 0 ≤ cost2 x₁ y₂ m := le_trans hterm2_nn hc2_le
        have hc1_nn : 0 ≤ cost1 x₁ y₂ m := by
          obtain ⟨y₁, _, hy₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun y₁ : Y₁ => if ((x₁, y₁, toM1 y₂ m) ∈ q₁.support) then term1 x₁ y₁ y₂ m else 0)
          dsimp only [cost1]; rw [hy₁]
          split_ifs
          · dsimp [term1]
            exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
              (Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) _))
              (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
              (div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
          · exact le_rfl
        have hnotL : (cost2 x₁ y₂ m) ^ (1 / (1 - γ)) < (cost1 x₁ y₂ m) ^ (1 / γ) := by
          have h1 : ¬ ((cost1 x₁ y₂ m) ^ (1 / γ) ≤ (cost2 x₁ y₂ m) ^ (1 / (1 - γ))) :=
            fun hc => hwL2.2 ⟨hwL2.1, hc⟩
          exact lt_of_not_ge h1
        have hc2_pow : cost2 x₁ y₂ m ≤ (cost1 x₁ y₂ m * cost2 x₁ y₂ m) ^ (1 - γ) := by
          have h1 : (cost2 x₁ y₂ m) ^ γ ≤ (cost1 x₁ y₂ m) ^ (1 - γ) := by
            have := Real.rpow_le_rpow (by positivity) hnotL.le (by nlinarith : 0 ≤ γ * (1 - γ))
            rw [← Real.rpow_mul hc2_nn, ← Real.rpow_mul hc1_nn] at this
            have he1 : 1 / (1 - γ) * (γ * (1 - γ)) = γ := by field_simp [show 1 - γ ≠ 0 by linarith]
            have he2 : 1 / γ * (γ * (1 - γ)) = 1 - γ := by field_simp [show γ ≠ 0 by linarith]
            rwa [he1, he2] at this
          rw [Real.mul_rpow hc1_nn hc2_nn]
          calc
            cost2 x₁ y₂ m = cost2 x₁ y₂ m ^ γ * cost2 x₁ y₂ m ^ (1 - γ) := by
              rw [← Real.rpow_add_of_nonneg hc2_nn (by linarith) (by linarith), add_sub_cancel,
                Real.rpow_one]
            _ ≤ cost1 x₁ y₂ m ^ (1 - γ) * cost2 x₁ y₂ m ^ (1 - γ) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc2_nn _)
        have hGm_nn : 0 ≤ probGivenM q G m := div_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          ENNReal.toReal_nonneg
        have hcost_le : term2 x₁ x₂ y₂ m ≤
            (2 : ℝ) ^ ((1 - γ) * M1) * ((3 : ℝ) * probGivenM q G m) ^ (12 * (1 - γ) * I) := by
          calc
            term2 x₁ x₂ y₂ m ≤ cost2 x₁ y₂ m := hc2_le
            _ ≤ (cost1 x₁ y₂ m * cost2 x₁ y₂ m) ^ (1 - γ) := hc2_pow
            _ ≤ ((2 : ℝ) ^ M1 * ((3 : ℝ) * probGivenM q G m) ^ (12 * I)) ^ (1 - γ) :=
                Real.rpow_le_rpow (mul_nonneg hc1_nn hc2_nn) (hcost_prod x₁ y₂ m hwL2.1 hw_pos)
                  (by linarith)
            _ = _ := by
                rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
                  ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by linarith)]
                ring_nf
        have hne_adv : coordCondAdvW q₂s (swapBoolFn g) y₂ x₁ m ≠ 0 := by
          intro h0
          rw [splitQ2_apply, margXW_apply_toReal] at hq2_pos
          have hne_y1 : ∃ y₁ : Y₁, ((x₁, x₂), (y₁, y₂), m) ∈ q.support := by
            by_contra hall; push Not at hall
            have hsum0 : ∑ y₁ : Y₁, (q ((x₁, x₂), (y₁, y₂), m)).toReal = 0 :=
              Finset.sum_eq_zero fun y₁ _ => by
                rw [(q.apply_eq_zero_iff _).mpr (hall y₁), ENNReal.toReal_zero]
            linarith
          obtain ⟨y₁, hy₁⟩ := hne_y1
          have hids := subadd_identities hr hp hp_xy hq_rect hsupp f g hy₁
          rw [hadv_eq] at h0
          have h0' := hids.2.2.2; rw [h0, abs_zero, mul_zero] at h0'
          have hap := adv_preserving_split q f g (by norm_num [deltaConst_eq_val])
            (by norm_num [deltaConst_eq_val])
            hG_max hwL2.1 hw_pos
          have hEqW : |condAdvGivenW q hfg x₁ y₂ m| = 0 := by
            rw [← h0'.symm]
            congr 1; simp_rw [condAdvGivenW_eq]; simp_rw [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single x₁]
            · refine Finset.sum_congr rfl fun x₂' _ => Finset.sum_congr rfl fun y₁' _ => ?_
              rw [Finset.sum_eq_single y₂]; · simp [hfg]
              · intro y₂' _ hy₂'; simp [hy₂']
              · intro hc; exact absurd (Finset.mem_univ _) hc
            · intro x₁' _ hx₁'; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [hx₁']
            · intro hc; exact absurd (Finset.mem_univ _) hc
          have hadv_m_ne : condAdv q hfg m ≠ 0 := (hq_pt (x₁, x₂) (y₁, y₂) m hy₁).2.1
          have hG_pos' : 0 < probGivenM q G m := by
            simp_rw [probGivenM_eq]
            have hm_pos : 0 < (margM q m).toReal :=
              lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hy₁)
                (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                  (PMF.le_map_apply q (fun t => t.2.2) ((x₁, x₂), (y₁, y₂), m)))
            have hnum : (margW q (x₁, y₂, m)).toReal ≤
                ∑ a : X₁, ∑ b : Y₂, if (a, b, m) ∈ G then (margW q (a, b, m)).toReal else 0 := by
              have hle := Finset.single_le_sum
                (f := fun b : Y₂ => if (x₁, b, m) ∈ G then (margW q (x₁, b, m)).toReal else 0)
                (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ y₂)
              exact le_trans (by simpa [hwL2.1] using hle)
                (Finset.single_le_sum (fun _ _ =>
                  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
                  (Finset.mem_univ x₁))
            exact div_pos (lt_of_lt_of_le hw_pos hnum) hm_pos
          dsimp only at hap
          have hpos_lhs : 0 < (1 -
            deltaConst) * probGivenM q G m ^ (-deltaConst) * |condAdv q hfg m| :=
            mul_pos (mul_pos (by norm_num [deltaConst_eq_val]) (Real.rpow_pos_of_pos hG_pos' _))
              (abs_pos.mpr hadv_m_ne)
          linarith
        refine ⟨hne_adv, ?_⟩
        rw [hterm_eq, hG_eq]; exact hcost_le)
    -- Map `r₂'` back via `swapDist` and `e2.symm`!
    let r₂ := swapDist (mapTranscript e2.symm r₂')
    have hr₂_rect : IsRectangularDist μ₂ r₂ := by
      have h1 := isRectangularDist_swapDist (isRectangularDist_mapTranscript e2.symm hr₂'_rect)
      have hμ : (μ₂.map Prod.swap).map Prod.swap = μ₂ := by
        rw [PMF.map_comp, show Prod.swap ∘ Prod.swap = id from funext fun ⟨_, _⟩ => rfl,
          PMF.map_id]
      rwa [hμ] at h1
    have hr₂_eq : marginalInfoDist I r₂ p₂ g = marginalInfoDist I r₂' p₂s (swapBoolFn g) := by
      have hswap_p2 : swapDist (mapTranscript e2.symm p₂s) = p₂ := by
        ext ⟨x, y, m⟩
        refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
        rw [swapDist_apply]
        conv_lhs => rw [show m = e2.symm (e2 m) from (e2.symm_apply_apply m).symm]
        rw [mapTranscript_apply, show p₂s = mapTranscript e2 (swapDist p₂) from rfl,
          mapTranscript_apply, swapDist_apply]
      have h1 := marginalInfoDist_swapDist I (mapTranscript e2.symm r₂') (mapTranscript e2.symm p₂s)
        (swapBoolFn g)
      have h2 := marginalInfoDist_mapTranscript e2.symm I r₂' p₂s (swapBoolFn g)
      have hg_id : swapBoolFn (swapBoolFn g) = g := rfl
      rw [hswap_p2, hg_id] at h1
      exact h1.trans h2
    refine (marginalInfo_le_marginalInfoDist (by rwa [margXY_splitP2])).trans ?_
    rw [hr₂_eq]
    exact hr₂'_ub.trans (EReal.coe_le_coe_iff.mpr (hM1_adj (1 - γ) (by linarith)))

/-- Helper: transporting a protocol distribution across equivalences on `X` and `Y` preserves
`IsProtocolDist`, `margXY`, and `marginalInfo`. -/
noncomputable def mapInputs {X₁ Y₁ X₂ Y₂ M : Type*} (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (p : PMF (X₁ × Y₁ × M)) : PMF (X₂ × Y₂ × M) :=
  p.map fun t => (eX t.1, eY t.2.1, t.2.2)

theorem mapInputs_apply {X₁ Y₁ X₂ Y₂ M : Type*} [Finite X₁] [Finite Y₁]
    [Finite M] (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (p : PMF (X₁ × Y₁ × M)) (x : X₁) (y : Y₁) (m : M) :
    (mapInputs eX eY p (eX x, eY y, m)).toReal = (p (x, y, m)).toReal := by
  classical
  have := Fintype.ofFinite X₁; have := Fintype.ofFinite Y₁; have := Fintype.ofFinite M
  rw [mapInputs, PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [(eY.injective.ne hy').symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [(eX.injective.ne hx').symm]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem isProtocolDist_mapInputs {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Finite (M j)]
    {X₁ Y₁ X₂ Y₂ : Type*} [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    {p : PMF (X₁ × Y₁ × Transcript M)} (hp : IsProtocolDist p) :
    IsProtocolDist (mapInputs eX eY p) := by
  classical
  have := Fintype.ofFinite X₁; have := Fintype.ofFinite Y₁
  have := Fintype.ofFinite X₂; have := Fintype.ofFinite Y₂
  have := fun j => Fintype.ofFinite (M j)
  intro x₂ y₂ m
  set x₁ := eX.symm x₂; set y₁ := eY.symm y₂
  have hx : x₂ = eX x₁ := (eX.apply_symm_apply x₂).symm
  have hy : y₂ = eY y₁ := (eY.apply_symm_apply y₂).symm
  rw [hx, hy, mapInputs_apply, hp x₁ y₁ m]
  have hXY : (margXY (mapInputs eX eY p) (eX x₁, eY y₁)).toReal = (margXY p (x₁, y₁)).toReal := by
    rw [margXY_apply_toReal, margXY_apply_toReal]
    exact Finset.sum_congr rfl fun _ _ => mapInputs_apply eX eY p _ _ _
  have hM0 : (margM0 (mapInputs eX eY p) (m 0)).toReal = (margM0 p (m 0)).toReal := by
    have : margM0 (mapInputs eX eY p) = margM0 p := by
      simp [margM0_eq_map, mapInputs, PMF.map_comp, Function.comp_def]
    rw [this]
  have hX : ∀ i, condMsgGivenX (mapInputs eX eY p) i (eX x₁) m = condMsgGivenX p i x₁ m :=
    fun i => by
    simp_rw [condMsgGivenX_eq_div]; congr 1
    · rw [margXPrefixLE_eq_map, margXPrefixLE_eq_map, mapInputs, PMF.map_comp, PMF.map_apply_toReal,
        PMF.map_apply_toReal]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ((eX x₁, prefixLE m i) = (eX u.1, prefixLE u.2.2 i)) ↔
          ((x₁, prefixLE m i) = (u.1, prefixLE u.2.2 i)) := by
        simp [eX.injective.eq_iff]
      by_cases h : (x₁, prefixLE m i) =
        (u.1, prefixLE u.2.2 i) <;> simp [h, hiff]
    · rw [margXPrefixLT_eq_map, margXPrefixLT_eq_map, mapInputs, PMF.map_comp, PMF.map_apply_toReal,
        PMF.map_apply_toReal]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ((eX x₁, prefixLT m i) = (eX u.1, prefixLT u.2.2 i)) ↔
          ((x₁, prefixLT m i) = (u.1, prefixLT u.2.2 i)) := by
        simp [eX.injective.eq_iff]
      by_cases h : (x₁, prefixLT m i) =
        (u.1, prefixLT u.2.2 i) <;> simp [h, hiff]
  have hY : ∀ i, condMsgGivenY (mapInputs eX eY p) i (eY y₁) m = condMsgGivenY p i y₁ m :=
    fun i => by
    simp_rw [condMsgGivenY_eq_div]; congr 1
    · rw [margYPrefixLE_eq_map, margYPrefixLE_eq_map, mapInputs, PMF.map_comp, PMF.map_apply_toReal,
        PMF.map_apply_toReal]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ((eY y₁, prefixLE m i) = (eY u.2.1, prefixLE u.2.2 i)) ↔
          ((y₁, prefixLE m i) = (u.2.1, prefixLE u.2.2 i)) := by
        simp [eY.injective.eq_iff]
      by_cases h : (y₁, prefixLE m i) =
        (u.2.1, prefixLE u.2.2 i) <;> simp [h, hiff]
    · rw [margYPrefixLT_eq_map, margYPrefixLT_eq_map, mapInputs, PMF.map_comp, PMF.map_apply_toReal,
        PMF.map_apply_toReal]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ((eY y₁, prefixLT m i) = (eY u.2.1, prefixLT u.2.2 i)) ↔
          ((y₁, prefixLT m i) = (u.2.1, prefixLT u.2.2 i)) := by
        simp [eY.injective.eq_iff]
      by_cases h : (y₁, prefixLT m i) =
        (u.2.1, prefixLT u.2.2 i) <;> simp [h, hiff]
  rw [hXY, hM0]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> [exact (hX i.1).symm; exact (hY i.1).symm]

theorem marginalInfo_mapInputs {X₁ Y₁ X₂ Y₂ M : Type*} [Fintype X₁] [Fintype Y₁]
    [Fintype X₂] [Fintype Y₂] [Finite M] (eX : X₁ ≃ X₂) (eY : Y₁ ≃ Y₂)
    (I : ℝ) (p : PMF (X₁ × Y₁ × M)) (f : X₂ → Y₂ → Bool) :
    marginalInfo I (mapInputs eX eY p) f =
      marginalInfo I p (fun x y => f (eX x) (eY y)) := by
  classical
  have := Fintype.ofFinite M
  have hdist : ∀ (q : PMF (X₁ × Y₁ × M)),
      marginalInfoDist I (mapInputs eX eY q) (mapInputs eX eY p) f =
        marginalInfoDist I q p (fun x y => f (eX x) (eY y)) := fun q => by
    have hYM : ∀ y m, (margYM (mapInputs eX eY q) (eY y, m)).toReal = (margYM q (y, m)).toReal :=
      fun y m => by
        rw [margYM_apply_toReal, margYM_apply_toReal, ← eX.sum_comp]
        exact Finset.sum_congr rfl fun _ _ => mapInputs_apply eX eY q _ _ _
    have hXM : ∀ x m, (margXM (mapInputs eX eY q) (eX x, m)).toReal = (margXM q (x, m)).toReal :=
      fun x m => by
        rw [margXM_apply_toReal, margXM_apply_toReal, ← eY.sum_comp]
        exact Finset.sum_congr rfl fun _ _ => mapInputs_apply eX eY q _ _ _
    have hM : ∀ m, (margM (mapInputs eX eY q) m).toReal = (margM q m).toReal := fun m => by
      have : margM (mapInputs eX eY q) = margM q := by
        simp [margM_eq_map, mapInputs, PMF.map_comp, Function.comp_def]
      rw [this]
    have hXY : ∀ x y, (margXY (mapInputs eX eY p) (eX x, eY y)).toReal = (margXY p (x, y)).toReal :=
      fun x y => by
        rw [margXY_apply_toReal, margXY_apply_toReal]
        exact Finset.sum_congr rfl fun _ _ => mapInputs_apply eX eY p _ _ _
    have hpx : ∀ x y, condXGivenY (margXY (mapInputs eX eY p)) (eX x) (eY y) =
        condXGivenY (margXY p) x y := fun x y => by
      simp_rw [condXGivenY_eq_div]; rw [hXY]
      congr 1
      rw [PMF.map_apply_toReal, PMF.map_apply_toReal, Fintype.sum_prod_type,
        Fintype.sum_prod_type, ← eX.sum_comp]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [← eY.sum_comp]; refine Finset.sum_congr rfl fun y' _ => ?_
      by_cases hy : y = y' <;> simp [hy, eY.injective.eq_iff, hXY]
    have hpy : ∀ x y, condYGivenX (margXY (mapInputs eX eY p)) (eX x) (eY y) =
        condYGivenX (margXY p) x y := fun x y => by
      simp_rw [condYGivenX_eq_div]; rw [hXY]
      congr 1
      rw [PMF.map_apply_toReal, PMF.map_apply_toReal, Fintype.sum_prod_type,
        Fintype.sum_prod_type, ← eX.sum_comp]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [← eY.sum_comp]; refine Finset.sum_congr rfl fun y' _ => ?_
      by_cases hx : x = x' <;> simp [hx, eX.injective.eq_iff, hXY]
    have hadv : ∀ m, condAdv (mapInputs eX eY q) f m =
        condAdv q (fun x y => f (eX x) (eY y)) m := fun m => by
      simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      rw [← eX.sum_comp]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [← eY.sum_comp]; refine Finset.sum_congr rfl fun y _ => ?_
      rw [mapInputs_apply, hM]
    have hterm : ∀ x y m,
        marginalInfoTerm I (mapInputs eX eY q) (mapInputs eX eY p) f (eX x) (eY y) m =
          marginalInfoTerm I q p (fun x y => f (eX x) (eY y)) x y m := fun x y m => by
      simp_rw [marginalInfoTerm_eq_ite, condXGivenYM_eq_div, condYGivenXM_eq_div]
      simp only [mapInputs_apply, hYM, hXM, hpx, hpy, hadv]
    simp_rw [marginalInfoDist_eq_iSup]
    apply le_antisymm
    · refine iSup₂_le fun ⟨x₂, y₂, m⟩ hmem => ?_
      set x₁ := eX.symm x₂; set y₁ := eY.symm y₂
      have hx : x₂ = eX x₁ := (eX.apply_symm_apply x₂).symm
      have hy : y₂ = eY y₁ := (eY.apply_symm_apply y₂).symm
      have hmem' : (x₁, y₁, m) ∈ q.support := by
        rw [← pmf_toReal_pos_iff, ← mapInputs_apply eX eY q, ← hx, ← hy]
        exact (pmf_toReal_pos_iff _ _).mpr hmem
      rw [hx, hy, hterm]
      exact le_iSup₂_of_le (x₁, y₁, m) hmem' le_rfl
    · refine iSup₂_le fun ⟨x₁, y₁, m⟩ hmem => ?_
      have hmem' : (eX x₁, eY y₁, m) ∈ (mapInputs eX eY q).support := by
        rw [← pmf_toReal_pos_iff, mapInputs_apply]; exact (pmf_toReal_pos_iff _ _).mpr hmem
      rw [← hterm]
      exact le_iSup₂_of_le (eX x₁, eY y₁, m) hmem' le_rfl
  have hrect_iff : ∀ q : PMF (X₁ × Y₁ × M),
      IsRectangularDist (margXY (mapInputs eX eY p)) (mapInputs eX eY q) ↔
        IsRectangularDist (margXY p) q := fun q => by
    constructor
    · rintro ⟨A, B, hA, hB, hq⟩
      refine ⟨fun x m => A (eX x) m, fun y m => B (eY y) m,
        fun _ _ => hA _ _, fun _ _ => hB _ _, fun x y m => ?_⟩
      have h1 := hq (eX x) (eY y) m
      rw [mapInputs_apply] at h1
      have hXY : (margXY (mapInputs eX eY p) (eX x, eY y)).toReal = (margXY p (x, y)).toReal := by
        rw [margXY_apply_toReal, margXY_apply_toReal]
        exact Finset.sum_congr rfl fun _ _ => mapInputs_apply eX eY p _ _ _
      rwa [hXY] at h1
    · rintro ⟨A, B, hA, hB, hq⟩
      refine ⟨fun x m => A (eX.symm x) m, fun y m => B (eY.symm y) m,
        fun _ _ => hA _ _, fun _ _ => hB _ _, fun x₂ y₂ m => ?_⟩
      set x₁ := eX.symm x₂; set y₁ := eY.symm y₂
      have hx : x₂ = eX x₁ := (eX.apply_symm_apply x₂).symm
      have hy : y₂ = eY y₁ := (eY.apply_symm_apply y₂).symm
      rw [hx, hy, mapInputs_apply, hq x₁ y₁ m]
      have hXY : (margXY (mapInputs eX eY p) (eX x₁, eY y₁)).toReal =
        (margXY p (x₁, y₁)).toReal := by
        rw [margXY_apply_toReal, margXY_apply_toReal]
        exact Finset.sum_congr rfl fun _ _ => mapInputs_apply eX eY p _ _ _
      rw [hXY]; simp [x₁, y₁]
  simp_rw [marginalInfo_eq_sInf]
  apply le_antisymm
  · refine le_sInf ?_
    rintro v ⟨q, hq, rfl⟩
    exact sInf_le ⟨mapInputs eX eY q, (hrect_iff q).mpr hq, (hdist q).symm⟩
  · refine le_sInf ?_
    rintro v ⟨q', hq', rfl⟩
    let q := mapInputs eX.symm eY.symm q'
    have hq_id : mapInputs eX eY q = q' := by
      have hid : (fun t : X₂ × Y₂ × M => (eX (eX.symm t.1), eY (eY.symm t.2.1), t.2.2)) = id := by
        funext ⟨x, y, m⟩; simp
      dsimp only [q, mapInputs]
      rw [PMF.map_comp, show ((fun t => (eX t.1, eY t.2.1, t.2.2)) ∘
        fun t => (eX.symm t.1, eY.symm t.2.1, t.2.2)) = id from hid, PMF.map_id]
    rw [← hq_id] at hq' ⊢
    exact sInf_le ⟨q, (hrect_iff q).mp hq', hdist q⟩


end SubadditivityTheorems

end Papers.arxiv_2312_03076
