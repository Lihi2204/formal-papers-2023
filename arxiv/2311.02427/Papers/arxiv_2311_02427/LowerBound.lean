module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Lower Bounds for Graphs with $d$-Dimensional $t$-Representation

This module formalizes Section 3 (`main.tex:241-304`) of Balakrishnan, Chakraborty, Jo,
Narayanaswamy, and Sadakane, *"Succinct Data Structure for Graphs with $d$-Dimensional
$t$-Representation"* (`arXiv:2311.02427`).

## Main definitions

* `Papers.arxiv_2311_02427.PartiallyColoredGraph`: an $n$-vertex graph with $k$ distinctly
  colored vertices.
* `Papers.arxiv_2311_02427.UnlabeledColoredGraph`: isomorphism classes of partially colored
  graphs preserving vertex colors.
* `Papers.arxiv_2311_02427.cardGtdPrime`: cardinality $|\mathcal{G}'_{t,d}|$ of partially
  colored graphs with $d m$ colored vertices (`main.tex:245`).

## Main results

* `Papers.arxiv_2311_02427.prop_colorGprime1`: Proposition 1 (`prop:colorGprime1`,
  `main.tex:246-252`), bounding $\log_2 |\mathcal{G}'_{t,d}|$ in terms of
  $\log_2 |\mathcal{G}_{t,d}|$.
* `Papers.arxiv_2311_02427.pow_choose_le_cardGtd_mul_factorial`: exact combinatorial lower bound
  $\binom{m+1}{2t}^{d(n-dm)} \le |\mathcal{G}_{t,d}| \cdot n!$ via separated-interval dependent
  vertices and the multiset-of-colored-neighborhoods invariant.
* `Papers.arxiv_2311_02427.thm_succreplbkinterval`: Theorem 1 (`thm:succreplbkinterval`,
  `main.tex:128-131, 287-294`), proving the enumerative lower bound for all $t, d \ge 1$ with
  $t d^2 = o(n / \log n)$.
* `Papers.arxiv_2311_02427.cor_lbtintdbox_interval` and `cor_lbtintdbox_boxicity`: Corollary 2
  (`cor:lbtintdbox`, `main.tex:136-144, 300-303`) for $\mathcal{G}_t$ and $\mathcal{G}_d$.
-/

public section

namespace Papers.arxiv_2311_02427

open Filter Asymptotics

/-! ### Partially Colored Graphs $\mathcal{G}'_{t,d}$ (`main.tex:245`) -/

/-- A simple graph on `Fin n` with `k` vertices distinctly colored by `Fin k`. -/
@[ext]
structure PartiallyColoredGraph (n k : ℕ) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph (Fin n)
  /-- Injective assignment of colors `0, ..., k - 1` to distinct vertices. -/
  color : Fin k ↪ Fin n

/-- A color-preserving isomorphism between two partially colored graphs. -/
structure ColoredIso {n k : ℕ} (P Q : PartiallyColoredGraph n k) where
  /-- Underlying graph isomorphism. -/
  iso : P.graph ≃g Q.graph
  /-- Color preservation on every colored vertex. -/
  map_color : ∀ c : Fin k, iso (P.color c) = Q.color c

/-- Equivalence relation of color-preserving graph isomorphism on `PartiallyColoredGraph n k`. -/
def coloredIsoSetoid (n k : ℕ) : Setoid (PartiallyColoredGraph n k) where
  r P Q := Nonempty (ColoredIso P Q)
  iseqv :=
    { refl := fun _ ↦ ⟨⟨SimpleGraph.Iso.refl, fun _ ↦ rfl⟩⟩
      symm := fun ⟨e⟩ ↦ ⟨⟨e.iso.symm, fun c ↦ by rw [← e.map_color c]; simp⟩⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦
        ⟨⟨e₁.iso.trans e₂.iso, fun c ↦ by
          change e₂.iso (e₁.iso _) = _
          rw [e₁.map_color, e₂.map_color]⟩⟩ }

/-- Unlabeled partially colored graphs on `n` vertices with `k` colored vertices. -/
abbrev UnlabeledColoredGraph (n k : ℕ) : Type :=
  Quotient (coloredIsoSetoid n k)

/-- `UnlabeledColoredGraph n k` is finite. -/
theorem finite_unlabeledColoredGraph (n k : ℕ) : Finite (UnlabeledColoredGraph n k) := by
  classical
  have : Finite (SimpleGraph (Fin n)) := Finite.of_fintype _
  have : Finite (Fin k ↪ Fin n) := Finite.of_fintype _
  have : Finite (PartiallyColoredGraph n k) :=
    Finite.of_injective (fun P ↦ (P.graph, P.color)) fun P Q h ↦ by
      cases P; cases Q; simp only [Prod.mk.injEq] at h; simp [h.1, h.2]
  exact Quotient.finite (coloredIsoSetoid n k)

/-- Membership in $\mathcal{G}'_{t,d}$: underlying graph has a $d$-dimensional
$t$-representation. -/
def HasTDRepColored (t d : ℕ) {n k : ℕ} (C : UnlabeledColoredGraph n k) : Prop :=
  Quotient.liftOn C (fun P ↦ HasTDRep P.graph t d) fun _ _ ⟨e⟩ ↦
    propext (hasTDRep_iff_of_iso e.iso)

/-- Cardinality $|\mathcal{G}'_{t,d}|$ of partially colored $n$-vertex graphs in $\mathcal{G}_{t,d}$
with `d * m` colored vertices (`main.tex:245`). -/
noncomputable def cardGtdPrime (t d m n : ℕ) : ℕ :=
  Nat.card {C : UnlabeledColoredGraph n (d * m) // HasTDRepColored t d C}

/-- Combinatorial inequality $|\mathcal{G}'_{t,d}| \le |\mathcal{G}_{t,d}| \cdot \frac{n!}{(n-dm)!}$
(`main.tex:251`). -/
theorem cardGtdPrime_le (t d m n : ℕ) :
    cardGtdPrime t d m n ≤ cardGtd t d n * n.descFactorial (d * m) := by
  classical
  have := finite_unlabeledGraph n
  have := finite_unlabeledColoredGraph n (d * m)
  let A := {C : UnlabeledGraph n // HasTDRepUnlabeled t d C}
  let B := Fin (d * m) ↪ Fin n
  let Y := {C : UnlabeledColoredGraph n (d * m) // HasTDRepColored t d C}
  let f : A × B → Y := fun ⟨C, φ⟩ ↦
    ⟨Quotient.mk (coloredIsoSetoid n (d * m)) ⟨Quotient.out C.1, φ⟩, by
      have hmk : Quotient.mk (isoSetoid (Fin n)) (Quotient.out C.1) = C.1 := Quotient.out_eq C.1
      have hC := C.2
      rw [← hmk, hasTDRepUnlabeled_mk] at hC
      exact hC⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨yq, hyq⟩
    refine Quotient.inductionOn yq (fun P hP ↦ ?_) hyq
    let C : A := ⟨Quotient.mk (isoSetoid (Fin n)) P.graph,
      (hasTDRepUnlabeled_mk P.graph).mpr hP⟩
    have hrel : Nonempty (P.graph ≃g Quotient.out C.1) :=
      (isoSetoid_iff).mp (Quotient.exact (Quotient.out_eq C.1).symm)
    rcases hrel with ⟨e⟩
    let φ : B := P.color.trans e.toEquiv.toEmbedding
    refine ⟨(C, φ), Subtype.ext ?_⟩
    exact Quotient.sound
      (show (coloredIsoSetoid n (d * m)).r ⟨Quotient.out C.1, φ⟩ P from
        ⟨⟨e.symm, fun c ↦ by dsimp [φ]; exact e.symm_apply_apply (P.color c)⟩⟩)
  have hle : Nat.card Y ≤ Nat.card (A × B) := Nat.card_le_card_of_surjective f hsurj
  have hcardB : Nat.card B = n.descFactorial (d * m) := by
    dsimp only [B]
    rw [← Fintype.card_eq_nat_card, Fintype.card_embedding_eq]
    simp
  rw [Nat.card_prod, hcardB] at hle
  rw [cardGtdPrime, cardGtd_eq]
  exact hle

/-! ### Base-2 Stirling Bounds -/

section StirlingLog2

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_two_lt_d9
  linarith

private lemma inv_log_two_gt_one : (1 : ℝ) < 1 / Real.log 2 := by
  rw [one_lt_div log_two_pos]
  exact log_two_lt_one

private lemma inv_log_two_lt_two : 1 / Real.log 2 < 2 := by
  rw [div_lt_iff₀ log_two_pos]
  linarith [log_two_gt_half]

private lemma descFactorial_mul_factorial_sub {n k : ℕ} (hk : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm k.factorial,
    Nat.choose_mul_factorial_mul_factorial hk]

/-- Upper Stirling bound in natural logarithm: for every `n ≥ 1`,
$\ln(n!) \le n \ln n - n + \frac{1}{2} \ln n + 1$. -/
theorem log_factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) / 2 + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hanti : Real.log (Stirling.stirlingSeq (k + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.log_stirlingSeq_formula (k + 1), Stirling.stirlingSeq_one] at hanti
  have hpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hdiv : Real.log (((k + 1 : ℕ) : ℝ) / Real.exp 1) = Real.log ((k + 1 : ℕ) : ℝ) - 1 := by
    rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp]
  have hmul : Real.log (2 * ((k + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hpos)
  have hone : Real.log (Real.exp 1 / Real.sqrt 2) = 1 - Real.log 2 / 2 := by
    rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))),
      Real.log_exp, Real.log_sqrt (by norm_num)]
  rw [hdiv, hmul, hone] at hanti
  linarith

/-- Upper Stirling bound in base-2 logarithm: for every `n ≥ 1`,
$\log_2(n!) \le n \log_2 n - \frac{n}{\ln 2} + \frac{1}{2}\log_2 n + \frac{1}{\ln 2}$. -/
theorem logb_two_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n.factorial : ℝ) ≤
      (n : ℝ) * Real.logb 2 (n : ℝ) - (n : ℝ) / Real.log 2 +
        Real.logb 2 (n : ℝ) / 2 + 1 / Real.log 2 := by
  have h := log_factorial_le_stirling hn
  have hl2 : 0 < Real.log 2 := log_two_pos
  simp only [Real.logb]
  have hdiv := div_le_div_of_nonneg_right h hl2.le
  linarith [show ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) / 2 + 1) / Real.log 2 =
    (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) - (n : ℝ) / Real.log 2 +
      Real.log (n : ℝ) / Real.log 2 / 2 + 1 / Real.log 2 by ring]

/-- Lower Stirling bound in base-2 logarithm: for every `n ≥ 1`,
$n \log_2 n - \frac{n}{\ln 2} + \frac{1}{2}\log_2 n \le \log_2(n!)$. -/
theorem le_logb_two_factorial {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.logb 2 (n : ℝ) - (n : ℝ) / Real.log 2 + Real.logb 2 (n : ℝ) / 2 ≤
      Real.logb 2 (n.factorial : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have hpi : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  have h1 : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) / 2 ≤
      Real.log (n.factorial : ℝ) := by linarith
  have hl2 : 0 < Real.log 2 := log_two_pos
  simp only [Real.logb]
  have hdiv := div_le_div_of_nonneg_right h1 hl2.le
  linarith [show ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) / 2) / Real.log 2 =
    (n : ℝ) * (Real.log (n : ℝ) / Real.log 2) - (n : ℝ) / Real.log 2 +
      Real.log (n : ℝ) / Real.log 2 / 2 by ring]

/-- Upper bound on $\log_2(n^{\underline{k}})$ for $k \le n$ and $n \ge 1$. -/
theorem logb_two_descFactorial_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    Real.logb 2 (n.descFactorial k : ℝ) ≤
      (n : ℝ) * Real.logb 2 (n : ℝ) - ((n - k : ℕ) : ℝ) * Real.logb 2 ((n - k : ℕ) : ℝ) -
        (k : ℝ) + Real.logb 2 (n : ℝ) / 2 + 2 := by
  have hinv1 := inv_log_two_gt_one
  have hinv2 := inv_log_two_lt_two
  by_cases hkn : k = n
  · subst hkn
    simp only [Nat.descFactorial_self, Nat.sub_self, Nat.cast_zero, Real.logb_zero, mul_zero,
      sub_zero]
    have hub := logb_two_factorial_le hn
    have h1 : (k : ℝ) ≤ (k : ℝ) / Real.log 2 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have heq : (k : ℝ) / Real.log 2 = (k : ℝ) * (1 / Real.log 2) := by ring
      rw [heq]; nlinarith
    linarith
  · have hpos : 1 ≤ n - k := by omega
    have hmul : n.descFactorial k * (n - k).factorial = n.factorial :=
      descFactorial_mul_factorial_sub hk
    have hdesc_pos : (0 : ℝ) < (n.descFactorial k : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hk
    have hsub_pos : (0 : ℝ) < ((n - k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n - k)
    have hlog_eq : Real.logb 2 (n.descFactorial k : ℝ) +
        Real.logb 2 ((n - k).factorial : ℝ) = Real.logb 2 (n.factorial : ℝ) := by
      rw [← Real.logb_mul (ne_of_gt hdesc_pos) (ne_of_gt hsub_pos)]
      exact_mod_cast congrArg (fun x : ℕ ↦ Real.logb 2 (x : ℝ)) hmul
    have hub := logb_two_factorial_le hn
    have hlb := le_logb_two_factorial hpos
    have hsub_cast : (n : ℝ) - ((n - k : ℕ) : ℝ) = (k : ℝ) := by
      rw [Nat.cast_sub hk]; ring
    have hlog_sub_nonneg : 0 ≤ Real.logb 2 ((n - k : ℕ) : ℝ) := by
      apply Real.logb_nonneg (by norm_num)
      exact_mod_cast hpos
    have hk_div : (k : ℝ) ≤ (k : ℝ) / Real.log 2 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have heq : (k : ℝ) / Real.log 2 = (k : ℝ) * (1 / Real.log 2) := by ring
      rw [heq]; nlinarith
    have hdiff : (n : ℝ) / Real.log 2 - ((n - k : ℕ) : ℝ) / Real.log 2 = (k : ℝ) / Real.log 2 := by
      rw [← sub_div, hsub_cast]
    linarith

end StirlingLog2

/-- **Proposition 1 (`prop:colorGprime1`, `main.tex:246-252`)**:
For $t, d \ge 1$, $d m \le n$, and $n \ge 1$,
$\log_2 |\mathcal{G}'_{t,d}| \le \log_2 |\mathcal{G}_{t,d}| + n \log_2 n - (n - dm) \log_2(n - dm)
 - dm + \frac{1}{2}\log_2 n + 2$. -/
theorem prop_colorGprime1 {t d m n : ℕ} (hn : 1 ≤ n) (hdm : d * m ≤ n) :
    Real.logb 2 (cardGtdPrime t d m n : ℝ) ≤
      Real.logb 2 (cardGtd t d n : ℝ) +
        (n : ℝ) * Real.logb 2 (n : ℝ) -
        ((n - d * m : ℕ) : ℝ) * Real.logb 2 ((n - d * m : ℕ) : ℝ) -
        (d * m : ℝ) + Real.logb 2 (n : ℝ) / 2 + 2 := by
  by_cases hp : cardGtdPrime t d m n = 0
  · rw [hp, Nat.cast_zero, Real.logb_zero]
    have hG_nonneg : 0 ≤ Real.logb 2 (cardGtd t d n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast cardGtd_pos t d n)
    have hdesc_nonneg : 0 ≤ Real.logb 2 (n.descFactorial (d * m) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.descFactorial_pos.mpr hdm)
    have hdesc := logb_two_descFactorial_le hn hdm
    have hcast : ((d * m : ℕ) : ℝ) = (d * m : ℝ) := by push_cast; rfl
    linarith
  · have hp_pos : (0 : ℝ) < (cardGtdPrime t d m n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hp
    have hG_pos : (0 : ℝ) < (cardGtd t d n : ℝ) := by
      exact_mod_cast cardGtd_pos t d n
    have hD_pos : (0 : ℝ) < (n.descFactorial (d * m) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hdm
    have hcomb : (cardGtdPrime t d m n : ℝ) ≤
        (cardGtd t d n : ℝ) * (n.descFactorial (d * m) : ℝ) := by
      exact_mod_cast cardGtdPrime_le t d m n
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp_pos hcomb
    rw [Real.logb_mul (ne_of_gt hG_pos) (ne_of_gt hD_pos)] at hlog
    have hdesc := logb_two_descFactorial_le hn hdm
    have hcast : ((d * m : ℕ) : ℝ) = (d * m : ℝ) := by push_cast; rfl
    linarith

/-! ### Constructive Subclass $\mathcal{G}^c_{t,d}$ and Exact Lower Bound -/

section SubclassConstruction

private abbrev AxisPattern (m t : ℕ) : Type :=
  {s : Finset (Fin (m + 1)) // s.card = 2 * t}

private def axisEndpoint {m t : ℕ} (s : AxisPattern m t) (r : Fin (2 * t)) : Fin (m + 1) :=
  (s.1.orderIsoOfFin s.2 r).val

private lemma axisEndpoint_strictMono {m t : ℕ} (s : AxisPattern m t) :
    StrictMono (axisEndpoint s) :=
  fun _ _ h ↦ (s.1.orderIsoOfFin s.2).strictMono h

private def axisLeft {m t : ℕ} (s : AxisPattern m t) (p : Fin t) : ℕ :=
  (axisEndpoint s ⟨2 * p.val, by omega⟩).val

private def axisRight {m t : ℕ} (s : AxisPattern m t) (p : Fin t) : ℕ :=
  (axisEndpoint s ⟨2 * p.val + 1, by omega⟩).val - 1

private lemma axisLeft_le_axisRight {m t : ℕ} (s : AxisPattern m t) (p : Fin t) :
    axisLeft s p ≤ axisRight s p := by
  have hlt : (axisEndpoint s ⟨2 * p.val, by omega⟩).val <
      (axisEndpoint s ⟨2 * p.val + 1, by omega⟩).val :=
    axisEndpoint_strictMono s (by simp [Fin.lt_def])
  dsimp only [axisLeft, axisRight]
  omega

private lemma axisRight_lt_m {m t : ℕ} (s : AxisPattern m t) (p : Fin t) :
    axisRight s p < m := by
  have hlt := (axisEndpoint s ⟨2 * p.val + 1, by omega⟩).isLt
  have hpos : 0 < (axisEndpoint s ⟨2 * p.val + 1, by omega⟩).val := by
    have := axisEndpoint_strictMono s (a := ⟨2 * p.val, by omega⟩) (b := ⟨2 * p.val + 1, by omega⟩)
      (by simp [Fin.lt_def])
    change (axisEndpoint s ⟨2 * p.val, by omega⟩).val < _ at this
    omega
  dsimp only [axisRight]
  omega

private lemma axisRight_add_one_lt_axisLeft {m t : ℕ} (s : AxisPattern m t)
    {p q : Fin t} (hpq : p < q) :
    axisRight s p + 1 < axisLeft s q := by
  have h1 : (axisEndpoint s ⟨2 * p.val + 1, by omega⟩).val <
      (axisEndpoint s ⟨2 * q.val, by omega⟩).val :=
    axisEndpoint_strictMono s (by simp [Fin.lt_def]; omega)
  have h0 : 0 < (axisEndpoint s ⟨2 * p.val + 1, by omega⟩).val := by
    have := axisEndpoint_strictMono s (a := ⟨2 * p.val, by omega⟩) (b := ⟨2 * p.val + 1, by omega⟩)
      (by simp [Fin.lt_def])
    change (axisEndpoint s ⟨2 * p.val, by omega⟩).val < _ at this
    omega
  dsimp only [axisLeft, axisRight]
  omega

private def covered {m t : ℕ} (s : AxisPattern m t) : Set (Fin m) :=
  {i : Fin m | ∃ p : Fin t, axisLeft s p ≤ i.val ∧ i.val ≤ axisRight s p}

private lemma mem_axisPattern_iff_covered {m t : ℕ} (s : AxisPattern m t) (x : Fin (m + 1)) :
    x ∈ s.1 ↔
      (∃ hx : x.val < m, ⟨x.val, hx⟩ ∈ covered s ∧
        ∀ hx0 : 0 < x.val, ⟨x.val - 1, by omega⟩ ∉ covered s) ∨
      (∃ hx0 : 0 < x.val, ⟨x.val - 1, by omega⟩ ∈ covered s ∧
        ∀ hx : x.val < m, ⟨x.val, hx⟩ ∉ covered s) := by
  simp only [covered, Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hmem : ∃ r : Fin (2 * t), axisEndpoint s r = x := by
      let o := s.1.orderIsoOfFin s.2
      exact ⟨o.symm ⟨x, hx⟩, congrArg Subtype.val (o.apply_symm_apply ⟨x, hx⟩)⟩
    rcases hmem with ⟨r, hr⟩
    by_cases heven : r.val % 2 = 0
    · left
      let p : Fin t := ⟨r.val / 2, by omega⟩
      have hreq : r = ⟨2 * p.val, by omega⟩ := Fin.ext (by dsimp [p]; omega)
      have hx_eq : x.val = axisLeft s p := by rw [← hr, hreq]; rfl
      have hxm : x.val < m := by
        have h1 := axisLeft_le_axisRight s p
        have h2 := axisRight_lt_m s p
        omega
      refine ⟨hxm, ⟨p, by omega, by have := axisLeft_le_axisRight s p; omega⟩, ?_⟩
      rintro hx0 ⟨q, hq1, hq2⟩
      by_cases hqp : q < p
      · have := axisRight_add_one_lt_axisLeft s hqp
        omega
      · have hpq : p ≤ q := not_lt.mp hqp
        have : axisLeft s p ≤ axisLeft s q := by
          rcases eq_or_lt_of_le hpq with rfl | hlt
          · exact le_rfl
          · have h1 := axisLeft_le_axisRight s p
            have h2 := axisRight_add_one_lt_axisLeft s hlt
            omega
        omega
    · right
      let p : Fin t := ⟨r.val / 2, by omega⟩
      have hreq : r = ⟨2 * p.val + 1, by omega⟩ := Fin.ext (by dsimp [p]; omega)
      have hpos : 0 < (axisEndpoint s ⟨2 * p.val + 1, by omega⟩).val := by
        have := axisEndpoint_strictMono s (a := ⟨2 * p.val, by omega⟩)
          (b := ⟨2 * p.val + 1, by omega⟩) (by simp [Fin.lt_def])
        change (axisEndpoint s ⟨2 * p.val, by omega⟩).val < _ at this
        omega
      have hx_eq : x.val = axisRight s p + 1 := by
        rw [← hr, hreq]; dsimp [axisRight]; omega
      refine ⟨by omega, ⟨p, by have := axisLeft_le_axisRight s p; omega, by omega⟩, ?_⟩
      rintro hxm ⟨q, hq1, hq2⟩
      by_cases hpq : p < q
      · have := axisRight_add_one_lt_axisLeft s hpq
        omega
      · have hqp : q ≤ p := not_lt.mp hpq
        have : axisRight s q ≤ axisRight s p := by
          rcases eq_or_lt_of_le hqp with rfl | hlt
          · exact le_rfl
          · have h1 := axisRight_add_one_lt_axisLeft s hlt
            have h2 := axisLeft_le_axisRight s p
            omega
        omega
  · rintro (⟨hxm, ⟨p, hp1, hp2⟩, hprev⟩ | ⟨hx0, ⟨p, hp1, hp2⟩, hnext⟩)
    · have hxeq : x.val = axisLeft s p := by
        by_contra hne
        exact hprev (by omega) ⟨p, by omega, by omega⟩
      have hx_ep : x = axisEndpoint s ⟨2 * p.val, by omega⟩ := Fin.ext hxeq
      rw [hx_ep]
      exact (s.1.orderIsoOfFin s.2 ⟨2 * p.val, by omega⟩).2
    · have hxeq : x.val = axisRight s p + 1 := by
        by_contra hne
        have hxm : x.val < m := by have := axisRight_lt_m s p; omega
        exact hnext hxm ⟨p, by omega, by omega⟩
      have hpos : 0 < (axisEndpoint s ⟨2 * p.val + 1, by omega⟩).val := by
        have := axisEndpoint_strictMono s (a := ⟨2 * p.val, by omega⟩)
          (b := ⟨2 * p.val + 1, by omega⟩) (by simp [Fin.lt_def])
        change (axisEndpoint s ⟨2 * p.val, by omega⟩).val < _ at this
        omega
      have hx_ep : x = axisEndpoint s ⟨2 * p.val + 1, by omega⟩ := by
        apply Fin.ext
        dsimp [axisRight] at hxeq
        omega
      rw [hx_ep]
      exact (s.1.orderIsoOfFin s.2 ⟨2 * p.val + 1, by omega⟩).2

private lemma covered_injective {m t : ℕ} : Function.Injective (@covered m t) := by
  intro s₁ s₂ h
  apply Subtype.ext
  ext x
  rw [mem_axisPattern_iff_covered, mem_axisPattern_iff_covered, h]

private abbrev DepPattern (d m t : ℕ) : Type :=
  Fin d → AxisPattern m t

private def depProfile {d m t : ℕ} (P : DepPattern d m t) : Set (Fin d × Fin m) :=
  {ji | ji.2 ∈ covered (P ji.1)}

private lemma depProfile_injective {d m t : ℕ} : Function.Injective (@depProfile d m t) := by
  intro P₁ P₂ h
  funext j
  apply covered_injective
  ext i
  have := Set.ext_iff.mp h (j, i)
  simpa [depProfile] using this

private def basisBox {d m : ℕ} (j : Fin d) (i : Fin m) : Box d where
  left a := if a = j then (2 * i.val : ℝ) else 0
  right a := if a = j then (2 * i.val + 1 : ℝ) else (2 * m : ℝ)
  le a := by
    split_ifs
    · linarith
    · positivity

private def depBox {d m t : ℕ} (P : DepPattern d m t) (p : Fin t) : Box d where
  left j := (2 * axisLeft (P j) p : ℝ)
  right j := (2 * axisRight (P j) p + 1 : ℝ)
  le j := by
    have h := axisLeft_le_axisRight (P j) p
    have h' : (axisLeft (P j) p : ℝ) ≤ (axisRight (P j) p : ℝ) := by exact_mod_cast h
    linarith

private lemma depBox_pairwise_disjoint {d m t : ℕ} (hd : 1 ≤ d) (P : DepPattern d m t)
    {p q : Fin t} (hpq : p ≠ q) : ¬ (depBox P p).Intersects (depBox P q) := by
  rw [Box.not_intersects_iff]
  let j0 : Fin d := ⟨0, by omega⟩
  refine ⟨j0, ?_⟩
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · left
    have hsep := axisRight_add_one_lt_axisLeft (P j0) hlt
    have h' : ((axisRight (P j0) p + 1 : ℕ) : ℝ) < (axisLeft (P j0) q : ℝ) := by exact_mod_cast hsep
    dsimp [depBox]
    push_cast at h'
    linarith
  · right
    have hsep := axisRight_add_one_lt_axisLeft (P j0) hgt
    have h' : ((axisRight (P j0) q + 1 : ℕ) : ℝ) < (axisLeft (P j0) p : ℝ) := by exact_mod_cast hsep
    dsimp [depBox]
    push_cast at h'
    linarith

private lemma depBox_intersects_basisBox_iff {d m t : ℕ} (P : DepPattern d m t) (p : Fin t)
    (j : Fin d) (i : Fin m) :
    (depBox P p).Intersects (basisBox j i) ↔
      axisLeft (P j) p ≤ i.val ∧ i.val ≤ axisRight (P j) p := by
  rw [Box.intersects_iff]
  constructor
  · intro h
    have hj := h j
    simp only [depBox, basisBox, ↓reduceIte] at hj
    have h1 : (2 * axisLeft (P j) p : ℕ) ≤ 2 * i.val + 1 := by exact_mod_cast hj.1
    have h2 : 2 * i.val ≤ 2 * axisRight (P j) p + 1 := by exact_mod_cast hj.2
    omega
  · rintro ⟨h1, h2⟩ a
    simp only [depBox, basisBox]
    split_ifs with ha
    · subst ha
      have h1' : (axisLeft (P a) p : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast h1
      have h2' : (i.val : ℝ) ≤ (axisRight (P a) p : ℝ) := by exact_mod_cast h2
      constructor <;> linarith
    · have hlt : axisRight (P a) p < m := axisRight_lt_m (P a) p
      have hle : axisLeft (P a) p ≤ axisRight (P a) p := axisLeft_le_axisRight (P a) p
      have hlt' : (axisRight (P a) p : ℝ) < (m : ℝ) := by exact_mod_cast hlt
      have hle' : (axisLeft (P a) p : ℝ) ≤ (axisRight (P a) p : ℝ) := by exact_mod_cast hle
      have hnn : (0 : ℝ) ≤ (axisLeft (P a) p : ℝ) := by positivity
      constructor <;> linarith

private def basisEquiv (d m : ℕ) : Fin d × Fin m ≃ Fin (d * m) :=
  finProdFinEquiv

private noncomputable def uncoloredNeighborMultiset {n k : ℕ}
    (P : PartiallyColoredGraph n k) : Multiset (Set (Fin k)) := by
  classical
  let coloredSet : Finset (Fin n) := Finset.univ.image P.color
  let uncolored : Finset (Fin n) := Finset.univ \ coloredSet
  exact uncolored.val.map fun v ↦ {c : Fin k | P.graph.Adj v (P.color c)}

private lemma uncoloredNeighborMultiset_congr {n k : ℕ}
    {P Q : PartiallyColoredGraph n k} (e : ColoredIso P Q) :
    uncoloredNeighborMultiset P = uncoloredNeighborMultiset Q := by
  classical
  let f : Fin n → Fin n := e.iso
  let sP : Finset (Fin n) := Finset.univ \ Finset.univ.image P.color
  let sQ : Finset (Fin n) := Finset.univ \ Finset.univ.image Q.color
  have himg : sP.image f = sQ := by
    ext w
    simp only [sP, sQ, f, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩ ⟨c, hc⟩
      have hcv : P.color c = v := e.iso.injective (by rw [e.map_color, hc])
      exact hv ⟨c, hcv⟩
    · intro hw
      refine ⟨e.iso.symm w, fun ⟨c, hc⟩ ↦ hw ⟨c, ?_⟩, e.iso.apply_symm_apply w⟩
      rw [← e.map_color c, hc, e.iso.apply_symm_apply]
  change sP.val.map (fun v ↦ {c : Fin k | P.graph.Adj v (P.color c)}) =
    sQ.val.map (fun v ↦ {c : Fin k | Q.graph.Adj v (Q.color c)})
  rw [← himg, Finset.image_val_of_injOn (fun a _ b _ h ↦ e.iso.injective h), Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  ext c
  change P.graph.Adj v (P.color c) ↔ Q.graph.Adj (e.iso v) (Q.color c)
  rw [← e.map_color c, e.iso.map_rel_iff]

/-- Exact combinatorial lower bound combining the separated-interval construction of
$\mathcal{G}^c_{t,d}$ with Proposition 1 (`cardGtdPrime_le`), cancelling $(n - dm)!$ cleanly:
$$\binom{m+1}{2t}^{d(n-dm)} \le |\mathcal{G}_{t,d}| \cdot n!.$$ -/
theorem pow_choose_le_cardGtd_mul_factorial {t d m n : ℕ}
    (ht : 1 ≤ t) (hd : 1 ≤ d) (hmt : 2 * t ≤ m + 1) (hdm : d * m ≤ n) :
    ((m + 1).choose (2 * t)) ^ (d * (n - d * m)) ≤ cardGtd t d n * n.factorial := by
  classical
  set k := n - d * m
  set M := ((m + 1).choose (2 * t)) ^ d
  have hM_card : Fintype.card (DepPattern d m t) = M := by
    simp only [DepPattern, AxisPattern, M, Fintype.card_pi]
    have hcard : Fintype.card {s : Finset (Fin (m + 1)) // s.card = 2 * t} =
        (m + 1).choose (2 * t) := by
      rw [Fintype.card_subtype]
      have hpow : (Finset.univ.filter fun s : Finset (Fin (m + 1)) ↦ s.card = 2 * t) =
          Finset.powersetCard (2 * t) (Finset.univ : Finset (Fin (m + 1))) := by
        ext s; simp [Finset.mem_powersetCard]
      rw [hpow, Finset.card_powersetCard, Finset.card_fin]
    simp [hcard]
  have hM_pos : 1 ≤ M := by
    have : 0 < (m + 1).choose (2 * t) := Nat.choose_pos hmt
    exact Nat.one_le_pow _ _ this
  -- Step 1: given any length-`k` list `l` of `DepPattern d m t`, build a partially colored graph
  -- whose `uncoloredNeighborMultiset` encodes `(l : Multiset _)`.
  have hbuild : ∀ (l : List (DepPattern d m t)), l.length = k →
      ∃ P : PartiallyColoredGraph n (d * m), HasTDRep P.graph t d ∧
        uncoloredNeighborMultiset P =
          (l : Multiset (DepPattern d m t)).map
            fun pat ↦ {c : Fin (d * m) | (basisEquiv d m).symm c ∈ depProfile pat} := by
    intro l hl
    let boxFn : Fin n → Finset (Box d) := fun u ↦
      if hu : u.val < d * m then
        let ji := (basisEquiv d m).symm ⟨u.val, hu⟩
        {basisBox ji.1 ji.2}
      else
        let pat := l[u.val - d * m]'(by omega)
        Finset.univ.image fun p : Fin t ↦ depBox pat p
    let R : TDRep (Fin n) t d :=
      { boxes := boxFn
        card_le := fun u ↦ by
          dsimp only [boxFn]
          split_ifs
          · simpa using ht
          · exact (Finset.card_image_le).trans (by simp)
        pairwise_disjoint := fun u ↦ by
          dsimp only [boxFn]
          split_ifs
          · simp
          · intro b₁ hb₁ b₂ hb₂ hne
            simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hb₁ hb₂
            rcases hb₁ with ⟨p, rfl⟩
            rcases hb₂ with ⟨q, rfl⟩
            exact depBox_pairwise_disjoint hd _ (fun h ↦ hne (h ▸ rfl)) }
    let col : Fin (d * m) ↪ Fin n :=
      ⟨fun c ↦ ⟨c.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    let P : PartiallyColoredGraph n (d * m) := ⟨R.toGraph, col⟩
    refine ⟨P, (hasTDRep_iff).mpr ⟨R, rfl⟩, ?_⟩
    let uncol : Finset (Fin n) := Finset.univ \ Finset.univ.image P.color
    let emb : Fin k ↪ Fin n :=
      ⟨fun s ↦ ⟨d * m + s.val, by omega⟩, fun a b h ↦ by
        apply Fin.ext
        have h1 : d * m + a.val = d * m + b.val := congrArg Fin.val h
        omega⟩
    have huncol : uncol = Finset.univ.map emb := by
      ext u
      simp only [uncol, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_map, P, col, emb]
      constructor
      · intro hu
        have hge : d * m ≤ u.val := by
          by_contra hlt
          push Not at hlt
          exact hu ⟨⟨u.val, hlt⟩, Fin.ext rfl⟩
        exact ⟨⟨u.val - d * m, by omega⟩,
          Fin.ext (by change d * m + (u.val - d * m) = u.val; omega)⟩
      · rintro ⟨s, rfl⟩ ⟨c, hc⟩
        have h1 : c.val = d * m + s.val := congrArg Fin.val hc
        omega
    change uncol.val.map (fun v ↦ {c : Fin (d * m) | P.graph.Adj v (P.color c)}) = _
    rw [huncol, Finset.map_val, Multiset.map_map]
    have hl_eq : (l : Multiset (DepPattern d m t)) =
        (Finset.univ : Finset (Fin k)).val.map fun s ↦ l[s.val]'(by omega) := by
      have h1 : l = (List.finRange k).map fun s ↦ l[s.val]'(by omega) := by
        apply List.ext_getElem
        · simp [hl]
        · intro i h1 h2
          simp
      conv_lhs => rw [h1]
      exact (Multiset.map_coe _ _).symm
    rw [hl_eq, Multiset.map_map]
    refine Multiset.map_congr rfl fun s _ ↦ ?_
    ext c
    change R.toGraph.Adj ⟨d * m + s.val, by omega⟩ ⟨c.val, by omega⟩ ↔
      (basisEquiv d m).symm c ∈ depProfile (l[s.val]'(by omega))
    simp only [TDRep.toGraph_adj, R, boxFn]
    have hne : (⟨d * m + s.val, by omega⟩ : Fin n) ≠ ⟨c.val, by omega⟩ := by
      intro h; have h1 : d * m + s.val = c.val := congrArg Fin.val h; omega
    have hnot : ¬ (d * m + s.val < d * m) := by omega
    have hltc : c.val < d * m := c.isLt
    simp only [hnot, ↓reduceDIte, hltc, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, exists_eq_left]
    have hsub : d * m + s.val - d * m = s.val := by omega
    have hl_get : l[d * m + s.val - d * m]'(by omega) = l[s.val]'(by omega) := by
      congr 1
    have hc_eq : (⟨c.val, hltc⟩ : Fin (d * m)) = c := Fin.ext rfl
    rw [hc_eq]
    constructor
    · rintro ⟨_, b₁, ⟨p, rfl⟩, hint⟩
      rw [depBox_intersects_basisBox_iff, hl_get] at hint
      exact ⟨p, hint⟩
    · rintro ⟨p, hp⟩
      refine ⟨hne, depBox (l[d * m + s.val - d * m]'(by omega)) p, ⟨p, rfl⟩, ?_⟩
      rw [depBox_intersects_basisBox_iff, hl_get]
      exact hp
  let g : Sym (DepPattern d m t) k →
      {C : UnlabeledColoredGraph n (d * m) // HasTDRepColored t d C} := fun ν ↦
    let l : List (DepPattern d m t) := Quotient.out ν.val
    have hl : l.length = k := by
      have hq : (l : Multiset (DepPattern d m t)) = ν.val := Quotient.out_eq ν.val
      have hc := congrArg Multiset.card hq
      simpa using hc.trans ν.prop
    let h := hbuild l hl
    ⟨Quotient.mk (coloredIsoSetoid n (d * m)) h.choose, h.choose_spec.1⟩
  have hg_inj : Function.Injective g := by
    intro ν₁ ν₂ heq
    have hl₁ : (Quotient.out ν₁.val : List (DepPattern d m t)).length = k := by
      have hc := congrArg Multiset.card (Quotient.out_eq ν₁.val)
      simpa using hc.trans ν₁.prop
    have hl₂ : (Quotient.out ν₂.val : List (DepPattern d m t)).length = k := by
      have hc := congrArg Multiset.card (Quotient.out_eq ν₂.val)
      simpa using hc.trans ν₂.prop
    have hrel : (coloredIsoSetoid n (d * m)).r
        (hbuild (Quotient.out ν₁.val) hl₁).choose
        (hbuild (Quotient.out ν₂.val) hl₂).choose :=
      Quotient.exact (congrArg Subtype.val heq)
    rcases hrel with ⟨e⟩
    have hms := uncoloredNeighborMultiset_congr e
    rw [(hbuild _ hl₁).choose_spec.2, (hbuild _ hl₂).choose_spec.2] at hms
    have hmap_inj : Function.Injective
        (fun pat : DepPattern d m t ↦
          {c : Fin (d * m) | (basisEquiv d m).symm c ∈ depProfile pat}) := by
      intro p₁ p₂ h
      apply depProfile_injective
      ext ji
      have := Set.ext_iff.mp h (basisEquiv d m ji)
      simpa using this
    have hms_eq : ((Quotient.out ν₁.val : List (DepPattern d m t)) : Multiset _) =
        ((Quotient.out ν₂.val : List (DepPattern d m t)) : Multiset _) :=
      Multiset.map_injective hmap_inj hms
    have hq1 : ((Quotient.out ν₁.val : List (DepPattern d m t)) : Multiset _) = ν₁.val :=
      Quotient.out_eq ν₁.val
    have hq2 : ((Quotient.out ν₂.val : List (DepPattern d m t)) : Multiset _) = ν₂.val :=
      Quotient.out_eq ν₂.val
    exact Subtype.ext (by rw [← hq1, ← hq2, hms_eq])
  -- Step 2: deduce `((M + k - 1).choose k) ≤ cardGtdPrime t d m n`.
  have := finite_unlabeledColoredGraph n (d * m)
  have hcard_sym : Fintype.card (Sym (DepPattern d m t) k) ≤ cardGtdPrime t d m n := by
    rw [Fintype.card_eq_nat_card]
    exact Nat.card_le_card_of_injective g hg_inj
  rw [Sym.card_sym_eq_choose, hM_card] at hcard_sym
  -- Step 3: multiply by `k!` and use exact factorial cancellation!
  have hpow_le : M ^ k ≤ (M + k - 1).choose k * k.factorial := by
    rw [Nat.mul_comm ((M + k - 1).choose k), ← Nat.descFactorial_eq_factorial_mul_choose]
    suffices ∀ j : ℕ, M ^ j ≤ (M + j - 1).descFactorial j from this k
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : M + (j + 1) - 1 = (M + j - 1) + 1 := by omega
      rw [h1, Nat.succ_descFactorial_succ, pow_succ]
      have hge : M ≤ M + j := by omega
      have h2 : M + j = (M + j - 1) + 1 := by omega
      calc M ^ j * M ≤ (M + j - 1).descFactorial j * M := Nat.mul_le_mul_right M ih
        _ ≤ (M + j - 1).descFactorial j * (M + j) := Nat.mul_le_mul_left _ hge
        _ = (M + j) * (M + j - 1).descFactorial j := Nat.mul_comm _ _
        _ = ((M + j - 1) + 1) * (M + j - 1).descFactorial j :=
          congrArg (· * (M + j - 1).descFactorial j) h2
  have hstep1 : M ^ k ≤ cardGtdPrime t d m n * k.factorial :=
    hpow_le.trans (Nat.mul_le_mul_right k.factorial hcard_sym)
  have hstep2 : cardGtdPrime t d m n * k.factorial ≤ cardGtd t d n * n.factorial := by
    calc cardGtdPrime t d m n * k.factorial
        ≤ (cardGtd t d n * n.descFactorial (d * m)) * k.factorial :=
          Nat.mul_le_mul_right k.factorial (cardGtdPrime_le t d m n)
      _ = cardGtd t d n * (n.descFactorial (d * m) * (n - d * m).factorial) := by
          simp only [k, mul_assoc]
      _ = cardGtd t d n * n.factorial := by
          rw [descFactorial_mul_factorial_sub hdm]
  have hM_pow : ((m + 1).choose (2 * t)) ^ (d * k) = M ^ k := by
    simp only [M, pow_mul]
  rw [hM_pow]
  exact hstep1.trans hstep2

end SubclassConstruction

/-! ### Theorem 1 (`thm:succreplbkinterval`) and Corollary 2 (`cor:lbtintdbox`) -/

section Theorem1Proof

private lemma logb_choose_ge {m t : ℕ} (ht : 1 ≤ t) (hmt : 4 * t ≤ m + 1) :
    2 * (t : ℝ) * Real.logb 2 ((m + 2 - 2 * t : ℕ) : ℝ) -
      2 * (t : ℝ) * Real.logb 2 (t : ℝ) +
      2 * (t : ℝ) * (1 / Real.log 2 - 1) -
      Real.logb 2 (2 * (t : ℝ)) / 2 - 1 / Real.log 2 ≤
      Real.logb 2 (((m + 1).choose (2 * t) : ℕ) : ℝ) := by
  have h2t_pos : 1 ≤ 2 * t := by omega
  have hpow : (m + 2 - 2 * t) ^ (2 * t) ≤ (m + 1).choose (2 * t) * (2 * t).factorial := by
    rw [Nat.mul_comm ((m + 1).choose (2 * t)), ← Nat.descFactorial_eq_factorial_mul_choose]
    have hdesc : ∀ a b : ℕ, b ≤ a → (a + 1 - b) ^ b ≤ a.descFactorial b := by
      intro a b
      induction b generalizing a with
      | zero => intro _; simp
      | succ b ih =>
        intro hba
        cases a with
        | zero => omega
        | succ a =>
          rw [Nat.succ_descFactorial_succ, pow_succ]
          have h1 : a + 1 + 1 - (b + 1) = a + 1 - b := by omega
          rw [h1]
          have h2 : a + 1 - b ≤ a + 1 := by omega
          calc (a + 1 - b) ^ b * (a + 1 - b)
              ≤ a.descFactorial b * (a + 1 - b) := Nat.mul_le_mul_right _ (ih a (by omega))
            _ ≤ a.descFactorial b * (a + 1) := Nat.mul_le_mul_left _ h2
            _ = (a + 1) * a.descFactorial b := Nat.mul_comm _ _
    have h := hdesc (m + 1) (2 * t) (by omega)
    have heq : m + 1 + 1 - 2 * t = m + 2 - 2 * t := by omega
    rwa [heq] at h
  have hpowR : (((m + 2 - 2 * t : ℕ) : ℝ) ^ (2 * t)) ≤
      (((m + 1).choose (2 * t) : ℕ) : ℝ) * (((2 * t).factorial : ℕ) : ℝ) := by
    exact_mod_cast hpow
  have hpos1 : (0 : ℝ) < ((m + 2 - 2 * t : ℕ) : ℝ) := by
    have : 1 ≤ m + 2 - 2 * t := by omega
    exact_mod_cast this
  have hposC : (0 : ℝ) < (((m + 1).choose (2 * t) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * t ≤ m + 1)
  have hposF : (0 : ℝ) < (((2 * t).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * t)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (pow_pos hpos1 _) hpowR
  rw [Real.logb_pow, Real.logb_mul (ne_of_gt hposC) (ne_of_gt hposF)] at hlog
  have hst := logb_two_factorial_le h2t_pos
  have h2t_cast : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
  have hlog2t : Real.logb 2 (2 * (t : ℝ)) = 1 + Real.logb 2 (t : ℝ) := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  rw [h2t_cast] at hlog hst
  have hst' : Real.logb 2 (((2 * t).factorial : ℕ) : ℝ) ≤
      2 * (t : ℝ) * (1 + Real.logb 2 (t : ℝ)) - 2 * (t : ℝ) / Real.log 2 +
        Real.logb 2 (2 * (t : ℝ)) / 2 + 1 / Real.log 2 := by
    linarith [show 2 * (t : ℝ) * Real.logb 2 (2 * (t : ℝ)) =
      2 * (t : ℝ) * (1 + Real.logb 2 (t : ℝ)) by rw [hlog2t]]
  have hdiv_eq : 2 * (t : ℝ) / Real.log 2 = 2 * (t : ℝ) * (1 / Real.log 2) := by ring
  linarith

private lemma seven_twelfths_lt_logb_three_halves : (7 / 12 : ℝ) < Real.logb 2 (3 / 2 : ℝ) := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3 / 2)]
  have h12 : ((2 : ℝ) ^ (7 / 12 : ℝ)) ^ (12 : ℕ) < (3 / 2 : ℝ) ^ (12 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (7 / 12 : ℝ)) 12,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : (7 / 12 : ℝ) * (12 : ℕ) = (7 : ℕ) := by norm_num
    rw [hmul, Real.rpow_natCast]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 12 (by norm_num) h12

private lemma inv_log_two_gt : (1.4426 : ℝ) < 1 / Real.log 2 := by
  rw [lt_div_iff₀ log_two_pos]
  have h := Real.log_two_lt_d9
  linarith

private lemma inv_log_two_lt : 1 / Real.log 2 < (1.4428 : ℝ) := by
  rw [div_lt_iff₀ log_two_pos]
  have h := Real.log_two_gt_d9
  linarith

private lemma half_logb_two_mul_le {t : ℕ} (ht : 1 ≤ t) :
    Real.logb 2 (2 * (t : ℝ)) / 2 ≤ 0.0451 * (t : ℝ) + 1.779 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlog_le : Real.log (2 * (t : ℝ) / 32) ≤ 2 * (t : ℝ) / 32 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [this, Real.log_pow]; ring
  rw [Real.log_div (by positivity) (by norm_num), hlog32] at hlog_le
  have hl2 : 0 < Real.log 2 := log_two_pos
  have hl2_gt : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_lt : Real.log 2 < (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hmul_t : 0.693147 * (t : ℝ) ≤ Real.log 2 * (t : ℝ) := by nlinarith
  rw [Real.logb, div_div, div_le_iff₀ (by positivity : (0 : ℝ) < Real.log 2 * 2)]
  have hrhs : (0.0451 * (t : ℝ) + 1.779) * (Real.log 2 * 2) =
      0.0902 * (Real.log 2 * (t : ℝ)) + 3.558 * Real.log 2 := by ring
  rw [hrhs]
  -- Wait: `5 * log 2 - 1 = 2.465735 < 3.558 * 0.693147 = 2.4662`!
  -- And `2 * t / 32 = 0.0625 * t ≤ 0.0902 * 0.693147 * t = 0.06252 * t`!
  linarith

private lemma neg_point003_le_logb {x : ℝ} (hx : 499 / 500 ≤ x) :
    (-0.003 : ℝ) ≤ Real.logb 2 x := by
  have hx_pos : 0 < x := by linarith
  have h1 : Real.log (1 / x) ≤ 1 / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by norm_num) (ne_of_gt hx_pos), Real.log_one, zero_sub] at h1
  have h2 : 1 / x - 1 ≤ 1 / 499 := by
    rw [div_sub_one (ne_of_gt hx_pos), div_le_div_iff₀ hx_pos (by norm_num)]
    linarith
  have hl2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb, le_div_iff₀ log_two_pos]
  nlinarith

/-- **Explicit finite-`n` master form of Theorem 1 (`thm:succreplbkinterval`)**:
Whenever `t ≥ 1`, `d ≥ 1`, `n ≥ 16`, and `t * d ^ 2 * logb 2 n ≤ n / 1000`,
$$\log_2 |\mathcal{G}_{t,d}| \ge (2dt - 1) n \log_2 n - [4 n \log_2 d + 2 n \log_2 t +
 2 n \log_2 \log_2 n + n] d t - 2 n - (\tfrac{1}{2} \log_2 n + 2).$$ -/
theorem thm_succreplbkinterval_explicit {t d n : ℕ}
    (ht : 1 ≤ t) (hd : 1 ≤ d) (hn : 16 ≤ n)
    (hratio : (t : ℝ) * (d : ℝ) ^ 2 * Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 1000) :
    (2 * (d : ℝ) * (t : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) -
      (4 * (n : ℝ) * Real.logb 2 (d : ℝ) + 2 * (n : ℝ) * Real.logb 2 (t : ℝ) +
        2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) * (d : ℝ) * (t : ℝ) -
      2 * (n : ℝ) - (Real.logb 2 (n : ℝ) / 2 + 2) ≤
      Real.logb 2 (cardGtd t d n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hln_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
    norm_num; linarith
  have hln_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  let mReal : ℝ := (3 / 2 : ℝ) * (n : ℝ) / ((d : ℝ) ^ 2 * Real.logb 2 (n : ℝ))
  have hmReal_ge : 1500 * (t : ℝ) ≤ mReal := by
    dsimp only [mReal]
    rw [le_div_iff₀ (by positivity)]
    linarith [show 1500 * (t : ℝ) * ((d : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) =
      1500 * ((t : ℝ) * (d : ℝ) ^ 2 * Real.logb 2 (n : ℝ)) by ring]
  have hmReal_nonneg : 0 ≤ mReal := by linarith
  let m : ℕ := Nat.floor mReal
  have hm_le : (m : ℝ) ≤ mReal := Nat.floor_le hmReal_nonneg
  have hm_gt : mReal - 1 < (m : ℝ) := Nat.sub_one_lt_floor mReal
  have hm_ge4t : 4 * (t : ℝ) ≤ (m : ℝ) := by linarith
  have hmt4 : 4 * t ≤ m + 1 := by
    have h4 : ((4 * t : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  have hdm_le : d * m ≤ n := by
    have h1 : (d : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      have h2 : (d : ℝ) * mReal = (3 / 2 : ℝ) * (n : ℝ) / ((d : ℝ) * Real.logb 2 (n : ℝ)) := by
        dsimp only [mReal]; field_simp
      have h3 : (4 : ℝ) ≤ (d : ℝ) * Real.logb 2 (n : ℝ) := by nlinarith
      have h4 : (3 / 2 : ℝ) * (n : ℝ) / ((d : ℝ) * Real.logb 2 (n : ℝ)) ≤ (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h5 : (d : ℝ) * (m : ℝ) ≤ (d : ℝ) * mReal := mul_le_mul_of_nonneg_left hm_le hd_pos.le
      linarith
    exact_mod_cast h1
  have hmaster := pow_choose_le_cardGtd_mul_factorial ht hd (by omega : 2 * t ≤ m + 1) hdm_le
  have hmasterR : (((m + 1).choose (2 * t) : ℕ) : ℝ) ^ (d * (n - d * m)) ≤
      (cardGtd t d n : ℝ) * (n.factorial : ℝ) := by exact_mod_cast hmaster
  have hC_pos : (0 : ℝ) < (((m + 1).choose (2 * t) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * t ≤ m + 1)
  have hG_pos : (0 : ℝ) < (cardGtd t d n : ℝ) := by exact_mod_cast cardGtd_pos t d n
  have hF_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (pow_pos hC_pos _) hmasterR
  rw [Real.logb_pow, Real.logb_mul (ne_of_gt hG_pos) (ne_of_gt hF_pos)] at hlog
  have hratio_m : 499 / 500 ≤ ((m + 2 - 2 * t : ℕ) : ℝ) / mReal := by
    have hsub : ((m + 2 - 2 * t : ℕ) : ℝ) = (m : ℝ) + 2 - 2 * (t : ℝ) := by
      have : 2 * t ≤ m + 2 := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hsub, le_div_iff₀ (by positivity)]
    linarith
  have hlog_m_diff : Real.logb 2 mReal - 0.003 ≤ Real.logb 2 ((m + 2 - 2 * t : ℕ) : ℝ) := by
    have hpos1 : (0 : ℝ) < ((m + 2 - 2 * t : ℕ) : ℝ) := by
      have : 1 ≤ m + 2 - 2 * t := by omega
      exact_mod_cast this
    have hdiv_eq : Real.logb 2 (((m + 2 - 2 * t : ℕ) : ℝ) / mReal) =
        Real.logb 2 ((m + 2 - 2 * t : ℕ) : ℝ) - Real.logb 2 mReal :=
      Real.logb_div (ne_of_gt hpos1) (by positivity)
    have hneg := neg_point003_le_logb hratio_m
    linarith
  have hlog_mReal : Real.logb 2 mReal =
      Real.logb 2 (3 / 2 : ℝ) + Real.logb 2 (n : ℝ) -
        2 * Real.logb 2 (d : ℝ) - Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    dsimp only [mReal]
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (ne_of_gt hn_pos),
      Real.logb_mul (by positivity) (ne_of_gt hln_pos),
      Real.logb_pow]
    push_cast; ring
  have hch_ub : Real.logb 2 (((m + 1).choose (2 * t) : ℕ) : ℝ) ≤
      2 * (t : ℝ) * Real.logb 2 (n : ℝ) := by
    have hm1_le_n : m + 1 ≤ n := by
      have hd2_ln : (4 : ℝ) ≤ (d : ℝ) ^ 2 * Real.logb 2 (n : ℝ) := by
        have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hmReal_ub : mReal ≤ (3 / 8 : ℝ) * (n : ℝ) := by
        dsimp only [mReal]
        rw [div_le_iff₀ (by positivity)]
        have : (3 / 2 : ℝ) * (n : ℝ) = (3 / 8 : ℝ) * (n : ℝ) * 4 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hd2_ln (by positivity)
      have h1 : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast h1
    have hle1 : (m + 1).choose (2 * t) ≤ (m + 1) ^ (2 * t) := Nat.choose_le_pow (m + 1) (2 * t)
    have hle2 : ((m + 1) ^ (2 * t) : ℕ) ≤ n ^ (2 * t) := Nat.pow_le_pow_left hm1_le_n (2 * t)
    have hleR : (((m + 1).choose (2 * t) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 * t) := by
      exact_mod_cast hle1.trans hle2
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hC_pos hleR
    rw [Real.logb_pow] at h
    push_cast at h
    exact h
  have hdm_term : (d : ℝ) * ((d * m : ℕ) : ℝ) *
      Real.logb 2 (((m + 1).choose (2 * t) : ℕ) : ℝ) ≤ 3 * (t : ℝ) * (n : ℝ) := by
    have hdm_r : (d : ℝ) * ((d * m : ℕ) : ℝ) = (d : ℝ) ^ 2 * (m : ℝ) := by push_cast; ring
    rw [hdm_r]
    have hm_bound : (d : ℝ) ^ 2 * (m : ℝ) * Real.logb 2 (n : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
      calc (d : ℝ) ^ 2 * (m : ℝ) * Real.logb 2 (n : ℝ)
          ≤ (d : ℝ) ^ 2 * mReal * Real.logb 2 (n : ℝ) := by gcongr
        _ = (3 / 2 : ℝ) * (n : ℝ) := by dsimp only [mReal]; field_simp
    calc (d : ℝ) ^ 2 * (m : ℝ) * Real.logb 2 (((m + 1).choose (2 * t) : ℕ) : ℝ)
        ≤ (d : ℝ) ^ 2 * (m : ℝ) * (2 * (t : ℝ) * Real.logb 2 (n : ℝ)) := by gcongr
      _ = 2 * (t : ℝ) * ((d : ℝ) ^ 2 * (m : ℝ) * Real.logb 2 (n : ℝ)) := by ring
      _ ≤ 2 * (t : ℝ) * ((3 / 2 : ℝ) * (n : ℝ)) := by gcongr
      _ = 3 * (t : ℝ) * (n : ℝ) := by ring
  have hsplit : ((d * (n - d * m) : ℕ) : ℝ) *
      Real.logb 2 (((m + 1).choose (2 * t) : ℕ) : ℝ) =
      (d : ℝ) * (n : ℝ) * Real.logb 2 (((m + 1).choose (2 * t) : ℕ) : ℝ) -
      (d : ℝ) * ((d * m : ℕ) : ℝ) * Real.logb 2 (((m + 1).choose (2 * t) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hdm_le]; ring
  have hst_n := logb_two_factorial_le (by omega : 1 ≤ n)
  have hinv_gt := inv_log_two_gt
  have hinv_lt := inv_log_two_lt
  have h32_gt := seven_twelfths_lt_logb_three_halves
  have hmul_n : (1.4426 : ℝ) * (n : ℝ) ≤ (n : ℝ) / Real.log 2 := by
    rw [div_eq_mul_inv, ← one_div]
    nlinarith
  -- Isolate the linear combination in `hlog` before splitting `t = 1` vs `t ≥ 2`.
  have hcore : (d : ℝ) * (n : ℝ) * Real.logb 2 (((m + 1).choose (2 * t) : ℕ) : ℝ) -
      3 * (t : ℝ) * (n : ℝ) -
      ((n : ℝ) * Real.logb 2 (n : ℝ) - (1.4426 : ℝ) * (n : ℝ) +
        Real.logb 2 (n : ℝ) / 2 + 2) ≤
      Real.logb 2 (cardGtd t d n : ℝ) := by
    linarith
  by_cases ht1 : t = 1
  · subst ht1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hch1 : (m : ℝ) ^ 2 ≤ 2 * (((m + 1).choose 2 : ℕ) : ℝ) := by
      have hnat : m * m ≤ 2 * (m + 1).choose 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
        rw [h2]
        exact Nat.mul_le_mul_right m (Nat.le_succ m)
      have hcast : ((m * m : ℕ) : ℝ) ≤ ((2 * (m + 1).choose 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith [sq (m : ℝ)]
    have hlog1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hch1
    rw [Real.logb_pow, Real.logb_mul (by norm_num) (ne_of_gt hC_pos),
      Real.logb_self_eq_one (by norm_num)] at hlog1
    have hm_ge_m2 : ((m + 2 - 2 * 1 : ℕ) : ℝ) = (m : ℝ) := by
      have : m + 2 - 2 * 1 = m := by omega
      rw [this]
    rw [hm_ge_m2, hlog_mReal] at hlog_m_diff
    have hC1_lb : 2 * (Real.logb 2 (n : ℝ) - 2 * Real.logb 2 (d : ℝ) -
        Real.logb 2 (Real.logb 2 (n : ℝ))) + (2 * (7 / 12 - 0.003) - 1) ≤
        Real.logb 2 (((m + 1).choose 2 : ℕ) : ℝ) := by
      push_cast at hlog1
      linarith
    have hdn_C := mul_le_mul_of_nonneg_left hC1_lb (by positivity : (0 : ℝ) ≤ (d : ℝ) * (n : ℝ))
    have hslack : (0 : ℝ) ≤ (d : ℝ) * (n : ℝ) * (2 * (7 / 12 - 0.003 : ℝ)) +
        (n : ℝ) * (1.4426 + 2 - 3) := by
      have hdn_nn : (0 : ℝ) ≤ (d : ℝ) * (n : ℝ) := by positivity
      have h1 : (0 : ℝ) ≤ (d : ℝ) * (n : ℝ) * (2 * (7 / 12 - 0.003 : ℝ)) := by positivity
      have h2 : (0 : ℝ) ≤ (n : ℝ) * (1.4426 + 2 - 3) := by positivity
      linarith
    have hlog1_zero : Real.logb 2 (1 : ℝ) = 0 := Real.logb_one
    have hgoal_ring :
        (2 * (d : ℝ) * (1 : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) -
          (4 * (n : ℝ) * Real.logb 2 (d : ℝ) + 2 * (n : ℝ) * (0 : ℝ) +
            2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) * (d : ℝ) * (1 : ℝ) -
          2 * (n : ℝ) - (Real.logb 2 (n : ℝ) / 2 + 2) =
        (d : ℝ) * (n : ℝ) * (2 * (Real.logb 2 (n : ℝ) - 2 * Real.logb 2 (d : ℝ) -
            Real.logb 2 (Real.logb 2 (n : ℝ))) + (2 * (7 / 12 - 0.003) - 1)) -
          3 * (1 : ℝ) * (n : ℝ) -
          ((n : ℝ) * Real.logb 2 (n : ℝ) - (1.4426 : ℝ) * (n : ℝ) +
            Real.logb 2 (n : ℝ) / 2 + 2) -
          ((d : ℝ) * (n : ℝ) * (2 * (7 / 12 - 0.003 : ℝ)) + (n : ℝ) * (1.4426 + 2 - 3)) := by
      ring
    simp only [Nat.cast_one, hlog1_zero] at hcore ⊢
    rw [hgoal_ring]
    linarith
  · have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 ≤ t)
    have hch := logb_choose_ge ht hmt4
    have hhalf := half_logb_two_mul_le ht
    rw [hlog_mReal] at hlog_m_diff
    have h1 : 2 * (t : ℝ) * (7 / 12 - 0.003 : ℝ) ≤
        2 * (t : ℝ) * (Real.logb 2 (3 / 2 : ℝ) - 0.003) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h2 : 2 * (t : ℝ) * (1.4426 - 1 : ℝ) ≤ 2 * (t : ℝ) * (1 / Real.log 2 - 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h3 : 2 * (t : ℝ) * (Real.logb 2 (3 / 2 : ℝ) + Real.logb 2 (n : ℝ) -
        2 * Real.logb 2 (d : ℝ) - Real.logb 2 (Real.logb 2 (n : ℝ)) - 0.003) ≤
        2 * (t : ℝ) * Real.logb 2 ((m + 2 - 2 * t : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_m_diff (by positivity)
    have hC_lb : 2 * (t : ℝ) * (Real.logb 2 (n : ℝ) - 2 * Real.logb 2 (d : ℝ) -
        Real.logb 2 (Real.logb 2 (n : ℝ)) - Real.logb 2 (t : ℝ)) +
        2.0005 * (t : ℝ) - 3.2218 ≤
        Real.logb 2 (((m + 1).choose (2 * t) : ℕ) : ℝ) := by
      have hinv_lt : 1 / Real.log 2 < (1.4428 : ℝ) := inv_log_two_lt
      linarith only [hch, hhalf, h1, h2, h3, hinv_lt, ht2]
    have hdn_C := mul_le_mul_of_nonneg_left hC_lb (by positivity : (0 : ℝ) ≤ (d : ℝ) * (n : ℝ))
    have hslack_dt : (0 : ℝ) ≤ ((d : ℝ) - 1) * (3.0005 * (t : ℝ) - 3.2218) +
        (0.0005 * (t : ℝ) + 0.2208) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have ha : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith only [hd1]
      have hb : (0 : ℝ) ≤ 3.0005 * (t : ℝ) - 3.2218 := by linarith only [ht2]
      have hc : (0 : ℝ) ≤ 0.0005 * (t : ℝ) + 0.2208 := by linarith only [ht2]
      exact add_nonneg (mul_nonneg ha hb) hc
    have hslack_n : (0 : ℝ) ≤ (n : ℝ) * (((d : ℝ) - 1) * (3.0005 * (t : ℝ) - 3.2218) +
        (0.0005 * (t : ℝ) + 0.2208)) :=
      mul_nonneg hn_pos.le hslack_dt
    have hgoal_ring : ∀ Ln Ld Lt Lln : ℝ,
        (2 * (d : ℝ) * (t : ℝ) - 1) * (n : ℝ) * Ln -
          (4 * (n : ℝ) * Ld + 2 * (n : ℝ) * Lt + 2 * (n : ℝ) * Lln + (n : ℝ)) * (d : ℝ) * (t : ℝ) -
          2 * (n : ℝ) - (Ln / 2 + 2) =
        (d : ℝ) * (n : ℝ) *
            (2 * (t : ℝ) * (Ln - 2 * Ld - Lln - Lt) + 2.0005 * (t : ℝ) - 3.2218) -
          3 * (t : ℝ) * (n : ℝ) -
          ((n : ℝ) * Ln - (1.4426 : ℝ) * (n : ℝ) + Ln / 2 + 2) -
          (n : ℝ) * (((d : ℝ) - 1) * (3.0005 * (t : ℝ) - 3.2218) +
            (0.0005 * (t : ℝ) + 0.2208)) :=
      fun Ln Ld Lt Lln ↦ by ring
    rw [hgoal_ring (Real.logb 2 (n : ℝ)) (Real.logb 2 (d : ℝ)) (Real.logb 2 (t : ℝ))
      (Real.logb 2 (Real.logb 2 (n : ℝ)))]
    linarith only [hdn_C, hslack_n, hcore]

/-- **Theorem 1 (`thm:succreplbkinterval`, `main.tex:128-131, 287-294`)**:
For any sequences $t(n), d(n) \ge 1$ with $t(n) d(n)^2 = o(n / \log_2 n)$, there exists a
universal $O(\log_2 n)$ error term (explicitly $\frac{1}{2} \log_2 n + 2$) such that for all
sufficiently large $n$,
$$\log_2 |\mathcal{G}_{t(n), d(n)}| \ge (2 d t - 1) n \log_2 n -
 [4 n \log_2 d + 2 n \log_2 t + 2 n \log_2 \log_2 n + n] d t - 2 n -
 (\tfrac{1}{2}\log_2 n + 2).$$ -/
theorem thm_succreplbkinterval {t d : ℕ → ℕ}
    (ht : ∀ n, 1 ≤ t n) (hd : ∀ n, 1 ≤ d n)
    (ho : (fun n : ℕ ↦ ((t n : ℝ) * (d n : ℝ) ^ 2)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ))) :
    ∀ᶠ n in atTop,
      (2 * (d n : ℝ) * (t n : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) -
        (4 * (n : ℝ) * Real.logb 2 (d n : ℝ) + 2 * (n : ℝ) * Real.logb 2 (t n : ℝ) +
          2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) + (n : ℝ)) *
          (d n : ℝ) * (t n : ℝ) -
        2 * (n : ℝ) - (Real.logb 2 (n : ℝ) / 2 + 2) ≤
      Real.logb 2 (cardGtd (t n) (d n) n : ℝ) := by
  have hbound := ho.bound (by norm_num : (0 : ℝ) < 1 / 1000)
  filter_upwards [hbound, eventually_ge_atTop 16] with n hn_o hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hln_pos : 0 < Real.logb 2 (n : ℝ) := by
    apply Real.logb_pos (by norm_num)
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hn_o
  have hratio : (t n : ℝ) * (d n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 1000 := by
    have := mul_le_mul_of_nonneg_right hn_o hln_pos.le
    have heq : (1 / 1000 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) * Real.logb 2 (n : ℝ) =
        (n : ℝ) / 1000 := by
      field_simp
    linarith
  exact thm_succreplbkinterval_explicit (ht n) (hd n) hn16 hratio

/-- **Corollary 2, Part 1 (`cor:lbtintdbox`, `main.tex:136-141, 300-303`)**:
Lower bound on $\log_2 |\mathcal{G}_t|$ for $t$-interval graphs ($d = 1$) whenever
$t(n) = o(n / \log_2 n)$. -/
theorem cor_lbtintdbox_interval {t : ℕ → ℕ}
    (ht : ∀ n, 1 ≤ t n)
    (ho : (fun n : ℕ ↦ (t n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ))) :
    ∀ᶠ n in atTop,
      (2 * (t n : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) -
        (t n : ℝ) * (n : ℝ) * (2 * Real.logb 2 (t n : ℝ) +
          2 * Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) -
        2 * (n : ℝ) - (Real.logb 2 (n : ℝ) / 2 + 2) ≤
      Real.logb 2 (cardGt (t n) n : ℝ) := by
  have ho' : (fun n : ℕ ↦ ((t n : ℝ) * ((1 : ℕ) : ℝ) ^ 2)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ)) := by simpa using ho
  filter_upwards [thm_succreplbkinterval ht (fun _ ↦ le_rfl) ho'] with n hn
  have hlog1 : Real.logb 2 (1 : ℝ) = 0 := Real.logb_one
  rw [cardGt_eq]
  simp only [Nat.cast_one, hlog1, mul_zero, zero_add] at hn
  linarith

/-- **Corollary 2, Part 2 (`cor:lbtintdbox`, `main.tex:136-142, 300-303`)**:
Lower bound on $\log_2 |\mathcal{G}_d|$ for $d$-boxicity graphs ($t = 1$) whenever
$d(n)^2 = o(n / \log_2 n)$. -/
theorem cor_lbtintdbox_boxicity {d : ℕ → ℕ}
    (hd : ∀ n, 1 ≤ d n)
    (ho : (fun n : ℕ ↦ ((d n : ℝ) ^ 2)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ))) :
    ∀ᶠ n in atTop,
      (2 * (d n : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) -
        (d n : ℝ) * (n : ℝ) * (4 * Real.logb 2 (d n : ℝ) +
          2 * Real.logb 2 (Real.logb 2 (n : ℝ)) + 1) -
        2 * (n : ℝ) - (Real.logb 2 (n : ℝ) / 2 + 2) ≤
      Real.logb 2 (cardGd (d n) n : ℝ) := by
  have ho' : (fun n : ℕ ↦ (((1 : ℕ) : ℝ) * (d n : ℝ) ^ 2)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) / Real.logb 2 (n : ℝ)) := by simpa using ho
  filter_upwards [thm_succreplbkinterval (fun _ ↦ le_rfl) hd ho'] with n hn
  have hlog1 : Real.logb 2 (1 : ℝ) = 0 := Real.logb_one
  rw [cardGd_eq]
  simp only [Nat.cast_one, hlog1, mul_zero, add_zero, mul_one] at hn
  linarith

end Theorem1Proof

end Papers.arxiv_2311_02427
