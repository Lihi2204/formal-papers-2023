module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Semenov, Alexander Shen, Nikolay
Vereshchagin, "Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)",
arXiv:2303.13185 (v2), https://arxiv.org/abs/2303.13185. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_13185.Curves
public import Papers.arxiv_2303_13185.ResourceEquivalence
public import Papers.arxiv_2303_13185.Stochasticity

import PaperLib.Computability.KolmogorovComplexity.Symmetry
import Papers.arxiv_2303_13185.ModelSelection

/-!
# Section 4: Main Theorem of Algorithmic Statistics and Domain Refinement

Formalization of the Main Theorem of Algorithmic Statistics and domain refinements from Section 4
(*Равносильность трёх подходов*, lines 577–614, 635) of Alexey Semenov, Alexander Shen, and
Nikolay Vereshchagin, *Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)*
(`arXiv:2303.13185v2`), building on `Papers.«arxiv-2303.13185».Curves`, under standard Lean axioms:

- **Main Theorem of Algorithmic Statistics**
  (`Papers.«arxiv-2303.13185».main_theorem_algorithmic_statistics`): all six directed
  $O(\log n)$-neighborhood coverings among `upperGraph (resourceCurve x)`,
  `upperGraph (optCurve x)`, and `upperGraph (stochCurve x)` hold uniformly for every $n$-bit
  string `x`.
- **Domain refinement and unrestricted counterexample for $k \mapsto k + H_k(x) - C(x)$**:
  `Papers.«arxiv-2303.13185».rawStructureCurve` dominates `Papers.«arxiv-2303.13185».optCurve`,
  agrees with it up to an $O(\log n)$-neighborhood on $k \le C(x)$
  (`Papers.«arxiv-2303.13185».exists_restrictedUpperGraph_optCurve_rawStructureCurve_equiv`), and
  separates linearly on $0^n$ at $k = n$, refuting global $O(\log n)$ upper-graph equivalence
  (`Papers.«arxiv-2303.13185».exists_natAsString_rawStructureCurve_linear_gap`,
  `Papers.«arxiv-2303.13185».not_global_stochCurve_rawStructureCurve_equiv`,
  `Papers.«arxiv-2303.13185».not_global_resourceCurve_rawStructureCurve_equiv`,
  `Papers.«arxiv-2303.13185».not_global_optCurve_rawStructureCurve_equiv`).
- **Non-degenerate intended-domain curve witnesses**
  (`Papers.«arxiv-2303.13185».exists_nondegenerate_bimodal_curve_word`): explicit $n$-bit strings
  whose three curves simultaneously exceed $n / 5$ at $k = n / 5$ and drop to $O(1)$ by
  $k = n / 2$.

## Main declarations

- `Papers.«arxiv-2303.13185».exists_resourceCurve_optCurve_equiv`,
  `Papers.«arxiv-2303.13185».exists_optCurve_stochCurve_equiv`,
  `Papers.«arxiv-2303.13185».main_theorem_algorithmic_statistics`.
- `Papers.«arxiv-2303.13185».rawStructureCurve`,
  `Papers.«arxiv-2303.13185».rawStructureCurve_zero`,
  `Papers.«arxiv-2303.13185».optCurve_le_rawStructureCurve`,
  `Papers.«arxiv-2303.13185».upperGraph_rawStructureCurve_subset`,
  `Papers.«arxiv-2303.13185».restrictedUpperGraph`,
  `Papers.«arxiv-2303.13185».exists_restrictedUpperGraph_optCurve_rawStructureCurve_equiv`,
  `Papers.«arxiv-2303.13185».exists_natAsString_rawStructureCurve_linear_gap`,
  `Papers.«arxiv-2303.13185».not_global_stochCurve_rawStructureCurve_equiv`,
  `Papers.«arxiv-2303.13185».not_global_resourceCurve_rawStructureCurve_equiv`,
  `Papers.«arxiv-2303.13185».not_global_optCurve_rawStructureCurve_equiv`.
- `Papers.«arxiv-2303.13185».exists_nondegenerate_bimodal_curve_word`.

## Source correspondence

Corresponds to `kolmogorov-algorithmic-statistics.tex`
(`arXiv:2303.13185v2`, Section 4, `\section{Равносильность трёх подходов}`, lines 577–614, 635;
no `\label` macros appear in Section 4):
- Lines 591–596: `Papers.«arxiv-2303.13185».rawStructureCurve`,
  `Papers.«arxiv-2303.13185».restrictedUpperGraph`,
  `Papers.«arxiv-2303.13185».exists_restrictedUpperGraph_optCurve_rawStructureCurve_equiv`.
- Lines 607–611:
  `Papers.«arxiv-2303.13185».main_theorem_algorithmic_statistics`,
  `Papers.«arxiv-2303.13185».exists_nondegenerate_bimodal_curve_word`.

## Formalization notes

In `arXiv:2303.13185v2`, Section 4 (`kolmogorov-algorithmic-statistics.tex`, lines 591–612),
the second curve is written first as $k \mapsto k + H_k(x) - K(x)$
(`Papers.«arxiv-2303.13185».rawStructureCurve`) and immediately restated as
$\min_{C(S) \le k} \delta(x \mid S)$ (`Papers.«arxiv-2303.13185».optCurve`), followed by the
neighborhood equivalence of the three upper-graphs without explicitly stating the domain
restriction $k \le C(x)$ (`Computability.plainComplexity`) on the first formula. On $k \le C(x)$,
chunk subdivision of level models establishes $O(\log n)$-neighborhood agreement between the two
formulations
(`Papers.«arxiv-2303.13185».exists_restrictedUpperGraph_optCurve_rawStructureCurve_equiv`). For
unrestricted $k > C(x)$, however, $k + H_k(x) - C(x) \ge k - C(x)$ grows linearly in $k$ whereas
$\min_{C(S) \le k} \delta(x \mid S)$, $C^{B(k)}(x) - C(x)$, and $\min_{C(S) \le k} d(x \mid S)$
stabilize near $0$ once $k \ge C(x) + O(1)$. Accordingly,
`Papers.«arxiv-2303.13185».main_theorem_algorithmic_statistics` uses
`Papers.«arxiv-2303.13185».optCurve` globally, while
`Papers.«arxiv-2303.13185».exists_natAsString_rawStructureCurve_linear_gap`,
`Papers.«arxiv-2303.13185».not_global_stochCurve_rawStructureCurve_equiv`,
`Papers.«arxiv-2303.13185».not_global_resourceCurve_rawStructureCurve_equiv`, and
`Papers.«arxiv-2303.13185».not_global_optCurve_rawStructureCurve_equiv` document the
unrestricted-domain separation on $0^n$ (`Computability.natAsString n`). See
`Papers.«arxiv-2303.13185».Curves` for Endnote 13 (`literalEnumUpperGraph` vs. `enumUpperGraph`).
-/

public section

namespace Papers.arxiv_2303_13185

open Computability

/-! ### 1. Logarithmic Calibration and Level-Model Helpers -/

section Preliminaries


private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans h)

private lemma log2_le_of_le_linear {k n A B : ℕ} (h : k ≤ A * n + B) :
    Nat.log2 k ≤ Nat.log2 (n + 2) + A + B := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h₁ : n + 3 ≤ 2 ^ (Nat.log2 (n + 2) + 1) := Nat.lt_log2_self
    have h₂ : A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self
    have h₃ : B + 1 ≤ 2 ^ B := Nat.lt_two_pow_self
    have hlt : k < (n + 3) * (A + 1) * (B + 1) := calc
      k ≤ A * n + B := h
      _ < A * n + B + 1 + A * n * B := by omega
      _ = (A * n + 1) * (B + 1) := by ring
      _ ≤ (A * n + n + 3 * A + 3) * (B + 1) := Nat.mul_le_mul_right (B + 1) (by omega)
      _ = (n + 3) * (A + 1) * (B + 1) := by ring
    have hpow : (n + 3) * (A + 1) * (B + 1) ≤ 2 ^ (Nat.log2 (n + 2) + A + B + 1) := by
      rw [show Nat.log2 (n + 2) + A + B + 1 = (Nat.log2 (n + 2) + 1) + A + B by omega,
        Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
    exact Nat.le_of_lt_succ ((Nat.log2_lt hk).mpr (hlt.trans_le hpow))

private lemma nat_clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1 := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · have hpos := Nat.clog_pos (by decide : 1 < 2) hgt
    have hlt : Nat.clog 2 m - 1 < Nat.clog 2 m := by omega
    have hnat : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
    have hcast : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hnat
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hcast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_sub hpos, Nat.cast_one] at hlog
    linarith

private lemma nat_log2_le_logb {k : ℕ} (hk : 1 ≤ k) : (Nat.log2 k : ℝ) ≤ Real.logb 2 k := by
  have hcast : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hcast
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, ← Nat.log2_eq_log_two] at hlog

private lemma logb_two_lt_nat_log2_add_one {m : ℕ} (hm : 1 ≤ m) :
    Real.logb 2 (m : ℝ) < (Nat.log2 m : ℝ) + 1 := by
  have hlt : (m : ℝ) < (2 : ℝ) ^ (Nat.log2 m + 1) := by exact_mod_cast (@Nat.lt_log2_self m)
  have hlog := Real.logb_lt_logb one_lt_two (by exact_mod_cast hm) hlt
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add,
    Nat.cast_one] at hlog

private lemma logb_two_add_two_nonneg (n : ℕ) : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
  Real.logb_nonneg one_lt_two (by linarith)

private lemma cast_log2_linear_le_logb {a₁ a₀ c₁ c₀ n : ℕ} (h₁ : a₁ ≤ c₁) (h₀ : a₀ ≤ c₀) :
    ((a₁ * Nat.log2 (n + 2) + a₀ : ℕ) : ℝ) ≤ (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  have hcast : ((a₁ * Nat.log2 (n + 2) + a₀ : ℕ) : ℝ) =
      (a₁ : ℝ) * (Nat.log2 (n + 2) : ℝ) + (a₀ : ℝ) := by push_cast; ring
  have hlog : (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 (n + 2) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := n + 2) (by omega)
  have hm₁ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg a₁)
  have hm₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (logb_two_add_two_nonneg n)
  have hc₀ : (a₀ : ℝ) ≤ (c₀ : ℝ) := Nat.cast_le.mpr h₀
  linarith

private lemma logb_linear_mono {a₁ a₀ c₁ c₀ n : ℕ} (h₁ : a₁ ≤ c₁) (h₀ : a₀ ≤ c₀) :
    (a₁ : ℝ) * Real.logb 2 (n + 2) + (a₀ : ℝ) ≤ (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (logb_two_add_two_nonneg n)
  have hc : (a₀ : ℝ) ≤ (c₀ : ℝ) := Nat.cast_le.mpr h₀
  linarith

private lemma primrec_two_pow : Primrec (fun s : ℕ ↦ 2 ^ s) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun s ↦ ?_
  dsimp only [id_eq]
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ]; ring

private lemma encodeFinset_toFinset_of_pairwise {L : List (List Bool)} (hL : L.Pairwise (· < ·)) :
    encodeFinset L.toFinset = encodeSortedList L := by
  have hsort : finsetSortedList L.toFinset = L := by
    rw [finsetSortedList_def]
    exact (List.toFinset_sort (· ≤ ·) (hL.imp ne_of_lt)).mpr (hL.imp le_of_lt)
  rw [encodeFinset_def, hsort]

private lemma exists_level_model_of_finset :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ S : Finset (List Bool), x ∈ S →
        ∃ S₀ : Finset (List Bool),
          x ∈ S₀ ∧ S₀ ⊆ stringsOfLength n ∧
          plainComplexitySet S₀ ≤ plainComplexitySet S + c₁ * Nat.log2 (n + 2) + c₀ ∧
          optDeficiency x S₀ ≤
            optDeficiency x S + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨a₁, a₀, heq⟩ := exists_resource_optDeficiency_upperGraph_equiv
  refine ⟨2 * a₁, 2 * a₀, fun n x hxlen S hxS ↦ ?_⟩
  obtain ⟨m, hm_bb, hm_def⟩ :=
    (heq n x hxlen (plainComplexitySet S) (optDeficiency x S)).1 ⟨S, hxS, le_rfl, le_rfl⟩
  obtain ⟨S₀, hxS₀, hsub, hcomp, hdef⟩ :=
    (heq n x hxlen (plainComplexitySet S + a₁ * Nat.log2 (n + 2) + a₀)
      (optDeficiency x S + (a₁ : ℝ) * Real.logb 2 (n + 2) + (a₀ : ℝ))).2 ⟨m, hm_bb, hm_def⟩
  refine ⟨S₀, hxS₀, hsub, ?_, ?_⟩
  · have hring : a₁ * Nat.log2 (n + 2) + a₁ * Nat.log2 (n + 2) = 2 * a₁ * Nat.log2 (n + 2) := by
      ring
    omega
  · push_cast; linarith

private lemma abs_natCast_sub_le_of_le_add {k k' Δ : ℕ} {r : ℝ}
    (hlo : k ≤ k') (hhi : k' ≤ k + Δ) (hΔ : (Δ : ℝ) ≤ r) :
    |(k : ℝ) - (k' : ℝ)| ≤ r := by
  have hk_le : (k : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr hlo
  have hk_hi : (k' : ℝ) ≤ (k : ℝ) + (Δ : ℝ) := by exact_mod_cast hhi
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk_le)]; linarith

private lemma abs_sub_max_le {y v r : ℝ} (hr : 0 ≤ r) (hv : v ≤ y + r) : |y - max y v| ≤ r := by
  rcases le_total v y with hvy | hyv
  · rw [max_eq_left hvy, sub_self, abs_zero]; exact hr
  · rw [max_eq_right hyv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyv)]; linarith

private lemma mem_upperGraph_shift_of_le {g : ℕ → EReal} {k k' : ℕ} {y v r : ℝ}
    (hr : 0 ≤ r) (hk : |(k : ℝ) - (k' : ℝ)| ≤ r)
    (hg : g k' ≤ (v : EReal)) (hv : v ≤ y + r) :
    ∃ q ∈ upperGraph g, |(k : ℝ) - (q.1 : ℝ)| ≤ r ∧ |y - q.2| ≤ r :=
  ⟨(k', max y v), mem_upperGraph_iff.mpr (hg.trans (EReal.coe_le_coe_iff.mpr (le_max_right y v))),
    hk, abs_sub_max_le hr hv⟩

end Preliminaries

/-! ### 2. Main Theorem of Algorithmic Statistics -/

section MainTheorem

/-- Mutual $O(\log n)$-neighborhood equivalence between `upperGraph (resourceCurve x)` and
`upperGraph (optCurve x)` for every $n$-bit string `x`. -/
theorem exists_resourceCurve_optCurve_equiv :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      let r : ℝ := (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)
      IsWithinNeighborhood r (upperGraph (resourceCurve x)) (upperGraph (optCurve x)) ∧
      IsWithinNeighborhood r (upperGraph (optCurve x)) (upperGraph (resourceCurve x)) := by
  obtain ⟨c₁, c₀, heq⟩ := exists_resource_optDeficiency_upperGraph_equiv
  refine ⟨c₁, c₀, fun n x hxlen ↦ ?_⟩
  let r : ℝ := (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)
  have hr_nn : 0 ≤ r := by have := logb_two_add_two_nonneg n; dsimp only [r]; positivity
  set Δ := c₁ * Nat.log2 (n + 2) + c₀
  have hΔ_le : (Δ : ℝ) ≤ r := cast_log2_linear_le_logb le_rfl le_rfl
  refine ⟨isWithinNeighborhood_iff.mpr ?_, isWithinNeighborhood_iff.mpr ?_⟩
  · rintro ⟨k, y⟩ hp
    obtain ⟨m, hm_bb, hmy⟩ := mem_upperGraph_resourceCurve_iff.mp hp
    obtain ⟨S, hxS, -, hS_comp, hS_def⟩ := (heq n x hxlen k y).2 ⟨m, hm_bb, hmy⟩
    exact mem_upperGraph_shift_of_le hr_nn
      (abs_natCast_sub_le_of_le_add (Nat.le_add_right k Δ) le_rfl hΔ_le)
      (optCurve_le_of_mem hxS (by dsimp only [Δ]; omega)) (by dsimp only [r]; linarith)
  · rintro ⟨k, y⟩ hp
    obtain ⟨S, hxS, hSk, hSy⟩ := mem_upperGraph_optCurve_iff.mp hp
    obtain ⟨m, hm_bb, hmy⟩ := (heq n x hxlen k y).1 ⟨S, hxS, hSk, hSy⟩
    have hbb' : plainComplexityBounded (busyBeaver (k + Δ)) x ≤ (m : ℕ∞) := by
      simpa only [Nat.add_assoc, Δ] using hm_bb
    have hres : resourceCurve x (k + Δ) ≤ (((m : ℝ) - (plainComplexity x : ℝ) : ℝ) : EReal) :=
      mem_upperGraph_iff.mp (mem_upperGraph_resourceCurve_iff.mpr ⟨m, hbb', le_rfl⟩)
    exact mem_upperGraph_shift_of_le hr_nn
      (abs_natCast_sub_le_of_le_add (Nat.le_add_right k Δ) le_rfl hΔ_le)
      hres (by dsimp only [r]; linarith)

/-- Mutual $O(\log n)$-neighborhood equivalence between `upperGraph (optCurve x)` and
`upperGraph (stochCurve x)` for every $n$-bit string `x`. -/
theorem exists_optCurve_stochCurve_equiv :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      let r : ℝ := (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)
      IsWithinNeighborhood r (upperGraph (optCurve x)) (upperGraph (stochCurve x)) ∧
      IsWithinNeighborhood r (upperGraph (stochCurve x)) (upperGraph (optCurve x)) := by
  obtain ⟨a₁, a₀, ha⟩ := randDeficiency_le_optDeficiency_add_log
  obtain ⟨b₁, b₀, hb⟩ := vereshchagin_vitanyi_model_selection_of_le
  let C₁ := a₁ + b₁
  let C₀ := a₀ + b₀
  refine ⟨C₁, C₀, fun n x hxlen ↦ ?_⟩
  let r : ℝ := (C₁ : ℝ) * Real.logb 2 (n + 2) + (C₀ : ℝ)
  have hr_nn : 0 ≤ r := by have := logb_two_add_two_nonneg n; dsimp only [r]; positivity
  refine ⟨isWithinNeighborhood_iff.mpr ?_, isWithinNeighborhood_iff.mpr ?_⟩
  · rintro ⟨k, y⟩ hp
    obtain ⟨S, hxS, hSk, hSy⟩ := mem_upperGraph_optCurve_iff.mp hp
    have hrd := ha n x hxlen S hxS
    have hmono := logb_linear_mono (n := n) (Nat.le_add_right a₁ b₁) (Nat.le_add_right a₀ b₀)
    exact mem_upperGraph_shift_of_le hr_nn (by simpa using hr_nn)
      (stochCurve_le_of_mem hxS hSk) (by dsimp only [r]; linarith)
  · rintro ⟨k, y⟩ hp
    obtain ⟨S, hxS, hSk, hSy⟩ := mem_upperGraph_stochCurve_iff.mp hp
    obtain ⟨S', hxS', -, hS'_comp, hS'_def⟩ := hb n k y x hxlen S hxS hSk hSy
    set Δ := b₁ * Nat.log2 (n + 2) + b₀
    have hΔ_le : (Δ : ℝ) ≤ r :=
      cast_log2_linear_le_logb (Nat.le_add_left b₁ a₁) (Nat.le_add_left b₀ a₀)
    have hmono := logb_linear_mono (n := n) (Nat.le_add_left b₁ a₁) (Nat.le_add_left b₀ a₀)
    exact mem_upperGraph_shift_of_le hr_nn
      (abs_natCast_sub_le_of_le_add (Nat.le_add_right k Δ) le_rfl hΔ_le)
      (optCurve_le_of_mem hxS' (by dsimp only [Δ]; omega)) (by dsimp only [r]; linarith)

/-- **Main Theorem of Algorithmic Statistics**: uniform constants `c₁ c₀ : ℕ` ensure that for every
`n : ℕ` and every $n$-bit string `x`, all six directed $O(\log n)$-neighborhood coverings hold among
the epigraphs of `resourceCurve x`, `optCurve x`, and `stochCurve x`. -/
theorem main_theorem_algorithmic_statistics :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      let r : ℝ := (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)
      IsWithinNeighborhood r (upperGraph (resourceCurve x)) (upperGraph (optCurve x)) ∧
      IsWithinNeighborhood r (upperGraph (optCurve x)) (upperGraph (resourceCurve x)) ∧
      IsWithinNeighborhood r (upperGraph (optCurve x)) (upperGraph (stochCurve x)) ∧
      IsWithinNeighborhood r (upperGraph (stochCurve x)) (upperGraph (optCurve x)) ∧
      IsWithinNeighborhood r (upperGraph (resourceCurve x)) (upperGraph (stochCurve x)) ∧
      IsWithinNeighborhood r (upperGraph (stochCurve x)) (upperGraph (resourceCurve x)) := by
  obtain ⟨a₁, a₀, ha⟩ := exists_resourceCurve_optCurve_equiv
  obtain ⟨b₁, b₀, hb⟩ := exists_optCurve_stochCurve_equiv
  refine ⟨a₁ + b₁, a₀ + b₀, fun n x hxlen ↦ ?_⟩
  let rA : ℝ := (a₁ : ℝ) * Real.logb 2 (n + 2) + (a₀ : ℝ)
  let rB : ℝ := (b₁ : ℝ) * Real.logb 2 (n + 2) + (b₀ : ℝ)
  let r : ℝ := ((a₁ + b₁ : ℕ) : ℝ) * Real.logb 2 (n + 2) + ((a₀ + b₀ : ℕ) : ℝ)
  have hmA : rA ≤ r := logb_linear_mono (Nat.le_add_right a₁ b₁) (Nat.le_add_right a₀ b₀)
  have hmB : rB ≤ r := logb_linear_mono (Nat.le_add_left b₁ a₁) (Nat.le_add_left b₀ a₀)
  have hr_eq : rA + rB = r := by dsimp only [rA, rB, r]; push_cast; ring
  obtain ⟨hRO, hOR⟩ := ha n x hxlen
  obtain ⟨hOS, hSO⟩ := hb n x hxlen
  refine ⟨hRO.mono hmA, hOR.mono hmA, hOS.mono hmB, hSO.mono hmB, ?_, ?_⟩
  · change IsWithinNeighborhood r _ _; rw [← hr_eq]; exact hRO.trans hOS
  · change IsWithinNeighborhood r _ _; rw [← hr_eq, add_comm]; exact hSO.trans hOR

end MainTheorem

/-! ### 5. Formula Refinement and Unrestricted Counterexample on `rawStructureCurve` -/

section RawStructureRefinement

private lemma top_sub_coe_ereal (a : ℝ) : (⊤ : EReal) - (a : EReal) = ⊤ := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_coe]

/-- The literal structure-function curve $k \mapsto k + H_k(x) - C(x)$ (`EReal`-valued), prior to
replacing $k$ by $C(S)$ inside the minimum over finite models $S$ of plain complexity `≤ k`. -/
noncomputable def rawStructureCurve (x : List Bool) (k : ℕ) : EReal :=
  (k : EReal) + structureFn x k - ((plainComplexity x : ℝ) : EReal)

lemma rawStructureCurve_def (x : List Bool) (k : ℕ) :
    rawStructureCurve x k =
      (k : EReal) + structureFn x k - ((plainComplexity x : ℝ) : EReal) := by rfl

/-- At `k = 0`, `rawStructureCurve x 0 = ⊤`. -/
@[simp, grind =]
theorem rawStructureCurve_zero (x : List Bool) : rawStructureCurve x 0 = ⊤ := by
  rw [rawStructureCurve_def, show ((0 : ℕ) : EReal) = ((0 : ℝ) : EReal) by simp,
    structureFn_zero, EReal.coe_add_top, top_sub_coe_ereal]

private lemma rawStructureCurve_le_of_mem {x : List Bool} {S : Finset (List Bool)} {k : ℕ}
    (hx : x ∈ S) (hk : plainComplexitySet S ≤ k) :
    rawStructureCurve x k ≤
      (((k : ℝ) + Real.logb 2 S.card - (plainComplexity x : ℝ) : ℝ) : EReal) := by
  rw [rawStructureCurve_def, show (k : EReal) = ((k : ℝ) : EReal) by rfl, sub_eq_add_neg,
    sub_eq_add_neg, EReal.coe_add, EReal.coe_add, EReal.coe_neg]
  exact add_le_add (add_le_add le_rfl (structureFn_le_of_mem hx hk)) le_rfl

/-- Pointwise dominance `optCurve x k ≤ rawStructureCurve x k` for all `x` and `k`. -/
theorem optCurve_le_rawStructureCurve (x : List Bool) (k : ℕ) :
    optCurve x k ≤ rawStructureCurve x k := by
  by_cases htop : structureFn x k = ⊤
  · rw [rawStructureCurve_def, show (k : EReal) = ((k : ℝ) : EReal) by rfl, htop,
      EReal.coe_add_top, top_sub_coe_ereal]
    exact le_top
  · obtain ⟨S, hxS, hSk, hSeq⟩ := exists_mem_eq_structureFn htop
    have hraw : rawStructureCurve x k =
        (((k : ℝ) + Real.logb 2 S.card - (plainComplexity x : ℝ) : ℝ) : EReal) := by
      rw [rawStructureCurve_def, show (k : EReal) = ((k : ℝ) : EReal) by rfl, hSeq,
        ← EReal.coe_add, ← EReal.coe_sub]
    rw [hraw]
    refine (optCurve_le_of_mem hxS hSk).trans (EReal.coe_le_coe_iff.mpr ?_)
    have hSk_real : (plainComplexitySet S : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hSk
    rw [optDeficiency_def]; linarith

/-- Global one-sided epigraph inclusion
`upperGraph (rawStructureCurve x) ⊆ upperGraph (optCurve x)`. -/
theorem upperGraph_rawStructureCurve_subset (x : List Bool) :
    upperGraph (rawStructureCurve x) ⊆ upperGraph (optCurve x) :=
  upperGraph_antitone (optCurve_le_rawStructureCurve x)

/-- Restriction of `upperGraph f` to model complexities `k ≤ plainComplexity x`. -/
def restrictedUpperGraph (x : List Bool) (f : ℕ → EReal) : Set (ℕ × ℝ) :=
  {p ∈ upperGraph f | p.1 ≤ plainComplexity x}

lemma restrictedUpperGraph_def (x : List Bool) (f : ℕ → EReal) :
    restrictedUpperGraph x f = {p ∈ upperGraph f | p.1 ≤ plainComplexity x} := by rfl

@[simp, grind =]
lemma mem_restrictedUpperGraph_iff {x : List Bool} {f : ℕ → EReal} {p : ℕ × ℝ} :
    p ∈ restrictedUpperGraph x f ↔ p ∈ upperGraph f ∧ p.1 ≤ plainComplexity x := Iff.rfl

private def chunkWidth (len d : ℕ) : ℕ :=
  if len ≤ 2 ^ d then 1 else len / 2 ^ d + 1

private lemma chunkWidth_pos (len d : ℕ) : 0 < chunkWidth len d := by
  dsimp only [chunkWidth]; split_ifs <;> exact Nat.succ_pos _

private lemma primrec_chunkWidth : Primrec₂ chunkWidth := by
  have hcond : PrimrecPred (fun ld : ℕ × ℕ ↦ ld.1 ≤ 2 ^ ld.2) :=
    Primrec.nat_le.comp Primrec.fst (primrec_two_pow.comp Primrec.snd)
  have helse : Primrec (fun ld : ℕ × ℕ ↦ ld.1 / 2 ^ ld.2 + 1) :=
    Primrec.succ.comp (Primrec.nat_div.comp Primrec.fst (primrec_two_pow.comp Primrec.snd))
  exact (Primrec.ite hcond (Primrec.const 1) helse).to₂

private def unpackChunkProg (u : List Bool) : (ℕ × ℕ) × List Bool :=
  let wr := (unpairStrings u).getD ([], [])
  let d := ofBits wr.1
  ((d, ofBits (wr.2.take d)), wr.2.drop d)

private lemma primrec_unpackChunkProg : Primrec unpackChunkProg := by
  have hwr : Primrec (fun u : List Bool ↦ (unpairStrings u).getD ([], [])) :=
    Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], []))
  have hd : Primrec (fun u : List Bool ↦ ofBits ((unpairStrings u).getD ([], [])).1) :=
    primrec_ofBits.comp (Primrec.fst.comp hwr)
  have hrest := Primrec.snd.comp hwr
  exact (hd.pair (primrec_ofBits.comp (Primrec.list_take.comp hd hrest))).pair
    (Primrec.list_drop.comp hd hrest)

private def sliceSortedCode (dq : ℕ × ℕ) (v : List Bool) : List Bool :=
  let L := (decodeSortedList v).getD []
  let W := chunkWidth L.length dq.1
  encodeSortedList ((L.drop (dq.2 * W)).take W)

private lemma primrec_sliceSortedCode : Primrec₂ sliceSortedCode := by
  have hL : Primrec (fun a : (ℕ × ℕ) × List Bool ↦ (decodeSortedList a.2).getD []) :=
    Primrec.option_getD.comp (primrec_decodeSortedList.comp Primrec.snd)
      (Primrec.const ([] : List (List Bool)))
  have hd : Primrec (fun a : (ℕ × ℕ) × List Bool ↦ a.1.1) := Primrec.fst.comp Primrec.fst
  have hq : Primrec (fun a : (ℕ × ℕ) × List Bool ↦ a.1.2) := Primrec.snd.comp Primrec.fst
  have hW := primrec_chunkWidth.comp (Primrec.list_length.comp hL) hd
  exact (primrec_encodeSortedList.comp
    (Primrec.list_take.comp hW (Primrec.list_drop.comp (Primrec.nat_mul.comp hq hW) hL))).to₂

private def chunkSetMachine (u _ : List Bool) : Part (List Bool) :=
  (univPlainMachine (unpackChunkProg u).2 []).map (sliceSortedCode (unpackChunkProg u).1)

private lemma isPlainMachine_chunkSetMachine : IsPlainMachine chunkSetMachine := by
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hev : Partrec (fun uy : List Bool × List Bool ↦
      univPlainMachine (unpackChunkProg uy.1).2 []) :=
    Partrec₂.comp hU ((Primrec.snd.comp (primrec_unpackChunkProg.comp Primrec.fst)).to_comp)
      (Computable.const [])
  have hmap : Primrec (fun c : (List Bool × List Bool) × List Bool ↦
      sliceSortedCode (unpackChunkProg c.1.1).1 c.2) :=
    primrec_sliceSortedCode.comp
      (Primrec.fst.comp (primrec_unpackChunkProg.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd
  exact isPlainMachine_iff.mpr (Partrec.map hev hmap.to_comp.to₂)

private lemma exists_chunk_finset :
    ∃ c : ℕ, ∀ (c_d n : ℕ) (S₀ : Finset (List Bool)) (x : List Bool) (d : ℕ),
      x ∈ S₀ → d ≤ n + c_d →
        ∃ B : Finset (List Bool),
          x ∈ B ∧ B ⊆ S₀ ∧
          plainComplexitySet B ≤
            plainComplexitySet S₀ + d + 2 * Nat.log2 (n + 2) + (2 * c_d + c) ∧
          B.card ≤ chunkWidth S₀.card d := by
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_isPlainMachine isPlainMachine_chunkSetMachine
  refine ⟨cM + 5, fun c_d n S₀ x d hxS₀ hd_le ↦ ?_⟩
  set L₀ := finsetSortedList S₀
  set idx := L₀.idxOf x
  have hidx_len : idx < L₀.length := List.idxOf_lt_length_of_mem (mem_finsetSortedList.mpr hxS₀)
  set W := chunkWidth L₀.length d
  set q := idx / W
  have hq_pow : q < 2 ^ d := by
    dsimp only [q, W, chunkWidth]
    split_ifs with hle
    · simpa using hidx_len.trans_le hle
    · refine Nat.div_lt_of_lt_mul ?_
      have hdiv := Nat.div_add_mod L₀.length (2 ^ d)
      have hmod := Nat.mod_lt L₀.length (Nat.two_pow_pos d)
      nlinarith
  set B_list := (L₀.drop (q * W)).take W
  have hsublist : B_list.Sublist L₀ := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have hpair : B_list.Pairwise (· < ·) := (pairwise_lt_finsetSortedList S₀).sublist hsublist
  set B := B_list.toFinset
  have hxB : x ∈ B := by
    have hdiv_mod : q * W + idx % W = idx := by
      have h := Nat.div_add_mod idx W; rw [Nat.mul_comm] at h; exact h
    have hmod_lt : idx % W < W := Nat.mod_lt idx (chunkWidth_pos L₀.length d)
    have hget_L₀ : L₀[idx]? = some x :=
      (List.getElem?_eq_getElem hidx_len).trans (congr_arg some (List.getElem_idxOf hidx_len))
    have hget_B : B_list[idx % W]? = some x := by
      dsimp only [B_list]
      rw [List.getElem?_take_of_lt hmod_lt, List.getElem?_drop, hdiv_mod, hget_L₀]
    exact List.mem_toFinset.mpr (List.mem_of_getElem? hget_B)
  have hB_sub : B ⊆ S₀ := fun z hz ↦
    mem_finsetSortedList.mp (hsublist.subset (List.mem_toFinset.mp hz))
  have hB_card : B.card ≤ chunkWidth S₀.card d := by
    rw [← length_finsetSortedList S₀]
    exact (List.toFinset_card_le B_list).trans (List.length_take_le W _)
  set r₀ := minPlainProg (encodeFinset S₀) []
  set p := pairStrings d.bits (padBits d q ++ r₀)
  have hunp : unpackChunkProg p = ((d, q), r₀) := by
    have hplen : (padBits d q).length = d := length_padBits d q
    simp only [unpackChunkProg, p, unpairStrings_pairStrings, Option.getD_some, ofBits_bits,
      List.take_left' hplen, List.drop_left' hplen, ofBits_padBits_of_lt hq_pow]
  have hmem : encodeFinset B ∈ chunkSetMachine p [] := by
    simp only [chunkSetMachine, hunp, Part.mem_map_iff]
    refine ⟨encodeFinset S₀, mem_univPlainMachine_minPlainProg _ [], ?_⟩
    simp only [sliceSortedCode]
    rw [encodeFinset_def S₀, decodeSortedList_encodeSortedList (pairwise_lt_finsetSortedList S₀),
      Option.getD_some]
    exact (encodeFinset_toFinset_of_pairwise hpair).symm
  have hle := hcM p (encodeFinset B) hmem
  rw [← plainComplexitySet_def] at hle
  simp only [p, length_pairStrings, List.length_append, length_padBits, r₀, length_minPlainProg,
    plainComplexityCond_nil, ← plainComplexitySet_def] at hle
  have hbits := length_bits_le_log2_add_one d
  have hlog_d := log2_le_of_le_linear (A := 1) (B := c_d) (by omega : d ≤ 1 * n + c_d)
  exact ⟨B, hxB, hB_sub, by omega, hB_card⟩

/-- Agreement on the restricted domain $k \le C(x)$: `restrictedUpperGraph x (optCurve x)` is
covered by the $O(\log n)$-neighborhood of `upperGraph (rawStructureCurve x)`, and
`restrictedUpperGraph x (rawStructureCurve x)` is contained in
`restrictedUpperGraph x (optCurve x)`. -/
theorem exists_restrictedUpperGraph_optCurve_rawStructureCurve_equiv :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      let r : ℝ := (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)
      IsWithinNeighborhood r (restrictedUpperGraph x (optCurve x))
        (upperGraph (rawStructureCurve x)) ∧
      IsWithinNeighborhood r (restrictedUpperGraph x (rawStructureCurve x))
        (restrictedUpperGraph x (optCurve x)) := by
  obtain ⟨l₁, l₀, hlvl⟩ := exists_level_model_of_finset
  obtain ⟨c_len, hc_len⟩ := plainComplexity_le_length
  obtain ⟨c_chk, hc_chk⟩ := exists_chunk_finset
  obtain ⟨e₁, e₀, he_neg⟩ := exists_neg_le_optDeficiency
  let C_blk := 2 * c_len + c_chk
  let C₁ := e₁ + l₁ + 2
  let C₀ := e₀ + l₀ + C_blk + 1
  refine ⟨C₁, C₀, fun n x hxlen ↦ ?_⟩
  let r : ℝ := (C₁ : ℝ) * Real.logb 2 (n + 2) + (C₀ : ℝ)
  have hr_nn : 0 ≤ r := by have := logb_two_add_two_nonneg n; dsimp only [r]; positivity
  refine ⟨isWithinNeighborhood_iff.mpr ?_, IsWithinNeighborhood.of_subset hr_nn fun p hp ↦
    ⟨upperGraph_rawStructureCurve_subset x hp.1, hp.2⟩⟩
  rintro ⟨k, y⟩ hmem
  obtain ⟨hp, hk_cx⟩ := mem_restrictedUpperGraph_iff.mp hmem
  obtain ⟨S, hxS, hSk, hSy⟩ := mem_upperGraph_optCurve_iff.mp hp
  obtain ⟨S₀, hxS₀, hS₀_sub, hS₀_comp, hS₀_def⟩ := hlvl n x hxlen S hxS
  have hneg := he_neg n S₀ x hxS₀ hS₀_sub
  by_cases hk_le_S₀ : k ≤ plainComplexitySet S₀
  · set k' := plainComplexitySet S₀
    have hk_hi : k' ≤ k + (l₁ * Nat.log2 (n + 2) + l₀) := by dsimp only [k']; omega
    have hΔ_le : ((l₁ * Nat.log2 (n + 2) + l₀ : ℕ) : ℝ) ≤ r :=
      cast_log2_linear_le_logb (by dsimp only [C₁]; omega) (by dsimp only [C₀]; omega)
    have hraw : rawStructureCurve x k' ≤ ((optDeficiency x S₀ : ℝ) : EReal) := by
      simpa only [optDeficiency_def, k'] using rawStructureCurve_le_of_mem hxS₀ le_rfl
    have hmono := logb_linear_mono (a₁ := l₁) (a₀ := l₀) (c₁ := C₁) (c₀ := C₀) (n := n)
      (by dsimp only [C₁]; omega) (by dsimp only [C₀]; omega)
    exact mem_upperGraph_shift_of_le hr_nn
      (abs_natCast_sub_le_of_le_add hk_le_S₀ hk_hi hΔ_le) hraw (by dsimp only [r]; linarith)
  · set d := k - plainComplexitySet S₀
    have hd_add : plainComplexitySet S₀ + d = k := by omega
    have hd_le : d ≤ n + c_len := by have := hc_len x; omega
    obtain ⟨B, hxB, -, hB_comp, hB_card⟩ := hc_chk c_len n S₀ x d hxS₀ hd_le
    rw [hd_add] at hB_comp
    set k' := max k (plainComplexitySet B)
    have hk_hi : k' ≤ k + (2 * Nat.log2 (n + 2) + C_blk) := by dsimp only [k', C_blk]; omega
    have hΔ_le : ((2 * Nat.log2 (n + 2) + C_blk : ℕ) : ℝ) ≤ r :=
      cast_log2_linear_le_logb (by dsimp only [C₁]; omega) (by dsimp only [C₀]; omega)
    set v : ℝ := (k' : ℝ) + Real.logb 2 B.card - (plainComplexity x : ℝ)
    have hraw : rawStructureCurve x k' ≤ (v : EReal) :=
      rawStructureCurve_le_of_mem hxB (le_max_right k (plainComplexitySet B))
    have hchk_real := cast_log2_linear_le_logb (a₁ := 2) (a₀ := C_blk) (c₁ := 2) (c₀ := C_blk)
      (n := n) le_rfl le_rfl
    have hk'_real : (k' : ℝ) ≤ (k : ℝ) + 2 * Real.logb 2 (n + 2) + (C_blk : ℝ) := by
      have hc : (k' : ℝ) ≤ (k : ℝ) + ((2 * Nat.log2 (n + 2) + C_blk : ℕ) : ℝ) := by
        exact_mod_cast hk_hi
      push_cast at hc hchk_real; linarith
    have hv_ub : v ≤ y + r := by
      by_cases hcard_le : S₀.card ≤ 2 ^ d
      · have hB_one : B.card = 1 := by
          have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨x, hxB⟩
          have hcw : chunkWidth S₀.card d = 1 := by simp [chunkWidth, hcard_le]
          omega
        have hk_cx_real : (k : ℝ) ≤ (plainComplexity x : ℝ) := Nat.cast_le.mpr hk_cx
        have hmono := logb_linear_mono (a₁ := e₁ + l₁ + 2) (a₀ := e₀ + l₀ + C_blk)
          (c₁ := C₁) (c₀ := C₀) (n := n) (by dsimp only [C₁]; omega) (by dsimp only [C₀]; omega)
        dsimp only [v, r]
        rw [hB_one, Nat.cast_one, Real.logb_one]
        push_cast at hmono; linarith
      · have hcw : chunkWidth S₀.card d = S₀.card / 2 ^ d + 1 := by simp [chunkWidth, hcard_le]
        have hmul_card : B.card * 2 ^ d ≤ 2 * S₀.card := by
          rw [hcw] at hB_card
          have h1 := Nat.mul_le_mul_right (2 ^ d) hB_card
          rw [Nat.add_mul, Nat.one_mul] at h1
          have h2 : S₀.card / 2 ^ d * 2 ^ d ≤ S₀.card := Nat.div_mul_le_self _ _
          have hgt : 2 ^ d < S₀.card := Nat.lt_of_not_ge hcard_le
          omega
        have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hxB⟩)
        have hS₀_pos : (0 : ℝ) < S₀.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hxS₀⟩)
        have hcast_mul : (B.card : ℝ) * (2 : ℝ) ^ d ≤ 2 * (S₀.card : ℝ) := by
          exact_mod_cast hmul_card
        have hlog_mul := Real.logb_le_logb_of_le one_lt_two (by positivity) hcast_mul
        rw [Real.logb_mul hB_pos.ne' (by positivity), Real.logb_pow,
          Real.logb_self_eq_one one_lt_two, mul_one,
          Real.logb_mul two_ne_zero hS₀_pos.ne', Real.logb_self_eq_one one_lt_two] at hlog_mul
        have hd_real : (plainComplexitySet S₀ : ℝ) + (d : ℝ) = (k : ℝ) := by exact_mod_cast hd_add
        have hmono := logb_linear_mono (a₁ := l₁ + 2) (a₀ := l₀ + C_blk + 1)
          (c₁ := C₁) (c₀ := C₀) (n := n) (by dsimp only [C₁]; omega) (by dsimp only [C₀]; omega)
        rw [optDeficiency_def] at hS₀_def
        dsimp only [v, r]; push_cast at hmono; linarith
    exact mem_upperGraph_shift_of_le hr_nn
      (abs_natCast_sub_le_of_le_add (le_max_left _ _) hk_hi hΔ_le) hraw hv_ub

private lemma sub_plainComplexity_le_of_mem_upperGraph_rawStructureCurve
    {x : List Bool} {q : ℕ × ℝ} (hq : q ∈ upperGraph (rawStructureCurve x)) :
    (q.1 : ℝ) - (plainComplexity x : ℝ) ≤ q.2 := by
  rw [mem_upperGraph_iff, rawStructureCurve_def] at hq
  have hfin : structureFn x q.1 ≠ ⊤ := fun htop ↦ by
    rw [show (q.1 : EReal) = ((q.1 : ℝ) : EReal) by rfl, htop, EReal.coe_add_top,
      top_sub_coe_ereal] at hq
    exact EReal.coe_ne_top q.2 (top_le_iff.mp hq)
  obtain ⟨S, hxS, -, hSeq⟩ := exists_mem_eq_structureFn hfin
  rw [show (q.1 : EReal) = ((q.1 : ℝ) : EReal) by rfl, hSeq, ← EReal.coe_add, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hq
  have hlog_nn : 0 ≤ Real.logb 2 S.card :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast Finset.card_pos.mpr ⟨x, hxS⟩)
  linarith

/-- Quantitative linear gap on $0^n$ (`natAsString n`) at $k = n > C(0^n)$: `(n, 0)` belongs to
both `upperGraph (resourceCurve (natAsString n))` and `upperGraph (stochCurve (natAsString n))`,
whereas every point `q ∈ upperGraph (rawStructureCurve (natAsString n))` lies at $\ell_\infty$
distance at least `(n - ⌊log₂ n⌋ - c) / 2` from `(n, 0)`. -/
theorem exists_natAsString_rawStructureCurve_linear_gap :
    ∃ c : ℕ, ∀ n : ℕ, plainComplexityNat n + c ≤ n →
      (n, (0 : ℝ)) ∈ upperGraph (resourceCurve (natAsString n)) ∧
      (n, (0 : ℝ)) ∈ upperGraph (stochCurve (natAsString n)) ∧
      ∀ q ∈ upperGraph (rawStructureCurve (natAsString n)),
        ((n : ℝ) - (Nat.log2 n : ℝ) - (c : ℝ)) / 2 ≤
          max |(n : ℝ) - (q.1 : ℝ)| |(0 : ℝ) - q.2| := by
  obtain ⟨c_res, hc_res⟩ := exists_resourceCurve_eq_zero
  obtain ⟨c_log, hc_log⟩ := plainComplexityNat_le_log2
  let c := c_res + singletonModelOverhead + c_log
  refine ⟨c, fun n hn ↦ ⟨?_, ?_, ?_⟩⟩
  · have hk : plainComplexity (natAsString n) + c_res ≤ n := by
      rw [← plainComplexityNat_def]; dsimp only [c] at hn; omega
    rw [mem_upperGraph_iff, hc_res (natAsString n) n hk, EReal.coe_zero]
  · have hsing : plainComplexitySet {natAsString n} ≤ n := by
      have h1 := plainComplexitySet_singleton_le (natAsString n)
      rw [← plainComplexityNat_def] at h1; dsimp only [c] at hn; omega
    exact mem_upperGraph_stochCurve_iff.mpr
      ⟨{natAsString n}, Finset.mem_singleton_self _, hsing,
        (isDeltaRandom_singleton_zero _).randDeficiency_le⟩
  · intro q hq
    have hq_lb := sub_plainComplexity_le_of_mem_upperGraph_rawStructureCurve hq
    rw [← plainComplexityNat_def] at hq_lb
    have hcn : (plainComplexityNat n : ℝ) ≤ (Nat.log2 n : ℝ) + (c : ℝ) := by
      have h1 := hc_log n
      exact_mod_cast (by dsimp only [c]; omega : plainComplexityNat n ≤ Nat.log2 n + c)
    have h1 : (n : ℝ) - (q.1 : ℝ) ≤ |(n : ℝ) - (q.1 : ℝ)| := le_abs_self _
    have h2 : q.2 ≤ |(0 : ℝ) - q.2| := by simpa [zero_sub, abs_neg] using le_abs_self q.2
    have hm1 := le_max_left |(n : ℝ) - (q.1 : ℝ)| |(0 : ℝ) - q.2|
    have hm2 := le_max_right |(n : ℝ) - (q.1 : ℝ)| |(0 : ℝ) - q.2|
    linarith

private lemma exists_dyadic_witness_gt_log_bound (c c₁ c₀ : ℕ) :
    ∃ n : ℕ, plainComplexityNat n + c ≤ n ∧
      (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) <
        ((n : ℝ) - (Nat.log2 n : ℝ) - (c : ℝ)) / 2 := by
  obtain ⟨c_log, hc_log⟩ := plainComplexityNat_le_log2
  let M := 2 * c₁ + 2 * c₀ + 2 * c + 2 * c_log + 4
  let K := 3 * M
  have hcomp_cube : K + c_log + c ≤ (M + 1) * (M + 1) * (M + 1) := by
    dsimp only [K, M]; nlinarith
  have hstrict_cube : 2 * c₁ * (K + 1) + 2 * c₀ + K + c < (M + 1) * (M + 1) * (M + 1) := by
    dsimp only [K, M]; nlinarith
  generalize hn_def : 2 ^ K = n
  have hpowM : M + 1 ≤ 2 ^ M := Nat.lt_two_pow_self
  have hpowK : (M + 1) * (M + 1) * (M + 1) ≤ n := by
    rw [← hn_def, show K = M + M + M by dsimp only [K]; omega, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hpowM hpowM) hpowM
  have hlog2_n : Nat.log2 n = K := by
    rw [← hn_def, Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
  have hK_pos : 1 ≤ K := by dsimp only [K, M]; omega
  have hn_comp : plainComplexityNat n + c ≤ n := by
    have hc := hc_log n; rw [hlog2_n] at hc; omega
  refine ⟨n, hn_comp, ?_⟩
  have hn2_le : ((n : ℝ) + 2) ≤ (2 : ℝ) ^ (K + 1) := by
    have h2 : 2 ≤ 2 ^ K :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hK_pos)
    have hnat : n + 2 ≤ 2 ^ (K + 1) := by rw [← hn_def, Nat.pow_succ]; omega
    exact_mod_cast hnat
  have hlogb_le : Real.logb 2 ((n : ℝ) + 2) ≤ (K : ℝ) + 1 := by
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hn2_le
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add,
      Nat.cast_one] at hlog
  have hmul_c1 := mul_le_mul_of_nonneg_left hlogb_le (Nat.cast_nonneg c₁)
  have hreal_strict : 2 * (c₁ : ℝ) * ((K : ℝ) + 1) + 2 * (c₀ : ℝ) + (K : ℝ) + (c : ℝ) <
      (n : ℝ) := by exact_mod_cast (hstrict_cube.trans_le hpowK)
  rw [hlog2_n]; linarith

/-- Refutation of global $O(\log n)$-neighborhood covering of `upperGraph (stochCurve x)` by
`upperGraph (rawStructureCurve x)` when `k` is not restricted to `k ≤ plainComplexity x`. -/
theorem not_global_stochCurve_rawStructureCurve_equiv :
    ¬ ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      IsWithinNeighborhood ((c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ))
        (upperGraph (stochCurve x)) (upperGraph (rawStructureCurve x)) := by
  rintro ⟨c₁, c₀, hcov⟩
  obtain ⟨c, hgap⟩ := exists_natAsString_rawStructureCurve_linear_gap
  obtain ⟨n, hn_comp, hgt⟩ := exists_dyadic_witness_gt_log_bound c c₁ c₀
  obtain ⟨-, hmem_stoch, hdist⟩ := hgap n hn_comp
  obtain ⟨q, hq_mem, hq₁, hq₂⟩ :=
    isWithinNeighborhood_iff.mp (hcov n (natAsString n) (length_natAsString n)) (n, 0) hmem_stoch
  linarith [hdist q hq_mem, max_le hq₁ hq₂]

/-- Refutation of global $O(\log n)$-neighborhood covering of `upperGraph (resourceCurve x)` by
`upperGraph (rawStructureCurve x)` when `k` is not restricted to `k ≤ plainComplexity x`. -/
theorem not_global_resourceCurve_rawStructureCurve_equiv :
    ¬ ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      IsWithinNeighborhood ((c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ))
        (upperGraph (resourceCurve x)) (upperGraph (rawStructureCurve x)) := by
  rintro ⟨c₁, c₀, hcov⟩
  obtain ⟨c, hgap⟩ := exists_natAsString_rawStructureCurve_linear_gap
  obtain ⟨n, hn_comp, hgt⟩ := exists_dyadic_witness_gt_log_bound c c₁ c₀
  obtain ⟨hmem_res, -, hdist⟩ := hgap n hn_comp
  obtain ⟨q, hq_mem, hq₁, hq₂⟩ :=
    isWithinNeighborhood_iff.mp (hcov n (natAsString n) (length_natAsString n)) (n, 0) hmem_res
  linarith [hdist q hq_mem, max_le hq₁ hq₂]

/-- Refutation of global $O(\log n)$-neighborhood covering of `upperGraph (optCurve x)` by
`upperGraph (rawStructureCurve x)` on unrestricted `k : ℕ`. -/
theorem not_global_optCurve_rawStructureCurve_equiv :
    ¬ ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      IsWithinNeighborhood ((c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ))
        (upperGraph (optCurve x)) (upperGraph (rawStructureCurve x)) := by
  rintro ⟨c₁, c₀, hcov⟩
  obtain ⟨m₁, m₀, hmain⟩ := main_theorem_algorithmic_statistics
  refine not_global_stochCurve_rawStructureCurve_equiv ⟨m₁ + c₁, m₀ + c₀, fun n x hxlen ↦ ?_⟩
  have heq : ((m₁ : ℝ) * Real.logb 2 (n + 2) + (m₀ : ℝ)) +
      ((c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)) =
      ((m₁ + c₁ : ℕ) : ℝ) * Real.logb 2 (n + 2) + ((m₀ + c₀ : ℕ) : ℝ) := by push_cast; ring
  exact heq ▸ (hmain n x hxlen).2.2.2.1.trans (hcov n x hxlen)

end RawStructureRefinement

/-! ### 6. Non-Degenerate Intended-Domain Curve Witnesses -/

section NondegenerateCurveWitness

/-- Non-degenerate intended-domain curve witness: uniform constants `c₁ c₀ : ℕ` ensure that for
every length `n : ℕ` with `c₁ * Nat.log2 (n + 2) + c₀ ≤ n`, there exists an $n$-bit string
`x ∈ stringsOfLength n` whose three Kolmogorov curves (`resourceCurve`, `optCurve`, `stochCurve`)
simultaneously exceed `n / 5` at $k = n / 5$ and simultaneously drop to $O(1)$ by $k = n / 2$. -/
theorem exists_nondegenerate_bimodal_curve_word :
    ∃ c₁ c₀ : ℕ, ∀ n : ℕ,
      c₁ * Nat.log2 (n + 2) + c₀ ≤ n →
        ∃ x ∈ stringsOfLength n,
          ((n / 5 : ℕ) : EReal) ≤ resourceCurve x (n / 5) ∧
          ((n / 5 : ℕ) : EReal) ≤ optCurve x (n / 5) ∧
          ((n / 5 : ℕ) : EReal) ≤ stochCurve x (n / 5) ∧
          resourceCurve x (n / 2) = 0 ∧
          optCurve x (n / 2) ≤ ((singletonModelOverhead : ℕ) : EReal) ∧
          stochCurve x (n / 2) ≤ 0 := by
  obtain ⟨s₁, s₀, hshen⟩ := exists_nonStochastic_word
  obtain ⟨c_lvl, hc_lvl⟩ := plainComplexitySet_stringsOfLength_le
  obtain ⟨c_res, hc_res⟩ := exists_resourceCurve_eq_zero
  obtain ⟨m₁, m₀, hm_rd⟩ := randDeficiency_le_optDeficiency_add_log
  obtain ⟨r₁, r₀, hr_bb⟩ := exists_finset_optDeficiency_of_plainComplexityBounded_busyBeaver
  let C_oh := singletonModelOverhead + c_res
  let c₁ := 10 * (2 * r₁ + s₁ + m₁ + 2)
  let c₀ := 10 * (2 * r₀ + C_oh + s₀ + c_lvl + m₀ + m₁ + r₁ + 5)
  refine ⟨c₁, c₀, fun n hn ↦ ?_⟩
  let α := n / 5 + r₁ * Nat.log2 (n + 2) + r₀
  let β := n - n / 2 + C_oh
  have ha_le : 5 * (n / 5) ≤ n := Nat.mul_div_le n 5
  have ha_ge : n ≤ 5 * (n / 5) + 4 := by omega
  have hb_le : 2 * (n - n / 2) ≤ n + 1 := by omega
  have hb_ge : n ≤ 2 * (n - n / 2) := by omega
  have hshen_hyp : 2 * α + β + s₁ * Nat.log2 (n + 2) + s₀ ≤ n := by
    dsimp only [α, β, c₁, c₀] at hn ⊢; nlinarith
  obtain ⟨x, hx_mem, hnot_uncond, hnot_stoch⟩ := hshen α β n hshen_hyp
  have hxlen : x.length = n := mem_stringsOfLength.mp hx_mem
  have hlog_cast : Real.logb 2 ((n : ℝ) + 2) < (Nat.log2 (n + 2) : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using logb_two_lt_nat_log2_add_one (m := n + 2) (by omega)
  have hcx_small : plainComplexity x + C_oh ≤ n / 2 := by
    have hlvl_α : plainComplexitySet (stringsOfLength n) ≤ α := by
      have h1 := hc_lvl n
      have h2 := log2_mono (Nat.le_add_right n 2)
      dsimp only [α, c₁, c₀] at hn ⊢; nlinarith
    have hnot_card : ¬ (Real.logb 2 (stringsOfLength n).card - (β : ℝ) ≤ (plainComplexity x : ℝ)) :=
      fun hle ↦ hnot_uncond (isUncondStochastic_iff.mpr ⟨stringsOfLength n, hx_mem, hlvl_α, hle⟩)
    rw [not_le, card_stringsOfLength, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at hnot_card
    have hβ_cast : (β : ℝ) = (n : ℝ) - ((n / 2 : ℕ) : ℝ) + (C_oh : ℝ) := by
      dsimp only [β]; rw [Nat.cast_add, Nat.cast_sub (Nat.div_le_self n 2)]
    have hlt_real : ((plainComplexity x + C_oh : ℕ) : ℝ) < ((n / 2 : ℕ) : ℝ) := by
      push_cast; linarith
    exact (Nat.cast_lt.mp hlt_real).le
  have hrd_gt_β : ∀ {S : Finset (List Bool)}, x ∈ S → plainComplexitySet S ≤ α →
      (β : ℝ) < randDeficiency x S := fun {S} hxS hSα ↦ by
    by_contra hle
    exact hnot_stoch (isStochastic_iff.mpr ⟨S, hxS, hSα, le_of_not_gt hle⟩)
  have hopt_ge_α : ∀ {S : Finset (List Bool)}, x ∈ S → plainComplexitySet S ≤ α →
      ((n / 5 : ℕ) : ℝ) + (r₁ : ℝ) * Real.logb 2 (n + 2) + (r₀ : ℝ) ≤ optDeficiency x S := by
    intro S hxS hSα
    have hrd := hrd_gt_β hxS hSα
    have hm := hm_rd n x hxlen S hxS
    have hm_mul := mul_le_mul_of_nonneg_left hlog_cast.le (Nat.cast_nonneg m₁)
    have hr_mul := mul_le_mul_of_nonneg_left hlog_cast.le (Nat.cast_nonneg r₁)
    have hnat_gap : (n / 5) + (m₁ + r₁) * Nat.log2 (n + 2) + (m₁ + m₀ + r₁ + r₀) ≤ β := by
      dsimp only [β, c₁, c₀] at hn ⊢; nlinarith
    have hreal_gap : ((n / 5 : ℕ) : ℝ) + ((m₁ : ℝ) + (r₁ : ℝ)) * (Nat.log2 (n + 2) : ℝ) +
        ((m₁ : ℝ) + (m₀ : ℝ) + (r₁ : ℝ) + (r₀ : ℝ)) ≤ (β : ℝ) := by exact_mod_cast hnat_gap
    linarith
  have hlog_nn := logb_two_add_two_nonneg n
  have hn5_le_α : n / 5 ≤ α := by dsimp only [α]; omega
  have hsing : plainComplexitySet {x} ≤ n / 2 := by
    have h1 := plainComplexitySet_singleton_le x; dsimp only [C_oh] at hcx_small; omega
  refine ⟨x, hx_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [resourceCurve_def]
    cases hbb : plainComplexityBounded (busyBeaver (n / 5)) x with
    | top => exact le_top
    | coe m =>
      obtain ⟨S, hxS, -, hSα, hS_def⟩ := hr_bb n x hxlen (n / 5) m hbb.le
      have hlb := hopt_ge_α hxS hSα
      rw [show ((n / 5 : ℕ) : EReal) = (((n / 5 : ℕ) : ℝ) : EReal) by rfl, EReal.coe_le_coe_iff]
      linarith
  · refine le_trans ?_ (antitone_optCurve x hn5_le_α)
    rw [optCurve_def]
    refine le_iInf fun ⟨S, hxS, hSα⟩ ↦ ?_
    rw [show ((n / 5 : ℕ) : EReal) = (((n / 5 : ℕ) : ℝ) : EReal) by rfl, EReal.coe_le_coe_iff]
    have hlb := hopt_ge_α hxS hSα
    have hr_nn : 0 ≤ (r₁ : ℝ) * Real.logb 2 (n + 2) + (r₀ : ℝ) := by positivity
    linarith
  · refine le_trans ?_ (antitone_stochCurve x hn5_le_α)
    rw [stochCurve_def]
    refine le_iInf fun ⟨S, hxS, hSα⟩ ↦ ?_
    rw [show ((n / 5 : ℕ) : EReal) = (((n / 5 : ℕ) : ℝ) : EReal) by rfl, EReal.coe_le_coe_iff]
    have hrd := hrd_gt_β hxS hSα
    have hn5_β : ((n / 5 : ℕ) : ℝ) ≤ (β : ℝ) := by
      exact_mod_cast (show n / 5 ≤ β by dsimp only [β]; omega)
    linarith
  · exact hc_res x (n / 2) (by dsimp only [C_oh] at hcx_small; omega)
  · refine (optCurve_le_of_mem (Finset.mem_singleton_self x) hsing).trans ?_
    rw [show ((singletonModelOverhead : ℕ) : EReal) =
      (((singletonModelOverhead : ℕ) : ℝ) : EReal) by rfl, EReal.coe_le_coe_iff,
      optDeficiency_def, Finset.card_singleton, Nat.cast_one, Real.logb_one, add_zero]
    have h1 : (plainComplexitySet {x} : ℝ) ≤
        (plainComplexity x : ℝ) + (singletonModelOverhead : ℝ) := by
      exact_mod_cast plainComplexitySet_singleton_le x
    linarith
  · exact (stochCurve_le_of_mem (Finset.mem_singleton_self x) hsing).trans
      (EReal.coe_nonpos.mpr (isDeltaRandom_singleton_zero x).randDeficiency_le)

end NondegenerateCurveWitness

end Papers.arxiv_2303_13185

end
