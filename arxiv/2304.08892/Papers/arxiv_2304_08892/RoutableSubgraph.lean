module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, D Ellis Hershkowitz,
   Zihan Tan, "Parallel Greedy Spanners", arXiv:2304.08892, https://arxiv.org/abs/2304.08892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08892.Defs
public import Papers.arxiv_2304_08892.FlowRouting
public import Papers.arxiv_2304_08892.ExpanderDecomp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit-Slack Expander Decomposition and High-Degree Routable Subgraphs (`arXiv:2304.08892`)

This module derives:
1. `exists_linked_expander_decomposition_unit_const`: the repaired pure `ℓ`-linked expander
   decomposition with unit-coefficient cut slack `h * s * n ^ (85000 / s) * log n`.
2. `exists_highMinDeg_routable_subgraph`: Lemma 1 (`\label{lem: linked ED}`, `main.tex:297-304`),
   proved unconditionally as stated via the repaired decomposition at `ℓ = 2` and Theorem 2
   (`FlowRouting.lean`).

## Main results

* `Papers.«arxiv-2304.08892».expanderDecompConst`: universal constant `40000` for `lem: linked ED`.
* `Papers.«arxiv-2304.08892».exists_linked_expander_decomposition_unit_const`: repaired pure
  `ℓ`-linked expander decomposition with unit-coefficient cut slack
  `h * s * n ^ (85000 / s) * log n`.
* `Papers.«arxiv-2304.08892».exists_highMinDeg_routable_subgraph`: Lemma 1
  (`\label{lem: linked ED}`, `main.tex:297-304`) with exact paper formulas for `φ`, `δ`, `δ'`.
-/

public section

open scoped ENNReal Finset SimpleGraph

namespace Papers.arxiv_2304_08892

variable {V : Type*}

/-- Universal constant `Θ` for Lemma 1 (`\label{lem: linked ED}`, `main.tex:298`). -/
def expanderDecompConst : ℝ := 40000

/-- Positive lower bound on `expanderDecompConst`. -/
lemma expanderDecompConst_pos : 0 < expanderDecompConst := by
  unfold expanderDecompConst; norm_num

/-- Value of `expanderDecompConst`. -/
lemma expanderDecompConst_eq : expanderDecompConst = 40000 := by
  unfold expanderDecompConst; rfl

/-- Monotonicity of length-constrained expansion in length slack `s`: for edge lengths `≥ 1` and
`160 * s₀ ≤ s`, every `(h, s₀)`-length `(2 * φ)`-expander is an `(h, s)`-length `φ`-expander. -/
private lemma isCapLengthExpander_of_smaller_s [Fintype V] {G : SimpleGraph V}
    {len : Sym2 V → ℝ} (hlen : ∀ e ∈ G.edgeSet, 1 ≤ len e)
    {cap : V → ℝ} {h s₀ s : ℕ} (hh : 1 ≤ h) (hs₀ : 1 ≤ s₀) (hscale : 160 * s₀ ≤ s)
    {φ : ℝ} (hφ : 0 ≤ φ)
    (hexp : IsCapLengthExpander G len cap h s₀ (2 * φ)) :
    IsCapLengthExpander G len cap h s φ := by
  classical
  have hlen_pos : ∀ e ∈ G.edgeSet, 0 < len e := fun e he ↦ lt_of_lt_of_le zero_lt_one (hlen e he)
  have hlen_nn : ∀ e ∈ G.edgeSet, 0 ≤ len e := fun e he ↦ (hlen_pos e he).le
  have hhs_nat : 1 ≤ h * s := Nat.mul_pos (by omega) (by omega)
  have hhs₀_nat : 1 ≤ h * s₀ := Nat.mul_pos (by omega) (by omega)
  have hhs_pos : (0 : ℝ) < ((h * s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h * s)
  have hhs₀_pos : (0 : ℝ) < ((h * s₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h * s₀)
  rw [isCapLengthExpander_iff_mul]
  intro C D hcap hDlen
  -- Construct scaled-down (h * s₀)-length cut C' with C'(e) ≤ 2 * C(e).
  let C' : MovingCut G (h * s₀) :=
    { steps := fun e ↦ if e ∈ G.edgeFinset then
          min (h * s₀) (Nat.floor (2 * ((h * s₀ : ℕ) : ℝ) * C.val e))
        else 0
      le_L := fun e ↦ by split_ifs <;> [exact Nat.min_le_left _ _; exact Nat.zero_le _]
      support_subset := fun e hne ↦ by
        by_contra hnot
        have hnotF : e ∉ G.edgeFinset := fun hf ↦ hnot (G.mem_edgeFinset.mp hf)
        simp [hnotF] at hne }
  have hC'_size : C'.size ≤ 2 * C.size := by
    rw [MovingCut.size_eq_sum, MovingCut.size_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [MovingCut.val_eq]
    dsimp only [C']
    have hite : (if e ∈ G.edgeFinset then
        min (h * s₀) (Nat.floor (2 * ((h * s₀ : ℕ) : ℝ) * C.val e)) else 0) =
        min (h * s₀) (Nat.floor (2 * ((h * s₀ : ℕ) : ℝ) * C.val e)) := by
      simp only [he, ↓reduceIte]
    rw [hite]
    have hfl : ((Nat.floor (2 * ((h * s₀ : ℕ) : ℝ) * C.val e) : ℕ) : ℝ) ≤
        2 * ((h * s₀ : ℕ) : ℝ) * C.val e :=
      Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hhs₀_pos.le) (C.val_nonneg e))
    have hmin : ((min (h * s₀) (Nat.floor (2 * ((h * s₀ : ℕ) : ℝ) * C.val e)) : ℕ) : ℝ) ≤
        2 * ((h * s₀ : ℕ) : ℝ) * C.val e :=
      (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans hfl
    have hdiv := div_le_div_of_nonneg_right hmin hhs₀_pos.le
    have hsimp : 2 * ((h * s₀ : ℕ) : ℝ) * C.val e / ((h * s₀ : ℕ) : ℝ) = 2 * C.val e := by
      field_simp [hhs₀_pos.ne']
    linarith
  have hsep_le : sepDemand G len (h * s) C D ≤ sepDemand G len (h * s₀) C' D := by
    rw [sepDemand_eq_sum, sepDemand_eq_sum]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      rw [ofReal_lt_cutDist_iff_applyCutLen hlen_pos hhs_nat C u v] at h1
      rw [ofReal_lt_cutDist_iff_applyCutLen hlen_pos hhs₀_nat C' u v]
      have hlenC0 : ∀ e ∈ G.edgeSet, 0 ≤ applyCutLen len C e := fun e he ↦ by
        rw [applyCutLen_eq]
        exact add_nonneg (hlen_nn e he) (mul_nonneg hhs_pos.le (C.val_nonneg e))
      have hlenC'0 : ∀ e ∈ G.edgeSet, 0 ≤ applyCutLen len C' e := fun e he ↦ by
        rw [applyCutLen_eq]
        exact add_nonneg (hlen_nn e he) (mul_nonneg hhs₀_pos.le (C'.val_nonneg e))
      rw [ofReal_lt_wdist_iff hlenC0 hhs_pos.le] at h1
      rw [ofReal_lt_wdist_iff hlenC'0 hhs₀_pos.le]
      intro p
      by_cases hplong : ((h * s₀ : ℕ) : ℝ) < walkLen len p.1
      · have hle : walkLen len p.1 ≤ walkLen (applyCutLen len C') p.1 :=
          walkLen_mono (fun e _ ↦ by
            rw [applyCutLen_eq]
            linarith [mul_nonneg hhs₀_pos.le (C'.val_nonneg e)]) p.1
        linarith
      · push Not at hplong
        by_cases hcap_hit : ∃ e ∈ p.1.edges, C'.steps e = h * s₀
        · obtain ⟨e, he_p, hstep⟩ := hcap_hit
          have heG : e ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p.1 he_p
          have he_gt : ((h * s₀ : ℕ) : ℝ) < applyCutLen len C' e := by
            rw [applyCutLen_eq, MovingCut.val_eq, hstep, mul_div_cancel₀ _ hhs₀_pos.ne']
            linarith [hlen e heG]
          have hle_sum : applyCutLen len C' e ≤ walkLen (applyCutLen len C') p.1 := by
            rw [walkLen_eq_sum_edges]
            exact List.single_le_sum (fun x hx ↦ by
              obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
              exact hlenC'0 e' (SimpleGraph.Walk.edges_subset_edgeSet p.1 he'))
              (applyCutLen len C' e) (List.mem_map_of_mem he_p)
          linarith
        · push Not at hcap_hit
          have hp_gt := h1 p
          have hsplitC : walkLen (applyCutLen len C) p.1 =
              walkLen len p.1 + ((h * s : ℕ) : ℝ) * (p.1.edges.map C.val).sum := by
            rw [walkLen_eq_sum_edges, walkLen_eq_sum_edges]
            induction p.1.edges with
            | nil => simp
            | cons e es ih => simp only [List.map_cons, List.sum_cons, applyCutLen_eq, ih]; ring
          have hratio : 160 * ((h * s₀ : ℕ) : ℝ) ≤ ((h * s : ℕ) : ℝ) := by
            exact_mod_cast (by
              calc 160 * (h * s₀) = h * (160 * s₀) := by ring
                _ ≤ h * s := Nat.mul_le_mul_left h hscale)
          have hCsum_gt : (159 / 160 : ℝ) < (p.1.edges.map C.val).sum := by
            have : (159 / 160 : ℝ) * ((h * s : ℕ) : ℝ) <
                ((h * s : ℕ) : ℝ) * (p.1.edges.map C.val).sum := by linarith
            nlinarith
          have hterm_ge : ∀ e ∈ p.1.edges,
              2 * ((h * s₀ : ℕ) : ℝ) * C.val e ≤ applyCutLen len C' e := by
            intro e he_p
            have heG : e ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet p.1 he_p
            have heF : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr heG
            have hneL : C'.steps e ≠ h * s₀ := hcap_hit e he_p
            have hstep_eq : C'.steps e = Nat.floor (2 * ((h * s₀ : ℕ) : ℝ) * C.val e) := by
              have hdef : C'.steps e =
                  min (h * s₀) (Nat.floor (2 * ((h * s₀ : ℕ) : ℝ) * C.val e)) := by
                simp [C', heF]
              rw [hdef] at hneL ⊢
              rcases min_cases (h * s₀) (Nat.floor (2 * ((h * s₀ : ℕ) : ℝ) * C.val e)) with
                ⟨h1', _⟩ | ⟨h2', _⟩
              · exact absurd h1' hneL
              · exact h2'
            have hfl_gt : 2 * ((h * s₀ : ℕ) : ℝ) * C.val e - 1 < (C'.steps e : ℝ) := by
              rw [hstep_eq]
              have := Nat.lt_floor_add_one (2 * ((h * s₀ : ℕ) : ℝ) * C.val e)
              linarith
            rw [applyCutLen_eq, MovingCut.val_eq C', mul_div_cancel₀ _ hhs₀_pos.ne']
            linarith [hlen e heG]
          have hsum_ge : 2 * ((h * s₀ : ℕ) : ℝ) * (p.1.edges.map C.val).sum ≤
              walkLen (applyCutLen len C') p.1 := by
            rw [walkLen_eq_sum_edges]
            have hlist : ∀ l : List (Sym2 V),
                (∀ e ∈ l, 2 * ((h * s₀ : ℕ) : ℝ) * C.val e ≤ applyCutLen len C' e) →
                2 * ((h * s₀ : ℕ) : ℝ) * (l.map C.val).sum ≤ (l.map (applyCutLen len C')).sum := by
              intro l hl
              induction l with
              | nil => simp
              | cons e es ih =>
                simp only [List.map_cons, List.sum_cons, mul_add]
                exact add_le_add (hl e List.mem_cons_self)
                  (ih fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he'))
            exact hlist p.1.edges hterm_ge
          nlinarith
    · exact D.nonneg u v
    · exact le_rfl
  have hexp_mul := (isCapLengthExpander_iff_mul.mp hexp) C' D hcap hDlen
  have h1 : 2 * φ * sepDemand G len (h * s) C D ≤ 2 * C.size :=
    (mul_le_mul_of_nonneg_left hsep_le (by linarith)).trans (hexp_mul.trans hC'_size)
  linarith

/-- **Repaired Theorem 3 with unit-coefficient cut slack**: when edge lengths satisfy `1 ≤ len e`,
the leading factor `32` in the cut slack can be absorbed into `n ^ (C / s)` (`C = 85000`),
matching the exact cut slack `h * s * n ^ (C / s) * log n` of `\label{thm: linked ED}` under the
repaired linkedness hypothesis. -/
theorem exists_linked_expander_decomposition_unit_const [Fintype V]
    (G : SimpleGraph V) {len : Sym2 V → ℝ} (hlen : ∀ e ∈ G.edgeSet, 1 ≤ len e)
    (hn : 2 ≤ Fintype.card V) {h s : ℕ} (hh : 1 ≤ h) (hs : 100 ≤ s)
    {φ ℓ : ℝ} (hφ : 0 < φ) (hℓ_nn : 0 ≤ ℓ)
    (hℓ_le : ℓ ≤ 1 / (64 * ((h * s : ℕ) : ℝ) *
      (Fintype.card V : ℝ) ^ ((85000 : ℝ) / (s : ℝ)) * φ * Real.log (Fintype.card V))) :
    ∃ C : MovingCut G (h * s),
      IsPureLinkedExpanderDecomp G len h s φ ℓ
        (((h * s : ℕ) : ℝ) * (Fintype.card V : ℝ) ^ ((85000 : ℝ) / (s : ℝ)) *
          Real.log (Fintype.card V)) C := by
  classical
  have hlen0 : ∀ e ∈ G.edgeSet, 0 ≤ len e := fun e he ↦ (lt_of_lt_of_le zero_lt_one (hlen e he)).le
  set n : ℕ := Fintype.card V
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hhs_nat : 1 ≤ h * s := Nat.mul_pos (by omega) (by omega)
  have hhs_pos : (0 : ℝ) < ((h * s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h * s)
  by_cases hs_small : s ≤ 16000
  · -- For s ≤ 16000, n ^ (84968 / s) ≥ 2 ^ 5 = 32 absorbs the constant 32.
    have hpow_le : (n : ℝ) ^ ((32 : ℝ) / (s : ℝ)) ≤ (n : ℝ) ^ ((85000 : ℝ) / (s : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg s))
    have hℓ_le' : ℓ ≤ 1 / (64 * ((h * s : ℕ) : ℝ) *
        (n : ℝ) ^ ((32 : ℝ) / (s : ℝ)) * φ * Real.log (n : ℝ)) := by
      refine hℓ_le.trans (one_div_le_one_div_of_le (by positivity) ?_)
      have h1 : 64 * ((h * s : ℕ) : ℝ) * (n : ℝ) ^ ((32 : ℝ) / (s : ℝ)) ≤
          64 * ((h * s : ℕ) : ℝ) * (n : ℝ) ^ ((85000 : ℝ) / (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ φ * Real.log (n : ℝ))
      linarith
    obtain ⟨C, hC⟩ := exists_linked_expander_decomposition G hlen0 hn hh hs hφ hℓ_nn hℓ_le'
    rw [isPureLinkedExpanderDecomp_iff] at hC
    refine ⟨C, isPureLinkedExpanderDecomp_iff.mpr ⟨hC.1, ?_, hC.2.2⟩⟩
    have h32_le : 32 * (n : ℝ) ^ ((32 : ℝ) / (s : ℝ)) ≤ (n : ℝ) ^ ((85000 : ℝ) / (s : ℝ)) := by
      have h32 : (32 : ℝ) ≤ (n : ℝ) ^ ((84968 : ℝ) / (s : ℝ)) := by
        have h5 : (5 : ℝ) ≤ (84968 : ℝ) / (s : ℝ) := by
          have hs_le : (s : ℝ) ≤ 16000 := by exact_mod_cast hs_small
          have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
          rw [le_div_iff₀ hs_pos]; linarith
        calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
          _ ≤ (n : ℝ) ^ (5 : ℝ) := Real.rpow_le_rpow (by norm_num) hn_real (by norm_num)
          _ ≤ (n : ℝ) ^ ((84968 : ℝ) / (s : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) h5
      calc 32 * (n : ℝ) ^ ((32 : ℝ) / (s : ℝ))
          ≤ (n : ℝ) ^ ((84968 : ℝ) / (s : ℝ)) * (n : ℝ) ^ ((32 : ℝ) / (s : ℝ)) :=
            mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ ((84968 : ℝ) / (s : ℝ) + (32 : ℝ) / (s : ℝ)) :=
            (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ ((85000 : ℝ) / (s : ℝ)) := by congr 1; ring
    have hslack : 32 * ((h * s : ℕ) : ℝ) * (n : ℝ) ^ ((32 : ℝ) / (s : ℝ)) * Real.log (n : ℝ) ≤
        ((h * s : ℕ) : ℝ) * (n : ℝ) ^ ((85000 : ℝ) / (s : ℝ)) * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left h32_le hhs_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 hlogn_pos.le
      linarith
    exact hC.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hslack hφ.le) (Nat.cast_nonneg _))
  · -- For s > 16000, apply the decomposition at s₀ = s / 160 ≥ 100 and 2 * φ.
    push Not at hs_small
    set s₀ : ℕ := s / 160
    have hs₀_ge : 100 ≤ s₀ := by omega
    have hscale : 160 * s₀ ≤ s := by omega
    have hs_le_320 : s ≤ 320 * s₀ := by omega
    have hhs₀_nat : 1 ≤ h * s₀ := Nat.mul_pos (by omega) (by omega)
    have hpow_le : (n : ℝ) ^ ((32 : ℝ) / (s₀ : ℝ)) ≤ (n : ℝ) ^ ((85000 : ℝ) / (s : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast (by omega : 0 < s₀)
      have hsr : (s : ℝ) ≤ 320 * (s₀ : ℝ) := by exact_mod_cast hs_le_320
      rw [div_le_div_iff₀ hs₀_pos hs_pos]
      nlinarith
    have hhs₀_le : 2 * ((h * s₀ : ℕ) : ℝ) ≤ ((h * s : ℕ) : ℝ) := by
      have : 2 * (h * s₀) ≤ h * s := by
        calc 2 * (h * s₀) ≤ 160 * (h * s₀) := by omega
          _ = h * (160 * s₀) := by ring
          _ ≤ h * s := Nat.mul_le_mul_left h hscale
      exact_mod_cast this
    have hℓ_le' : ℓ ≤ 1 / (64 * ((h * s₀ : ℕ) : ℝ) *
        (n : ℝ) ^ ((32 : ℝ) / (s₀ : ℝ)) * (2 * φ) * Real.log (n : ℝ)) := by
      refine hℓ_le.trans (one_div_le_one_div_of_le (by positivity) ?_)
      have h1 : ((h * s₀ : ℕ) : ℝ) * (2 * φ) ≤ ((h * s : ℕ) : ℝ) * φ := by nlinarith
      have h2 : 64 * (((h * s₀ : ℕ) : ℝ) * (2 * φ)) * (n : ℝ) ^ ((32 : ℝ) / (s₀ : ℝ)) ≤
          64 * (((h * s : ℕ) : ℝ) * φ) * (n : ℝ) ^ ((85000 : ℝ) / (s : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hpow_le
          (Real.rpow_nonneg hn_pos.le _) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 hlogn_pos.le
      linarith
    obtain ⟨C₀, hC₀⟩ := exists_linked_expander_decomposition G hlen0 hn hh hs₀_ge
      (by linarith : 0 < 2 * φ) hℓ_nn hℓ_le'
    rw [isPureLinkedExpanderDecomp_iff] at hC₀
    have hsupp_sub : C₀.support ⊆ G.edgeSet :=
      fun e he ↦ C₀.support_subset e (MovingCut.mem_support_iff.mp he)
    let C : MovingCut G (h * s) := MovingCut.ofPureSet G (h * s) C₀.support hsupp_sub
    have hC_pure : C.IsPure := MovingCut.isPure_ofPureSet G (h * s) C₀.support hsupp_sub
    have hC_supp : C.support = C₀.support :=
      MovingCut.support_ofPureSet hhs_nat C₀.support hsupp_sub
    have hC₀_val : ∀ e, C₀.val e = C.val e := fun e ↦ by
      have hCv := MovingCut.val_ofPureSet hhs_nat C₀.support hsupp_sub e
      change C₀.val e = (MovingCut.ofPureSet G (h * s) C₀.support hsupp_sub).val e
      rw [hCv]
      rcases (MovingCut.isPure_iff.mp hC₀.1) e with h0 | hL0
      · have hns : e ∉ C₀.support := by simp [MovingCut.mem_support_iff, h0]
        rw [MovingCut.val_eq]
        simp [h0, hns]
      · have hs' : e ∈ C₀.support := by rw [MovingCut.mem_support_iff, hL0]; omega
        have hhs₀_pos : (0 : ℝ) < ((h * s₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h * s₀)
        rw [MovingCut.val_eq, hL0, div_self hhs₀_pos.ne']
        simp [hs']
    have hC_size : C.size = C₀.size := by
      rw [MovingCut.size_eq_sum, MovingCut.size_eq_sum]
      exact Finset.sum_congr rfl fun e _ ↦ (hC₀_val e).symm
    have hlink_eq : linkedDegree G (h * s) C ℓ = linkedDegree G (h * s₀) C₀ ℓ := by
      funext v
      rw [linkedDegree_eq, linkedDegree_eq, hC_supp, MovingCut.vertexLoad_eq_sum,
        MovingCut.vertexLoad_eq_sum]
      congr 2
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs
      · exact (hC₀_val e).symm
      · rfl
    refine ⟨C, isPureLinkedExpanderDecomp_iff.mpr ⟨hC_pure, ?_, ?_⟩⟩
    · rw [hC_size]
      have h160 : 64 * ((h * s₀ : ℕ) : ℝ) ≤ ((h * s : ℕ) : ℝ) := by
        have : 64 * (h * s₀) ≤ h * s := by
          calc 64 * (h * s₀) ≤ 160 * (h * s₀) := by omega
            _ = h * (160 * s₀) := by ring
            _ ≤ h * s := Nat.mul_le_mul_left h hscale
        exact_mod_cast this
      have hslack : 32 * ((h * s₀ : ℕ) : ℝ) * (n : ℝ) ^ ((32 : ℝ) / (s₀ : ℝ)) *
          Real.log (n : ℝ) * (2 * φ) ≤
          ((h * s : ℕ) : ℝ) * (n : ℝ) ^ ((85000 : ℝ) / (s : ℝ)) * Real.log (n : ℝ) * φ := by
        have h1 : 64 * ((h * s₀ : ℕ) : ℝ) * (n : ℝ) ^ ((32 : ℝ) / (s₀ : ℝ)) ≤
            ((h * s : ℕ) : ℝ) * (n : ℝ) ^ ((85000 : ℝ) / (s : ℝ)) :=
          mul_le_mul h160 hpow_le (Real.rpow_nonneg hn_pos.le _) hhs_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.log (n : ℝ) * φ)
        linarith
      exact hC₀.2.1.trans (mul_le_mul_of_nonneg_right hslack (Nat.cast_nonneg _))
    · rw [hC_supp, hlink_eq]
      have hlenDel : ∀ e ∈ (G.deleteEdges C₀.support).edgeSet, 1 ≤ len e := fun e he ↦
        hlen e ((SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _)) he)
      exact isCapLengthExpander_of_smaller_s hlenDel hh (by omega) hscale hφ.le hC₀.2.2

/-! ### 3. Lemma 1 (`\label{lem: linked ED}`, `main.tex:297-304`) -/

/-- A connected component `K` of `G` inherits `(1, s)`-length `φ`-expansion from any capacity
function dominating vertex degrees on `G`. -/
private lemma isLengthExpander_connectedComponent [Fintype V] {G : SimpleGraph V}
    {cap : V → ℝ} (hcap_ge : ∀ v : V, ((G.neighborSet v).ncard : ℝ) ≤ cap v)
    {s : ℕ} (hs : 1 ≤ s) {φ : ℝ} (hexp : IsCapLengthExpander G unitLen cap 1 s φ)
    (comp : G.ConnectedComponent) [Fintype comp.supp] :
    IsLengthExpander comp.toSimpleGraph unitLen 1 s φ := by
  classical
  have hs_pos : (0 : ℝ) < ((1 * s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 1 * s)
  have h1_pos : ∀ e ∈ G.edgeSet, (0 : ℝ) < unitLen e := fun _ _ ↦ by simp
  have h1_pos' : ∀ e ∈ comp.toSimpleGraph.edgeSet, (0 : ℝ) < unitLen e := fun _ _ ↦ by simp
  rw [isLengthExpander_iff, isCapLengthExpander_iff_mul]
  intro C' D' hD'cap hD'len
  -- Extend C' to a moving cut C on G (0 outside comp), and D' to a demand D on V (0 outside comp).
  let C : MovingCut G (1 * s) :=
    { steps := fun e ↦
        Sym2.lift ⟨fun u v ↦
          if hu : u ∈ comp.supp then
            if hv : v ∈ comp.supp then C'.steps s(⟨u, hu⟩, ⟨v, hv⟩) else 0
          else 0,
          fun u v ↦ by
            dsimp only
            split_ifs <;> simp_all [Sym2.eq_swap]⟩ e
      le_L := fun e ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          dsimp only [Sym2.lift_mk]
          split_ifs
          · exact C'.le_L _
          · exact Nat.zero_le _
          · exact Nat.zero_le _
      support_subset := fun e hne ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          dsimp only [Sym2.lift_mk] at hne
          split_ifs at hne with hu hv
          · exact C'.support_subset _ hne
          · exact absurd rfl hne
          · exact absurd rfl hne }
  let D : Demand V :=
    { val := fun u v ↦
        if hu : u ∈ comp.supp then
          if hv : v ∈ comp.supp then D'.val ⟨u, hu⟩ ⟨v, hv⟩ else 0
        else 0
      nonneg := fun u v ↦ by
        split_ifs
        · exact D'.nonneg _ _
        · exact le_rfl
        · exact le_rfl }
  -- Helper: walks in G starting in comp stay inside comp.
  have hwalk_in_comp : ∀ {u v : V} (p : G.Walk u v), u ∈ comp.supp →
      ∀ w ∈ p.support, w ∈ comp.supp := by
    intro u v p hu w hw
    have hreach : G.Reachable u w := ⟨p.takeUntil w hw⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
    rw [← hu]
    exact (SimpleGraph.ConnectedComponent.sound hreach).symm
  -- Degree in comp.toSimpleGraph equals degree in G for vertices in comp.
  have hdeg_comp : ∀ u : comp.supp,
      (comp.toSimpleGraph.neighborSet u).ncard = (G.neighborSet u.1).ncard := by
    intro u
    refine Set.ncard_congr (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v hv; exact hv
    · intro v₁ v₂ _ _ h; exact Subtype.ext h
    · intro w hw
      have hw_mem : w ∈ comp.supp := by
        have hreach : G.Reachable u.1 w := SimpleGraph.Adj.reachable hw
        have hu := (SimpleGraph.ConnectedComponent.mem_supp_iff comp u.1).mp u.2
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hu]
        exact (SimpleGraph.ConnectedComponent.sound hreach).symm
      exact ⟨⟨w, hw_mem⟩, hw, rfl⟩
  -- Check D is cap-bounded on G.
  have hD_cap : D.IsCapBounded cap := by
    rw [Demand.isCapBounded_iff]
    intro v
    by_cases hv : v ∈ comp.supp
    · have hin : D.inLoad v = D'.inLoad ⟨v, hv⟩ := by
        rw [Demand.inLoad_eq_sum, Demand.inLoad_eq_sum]
        have hsub : ∑ u : V, D.val u v =
            ∑ u ∈ Finset.univ.filter (· ∈ comp.supp), D.val u v := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          simp [D, hnot]
        rw [hsub]
        rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ comp.supp))]
        refine Finset.sum_bij (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : comp.supp ↦ z.1) h))
          (fun y _ ↦ ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
            Finset.mem_univ _, rfl⟩)
          (fun x _ ↦ by
            have hx : x.1 ∈ comp.supp := (Finset.mem_filter.mp x.2).2
            simp [D, hx, hv])
      have hout : D.outLoad v = D'.outLoad ⟨v, hv⟩ := by
        rw [Demand.outLoad_eq_sum, Demand.outLoad_eq_sum]
        have hsub : ∑ u : V, D.val v u =
            ∑ u ∈ Finset.univ.filter (· ∈ comp.supp), D.val v u := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hnot ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          simp [D, hnot]
        rw [hsub, ← Finset.sum_coe_sort (Finset.univ.filter (· ∈ comp.supp))]
        refine Finset.sum_bij (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : comp.supp ↦ z.1) h))
          (fun y _ ↦ ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
            Finset.mem_univ _, rfl⟩)
          (fun x _ ↦ by
            have hx : x.1 ∈ comp.supp := (Finset.mem_filter.mp x.2).2
            simp [D, hx, hv])
      have h1 := Demand.isCapBounded_iff.mp hD'cap ⟨v, hv⟩
      have hdeg := hdeg_comp ⟨v, hv⟩
      have hle : ((comp.toSimpleGraph.neighborSet ⟨v, hv⟩).ncard : ℝ) ≤ cap v := by
        rw [hdeg]; exact hcap_ge v
      exact ⟨by linarith, by linarith⟩
    · have hin0 : D.inLoad v = 0 := by
        rw [Demand.inLoad_eq_sum]
        exact Finset.sum_eq_zero fun u _ ↦ by simp [D, hv]
      have hout0 : D.outLoad v = 0 := by
        rw [Demand.outLoad_eq_sum]
        exact Finset.sum_eq_zero fun u _ ↦ by simp [D, hv]
      have hcap_nn : 0 ≤ cap v := (Nat.cast_nonneg _).trans (hcap_ge v)
      exact ⟨by linarith, by linarith⟩
  -- Check D is 1-length in G.
  have hD_len : D.IsHLength G unitLen ((1 : ℕ) : ℝ) := by
    rw [Demand.isHLength_iff]
    intro u v hpos
    dsimp only [D] at hpos
    split_ifs at hpos with hu hv
    · have h1 := (Demand.isHLength_iff.mp hD'len) ⟨u, hu⟩ ⟨v, hv⟩ hpos
      obtain ⟨p', hp'⟩ := (wdist_le_ofReal_iff (fun _ _ ↦ by simp) (by norm_num)).mp h1
      let hom : comp.toSimpleGraph →g G := ⟨Subtype.val, fun hadj ↦ hadj⟩
      let p : G.Walk u v := p'.1.map hom
      have hlen_eq : walkLen unitLen p = walkLen unitLen p'.1 := by
        simp [p]
      exact (wdist_le_walkLen unitLen p).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · linarith
    · linarith
  -- Compare |C| = |C'|.
  have hC_size : C.size = C'.size := by
    rw [MovingCut.size_eq_sum, MovingCut.size_eq_sum]
    have hsub : ∑ e ∈ G.edgeFinset, C.val e =
        ∑ e ∈ G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ comp.supp), C.val e := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ hnot ↦ ?_
      simp only [Finset.mem_filter, not_and] at hnot
      induction e using Sym2.ind with
      | _ u v =>
        have hnot' : ¬ (u ∈ comp.supp ∧ v ∈ comp.supp) := fun ⟨hu, hv⟩ ↦ by
          apply hnot (by assumption)
          intro x hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
        rw [MovingCut.val_eq]
        dsimp only [C, Sym2.lift_mk]
        split_ifs with hu hv
        · exact absurd ⟨hu, hv⟩ hnot'
        · simp
        · simp
    rw [hsub]
    symm
    refine Finset.sum_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        change s(u.1, v.1) ∈ G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ comp.supp)
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨he, fun x hx ↦ ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact u.2
        · exact v.2
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ comp.supp := he.2 u (Sym2.mem_mk_left u v)
        have hv : v ∈ comp.supp := he.2 v (Sym2.mem_mk_right u v)
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), SimpleGraph.mem_edgeFinset.mpr he.1, rfl⟩
    · intro e _
      induction e using Sym2.ind with
      | _ u v =>
        rw [MovingCut.val_eq, MovingCut.val_eq]
        have hu : u.1 ∈ comp.supp := u.2
        have hv : v.1 ∈ comp.supp := v.2
        change (C'.steps s(u, v) : ℝ) / ((1 * s : ℕ) : ℝ) =
          (C.steps s(u.1, v.1) : ℝ) / ((1 * s : ℕ) : ℝ)
        dsimp only [C, Sym2.lift_mk]
        simp only [hu, hv, ↓reduceDIte]
  -- Compare sepDemand: separation in comp.toSimpleGraph equals separation in G.
  have hsep_eq : sepDemand comp.toSimpleGraph unitLen (1 * s) C' D' ≤
      sepDemand G unitLen (1 * s) C D := by
    rw [sepDemand_eq_sum, sepDemand_eq_sum]
    have hsub : ∑ u : V, ∑ v : V,
          (if ENNReal.ofReal ((1 * s : ℕ) : ℝ) < cutDist G unitLen (1 * s) C u v then
            D.val u v else 0) =
        ∑ u ∈ Finset.univ.filter (· ∈ comp.supp), ∑ v ∈ Finset.univ.filter (· ∈ comp.supp),
          if ENNReal.ofReal ((1 * s : ℕ) : ℝ) < cutDist G unitLen (1 * s) C u v then
            D.val u v else 0 := by
      have h1 : ∀ u : V, u ∉ comp.supp →
          (∑ v : V, if ENNReal.ofReal ((1 * s : ℕ) : ℝ) < cutDist G unitLen (1 * s) C u v then
            D.val u v else 0) = 0 := fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ by
        split_ifs <;> simp [D, hu]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ comp.supp)))
        (fun u _ hnot ↦ h1 u (by simpa using hnot))]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnot ↦ ?_
      have hv : v ∉ comp.supp := by simpa using hnot
      split_ifs <;> simp [D, hv]
    rw [hsub]
    rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ comp.supp))]
    have hbij : (∑ u : comp.supp, ∑ v : comp.supp,
          if ENNReal.ofReal ((1 * s : ℕ) : ℝ) <
              cutDist comp.toSimpleGraph unitLen (1 * s) C' u v then
            D'.val u v else 0) ≤
        ∑ u : {x : V // x ∈ Finset.univ.filter (· ∈ comp.supp)},
          ∑ v ∈ Finset.univ.filter (· ∈ comp.supp),
            if ENNReal.ofReal ((1 * s : ℕ) : ℝ) < cutDist G unitLen (1 * s) C u.1 v then
              D.val u.1 v else 0 := by
      let e : comp.supp ≃ {x : V // x ∈ Finset.univ.filter (· ∈ comp.supp)} :=
        { toFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
          invFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ comp.supp)), ← Equiv.sum_comp e]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      dsimp only [e, Equiv.coe_fn_mk]
      have hD_eq : D.val u.1 v.1 = D'.val u v := by simp [D, u.2, v.2]
      rw [hD_eq]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rw [ofReal_lt_cutDist_iff_applyCutLen h1_pos' (by omega) C' u v] at h1
        rw [ofReal_lt_cutDist_iff_applyCutLen h1_pos (by omega) C u.1 v.1]
        have hlenC0 : ∀ e ∈ G.edgeSet, 0 ≤ applyCutLen unitLen C e := fun e _ ↦ by
          rw [applyCutLen_eq]; exact add_nonneg (by simp) (mul_nonneg hs_pos.le (C.val_nonneg e))
        have hlenC'0 : ∀ e ∈ comp.toSimpleGraph.edgeSet, 0 ≤ applyCutLen unitLen C' e :=
          fun e _ ↦ by
            rw [applyCutLen_eq]
            exact add_nonneg (by simp) (mul_nonneg hs_pos.le (C'.val_nonneg e))
        rw [ofReal_lt_wdist_iff hlenC'0 hs_pos.le] at h1
        rw [ofReal_lt_wdist_iff hlenC0 hs_pos.le]
        intro p
        have hall : ∀ w ∈ p.1.support, w ∈ comp.supp := hwalk_in_comp p.1 u.2
        let q : comp.toSimpleGraph.Walk u v := p.1.induce comp.supp hall
        have hsupp_map_gen : ∀ {x y : V} (w : G.Walk x y) (hw : ∀ z ∈ w.support, z ∈ comp.supp),
            (w.induce comp.supp hw).support.map Subtype.val = w.support := by
          intro x y w
          induction w with
          | nil => intro _; rfl
          | @cons a b d hab w' ih =>
            intro hw
            change (⟨a, hw a (by simp)⟩ ::
              (w'.induce comp.supp fun z hz ↦ hw z (List.mem_cons_of_mem a hz)).support).map
                Subtype.val = a :: w'.support
            simp only [List.map_cons]
            exact congrArg (a :: ·) (ih _)
        have hq_map : q.support.map Subtype.val = p.1.support := hsupp_map_gen p.1 hall
        have hq_path : q.IsPath :=
          SimpleGraph.Walk.IsPath.mk'
            (List.Nodup.of_map Subtype.val (by rw [hq_map]; exact p.2.support_nodup))
        have hlen_eq_gen : ∀ {x y : V} (w : G.Walk x y) (hw : ∀ z ∈ w.support, z ∈ comp.supp),
            walkLen (applyCutLen unitLen C) w =
              walkLen (applyCutLen unitLen C') (w.induce comp.supp hw) := by
          intro x y w
          induction w with
          | nil => intro _; simp [SimpleGraph.Walk.induce]
          | @cons a b d hab p' ih =>
            intro hw
            have ha : a ∈ comp.supp := hw a (SimpleGraph.Walk.start_mem_support _)
            have hb : b ∈ comp.supp :=
              hw b (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support p'))
            have hd : d ∈ comp.supp := hw d (SimpleGraph.Walk.end_mem_support _)
            have hw' : ∀ z ∈ p'.support, z ∈ comp.supp :=
              fun z hz ↦ hw z (List.mem_cons_of_mem a hz)
            let hab' : comp.toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
            let q' : comp.toSimpleGraph.Walk ⟨b, hb⟩ ⟨d, hd⟩ := p'.induce comp.supp hw'
            have hR : walkLen (applyCutLen unitLen C')
                ((SimpleGraph.Walk.cons hab p').induce comp.supp hw) =
                applyCutLen unitLen C' s(⟨a, ha⟩, ⟨b, hb⟩) +
                  walkLen (applyCutLen unitLen C') q' :=
              walkLen_cons (G := comp.toSimpleGraph) (applyCutLen unitLen C') hab' q'
            rw [walkLen_cons, hR]
            have hhead : applyCutLen unitLen C s(a, b) =
                applyCutLen unitLen C' s(⟨a, ha⟩, ⟨b, hb⟩) := by
              rw [applyCutLen_eq, applyCutLen_eq, MovingCut.val_eq, MovingCut.val_eq]
              have ha' : G.connectedComponentMk a = comp :=
                (SimpleGraph.ConnectedComponent.mem_supp_iff comp a).mp ha
              have hb' : G.connectedComponentMk b = comp :=
                (SimpleGraph.ConnectedComponent.mem_supp_iff comp b).mp hb
              simp [C, ha', hb']
            rw [hhead, ih hw']
            rfl
        have hlen_eq : walkLen (applyCutLen unitLen C) p.1 =
            walkLen (applyCutLen unitLen C') q := hlen_eq_gen p.1 hall
        rw [hlen_eq]
        exact h1 ⟨q, hq_path⟩
      · exact D'.nonneg u v
      · exact le_rfl
    exact hbij
  have hexp_mul := (isCapLengthExpander_iff_mul.mp hexp) C D hD_cap hD_len
  have hφ_pos_or : 0 ≤ φ ∨ φ < 0 := le_or_gt 0 φ
  rcases hφ_pos_or with hφ_nn | hφ_neg
  · calc φ * sepDemand comp.toSimpleGraph unitLen (1 * s) C' D'
        ≤ φ * sepDemand G unitLen (1 * s) C D := mul_le_mul_of_nonneg_left hsep_eq hφ_nn
      _ ≤ C.size := hexp_mul
      _ = C'.size := hC_size
  · exact (mul_nonpos_of_nonpos_of_nonneg hφ_neg.le
      (sepDemand_nonneg _ _ _ _ _)).trans C'.size_nonneg

/-- Numeric parameter bounds for Lemma 1 (`\label{lem: linked ED}`): under `2 ≤ n`, `2 ≤ t`,
and `δ < n`, setting `s₀ := min t ⌈32 * log n⌉` yields `100 ≤ s₀ ≤ t`, `0 < φ < 1`, and the
key comparison `64 * s₀ * n ^ (32 / s₀) ≤ t * n ^ (expanderDecompConst / t)`. -/
private lemma routable_param_ineq {n : ℝ} (hn_real : (2 : ℝ) ≤ n) {t : ℕ} (ht : 2 ≤ t)
    (hδ_lt_n :
      let φ : ℝ := 1 / (2 * (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n)
      4 * flowRoutingConst * (t : ℝ) * Real.log n / φ ^ 2 < n) :
    let φ : ℝ := 1 / (2 * (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n)
    let s₀ : ℕ := min t (Nat.ceil (32 * Real.log n))
    0 < φ ∧ φ < 1 ∧ 100 ≤ s₀ ∧ s₀ ≤ t ∧
      64 * (s₀ : ℝ) * n ^ ((32 : ℝ) / (s₀ : ℝ)) ≤
        (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) := by
  intro φ s₀
  have hn_pos : 0 < n := by linarith
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h2 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4 : Real.exp 2 < 8 := by nlinarith [Real.exp_pos 1]
      by_contra hge
      push Not at hge
      have hpow : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at hlog
  have hlogn_gt : (2 / 3 : ℝ) < Real.log n :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hn_real)
  have hlogn_pos : 0 < Real.log n := by linarith
  have hrpow_ge1 : (1 : ℝ) ≤ n ^ (expanderDecompConst / (t : ℝ)) :=
    Real.one_le_rpow (by linarith) (div_nonneg expanderDecompConst_pos.le ht_pos.le)
  have hφ_pos : 0 < φ := by dsimp [φ]; positivity
  have hφ_lt1 : φ < 1 := by
    dsimp [φ]
    rw [div_lt_one (by positivity)]
    have h1 : (4 : ℝ) ≤ 2 * (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) := by nlinarith
    nlinarith
  set δ : ℝ := 4 * flowRoutingConst * (t : ℝ) * Real.log n / φ ^ 2
  have hδ_eq : δ = 16 * flowRoutingConst * (t : ℝ) ^ 3 * (Real.log n) ^ 3 *
      n ^ (2 * expanderDecompConst / (t : ℝ)) := by
    dsimp [δ, φ]
    have hrpow2 : (n ^ (expanderDecompConst / (t : ℝ))) ^ 2 =
        n ^ (2 * expanderDecompConst / (t : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1; push_cast; ring
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
    calc 4 * flowRoutingConst * (t : ℝ) * Real.log n *
            (2 * (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n) ^ 2
        = 16 * flowRoutingConst * (t : ℝ) ^ 3 * (Real.log n) ^ 3 *
            (n ^ (expanderDecompConst / (t : ℝ))) ^ 2 := by ring
      _ = 16 * flowRoutingConst * (t : ℝ) ^ 3 * (Real.log n) ^ 3 *
            n ^ (2 * expanderDecompConst / (t : ℝ)) := by rw [hrpow2]
  have hcoeff_big : (100 : ℝ) < 16 * flowRoutingConst * (t : ℝ) ^ 3 * (Real.log n) ^ 3 := by
    have hf : flowRoutingConst = 100 := flowRoutingConst_eq
    have hlog2_sq : (4 / 9 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith
    have hlog3 : (8 / 27 : ℝ) ≤ (Real.log n) ^ 3 := by nlinarith
    have ht2_sq : (4 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    have ht3 : (8 : ℝ) ≤ (t : ℝ) ^ 3 := by nlinarith
    have hprod : (64 / 27 : ℝ) ≤ (t : ℝ) ^ 3 * (Real.log n) ^ 3 := by nlinarith
    nlinarith
  have ht_gt_2C : 2 * expanderDecompConst < (t : ℝ) := by
    by_contra hle
    push Not at hle
    have hexp_ge1 : (1 : ℝ) ≤ 2 * expanderDecompConst / (t : ℝ) :=
      (one_le_div ht_pos).mpr hle
    have hpow_ge : n ≤ n ^ (2 * expanderDecompConst / (t : ℝ)) := by
      calc n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
        _ ≤ n ^ (2 * expanderDecompConst / (t : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge1
    have hge_n : n ≤ δ := by rw [hδ_eq]; nlinarith
    linarith
  have ht_ge_100 : 100 ≤ t := by
    have : (100 : ℝ) < (t : ℝ) := by rw [expanderDecompConst_eq] at ht_gt_2C; linarith
    exact_mod_cast this.le
  have hlogn_large : 100 < 32 * Real.log n := by
    have hn_gt_e4 : Real.exp 4 < n := by
      have he4 : Real.exp 4 < 100 := by
        have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h2_lt : Real.exp 2 < 8 := by nlinarith [Real.exp_pos 1]
        have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 2]
      have hpow_ge1 : (1 : ℝ) ≤ n ^ (2 * expanderDecompConst / (t : ℝ)) :=
        Real.one_le_rpow (by linarith) (by positivity [expanderDecompConst_pos])
      have hδ_gt_100 : (100 : ℝ) < δ := by rw [hδ_eq]; nlinarith
      linarith
    have hlog_gt4 : (4 : ℝ) < Real.log n := by
      have := Real.log_lt_log (Real.exp_pos 4) hn_gt_e4
      rwa [Real.log_exp] at this
    linarith
  have hceil_ge : 100 ≤ Nat.ceil (32 * Real.log n) := by
    have h1 : (100 : ℝ) ≤ (Nat.ceil (32 * Real.log n) : ℝ) :=
      hlogn_large.le.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hs₀_ge100 : 100 ≤ s₀ := le_min ht_ge_100 hceil_ge
  have hs₀_le_t : s₀ ≤ t := min_le_left _ _
  have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast (by omega : 0 < s₀)
  refine ⟨hφ_pos, hφ_lt1, hs₀_ge100, hs₀_le_t, ?_⟩
  by_cases hcase : t ≤ Nat.ceil (32 * Real.log n)
  · have hs₀_eq : s₀ = t := min_eq_left hcase
    rw [hs₀_eq]
    have ht_le_33 : (t : ℝ) ≤ 33 * Real.log n := by
      have h1 : (t : ℝ) ≤ (Nat.ceil (32 * Real.log n) : ℝ) := by exact_mod_cast hcase
      have h2 : (Nat.ceil (32 * Real.log n) : ℝ) < 32 * Real.log n + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      linarith
    have h64 : (64 : ℝ) ≤ n ^ ((expanderDecompConst - 32) / (t : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      have hexp_ge : (5 : ℝ) ≤ Real.log n * ((expanderDecompConst - 32) / (t : ℝ)) := by
        have hC : expanderDecompConst = 40000 := expanderDecompConst_eq
        have h1 : 5 * (t : ℝ) ≤ (expanderDecompConst - 32) * Real.log n := by
          nlinarith only [hC, ht_le_33, hlogn_pos]
        have h2 := (le_div_iff₀ ht_pos).mpr h1
        have h3 : Real.log n * ((expanderDecompConst - 32) / (t : ℝ)) =
            (expanderDecompConst - 32) * Real.log n / (t : ℝ) := by ring
        linarith
      have he5 : (64 : ℝ) ≤ Real.exp 5 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h2_gt : (7 : ℝ) < Real.exp 2 := by nlinarith only [h1, h2]
        have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        have h4_gt : (49 : ℝ) < Real.exp 4 := by nlinarith only [h2_gt, h4]
        have h5 : Real.exp 5 = Real.exp 4 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [h1, h4_gt, h5]
      exact he5.trans (Real.exp_le_exp.mpr hexp_ge)
    have hmul : 64 * n ^ ((32 : ℝ) / (t : ℝ)) ≤ n ^ (expanderDecompConst / (t : ℝ)) := by
      calc 64 * n ^ ((32 : ℝ) / (t : ℝ))
          ≤ n ^ ((expanderDecompConst - 32) / (t : ℝ)) * n ^ ((32 : ℝ) / (t : ℝ)) :=
            mul_le_mul_of_nonneg_right h64 (Real.rpow_nonneg hn_pos.le _)
        _ = n ^ ((expanderDecompConst - 32) / (t : ℝ) + (32 : ℝ) / (t : ℝ)) :=
            (Real.rpow_add hn_pos _ _).symm
        _ = n ^ (expanderDecompConst / (t : ℝ)) := by congr 1; ring
    have hmul_t := mul_le_mul_of_nonneg_left hmul ht_pos.le
    linarith
  · push Not at hcase
    have hs₀_eq : s₀ = Nat.ceil (32 * Real.log n) := min_eq_right hcase.le
    have hs₀_ge32 : 32 * Real.log n ≤ (s₀ : ℝ) := by rw [hs₀_eq]; exact Nat.le_ceil _
    have hs₀_le33 : (s₀ : ℝ) ≤ 33 * Real.log n := by
      rw [hs₀_eq]
      have h2 : (Nat.ceil (32 * Real.log n) : ℝ) < 32 * Real.log n + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      linarith
    have hpow_le3 : n ^ ((32 : ℝ) / (s₀ : ℝ)) ≤ 3 := by
      rw [Real.rpow_def_of_pos hn_pos]
      have hexp_le1 : Real.log n * ((32 : ℝ) / (s₀ : ℝ)) ≤ 1 := by
        have : Real.log n * ((32 : ℝ) / (s₀ : ℝ)) = (32 * Real.log n) / (s₀ : ℝ) := by ring
        rw [this, div_le_one hs₀_pos]
        exact hs₀_ge32
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact (Real.exp_le_exp.mpr hexp_le1).trans he1
    have hLHS_le : 64 * (s₀ : ℝ) * n ^ ((32 : ℝ) / (s₀ : ℝ)) ≤ 192 * (s₀ : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hpow_le3 (by positivity : (0 : ℝ) ≤ 64 * (s₀ : ℝ))
      linarith
    by_cases ht_huge : 192 * (s₀ : ℝ) ≤ (t : ℝ)
    · have hpow_ge1 : (1 : ℝ) ≤ n ^ (expanderDecompConst / (t : ℝ)) :=
        Real.one_le_rpow (by linarith) (by positivity [expanderDecompConst_pos])
      have hmul_t := mul_le_mul_of_nonneg_left hpow_ge1 ht_pos.le
      linarith
    · push Not at ht_huge
      have ht_le_6336 : (t : ℝ) ≤ 6336 * Real.log n := by nlinarith only [ht_huge, hs₀_le33]
      have h192 : (192 : ℝ) ≤ n ^ (expanderDecompConst / (t : ℝ)) := by
        rw [Real.rpow_def_of_pos hn_pos]
        have hexp_ge6 : (6 : ℝ) ≤ Real.log n * (expanderDecompConst / (t : ℝ)) := by
          have hC : expanderDecompConst = 40000 := expanderDecompConst_eq
          have h1 : 6 * (t : ℝ) ≤ expanderDecompConst * Real.log n := by
            nlinarith only [hC, ht_le_6336, hlogn_pos]
          have h2 := (le_div_iff₀ ht_pos).mpr h1
          have h3 : Real.log n * (expanderDecompConst / (t : ℝ)) =
              expanderDecompConst * Real.log n / (t : ℝ) := by ring
          linarith
        have he6 : (192 : ℝ) ≤ Real.exp 6 := by
          have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have h2_gt : (7 : ℝ) < Real.exp 2 := by nlinarith only [h1, h2]
          have h3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have h3_gt : (18 : ℝ) < Real.exp 3 := by nlinarith only [h1, h2_gt, h3]
          have h6 : Real.exp 6 = Real.exp 3 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
          nlinarith only [h3_gt, h6]
        exact he6.trans (Real.exp_le_exp.mpr hexp_ge6)
      have hs₀_le_t_r : (s₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs₀_le_t
      have h1 := mul_le_mul_of_nonneg_left h192 hs₀_pos.le
      have h2 := mul_le_mul_of_nonneg_right hs₀_le_t_r
        (Real.rpow_nonneg hn_pos.le (expanderDecompConst / (t : ℝ)))
      linarith

/-- Minimum-degree bound on a nontrivial connected component of a `2`-linked expander decomposition:
if `H` has minimum degree `≥ δ` and `C` is a pure `(1 * s₀)`-length cut making `H - C + L^2_C`
a `(1, s₀)`-length `φ`-expander, then every non-isolated vertex `v` in `H - C` has degree at
least `φ * δ` in `H - C`. -/
private lemma linked_expander_component_minDeg [Fintype V] {H : SimpleGraph V}
    {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {φ δ : ℝ} (hφ : 0 < φ) (hδ_pos : 0 < δ)
    (hminDeg : ∀ v : V, δ ≤ ((H.neighborSet v).ncard : ℝ))
    {C : MovingCut H (1 * s₀)} (hC_pure : C.IsPure)
    (hC_exp : IsCapLengthExpander (H.deleteEdges C.support) unitLen
      (linkedDegree H (1 * s₀) C 2) 1 s₀ φ)
    {v u : V} (huv : (H.deleteEdges C.support).Adj v u) :
    φ * δ ≤ (((H.deleteEdges C.support).neighborSet v).ncard : ℝ) := by
  classical
  by_contra hlt
  push Not at hlt
  have hlink_v : δ ≤ linkedDegree H (1 * s₀) C 2 v := by
    rw [linkedDegree_eq]
    have hsum := ncard_deleteEdges_add_vertexLoad H (by omega : 1 ≤ 1 * s₀) hC_pure v
    have hdeg_nn : (0 : ℝ) ≤ (((H.deleteEdges C.support).neighborSet v).ncard : ℝ) :=
      Nat.cast_nonneg _
    have hCv_nn : 0 ≤ C.vertexLoad v := by
      rw [MovingCut.vertexLoad_eq_sum]
      exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact C.val_nonneg e; exact le_rfl]
    linarith [hminDeg v]
  have hlink_u : δ ≤ linkedDegree H (1 * s₀) C 2 u := by
    rw [linkedDegree_eq]
    have hsum := ncard_deleteEdges_add_vertexLoad H (by omega : 1 ≤ 1 * s₀) hC_pure u
    have hCu_nn : 0 ≤ C.vertexLoad u := by
      rw [MovingCut.vertexLoad_eq_sum]
      exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact C.val_nonneg e; exact le_rfl]
    linarith [hminDeg u]
  let D₀ : Demand V :=
    { val := fun a b ↦ if a = u ∧ b = v then δ else 0
      nonneg := fun a b ↦ by split_ifs <;> [exact hδ_pos.le; exact le_rfl] }
  have hD₀_cap : D₀.IsCapBounded (linkedDegree H (1 * s₀) C 2) := by
    rw [Demand.isCapBounded_iff]
    intro w
    have hlink_nn : 0 ≤ linkedDegree H (1 * s₀) C 2 w := by
      rw [linkedDegree_eq]
      refine add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) ?_)
      rw [MovingCut.vertexLoad_eq_sum]
      exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact C.val_nonneg e; exact le_rfl]
    constructor
    · rw [Demand.inLoad_eq_sum]
      by_cases hw : w = v
      · subst hw
        rw [Finset.sum_eq_single u]
        · simp [D₀, hlink_v]
        · intro a _ hne; simp [D₀, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : ∑ a : V, D₀.val a w = 0 := Finset.sum_eq_zero fun a _ ↦ by simp [D₀, hw]
        linarith
    · rw [Demand.outLoad_eq_sum]
      by_cases hw : w = u
      · subst hw
        rw [Finset.sum_eq_single v]
        · simp [D₀, hlink_u]
        · intro b _ hne; simp [D₀, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h0 : ∑ b : V, D₀.val w b = 0 := Finset.sum_eq_zero fun b _ ↦ by simp [D₀, hw]
        linarith
  have hD₀_len : D₀.IsHLength (H.deleteEdges C.support) unitLen ((1 : ℕ) : ℝ) := by
    rw [Demand.isHLength_iff]
    intro a b hpos
    dsimp only [D₀] at hpos
    split_ifs at hpos with hab
    · rcases hab with ⟨rfl, rfl⟩
      have hadj : (H.deleteEdges C.support).Adj a b := huv.symm
      simpa using wdist_le_walkLen unitLen (SimpleGraph.Walk.cons hadj .nil)
    · linarith
  let S₀ : Finset (Sym2 V) := (H.deleteEdges C.support).edgeFinset.filter (fun e ↦ v ∈ e)
  have hS₀_sub : (S₀ : Set (Sym2 V)) ⊆ (H.deleteEdges C.support).edgeSet :=
    fun e he ↦ (H.deleteEdges C.support).mem_edgeFinset.mp (Finset.mem_filter.mp he).1
  let C₀ : MovingCut (H.deleteEdges C.support) (1 * s₀) :=
    MovingCut.ofPureSet (H.deleteEdges C.support) (1 * s₀) (S₀ : Set (Sym2 V)) hS₀_sub
  have hC₀_pure : C₀.IsPure := MovingCut.isPure_ofPureSet _ _ _ hS₀_sub
  have hC₀_supp : C₀.support = (S₀ : Set (Sym2 V)) :=
    MovingCut.support_ofPureSet (by omega) _ hS₀_sub
  have hC₀_size : C₀.size = (((H.deleteEdges C.support).neighborSet v).ncard : ℝ) := by
    rw [MovingCut.size_ofPureSet (by omega) S₀ hS₀_sub, ncard_neighborSet_eq_degree,
      ← (H.deleteEdges C.support).card_incidenceFinset_eq_degree v]
    have hEq : S₀ = (H.deleteEdges C.support).incidenceFinset v := by
      ext e
      simp only [S₀, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
    rw [hEq]
  have hsep_D₀ : δ ≤ sepDemand (H.deleteEdges C.support) unitLen (1 * s₀) C₀ D₀ := by
    rw [sepDemand_eq_sum]
    have hisolated : cutDist (H.deleteEdges C.support) unitLen (1 * s₀) C₀ u v = ⊤ := by
      rw [cutDist_of_isPure unitLen hC₀_pure, hC₀_supp]
      by_contra hne
      obtain ⟨p⟩ := (wdist_lt_top_iff_reachable unitLen).mp (lt_top_iff_ne_top.mpr hne)
      have hne_uv : u ≠ v := (H.deleteEdges C.support).ne_of_adj huv.symm
      cases hrev : p.reverse with
      | nil => exact hne_uv (by cases p <;> simp_all)
      | @cons _ w _ hadj _ =>
        rw [SimpleGraph.deleteEdges_adj] at hadj
        have hm : s(v, w) ∈ S₀ := Finset.mem_filter.mpr
          ⟨(H.deleteEdges C.support).mem_edgeFinset.mpr hadj.1, Sym2.mem_mk_left v w⟩
        exact hadj.2 hm
    have hgt : ENNReal.ofReal ((1 * s₀ : ℕ) : ℝ) <
        cutDist (H.deleteEdges C.support) unitLen (1 * s₀) C₀ u v := by
      rw [hisolated]; exact ENNReal.ofReal_lt_top
    have hterm : δ = (if ENNReal.ofReal ((1 * s₀ : ℕ) : ℝ) <
          cutDist (H.deleteEdges C.support) unitLen (1 * s₀) C₀ u v then
        D₀.val u v else 0) := by
      simp only [hgt, ↓reduceIte, D₀]; simp
    have h1 : (if ENNReal.ofReal ((1 * s₀ : ℕ) : ℝ) <
          cutDist (H.deleteEdges C.support) unitLen (1 * s₀) C₀ u v then
        D₀.val u v else 0) ≤
        ∑ b : V, if ENNReal.ofReal ((1 * s₀ : ℕ) : ℝ) <
            cutDist (H.deleteEdges C.support) unitLen (1 * s₀) C₀ u b then
          D₀.val u b else 0 :=
      Finset.single_le_sum
        (f := fun b ↦ if ENNReal.ofReal ((1 * s₀ : ℕ) : ℝ) <
            cutDist (H.deleteEdges C.support) unitLen (1 * s₀) C₀ u b then D₀.val u b else 0)
        (fun b _ ↦ by split_ifs <;> [exact D₀.nonneg u b; exact le_rfl])
        (Finset.mem_univ v)
    have h2 : (∑ b : V, if ENNReal.ofReal ((1 * s₀ : ℕ) : ℝ) <
          cutDist (H.deleteEdges C.support) unitLen (1 * s₀) C₀ u b then
        D₀.val u b else 0) ≤
        ∑ a : V, ∑ b : V, if ENNReal.ofReal ((1 * s₀ : ℕ) : ℝ) <
            cutDist (H.deleteEdges C.support) unitLen (1 * s₀) C₀ a b then
          D₀.val a b else 0 :=
      Finset.single_le_sum
        (f := fun a ↦ ∑ b : V, if ENNReal.ofReal ((1 * s₀ : ℕ) : ℝ) <
            cutDist (H.deleteEdges C.support) unitLen (1 * s₀) C₀ a b then D₀.val a b else 0)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦
          by split_ifs <;> [exact D₀.nonneg a b; exact le_rfl]) (Finset.mem_univ u)
    linarith
  have hexp_mul := (isCapLengthExpander_iff_mul.mp hC_exp) C₀ D₀ hD₀_cap hD₀_len
  have hφδ_le : φ * δ ≤ (((H.deleteEdges C.support).neighborSet v).ncard : ℝ) := by
    calc φ * δ ≤ φ * sepDemand (H.deleteEdges C.support) unitLen (1 * s₀) C₀ D₀ :=
          mul_le_mul_of_nonneg_left hsep_D₀ hφ.le
      _ ≤ C₀.size := hexp_mul
      _ = (((H.deleteEdges C.support).neighborSet v).ncard : ℝ) := hC₀_size
  linarith

/-- **Lemma 1 (`\label{lem: linked ED}`, `main.tex:297-304`)**:
there exist universal constants `C_flow = flowRoutingConst` and `C_ED = expanderDecompConst`
such that for every `t ≥ 2` and every `n`-vertex graph `H` (`n ≥ 2`) with minimum degree at
least `δ := 4 * C_flow * t * log n / φ^2` where `φ := 1 / (2 * t * n ^ (C_ED / t) * log n)`,
`H` has a non-empty subgraph `H'` with minimum degree at least `δ' := (φ / (2 * t)) * δ` in
which every matching `M ⊆ H'` is `δ'`-routable with dilation `t` and congestion `δ' / 2`. -/
theorem exists_highMinDeg_routable_subgraph [Fintype V]
    (H : SimpleGraph V) (hn : 2 ≤ Fintype.card V) {t : ℕ} (ht : 2 ≤ t)
    (hminDeg : ∀ v : V,
      let n : ℝ := Fintype.card V
      let φ : ℝ := 1 / (2 * (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n)
      let δ : ℝ := 4 * flowRoutingConst * (t : ℝ) * Real.log n / φ ^ 2
      δ ≤ ((H.neighborSet v).ncard : ℝ)) :
    let n : ℝ := Fintype.card V
    let φ : ℝ := 1 / (2 * (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n)
    let δ : ℝ := 4 * flowRoutingConst * (t : ℝ) * Real.log n / φ ^ 2
    let δ' : ℝ := (φ / (2 * (t : ℝ))) * δ
    ∃ H' : H.Subgraph,
      H'.edgeSet.Nonempty ∧
      (∀ v : H'.verts, δ' ≤ ((H'.coe.neighborSet v).ncard : ℝ)) ∧
      (∀ [Fintype H'.verts] (M : Set (Sym2 H'.verts)), IsEdgeMatching H'.coe M →
        IsMatchingRoutable H'.coe unitLen M δ' (δ' / 2) (t : ℝ)) := by
  classical
  intro n φ δ δ'
  have hn_real : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hn_pos : 0 < n := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hδ_lt_n : δ < n := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let v₀ : V := Classical.arbitrary V
    have h1 := hminDeg v₀
    have h2 : (H.neighborSet v₀).ncard < Fintype.card V := by
      rw [ncard_neighborSet_eq_degree]
      exact H.degree_lt_card_verts v₀
    have h3 : ((H.neighborSet v₀).ncard : ℝ) < n := by dsimp only [n]; exact_mod_cast h2
    linarith
  obtain ⟨hφ_pos, hφ_lt1, hs₀_ge100, hs₀_le_t, hkey_ineq⟩ :=
    routable_param_ineq hn_real ht hδ_lt_n
  set s₀ : ℕ := min t (Nat.ceil (32 * Real.log n))
  have hδ_pos : 0 < δ := by dsimp [δ]; have := flowRoutingConst_pos; positivity
  -- Apply repaired Theorem 3 at h = 1, s = s₀, ℓ = 2.
  have hℓ2_le : (2 : ℝ) ≤ 1 / (64 * ((1 * s₀ : ℕ) : ℝ) *
      (Fintype.card V : ℝ) ^ ((32 : ℝ) / (s₀ : ℝ)) * φ * Real.log (Fintype.card V)) := by
    have hden_pos : 0 < 64 * ((1 * s₀ : ℕ) : ℝ) *
        (Fintype.card V : ℝ) ^ ((32 : ℝ) / (s₀ : ℝ)) * φ * Real.log (Fintype.card V) := by
      positivity
    rw [le_div_iff₀ hden_pos]
    have h1 : 2 * (64 * (s₀ : ℝ) * n ^ ((32 : ℝ) / (s₀ : ℝ)) * Real.log n) ≤
        2 * ((t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n) := by
      have := mul_le_mul_of_nonneg_right hkey_ineq hlogn_pos.le
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hφ_pos.le
    have hcancel : 2 * ((t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n) * φ = 1 := by
      dsimp [φ]
      have hne : 2 * (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n ≠ 0 := by
        positivity
      field_simp [hne]
    have h1s₀ : ((1 * s₀ : ℕ) : ℝ) = (s₀ : ℝ) := by simp
    rw [h1s₀]
    dsimp only [n] at hmul hcancel
    linarith
  obtain ⟨C, hC⟩ := exists_linked_expander_decomposition H (len := unitLen) (fun _ _ ↦ by simp) hn
    (le_refl 1) hs₀_ge100 hφ_pos (by norm_num : (0 : ℝ) ≤ 2) hℓ2_le
  rw [isPureLinkedExpanderDecomp_iff] at hC
  -- Step 1: |C| ≤ |E(H)| / 2 < |E(H)|, so H - C has at least one edge!
  have hC_half : C.size ≤ (H.edgeSet.ncard : ℝ) / 2 := by
    have h1 : (32 * ((1 * s₀ : ℕ) : ℝ) * n ^ ((32 : ℝ) / (s₀ : ℝ)) * Real.log n) * φ ≤ 1 / 2 := by
      have h1s₀ : ((1 * s₀ : ℕ) : ℝ) = (s₀ : ℝ) := by simp
      rw [h1s₀]
      have hle : 64 * (s₀ : ℝ) * n ^ ((32 : ℝ) / (s₀ : ℝ)) * Real.log n ≤
          (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n :=
        mul_le_mul_of_nonneg_right hkey_ineq hlogn_pos.le
      have hmul := mul_le_mul_of_nonneg_right hle hφ_pos.le
      have hR : (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n * φ = 1 / 2 := by
        dsimp [φ]
        have hne : 2 * (t : ℝ) * n ^ (expanderDecompConst / (t : ℝ)) * Real.log n ≠ 0 := by
          positivity
        field_simp [hne]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg H.edgeSet.ncard)
    have hC1 : C.size ≤
        32 * ((1 * s₀ : ℕ) : ℝ) * n ^ ((32 : ℝ) / (s₀ : ℝ)) * Real.log n * φ *
          (H.edgeSet.ncard : ℝ) := hC.2.1
    linarith
  have hE_pos : 0 < H.edgeSet.ncard := by
    have hsum_deg : (∑ v : V, ((H.neighborSet v).ncard : ℝ)) = 2 * (H.edgeSet.ncard : ℝ) := by
      have h1 : ∀ v : V, ((H.neighborSet v).ncard : ℝ) = (H.degree v : ℝ) := fun v ↦ by
        exact_mod_cast ncard_neighborSet_eq_degree H v
      simp_rw [h1]
      rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    have hge : n * δ ≤ ∑ v : V, ((H.neighborSet v).ncard : ℝ) := by
      calc n * δ = ∑ _v : V, δ := by simp [n]
        _ ≤ ∑ v : V, ((H.neighborSet v).ncard : ℝ) := Finset.sum_le_sum fun v _ ↦ hminDeg v
    have hpos_r : (0 : ℝ) < (H.edgeSet.ncard : ℝ) := by nlinarith
    exact_mod_cast hpos_r
  have hdel_ne : (H.deleteEdges C.support).edgeSet.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsupp_eq : C.support = H.edgeSet := by
      refine Set.Subset.antisymm (fun e he ↦ C.support_subset e (MovingCut.mem_support_iff.mp he))
        fun e he ↦ ?_
      by_contra hnot
      have hm : e ∈ (H.deleteEdges C.support).edgeSet := by
        rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨he, hnot⟩
      rw [hemp] at hm
      exact hm
    have hC_eq_m : C.size = (H.edgeSet.ncard : ℝ) := by
      rw [MovingCut.size_eq_sum, ← H.coe_edgeFinset, Set.ncard_coe_finset]
      have h1 : ∀ e ∈ H.edgeFinset, C.val e = 1 := fun e he ↦ by
        have hes : e ∈ C.support := hsupp_eq ▸ H.mem_edgeFinset.mp he
        rcases (MovingCut.isPure_iff.mp hC.1) e with h0 | hL
        · exact absurd h0 (MovingCut.mem_support_iff.mp hes)
        · rw [MovingCut.val_eq, hL]
          exact div_self (by exact_mod_cast (by omega : 1 * s₀ ≠ 0))
      rw [Finset.sum_congr rfl h1]
      simp
    have hE_r : (0 : ℝ) < (H.edgeSet.ncard : ℝ) := by exact_mod_cast hE_pos
    linarith
  -- Step 2: Let Hsub be the connected component of H - C containing an edge e₀ = {u₀, v₀}.
  obtain ⟨e₀, he₀⟩ := hdel_ne
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have hadj₀ : (H.deleteEdges C.support).Adj u₀ v₀ := he₀
    let comp : (H.deleteEdges C.support).ConnectedComponent :=
      (H.deleteEdges C.support).connectedComponentMk u₀
    let Hsub : H.Subgraph :=
      { verts := comp.supp
        Adj := fun u v ↦ u ∈ comp.supp ∧ v ∈ comp.supp ∧ (H.deleteEdges C.support).Adj u v
        adj_sub := fun ⟨_, _, h⟩ ↦ (SimpleGraph.deleteEdges_le C.support) h
        edge_vert := fun ⟨hu, _, _⟩ ↦ hu
        symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩ }
    have hHsub_coe : Hsub.coe = comp.toSimpleGraph := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      have hu' : u ∈ comp.supp := hu
      have hv' : v ∈ comp.supp := hv
      simp [Hsub, SimpleGraph.Subgraph.coe_adj, SimpleGraph.ConnectedComponent.toSimpleGraph,
        hu', hv']
    have hHsub_ne : Hsub.edgeSet.Nonempty := by
      have hu₀ : u₀ ∈ comp.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff comp u₀).mpr rfl
      have hv₀ : v₀ ∈ comp.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff comp v₀).mpr
        (SimpleGraph.ConnectedComponent.sound hadj₀.reachable).symm
      exact ⟨s(u₀, v₀), hu₀, hv₀, hadj₀⟩
    have hdeg_Hsub : ∀ v : Hsub.verts,
        (Hsub.coe.neighborSet v).ncard = ((H.deleteEdges C.support).neighborSet v.1).ncard := by
      intro v
      refine Set.ncard_congr (fun w _ ↦ w.1) ?_ ?_ ?_
      · intro w hw; exact hw.2.2
      · intro w₁ w₂ _ _ h; exact Subtype.ext h
      · intro w hw
        have hw_mem : w ∈ comp.supp := by
          have hreach : (H.deleteEdges C.support).Reachable v.1 w := hw.reachable
          have hv := (SimpleGraph.ConnectedComponent.mem_supp_iff comp v.1).mp v.2
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hv]
          exact (SimpleGraph.ConnectedComponent.sound hreach).symm
        exact ⟨⟨w, hw_mem⟩, ⟨v.2, hw_mem, hw⟩, rfl⟩
    -- Step 3: Minimum degree ≥ φ * δ > δ' via `linked_expander_component_minDeg`.
    have hminDeg_Hsub : ∀ v : Hsub.verts, δ' ≤ ((Hsub.coe.neighborSet v).ncard : ℝ) := by
      intro v
      have hex_nbr : ∃ u : V, (H.deleteEdges C.support).Adj v.1 u := by
        have hconn : comp.toSimpleGraph.Connected := comp.connected_toSimpleGraph
        have hu₀ : u₀ ∈ comp.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff comp u₀).mpr rfl
        have hv₀ : v₀ ∈ comp.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff comp v₀).mpr
          (SimpleGraph.ConnectedComponent.sound hadj₀.reachable).symm
        have hne_uv : u₀ ≠ v₀ := (H.deleteEdges C.support).ne_of_adj hadj₀
        have hnontriv : Nontrivial comp.supp :=
          ⟨⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, fun h ↦ hne_uv (congrArg Subtype.val h)⟩⟩
        obtain ⟨w, hne_vw⟩ := exists_ne (⟨v.1, v.2⟩ : comp.supp)
        obtain ⟨p⟩ := hconn.preconnected ⟨v.1, v.2⟩ w
        cases p with
        | nil => exact absurd rfl hne_vw
        | @cons _ z _ hadj _ => exact ⟨z.1, hadj⟩
      obtain ⟨u, huv⟩ := hex_nbr
      have hφδ_le := linked_expander_component_minDeg (by omega) hφ_pos hδ_pos
        hminDeg hC.1 hC.2.2 huv
      have hδ'_le : δ' ≤ φ * δ := by
        dsimp only [δ']
        have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        have : φ / (2 * (t : ℝ)) ≤ φ := by rw [div_le_iff₀ (by positivity)]; nlinarith
        nlinarith
      rw [hdeg_Hsub v]
      linarith
    -- Step 4: Every matching M in Hsub.coe is δ'-routable with dilation t and congestion δ' / 2.
    refine ⟨Hsub, hHsub_ne, hminDeg_Hsub, ?_⟩
    intro _ M hM
    rw [isMatchingRoutable_iff]
    intro D_M hDM
    have hδ'_nn : 0 ≤ δ' := by dsimp [δ']; positivity
    have hD_M_unit : D_M.IsUnit Hsub.coe := by
      rw [Demand.isUnit_iff]
      exact (isCapBounded_of_isMatchingDemand hM hδ'_nn hDM).mono fun v ↦ hminDeg_Hsub v
    have hD_M_len : D_M.IsHLength Hsub.coe unitLen ((1 : ℕ) : ℝ) := by
      rw [Demand.isHLength_iff]
      intro u v hpos
      by_cases hmem : s(u, v) ∈ M
      · have hadj : Hsub.coe.Adj u v := (isEdgeMatching_iff.mp hM).1 hmem
        simpa using wdist_le_walkLen unitLen (SimpleGraph.Walk.cons hadj .nil)
      · exfalso
        have h0 := (isMatchingDemand_iff.mp hDM).2 u v (Or.inl hmem)
        linarith
    have hcap_ge : ∀ w : V,
        (((H.deleteEdges C.support).neighborSet w).ncard : ℝ) ≤
          linkedDegree H (1 * s₀) C 2 w := by
      intro w
      rw [linkedDegree_eq]
      have hCw_nn : 0 ≤ C.vertexLoad w := by
        rw [MovingCut.vertexLoad_eq_sum]
        exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact C.val_nonneg e; exact le_rfl]
      linarith
    have hHsub_exp : IsLengthExpander Hsub.coe unitLen 1 s₀ φ := by
      rw [hHsub_coe]
      exact isLengthExpander_connectedComponent hcap_ge (by omega) hC.2.2 comp
    have hrout := isRoutable_of_isLengthExpander (fun _ _ ↦ by simp) (le_refl 1) (by omega)
      hφ_pos hφ_lt1 hHsub_exp hD_M_unit hD_M_len
    rw [isRoutable_iff] at hrout ⊢
    obtain ⟨F, hFcong, hFdil, hFrouted⟩ := hrout
    have hcard_le : Fintype.card Hsub.verts ≤ Fintype.card V := Fintype.card_subtype_le _
    have hcard_pos : 0 < Fintype.card Hsub.verts := by
      have hu₀ : u₀ ∈ comp.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff comp u₀).mpr rfl
      exact Fintype.card_pos_iff.mpr ⟨⟨u₀, hu₀⟩⟩
    have hlog_le : Real.log (Fintype.card Hsub.verts : ℝ) ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hcard_pos) (by dsimp only [n]; exact_mod_cast hcard_le)
    have hcong_le : flowRoutingConst * Real.log (Fintype.card Hsub.verts : ℝ) / φ ≤ δ' / 2 := by
      have hδ'_half : δ' / 2 = flowRoutingConst * Real.log n / φ := by
        dsimp only [δ', δ]
        field_simp [ht_pos.ne', hφ_pos.ne']
        ring
      rw [hδ'_half]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog_le flowRoutingConst_pos.le) hφ_pos.le
    have hdil_le : ((1 * s₀ : ℕ) : ℝ) ≤ (t : ℝ) := by
      simp only [one_mul]
      exact_mod_cast hs₀_le_t
    exact ⟨F, hFcong.mono hcong_le, hFdil.mono hdil_le, hFrouted⟩

end Papers.arxiv_2304_08892
