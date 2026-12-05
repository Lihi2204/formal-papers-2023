module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu, Cristina Maria Pacurar,
   "Some remarks on expansive mappings in metric spaces", arXiv:2307.04524,
   https://arxiv.org/abs/2307.04524, DOI: https://doi.org/10.37193/CJM.2024.03.11. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.Expansive
public import PaperLib.Topology.FixedPoint.MinExpansive

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Main Results on $(\varphi, \eta)$-Expansive Mappings

This module formalizes Section 2 of Ovidiu Popescu and Cristina Maria Păcurar,
*Some remarks on expansive mappings in metric spaces* (`arXiv:2307.04524`), in Lean with standard
axioms on top of the reusable expansive fixed-point infrastructure.

## Main declarations

- `orderedPhiExpansiveWith_iff`, `orderedPhiExpansive_iff`, `orderedPhiExpansive_iff_subtype`:
  characterizations of ordered $(\varphi, \eta)$-expansive mappings via the diagonal-excluded
  order pair set $M_0 = \{(x, z) \in M \times M : x \le z,\; d(U x, U z) > 0\}$ and via
  domain-restricted monotone controls $\varphi : (0, \infty) \to (1, \infty)$.
- `surjective_of_rightInverse`, `theorem_2_1_with`, `theorem_2_1`: ordered
  $(\varphi, \eta)$-expansive fixed-point theorem with a monotone right inverse $U^*$.
- `corollary_2_1_with`, `corollary_2_1`: continuous surjective $(\varphi, \eta)$-expansive unique
  fixed-point theorem on a nonempty complete metric space.
- `theorem_2_2_counterexample`, `not_unrepaired_theorem_2_2`: explicit complete metric
  counterexample with strictly increasing $\varphi : (0, \infty) \to (1, \infty)$ and $\eta > 1$
  disproving the unrepaired min-type $(\varphi, \eta)$-expansive fixed-point claim.
- `theorem_2_2_repaired_growth`, `theorem_2_2_repaired_theta`, `theorem_2_2_repaired_compact`:
  repaired min-type $(\varphi, \eta)$-expansive fixed-point theorems under either a polynomial lower
  growth bound $c t^r \le \varphi(t) - 1$ near $0^+$ (covering Jleli–Samet $\Theta$ controls) or
  compactness of the underlying metric space.
- `theorem_2_3_with`, `theorem_2_3`, `isPhiExpansiveWrt_iff_subtype`: common fixed-point theorem
  for weakly compatible pairs satisfying relative $(\varphi, \eta)$-expansiveness with respect to
  $V$ when $V(M) \subseteq U(M)$ and either $U(M)$ or $V(M)$ is complete.

## Source correspondence

- Source file: `main.tex` (Section 2, lines 161–422; illustrative
  Examples 2.1 and 2.2 lie outside this module).
- Definition 2.1 (lines 165–170): `orderedPhiExpansiveWith_iff`, `orderedPhiExpansive_iff`,
  `orderedPhiExpansive_iff_subtype`.
- Theorem 2.1 (`\label{Teorema1}`, lines 174–177): `theorem_2_1_with`, `theorem_2_1` (the right
  inverse identity `∀ x, U (Ustar x) = x` already witnesses surjectivity of $U$).
- Corollary 2.1 (lines 240–244): `corollary_2_1_with`, `corollary_2_1` (making the tacit
  nonemptiness of $M$ explicit).
- Theorem 2.2 (lines 294–301, equation `(*)`): `theorem_2_2_counterexample`,
  `not_unrepaired_theorem_2_2`, `theorem_2_2_repaired_growth`, `theorem_2_2_repaired_theta`,
  `theorem_2_2_repaired_compact`.
- Theorem 2.3 (`\label{Th3}`, lines 353–361, equation `(**)`): `theorem_2_3_with`,
  `theorem_2_3` (making the tacit nonemptiness of $M$ explicit and omitting the redundant global
  `CompleteSpace M` assumption, since completeness of `Set.range U` or `Set.range V` suffices).
-/

@[expose] public section

namespace Papers.arxiv_2307_04524

section OrderedPhiExpansive

open Set

/-- Characterization of ordered $(\varphi, \eta)$-expansiveness in terms of the pair set
$M_0 = \{(x, z) \in M \times M : x \le z,\; d(U x, U z) > 0\}$. -/
theorem orderedPhiExpansiveWith_iff {M : Type*} [MetricSpace M] [Preorder M]
    {φ : ℝ → ℝ} {η : ℝ} {U : M → M} :
    IsOrderedPhiExpansiveWith φ η U ↔
      (∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η ∧
        ∀ p ∈ {q : M × M | q.1 ≤ q.2 ∧ 0 < dist (U q.1) (U q.2)},
          (φ (dist p.1 p.2)) ^ η ≤ φ (dist (U p.1) (U p.2)) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ hp ↦
      h.2.2.2 _ _ hp.1 (dist_pos.mpr (ne_of_apply_ne U (dist_pos.mp hp.2))) hp.2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun x z hxz _ hpos ↦ h4 (x, z) ⟨hxz, hpos⟩⟩⟩

/-- Characterization of existential ordered $\varphi$-expansiveness via the pair set
$M_0 = \{(x, z) \in M \times M : x \le z,\; d(U x, U z) > 0\}$. -/
theorem orderedPhiExpansive_iff {M : Type*} [MetricSpace M] [Preorder M] {U : M → M} :
    IsOrderedPhiExpansive U ↔
      ∃ (φ : ℝ → ℝ) (η : ℝ),
        (∀ t > 0, 1 < φ t) ∧ MonotoneOn φ (Ioi 0) ∧ 1 < η ∧
          ∀ p ∈ {q : M × M | q.1 ≤ q.2 ∧ 0 < dist (U q.1) (U q.2)},
            (φ (dist p.1 p.2)) ^ η ≤ φ (dist (U p.1) (U p.2)) := by
  rw [isOrderedPhiExpansive_iff]
  exact ⟨fun ⟨φ, η, h⟩ ↦ ⟨φ, η, orderedPhiExpansiveWith_iff.mp h⟩,
    fun ⟨φ, η, h⟩ ↦ ⟨φ, η, orderedPhiExpansiveWith_iff.mpr h⟩⟩

/-- Equivalence between `IsOrderedPhiExpansive` and the domain-restricted formulation using a
monotone control function $\varphi : (0, \infty) \to (1, \infty)$ on a metric space. -/
theorem orderedPhiExpansive_iff_subtype {M : Type*} [MetricSpace M] [Preorder M] {U : M → M} :
    IsOrderedPhiExpansive U ↔
      ∃ (φ : Ioi (0 : ℝ) → Ioi (1 : ℝ)) (η : ℝ),
        Monotone φ ∧ 1 < η ∧
          ∀ (p : M × M) (hp : p ∈ {q : M × M | q.1 ≤ q.2 ∧ 0 < dist (U q.1) (U q.2)}),
            ∃ hxz : 0 < dist p.1 p.2,
              ((φ ⟨dist p.1 p.2, hxz⟩ : ℝ)) ^ η ≤
                (φ ⟨dist (U p.1) (U p.2), hp.2⟩ : ℝ) := by
  classical
  constructor
  · intro h
    obtain ⟨φ, η, hgt, hmono, hη, hineq⟩ := orderedPhiExpansive_iff.mp h
    refine ⟨fun t ↦ ⟨φ t.1, hgt t.1 t.2⟩, η, fun a b hab ↦ ?_, hη, fun p hp ↦ ?_⟩
    · exact Subtype.coe_le_coe.mp (hmono a.2 b.2 hab)
    · exact ⟨dist_pos.mpr (ne_of_apply_ne U (dist_pos.mp hp.2)), hineq p hp⟩
  · rintro ⟨φ, η, hmono, hη, hineq⟩
    let ψ : ℝ → ℝ := fun t ↦ if ht : 0 < t then (φ ⟨t, ht⟩ : ℝ) else 2
    have hψ : ∀ {t : ℝ} (ht : 0 < t), ψ t = (φ ⟨t, ht⟩ : ℝ) := fun ht ↦ by
      dsimp only [ψ]; split_ifs; rfl
    refine orderedPhiExpansive_iff.mpr ⟨ψ, η, fun t ht ↦ ?_, ?_, hη, fun p hp ↦ ?_⟩
    · rw [hψ ht]
      exact (φ ⟨t, ht⟩).2
    · intro a ha b hb hab
      rw [hψ ha, hψ hb]
      exact Subtype.coe_le_coe.mpr (hmono hab)
    · obtain ⟨hxz, hle⟩ := hineq p hp
      rw [hψ hxz, hψ hp.2]
      exact hle

end OrderedPhiExpansive

section Theorem21AndCorollary21

open Function

/-- Any mapping possessing a right inverse $U^*$ is surjective. -/
theorem surjective_of_rightInverse {M : Type*} {U Ustar : M → M}
    (hinv : ∀ x, U (Ustar x) = x) : Surjective U :=
  fun x ↦ ⟨Ustar x, hinv x⟩

/-- Ordered $(\varphi, \eta)$-expansive fixed-point theorem with explicit control $\varphi$ and
exponent $\eta > 1$. -/
theorem theorem_2_1_with {M : Type*} [MetricSpace M] [CompleteSpace M] [PartialOrder M]
    (U : M → M) (φ : ℝ → ℝ) (η : ℝ) (hU : IsOrderedPhiExpansiveWith φ η U)
    (Ustar : M → M) (hinv : ∀ x, U (Ustar x) = x) (hmono : Monotone Ustar)
    (hx₀ : ∃ x₀ : M, x₀ ≤ Ustar x₀) (hreg : Continuous U ∨ IsRegularOrderedSpace M) :
    ∃ p : M, IsFixedPt U p := by
  obtain ⟨x₀, hx⟩ := hx₀
  exact hU.exists_fixedPt Ustar hinv hmono x₀ hx hreg

/-- Ordered $\varphi$-expansive fixed-point theorem on a complete partially ordered metric space
admitting a monotone right inverse $U^*$ with $x_0 \le U^*(x_0)$ when $U$ is continuous or $M$
is regularly ordered. -/
theorem theorem_2_1 {M : Type*} [MetricSpace M] [CompleteSpace M] [PartialOrder M]
    (U : M → M) (hU : IsOrderedPhiExpansive U)
    (Ustar : M → M) (hinv : ∀ x, U (Ustar x) = x) (hmono : Monotone Ustar)
    (hx₀ : ∃ x₀ : M, x₀ ≤ Ustar x₀) (hreg : Continuous U ∨ IsRegularOrderedSpace M) :
    ∃ p : M, IsFixedPt U p := by
  obtain ⟨x₀, hx⟩ := hx₀
  exact hU.exists_fixedPt Ustar hinv hmono x₀ hx hreg

/-- Continuous surjective $(\varphi, \eta)$-expansive unique fixed-point theorem with explicit
control $\varphi$ and exponent $\eta > 1$. -/
theorem corollary_2_1_with {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    (U : M → M) (φ : ℝ → ℝ) (η : ℝ) (hcont : Continuous U) (hsurj : Surjective U)
    (hU : IsPhiExpansiveWith φ η U) :
    ∃! p : M, IsFixedPt U p :=
  hU.existsUnique_fixedPt hcont hsurj

/-- Continuous surjective $\varphi$-expansive unique fixed-point theorem on a nonempty complete
metric space. -/
theorem corollary_2_1 {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    (U : M → M) (hcont : Continuous U) (hsurj : Function.Surjective U)
    (hU : IsPhiExpansive U) :
    ∃! p : M, IsFixedPt U p :=
  hU.existsUnique_fixedPt hcont hsurj

end Theorem21AndCorollary21

section MinPhiExpansiveSection

open Set Function

private lemma ceSeq_nat (n : ℕ) :
    minPhiExpansiveCounterexampleSeq (n : ℤ) =
      ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 2) := by
  simp [minPhiExpansiveCounterexampleSeq]

private lemma ceSeq_neg_succ (m : ℕ) :
    minPhiExpansiveCounterexampleSeq (-(m + 1 : ℤ)) =
      -((((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) / 2) := by
  have hneg : ¬ (0 : ℤ) ≤ -(m + 1 : ℤ) := by omega
  have hto : (-(-(m + 1 : ℤ))).toNat = m + 1 := by omega
  rw [minPhiExpansiveCounterexampleSeq, ite_eq_right_iff.mpr fun h ↦ absurd h hneg, hto]

private noncomputable def ceGap (k : ℤ) : ℝ :=
  if 0 < k then 1 / ((k : ℝ) + 1) else 1 + (-k : ℝ)

private lemma ceGap_pos (k : ℤ) : 0 < ceGap k := by
  unfold ceGap
  split_ifs with hk
  · exact one_div_pos.mpr (by exact_mod_cast (by omega : (0 : ℤ) < k + 1))
  · have hnn : (0 : ℝ) ≤ (-k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ -k)
    linarith

private lemma ceGap_antitone : Antitone ceGap := by
  refine antitone_int_of_succ_le fun k ↦ ?_
  unfold ceGap
  split_ifs with h1 h2 h2
  · exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : (0 : ℤ) < k + 1))
      (by push_cast; linarith)
  · have hk0 : k = 0 := by omega
    subst hk0; norm_num
  · exfalso; omega
  · push_cast; linarith

private lemma ceSeq_step (k : ℤ) :
    minPhiExpansiveCounterexampleSeq k - minPhiExpansiveCounterexampleSeq (k - 1) =
      ceGap k := by
  rcases le_or_gt 1 k with hk | hk
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n + 1 : ℤ) := ⟨(k - 1).toNat, by omega⟩
    subst hn
    rw [show (n + 1 : ℤ) - 1 = (n : ℤ) by ring, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by omega,
      ceSeq_nat, ceSeq_nat, Finset.sum_range_succ, ceGap,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (0 : ℤ) < (n + 1 : ℕ)) h]
    push_cast; ring
  · rcases eq_or_lt_of_le (by omega : k ≤ 0) with rfl | hk_neg
    · have h0 : minPhiExpansiveCounterexampleSeq 0 = 0 := by simpa using ceSeq_nat 0
      have hm1 : minPhiExpansiveCounterexampleSeq (-1) = -1 := by simpa using ceSeq_neg_succ 0
      rw [show (0 : ℤ) - 1 = -1 by norm_num, h0, hm1]; norm_num [ceGap]
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m + 1 : ℤ) := ⟨(-k - 1).toNat, by omega⟩
      subst hm
      rw [show -(m + 1 : ℤ) - 1 = -((m + 1 : ℕ) + 1 : ℤ) by push_cast; ring,
        ceSeq_neg_succ, ceSeq_neg_succ, ceGap, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      push_cast; ring

private noncomputable def cePt (k : ℤ) : minPhiExpansiveCounterexampleSet :=
  ⟨minPhiExpansiveCounterexampleSeq k, mem_range_self k⟩

private lemma ceMap_seq (k : ℤ) :
    minPhiExpansiveCounterexampleMap (cePt k) = cePt (k - 1) :=
  Subtype.ext (minPhiExpansiveCounterexampleMap_apply_seq k)

private noncomputable def cePhi (t : ℝ) : ℝ :=
  Real.exp (if t ≤ 1 then Real.exp (2 - 1 / t) else Real.exp t)

private lemma one_lt_cePhi (t : ℝ) : 1 < cePhi t := by
  rw [cePhi, Real.one_lt_exp_iff]
  split_ifs <;> exact Real.exp_pos _

private lemma strictMonoOn_cePhi : StrictMonoOn cePhi (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  rw [cePhi, cePhi, Real.exp_lt_exp]
  split_ifs with ha1 hb1 hb1
  · exact Real.exp_lt_exp.mpr (by linarith [one_div_lt_one_div_of_lt ha hab])
  · exact Real.exp_lt_exp.mpr (by linarith [one_div_le_one_div_of_le ha ha1])
  · exact absurd (hab.le.trans hb1) ha1
  · exact Real.exp_lt_exp.mpr hab

private lemma cePhi_gap_ineq (k : ℤ) :
    (cePhi (ceGap k)) ^ (2 : ℝ) ≤ cePhi (ceGap (k - 1)) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [cePhi, cePhi, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm, Real.exp_le_exp]
  rcases le_or_gt 1 k with hk | hk
  · have hk_pos : (0 : ℤ) < k := by omega
    have hgk_le : ceGap k ≤ 1 := by
      simp only [ceGap, hk_pos, ↓reduceIte]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact (div_le_one (by linarith)).mpr (by linarith)
    have hgp_le : ceGap (k - 1) ≤ 1 := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · norm_num [ceGap]
      · simp only [ceGap, show (0 : ℤ) < k - 1 by omega, ↓reduceIte]
        have hk0 : (0 : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k - 1)
        exact (div_le_one (by linarith)).mpr (by linarith)
    simp only [hgk_le, hgp_le, ↓reduceIte]
    have hg_eq : 1 / ceGap (k - 1) + 1 = 1 / ceGap k := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · norm_num [ceGap]
      · simp only [ceGap, hk_pos, show (0 : ℤ) < k - 1 by omega, ↓reduceIte, one_div_one_div]
        push_cast; ring
    have hmul : 2 * Real.exp (2 - 1 / ceGap k) ≤ Real.exp 1 * Real.exp (2 - 1 / ceGap k) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    rwa [← Real.exp_add, show 1 + (2 - 1 / ceGap k) = 2 - 1 / ceGap (k - 1) by linarith] at hmul
  · have hgk_ge : 1 ≤ ceGap k := by
      simp only [ceGap, show ¬ (0 : ℤ) < k by omega, ↓reduceIte]
      have : (0 : ℝ) ≤ (-k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ -k)
      linarith
    have hgp_gt : 1 < ceGap (k - 1) := by
      simp only [ceGap, show ¬ (0 : ℤ) < k - 1 by omega, ↓reduceIte]
      have : (1 : ℝ) ≤ (-(k - 1) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ -(k - 1))
      push_cast at *; linarith
    have hgp_not : ¬ ceGap (k - 1) ≤ 1 := not_le.mpr hgp_gt
    have hg_succ : ceGap k + 1 = ceGap (k - 1) := by
      simp only [ceGap, show ¬ (0 : ℤ) < k by omega,
        show ¬ (0 : ℤ) < k - 1 by omega, ↓reduceIte]
      push_cast; ring
    have hexp_k : (if ceGap k ≤ 1 then Real.exp (2 - 1 / ceGap k) else Real.exp (ceGap k)) =
        Real.exp (ceGap k) := by
      split_ifs with hle
      · rw [le_antisymm hle hgk_ge]; norm_num
      · rfl
    rw [hexp_k]; simp only [hgp_not, ↓reduceIte]
    have hmul : 2 * Real.exp (ceGap k) ≤ Real.exp 1 * Real.exp (ceGap k) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    rwa [← Real.exp_add, add_comm 1 (ceGap k), hg_succ] at hmul

private lemma ce_ineq_lt {i j : ℤ} (hij : i < j) :
    (cePhi (min (dist (cePt i) (cePt j))
      (min (dist (cePt i) (minPhiExpansiveCounterexampleMap (cePt i)))
        (dist (cePt j) (minPhiExpansiveCounterexampleMap (cePt j)))))) ^ (2 : ℝ) ≤
      cePhi (dist (minPhiExpansiveCounterexampleMap (cePt i))
        (minPhiExpansiveCounterexampleMap (cePt j))) := by
  rw [ceMap_seq, ceMap_seq]
  have hsi : dist (cePt i) (cePt (i - 1)) = ceGap i := by
    rw [cePt, cePt, Subtype.dist_eq, Real.dist_eq, abs_of_pos (by
      rw [ceSeq_step]; exact ceGap_pos i), ceSeq_step]
  have hsj : dist (cePt j) (cePt (j - 1)) = ceGap j := by
    rw [cePt, cePt, Subtype.dist_eq, Real.dist_eq, abs_of_pos (by
      rw [ceSeq_step]; exact ceGap_pos j), ceSeq_step]
  have hij_dist : ceGap j ≤ dist (cePt i) (cePt j) := by
    rw [cePt, cePt, Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr
      (strictMono_minPhiExpansiveCounterexampleSeq hij)), ← ceSeq_step]
    linarith [strictMono_minPhiExpansiveCounterexampleSeq.monotone (by omega : i ≤ j - 1)]
  have hmin_eq : min (dist (cePt i) (cePt j))
      (min (dist (cePt i) (cePt (i - 1))) (dist (cePt j) (cePt (j - 1)))) = ceGap j := by
    rw [hsi, hsj, min_eq_right (ceGap_antitone hij.le), min_eq_right hij_dist]
  have hU_ge : ceGap (j - 1) ≤ dist (cePt (i - 1)) (cePt (j - 1)) := by
    rw [cePt, cePt, Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr
      (strictMono_minPhiExpansiveCounterexampleSeq (by omega : i - 1 < j - 1))), ← ceSeq_step]
    linarith [strictMono_minPhiExpansiveCounterexampleSeq.monotone (by omega : i - 1 ≤ j - 1 - 1)]
  rw [hmin_eq]
  exact (cePhi_gap_ineq j).trans
    (strictMonoOn_cePhi.monotoneOn (ceGap_pos (j - 1))
      (lt_of_lt_of_le (ceGap_pos (j - 1)) hU_ge) hU_ge)

/-- Explicit fixed-point-free complete metric counterexample to the unrepaired min-type
$(\varphi, \eta)$-expansive fixed-point claim, with strictly increasing
$\varphi : (0, \infty) \to (1, \infty)$ and $\eta > 1$. -/
theorem theorem_2_2_counterexample :
    ∃ (X : Type) (m : MetricSpace X) (φ : ℝ → ℝ) (η : ℝ) (U : X → X),
      @CompleteSpace X m.toUniformSpace ∧ Nonempty X ∧
        (∀ t > 0, 1 < φ t) ∧ StrictMonoOn φ (Ioi 0) ∧ 1 < η ∧
        Continuous U ∧ Surjective U ∧
        (∀ x z : X, x ∉ fixedPoints U → z ∉ fixedPoints U → U x ≠ U z →
          (φ (min (@dist X m.toDist x z)
            (min (@dist X m.toDist x (U x)) (@dist X m.toDist z (U z))))) ^ η ≤
            φ (@dist X m.toDist (U x) (U z))) ∧
        ∀ p : X, ¬ IsFixedPt U p := by
  refine ⟨minPhiExpansiveCounterexampleSet, inferInstance, cePhi, 2,
    minPhiExpansiveCounterexampleMap, inferInstance, inferInstance,
    fun t _ ↦ one_lt_cePhi t, strictMonoOn_cePhi, one_lt_two, ?_, ?_, ?_, ?_⟩
  · have := discreteTopology_minPhiExpansiveCounterexampleSet
    exact continuous_of_discreteTopology
  · rintro ⟨_, k, rfl⟩
    exact ⟨cePt (k + 1), by rw [ceMap_seq]; simp [cePt]⟩
  · intro x z _ _ hne
    rcases x with ⟨_, i, rfl⟩
    rcases z with ⟨_, j, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact ce_ineq_lt hij
    · exact absurd rfl hne
    · have hres := ce_ineq_lt hij
      change (cePhi (min (dist (cePt j) (cePt i))
        (min (dist (cePt j) (minPhiExpansiveCounterexampleMap (cePt j)))
          (dist (cePt i) (minPhiExpansiveCounterexampleMap (cePt i)))))) ^ (2 : ℝ) ≤
        cePhi (dist (minPhiExpansiveCounterexampleMap (cePt j))
          (minPhiExpansiveCounterexampleMap (cePt i))) at hres
      rwa [dist_comm (cePt j) (cePt i), min_comm (dist (cePt j) _),
        dist_comm (minPhiExpansiveCounterexampleMap (cePt j)) _] at hres
  · rintro ⟨_, k, rfl⟩ hp
    change minPhiExpansiveCounterexampleMap (cePt k) = cePt k at hp
    rw [ceMap_seq, cePt, cePt, Subtype.ext_iff] at hp
    exact (strictMono_minPhiExpansiveCounterexampleSeq (by omega : k - 1 < k)).ne hp

/-- Negation of the unrepaired min-type $(\varphi, \eta)$-expansive fixed-point statement,
derived from `theorem_2_2_counterexample`. -/
theorem not_unrepaired_theorem_2_2 :
    ¬ (∀ (M : Type) [MetricSpace M] [CompleteSpace M] [Nonempty M]
        (φ : ℝ → ℝ) (η : ℝ) (U : M → M),
        (∀ t > 0, 1 < φ t) → MonotoneOn φ (Ioi 0) → 1 < η →
        Continuous U → Surjective U →
        (∀ x z : M, x ∉ fixedPoints U → z ∉ fixedPoints U → U x ≠ U z →
          (φ (min (dist x z) (min (dist x (U x)) (dist z (U z))))) ^ η ≤
            φ (dist (U x) (U z))) →
        ∃ p : M, IsFixedPt U p) := by
  intro h
  obtain ⟨M, m, φ, η, U, hcomp, hne, hgt, hstrict, hη, hcont, hsurj, hineq, hnofix⟩ :=
    theorem_2_2_counterexample
  obtain ⟨p, hp⟩ := @h M m hcomp hne φ η U hgt hstrict.monotoneOn hη hcont hsurj hineq
  exact hnofix p hp

/-- Repaired min-type $(\varphi, \eta)$-expansive fixed-point theorem under a lower polynomial
growth bound $c t^r \le \varphi(t) - 1$ near $0^+$. -/
theorem theorem_2_2_repaired_growth {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    (U : M → M) (φ : ℝ → ℝ) (η : ℝ)
    (hφ_gt : ∀ t > 0, 1 < φ t) (hφ_mono : MonotoneOn φ (Ioi 0)) (hη : 1 < η)
    (hgrowth : ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ t ∈ Ioo (0 : ℝ) δ, c * t ^ r ≤ φ t - 1)
    (hcont : Continuous U) (hsurj : Surjective U)
    (hmin : ∀ x z : M, x ∉ fixedPoints U → z ∉ fixedPoints U → U x ≠ U z →
      (φ (min (dist x z) (min (dist x (U x)) (dist z (U z))))) ^ η ≤ φ (dist (U x) (U z))) :
    ∃ p : M, IsFixedPt U p :=
  exists_fixedPt_of_min_phi_expansive_growth hφ_gt hφ_mono hη hgrowth hcont hsurj
    fun x z hx hz hU _ ↦ hmin x z hx hz hU

/-- Repaired min-type $(\theta, \eta)$-expansive fixed-point theorem when $\theta$ belongs to the
Jleli–Samet class $\Theta$. -/
theorem theorem_2_2_repaired_theta {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    (U : M → M) (θ : ℝ → ℝ) (η : ℝ) (hθ : IsJleliSametTheta θ) (hη : 1 < η)
    (hcont : Continuous U) (hsurj : Surjective U)
    (hmin : ∀ x z : M, x ∉ fixedPoints U → z ∉ fixedPoints U → U x ≠ U z →
      (θ (min (dist x z) (min (dist x (U x)) (dist z (U z))))) ^ η ≤ θ (dist (U x) (U z))) :
    ∃ p : M, IsFixedPt U p := by
  obtain ⟨r, hr, c, hc, δ, hδ, hgr⟩ := hθ.exists_lower_poly_bound
  exact theorem_2_2_repaired_growth U θ η (fun _ ht ↦ hθ.one_lt ht) hθ.monotoneOn hη
    ⟨r, hr.1, c, hc, δ, hδ, hgr⟩ hcont hsurj hmin

/-- Repaired min-type $(\varphi, \eta)$-expansive fixed-point theorem on a nonempty compact metric
space without growth hypotheses on $\varphi$. -/
theorem theorem_2_2_repaired_compact {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M]
    (U : M → M) (φ : ℝ → ℝ) (η : ℝ)
    (hφ_gt : ∀ t > 0, 1 < φ t) (hφ_mono : MonotoneOn φ (Ioi 0)) (hη : 1 < η)
    (hcont : Continuous U) (hsurj : Surjective U)
    (hmin : ∀ x z : M, x ∉ fixedPoints U → z ∉ fixedPoints U → U x ≠ U z →
      (φ (min (dist x z) (min (dist x (U x)) (dist z (U z))))) ^ η ≤ φ (dist (U x) (U z))) :
    ∃ p : M, IsFixedPt U p :=
  exists_fixedPt_of_min_phi_expansive_compact hφ_gt hφ_mono hη hcont hsurj
    fun x z hx hz hU _ ↦ hmin x z hx hz hU

end MinPhiExpansiveSection

section CommonFixedPoint

open Set Function

/-- Relative $(\varphi, \eta)$-expansiveness of $U$ with respect to $V$ is equivalent to the
domain-restricted inequality for a monotone control $\varphi : (0, \infty) \to (1, \infty)$. -/
theorem isPhiExpansiveWrt_iff_subtype {M : Type*} [MetricSpace M] {U V : M → M} :
    IsPhiExpansiveWrt U V ↔
      ∃ (φ : Ioi (0 : ℝ) → Ioi (1 : ℝ)) (η : ℝ),
        Monotone φ ∧ 1 < η ∧
          ∀ (x z : M) (hV : V x ≠ V z),
            ∃ hU : 0 < dist (U x) (U z),
              ((φ ⟨dist (V x) (V z), dist_pos.mpr hV⟩ : ℝ)) ^ η ≤
                (φ ⟨dist (U x) (U z), hU⟩ : ℝ) := by
  classical
  constructor
  · rintro ⟨φ, η, hgt, hmono, hη, hineq⟩
    refine ⟨fun t ↦ ⟨φ t.1, hgt t.1 t.2⟩, η, fun a b hab ↦ ?_, hη, fun x z hV ↦ ?_⟩
    · exact Subtype.coe_le_coe.mp (hmono a.2 b.2 hab)
    · obtain ⟨hU, hle⟩ := hineq x z (dist_pos.mpr hV)
      exact ⟨hU, hle⟩
  · rintro ⟨φ, η, hmono, hη, hineq⟩
    let ψ : ℝ → ℝ := fun t ↦ if ht : 0 < t then (φ ⟨t, ht⟩ : ℝ) else 2
    have hψ : ∀ {t : ℝ} (ht : 0 < t), ψ t = (φ ⟨t, ht⟩ : ℝ) := fun ht ↦ by
      dsimp only [ψ]; split_ifs; rfl
    refine ⟨ψ, η, fun t ht ↦ ?_, ?_, hη, fun x z hV ↦ ?_⟩
    · rw [hψ ht]
      exact (φ ⟨t, ht⟩).2
    · intro a ha b hb hab
      rw [hψ ha, hψ hb]
      exact Subtype.coe_le_coe.mpr (hmono hab)
    · obtain ⟨hU, hle⟩ := hineq x z (dist_pos.mp hV)
      refine ⟨hU, ?_⟩
      rw [hψ hV, hψ hU]
      exact hle

/-- Common fixed-point theorem for weakly compatible pairs with explicit control $\varphi$ and
exponent $\eta > 1$. Global completeness of $M$ is not required beyond completeness of
`Set.range U` or `Set.range V`. -/
theorem theorem_2_3_with {M : Type*} [MetricSpace M] [Nonempty M]
    (U V : M → M) (φ : ℝ → ℝ) (η : ℝ)
    (hcompat : WeaklyCompatible U V)
    (hrange : range V ⊆ range U)
    (hUV : IsPhiExpansiveWrtWith φ η U V)
    (hcomp : IsComplete (range U) ∨ IsComplete (range V)) :
    ∃! p : M, U p = p ∧ V p = p :=
  hUV.existsUnique_commonFixedPt hcompat hrange hcomp

/-- Common fixed-point theorem for weakly compatible pairs satisfying relative
$\varphi$-expansiveness with respect to $V$, when $V(M) \subseteq U(M)$ and at least one of
$U(M)$ or $V(M)$ is complete. -/
theorem theorem_2_3 {M : Type*} [MetricSpace M] [Nonempty M]
    (U V : M → M)
    (hcompat : WeaklyCompatible U V)
    (hrange : range V ⊆ range U)
    (hUV : IsPhiExpansiveWrt U V)
    (hcomp : IsComplete (range U) ∨ IsComplete (range V)) :
    ∃! p : M, U p = p ∧ V p = p :=
  hUV.existsUnique_commonFixedPt hcompat hrange hcomp

end CommonFixedPoint

end Papers.arxiv_2307_04524
