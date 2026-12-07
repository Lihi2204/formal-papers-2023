module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, Moitrish Majumdar, Stefano Ruffo,
   Yuzuru Sato, Christian Beck, Rainer Klages, "Transition to anomalous dynamics in a simple
   random map", arXiv:2308.09269 (v2), https://arxiv.org/abs/2308.09269, DOI:
   https://doi.org/10.1063/5.0176310. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09269.Basic
public import Papers.arxiv_2308_09269.InvariantDensity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pelikan Random Dynamical System: Compiling Counterexamples and Repairs for Source Discrepancies

Formal counterexamples and sharp repairs under standard Lean axioms for the two compiled
mathematical discrepancies in `arXiv:2308.09269v2` (`rds_arxiv.tex`):

1. **Table I boundary unboundedness at $p = 2 / 3$** (`\label{table:dyn}`, `rds_arxiv.tex:634`):
   Table I classifies the range $1 > p \ge 2/3$ as having a "bounded and normalisable" invariant
   density. At the lower endpoint $p = 2 / 3$, the invariant density $\rho_{2/3}$ is indeed a
   normalizable Perron–Frobenius fixed point of total mass $1$, yet its dyadic amplitudes grow
   linearly as $a_n = (n + 1) / 2$ along the dyadic midpoints $3 / 2^{n+2} \in (0, 1)$, so
   $\rho_{2/3}$ is unbounded above on $(0, 1)$. Boundedness holds strictly on $(2/3, 1]$.
2. **Appendix B spurious $(s - 1)$ normalization factor** (`\label{appendix-convexity}`,
   `rds_arxiv.tex:1189-1201`): for symmetric slopes $s_1 = s = 1 / s_2 > 1$, the normalization
   calculation introduces a spurious factor $(s - 1)$ in $a_0$, $a_n$, and $A_s(p)$. Consequently,
   the paper's subinterval masses sum to $s - 1$ rather than $1$ whenever $s \neq 2$ (for
   instance, summing to $2 \neq 1$ at $s = 3, p = 1$), whereas dropping the spurious $(s - 1)$
   factor restores the unit normalization $\sum_{n=0}^\infty r_n = 1$.

## Main declarations

- `Papers.arxiv_2308_09269.pelikanDensity_two_thirds_dyadicMidpoint`,
  `Papers.arxiv_2308_09269.pelikanDensity_two_thirds_unbounded_witness`,
  `Papers.arxiv_2308_09269.pelikanDensity_bddAbove_of_mem_Ioc`,
  `Papers.arxiv_2308_09269.errata_table1_two_thirds_unbounded`: explicit witness and sharp
  $(2/3, 1]$ boundedness repair for Table I at $p = 2 / 3$.
- `Papers.arxiv_2308_09269.paperUnnormGenAmplitude`,
  `Papers.arxiv_2308_09269.paperUnnormGenMass`,
  `Papers.arxiv_2308_09269.paperUnnormGenA`,
  `Papers.arxiv_2308_09269.hasSum_paperUnnormGenMass`,
  `Papers.arxiv_2308_09269.errata_appendixB_unnormalized_mass`: unnormalized Appendix B
  formulas, exact mass sum $s - 1$, concrete $s = 3, p = 1$ counterexample ($2 \neq 1$), and
  repaired normalization via `genMass`.

## Source correspondence

- `rds_arxiv.tex:634` (`Table I`): boundary classification at $p = 2 / 3$.
- `rds_arxiv.tex:1189-1201` (`Appendix B`): normalization and
  closed-form amplitudes for general symmetric slopes $s_1 = s = 1 / s_2$.
-/

public section

namespace Papers.arxiv_2308_09269

open scoped BigOperators
open Set

noncomputable section

/-! ### Discrepancy 1: Table I boundary unboundedness at `p = 2 / 3` -/

/-- Explicit dyadic-midpoint evaluation witnessing unboundedness of $\rho_{2/3}$ on $(0, 1)$:
each midpoint $3 / 2^{n+2} \in (0, 1)$ has density value $(n + 1) / 2$. -/
theorem pelikanDensity_two_thirds_dyadicMidpoint (n : ℕ) :
    dyadicMidpoint n ∈ Ioo (0 : ℝ) 1 ∧
      pelikanDensity (2 / 3) (dyadicMidpoint n) = (n + 1 : ℝ) / 2 := by
  refine ⟨dyadicInterval_subset_Ioo n (dyadicMidpoint_mem n), ?_⟩
  rw [pelikanDensity_eq_of_mem (dyadicMidpoint_mem n), pelikanAmplitude_two_thirds]

/-- For every real bound $M$, there is an explicit point $3 / 2^{n+2} \in (0, 1)$ where
$\rho_{2/3}$ strictly exceeds $M$. -/
theorem pelikanDensity_two_thirds_unbounded_witness (M : ℝ) :
    ∃ n : ℕ, dyadicMidpoint n ∈ Ioo (0 : ℝ) 1 ∧
      M < pelikanDensity (2 / 3) (dyadicMidpoint n) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
  refine ⟨n, (pelikanDensity_two_thirds_dyadicMidpoint n).1, ?_⟩
  rw [(pelikanDensity_two_thirds_dyadicMidpoint n).2]
  linarith

/-- At $p = 2 / 3$, $\rho_{2/3}$ is a genuine non-negative Perron–Frobenius fixed point on
$(0, 1)$. -/
theorem pelikanDensity_two_thirds_invariant {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ pelikanDensity (2 / 3) x ∧
      pelikanTransferOp (2 / 3) (pelikanDensity (2 / 3)) x = pelikanDensity (2 / 3) x :=
  ⟨pelikanDensity_nonneg (by norm_num) (by norm_num) x,
    pelikanTransferOp_pelikanDensity (by norm_num) hx⟩

/-- Sharp upper bound establishing boundedness of $\rho_p$ on $(0, 1)$ throughout the half-open
chaotic regime $2 / 3 < p \le 1$ (repairing the closed endpoint $p \ge 2 / 3$ in Table I). -/
theorem pelikanDensity_bddAbove_of_mem_Ioc {p : ℝ} (hp : p ∈ Ioc (2 / 3 : ℝ) 1) :
    BddAbove (pelikanDensity p '' Ioo (0 : ℝ) 1) :=
  ⟨(2 * p - 1) / (3 * p - 2), by
    rintro _ ⟨x, hx, rfl⟩
    exact pelikanDensity_le_coarseA hp.1 hp.2 hx⟩

/-- Counterexample and sharp repair for Table I (`\label{table:dyn}`, `rds_arxiv.tex:634`):
at the boundary $p = 2/3 \in (1/2, 1]$, the invariant density $\rho_{2/3}$ has total mass $1$
but evaluates to $(n + 1) / 2$ at the dyadic midpoints $3 / 2^{n+2} \in (0, 1)$, so it is not
bounded above on $(0, 1)$; boundedness holds strictly on $(2/3, 1]$. -/
theorem errata_table1_two_thirds_unbounded :
    (2 / 3 : ℝ) ∈ Ioc (1 / 2) 1 ∧
      (∑' n : ℕ, pelikanMass (2 / 3) n = 1) ∧
      (∀ n : ℕ, dyadicMidpoint n ∈ Ioo (0 : ℝ) 1 ∧
        pelikanDensity (2 / 3) (dyadicMidpoint n) = (n + 1 : ℝ) / 2) ∧
      ¬ BddAbove (pelikanDensity (2 / 3) '' Ioo (0 : ℝ) 1) ∧
      (∀ p ∈ Ioc (2 / 3 : ℝ) 1, BddAbove (pelikanDensity p '' Ioo (0 : ℝ) 1)) :=
  ⟨⟨by norm_num, by norm_num⟩,
    tsum_pelikanMass_eq_one (by norm_num) (by norm_num),
    pelikanDensity_two_thirds_dyadicMidpoint,
    not_bddAbove_pelikanDensity (by norm_num) le_rfl,
    fun _ hp ↦ pelikanDensity_bddAbove_of_mem_Ioc hp⟩

/-! ### Discrepancy 2: Appendix B spurious `(s - 1)` normalization factor -/

/-- Appendix B unnormalized density amplitude $a_n^{\mathrm{paper}}$ carrying the spurious
factor $(s - 1)$ (`rds_arxiv.tex:1191-1193`). -/
def paperUnnormGenAmplitude (s p : ℝ) (n : ℕ) : ℝ :=
  ((s - 1) * (2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j

lemma paperUnnormGenAmplitude_def (s p : ℝ) (n : ℕ) :
    paperUnnormGenAmplitude s p n =
      ((s - 1) * (2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j := by
  unfold paperUnnormGenAmplitude; rfl

@[simp]
lemma paperUnnormGenAmplitude_apply (s p : ℝ) (n : ℕ) :
    paperUnnormGenAmplitude s p n =
      ((s - 1) * (2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j := by
  unfold paperUnnormGenAmplitude; rfl

/-- Appendix B subinterval mass $r_n^{\mathrm{paper}} = \frac{s - 1}{s^{n+1}} a_n^{\mathrm{paper}}$
carrying the spurious factor $(s - 1)$ (`rds_arxiv.tex:1189-1193`). -/
def paperUnnormGenMass (s p : ℝ) (n : ℕ) : ℝ :=
  ((s - 1) / s ^ (n + 1)) *
    (((s - 1) * (2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j)

lemma paperUnnormGenMass_def (s p : ℝ) (n : ℕ) :
    paperUnnormGenMass s p n =
      ((s - 1) / s ^ (n + 1)) *
        (((s - 1) * (2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j) := by
  unfold paperUnnormGenMass; rfl

@[simp]
lemma paperUnnormGenMass_apply (s p : ℝ) (n : ℕ) :
    paperUnnormGenMass s p n =
      ((s - 1) / s ^ (n + 1)) *
        (((s - 1) * (2 * p - 1) / p) * ∑ j ∈ Finset.range (n + 1), (s * (1 - p) / p) ^ j) := by
  unfold paperUnnormGenMass; rfl

/-- Appendix B prefactor $A_s^{\mathrm{paper}}(p) = \frac{(s - 1)(2p - 1)}{(s + 1)p - s}$
carrying the spurious factor $(s - 1)$ (`rds_arxiv.tex:1201`). -/
def paperUnnormGenA (s p : ℝ) : ℝ :=
  (s - 1) * (2 * p - 1) / ((s + 1) * p - s)

lemma paperUnnormGenA_def (s p : ℝ) :
    paperUnnormGenA s p = (s - 1) * (2 * p - 1) / ((s + 1) * p - s) := by
  unfold paperUnnormGenA; rfl

@[simp]
lemma paperUnnormGenA_apply (s p : ℝ) :
    paperUnnormGenA s p = (s - 1) * (2 * p - 1) / ((s + 1) * p - s) := by
  unfold paperUnnormGenA; rfl

lemma paperUnnormGenAmplitude_eq_mul_genAmplitude (s p : ℝ) (n : ℕ) :
    paperUnnormGenAmplitude s p n = (s - 1) * genAmplitude s p n := by
  rw [paperUnnormGenAmplitude_apply, genAmplitude_apply]
  ring

lemma paperUnnormGenMass_eq_mul_genMass (s p : ℝ) (n : ℕ) :
    paperUnnormGenMass s p n = (s - 1) * genMass s p n := by
  rw [paperUnnormGenMass_apply, genMass_apply, genAmplitude_apply]
  ring

lemma paperUnnormGenA_eq_mul_genA (s p : ℝ) :
    paperUnnormGenA s p = (s - 1) * genA s p := by
  rw [paperUnnormGenA_apply, genA_apply]
  ring

/-- For the Pelikan map ($s = 2$), the spurious factor $s - 1 = 1$ vanishes, masking the
Appendix B normalization error. -/
lemma paperUnnormGenMass_two (p : ℝ) (n : ℕ) :
    paperUnnormGenMass 2 p n = pelikanMass p n := by
  rw [paperUnnormGenMass_eq_mul_genMass, genMass_two]
  norm_num

/-- Exact total mass $s - 1$ of the unnormalized Appendix B sequence for general symmetric slopes
$s > 1$ and $1 / 2 < p \le 1$. -/
theorem hasSum_paperUnnormGenMass {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    HasSum (paperUnnormGenMass s p) (s - 1) := by
  have hfun : paperUnnormGenMass s p = fun n ↦ (s - 1) * genMass s p n :=
    funext (paperUnnormGenMass_eq_mul_genMass s p)
  rw [hfun]
  simpa only [mul_one] using (hasSum_genMass hs hp0 hp1).mul_left (s - 1)

theorem tsum_paperUnnormGenMass_eq {s p : ℝ} (hs : 1 < s) (hp0 : 1 / 2 < p) (hp1 : p ≤ 1) :
    ∑' n : ℕ, paperUnnormGenMass s p n = s - 1 :=
  (hasSum_paperUnnormGenMass hs hp0 hp1).tsum_eq

theorem tsum_paperUnnormGenMass_ne_one {s p : ℝ} (hs : 1 < s) (hs2 : s ≠ 2) (hp0 : 1 / 2 < p)
    (hp1 : p ≤ 1) : ∑' n : ℕ, paperUnnormGenMass s p n ≠ 1 := by
  rw [tsum_paperUnnormGenMass_eq hs hp0 hp1]
  intro h
  apply hs2
  linarith

lemma paperUnnormGenMass_three_one (n : ℕ) :
    paperUnnormGenMass 3 1 n = 4 / (3 : ℝ) ^ (n + 1) := by
  rw [paperUnnormGenMass_apply]
  have hratio : (3 : ℝ) * (1 - 1) / 1 = 0 := by norm_num
  rw [hratio, Finset.sum_range_succ']
  simp only [zero_pow (Nat.succ_ne_zero _), Finset.sum_const_zero, pow_zero, zero_add]
  ring

lemma genMass_three_one (n : ℕ) :
    genMass 3 1 n = 2 / (3 : ℝ) ^ (n + 1) := by
  rw [genMass_apply, genAmplitude_apply]
  have hratio : (3 : ℝ) * (1 - 1) / 1 = 0 := by norm_num
  rw [hratio, Finset.sum_range_succ']
  simp only [zero_pow (Nat.succ_ne_zero _), Finset.sum_const_zero, pow_zero, zero_add]
  ring

/-- Counterexample and sharp repair for Appendix B (`\label{appendix-convexity}`,
`rds_arxiv.tex:1189-1201`): for symmetric slopes $s_1 = s = 1 / s_2$ with $s = 3 > 1$ and
$p = 1 \in (1/2, 1]$, the unnormalized Appendix B mass sequence sums to $2 \neq 1$, whereas the
repaired sequence `genMass 3 1` sums to $1$. -/
theorem errata_appendixB_unnormalized_mass :
    (1 : ℝ) < 3 ∧
      (1 : ℝ) ∈ Ioc (1 / 2) 1 ∧
      HasSum (paperUnnormGenMass 3 1) 2 ∧
      ∑' j : ℕ, paperUnnormGenMass 3 1 j = 2 ∧
      ∑' j : ℕ, paperUnnormGenMass 3 1 j ≠ 1 ∧
      HasSum (genMass 3 1) 1 ∧
      ∑' j : ℕ, genMass 3 1 j = 1 := by
  have hs : (1 : ℝ) < 3 := by norm_num
  have hp0 : (1 / 2 : ℝ) < 1 := by norm_num
  have hp1 : (1 : ℝ) ≤ 1 := le_rfl
  have hhas : HasSum (paperUnnormGenMass 3 1) 2 := by
    simpa [show (3 : ℝ) - 1 = 2 by norm_num] using
      hasSum_paperUnnormGenMass hs hp0 hp1
  exact ⟨hs, ⟨hp0, hp1⟩, hhas, hhas.tsum_eq, by rw [hhas.tsum_eq]; norm_num,
    hasSum_genMass hs hp0 hp1, tsum_genMass_eq_one hs hp0 hp1⟩

end

end Papers.arxiv_2308_09269
