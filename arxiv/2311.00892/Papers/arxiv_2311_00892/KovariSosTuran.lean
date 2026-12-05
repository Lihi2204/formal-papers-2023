module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00892.Defs
import CslibFrontier.Foundations.Combinatorics.KovariSosTuran
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supersaturated Kővári–Sós–Turán, Core Sampling, and Linear Uniqueness (`arXiv:2311.00892` §2–§3)

Formalization of the extremal-graph and linear-algebra ingredients of Sections 2 and 3 of
Cohen-Addad et al. (`arXiv:2311.00892`):

* `supersaturated_kst` (`lem:kst1`, `main.tex:609–633`): supersaturated Kővári–Sós–Turán theorem
  proved from `Cslib.kovari_sos_turan`.
* `card_inefficientEdges_le` (Claim, `main.tex:765–772`): all but at most `(ε / 4) n₁ n₂` edges
  of `G` are efficient.
* `exists_core_covering_pieces` (`lem:kst`, `main.tex:751–781`): existence of a constant-size
  core `(R_S, C_S)` covering all but `(ε / 2) n₁ n₂` edges in pieces `P_{I, J}`.
* `not_inner_eq_of_mulVec_eq_colSpace` and `inner_eq_of_mulVec_eq_rowSpace` (`lem:linear`,
  `main.tex:797–803`): concrete `2 × 2` counterexample to the literal column-space wording in
  `main.tex:798` together with the repaired row-space statement used in `main.tex:802–805`.
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix

/-! ### Supersaturated Kővári–Sós–Turán (`lem:kst1`, `main.tex:609–633`) -/

/-- Threshold bipartition size `n_{KST}(ε, k) = (k / ε)^{Θ(k)}` for Lemma `lem:kst1`
(`main.tex:610`). -/
noncomputable def nKST (ε : ℝ) (k : ℕ) : ℕ :=
  max (2 * (k + 1)) (Nat.ceil ((4 / min ε 1) ^ (k + 1) * ((k + 2 : ℕ) : ℝ)) + 1)

/-- Density constant `c'_{KST}(ε, k) = (ε / k)^{Θ(k^2)}` for Lemma `lem:kst1`
(`main.tex:610`). -/
noncomputable def cKST (ε : ℝ) (k : ℕ) : ℝ :=
  min ε 1 / (2 * (4 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) ^ 2) *
    ((nKST ε k : ℝ) ^ (2 * (k + 1))))

/-- `nKST ε k` is at least `2 * (k + 1)` and hence positive. -/
theorem two_mul_succ_le_nKST (ε : ℝ) (k : ℕ) : 2 * (k + 1) ≤ nKST ε k :=
  le_max_left _ _

/-- `nKST ε k` is strictly positive. -/
theorem nKST_pos (ε : ℝ) (k : ℕ) : 0 < nKST ε k := by
  have := two_mul_succ_le_nKST ε k
  omega

/-- `cKST ε k` is strictly positive whenever `ε > 0`. -/
theorem cKST_pos {ε : ℝ} (hε : 0 < ε) (k : ℕ) : 0 < cKST ε k := by
  have hm : 0 < min ε 1 := lt_min hε zero_lt_one
  have hN : (0 : ℝ) < nKST ε k := Nat.cast_pos.2 (nKST_pos ε k)
  have hf : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  unfold cKST
  positivity

/-- `cKST ε k ≤ 1` for every `ε : ℝ` and `k : ℕ`. -/
theorem cKST_le_one (ε : ℝ) (k : ℕ) : cKST ε k ≤ 1 := by
  have hm : min ε 1 ≤ 1 := min_le_right _ _
  have hN1 : (1 : ℝ) ≤ nKST ε k := by exact_mod_cast nKST_pos ε k
  have hf1 : (1 : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_pos (k + 1)
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hNp : (1 : ℝ) ≤ (nKST ε k : ℝ) ^ (2 * (k + 1)) := one_le_pow₀ hN1
  have hden : (1 : ℝ) ≤ 2 * (4 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) ^ 2) *
      ((nKST ε k : ℝ) ^ (2 * (k + 1))) := by
    have hf2 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul h4 hf2 (by positivity) (by positivity)]
  have hden_pos : (0 : ℝ) < 2 * (4 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) ^ 2) *
      ((nKST ε k : ℝ) ^ (2 * (k + 1))) := by linarith
  unfold cKST
  rw [div_le_one hden_pos]
  linarith

/-- Lower bound `n.choose s * s! ≥ (n / 2)^s` whenever `2 * s ≤ n`. -/
private theorem choose_mul_factorial_ge_half_pow {n s : ℕ} (h : 2 * s ≤ n) :
    ((n : ℝ) / 2) ^ s ≤ ((n.choose s : ℝ) * (s.factorial : ℝ)) := by
  have hdesc : (n.descFactorial s : ℝ) = (n.choose s : ℝ) * (s.factorial : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n s).trans (mul_comm _ _)
  rw [← hdesc]
  clear hdesc
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    have hs : 2 * s ≤ n := by omega
    have hstep : (n : ℝ) / 2 ≤ ((n - s : ℕ) : ℝ) := by
      have h1 : n ≤ 2 * (n - s) := by omega
      have h2 : (n : ℝ) ≤ 2 * ((n - s : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    calc ((n : ℝ) / 2) ^ s * ((n : ℝ) / 2)
        ≤ (n.descFactorial s : ℝ) * ((n - s : ℕ) : ℝ) :=
          mul_le_mul (ih hs) hstep (by positivity) (Nat.cast_nonneg _)
      _ = ((n - s : ℕ) : ℝ) * (n.descFactorial s : ℝ) := mul_comm _ _

/-- Upper bound `N.choose s ≤ N^s`. -/
private theorem choose_le_pow_self (N s : ℕ) : (N.choose s : ℝ) ≤ (N : ℝ) ^ s := by
  have h1 : N.choose s ≤ N.descFactorial s := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos s)
  have h2 : N.descFactorial s ≤ N ^ s := Nat.descFactorial_le_pow N s
  exact_mod_cast h1.trans h2

/-- Every square `N × N` bipartite graph with `N = nKST ε k` and at least `(min ε 1 / 2) N^2` edges
contains a `K_{k+1, k+1}` subgraph. -/
private theorem exists_kst_of_saturated {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) {A : Finset α} {B : Finset β}
    (hA : A.card = nKST ε k) (hB : B.card = nKST ε k)
    {G : Finset (α × β)}
    (hG : (min ε 1 / 2) * ((nKST ε k : ℝ) ^ 2) ≤ ((G ∩ (A ×ˢ B)).card : ℝ)) :
    ∃ I ⊆ A, ∃ J ⊆ B, I.card = k + 1 ∧ J.card = k + 1 ∧ I ×ˢ J ⊆ G := by
  classical
  set δ := min ε 1
  have hδpos : 0 < δ := lt_min hε zero_lt_one
  have hδle : δ ≤ 1 := min_le_right _ _
  set N := nKST ε k
  set s := k + 1
  by_contra hno
  push Not at hno
  -- Lift `G ∩ (A ×ˢ B)` to `Finset (A × B)`.
  let S : Finset (A × B) := Finset.univ.filter fun p => (p.1.1, p.2.1) ∈ G
  have hScard : S.card = (G ∩ (A ×ˢ B)).card := by
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hp).2, Finset.mem_product.2 ⟨p.1.2, p.2.2⟩⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
    · intro q hq
      obtain ⟨hqG, hqAB⟩ := Finset.mem_inter.1 hq
      obtain ⟨hqA, hqB⟩ := Finset.mem_product.1 hqAB
      exact ⟨(⟨q.1, hqA⟩, ⟨q.2, hqB⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, hqG⟩, rfl⟩
  have hSfree : ∀ I : Finset A, ∀ J : Finset B, I.card = s → J.card = s → ¬ I ×ˢ J ⊆ S := by
    intro I J hI hJ hIJ
    let I' : Finset α := I.image Subtype.val
    let J' : Finset β := J.image Subtype.val
    have hI'sub : I' ⊆ A := fun x hx => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx; exact a.2
    have hJ'sub : J' ⊆ B := fun y hy => by
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hy; exact b.2
    have hI'card : I'.card = s :=
      (Finset.card_image_of_injective _ Subtype.val_injective).trans hI
    have hJ'card : J'.card = s :=
      (Finset.card_image_of_injective _ Subtype.val_injective).trans hJ
    refine hno I' hI'sub J' hJ'sub hI'card hJ'card fun ⟨q₁, q₂⟩ hq => ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
    obtain ⟨a, ha, haeq⟩ := Finset.mem_image.1 hq1
    obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.1 hq2
    dsimp only at haeq hbeq
    have hab : (a, b) ∈ S := hIJ (Finset.mem_product.2 ⟨ha, hb⟩)
    rw [← haeq, ← hbeq]
    exact (Finset.mem_filter.1 hab).2
  have hkst := Cslib.kovari_sos_turan S hSfree
  have hcardA : Fintype.card A = N := by rw [Fintype.card_coe, hA]
  have hcardB : Fintype.card B = N := by rw [Fintype.card_coe, hB]
  rw [hcardA, hcardB] at hkst
  -- Bound `N` from below: `N > (4 / δ)^s * (s + 1)` and `(s - 1) * N ≤ (δ / 4) * N^2`.
  have hNgt : (4 / δ) ^ s * ((k + 2 : ℕ) : ℝ) < (N : ℝ) := by
    have h1 : Nat.ceil ((4 / δ) ^ s * ((k + 2 : ℕ) : ℝ)) + 1 ≤ N := le_max_right _ _
    have h2 : (4 / δ) ^ s * ((k + 2 : ℕ) : ℝ) ≤ Nat.ceil ((4 / δ) ^ s * ((k + 2 : ℕ) : ℝ)) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil ((4 / δ) ^ s * ((k + 2 : ℕ) : ℝ)) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast h1
    linarith
  have h4div : 4 / δ ≤ (4 / δ) ^ s := by
    have hge1 : (1 : ℝ) ≤ 4 / δ := by
      rw [one_le_div hδpos]; linarith
    calc 4 / δ = (4 / δ) ^ 1 := (pow_one _).symm
      _ ≤ (4 / δ) ^ s := pow_le_pow_right₀ hge1 (Nat.succ_pos k)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (nKST_pos ε k)
  have hsub_ge : (δ / 4) * (N : ℝ) ^ 2 ≤ ((S.card - (s - 1) * N : ℕ) : ℝ) := by
    have hlin : ((s - 1 : ℕ) : ℝ) * (N : ℝ) ≤ (δ / 4) * (N : ℝ) ^ 2 := by
      have hs1 : ((s - 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show s - 1 ≤ k + 2 by omega)
      have hNge4 : (4 / δ) * ((s - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        calc (4 / δ) * ((s - 1 : ℕ) : ℝ)
            ≤ (4 / δ) ^ s * ((k + 2 : ℕ) : ℝ) :=
              mul_le_mul h4div hs1 (Nat.cast_nonneg _) (by positivity)
          _ ≤ (N : ℝ) := hNgt.le
      have hmul : 4 * ((s - 1 : ℕ) : ℝ) ≤ δ * (N : ℝ) := by
        rwa [div_mul_eq_mul_div, div_le_iff₀ hδpos, mul_comm (N : ℝ) δ] at hNge4
      nlinarith
    have hScardR : (δ / 2) * (N : ℝ) ^ 2 ≤ (S.card : ℝ) := by
      rw [hScard]; exact hG
    have hleS : (s - 1) * N ≤ S.card := by
      have : (((s - 1) * N : ℕ) : ℝ) ≤ (S.card : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    rw [Nat.cast_sub hleS, Nat.cast_mul]
    linarith
  -- Real version of KST contradiction.
  have hkstR : (N : ℝ) * (((S.card - (s - 1) * N : ℕ) : ℝ) ^ s) ≤
      ((s - 1 : ℕ) : ℝ) * ((N : ℝ) * ((N + 1 - s : ℕ) : ℝ)) ^ s := by
    exact_mod_cast hkst
  have hNsub : ((N + 1 - s : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show N + 1 - s ≤ N by omega)
  have hLHS : (N : ℝ) * ((δ / 4) * (N : ℝ) ^ 2) ^ s ≤
      (N : ℝ) * (((S.card - (s - 1) * N : ℕ) : ℝ) ^ s) := by
    gcongr
  have hRHS : ((s - 1 : ℕ) : ℝ) * ((N : ℝ) * ((N + 1 - s : ℕ) : ℝ)) ^ s ≤
      ((k + 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2) ^ s := by
    have hs1 : ((s - 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show s - 1 ≤ k + 2 by omega)
    have hsq : ((N : ℝ) * ((N + 1 - s : ℕ) : ℝ)) ^ s ≤ ((N : ℝ) ^ 2) ^ s := by
      gcongr
      nlinarith
    exact mul_le_mul hs1 hsq (by positivity) (by positivity)
  have hcomb : (N : ℝ) * (δ / 4) ^ s * ((N : ℝ) ^ 2) ^ s ≤
      ((k + 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2) ^ s := by
    calc (N : ℝ) * (δ / 4) ^ s * ((N : ℝ) ^ 2) ^ s
        = (N : ℝ) * ((δ / 4) * (N : ℝ) ^ 2) ^ s := by rw [mul_pow]; ring
      _ ≤ ((k + 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2) ^ s := hLHS.trans (hkstR.trans hRHS)
  have hN2pos : (0 : ℝ) < ((N : ℝ) ^ 2) ^ s := by positivity
  have hcancel : (N : ℝ) * (δ / 4) ^ s ≤ ((k + 2 : ℕ) : ℝ) :=
    le_of_mul_le_mul_right hcomb hN2pos
  have hinv : ((4 / δ) ^ s) * (δ / 4) ^ s = 1 := by
    rw [← mul_pow]
    have : (4 / δ) * (δ / 4) = 1 := by field_simp
    rw [this, one_pow]
  have hcontra : ((k + 2 : ℕ) : ℝ) < (N : ℝ) * (δ / 4) ^ s := by
    have hmul := mul_lt_mul_of_pos_right hNgt (by positivity : (0 : ℝ) < (δ / 4) ^ s)
    calc ((k + 2 : ℕ) : ℝ) = ((4 / δ) ^ s * (δ / 4) ^ s) * ((k + 2 : ℕ) : ℝ) := by
          rw [hinv, one_mul]
      _ = (4 / δ) ^ s * ((k + 2 : ℕ) : ℝ) * (δ / 4) ^ s := by ring
      _ < (N : ℝ) * (δ / 4) ^ s := hmul
  linarith

/-- **Lemma `lem:kst1` (`main.tex:609–633`, Supersaturated Kővári–Sós–Turán)**:
For any `ε > 0` and `k : ℕ`, every bipartite graph `G ⊆ SR ×ˢ SC` with `|SR| ≥ nKST ε k`,
`|SC| ≥ nKST ε k`, and `|G| ≥ ε * |SR| * |SC|` contains at least
`cKST ε k * |SR|^(k+1) * |SC|^(k+1)` copies `(I, J)` of `K_{k+1, k+1}` (`I ⊆ SR`, `J ⊆ SC`,
`|I| = |J| = k + 1`, `I ×ˢ J ⊆ G`). -/
theorem supersaturated_kst {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    {SR : Finset α} {SC : Finset β} {G : Finset (α × β)}
    (hGsub : G ⊆ SR ×ˢ SC)
    (hSR : nKST ε k ≤ SR.card) (hSC : nKST ε k ≤ SC.card)
    (hGcard : ε * (SR.card : ℝ) * (SC.card : ℝ) ≤ (G.card : ℝ)) :
    cKST ε k * (SR.card : ℝ) ^ (k + 1) * (SC.card : ℝ) ^ (k + 1) ≤
      (((SR.powersetCard (k + 1) ×ˢ SC.powersetCard (k + 1)).filter
        fun p => p.1 ×ˢ p.2 ⊆ G).card : ℝ) := by
  classical
  set δ := min ε 1
  have hδpos : 0 < δ := lt_min hε zero_lt_one
  have hδle_ε : δ ≤ ε := min_le_left _ _
  have hGcard' : δ * (SR.card : ℝ) * (SC.card : ℝ) ≤ (G.card : ℝ) := by
    have : δ * (SR.card : ℝ) * (SC.card : ℝ) ≤ ε * (SR.card : ℝ) * (SC.card : ℝ) := by
      gcongr
    exact this.trans hGcard
  set N := nKST ε k
  set s := k + 1
  have hNpos : 0 < N := nKST_pos ε k
  have h2sN : 2 * s ≤ N := two_mul_succ_le_nKST ε k
  let M := SR.powersetCard N ×ˢ SC.powersetCard N
  let Sat := M.filter fun p => (δ / 2) * (N : ℝ) ^ 2 ≤ ((G ∩ (p.1 ×ˢ p.2)).card : ℝ)
  -- Step 1: Double-count edges inside `N × N` induced subgraphs to lower bound `|Sat|`.
  have hEdgeDouble :
      ∑ p ∈ M, (G ∩ (p.1 ×ˢ p.2)).card =
        G.card * (SR.card - 1).choose (N - 1) * (SC.card - 1).choose (N - 1) := by
    have hkey := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := G) (t := M) (r := fun e p => e ∈ p.1 ×ˢ p.2)
    have hLHS : ∑ p ∈ M, (G ∩ (p.1 ×ˢ p.2)).card =
        ∑ p ∈ M, (G.bipartiteBelow (fun e p => e ∈ p.1 ×ˢ p.2) p).card := by
      refine Finset.sum_congr rfl fun p _ => congrArg Finset.card ?_
      ext e
      simp [Finset.bipartiteBelow, Finset.mem_inter]
    rw [hLHS, ← hkey]
    have hEach : ∀ e ∈ G,
        (M.bipartiteAbove (fun e p => e ∈ p.1 ×ˢ p.2) e).card =
          (SR.card - 1).choose (N - 1) * (SC.card - 1).choose (N - 1) := by
      intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_product.1 (hGsub he)
      have hbij :
          (M.bipartiteAbove (fun e p => e ∈ p.1 ×ˢ p.2) e).card =
            (((SR.erase e.1).powersetCard (N - 1)) ×ˢ
              ((SC.erase e.2).powersetCard (N - 1))).card := by
        refine Finset.card_bij (fun p _ => (p.1.erase e.1, p.2.erase e.2)) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpM, hep⟩ := Finset.mem_filter.1 hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpM
          obtain ⟨hp1sub, hp1card⟩ := Finset.mem_powersetCard.1 hp1
          obtain ⟨hp2sub, hp2card⟩ := Finset.mem_powersetCard.1 hp2
          obtain ⟨he1p, he2p⟩ := Finset.mem_product.1 hep
          refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩,
            Finset.mem_powersetCard.2 ⟨?_, ?_⟩⟩
          · exact Finset.erase_subset_erase e.1 hp1sub
          · rw [Finset.card_erase_of_mem he1p, hp1card]
          · exact Finset.erase_subset_erase e.2 hp2sub
          · rw [Finset.card_erase_of_mem he2p, hp2card]
        · intro p₁ hp₁ p₂ hp₂ h
          obtain ⟨he1p₁, he2p₁⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hp₁).2
          obtain ⟨he1p₂, he2p₂⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hp₂).2
          have h1 := congrArg (insert e.1) (Prod.mk.inj h).1
          have h2 := congrArg (insert e.2) (Prod.mk.inj h).2
          rw [Finset.insert_erase he1p₁, Finset.insert_erase he1p₂] at h1
          rw [Finset.insert_erase he2p₁, Finset.insert_erase he2p₂] at h2
          exact Prod.ext h1 h2
        · intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
          obtain ⟨hq1sub, hq1card⟩ := Finset.mem_powersetCard.1 hq1
          obtain ⟨hq2sub, hq2card⟩ := Finset.mem_powersetCard.1 hq2
          have hne1 : e.1 ∉ q.1 := fun h => (Finset.mem_erase.1 (hq1sub h)).1 rfl
          have hne2 : e.2 ∉ q.2 := fun h => (Finset.mem_erase.1 (hq2sub h)).1 rfl
          refine ⟨(insert e.1 q.1, insert e.2 q.2), Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
          · refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩,
              Finset.mem_powersetCard.2 ⟨?_, ?_⟩⟩
            · exact Finset.insert_subset he1 (hq1sub.trans (Finset.erase_subset _ _))
            · rw [Finset.card_insert_of_notMem hne1, hq1card]; omega
            · exact Finset.insert_subset he2 (hq2sub.trans (Finset.erase_subset _ _))
            · rw [Finset.card_insert_of_notMem hne2, hq2card]; omega
          · exact Finset.mem_product.2 ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
          · exact Prod.ext (Finset.erase_insert hne1) (Finset.erase_insert hne2)
      rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_erase_of_mem he1, Finset.card_erase_of_mem he2]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_assoc]
  -- Convert `hEdgeDouble` into `δ * N^2 * |M| ≤ ∑_{p ∈ M} |G ∩ p|` and deduce `|Sat| ≥ (δ/2) |M|`.
  have hMcard : M.card = SR.card.choose N * SC.card.choose N := by
    simp [M, Finset.card_product, Finset.card_powersetCard]
  have hChoose1 : N * SR.card.choose N = SR.card * (SR.card - 1).choose (N - 1) := by
    obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
    obtain ⟨n₁', hn₁'⟩ := Nat.exists_eq_succ_of_ne_zero (lt_of_lt_of_le hNpos hSR).ne'
    rw [hN', hn₁', Nat.succ_sub_one, Nat.succ_sub_one]
    have h := Nat.add_one_mul_choose_eq n₁' N'
    linarith
  have hChoose2 : N * SC.card.choose N = SC.card * (SC.card - 1).choose (N - 1) := by
    obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
    obtain ⟨n₂', hn₂'⟩ := Nat.exists_eq_succ_of_ne_zero (lt_of_lt_of_le hNpos hSC).ne'
    rw [hN', hn₂', Nat.succ_sub_one, Nat.succ_sub_one]
    have h := Nat.add_one_mul_choose_eq n₂' N'
    linarith
  have hSumLow : δ * (N : ℝ) ^ 2 * (M.card : ℝ) ≤
      (∑ p ∈ M, ((G ∩ (p.1 ×ˢ p.2)).card : ℝ)) := by
    have hEqCast : (∑ p ∈ M, ((G ∩ (p.1 ×ˢ p.2)).card : ℝ)) =
        (G.card : ℝ) * ((SR.card - 1).choose (N - 1) : ℝ) *
          ((SC.card - 1).choose (N - 1) : ℝ) := by
      exact_mod_cast hEdgeDouble
    rw [hEqCast]
    have hId : (N : ℝ) ^ 2 * (M.card : ℝ) =
        (SR.card : ℝ) * (SC.card : ℝ) *
          ((SR.card - 1).choose (N - 1) : ℝ) * ((SC.card - 1).choose (N - 1) : ℝ) := by
      have h1 : (N : ℝ) * (SR.card.choose N : ℝ) =
          (SR.card : ℝ) * ((SR.card - 1).choose (N - 1) : ℝ) := by exact_mod_cast hChoose1
      have h2 : (N : ℝ) * (SC.card.choose N : ℝ) =
          (SC.card : ℝ) * ((SC.card - 1).choose (N - 1) : ℝ) := by exact_mod_cast hChoose2
      rw [hMcard, Nat.cast_mul]
      calc (N : ℝ) ^ 2 * ((SR.card.choose N : ℝ) * (SC.card.choose N : ℝ))
          = ((N : ℝ) * (SR.card.choose N : ℝ)) * ((N : ℝ) * (SC.card.choose N : ℝ)) := by ring
        _ = _ := by rw [h1, h2]; ring
    calc δ * (N : ℝ) ^ 2 * (M.card : ℝ)
        = δ * ((N : ℝ) ^ 2 * (M.card : ℝ)) := by ring
      _ = (δ * (SR.card : ℝ) * (SC.card : ℝ)) *
            (((SR.card - 1).choose (N - 1) : ℝ) * ((SC.card - 1).choose (N - 1) : ℝ)) := by
          rw [hId]; ring
      _ ≤ (G.card : ℝ) *
            (((SR.card - 1).choose (N - 1) : ℝ) * ((SC.card - 1).choose (N - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right hGcard' (by positivity)
      _ = _ := by ring
  have hSumHigh : (∑ p ∈ M, ((G ∩ (p.1 ×ˢ p.2)).card : ℝ)) ≤
      (Sat.card : ℝ) * (N : ℝ) ^ 2 + (M.card : ℝ) * ((δ / 2) * (N : ℝ) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not M
      (fun p => (δ / 2) * (N : ℝ) ^ 2 ≤ ((G ∩ (p.1 ×ˢ p.2)).card : ℝ))]
    have h1 : ∑ p ∈ Sat, ((G ∩ (p.1 ×ˢ p.2)).card : ℝ) ≤ (Sat.card : ℝ) * (N : ℝ) ^ 2 := by
      calc ∑ p ∈ Sat, ((G ∩ (p.1 ×ˢ p.2)).card : ℝ)
          ≤ ∑ _p ∈ Sat, (N : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpM := (Finset.mem_filter.1 hp).1
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpM
            have hle : (G ∩ (p.1 ×ˢ p.2)).card ≤ N * N := by
              calc (G ∩ (p.1 ×ˢ p.2)).card ≤ (p.1 ×ˢ p.2).card :=
                    Finset.card_le_card Finset.inter_subset_right
                _ = N * N := by
                    rw [Finset.card_product, (Finset.mem_powersetCard.1 hp1).2,
                      (Finset.mem_powersetCard.1 hp2).2]
            have : ((G ∩ (p.1 ×ˢ p.2)).card : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast hle
            simpa [sq] using this
        _ = (Sat.card : ℝ) * (N : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ p ∈ M.filter (fun p => ¬ (δ / 2) * (N : ℝ) ^ 2 ≤ ((G ∩ (p.1 ×ˢ p.2)).card : ℝ)),
        ((G ∩ (p.1 ×ˢ p.2)).card : ℝ) ≤ (M.card : ℝ) * ((δ / 2) * (N : ℝ) ^ 2) := by
      calc _ ≤ ∑ _p ∈ M.filter (fun p => ¬ (δ / 2) * (N : ℝ) ^ 2 ≤ ((G ∩ (p.1 ×ˢ p.2)).card : ℝ)),
              ((δ / 2) * (N : ℝ) ^ 2) :=
            Finset.sum_le_sum fun p hp => (not_le.1 (Finset.mem_filter.1 hp).2).le
        _ = ((M.filter _).card : ℝ) * ((δ / 2) * (N : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M.card : ℝ) * ((δ / 2) * (N : ℝ) ^ 2) := by
            gcongr
            exact Finset.filter_subset _ _
    exact add_le_add h1 h2
  have hSatCard : (δ / 2) * (M.card : ℝ) ≤ (Sat.card : ℝ) := by
    have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
      have : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
      positivity
    nlinarith
  -- Step 2: Double-count `(K_{s,s}, saturated N × N)` containment pairs.
  let Kst := (SR.powersetCard s ×ˢ SC.powersetCard s).filter fun q => q.1 ×ˢ q.2 ⊆ G
  have hKstDouble :
      Sat.card ≤ Kst.card * ((SR.card - s).choose (N - s) * (SC.card - s).choose (N - s)) := by
    have hkey := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Kst) (t := Sat) (r := fun q p => q.1 ⊆ p.1 ∧ q.2 ⊆ p.2)
    have hLow : Sat.card ≤
        ∑ p ∈ Sat, (Kst.bipartiteBelow (fun q p => q.1 ⊆ p.1 ∧ q.2 ⊆ p.2) p).card := by
      calc Sat.card = ∑ _p ∈ Sat, 1 := by simp
        _ ≤ ∑ p ∈ Sat, (Kst.bipartiteBelow (fun q p => q.1 ⊆ p.1 ∧ q.2 ⊆ p.2) p).card := by
          refine Finset.sum_le_sum fun p hp => Finset.card_pos.2 ?_
          obtain ⟨hpM, hpsat⟩ := Finset.mem_filter.1 hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpM
          obtain ⟨hp1sub, hp1card⟩ := Finset.mem_powersetCard.1 hp1
          obtain ⟨hp2sub, hp2card⟩ := Finset.mem_powersetCard.1 hp2
          obtain ⟨I, hIsub, J, hJsub, hIcard, hJcard, hIJ⟩ :=
            exists_kst_of_saturated hε k hp1card hp2card hpsat
          refine ⟨(I, J), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, hIJ⟩, hIsub, hJsub⟩⟩
          exact Finset.mem_product.2
            ⟨Finset.mem_powersetCard.2 ⟨hIsub.trans hp1sub, hIcard⟩,
             Finset.mem_powersetCard.2 ⟨hJsub.trans hp2sub, hJcard⟩⟩
    have hHigh :
        ∑ q ∈ Kst, (Sat.bipartiteAbove (fun q p => q.1 ⊆ p.1 ∧ q.2 ⊆ p.2) q).card ≤
          Kst.card * ((SR.card - s).choose (N - s) * (SC.card - s).choose (N - s)) := by
      calc _ ≤ ∑ _q ∈ Kst, ((SR.card - s).choose (N - s) * (SC.card - s).choose (N - s)) := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
            obtain ⟨hq1sub, hq1card⟩ := Finset.mem_powersetCard.1 hq1
            obtain ⟨hq2sub, hq2card⟩ := Finset.mem_powersetCard.1 hq2
            have hleM :
                (Sat.bipartiteAbove (fun q p => q.1 ⊆ p.1 ∧ q.2 ⊆ p.2) q).card ≤
                  (M.bipartiteAbove (fun q p => q.1 ⊆ p.1 ∧ q.2 ⊆ p.2) q).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
            refine hleM.trans_eq ?_
            have hbij :
                (M.bipartiteAbove (fun q p => q.1 ⊆ p.1 ∧ q.2 ⊆ p.2) q).card =
                  (((SR \ q.1).powersetCard (N - s)) ×ˢ
                    ((SC \ q.2).powersetCard (N - s))).card := by
              refine Finset.card_bij (fun p _ => (p.1 \ q.1, p.2 \ q.2)) ?_ ?_ ?_
              · intro p hp
                obtain ⟨hpM, hq1p, hq2p⟩ := Finset.mem_filter.1 hp
                obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hpM
                obtain ⟨hp1sub, hp1card⟩ := Finset.mem_powersetCard.1 hp1
                obtain ⟨hp2sub, hp2card⟩ := Finset.mem_powersetCard.1 hp2
                refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩,
                  Finset.mem_powersetCard.2 ⟨?_, ?_⟩⟩
                · exact Finset.sdiff_subset_sdiff hp1sub Subset.rfl
                · rw [Finset.card_sdiff_of_subset hq1p, hp1card, hq1card]
                · exact Finset.sdiff_subset_sdiff hp2sub Subset.rfl
                · rw [Finset.card_sdiff_of_subset hq2p, hp2card, hq2card]
              · intro p₁ hp₁ p₂ hp₂ h
                obtain ⟨_, hq1p₁, hq2p₁⟩ := Finset.mem_filter.1 hp₁
                obtain ⟨_, hq1p₂, hq2p₂⟩ := Finset.mem_filter.1 hp₂
                have h1 := congrArg (· ∪ q.1) (Prod.mk.inj h).1
                have h2 := congrArg (· ∪ q.2) (Prod.mk.inj h).2
                rw [Finset.sdiff_union_of_subset hq1p₁, Finset.sdiff_union_of_subset hq1p₂] at h1
                rw [Finset.sdiff_union_of_subset hq2p₁, Finset.sdiff_union_of_subset hq2p₂] at h2
                exact Prod.ext h1 h2
              · intro r hr
                obtain ⟨hr1, hr2⟩ := Finset.mem_product.1 hr
                obtain ⟨hr1sub, hr1card⟩ := Finset.mem_powersetCard.1 hr1
                obtain ⟨hr2sub, hr2card⟩ := Finset.mem_powersetCard.1 hr2
                have hdisj1 : Disjoint r.1 q.1 :=
                  Finset.disjoint_of_subset_left hr1sub Finset.sdiff_disjoint
                have hdisj2 : Disjoint r.2 q.2 :=
                  Finset.disjoint_of_subset_left hr2sub Finset.sdiff_disjoint
                refine ⟨(r.1 ∪ q.1, r.2 ∪ q.2), Finset.mem_filter.2 ⟨?_,
                  Finset.subset_union_right, Finset.subset_union_right⟩, ?_⟩
                · refine Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩,
                    Finset.mem_powersetCard.2 ⟨?_, ?_⟩⟩
                  · exact Finset.union_subset (hr1sub.trans Finset.sdiff_subset) hq1sub
                  · rw [Finset.card_union_of_disjoint hdisj1, hr1card, hq1card]; omega
                  · exact Finset.union_subset (hr2sub.trans Finset.sdiff_subset) hq2sub
                  · rw [Finset.card_union_of_disjoint hdisj2, hr2card, hq2card]; omega
                · exact Prod.ext (Finset.union_sdiff_cancel_right hdisj1)
                    (Finset.union_sdiff_cancel_right hdisj2)
            rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
              Finset.card_sdiff_of_subset hq1sub, Finset.card_sdiff_of_subset hq2sub,
              hq1card, hq2card]
        _ = Kst.card * ((SR.card - s).choose (N - s) * (SC.card - s).choose (N - s)) := by
            rw [Finset.sum_const, smul_eq_mul]
    exact hLow.trans (hkey.symm.trans_le hHigh)
  -- Step 3: Simplify binomial ratio and lower bound by `cKST ε k * n₁^s * n₂^s`.
  have hId1 : SR.card.choose N * N.choose s = SR.card.choose s * (SR.card - s).choose (N - s) :=
    Nat.choose_mul (by omega)
  have hId2 : SC.card.choose N * N.choose s = SC.card.choose s * (SC.card - s).choose (N - s) :=
    Nat.choose_mul (by omega)
  have hRemPos : 0 < ((SR.card - s).choose (N - s) : ℝ) * ((SC.card - s).choose (N - s) : ℝ) := by
    have h1 : 0 < (SR.card - s).choose (N - s) := Nat.choose_pos (by omega)
    have h2 : 0 < (SC.card - s).choose (N - s) := Nat.choose_pos (by omega)
    positivity
  have hKstBinom :
      (δ / 2) * (SR.card.choose s : ℝ) * (SC.card.choose s : ℝ) ≤
        (Kst.card : ℝ) * (N.choose s : ℝ) ^ 2 := by
    have hSatR : (δ / 2) * (M.card : ℝ) ≤
        (Kst.card : ℝ) * (((SR.card - s).choose (N - s) : ℝ) *
          ((SC.card - s).choose (N - s) : ℝ)) := by
      have hKstR : (Sat.card : ℝ) ≤ (Kst.card : ℝ) *
          (((SR.card - s).choose (N - s) : ℝ) * ((SC.card - s).choose (N - s) : ℝ)) := by
        exact_mod_cast hKstDouble
      exact hSatCard.trans hKstR
    have hMul := mul_le_mul_of_nonneg_right hSatR (sq_nonneg (N.choose s : ℝ))
    have hId1R : (SR.card.choose N : ℝ) * (N.choose s : ℝ) =
        (SR.card.choose s : ℝ) * ((SR.card - s).choose (N - s) : ℝ) := by exact_mod_cast hId1
    have hId2R : (SC.card.choose N : ℝ) * (N.choose s : ℝ) =
        (SC.card.choose s : ℝ) * ((SC.card - s).choose (N - s) : ℝ) := by exact_mod_cast hId2
    have hLHS : (δ / 2) * (M.card : ℝ) * (N.choose s : ℝ) ^ 2 =
        ((δ / 2) * (SR.card.choose s : ℝ) * (SC.card.choose s : ℝ)) *
          (((SR.card - s).choose (N - s) : ℝ) * ((SC.card - s).choose (N - s) : ℝ)) := by
      rw [hMcard, Nat.cast_mul]
      calc (δ / 2) * ((SR.card.choose N : ℝ) * (SC.card.choose N : ℝ)) * (N.choose s : ℝ) ^ 2
          = (δ / 2) * (((SR.card.choose N : ℝ) * (N.choose s : ℝ)) *
              ((SC.card.choose N : ℝ) * (N.choose s : ℝ))) := by ring
        _ = _ := by rw [hId1R, hId2R]; ring
    have hRHS : (Kst.card : ℝ) * (((SR.card - s).choose (N - s) : ℝ) *
        ((SC.card - s).choose (N - s) : ℝ)) * (N.choose s : ℝ) ^ 2 =
        ((Kst.card : ℝ) * (N.choose s : ℝ) ^ 2) *
          (((SR.card - s).choose (N - s) : ℝ) * ((SC.card - s).choose (N - s) : ℝ)) := by ring
    rw [hLHS, hRHS] at hMul
    exact le_of_mul_le_mul_right hMul hRemPos
  have h1 := choose_mul_factorial_ge_half_pow (n := SR.card) (s := s) (by omega)
  have h2 := choose_mul_factorial_ge_half_pow (n := SC.card) (s := s) (by omega)
  have hNch : (N.choose s : ℝ) ≤ (N : ℝ) ^ s := choose_le_pow_self N s
  have hfpos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos s)
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
  have hDenPos : (0 : ℝ) < 2 * (4 : ℝ) ^ s * ((s.factorial : ℝ) ^ 2) * ((N : ℝ) ^ (2 * s)) := by
    positivity
  unfold cKST
  change δ / (2 * (4 : ℝ) ^ s * ((s.factorial : ℝ) ^ 2) * ((N : ℝ) ^ (2 * s))) *
      (SR.card : ℝ) ^ s * (SC.card : ℝ) ^ s ≤ (Kst.card : ℝ)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hDenPos]
  calc δ * (SR.card : ℝ) ^ s * (SC.card : ℝ) ^ s
      = (δ / 2) * ((SR.card : ℝ) / 2) ^ s * ((SC.card : ℝ) / 2) ^ s * (2 * (4 : ℝ) ^ s) := by
        rw [div_pow, div_pow]
        have h4s : (4 : ℝ) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ s := by
          rw [← mul_pow]; norm_num
        rw [h4s]
        field_simp
    _ ≤ (δ / 2) * ((SR.card.choose s : ℝ) * (s.factorial : ℝ)) *
          ((SC.card.choose s : ℝ) * (s.factorial : ℝ)) * (2 * (4 : ℝ) ^ s) := by
        gcongr
    _ = ((δ / 2) * (SR.card.choose s : ℝ) * (SC.card.choose s : ℝ)) *
          (2 * (4 : ℝ) ^ s * (s.factorial : ℝ) ^ 2) := by ring
    _ ≤ ((Kst.card : ℝ) * (N.choose s : ℝ) ^ 2) *
          (2 * (4 : ℝ) ^ s * (s.factorial : ℝ) ^ 2) := by
        gcongr
    _ ≤ ((Kst.card : ℝ) * ((N : ℝ) ^ s) ^ 2) *
          (2 * (4 : ℝ) ^ s * (s.factorial : ℝ) ^ 2) := by
        gcongr
    _ = (Kst.card : ℝ) * (2 * (4 : ℝ) ^ s * (s.factorial : ℝ) ^ 2 * (N : ℝ) ^ (2 * s)) := by
        rw [← pow_mul, mul_comm s 2]; ring

/-! ### Linear algebra helper lemmas for core sampling -/

/-- Among any `k + 1` vectors in `ℝ^k`, at least one vector belongs to the linear span of the
remaining `k` vectors (`main.tex:770`). -/
theorem exists_mem_span_erase_of_card_eq {α : Type*} [DecidableEq α] {k : ℕ}
    (v : α → Fin k → ℝ) {I : Finset α} (hI : I.card = k + 1) :
    ∃ i ∈ I, MemSpanSubset v (I.erase i) (v i) := by
  classical
  have hdep : ¬ LinearIndependent ℝ (fun i : I => v i.1) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hI, Module.finrank_pi, Fintype.card_fin] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hsum, i₀, hi₀⟩ := hdep
  refine ⟨i₀.1, i₀.2, ?_⟩
  rw [memSpanSubset_iff]
  have h1 : c i₀ • v i₀.1 + ∑ i ∈ Finset.univ.erase i₀, c i • v i.1 = 0 := by
    rwa [Finset.add_sum_erase Finset.univ (fun i : I => c i • v i.1) (Finset.mem_univ i₀)]
  have hv : v i₀.1 = ∑ i ∈ Finset.univ.erase i₀, (-(c i / c i₀)) • v i.1 := by
    have h2 : c i₀ • v i₀.1 = - ∑ i ∈ Finset.univ.erase i₀, c i • v i.1 :=
      eq_neg_of_add_eq_zero_left h1
    calc v i₀.1 = (c i₀)⁻¹ • (c i₀ • v i₀.1) := by rw [inv_smul_smul₀ hi₀]
      _ = (c i₀)⁻¹ • (- ∑ i ∈ Finset.univ.erase i₀, c i • v i.1) := by rw [h2]
      _ = ∑ i ∈ Finset.univ.erase i₀, (-(c i / c i₀)) • v i.1 := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, ← neg_smul]
          congr 1
          ring
  rw [hv]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨i.1, ?_, rfl⟩
  exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hi).1 (Subtype.ext h), i.2⟩

/-- Every finite set `I` of indices for vectors in `ℝ^k` contains a linearly independent subset
`B ⊆ I` of size `≤ k` with the exact same linear span (`main.tex:778, 781`). -/
theorem exists_indep_subset_same_span {α : Type*} {k : ℕ}
    (v : α → Fin k → ℝ) (I : Finset α) :
    ∃ B ⊆ I, IsIndepSubset v B ∧ B.card ≤ k ∧
      Submodule.span ℝ (v '' (B : Set α)) = Submodule.span ℝ (v '' (I : Set α)) := by
  classical
  -- Induction on `I.card`, dropping any element already in the span of the remaining ones.
  induction hcard : I.card generalizing I with
  | zero =>
    have hI : I = ∅ := Finset.card_eq_zero.1 hcard
    subst hI
    refine ⟨∅, Subset.rfl, ?_, Nat.zero_le k, rfl⟩
    rw [isIndepSubset_iff]
    exact linearIndependent_empty_type
  | succ m ih =>
    by_cases hli : IsIndepSubset v I
    · have hle : I.card ≤ k := by
        have := (isIndepSubset_iff.1 hli).fintype_card_le_finrank
        simpa [Fintype.card_coe, Module.finrank_pi] using this
      exact ⟨I, Subset.rfl, hli, hle, rfl⟩
    · rw [isIndepSubset_iff, Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain ⟨c, hsum, i₀, hi₀⟩ := hli
      have hmem : v i₀.1 ∈ Submodule.span ℝ (v '' ((I.erase i₀.1 : Finset α) : Set α)) := by
        have h1 : c i₀ • v i₀.1 + ∑ i ∈ Finset.univ.erase i₀, c i • v i.1 = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun i : I => c i • v i.1) (Finset.mem_univ i₀)]
          exact hsum
        have hv : v i₀.1 = ∑ i ∈ Finset.univ.erase i₀, (-(c i / c i₀)) • v i.1 := by
          have h2 : c i₀ • v i₀.1 = - ∑ i ∈ Finset.univ.erase i₀, c i • v i.1 :=
            eq_neg_of_add_eq_zero_left h1
          calc v i₀.1 = (c i₀)⁻¹ • (c i₀ • v i₀.1) := by rw [inv_smul_smul₀ hi₀]
            _ = (c i₀)⁻¹ • (- ∑ i ∈ Finset.univ.erase i₀, c i • v i.1) := by rw [h2]
            _ = ∑ i ∈ Finset.univ.erase i₀, (-(c i / c i₀)) • v i.1 := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [smul_smul, ← neg_smul]; congr 1; ring
        rw [hv]
        refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨i.1, Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hi).1 (Subtype.ext h), i.2⟩,
          rfl⟩
      have hcard' : (I.erase i₀.1).card = m := by
        rw [Finset.card_erase_of_mem i₀.2, hcard]; omega
      obtain ⟨B, hBsub, hBli, hBcard, hBspan⟩ := ih (I.erase i₀.1) hcard'
      refine ⟨B, hBsub.trans (Finset.erase_subset _ _), hBli, hBcard, ?_⟩
      rw [hBspan]
      apply le_antisymm
      · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
      · rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        by_cases hEq : i = i₀.1
        · subst hEq; exact hmem
        · exact Submodule.subset_span ⟨i, Finset.mem_erase.2 ⟨hEq, hi⟩, rfl⟩

/-! ### Efficient edges and core sampling (`lem:kst` & Claim, `main.tex:751–781`) -/

/-- A copy `(I, J)` of `K_{k+1, k+1}` in `G` is **good** for edge `e = (i, j)` if `i ∈ I`, `j ∈ J`,
`u i ∈ span(u(I \ {i}))`, and `w j ∈ span(w(J \ {j}))` (`main.tex:763, 770`). -/
def IsGoodKstCopy {nR nC k : ℕ} (G : Finset (Fin nR × Fin nC))
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ)
    (e : Fin nR × Fin nC) (I : Finset (Fin nR)) (J : Finset (Fin nC)) : Prop :=
  I.card = k + 1 ∧ J.card = k + 1 ∧ I ×ˢ J ⊆ G ∧
    e.1 ∈ I ∧ e.2 ∈ J ∧
    MemSpanSubset u (I.erase e.1) (u e.1) ∧
    MemSpanSubset w (J.erase e.2) (w e.2)

/-- An edge `e ∈ G` is **`κ₃`-efficient** when it belongs to at least `κ₃ * |SR|^k * |SC|^k` good
copies `(I, J)` of `K_{k+1, k+1}` in `G` (`main.tex:763`). -/
def IsEfficientEdge {nR nC k : ℕ} (SR : Finset (Fin nR)) (SC : Finset (Fin nC))
    (G : Finset (Fin nR × Fin nC)) (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ)
    (κ₃ : ℝ) (e : Fin nR × Fin nC) : Prop :=
  κ₃ * (SR.card : ℝ) ^ k * (SC.card : ℝ) ^ k ≤
    (({q ∈ SR.powersetCard (k + 1) ×ˢ SC.powersetCard (k + 1) |
      IsGoodKstCopy G u w e q.1 q.2} : Set (Finset (Fin nR) × Finset (Fin nC))).ncard : ℝ)

/-- **Claim (`main.tex:765–772`)**: When `|SR|, |SC| ≥ nKST (ε / 4) k` and `κ₃ = cKST (ε / 4) k`,
all but at most `(ε / 4) * |SR| * |SC|` edges of `G` are `κ₃`-efficient. -/
theorem card_inefficientEdges_le {nR nC k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {SR : Finset (Fin nR)} {SC : Finset (Fin nC)} {G : Finset (Fin nR × Fin nC)}
    (hGsub : G ⊆ SR ×ˢ SC)
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ)
    (hSR : nKST (ε / 4) k ≤ SR.card) (hSC : nKST (ε / 4) k ≤ SC.card) :
    (({e ∈ G | ¬ IsEfficientEdge SR SC G u w (cKST (ε / 4) k) e} :
      Set (Fin nR × Fin nC)).ncard : ℝ) ≤ (ε / 4) * (SR.card : ℝ) * (SC.card : ℝ) := by
  classical
  set κ₃ := cKST (ε / 4) k
  let G' : Finset (Fin nR × Fin nC) :=
    G.filter fun e => ¬ IsEfficientEdge SR SC G u w κ₃ e
  have hncard : ({e ∈ G | ¬ IsEfficientEdge SR SC G u w κ₃ e} :
      Set (Fin nR × Fin nC)).ncard = G'.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [G']
  rw [hncard]
  by_contra hlt
  push Not at hlt
  have hG'sub : G' ⊆ SR ×ˢ SC := (Finset.filter_subset _ G).trans hGsub
  have hkst := supersaturated_kst (ε := ε / 4) (by positivity) k hG'sub hSR hSC hlt.le
  let KstG' := (SR.powersetCard (k + 1) ×ˢ SC.powersetCard (k + 1)).filter
    fun q => q.1 ×ˢ q.2 ⊆ G'
  -- Double count pairs `(e, (I, J)) ∈ G' × KstG'` where `(I, J)` is good for `e` in `G`.
  have hkey := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := G') (t := KstG') (r := fun e q => IsGoodKstCopy G u w e q.1 q.2)
  -- Each `(I, J) ∈ KstG'` is good for at least one edge `e ∈ I ×ˢ J ⊆ G'`.
  have hLow : KstG'.card ≤
      ∑ q ∈ KstG', (G'.bipartiteBelow (fun e q => IsGoodKstCopy G u w e q.1 q.2) q).card := by
    calc KstG'.card = ∑ _q ∈ KstG', 1 := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun q hq => Finset.card_pos.2 ?_
        obtain ⟨hqP, hqG'⟩ := Finset.mem_filter.1 hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hqP
        have hIcard := (Finset.mem_powersetCard.1 hq1).2
        have hJcard := (Finset.mem_powersetCard.1 hq2).2
        obtain ⟨i, hi, hui⟩ := exists_mem_span_erase_of_card_eq u hIcard
        obtain ⟨j, hj, hwj⟩ := exists_mem_span_erase_of_card_eq w hJcard
        have hij : (i, j) ∈ G' := hqG' (Finset.mem_product.2 ⟨hi, hj⟩)
        exact ⟨(i, j), Finset.mem_filter.2 ⟨hij, hIcard, hJcard,
          hqG'.trans (Finset.filter_subset _ G), hi, hj, hui, hwj⟩⟩
  -- Each `e ∈ G'` is inefficient, so it has strictly fewer than `κ₃ * |SR|^k * |SC|^k` good copies.
  have hG'pos : 0 < G'.card := by
    have hSRpos : (0 : ℝ) < SR.card := Nat.cast_pos.2 (lt_of_lt_of_le (nKST_pos _ _) hSR)
    have hSCpos : (0 : ℝ) < SC.card := Nat.cast_pos.2 (lt_of_lt_of_le (nKST_pos _ _) hSC)
    have : (0 : ℝ) < (G'.card : ℝ) := lt_trans (by positivity) hlt
    exact_mod_cast this
  have hEachLt : ∀ e ∈ G',
      ((KstG'.bipartiteAbove (fun e q => IsGoodKstCopy G u w e q.1 q.2) e).card : ℝ) <
        κ₃ * (SR.card : ℝ) ^ k * (SC.card : ℝ) ^ k := by
    intro e he
    have hineff : ¬ IsEfficientEdge SR SC G u w κ₃ e := (Finset.mem_filter.1 he).2
    rw [IsEfficientEdge, not_le] at hineff
    have hle : (KstG'.bipartiteAbove (fun e q => IsGoodKstCopy G u w e q.1 q.2) e).card ≤
        ({q ∈ SR.powersetCard (k + 1) ×ˢ SC.powersetCard (k + 1) |
          IsGoodKstCopy G u w e q.1 q.2} :
          Set (Finset (Fin nR) × Finset (Fin nC))).ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun q hq => ?_) (Set.toFinite _)
      simp only [Finset.mem_coe, Finset.mem_bipartiteAbove, KstG', Finset.mem_filter] at hq
      exact ⟨hq.1.1, hq.2⟩
    exact lt_of_le_of_lt (Nat.cast_le.2 hle) hineff
  have hHigh :
      (∑ e ∈ G',
        ((KstG'.bipartiteAbove (fun e q => IsGoodKstCopy G u w e q.1 q.2) e).card : ℝ)) <
      (G'.card : ℝ) * (κ₃ * (SR.card : ℝ) ^ k * (SC.card : ℝ) ^ k) := by
    have := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.1 hG'pos) hEachLt
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hG'le : (G'.card : ℝ) ≤ (SR.card : ℝ) * (SC.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hG'sub).trans_eq (Finset.card_product SR SC)
  have hKstLe : (KstG'.card : ℝ) < κ₃ * (SR.card : ℝ) ^ (k + 1) * (SC.card : ℝ) ^ (k + 1) := by
    have hLowR : (KstG'.card : ℝ) ≤
        ∑ e ∈ G',
          ((KstG'.bipartiteAbove (fun e q => IsGoodKstCopy G u w e q.1 q.2) e).card : ℝ) := by
      have h1 : KstG'.card ≤
          ∑ e ∈ G', (KstG'.bipartiteAbove (fun e q => IsGoodKstCopy G u w e q.1 q.2) e).card :=
        hLow.trans_eq hkey.symm
      exact_mod_cast h1
    have hκ₃pos : 0 ≤ κ₃ := (cKST_pos (by positivity) k).le
    calc (KstG'.card : ℝ)
        < (G'.card : ℝ) * (κ₃ * (SR.card : ℝ) ^ k * (SC.card : ℝ) ^ k) :=
          lt_of_le_of_lt hLowR hHigh
      _ ≤ ((SR.card : ℝ) * (SC.card : ℝ)) * (κ₃ * (SR.card : ℝ) ^ k * (SC.card : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hG'le (by positivity)
      _ = κ₃ * (SR.card : ℝ) ^ (k + 1) * (SC.card : ℝ) ^ (k + 1) := by
          rw [pow_succ, pow_succ]; ring
  linarith

/-- Core size parameter `κ₂(ε, k) = (k / ε)^{O(k^2)}` for Lemma `lem:kst` (`main.tex:752`). -/
noncomputable def kappa2 (ε : ℝ) (k : ℕ) : ℕ :=
  max (max (nKST (ε / 4) k) (k * nKST (ε / 4) k))
    ((Nat.ceil (Real.log (4 / ε) / cKST (ε / 4) k) + 1) * k)

private theorem isIndepSubset_singleton {ι : Type*} {k : ℕ} {v : ι → Fin k → ℝ} {a : ι}
    (ha : v a ≠ 0) : IsIndepSubset v {a} := by
  classical
  rw [isIndepSubset_iff, Fintype.linearIndependent_iff]
  intro g hg x
  have huniq : ∀ y : ({a} : Finset ι), y = ⟨a, Finset.mem_singleton_self a⟩ := fun y =>
    Subtype.ext (Finset.mem_singleton.1 y.2)
  have hsum : ∑ y : ({a} : Finset ι), g y • v y.1 =
      g ⟨a, Finset.mem_singleton_self a⟩ • v a := by
    rw [Finset.sum_eq_single ⟨a, Finset.mem_singleton_self a⟩]
    · intro y _ hy; exact (hy (huniq y)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum] at hg
  rw [huniq x]
  exact (smul_eq_zero.1 hg).resolve_right ha

private theorem exists_core_covering_pieces_smallC {nR nC k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {SR : Finset (Fin nR)} {SC : Finset (Fin nC)} {G : Finset (Fin nR × Fin nC)}
    (hGsub : G ⊆ SR ×ˢ SC) (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ)
    (hSCsmall : SC.card < nKST (ε / 4) k) :
    ∃ (RS : Finset (Fin nR)) (CS : Finset (Fin nC)),
      RS ⊆ SR ∧ CS ⊆ SC ∧ RS.card ≤ kappa2 ε k ∧ CS.card ≤ kappa2 ε k ∧
      (({e ∈ G | ¬ ∃ I ⊆ RS, ∃ J ⊆ CS, EdgeInPiece G u w I J e} :
        Set (Fin nR × Fin nC)).ncard : ℝ) ≤ (ε / 2) * (SR.card : ℝ) * (SC.card : ℝ) := by
  classical
  let colNbr : Fin nC → Finset (Fin nR) := fun j => SR.filter fun i => (i, j) ∈ G
  let basisR : Fin nC → Finset (Fin nR) :=
    fun j => Classical.choose (exists_indep_subset_same_span u (colNbr j))
  have hbasisR (j : Fin nC) :=
    Classical.choose_spec (exists_indep_subset_same_span u (colNbr j))
  let RS : Finset (Fin nR) := SC.biUnion basisR
  refine ⟨RS, SC, ?_, Subset.rfl, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.1 hi
    exact (Finset.mem_filter.1 ((hbasisR j).1 hij)).1
  · calc RS.card ≤ ∑ j ∈ SC, (basisR j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ SC, k := Finset.sum_le_sum fun j _ => (hbasisR j).2.2.1
      _ = SC.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * nKST (ε / 4) k := by rw [mul_comm]; exact Nat.mul_le_mul_left k hSCsmall.le
      _ ≤ kappa2 ε k := le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans hSCsmall.le (le_trans (le_max_left _ _) (le_max_left _ _))
  · have hemp : ({e ∈ G | ¬ ∃ I ⊆ RS, ∃ J ⊆ SC, EdgeInPiece G u w I J e} :
        Set (Fin nR × Fin nC)) = ∅ := by
      ext ⟨i, j⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hij
      obtain ⟨hiSR, hjSC⟩ := Finset.mem_product.1 (hGsub hij)
      let I := basisR j
      have hIsubRS : I ⊆ RS := Finset.subset_biUnion_of_mem basisR hjSC
      have hIindep : IsIndepSubset u I := (hbasisR j).2.1
      have hIadj : ∀ r ∈ I, (r, j) ∈ G := fun r hr =>
        (Finset.mem_filter.1 ((hbasisR j).1 hr)).2
      have hui : MemSpanSubset u I (u i) := by
        rw [memSpanSubset_iff, (hbasisR j).2.2.2]
        exact Submodule.subset_span ⟨i, Finset.mem_filter.2 ⟨hiSR, hij⟩, rfl⟩
      by_cases hw0 : w j = 0
      · refine ⟨I, hIsubRS, ∅, Finset.empty_subset _,
          edgeInPiece_iff.2 ⟨hIindep, ?_, by simp,
            isPieceRow_iff.2 ⟨hui, fun _ h => (Finset.notMem_empty _ h).elim⟩,
            isPieceCol_iff.2 ⟨?_, hIadj⟩, hij⟩⟩
        · rw [isIndepSubset_iff]; exact linearIndependent_empty_type
        · rw [memSpanSubset_iff, hw0]; exact Submodule.zero_mem _
      · refine ⟨I, hIsubRS, {j}, Finset.singleton_subset_iff.2 hjSC,
          edgeInPiece_iff.2 ⟨hIindep, isIndepSubset_singleton hw0, ?_,
            isPieceRow_iff.2 ⟨hui, fun y hy => by rw [Finset.mem_singleton.1 hy]; exact hij⟩,
            isPieceCol_iff.2 ⟨?_, hIadj⟩, hij⟩⟩
        · intro ⟨a, b⟩ hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
          have hb : b = j := Finset.mem_singleton.1 hp2
          subst hb
          exact hIadj a hp1
        · rw [memSpanSubset_iff]
          exact Submodule.subset_span ⟨j, Finset.mem_singleton_self j, rfl⟩
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    positivity

private theorem exists_core_covering_pieces_smallR {nR nC k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {SR : Finset (Fin nR)} {SC : Finset (Fin nC)} {G : Finset (Fin nR × Fin nC)}
    (hGsub : G ⊆ SR ×ˢ SC) (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ)
    (hSRsmall : SR.card < nKST (ε / 4) k) :
    ∃ (RS : Finset (Fin nR)) (CS : Finset (Fin nC)),
      RS ⊆ SR ∧ CS ⊆ SC ∧ RS.card ≤ kappa2 ε k ∧ CS.card ≤ kappa2 ε k ∧
      (({e ∈ G | ¬ ∃ I ⊆ RS, ∃ J ⊆ CS, EdgeInPiece G u w I J e} :
        Set (Fin nR × Fin nC)).ncard : ℝ) ≤ (ε / 2) * (SR.card : ℝ) * (SC.card : ℝ) := by
  classical
  let rowNbr : Fin nR → Finset (Fin nC) := fun i => SC.filter fun j => (i, j) ∈ G
  let basisC : Fin nR → Finset (Fin nC) :=
    fun i => Classical.choose (exists_indep_subset_same_span w (rowNbr i))
  have hbasisC (i : Fin nR) :=
    Classical.choose_spec (exists_indep_subset_same_span w (rowNbr i))
  let CS : Finset (Fin nC) := SR.biUnion basisC
  refine ⟨SR, CS, Subset.rfl, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, hij⟩ := Finset.mem_biUnion.1 hj
    exact (Finset.mem_filter.1 ((hbasisC i).1 hij)).1
  · exact le_trans hSRsmall.le (le_trans (le_max_left _ _) (le_max_left _ _))
  · calc CS.card ≤ ∑ i ∈ SR, (basisC i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ SR, k := Finset.sum_le_sum fun i _ => (hbasisC i).2.2.1
      _ = SR.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ k * nKST (ε / 4) k := by rw [mul_comm]; exact Nat.mul_le_mul_left k hSRsmall.le
      _ ≤ kappa2 ε k := le_trans (le_max_right _ _) (le_max_left _ _)
  · have hemp : ({e ∈ G | ¬ ∃ I ⊆ SR, ∃ J ⊆ CS, EdgeInPiece G u w I J e} :
        Set (Fin nR × Fin nC)) = ∅ := by
      ext ⟨i, j⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hij
      obtain ⟨hiSR, hjSC⟩ := Finset.mem_product.1 (hGsub hij)
      let J := basisC i
      have hJsubCS : J ⊆ CS := Finset.subset_biUnion_of_mem basisC hiSR
      have hJindep : IsIndepSubset w J := (hbasisC i).2.1
      have hJadj : ∀ c ∈ J, (i, c) ∈ G := fun c hc =>
        (Finset.mem_filter.1 ((hbasisC i).1 hc)).2
      have hwj : MemSpanSubset w J (w j) := by
        rw [memSpanSubset_iff, (hbasisC i).2.2.2]
        exact Submodule.subset_span ⟨j, Finset.mem_filter.2 ⟨hjSC, hij⟩, rfl⟩
      by_cases hu0 : u i = 0
      · refine ⟨∅, Finset.empty_subset _, J, hJsubCS,
          edgeInPiece_iff.2 ⟨?_, hJindep, by simp,
            isPieceRow_iff.2 ⟨?_, hJadj⟩,
            isPieceCol_iff.2 ⟨hwj, fun _ h => (Finset.notMem_empty _ h).elim⟩, hij⟩⟩
        · rw [isIndepSubset_iff]; exact linearIndependent_empty_type
        · rw [memSpanSubset_iff, hu0]; exact Submodule.zero_mem _
      · refine ⟨{i}, Finset.singleton_subset_iff.2 hiSR, J, hJsubCS,
          edgeInPiece_iff.2 ⟨isIndepSubset_singleton hu0, hJindep, ?_,
            isPieceRow_iff.2 ⟨?_, hJadj⟩,
            isPieceCol_iff.2 ⟨hwj, fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hij⟩,
            hij⟩⟩
        · intro ⟨a, b⟩ hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
          have ha : a = i := Finset.mem_singleton.1 hp1
          subst ha
          exact hJadj b hp2
        · rw [memSpanSubset_iff]
          exact Submodule.subset_span ⟨i, Finset.mem_singleton_self i, rfl⟩
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    positivity

private theorem card_covering_blocks_ge {nR nC k : ℕ} {κ₃ : ℝ}
    {SR : Finset (Fin nR)} {SC : Finset (Fin nC)} {G : Finset (Fin nR × Fin nC)}
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ)
    (hSRne : SR.Nonempty) (hSCne : SC.Nonempty)
    {e : Fin nR × Fin nC} (heG : e ∈ G) (heff : IsEfficientEdge SR SC G u w κ₃ e) :
    κ₃ * (Fintype.card ((Fin k → {i : Fin nR // i ∈ SR}) ×
        (Fin k → {j : Fin nC // j ∈ SC})) : ℝ) ≤
      (({b : (Fin k → {i : Fin nR // i ∈ SR}) × (Fin k → {j : Fin nC // j ∈ SC}) |
          ∃ I ⊆ Finset.univ.image (fun t => (b.1 t).1),
          ∃ J ⊆ Finset.univ.image (fun t => (b.2 t).1),
            EdgeInPiece G u w I J e} : Set _).ncard : ℝ) := by
  classical
  let Block := (Fin k → {i : Fin nR // i ∈ SR}) × (Fin k → {j : Fin nC // j ∈ SC})
  let blockRows (b : Block) : Finset (Fin nR) := Finset.univ.image fun t => (b.1 t).1
  let blockCols (b : Block) : Finset (Fin nC) := Finset.univ.image fun t => (b.2 t).1
  have hBlockCard : Fintype.card Block = SR.card ^ k * SC.card ^ k := by
    simp [Block, Fintype.card_coe]
  let GoodCopies : Finset (Finset (Fin nR) × Finset (Fin nC)) :=
    (SR.powersetCard (k + 1) ×ˢ SC.powersetCard (k + 1)).filter
      fun q => IsGoodKstCopy G u w e q.1 q.2
  have hGCcard : κ₃ * (Fintype.card Block : ℝ) ≤ (GoodCopies.card : ℝ) := by
    rw [hBlockCard, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← mul_assoc]
    have hnc : ({q ∈ SR.powersetCard (k + 1) ×ˢ SC.powersetCard (k + 1) |
        IsGoodKstCopy G u w e q.1 q.2} :
        Set (Finset (Fin nR) × Finset (Fin nC))).ncard = GoodCopies.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext q; simp [GoodCopies]
    rw [← hnc]; exact heff
  have hmap (q : Finset (Fin nR) × Finset (Fin nC)) (hq : q ∈ GoodCopies) :
      ∃ b : Block, blockRows b = q.1.erase e.1 ∧ blockCols b = q.2.erase e.2 := by
    obtain ⟨hqP, hIcard, hJcard, _, he1, he2, _, _⟩ := Finset.mem_filter.1 hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hqP
    have hq1sub := (Finset.mem_powersetCard.1 hq1).1
    have hq2sub := (Finset.mem_powersetCard.1 hq2).1
    have hIec : (q.1.erase e.1).card = k := by
      rw [Finset.card_erase_of_mem he1, hIcard]; omega
    have hJec : (q.2.erase e.2).card = k := by
      rw [Finset.card_erase_of_mem he2, hJcard]; omega
    let eI : Fin k ≃ q.1.erase e.1 :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIec])).symm
    let eJ : Fin k ≃ q.2.erase e.2 :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJec])).symm
    refine ⟨(fun t => ⟨(eI t).1, hq1sub (Finset.erase_subset _ _ (eI t).2)⟩,
      fun t => ⟨(eJ t).1, hq2sub (Finset.erase_subset _ _ (eJ t).2)⟩), ?_, ?_⟩
    · ext x
      simp only [blockRows, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨t, ht⟩ => ht ▸ (eI t).2, fun hx => ⟨eI.symm ⟨x, hx⟩, by simp⟩⟩
    · ext y
      simp only [blockCols, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨t, ht⟩ => ht ▸ (eJ t).2, fun hy => ⟨eJ.symm ⟨y, hy⟩, by simp⟩⟩
  let f : (q : Finset (Fin nR) × Finset (Fin nC)) → q ∈ GoodCopies → Block :=
    fun q hq => Classical.choose (hmap q hq)
  have hInj : GoodCopies.card ≤
      (Finset.univ.filter fun b : Block =>
        ∃ I ⊆ blockRows b, ∃ J ⊆ blockCols b, EdgeInPiece G u w I J e).card := by
    refine Finset.card_le_card_of_injOn (fun q => if hq : q ∈ GoodCopies then f q hq else
      (fun _ => ⟨hSRne.choose, hSRne.choose_spec⟩,
       fun _ => ⟨hSCne.choose, hSCne.choose_spec⟩)) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe] at hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hq, ↓reduceDIte]
      obtain ⟨hbr, hbc⟩ := Classical.choose_spec (hmap q hq)
      obtain ⟨_, _, _, hIJG, he1, he2, hui, hwj⟩ := Finset.mem_filter.1 hq
      obtain ⟨I', hI'sub, hI'indep, _, hI'span⟩ :=
        exists_indep_subset_same_span u (q.1.erase e.1)
      obtain ⟨J', hJ'sub, hJ'indep, _, hJ'span⟩ :=
        exists_indep_subset_same_span w (q.2.erase e.2)
      refine ⟨I', by rw [hbr]; exact hI'sub, J', by rw [hbc]; exact hJ'sub,
        edgeInPiece_iff.2 ⟨hI'indep, hJ'indep, ?_, ?_, ?_, heG⟩⟩
      · exact (Finset.product_subset_product (hI'sub.trans (Finset.erase_subset _ _))
          (hJ'sub.trans (Finset.erase_subset _ _))).trans hIJG
      · refine isPieceRow_iff.2 ⟨?_, fun j hj =>
          hIJG (Finset.mem_product.2 ⟨he1, Finset.erase_subset _ _ (hJ'sub hj)⟩)⟩
        rw [memSpanSubset_iff, hI'span]; exact memSpanSubset_iff.1 hui
      · refine isPieceCol_iff.2 ⟨?_, fun i hi =>
          hIJG (Finset.mem_product.2 ⟨Finset.erase_subset _ _ (hI'sub hi), he2⟩)⟩
        rw [memSpanSubset_iff, hJ'span]; exact memSpanSubset_iff.1 hwj
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe] at hq₁ hq₂
      simp only [hq₁, hq₂, ↓reduceDIte] at heq
      obtain ⟨hbr₁, hbc₁⟩ := Classical.choose_spec (hmap q₁ hq₁)
      obtain ⟨hbr₂, hbc₂⟩ := Classical.choose_spec (hmap q₂ hq₂)
      have he1₁ := (Finset.mem_filter.1 hq₁).2.2.2.2.1
      have he2₁ := (Finset.mem_filter.1 hq₁).2.2.2.2.2.1
      have he1₂ := (Finset.mem_filter.1 hq₂).2.2.2.2.1
      have he2₂ := (Finset.mem_filter.1 hq₂).2.2.2.2.2.1
      have h1 : q₁.1.erase e.1 = q₂.1.erase e.1 :=
        hbr₁.symm.trans ((congrArg blockRows heq).trans hbr₂)
      have h2 : q₁.2.erase e.2 = q₂.2.erase e.2 :=
        hbc₁.symm.trans ((congrArg blockCols heq).trans hbc₂)
      have h1' := congrArg (insert e.1) h1
      have h2' := congrArg (insert e.2) h2
      rw [Finset.insert_erase he1₁, Finset.insert_erase he1₂] at h1'
      rw [Finset.insert_erase he2₁, Finset.insert_erase he2₂] at h2'
      exact Prod.ext h1' h2'
  have hncB : ({b : Block |
      ∃ I ⊆ blockRows b, ∃ J ⊆ blockCols b, EdgeInPiece G u w I J e} : Set Block).ncard =
      (Finset.univ.filter fun b : Block =>
        ∃ I ⊆ blockRows b, ∃ J ⊆ blockCols b, EdgeInPiece G u w I J e).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext b; simp
  rw [show ({b : (Fin k → {i : Fin nR // i ∈ SR}) × (Fin k → {j : Fin nC // j ∈ SC}) |
      ∃ I ⊆ Finset.univ.image (fun t => (b.1 t).1),
      ∃ J ⊆ Finset.univ.image (fun t => (b.2 t).1),
        EdgeInPiece G u w I J e} : Set _).ncard =
      (Finset.univ.filter fun b : Block =>
        ∃ I ⊆ blockRows b, ∃ J ⊆ blockCols b, EdgeInPiece G u w I J e).card from hncB]
  exact hGCcard.trans (Nat.cast_le.2 hInj)

private theorem exists_sample_covering_efficient {nR nC k m : ℕ} {ε κ₃ : ℝ}
    (hε : 0 < ε) (hκ₃le1 : κ₃ ≤ 1) (hm_bound : (1 - κ₃) ^ m ≤ ε / 4)
    {SR : Finset (Fin nR)} {SC : Finset (Fin nC)} {G : Finset (Fin nR × Fin nC)}
    (hGsub : G ⊆ SR ×ˢ SC) (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ)
    (hSRne : SR.Nonempty) (hSCne : SC.Nonempty)
    (Geff : Finset (Fin nR × Fin nC)) (hGeffSub : Geff ⊆ G)
    (hGeff : ∀ e ∈ Geff, IsEfficientEdge SR SC G u w κ₃ e) :
    ∃ (RS : Finset (Fin nR)) (CS : Finset (Fin nC)),
      RS ⊆ SR ∧ CS ⊆ SC ∧ RS.card ≤ m * k ∧ CS.card ≤ m * k ∧
      (({e ∈ Geff | ¬ ∃ I ⊆ RS, ∃ J ⊆ CS, EdgeInPiece G u w I J e} :
        Set (Fin nR × Fin nC)).ncard : ℝ) ≤ (ε / 4) * (SR.card : ℝ) * (SC.card : ℝ) := by
  classical
  let Block := (Fin k → {i : Fin nR // i ∈ SR}) × (Fin k → {j : Fin nC // j ∈ SC})
  let Ω := Fin m → Block
  have hBlockCard : Fintype.card Block = SR.card ^ k * SC.card ^ k := by
    simp [Block, Fintype.card_coe]
  have hBlockPos : 0 < Fintype.card Block := by
    rw [hBlockCard]
    exact Nat.mul_pos (pow_pos (Finset.card_pos.2 hSRne) k) (pow_pos (Finset.card_pos.2 hSCne) k)
  have hΩCard : Fintype.card Ω = (Fintype.card Block) ^ m := by
    simp [Ω]
  let blockRows (b : Block) : Finset (Fin nR) := Finset.univ.image fun t => (b.1 t).1
  let blockCols (b : Block) : Finset (Fin nC) := Finset.univ.image fun t => (b.2 t).1
  let sampleRows (ω : Ω) : Finset (Fin nR) := Finset.univ.biUnion fun s => blockRows (ω s)
  let sampleCols (ω : Ω) : Finset (Fin nC) := Finset.univ.biUnion fun s => blockCols (ω s)
  let blockCovers (e : Fin nR × Fin nC) (b : Block) : Prop :=
    ∃ I ⊆ blockRows b, ∃ J ⊆ blockCols b, EdgeInPiece G u w I J e
  have hGoodBlocks : ∀ e ∈ Geff,
      κ₃ * (Fintype.card Block : ℝ) ≤
        ((Finset.univ.filter fun b : Block => blockCovers e b).card : ℝ) := by
    intro e he
    have hnc : ({b : Block | blockCovers e b} : Set Block).ncard =
        (Finset.univ.filter fun b : Block => blockCovers e b).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext b; simp
    rw [← hnc]
    exact card_covering_blocks_ge u w hSRne hSCne (hGeffSub he) (hGeff e he)
  have hBadΩ : ∀ e ∈ Geff,
      ((Finset.univ.filter fun ω : Ω =>
        ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e).card : ℝ) ≤
        (ε / 4) * (Fintype.card Ω : ℝ) := by
    intro e he
    let BadB : Finset Block := Finset.univ.filter fun b => ¬ blockCovers e b
    have hBadB : (BadB.card : ℝ) ≤ (1 - κ₃) * (Fintype.card Block : ℝ) := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Block))
        (p := fun b => blockCovers e b)
      have haddR : ((Finset.univ.filter fun b => blockCovers e b).card : ℝ) + (BadB.card : ℝ) =
          (Fintype.card Block : ℝ) := by
        exact_mod_cast hadd
      linarith [hGoodBlocks e he]
    have hsub : (Finset.univ.filter fun ω : Ω =>
        ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e) ⊆
        Fintype.piFinset (fun _ : Fin m => BadB) := by
      intro ω hω
      rw [Fintype.mem_piFinset]
      intro s
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun ⟨I, hI, J, hJ, hP⟩ => ?_⟩
      exact (Finset.mem_filter.1 hω).2
        ⟨I, hI.trans (Finset.subset_biUnion_of_mem (fun t => blockRows (ω t)) (Finset.mem_univ s)),
         J, hJ.trans (Finset.subset_biUnion_of_mem (fun t => blockCols (ω t)) (Finset.mem_univ s)),
         hP⟩
    have hcardLe : ((Finset.univ.filter fun ω : Ω =>
        ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e).card : ℝ) ≤
        (BadB.card : ℝ) ^ m := by
      have h1 := Finset.card_le_card hsub
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      exact_mod_cast h1
    calc _ ≤ (BadB.card : ℝ) ^ m := hcardLe
      _ ≤ ((1 - κ₃) * (Fintype.card Block : ℝ)) ^ m := by
          have h1k : 0 ≤ 1 - κ₃ := by linarith
          gcongr
      _ = (1 - κ₃) ^ m * (Fintype.card Ω : ℝ) := by
          rw [mul_pow, hΩCard, Nat.cast_pow]
      _ ≤ (ε / 4) * (Fintype.card Ω : ℝ) := by gcongr
  have hAvg :
      ∑ ω : Ω, ((Geff.filter fun e =>
          ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e).card : ℝ) ≤
        (Fintype.card Ω : ℝ) * ((ε / 4) * (SR.card : ℝ) * (SC.card : ℝ)) := by
    have hswap :
        ∑ ω : Ω, (Geff.filter fun e =>
          ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e).card =
        ∑ e ∈ Geff, (Finset.univ.filter fun ω : Ω =>
          ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e).card := by
      simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := Geff) (t := (Finset.univ : Finset Ω))
          (r := fun e ω => ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e)).symm
    have hswapR :
        ∑ ω : Ω, ((Geff.filter fun e =>
          ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e).card : ℝ) =
        ∑ e ∈ Geff, ((Finset.univ.filter fun ω : Ω =>
          ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e).card : ℝ) := by
      exact_mod_cast hswap
    rw [hswapR]
    calc ∑ e ∈ Geff, ((Finset.univ.filter fun ω : Ω =>
            ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e).card : ℝ)
        ≤ ∑ _e ∈ Geff, ((ε / 4) * (Fintype.card Ω : ℝ)) := Finset.sum_le_sum hBadΩ
      _ = (Geff.card : ℝ) * ((ε / 4) * (Fintype.card Ω : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((SR.card : ℝ) * (SC.card : ℝ)) * ((ε / 4) * (Fintype.card Ω : ℝ)) := by
          have hle : (Geff.card : ℝ) ≤ (SR.card : ℝ) * (SC.card : ℝ) := by
            exact_mod_cast (Finset.card_le_card (hGeffSub.trans hGsub)).trans_eq
              (Finset.card_product SR SC)
          gcongr
      _ = (Fintype.card Ω : ℝ) * ((ε / 4) * (SR.card : ℝ) * (SC.card : ℝ)) := by ring
  have hΩne : (Finset.univ : Finset Ω).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_univ, hΩCard]; exact pow_pos hBlockPos m)
  obtain ⟨ω₀, _, hω₀⟩ : ∃ ω ∈ (Finset.univ : Finset Ω),
      ((Geff.filter fun e =>
        ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e).card : ℝ) ≤
        (ε / 4) * (SR.card : ℝ) * (SC.card : ℝ) := by
    by_contra hAll
    have hlt : ∑ _ω ∈ (Finset.univ : Finset Ω), ((ε / 4) * (SR.card : ℝ) * (SC.card : ℝ)) <
        ∑ ω ∈ (Finset.univ : Finset Ω), ((Geff.filter fun e =>
          ¬ ∃ I ⊆ sampleRows ω, ∃ J ⊆ sampleCols ω, EdgeInPiece G u w I J e).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hΩne fun ω hω => lt_of_not_ge fun hle => hAll ⟨ω, hω, hle⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    exact (not_le_of_gt hlt) hAvg
  refine ⟨sampleRows ω₀, sampleCols ω₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨s, _, his⟩ := Finset.mem_biUnion.1 hi
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 his
    exact ((ω₀ s).1 t).2
  · intro j hj
    obtain ⟨s, _, hjs⟩ := Finset.mem_biUnion.1 hj
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hjs
    exact ((ω₀ s).2 t).2
  · calc (sampleRows ω₀).card ≤ ∑ s : Fin m, (blockRows (ω₀ s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _s : Fin m, k := Finset.sum_le_sum fun s _ =>
          Finset.card_image_le.trans_eq (by simp)
      _ = m * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · calc (sampleCols ω₀).card ≤ ∑ s : Fin m, (blockCols (ω₀ s)).card := Finset.card_biUnion_le
      _ ≤ ∑ _s : Fin m, k := Finset.sum_le_sum fun s _ =>
          Finset.card_image_le.trans_eq (by simp)
      _ = m * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · have hnc : ({e ∈ Geff | ¬ ∃ I ⊆ sampleRows ω₀, ∃ J ⊆ sampleCols ω₀,
        EdgeInPiece G u w I J e} : Set (Fin nR × Fin nC)).ncard =
        (Geff.filter fun e => ¬ ∃ I ⊆ sampleRows ω₀, ∃ J ⊆ sampleCols ω₀,
          EdgeInPiece G u w I J e).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
    rw [hnc]; exact hω₀

private theorem exists_core_covering_pieces_large {nR nC k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {SR : Finset (Fin nR)} {SC : Finset (Fin nC)} {G : Finset (Fin nR × Fin nC)}
    (hGsub : G ⊆ SR ×ˢ SC) (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ)
    (hSRsmall : nKST (ε / 4) k ≤ SR.card) (hSCsmall : nKST (ε / 4) k ≤ SC.card) :
    ∃ (RS : Finset (Fin nR)) (CS : Finset (Fin nC)),
      RS ⊆ SR ∧ CS ⊆ SC ∧ RS.card ≤ kappa2 ε k ∧ CS.card ≤ kappa2 ε k ∧
      (({e ∈ G | ¬ ∃ I ⊆ RS, ∃ J ⊆ CS, EdgeInPiece G u w I J e} :
        Set (Fin nR × Fin nC)).ncard : ℝ) ≤ (ε / 2) * (SR.card : ℝ) * (SC.card : ℝ) := by
  classical
  set κ₃ := cKST (ε / 4) k
  have hκ₃pos : 0 < κ₃ := cKST_pos (by positivity) k
  have hκ₃le1 : κ₃ ≤ 1 := cKST_le_one (ε / 4) k
  let m := Nat.ceil (Real.log (4 / ε) / κ₃) + 1
  have hm_bound : (1 - κ₃) ^ m ≤ ε / 4 := by
    have hlog : Real.log (4 / ε) ≤ κ₃ * (m : ℝ) := by
      by_cases hε4 : ε / 4 ≥ 1
      · have h1 : Real.log (4 / ε) ≤ 0 :=
          Real.log_nonpos (by positivity) (by rw [div_le_one hε]; linarith)
        exact h1.trans (by positivity)
      · have hle : Real.log (4 / ε) / κ₃ ≤ (m : ℝ) := by
          have h1 : Real.log (4 / ε) / κ₃ ≤ Nat.ceil (Real.log (4 / ε) / κ₃) := Nat.le_ceil _
          have h2 : (Nat.ceil (Real.log (4 / ε) / κ₃) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast Nat.le_succ _
          exact h1.trans h2
        rwa [div_le_iff₀ hκ₃pos, mul_comm] at hle
    calc (1 - κ₃) ^ m ≤ (Real.exp (-κ₃)) ^ m := by
          have h1k : 0 ≤ 1 - κ₃ := by linarith
          gcongr
          linarith [Real.add_one_le_exp (-κ₃)]
      _ = Real.exp (-(κ₃ * (m : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.2 (by linarith)
      _ = ε / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hSRne : SR.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (nKST_pos _ _) hSRsmall)
  have hSCne : SC.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (nKST_pos _ _) hSCsmall)
  let Geff : Finset (Fin nR × Fin nC) :=
    G.filter fun e => IsEfficientEdge SR SC G u w κ₃ e
  let Gineff : Finset (Fin nR × Fin nC) :=
    G.filter fun e => ¬ IsEfficientEdge SR SC G u w κ₃ e
  obtain ⟨RS, CS, hRSsub, hCSsub, hRScard, hCScard, hEffUncov⟩ :=
    exists_sample_covering_efficient hε hκ₃le1 hm_bound hGsub u w hSRne hSCne
      Geff (Finset.filter_subset _ G) (fun e he => (Finset.mem_filter.1 he).2)
  refine ⟨RS, CS, hRSsub, hCSsub, hRScard.trans (le_max_right _ _),
    hCScard.trans (le_max_right _ _), ?_⟩
  let Uncov := G.filter fun e => ¬ ∃ I ⊆ RS, ∃ J ⊆ CS, EdgeInPiece G u w I J e
  have hnc : ({e ∈ G | ¬ ∃ I ⊆ RS, ∃ J ⊆ CS, EdgeInPiece G u w I J e} :
      Set (Fin nR × Fin nC)).ncard = Uncov.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [Uncov]
  have hncEff : ({e ∈ Geff | ¬ ∃ I ⊆ RS, ∃ J ⊆ CS, EdgeInPiece G u w I J e} :
      Set (Fin nR × Fin nC)).ncard =
      (Geff.filter fun e => ¬ ∃ I ⊆ RS, ∃ J ⊆ CS, EdgeInPiece G u w I J e).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  rw [hnc]
  rw [hncEff] at hEffUncov
  have hUncovSub : Uncov ⊆
      (Geff.filter fun e => ¬ ∃ I ⊆ RS, ∃ J ⊆ CS, EdgeInPiece G u w I J e) ∪ Gineff := by
    intro e he
    obtain ⟨heG, heU⟩ := Finset.mem_filter.1 he
    by_cases heff : IsEfficientEdge SR SC G u w κ₃ e
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heG, heff⟩, heU⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨heG, heff⟩)
  have hIneffCard : (Gineff.card : ℝ) ≤ (ε / 4) * (SR.card : ℝ) * (SC.card : ℝ) := by
    have hnc2 : ({e ∈ G | ¬ IsEfficientEdge SR SC G u w κ₃ e} :
        Set (Fin nR × Fin nC)).ncard = Gineff.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [Gineff]
    rw [← hnc2]
    exact card_inefficientEdges_le hε hGsub u w hSRsmall hSCsmall
  have hCardAdd : (Uncov.card : ℝ) ≤
      ((Geff.filter fun e => ¬ ∃ I ⊆ RS, ∃ J ⊆ CS, EdgeInPiece G u w I J e).card : ℝ) +
      (Gineff.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hUncovSub).trans (Finset.card_union_le _ _)
  linarith

/-- **Lemma `lem:kst` (`main.tex:751–781`)**: For any `ε > 0`, `k : ℕ`, submatrix `SR × SC`,
bipartite graph `G ⊆ SR ×ˢ SC`, and vectors `u, w` in `ℝ^k`, there exist subsets
`RS ⊆ SR` and `CS ⊆ SC` of size at most `kappa2 ε k` such that all but at most
`(ε / 2) * |SR| * |SC|` edges of `G` belong to at least one piece `P_{I, J}` with `I ⊆ RS`,
`J ⊆ CS`. -/
theorem exists_core_covering_pieces {nR nC k : ℕ} {ε : ℝ} (hε : 0 < ε)
    {SR : Finset (Fin nR)} {SC : Finset (Fin nC)} {G : Finset (Fin nR × Fin nC)}
    (hGsub : G ⊆ SR ×ˢ SC)
    (u : Fin nR → Fin k → ℝ) (w : Fin nC → Fin k → ℝ) :
    ∃ (RS : Finset (Fin nR)) (CS : Finset (Fin nC)),
      RS ⊆ SR ∧ CS ⊆ SC ∧ RS.card ≤ kappa2 ε k ∧ CS.card ≤ kappa2 ε k ∧
      (({e ∈ G | ¬ ∃ I ⊆ RS, ∃ J ⊆ CS, EdgeInPiece G u w I J e} :
        Set (Fin nR × Fin nC)).ncard : ℝ) ≤ (ε / 2) * (SR.card : ℝ) * (SC.card : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | _
  · refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Nat.zero_le _, Nat.zero_le _, ?_⟩
    have hemp : ({e ∈ G | ¬ ∃ I ⊆ (∅ : Finset (Fin nR)), ∃ J ⊆ (∅ : Finset (Fin nC)),
        EdgeInPiece G u w I J e} : Set (Fin nR × Fin nC)) = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro he
      refine ⟨∅, Subset.rfl, ∅, Subset.rfl, edgeInPiece_iff.2 ⟨?_, ?_, by simp, ?_, ?_, he⟩⟩
      · rw [isIndepSubset_iff]; exact linearIndependent_empty_type
      · rw [isIndepSubset_iff]; exact linearIndependent_empty_type
      · refine isPieceRow_iff.2 ⟨?_, fun _ hj => (Finset.notMem_empty _ hj).elim⟩
        rw [memSpanSubset_iff, Subsingleton.elim (u e.1) 0]; exact Submodule.zero_mem _
      · refine isPieceCol_iff.2 ⟨?_, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
        rw [memSpanSubset_iff, Subsingleton.elim (w e.2) 0]; exact Submodule.zero_mem _
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    positivity
  by_cases hSCsmall : SC.card < nKST (ε / 4) k
  · exact exists_core_covering_pieces_smallC hε hGsub u w hSCsmall
  by_cases hSRsmall : SR.card < nKST (ε / 4) k
  · exact exists_core_covering_pieces_smallR hε hGsub u w hSRsmall
  exact exists_core_covering_pieces_large hε hGsub u w (not_lt.1 hSRsmall) (not_lt.1 hSCsmall)

/-! ### Linear-algebraic inner-product uniqueness (`lem:linear`, `main.tex:797–803`) -/

/-- **Counterexample to the literal column-space wording of Lemma `lem:linear` (`main.tex:798`)**:
There exist `2 × 2` matrices `M₁, M₂`, vectors `a, b`, and pairs `(u₁, w₁), (u₂, w₂)` with
`M₁ *ᵥ u_i = a`, `M₂ *ᵥ w_i = b`, `u_i ∈ col(M₂)`, and `w_i ∈ col(M₁)`, yet
`u₁ ⬝ᵥ w₁ ≠ u₂ ⬝ᵥ w₂`. The proof in `main.tex:802` writes `u₁ = M₂ᵀ x` and `w₂ = M₁ᵀ y`, which
are linear combinations of the **rows** of `M₂` and `M₁`. -/
theorem not_inner_eq_of_mulVec_eq_colSpace :
    ∃ (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (a b u₁ w₁ u₂ w₂ : Fin 2 → ℝ),
      M₁.mulVec u₁ = a ∧ M₁.mulVec u₂ = a ∧
      M₂.mulVec w₁ = b ∧ M₂.mulVec w₂ = b ∧
      (∃ x₁, u₁ = M₂.mulVec x₁) ∧ (∃ x₂, u₂ = M₂.mulVec x₂) ∧
      (∃ y₁, w₁ = M₁.mulVec y₁) ∧ (∃ y₂, w₂ = M₁.mulVec y₂) ∧
      dotProduct u₁ w₁ ≠ dotProduct u₂ w₂ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let e₀ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
  refine ⟨M, M, 0, 0, 0, 0, e₀, e₀, ?_, ?_, ?_, ?_,
    ⟨0, by simp⟩, ⟨e₁, ?_⟩, ⟨0, by simp⟩, ⟨e₁, ?_⟩, ?_⟩
  · simp
  · ext i; fin_cases i <;> simp [M, e₀, Matrix.mulVec, dotProduct]
  · simp
  · ext i; fin_cases i <;> simp [M, e₀, Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [M, e₀, e₁, Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [M, e₀, e₁, Matrix.mulVec, dotProduct]
  · simp [e₀, dotProduct]

/-- **Repaired Lemma `lem:linear` (`main.tex:797–803`)**: If `M₁ *ᵥ u₁ = M₁ *ᵥ u₂`,
`M₂ *ᵥ w₁ = M₂ *ᵥ w₂`, `u₁` lies in the row space of `M₂` (`∃ x, u₁ = M₂ᵀ *ᵥ x`), and `w₂` lies
in the row space of `M₁` (`∃ y, w₂ = M₁ᵀ *ᵥ y`), then `u₁ ⬝ᵥ w₁ = u₂ ⬝ᵥ w₂`. -/
theorem inner_eq_of_mulVec_eq_rowSpace {m₁ m₂ k : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin k) ℝ) (M₂ : Matrix (Fin m₂) (Fin k) ℝ)
    {a : Fin m₁ → ℝ} {b : Fin m₂ → ℝ} {u₁ w₁ u₂ w₂ : Fin k → ℝ}
    (hu₁ : M₁.mulVec u₁ = a) (hu₂ : M₁.mulVec u₂ = a)
    (hw₁ : M₂.mulVec w₁ = b) (hw₂ : M₂.mulVec w₂ = b)
    (hrowU₁ : ∃ x : Fin m₂ → ℝ, u₁ = M₂ᵀ.mulVec x)
    (hrowW₂ : ∃ y : Fin m₁ → ℝ, w₂ = M₁ᵀ.mulVec y) :
    dotProduct u₁ w₁ = dotProduct u₂ w₂ := by
  obtain ⟨x, rfl⟩ := hrowU₁
  obtain ⟨y, rfl⟩ := hrowW₂
  have h1 : dotProduct (M₂ᵀ.mulVec x) w₁ = dotProduct (M₂ᵀ.mulVec x) (M₁ᵀ.mulVec y) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm (M₂ᵀ.mulVec x), Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hw₁, hw₂]
  have h2 : dotProduct (M₂ᵀ.mulVec x) (M₁ᵀ.mulVec y) = dotProduct u₂ (M₁ᵀ.mulVec y) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hu₁, hu₂]
  exact h1.trans h2

end Papers.arxiv_2311_00892
