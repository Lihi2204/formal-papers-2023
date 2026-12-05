module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "A New
   Upper Bound on the Maximal Error Resilience of Interactive Error-Correcting Codes",
   arXiv:2305.04376, https://arxiv.org/abs/2305.04376. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2305_04376.Defs
public import Papers.arxiv_2305_04376.Preliminaries

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source-Note Counterexamples for Preliminary and Intermediate Statements

This module provides compiling, unconditional counterexamples (under standard Lean axioms)
witnessing the literal-statement discrepancies documented in `README.md`
(`## Formalization Notes`) for `arXiv:2305.04376`. Each counterexample motivates the sharp
repair proved in `Preliminaries.lean`, `Attack2.lean`, and `Attack3.lean`, all of which feed
into the unmodified main impossibility theorem (`thm:13/47`) and Main Result in
`MainTheorem.lean`.

## Main results

* `Papers.arxiv_2305_04376.counterexample_thm_shearer`: disjoint cliques `r · K_m` refute
  literal `thm:shearer` (`main.tex:395`) for every `δ₀ > 0` and arbitrarily large `n`.
* `Papers.arxiv_2305_04376.counterexample_thm_turan`: `K₂ ⊔ K₂` on `4` vertices refutes
  literal `thm:turan` (`main.tex:407`) at `m = 3`.
* `Papers.arxiv_2305_04376.counterexample_cor_turan`: punctured Hadamard codes refute
  literal `cor:turan` (`main.tex:411`) without a lower bound on `K`.
* `Papers.arxiv_2305_04376.counterexample_cor_shearer`: blow-ups of punctured Hadamard
  codes refute literal `cor:shearer` (`main.tex:399`) for arbitrarily small `ε > 0` and
  arbitrarily large `K`.
* `Papers.arxiv_2305_04376.counterexample_lem_14_12`: repeated length-7 simplex code refutes
  literal `lem:14-12` (`main.tex:489`) under `K > (4 / ε)^(1 / 3)`.
* `Papers.arxiv_2305_04376.counterexample_lem_big_set`: `ε = 2`, `K = 4` refutes literal
  `lem:big-set` (`main.tex:609`) without `ε ≤ 1`.
* `Papers.arxiv_2305_04376.counterexample_lem_12_0_small_K`: repeated length-15 Hadamard
  code refutes literal `lem:12-0` (`main.tex:617`) under `K' > √(2 / ε)`.
* `Papers.arxiv_2305_04376.counterexample_lem_12_0_small_B`: a 1-bit advice protocol on
  `4096 > 3 / ε` inputs refutes the literal `x₂` bound `(1 / 2 + ε) * B` of `lem:12-0`
  (`main.tex:617`) when `B ≤ ε * (A + B)`.
-/

public section

namespace Papers.arxiv_2305_04376

open Finset

/-! ### Punctured Hadamard (simplex) code construction -/

/-- Elementary binomial upper bound `6 * K.choose 3 ≤ K ^ 3`. -/
private theorem six_mul_choose_three_le (K : ℕ) : 6 * K.choose 3 ≤ K ^ 3 := by
  have h1 : K.choose 3 * 6 = K * (K - 1) * (K - 2) := by
    have hdesc : K.descFactorial 3 = K * (K - 1) * (K - 2) := by
      rcases K with _ | _ | _ | k
      · decide
      · decide
      · decide
      · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
        have h1 : k + 3 - 1 = k + 2 := by omega
        have h2 : k + 3 - 2 = k + 1 := by omega
        rw [h1, h2]
        ring
    have hfact : Nat.factorial 3 = 6 := by decide
    rw [Nat.choose_eq_descFactorial_div_factorial, hfact, ← hdesc]
    exact Nat.div_mul_cancel (by rw [← hfact]; exact Nat.factorial_dvd_descFactorial K 3)
  have hprod : K * (K - 1) * (K - 2) ≤ K * K * K :=
    Nat.mul_le_mul (Nat.mul_le_mul_left K (Nat.sub_le K 1)) (Nat.sub_le K 2)
  have hpow : K * K * K = K ^ 3 := by ring
  omega

/-- Dot-product bit `⟨u, v⟩ mod 2` for vectors `u, v : Fin r → ZMod 2`. -/
private def hadamardBit {r : ℕ} (u v : Fin r → ZMod 2) : Bool :=
  decide ((∑ i : Fin r, u i * v i) = 1)

/-- Cardinality of nonzero vectors in `Fin r → ZMod 2` is `2 ^ r - 1`. -/
private theorem card_nonzero_zmod2 (r : ℕ) :
    Fintype.card {v : Fin r → ZMod 2 // v ≠ 0} = 2 ^ r - 1 := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

/-- Equivalence between `Fin (2 ^ r - 1)` and nonzero vectors in `Fin r → ZMod 2`. -/
private noncomputable def nonzeroEquiv (r : ℕ) :
    Fin (2 ^ r - 1) ≃ {v : Fin r → ZMod 2 // v ≠ 0} :=
  (Fintype.equivFinOfCardEq (card_nonzero_zmod2 r)).symm

/-- The punctured Hadamard (simplex) codeword of length `2 ^ r - 1` associated to
`u : Fin r → ZMod 2`. -/
private noncomputable def puncturedHadamard (r : ℕ) (u : Fin r → ZMod 2) :
    Fin (2 ^ r - 1) → Bool :=
  fun j ↦ hadamardBit u (nonzeroEquiv r j).1

/-- Any two distinct punctured Hadamard codewords in dimension `r ≥ 1` have exact Hamming
distance `2 ^ (r - 1)`. -/
private theorem hammingDist_puncturedHadamard {r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ : Fin r → ZMod 2} (hne : u₁ ≠ u₂) :
    hammingDist (puncturedHadamard r u₁) (puncturedHadamard r u₂) = 2 ^ (r - 1) := by
  classical
  have hex : ∃ i₀ : Fin r, u₁ i₀ ≠ u₂ i₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hdiff_ne : ∀ v : Fin r → ZMod 2,
      hadamardBit u₁ v ≠ hadamardBit u₂ v ↔ (∑ i : Fin r, (u₁ i - u₂ i) * v i) = 1 := by
    intro v
    have hsum : (∑ i : Fin r, (u₁ i - u₂ i) * v i) =
        (∑ i : Fin r, u₁ i * v i) - (∑ i : Fin r, u₂ i * v i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hadamardBit, hadamardBit, hsum]
    have haux : ∀ a b : ZMod 2, (decide (a = 1) ≠ decide (b = 1)) ↔ a - b = 1 := by decide
    exact haux _ _
  -- Count over all `v : Fin r → ZMod 2` using the involution flipping coordinate `i₀`.
  let flip : (Fin r → ZMod 2) → (Fin r → ZMod 2) :=
    fun v ↦ Function.update v i₀ (v i₀ + 1)
  have hflip_inv : Function.Involutive flip := by
    intro v
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp only [flip, Function.update_self]
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, h2, add_zero]
    · simp only [flip, Function.update_of_ne hi]
  have hu_diff : u₁ i₀ - u₂ i₀ = 1 := by
    have haux : ∀ a b : ZMod 2, a ≠ b → a - b = 1 := by decide
    exact haux _ _ hi₀
  have hflip_sum : ∀ v : Fin r → ZMod 2,
      (∑ i : Fin r, (u₁ i - u₂ i) * flip v i) =
        (∑ i : Fin r, (u₁ i - u₂ i) * v i) + 1 := by
    intro v
    rw [← Finset.add_sum_erase _ _ (mem_univ i₀), ← Finset.add_sum_erase _ _ (mem_univ i₀)]
    have hrest : (∑ i ∈ univ.erase i₀, (u₁ i - u₂ i) * flip v i) =
        ∑ i ∈ univ.erase i₀, (u₁ i - u₂ i) * v i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [flip, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    simp only [flip, Function.update_self, hu_diff, one_mul]
    ring
  let S1 := univ.filter fun v : Fin r → ZMod 2 ↦ (∑ i : Fin r, (u₁ i - u₂ i) * v i) = 1
  let S0 := univ.filter fun v : Fin r → ZMod 2 ↦ (∑ i : Fin r, (u₁ i - u₂ i) * v i) = 0
  have hS1_eq_S0 : S1.card = S0.card := by
    refine Finset.card_bij (fun v _ ↦ flip v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_sum v, hv.2]
      decide
    · intro v₁ _ v₂ _ heq
      exact hflip_inv.injective heq
    · intro v hv
      rw [Finset.mem_filter] at hv
      refine ⟨flip v, ?_, hflip_inv v⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_sum v, hv.2]
      decide
  have hS_tot : S1.card + S0.card = 2 ^ r := by
    have hdisj : Disjoint S1 S0 := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h0
      rw [h1] at h0
      exact absurd h0 (by decide)
    have hunion : S1 ∪ S0 = univ := by
      ext v
      simp only [S1, S0, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have haux : ∀ z : ZMod 2, z = 1 ∨ z = 0 := by decide
      exact haux _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have hS1_card : S1.card = 2 ^ (r - 1) := by
    have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
      cases r with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    omega
  -- Biject the Hamming-distance filter on `Fin (2^r - 1)` with `S1` (since `0 ∉ S1`).
  rw [← hS1_card, hammingDist]
  refine Finset.card_bij (fun j _ ↦ (nonzeroEquiv r j).1) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, (hdiff_ne _).mp hj.2⟩
  · intro j₁ _ j₂ _ heq
    exact (nonzeroEquiv r).injective (Subtype.ext heq)
  · intro v hv
    rw [Finset.mem_filter] at hv
    have hv_ne : v ≠ 0 := by
      intro h0
      subst h0
      simp at hv
    refine ⟨(nonzeroEquiv r).symm ⟨v, hv_ne⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [puncturedHadamard, puncturedHadamard, Equiv.apply_symm_apply]
      exact (hdiff_ne v).mpr hv.2
    · exact congrArg Subtype.val ((nonzeroEquiv r).apply_symm_apply ⟨v, hv_ne⟩)

/-- Repeat the punctured Hadamard codeword `rep` times to obtain length `rep * (2 ^ r - 1)`. -/
private noncomputable def repeatedHadamard (r rep : ℕ) (u : Fin r → ZMod 2) :
    Fin (rep * (2 ^ r - 1)) → Bool :=
  fun t ↦
    if h : 0 < 2 ^ r - 1 then
      puncturedHadamard r u ⟨t.1 % (2 ^ r - 1), Nat.mod_lt t.1 h⟩
    else false

/-- Distance of repeated punctured Hadamard codewords is `rep * 2 ^ (r - 1)`. -/
private theorem hammingDist_repeatedHadamard {r : ℕ} (hr : 1 ≤ r) (rep : ℕ)
    {u₁ u₂ : Fin r → ZMod 2} (hne : u₁ ≠ u₂) :
    hammingDist (repeatedHadamard r rep u₁) (repeatedHadamard r rep u₂) = rep * 2 ^ (r - 1) := by
  have hLpos : 0 < 2 ^ r - 1 := by
    have : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    omega
  set L := 2 ^ r - 1
  have hbij : hammingDist (repeatedHadamard r rep u₁) (repeatedHadamard r rep u₂) =
      ((univ : Finset (Fin rep)) ×ˢ
        (univ.filter fun j : Fin L ↦
          puncturedHadamard r u₁ j ≠ puncturedHadamard r u₂ j)).card := by
    rw [hammingDist]
    refine Finset.card_bij
      (fun t _ ↦
        (⟨t.1 / L, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.2 (Nat.mul_comm rep L))⟩,
          ⟨t.1 % L, Nat.mod_lt t.1 hLpos⟩)) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      have hne_t := ht.2
      dsimp only [repeatedHadamard] at hne_t
      split_ifs at hne_t with h
      · exact hne_t
      · exact (h hLpos).elim
    · intro t₁ _ t₂ _ heq
      have hq : t₁.1 / L = t₂.1 / L := Fin.mk.inj (Prod.mk.inj heq).1
      have hrm : t₁.1 % L = t₂.1 % L := Fin.mk.inj (Prod.mk.inj heq).2
      have hd1 := Nat.div_add_mod t₁.1 L
      have hd2 := Nat.div_add_mod t₂.1 L
      have hval : t₁.1 = t₂.1 := by rw [← hd1, ← hd2, hq, hrm]
      exact Fin.ext hval
    · rintro ⟨q, j⟩ hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      have hlt : q.1 * L + j.1 < rep * L := by
        have h1 : (q.1 + 1) * L ≤ rep * L := Nat.mul_le_mul_right L q.2
        have h2 : q.1 * L + j.1 < q.1 * L + L := Nat.add_lt_add_left j.2 _
        linarith
      refine ⟨⟨q.1 * L + j.1, hlt⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [repeatedHadamard]
        split_ifs with h
        · have hmod : (q.1 * L + j.1) % L = j.1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
          have hfin : (⟨(q.1 * L + j.1) % (2 ^ r - 1), Nat.mod_lt _ hLpos⟩ : Fin (2 ^ r - 1)) = j :=
            Fin.ext hmod
          rw [hfin]
          exact hp.2.2
        · exact (h hLpos).elim
      · apply Prod.ext
        · apply Fin.ext
          dsimp
          rw [mul_comm q.1 L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt j.2, add_zero]
        · apply Fin.ext
          dsimp
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
  rw [hbij, Finset.card_product, card_univ, Fintype.card_fin]
  exact congrArg (rep * ·) (hammingDist_puncturedHadamard hr hne)

/-! ### Counterexample 1: Literal `thm:shearer` (`main.tex:395`) -/

/-- Counterexample to the literal statement of Theorem `thm:shearer` (`arXiv:2305.04376`,
main.tex:395): for every `δ₀ > 0`, there exists `0 < δ < δ₀` such that for arbitrarily large
`n`, a disjoint union of `r` cliques of size `m` (`n = r * m`) has at most `δ * n^3` triangles
while every independent set has size at most `r < 1 / (4 * δ)`. -/
theorem counterexample_thm_shearer :
    ∀ δ₀ : ℝ, 0 < δ₀ → ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧
      ∀ N₀ : ℕ, ∃ n ≥ N₀, ∃ G : SimpleGraph (Fin n),
        ∃ _ : DecidableRel G.Adj,
          ((G.cliqueFinset 3).card : ℝ) ≤ δ * (n : ℝ) ^ 3 ∧
          ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → (s.card : ℝ) < 1 / (4 * δ) := by
  intro δ₀ hδ₀
  set r := ⌈1 / δ₀⌉₊ + 2
  have hr_ge3 : 3 ≤ r := by
    have : 1 ≤ ⌈1 / δ₀⌉₊ := Nat.ceil_pos.mpr (by positivity)
    omega
  have hr_pos : 0 < r := by omega
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr_ge3
  set δ : ℝ := 1 / (6 * (r : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < δ₀ := by
    have h1 : 1 / δ₀ < (r : ℝ) := by
      have hc : 1 / δ₀ ≤ (⌈1 / δ₀⌉₊ : ℝ) := Nat.le_ceil _
      have hr_eq : (r : ℝ) = (⌈1 / δ₀⌉₊ : ℝ) + 2 := by push_cast [r]; rfl
      linarith
    have h2 : 1 / (6 * (r : ℝ) ^ 2) < 1 / (r : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : 1 / (r : ℝ) < δ₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ₀).mp h1
      linarith
    linarith
  refine ⟨δ, hδ_pos, hδ_lt, fun N₀ ↦ ?_⟩
  set m := N₀ + 1
  set n := r * m
  have hn_ge : N₀ ≤ n := by
    have : m ≤ r * m := Nat.le_mul_of_pos_left m hr_pos
    omega
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ u ≠ v ∧ u.1 % r = v.1 % r
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  classical
  refine ⟨n, hn_ge, G, inferInstance, ?_, ?_⟩
  · -- Count triangles: each triangle lies inside one of the `r` residue classes of size `m`.
    let cls : Fin r → Finset (Fin n) := fun c ↦ univ.filter fun u : Fin n ↦ u.1 % r = c.1
    have hcls_card : ∀ c : Fin r, (cls c).card = m := by
      intro c
      rw [← Fintype.card_fin m, ← Finset.card_univ]
      refine Finset.card_bij
        (fun (u : Fin n) _ ↦
          (⟨u.1 / r, Nat.div_lt_of_lt_mul (by dsimp only [n]; exact u.2)⟩ : Fin m))
        ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_filter] at hu₁ hu₂
        have hq : u₁.1 / r = u₂.1 / r := Fin.mk.inj heq
        have hd1 := Nat.div_add_mod u₁.1 r
        have hd2 := Nat.div_add_mod u₂.1 r
        have hval : u₁.1 = u₂.1 := by rw [← hd1, ← hd2, hq, hu₁.2, hu₂.2]
        exact Fin.ext hval
      · intro q _
        have hlt : r * q.1 + c.1 < n := by
          have h1 : r * (q.1 + 1) ≤ r * m := Nat.mul_le_mul_left r q.2
          have h2 : r * q.1 + c.1 < r * q.1 + r := Nat.add_lt_add_left c.2 _
          have h3 : r * (q.1 + 1) = r * q.1 + r := by ring
          dsimp only [n]; omega
        refine ⟨⟨r * q.1 + c.1, hlt⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
        · apply Fin.ext; dsimp
          rw [Nat.mul_add_div hr_pos, Nat.div_eq_of_lt c.2, add_zero]
    have hsub : G.cliqueFinset 3 ⊆ univ.biUnion fun c : Fin r ↦ (cls c).powersetCard 3 := by
      intro t ht
      rw [SimpleGraph.mem_cliqueFinset_iff] at ht
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [ht.2]; omega)
      rw [Finset.mem_biUnion]
      refine ⟨⟨u.1 % r, Nat.mod_lt u.1 hr_pos⟩, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun w hw ↦ ?_, ht.2⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hwu : w = u
      · subst hwu; rfl
      · exact (ht.1 hw hu hwu).2
    have hcard_le : (G.cliqueFinset 3).card ≤ r * m.choose 3 := by
      calc
        (G.cliqueFinset 3).card
            ≤ (univ.biUnion fun c : Fin r ↦ (cls c).powersetCard 3).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ c : Fin r, ((cls c).powersetCard 3).card := Finset.card_biUnion_le
        _ = ∑ _c : Fin r, m.choose 3 := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.card_powersetCard, hcls_card c]
        _ = r * m.choose 3 := by
              rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hch : 6 * m.choose 3 ≤ m ^ 3 := six_mul_choose_three_le m
    have hnat : 6 * (G.cliqueFinset 3).card ≤ r * m ^ 3 := by
      have h1 := Nat.mul_le_mul_left 6 hcard_le
      have h2 := Nat.mul_le_mul_left r hch
      linarith
    have hR : (6 : ℝ) * ((G.cliqueFinset 3).card : ℝ) ≤ (r : ℝ) * (m : ℝ) ^ 3 := by
      exact_mod_cast hnat
    have hnR : (n : ℝ) = (r : ℝ) * (m : ℝ) := by exact_mod_cast rfl
    have hr2_pos : (0 : ℝ) < 6 * (r : ℝ) ^ 2 := by positivity
    rw [hnR, show δ * ((r : ℝ) * (m : ℝ)) ^ 3 = (r : ℝ) * (m : ℝ) ^ 3 / 6 by
      dsimp only [δ]; field_simp]
    linarith
  · -- Any independent set has at most one vertex per residue class, so `s.card ≤ r < 1 / (4 * δ)`.
    intro s hs
    have hinj : Set.InjOn (fun u : Fin n ↦ (⟨u.1 % r, Nat.mod_lt u.1 hr_pos⟩ : Fin r))
        (s : Set (Fin n)) := by
      intro u hu v hv heq
      by_contra hne
      exact hs hu hv hne ⟨hne, Fin.mk.inj heq⟩
    have hle : s.card ≤ r := by
      have h1 := Finset.card_le_card_of_injOn
        (fun u : Fin n ↦ (⟨u.1 % r, Nat.mod_lt u.1 hr_pos⟩ : Fin r))
        (fun _ _ ↦ Finset.mem_univ _) hinj
      simpa only [card_univ, Fintype.card_fin] using h1
    have hleR : (s.card : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hle
    have hinv : 1 / (4 * δ) = 3 * (r : ℝ) ^ 2 / 2 := by
      dsimp only [δ]; field_simp; ring
    rw [hinv]
    nlinarith

/-! ### Counterexample 2: Literal `thm:turan` (`main.tex:407`) -/

/-- Counterexample to the literal statement of Theorem `thm:turan` (`arXiv:2305.04376`,
main.tex:407): the disjoint union `K₂ ⊔ K₂` on `n = 4` vertices has `2 < 4^2 / (2 * 3)` edges
yet has no independent set of size `m = 3`. -/
theorem counterexample_thm_turan :
    ∃ G : SimpleGraph (Fin 4), ∃ _ : DecidableRel G.Adj,
      (G.edgeFinset.card : ℝ) < (Fintype.card (Fin 4) : ℝ) ^ 2 / (2 * (3 : ℕ)) ∧
      G.IndepSetFree 3 := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u ≠ v ∧ u.1 / 2 = v.1 / 2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  classical
  refine ⟨G, inferInstance, ?_, ?_⟩
  · have hcard : G.edgeFinset.card = 2 := by decide
    rw [hcard, Fintype.card_fin]
    norm_num
  · intro s hs
    have hinj : Set.InjOn (fun u : Fin 4 ↦ (⟨u.1 / 2, by omega⟩ : Fin 2)) (s : Set (Fin 4)) := by
      intro u hu v hv heq
      by_contra hne
      exact hs.1 hu hv hne ⟨hne, Fin.mk.inj heq⟩
    have hle : s.card ≤ 2 := by
      have h1 := Finset.card_le_card_of_injOn (fun u : Fin 4 ↦ (⟨u.1 / 2, by omega⟩ : Fin 2))
        (fun _ _ ↦ Finset.mem_univ _) hinj
      simpa only [card_univ, Fintype.card_fin] using h1
    have h3 : s.card = 3 := hs.2
    omega

/-! ### Counterexample 3: Literal `cor:turan` (`main.tex:411`) -/

/-- Counterexample to the literal statement of Corollary `cor:turan` (`arXiv:2305.04376`,
main.tex:411): for every `ε₀ > 0`, there exist `0 < ε < ε₀`, `K = 2^r`, and `K` binary strings
of length `2^r - 1` (the punctured Hadamard code) with zero unordered pairs of distance at
most `(1 / 2 + ε) * ℓ`, strictly below `ε * K^2 / 2`. -/
theorem counterexample_cor_turan :
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧
      ∃ (K ℓ : ℕ) (s : Fin K → Fin ℓ → Bool),
        ∃ _ : DecidableRel (closeGraph s ε).Adj,
          ((closeGraph s ε).edgeFinset.card : ℝ) < ε * (K : ℝ) ^ 2 / 2 := by
  intro ε₀ hε₀
  set r := max 2 ⌈1 / ε₀⌉₊
  have hr2 : 2 ≤ r := le_max_left _ _
  have hr1 : 1 ≤ r := by omega
  set M := 2 ^ r
  have hM_ge4 : 4 ≤ M := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr2
  set ε : ℝ := 1 / (2 * (M : ℝ))
  have hM_gt_r : r < M := Nat.lt_two_pow_self
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < ε₀ := by
    have h1 : 1 / ε₀ ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 2 _))
    have h2 : (r : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hM_gt_r
    have h3 : 1 / ε₀ < 2 * (M : ℝ) := by linarith
    have h4 : 1 < 2 * (M : ℝ) * ε₀ := (div_lt_iff₀ hε₀).mp h3
    rw [show ε = 1 / (2 * (M : ℝ)) from rfl, div_lt_iff₀ (by positivity)]
    linarith
  let eM : Fin M ≃ (Fin r → ZMod 2) :=
    (Fintype.equivFinOfCardEq (by simp [M])).symm
  let s : Fin M → Fin (M - 1) → Bool := fun i ↦ puncturedHadamard r (eM i)
  classical
  refine ⟨ε, hε_pos, hε_lt, M, M - 1, s, inferInstance, ?_⟩
  have hno_edge : (closeGraph s ε).edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ i j =>
      have hadj := (closeGraph_adj s ε).mp he
      have hne : eM i ≠ eM j := fun h ↦ hadj.1 (eM.injective h)
      have hdist := hammingDist_puncturedHadamard hr1 hne
      have hpow : 2 * 2 ^ (r - 1) = M := by
        dsimp only [M]
        rw [← pow_succ', Nat.sub_add_cancel hr1]
      have hdistR : (hammingDist (s i) (s j) : ℝ) = (M : ℝ) / 2 := by
        have hnat : 2 * hammingDist (s i) (s j) = M := by
          dsimp only [s]; rw [hdist, hpow]
        have hR : (2 : ℝ) * (hammingDist (s i) (s j) : ℝ) = (M : ℝ) := by exact_mod_cast hnat
        linarith
      have hle : (M : ℝ) / 2 ≤ (1 / 2 + ε) * ((M - 1 : ℕ) : ℝ) := by
        rw [← hdistR]; exact hadj.2
      have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      rw [hsub] at hle
      have hprod : (1 / 2 + ε) * ((M : ℝ) - 1) = (M : ℝ) / 2 - 1 / (2 * (M : ℝ)) := by
        dsimp only [ε]; field_simp; ring
      have hpos : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
      linarith
  rw [hno_edge, Finset.card_empty, Nat.cast_zero]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  positivity

/-! ### Counterexample 4: Literal `cor:shearer` (`main.tex:399`) -/

/-- Counterexample to the literal statement of Corollary `cor:shearer` (`arXiv:2305.04376`,
main.tex:399): for every `ε₀ > 0`, there exists `0 < ε < ε₀` such that for arbitrarily large
`K`, blowing up the `M = 2^r` punctured Hadamard codewords into `m`-fold copies (`K = M * m`)
yields strictly fewer than `ε * K^3 / 4` unordered triples of diameter `≤ (1 / 2 + ε) * ℓ`
(indeed at most `(2 / 3) * ε^2 * K^3`). -/
theorem counterexample_cor_shearer :
    ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧
      ∀ K₀ : ℕ, ∃ K ≥ K₀, ∃ (ℓ : ℕ) (s : Fin K → Fin ℓ → Bool),
        ∃ _ : DecidableRel (closeGraph s ε).Adj,
          (((closeGraph s ε).cliqueFinset 3).card : ℝ) < ε * (K : ℝ) ^ 3 / 4 := by
  intro ε₀ hε₀
  set r := max 4 ⌈1 / ε₀⌉₊
  have hr4 : 4 ≤ r := le_max_left _ _
  have hr1 : 1 ≤ r := by omega
  set M := 2 ^ r
  have hM_ge16 : 16 ≤ M := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr4
  set ε : ℝ := 1 / (2 * (M : ℝ))
  have hM_gt_r : r < M := Nat.lt_two_pow_self
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < ε₀ := by
    have h1 : 1 / ε₀ ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 4 _))
    have h2 : (r : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hM_gt_r
    have h3 : 1 / ε₀ < 2 * (M : ℝ) := by linarith
    have h4 : 1 < 2 * (M : ℝ) * ε₀ := (div_lt_iff₀ hε₀).mp h3
    rw [show ε = 1 / (2 * (M : ℝ)) from rfl, div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨ε, hε_pos, hε_lt, fun K₀ ↦ ?_⟩
  set m := K₀ + 1
  set K := M * m
  have hM_pos : 0 < M := by omega
  have hK_ge : K₀ ≤ K := by
    have : m ≤ M * m := Nat.le_mul_of_pos_left m hM_pos
    omega
  let eM : Fin M ≃ (Fin r → ZMod 2) :=
    (Fintype.equivFinOfCardEq (by simp [M])).symm
  let s : Fin K → Fin (M - 1) → Bool :=
    fun i ↦ puncturedHadamard r (eM ⟨i.1 % M, Nat.mod_lt i.1 hM_pos⟩)
  classical
  refine ⟨K, hK_ge, M - 1, s, inferInstance, ?_⟩
  -- Distinct groups have Hamming distance `M / 2 > (1 / 2 + ε) * (M - 1)`, hence no edges.
  have hsame_grp : ∀ i j : Fin K, (closeGraph s ε).Adj i j → i.1 % M = j.1 % M := by
    intro i j hadj
    by_contra hne_mod
    have hne : eM ⟨i.1 % M, Nat.mod_lt i.1 hM_pos⟩ ≠ eM ⟨j.1 % M, Nat.mod_lt j.1 hM_pos⟩ :=
      fun h ↦ hne_mod (Fin.mk.inj (eM.injective h))
    have hdist := hammingDist_puncturedHadamard hr1 hne
    have hpow : 2 * 2 ^ (r - 1) = M := by
      dsimp only [M]
      rw [← pow_succ', Nat.sub_add_cancel hr1]
    have hdistR : (hammingDist (s i) (s j) : ℝ) = (M : ℝ) / 2 := by
      have hnat : 2 * hammingDist (s i) (s j) = M := by
        dsimp only [s]; rw [hdist, hpow]
      have hR : (2 : ℝ) * (hammingDist (s i) (s j) : ℝ) = (M : ℝ) := by exact_mod_cast hnat
      linarith
    have hle := ((closeGraph_adj s ε).mp hadj).2
    rw [hdistR] at hle
    have hsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    rw [hsub] at hle
    have hprod : (1 / 2 + ε) * ((M : ℝ) - 1) = (M : ℝ) / 2 - 1 / (2 * (M : ℝ)) := by
      dsimp only [ε]; field_simp; ring
    have hpos : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
    linarith
  let cls : Fin M → Finset (Fin K) := fun c ↦ univ.filter fun i : Fin K ↦ i.1 % M = c.1
  have hcls_card : ∀ c : Fin M, (cls c).card = m := by
    intro c
    rw [← Fintype.card_fin m, ← Finset.card_univ]
    refine Finset.card_bij
      (fun (u : Fin K) _ ↦ (⟨u.1 / M, Nat.div_lt_of_lt_mul (by dsimp only [K]; exact u.2)⟩ : Fin m))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_filter] at hu₁ hu₂
      have hq : u₁.1 / M = u₂.1 / M := Fin.mk.inj heq
      have hd1 := Nat.div_add_mod u₁.1 M
      have hd2 := Nat.div_add_mod u₂.1 M
      have hval : u₁.1 = u₂.1 := by rw [← hd1, ← hd2, hq, hu₁.2, hu₂.2]
      exact Fin.ext hval
    · intro q _
      have hlt : M * q.1 + c.1 < K := by
        have h1 : M * (q.1 + 1) ≤ M * m := Nat.mul_le_mul_left M q.2
        have h2 : M * q.1 + c.1 < M * q.1 + M := Nat.add_lt_add_left c.2 _
        have h3 : M * (q.1 + 1) = M * q.1 + M := by ring
        dsimp only [K]; omega
      refine ⟨⟨M * q.1 + c.1, hlt⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.2]
      · apply Fin.ext; dsimp
        rw [Nat.mul_add_div hM_pos, Nat.div_eq_of_lt c.2, add_zero]
  have hsub : (closeGraph s ε).cliqueFinset 3 ⊆
      univ.biUnion fun c : Fin M ↦ (cls c).powersetCard 3 := by
    intro t ht
    rw [SimpleGraph.mem_cliqueFinset_iff] at ht
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [ht.2]; omega)
    rw [Finset.mem_biUnion]
    refine ⟨⟨u.1 % M, Nat.mod_lt u.1 hM_pos⟩, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_powersetCard]
    refine ⟨fun w hw ↦ ?_, ht.2⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hwu : w = u
    · subst hwu; rfl
    · exact hsame_grp w u (ht.1 hw hu hwu)
  have hcard_le : ((closeGraph s ε).cliqueFinset 3).card ≤ M * m.choose 3 := by
    calc
      ((closeGraph s ε).cliqueFinset 3).card
          ≤ (univ.biUnion fun c : Fin M ↦ (cls c).powersetCard 3).card := Finset.card_le_card hsub
      _ ≤ ∑ c : Fin M, ((cls c).powersetCard 3).card := Finset.card_biUnion_le
      _ = ∑ _c : Fin M, m.choose 3 := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.card_powersetCard, hcls_card c]
      _ = M * m.choose 3 := by
            rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hch : 6 * m.choose 3 ≤ m ^ 3 := six_mul_choose_three_le m
  have hnat : 6 * ((closeGraph s ε).cliqueFinset 3).card ≤ M * m ^ 3 := by
    have h1 := Nat.mul_le_mul_left 6 hcard_le
    have h2 := Nat.mul_le_mul_left M hch
    linarith
  have hR : (6 : ℝ) * (((closeGraph s ε).cliqueFinset 3).card : ℝ) ≤ (M : ℝ) * (m : ℝ) ^ 3 := by
    exact_mod_cast hnat
  have hKR : (K : ℝ) = (M : ℝ) * (m : ℝ) := by exact_mod_cast rfl
  have hMR : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge16
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hrhs : ε * (K : ℝ) ^ 3 / 4 = (M : ℝ) ^ 2 * (m : ℝ) ^ 3 / 8 := by
    rw [hKR]; dsimp only [ε]; field_simp; ring
  rw [hrhs]
  have hm3_pos : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have hcmp : (M : ℝ) * (m : ℝ) ^ 3 / 6 < (M : ℝ) ^ 2 * (m : ℝ) ^ 3 / 8 := by
    have : 4 * (M : ℝ) < 3 * (M : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith

/-! ### Counterexample 5: Literal `lem:14-12` (`main.tex:489`) -/

/-- Counterexample to the literal statement of Lemma `lem:14-12` (`arXiv:2305.04376`,
main.tex:489): with `ε = 1 / 100`, `K = 8 > (4 / ε)^(1 / 3)`, `B = 0`, and `A = 7 * 10^7`
(satisfying `A + B ≥ 3 * log(1 / ε) / ε^3`), the repeated length-7 simplex code forces
every choice of three distinct inputs and every transcript `T` to incur at least
`(2 / 7) * A > (1 / 4 + 3 * ε / 2) * A + 1` corruptions on at least one of the three inputs. -/
theorem counterexample_lem_14_12 :
    let ε : ℝ := 1 / 100
    let A : ℕ := 7 * 10 ^ 7
    ∃ (X : Type) (_ : Fintype X) (P : InteractiveProtocol X A),
      0 < ε ∧ ε < 1 / 10 ∧
      (4 / ε) ^ (1 / 3 : ℝ) < (Fintype.card X : ℝ) ∧
      3 * Real.log (1 / ε) / ε ^ 3 ≤ (aliceCount P.speaker + bobCount P.speaker : ℝ) ∧
      ∀ x₁ x₂ x₃ : X, x₁ ≠ x₂ → x₂ ≠ x₃ → x₁ ≠ x₃ →
        ∀ T : Fin A → Bool,
          ∃ y : X, (y = x₁ ∨ y = x₂ ∨ y = x₃) ∧
            (1 / 4 + 3 * ε / 2) * aliceCount P.speaker + (1 / 2 + ε) * bobCount P.speaker + 1 <
              (corruptions P (OnlineAdversary.ofTarget T) y : ℝ) := by
  intro ε A
  let X := Fin 3 → ZMod 2
  have hA_eq : 10 ^ 7 * (2 ^ 3 - 1) = A := by norm_num [A]
  let P : InteractiveProtocol X A :=
    { speaker := fun _ ↦ .alice
      aliceSend := fun x t _ ↦ repeatedHadamard 3 (10 ^ 7) x ⟨t.1, by omega⟩
      bobSend := fun _ _ ↦ false }
  have hA_cnt : aliceCount P.speaker = A := by
    rw [aliceCount_eq_card]
    simp [P]
  have hB_cnt : bobCount P.speaker = 0 := by
    have := aliceCount_add_bobCount P.speaker
    omega
  have hcardX : Fintype.card X = 8 := by
    simp [X]
  refine ⟨X, inferInstance, P, by norm_num [ε], by norm_num [ε], ?_, ?_, ?_⟩
  · -- `400 ^ (1 / 3) < 8` since `400 < 8^3 = 512`.
    rw [hcardX]
    have h400 : (4 / ε : ℝ) = 400 := by norm_num [ε]
    rw [h400]
    have h512 : (400 : ℝ) ^ (1 / 3 : ℝ) < (512 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have h8 : (512 : ℝ) ^ (1 / 3 : ℝ) = 8 := by
      have hpow : (512 : ℝ) = (8 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [hpow, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  · -- `3 * log(100) / 0.01^3 ≤ 7 * 10^7`, using `log(100) ≤ 20`.
    rw [hA_cnt, hB_cnt, Nat.cast_zero, add_zero]
    have h100 : 1 / ε = 100 := by norm_num [ε]
    rw [h100]
    have hlog : Real.log 100 ≤ 20 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 16)
      have h2 : Real.log 100 = 2 * Real.log 10 := by
        have : (100 : ℝ) = 10 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; norm_num
      have h3 : Real.log 10 ≤ 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hε3 : ε ^ 3 = (1 : ℝ) / 10 ^ 6 := by norm_num [ε]
    rw [hε3]
    have hA_val : (A : ℝ) = 7 * 10 ^ 7 := by norm_num [A]
    rw [hA_val]
    linarith
  · intro x₁ x₂ x₃ h12 h23 h13 T
    have hcor : ∀ y : X,
        corruptions P (OnlineAdversary.ofTarget T) y =
          hammingDist (repeatedHadamard 3 (10 ^ 7) y) (fun t ↦ T ⟨t.1, by omega⟩) := by
      intro y
      rw [corruptions_ofTarget_eq_add]
      have hbob0 : #{t : Fin A | P.speaker t = .bob ∧ bobResponse P T t ≠ T t} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ ⟨hsp, _⟩; exact Party.noConfusion hsp
      rw [hbob0, add_zero, hammingDist]
      refine Finset.card_bij (fun (t : Fin A) _ ↦ (⟨t.1, by omega⟩ : Fin (10 ^ 7 * (2 ^ 3 - 1))))
        ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hne := ht.2.2
        rw [aliceResponse_eq] at hne
        exact hne
      · intro t₁ _ t₂ _ heq
        exact Fin.ext (Fin.mk.inj heq)
      · intro t ht
        rw [Finset.mem_filter] at ht
        refine ⟨⟨t.1, by omega⟩, ?_, Fin.ext rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, rfl, ?_⟩
        rw [aliceResponse_eq]
        exact ht.2
    let T' : Fin (10 ^ 7 * (2 ^ 3 - 1)) → Bool := fun t ↦ T ⟨t.1, by omega⟩
    have hd12 : hammingDist (repeatedHadamard 3 (10 ^ 7) x₁) (repeatedHadamard 3 (10 ^ 7) x₂) =
        4 * 10 ^ 7 := by
      rw [hammingDist_repeatedHadamard (by omega) (10 ^ 7) h12]; norm_num
    have hd23 : hammingDist (repeatedHadamard 3 (10 ^ 7) x₂) (repeatedHadamard 3 (10 ^ 7) x₃) =
        4 * 10 ^ 7 := by
      rw [hammingDist_repeatedHadamard (by omega) (10 ^ 7) h23]; norm_num
    have hd13 : hammingDist (repeatedHadamard 3 (10 ^ 7) x₁) (repeatedHadamard 3 (10 ^ 7) x₃) =
        4 * 10 ^ 7 := by
      rw [hammingDist_repeatedHadamard (by omega) (10 ^ 7) h13]; norm_num
    have htri12 := hammingDist_triangle (repeatedHadamard 3 (10 ^ 7) x₁) T'
      (repeatedHadamard 3 (10 ^ 7) x₂)
    have htri23 := hammingDist_triangle (repeatedHadamard 3 (10 ^ 7) x₂) T'
      (repeatedHadamard 3 (10 ^ 7) x₃)
    have htri13 := hammingDist_triangle (repeatedHadamard 3 (10 ^ 7) x₁) T'
      (repeatedHadamard 3 (10 ^ 7) x₃)
    rw [hammingDist_comm T'] at htri12 htri23 htri13
    set d₁ := hammingDist (repeatedHadamard 3 (10 ^ 7) x₁) T'
    set d₂ := hammingDist (repeatedHadamard 3 (10 ^ 7) x₂) T'
    set d₃ := hammingDist (repeatedHadamard 3 (10 ^ 7) x₃) T'
    have hsum : 6 * 10 ^ 7 ≤ d₁ + d₂ + d₃ := by omega
    have hge : 2 * 10 ^ 7 ≤ d₁ ∨ 2 * 10 ^ 7 ≤ d₂ ∨ 2 * 10 ^ 7 ≤ d₃ := by omega
    have hnum : (1 / 4 + 3 * ε / 2) * A + (1 / 2 + ε) * (0 : ℕ) + 1 < (2 * 10 ^ 7 : ℝ) := by
      norm_num [ε, A]
    rw [hA_cnt, hB_cnt]
    rcases hge with h1 | h2 | h3
    · refine ⟨x₁, Or.inl rfl, ?_⟩
      rw [hcor x₁]
      have h1R : (2 * 10 ^ 7 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast h1
      linarith
    · refine ⟨x₂, Or.inr (Or.inl rfl), ?_⟩
      rw [hcor x₂]
      have h2R : (2 * 10 ^ 7 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast h2
      linarith
    · refine ⟨x₃, Or.inr (Or.inr rfl), ?_⟩
      rw [hcor x₃]
      have h3R : (2 * 10 ^ 7 : ℝ) ≤ (d₃ : ℝ) := by exact_mod_cast h3
      linarith

/-! ### Counterexample 6: Literal `lem:big-set` (`main.tex:609`) -/

/-- Counterexample to the literal statement of Lemma `lem:big-set` (`arXiv:2305.04376`,
main.tex:609) when `ε > 0` is unrestricted: for `ε = 2` and `K = 4`, `K^ε - 1 / ε = 15.5 > 4`,
so no subset `Γ ⊆ Fin 4` can have cardinality `≥ K^ε - 1 / ε`. -/
theorem counterexample_lem_big_set :
    let ε : ℝ := 2
    0 < ε ∧
    ∀ Γ : Finset (Fin 4), (Γ.card : ℝ) < (Fintype.card (Fin 4) : ℝ) ^ ε - 1 / ε := by
  refine ⟨by norm_num, fun Γ ↦ ?_⟩
  have hle : Γ.card ≤ 4 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ Γ
  have hleR : (Γ.card : ℝ) ≤ 4 := Nat.cast_le.mpr hle
  rw [Fintype.card_fin]
  norm_num
  linarith

/-! ### Counterexamples 7 & 8: Literal `lem:12-0` (`main.tex:617`) -/

/-- First counterexample to the literal statement of Lemma `lem:12-0` (`arXiv:2305.04376`,
main.tex:617): with `ε = 1 / 100`, `K' = 16 > √(2 / ε)`, `B = 0`, and `A = 15 * 10^6`
(satisfying `A + B > 3 * log(1 / ε) / ε^3`), the repeated length-15 Hadamard code has pairwise
distance `(8 / 15) * A > (1 / 2 + 2 * ε) * A`. -/
theorem counterexample_lem_12_0_small_K :
    let ε : ℝ := 1 / 100
    let A : ℕ := 15 * 10 ^ 6
    ∃ (X : Type) (_ : Fintype X) (P : InteractiveProtocol X A),
      0 < ε ∧
      Real.sqrt (2 / ε) < (Fintype.card X : ℝ) ∧
      3 * Real.log (1 / ε) / ε ^ 3 < (aliceCount P.speaker + bobCount P.speaker : ℝ) ∧
      ∀ x₁ x₂ : X, x₁ ≠ x₂ →
        ∀ T₁ T₂ : Fin A → Bool,
          bobView P (OnlineAdversary.ofTarget T₁) x₁ =
            bobView P (OnlineAdversary.ofTarget T₂) x₂ →
          (corruptions P (OnlineAdversary.ofTarget T₂) x₂ : ℝ) ≤
            (1 / 2 + ε) * bobCount P.speaker →
          (1 / 2 + 2 * ε) * aliceCount P.speaker + (1 / 2 + ε) * bobCount P.speaker <
            (corruptions P (OnlineAdversary.ofTarget T₁) x₁ : ℝ) := by
  intro ε A
  let X := Fin 4 → ZMod 2
  have hA_eq : 10 ^ 6 * (2 ^ 4 - 1) = A := by norm_num [A]
  let P : InteractiveProtocol X A :=
    { speaker := fun _ ↦ .alice
      aliceSend := fun x t _ ↦ repeatedHadamard 4 (10 ^ 6) x ⟨t.1, by omega⟩
      bobSend := fun _ _ ↦ false }
  have hA_cnt : aliceCount P.speaker = A := by
    rw [aliceCount_eq_card]; simp [P]
  have hB_cnt : bobCount P.speaker = 0 := by
    have := aliceCount_add_bobCount P.speaker; omega
  have hcardX : Fintype.card X = 16 := by simp [X]
  refine ⟨X, inferInstance, P, by norm_num [ε], ?_, ?_, ?_⟩
  · rw [hcardX]
    have hsq : Real.sqrt (2 / ε) < Real.sqrt 256 :=
      Real.sqrt_lt_sqrt (by norm_num [ε]) (by norm_num [ε])
    have h16 : Real.sqrt 256 = 16 := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · rw [hA_cnt, hB_cnt, Nat.cast_zero, add_zero]
    have h100 : 1 / ε = 100 := by norm_num [ε]
    rw [h100]
    have hlog : Real.log 100 < 5 := by
      have h3 : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have he5 : (100 : ℝ) < Real.exp 5 := by
        have heq : Real.exp 1 ^ 5 = Real.exp 5 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h4 : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ h3 (by norm_num) (by omega)
        rw [heq] at h4
        norm_num at h4
        linarith
      rw [← Real.log_exp 5]
      exact Real.log_lt_log (by norm_num) he5
    have hε3 : ε ^ 3 = (1 : ℝ) / 10 ^ 6 := by norm_num [ε]
    rw [hε3]
    have hA_val : (A : ℝ) = 15 * 10 ^ 6 := by norm_num [A]
    rw [hA_val]
    linarith
  · intro x₁ x₂ hne T₁ T₂ hv hcor2
    rw [hB_cnt] at hcor2
    rw [hA_cnt, hB_cnt]
    have hT_eq : T₁ = T₂ := by
      funext t
      have ht := congrFun hv t
      rw [bobView_ofTarget_eq, bobView_ofTarget_eq] at ht
      simpa only [P, ↓reduceIte] using ht
    subst hT_eq
    have hcor : ∀ y : X,
        corruptions P (OnlineAdversary.ofTarget T₁) y =
          hammingDist (repeatedHadamard 4 (10 ^ 6) y) (fun t ↦ T₁ ⟨t.1, by omega⟩) := by
      intro y
      rw [corruptions_ofTarget_eq_add]
      have hbob0 : #{t : Fin A | P.speaker t = .bob ∧ bobResponse P T₁ t ≠ T₁ t} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ ⟨hsp, _⟩; exact Party.noConfusion hsp
      rw [hbob0, add_zero, hammingDist]
      refine Finset.card_bij (fun (t : Fin A) _ ↦ (⟨t.1, by omega⟩ : Fin (10 ^ 6 * (2 ^ 4 - 1))))
        ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hne := ht.2.2
        rw [aliceResponse_eq] at hne
        exact hne
      · intro t₁ _ t₂ _ heq
        exact Fin.ext (Fin.mk.inj heq)
      · intro t ht
        rw [Finset.mem_filter] at ht
        refine ⟨⟨t.1, by omega⟩, ?_, Fin.ext rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, rfl, ?_⟩
        rw [aliceResponse_eq]
        exact ht.2
    have hcor2_zero : corruptions P (OnlineAdversary.ofTarget T₁) x₂ = 0 := by
      have hle : (corruptions P (OnlineAdversary.ofTarget T₁) x₂ : ℝ) ≤ 0 := by
        simpa using hcor2
      exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    rw [hcor x₂, hammingDist_eq_zero] at hcor2_zero
    rw [hcor x₁, ← hcor2_zero, hammingDist_repeatedHadamard (by omega) (10 ^ 6) hne]
    norm_num [ε, A]

/-- Second counterexample to the literal statement of Lemma `lem:12-0` (`arXiv:2305.04376`,
main.tex:617), showing that even when `K' = 4096 > 3 / ε` (`ε = 1 / 1000`), the literal `x₂`
corruption bound `(1 / 2 + ε) * B` (without an `ε * A` term) fails when `B = 1 ≤ ε * (A + B)`:
Bob sends his 1-bit advice `α : Bool` in round 0, and Alice responds with a codeword from one
of two disjoint halves of the length-127 Hadamard code according to the bit she received. -/
theorem counterexample_lem_12_0_small_B :
    let ε : ℝ := 1 / 1000
    let rep : ℕ := 2 * 10 ^ 8
    let A : ℕ := 127 * rep
    let n : ℕ := A + 1
    let X := (Fin 6 → ZMod 2) × (Fin 6 → ZMod 2)
    ∃ (speaker : Fin n → Party)
      (aliceSend : X → (t : Fin n) → (Fin t → Bool) → Bool)
      (bobSend : Bool → (t : Fin n) → (Fin t → Bool) → Bool),
      0 < ε ∧
      3 / ε ≤ (Fintype.card X : ℝ) ∧
      3 * Real.log (1 / ε) / ε ^ 3 < (n : ℝ) ∧
      ∀ x₁ x₂ : X, x₁ ≠ x₂ →
        ∃ α : Bool,
          let P : InteractiveProtocol X n := ⟨speaker, aliceSend, bobSend α⟩
          ∀ T₁ T₂ : Fin n → Bool,
            bobView P (OnlineAdversary.ofTarget T₁) x₁ =
              bobView P (OnlineAdversary.ofTarget T₂) x₂ →
            (corruptions P (OnlineAdversary.ofTarget T₂) x₂ : ℝ) ≤
              (1 / 2 + ε) * bobCount speaker →
            (1 / 2 + 2 * ε) * aliceCount speaker + (1 / 2 + ε) * bobCount speaker <
              (corruptions P (OnlineAdversary.ofTarget T₁) x₁ : ℝ) := by
  intro ε rep A n X
  have hA_eq : rep * (2 ^ 7 - 1) = A := by norm_num [A, rep]
  -- Embed `(b, u) : Bool × (Fin 6 → ZMod 2)` injectively into `Fin 7 → ZMod 2`.
  let embed : Bool → (Fin 6 → ZMod 2) → (Fin 7 → ZMod 2) :=
    fun b u i ↦ if h : i.1 < 6 then u ⟨i.1, h⟩ else if b then 1 else 0
  have hembed_inj : ∀ b₁ b₂ u₁ u₂, embed b₁ u₁ = embed b₂ u₂ → b₁ = b₂ ∧ u₁ = u₂ := by
    intro b₁ b₂ u₁ u₂ h
    have hb : b₁ = b₂ := by
      have h6 := congrFun h ⟨6, by omega⟩
      simp only [embed, lt_self_iff_false, ↓reduceDIte] at h6
      cases b₁ <;> cases b₂ <;> first | rfl | exact absurd h6 (by decide)
    refine ⟨hb, funext fun i ↦ ?_⟩
    have hi := congrFun h ⟨i.1, by omega⟩
    simpa only [embed, i.2, ↓reduceDIte] using hi
  let speaker : Fin n → Party := fun t ↦ if t.1 = 0 then .bob else .alice
  let aliceSend : X → (t : Fin n) → (Fin t → Bool) → Bool := fun x t hist ↦
    if h : 0 < t.1 then
      let b := hist ⟨0, h⟩
      let u := if b then x.2 else x.1
      repeatedHadamard 7 rep (embed b u) ⟨t.1 - 1, by omega⟩
    else false
  let bobSend : Bool → (t : Fin n) → (Fin t → Bool) → Bool := fun α _ _ ↦ α
  have hB_cnt : bobCount speaker = 1 := by
    rw [bobCount_eq_card]
    have hsing : (univ.filter fun t : Fin n ↦ speaker t = .bob) = {⟨0, by omega⟩} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_singleton, speaker]
      constructor
      · intro h
        by_cases h0 : t.1 = 0
        · exact Fin.ext h0
        · simp [h0] at h
      · rintro rfl; simp
    rw [hsing, Finset.card_singleton]
  have hA_cnt : aliceCount speaker = A := by
    have htot := aliceCount_add_bobCount speaker
    omega
  refine ⟨speaker, aliceSend, bobSend, by norm_num [ε], ?_, ?_, ?_⟩
  · -- `3 / (1/1000) = 3000 ≤ 4096 = 2^6 * 2^6`.
    have hcard : Fintype.card X = 4096 := by
      simp [X]
    rw [hcard]
    norm_num [ε]
  · -- `3 * log(1000) / 0.001^3 < 127 * 2 * 10^8 + 1`.
    have h1000 : 1 / ε = 1000 := by norm_num [ε]
    rw [h1000]
    have hlog : Real.log 1000 < 8 := by
      have h3 : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have h8 : (1000 : ℝ) < Real.exp 8 := by
        have hpow : (2.7 : ℝ) ^ 8 < Real.exp 1 ^ 8 := pow_lt_pow_left₀ h3 (by norm_num) (by omega)
        have heq : Real.exp 1 ^ 8 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
        rw [heq] at hpow
        norm_num at hpow
        linarith
      rw [← Real.log_exp 8]
      exact Real.log_lt_log (by norm_num) h8
    have hε3 : ε ^ 3 = (1 : ℝ) / 10 ^ 9 := by norm_num [ε]
    rw [hε3]
    have hn_val : (n : ℝ) = 127 * (2 * 10 ^ 8) + 1 := by norm_num [n, A, rep]
    rw [hn_val]
    linarith
  · intro x₁ x₂ hne
    -- Choose advice `α` distinguishing `x₁` and `x₂`.
    have hbranch : x₁.1 ≠ x₂.1 ∨ x₁.2 ≠ x₂.2 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    let α : Bool := if x₁.1 ≠ x₂.1 then false else true
    refine ⟨α, fun T₁ T₂ hv hcor2 ↦ ?_⟩
    let P : InteractiveProtocol X n := ⟨speaker, aliceSend, bobSend α⟩
    rw [hB_cnt] at hcor2
    rw [hA_cnt, hB_cnt]
    -- Since `(1 / 2 + 1 / 1000) * 1 < 1`, `corruptions` on `x₂` must be `0`.
    have hcor2_zero : corruptions P (OnlineAdversary.ofTarget T₂) x₂ = 0 := by
      have hlt1 : (corruptions P (OnlineAdversary.ofTarget T₂) x₂ : ℝ) < 1 := by
        have : (1 / 2 + ε) * (1 : ℕ) < 1 := by norm_num [ε]
        linarith
      have hnat : corruptions P (OnlineAdversary.ofTarget T₂) x₂ < 1 := by exact_mod_cast hlt1
      omega
    -- On round 0 (Bob), `T₂ 0 = α`, and on rounds `1..A` (Alice), `T₁ t = T₂ t = codeword(α, x₂)`.
    have hT2_0 : T₂ ⟨0, by omega⟩ = α := by
      rw [corruptions_ofTarget_eq_add] at hcor2_zero
      have hb0 : #{t : Fin n | P.speaker t = .bob ∧ bobResponse P T₂ t ≠ T₂ t} = 0 := by omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb0
      by_contra hne0
      refine hb0 (x := ⟨0, by omega⟩) (Finset.mem_univ _) ⟨by simp [P, speaker], ?_⟩
      rw [bobResponse_eq]
      exact fun h ↦ hne0 h.symm
    have hT_alice_eq : ∀ j : Fin A, T₁ ⟨j.1 + 1, by omega⟩ = T₂ ⟨j.1 + 1, by omega⟩ := by
      intro j
      have hvt := congrFun hv ⟨j.1 + 1, by omega⟩
      rw [bobView_ofTarget_eq, bobView_ofTarget_eq] at hvt
      have hsp : speaker ⟨j.1 + 1, by omega⟩ = .alice := by simp [speaker]
      simpa only [hsp, ↓reduceIte] using hvt
    let c₂ : Fin (rep * (2 ^ 7 - 1)) → Bool :=
      repeatedHadamard 7 rep (embed α (if α then x₂.2 else x₂.1))
    have hT2_code : ∀ j : Fin (rep * (2 ^ 7 - 1)), T₂ ⟨j.1 + 1, by omega⟩ = c₂ j := by
      intro j
      rw [corruptions_ofTarget_eq_add] at hcor2_zero
      have ha0 : #{t : Fin n | P.speaker t = .alice ∧ aliceResponse P x₂ T₂ t ≠ T₂ t} = 0 := by
        omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at ha0
      have heq : aliceResponse P x₂ T₂ ⟨j.1 + 1, by omega⟩ = T₂ ⟨j.1 + 1, by omega⟩ := by
        by_contra hne_j
        exact ha0 (x := ⟨j.1 + 1, by omega⟩) (Finset.mem_univ _) ⟨by simp [P, speaker], hne_j⟩
      rw [← heq, aliceResponse_eq]
      have hpos : 0 < j.1 + 1 := by omega
      have hsp0 : speaker ⟨0, by omega⟩ = .bob := by simp [speaker]
      dsimp only [P, aliceSend, c₂]
      simp only [hpos, ↓reduceDIte, hsp0, ↓reduceIte, hT2_0, Nat.add_sub_cancel, Fin.eta]
    -- On `x₁`, Alice receives `b₁ := T₁ 0`, sending `c₁ := codeword(b₁, x₁) ≠ c₂`.
    let b₁ : Bool := T₁ ⟨0, by omega⟩
    let c₁ : Fin (rep * (2 ^ 7 - 1)) → Bool :=
      repeatedHadamard 7 rep (embed b₁ (if b₁ then x₁.2 else x₁.1))
    have hu_ne : embed b₁ (if b₁ then x₁.2 else x₁.1) ≠ embed α (if α then x₂.2 else x₂.1) := by
      intro heq
      obtain ⟨hb, hu⟩ := hembed_inj _ _ _ _ heq
      rw [hb] at hu
      by_cases h1 : x₁.1 ≠ x₂.1
      · have hα : α = false := by simp [α, h1]
        rw [hα] at hu
        exact h1 hu
      · have h1eq : x₁.1 = x₂.1 := not_ne_iff.mp h1
        have hα : α = true := by simp [α, h1eq]
        rw [hα] at hu
        rcases hbranch with h1' | h2'
        · exact h1 h1'
        · exact h2' hu
    have hcor1_ge : hammingDist c₁ c₂ ≤ corruptions P (OnlineAdversary.ofTarget T₁) x₁ := by
      rw [corruptions_ofTarget_eq_add]
      refine le_trans ?_ (Nat.le_add_right _ _)
      rw [hammingDist]
      refine Finset.card_le_card_of_injOn (fun j ↦ (⟨j.1 + 1, by omega⟩ : Fin n)) ?_ ?_
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, by simp [P, speaker], ?_⟩
        have hT1_j : T₁ ⟨j.1 + 1, by omega⟩ = c₂ j := by
          rw [hT_alice_eq ⟨j.1, by omega⟩, hT2_code j]
        have hresp1 : aliceResponse P x₁ T₁ ⟨j.1 + 1, by omega⟩ = c₁ j := by
          rw [aliceResponse_eq]
          have hpos : 0 < j.1 + 1 := by omega
          have hsp0 : speaker ⟨0, by omega⟩ = .bob := by simp [speaker]
          dsimp only [P, aliceSend, c₁, b₁]
          simp only [hpos, ↓reduceDIte, hsp0, ↓reduceIte, Nat.add_sub_cancel, Fin.eta]
        rw [hresp1, hT1_j]
        exact hj.2
      · intro j₁ _ j₂ _ heq
        have hv : j₁.1 + 1 = j₂.1 + 1 := Fin.mk.inj heq
        exact Fin.ext (by omega)
    have hdist_val : hammingDist c₁ c₂ = rep * 64 := by
      dsimp only [c₁, c₂]
      rw [hammingDist_repeatedHadamard (by omega) rep hu_ne]
      norm_num
    rw [hdist_val] at hcor1_ge
    have hcor1R : ((rep * 64 : ℕ) : ℝ) ≤ (corruptions P (OnlineAdversary.ofTarget T₁) x₁ : ℝ) :=
      Nat.cast_le.mpr hcor1_ge
    have hnum : (1 / 2 + 2 * ε) * A + (1 / 2 + ε) * (1 : ℕ) < ((rep * 64 : ℕ) : ℝ) := by
      norm_num [ε, A, rep]
    exact lt_of_lt_of_le hnum hcor1R

end Papers.arxiv_2305_04376

end
