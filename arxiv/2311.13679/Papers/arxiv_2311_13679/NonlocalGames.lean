module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Slote, "Parity vs. AC0 with simple
   quantum preprocessing", arXiv:2311.13679, https://arxiv.org/abs/2311.13679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2311_13679.DecisionTrees
public import Papers.arxiv_2311_13679.Indistinguishability
public import Papers.arxiv_2311_13679.NonlocalChannel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Section 2 (Part B): Nonlocal Parity Games, Theorem 4, and Corollary 5

Formalizes the nonlocal game reduction and approximate-degree bounds of Section 2 (`sec:nlgs`) of
`arXiv:2311.13679`:

- **Lemma 3 (`lem:to-nlgs`)**: exact variable-output form (`lemma3_to_var_nonlocal_game`) and
  padded fixed-`2 ^ d` form (`lemma3_to_nonlocal_game`).
- Referee conditioning (`VarNonlocalChannel.conditionRef`, `exists_ref_outcome_abs_corr_ge`).
- Even/odd uniform pushforwards (`uniformEven`, `uniformOdd`), parity-correlation-to-distinguishing
  gap identity (`channelParityCorr_eq_distinguishing_gap`), and `(n - 1)`-wise / blockwise
  indistinguishability (`eq:mu-nu`).
- **Theorem 4 (`thm:approx-deg`)**: counterexample at `ε = 1`
  (`thm_approx_deg_eps_one_counterexample`), sharp repaired theorem (`thm_approx_deg`), and
  **Corollary 5 (`cor:deg`)** (`cor_deg_of_sublinear_approxDeg`).
-/

public section

namespace Papers.arxiv_2311_13679

open Finset Matrix Cslib Cslib.BitString Cslib.Quantum Cslib.QueryComplexity
open scoped BigOperators NNReal ComplexOrder Kronecker

/-- Negating the postprocessing Boolean function negates `channelParityCorr`. -/
theorem channelParityCorr_not {n N : ℕ} (f : BooleanFunction N) (ch : BoolChannel n N) :
    channelParityCorr (fun z => !f z) ch = -channelParityCorr f ch := by
  rw [channelParityCorr_eq_expect, channelParityCorr_eq_expect, Finset.expect_eq_sum_div_card,
    Finset.expect_eq_sum_div_card, ← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← neg_mul]
  congr 1
  rw [channelComp_eq_map, channelComp_eq_map, ← pmfExpect_signVal, ← pmfExpect_signVal]
  simp only [signVal_not, pmfExpect_eq_sum, mul_neg, Finset.sum_neg_distrib]

/-- Cleaner iterative padding: grow `L_0, ..., L_{m-1}` to size `K` while staying disjoint from
all remaining `L_j` (`j ≥ m`). -/
private theorem exists_padded_disjoint_sets {N n' K : ℕ} (L : Fin n' → Finset (Fin N))
    (hcard : ∀ i, (L i).card ≤ K) (hdisj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (hfit : n' * K ≤ N) :
    ∃ L' : Fin n' → Finset (Fin N),
      (∀ i, L i ⊆ L' i) ∧ (∀ i, (L' i).card = K) ∧ (∀ i j, i ≠ j → Disjoint (L' i) (L' j)) := by
  suffices h : ∀ m ≤ n',
      ∃ L' : Fin n' → Finset (Fin N),
        (∀ i, L i ⊆ L' i) ∧
        (∀ i : Fin n', i.1 < m → (L' i).card = K) ∧
        (∀ i : Fin n', m ≤ i.1 → L' i = L i) ∧
        (∀ i j, i ≠ j → Disjoint (L' i) (L' j)) by
    obtain ⟨L', h1, h2, _, h4⟩ := h n' le_rfl
    exact ⟨L', h1, fun i => h2 i i.2, h4⟩
  intro m hm
  induction m with
  | zero => exact ⟨L, fun _ => Finset.Subset.rfl, fun _ h => by omega, fun _ _ => rfl, hdisj⟩
  | succ m ih =>
    obtain ⟨L₁, hsub₁, hsz₁, hrest₁, hdj₁⟩ := ih (by omega)
    let i₀ : Fin n' := ⟨m, hm⟩
    let Used : Finset (Fin N) := Finset.univ.biUnion L₁
    have hUsed_card : Used.card ≤ (n' - 1) * K + (L₁ i₀).card := by
      calc
        Used.card ≤ ∑ i : Fin n', (L₁ i).card := Finset.card_biUnion_le
        _ = (L₁ i₀).card + ∑ i ∈ Finset.univ.erase i₀, (L₁ i).card :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        _ ≤ (L₁ i₀).card + ∑ _i ∈ Finset.univ.erase i₀, K := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
            by_cases him : i.1 < m
            · exact (hsz₁ i him).le
            · rw [hrest₁ i (by omega)]; exact hcard i
        _ = (n' - 1) * K + (L₁ i₀).card := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, add_comm]
    have hL₁i₀_le : (L₁ i₀).card ≤ K := by rw [hrest₁ i₀ le_rfl]; exact hcard i₀
    have hneed : K - (L₁ i₀).card ≤ (Usedᶜ : Finset (Fin N)).card := by
      rw [Finset.card_compl, Fintype.card_fin]
      have hn1 : 1 ≤ n' := by omega
      have : (n' - 1) * K + K = n' * K := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left K hn1)]
      omega
    obtain ⟨Pad, hPad_sub, hPad_card⟩ := Finset.exists_subset_card_eq hneed
    let L₂ : Fin n' → Finset (Fin N) := fun i => if i = i₀ then L₁ i₀ ∪ Pad else L₁ i
    have hPad_disj (i : Fin n') : Disjoint (L₁ i) Pad := by
      rw [Finset.disjoint_right]
      intro u hu huL
      exact Finset.mem_compl.mp (hPad_sub hu) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, huL⟩)
    refine ⟨L₂, fun i => ?_, fun i hi => ?_, fun i hi => ?_, fun i j hij => ?_⟩
    · dsimp only [L₂]; split_ifs with h_eq
      · rw [h_eq]; exact (hsub₁ i₀).trans Finset.subset_union_left
      · exact hsub₁ i
    · dsimp only [L₂]
      by_cases hii₀ : i = i₀
      · rw [ite_eq_left hii₀, Finset.card_union_of_disjoint (hPad_disj i₀), hPad_card]
        omega
      · rw [ite_eq_right hii₀]
        have : i.1 < m := by
          have : i.1 ≠ m := fun h => hii₀ (Fin.ext h)
          omega
        exact hsz₁ i this
    · have hne : i ≠ i₀ := fun h => by have := congrArg Fin.val h; dsimp [i₀] at this; omega
      simp [L₂, hne, hrest₁ i (by omega)]
    · dsimp only [L₂]
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · exact absurd (hi.trans hj.symm) hij
      · rw [ite_eq_left hi, ite_eq_right hj, Finset.disjoint_union_left]
        exact ⟨hdj₁ i₀ j (hi ▸ hij), (hPad_disj j).symm⟩
      · rw [ite_eq_right hi, ite_eq_left hj, Finset.disjoint_union_right]
        exact ⟨hdj₁ i i₀ (hj ▸ hij), hPad_disj i⟩
      · rw [ite_eq_right hi, ite_eq_right hj]
        exact hdj₁ i j hij

/-- **Lemma 3 (`lem:to-nlgs`, variable-output exact form)**: given an `n`-input depth-`≤ d` `QNC0`
circuit `C` with `m` ancillas and arbitrary advice, and any `f` with
`|E[(f ∘ C)(x) · Par_n(x)]| ≥ ε`, there exist `n' ≥ ⌈n / (2 ^ d * (2 ^ d - 1) + 1)⌉`, local
response lengths `1 ≤ k i ≤ 2 ^ d`, a variable-output nonlocal channel
`N : VarNonlocalChannel n' k mRef` (`∑ k_i + mRef = n + m`), and a coordinate equivalence `e`
such that `N` wins the `(n', k, f)` or `(n', k, !f)` parity game with advantage at least `ε / 2`
(winning probability `≥ 1 / 2 + ε / 2`). -/
theorem lemma3_to_var_nonlocal_game {n m d : ℕ} (hn : 1 ≤ n) (C : QNC0Circuit n m)
    (hd : C.depth ≤ d) (f : BooleanFunction (n + m)) {ε : ℝ}
    (hcorr : ε ≤ |channelParityCorr f C.channel|) :
    ∃ (n' : ℕ) (k : Fin n' → ℕ) (mRef : ℕ) (N : VarNonlocalChannel n' k mRef)
      (e : ((Σ i : Fin n', Fin (k i)) ⊕ Fin mRef) ≃ Fin (n + m)),
      1 ≤ n' ∧ n ≤ n' * (2 ^ d * (2 ^ d - 1) + 1) ∧
      (∀ i, 1 ≤ k i ∧ k i ≤ 2 ^ d) ∧
      (1 / 2 + ε / 2 ≤ varParityGameWinProb f N e ∨
        1 / 2 + ε / 2 ≤ varParityGameWinProb (fun z => !f z) N e) := by
  let L0 (u : Fin n) : Finset (Fin (n + m)) := forwardLightcone C.circuit {Fin.castAdd m u}
  obtain ⟨S, hSind, hScard⟩ := exists_independent_set_card_ge (n := n) (Δ := 2 ^ d * (2 ^ d - 1))
    (fun u v => ¬ Disjoint (L0 u) (L0 v)) (fun _ _ h => fun hd' => h hd'.symm)
    (fun u => conflict_graph_degree_le C.circuit hd u)
  let n' := S.card
  have hn'1 : 1 ≤ n' := by
    by_contra h0; push Not at h0
    have hS0 : S.card = 0 := by omega
    rw [hS0, zero_mul] at hScard; omega
  let eS : Fin n' ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  obtain ⟨y, hy⟩ := exists_assignment_abs_corr_ge C f S eS
  let L (i : Fin n') : Finset (Fin (n + m)) := L0 (eS i).1
  have hLdisj : ∀ i j, i ≠ j → Disjoint (L i) (L j) := by
    intro i j hij
    have hne : (eS i).1 ≠ (eS j).1 := fun h => hij (eS.injective (Subtype.ext h))
    by_contra hnd
    exact hSind (eS i).1 (eS i).2 (eS j).1 (eS j).2 hne hnd
  let k (i : Fin n') : ℕ := (L i).card
  let eL (i : Fin n') : Fin (k i) ≃ L i := (Fintype.equivFinOfCardEq (Fintype.card_coe (L i))).symm
  let mRef : ℕ := ((Finset.univ.biUnion L)ᶜ : Finset (Fin (n + m))).card
  let eR : Fin mRef ≃ ((Finset.univ.biUnion L)ᶜ : Finset (Fin (n + m))) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let N := qnc0ToVarNonlocalChannel C S eS y L (fun _ => Finset.Subset.rfl) hLdisj k eL mRef eR
  let eCoord : ((Σ i : Fin n', Fin (k i)) ⊕ Fin mRef) ≃ Fin (n + m) :=
    { toFun := fun s => match s with
        | Sum.inl ⟨i, j⟩ => (eL i j).1
        | Sum.inr r => (eR r).1
      invFun := fun q =>
        if h : q ∈ Finset.univ.biUnion L then
          let i := Classical.choose (Finset.mem_biUnion.mp h)
          have hi : q ∈ L i := (Classical.choose_spec (Finset.mem_biUnion.mp h)).2
          Sum.inl ⟨i, (eL i).symm ⟨q, hi⟩⟩
        else Sum.inr (eR.symm ⟨q, Finset.mem_compl.mpr h⟩)
      left_inv := fun s => by
        rcases s with ⟨i, j⟩ | r
        · have hmem : (eL i j).1 ∈ Finset.univ.biUnion L :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (eL i j).2⟩
          simp only [dite_eq_left hmem]
          have hch : ∀ (i' : Fin n') (hi' : (eL i j).1 ∈ L i'),
              (Sum.inl ⟨i', (eL i').symm ⟨(eL i j).1, hi'⟩⟩ :
                (Σ i : Fin n', Fin (k i)) ⊕ Fin mRef) = Sum.inl ⟨i, j⟩ := by
            intro i' hi'
            have hii' : i' = i := by
              by_contra hne; exact Finset.disjoint_left.mp (hLdisj i' i hne) hi' (eL i j).2
            subst hii'; simp
          exact hch _ _
        · have hnot : (eR r).1 ∉ Finset.univ.biUnion L := Finset.mem_compl.mp (eR r).2
          simp [hnot]
      right_inv := fun q => by
        by_cases h : q ∈ Finset.univ.biUnion L
        · simp only [dite_eq_left h]
          exact congrArg Subtype.val ((eL _).apply_symm_apply _)
        · simp [h] }
  have hflat : N.flatChannel eCoord = fun z => C.channel (spliceInput S eS y z) :=
    funext fun z => qnc0ToVarNonlocalChannel_flatChannel C S eS y L (fun _ => Finset.Subset.rfl)
      hLdisj k eL mRef eR eCoord (fun _ _ => rfl) (fun _ => rfl) z
  have hk_bounds (i : Fin n') : 1 ≤ k i ∧ k i ≤ 2 ^ d := by
    refine ⟨?_, ?_⟩
    · have hmem : Fin.castAdd m (eS i).1 ∈ L i :=
        subset_forwardLightcone C.circuit _ (Finset.mem_singleton_self _)
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    · exact ((card_forwardLightcone_le C.circuit _).trans (by simp)).trans
        (Nat.pow_le_pow_right (by norm_num) (show C.circuit.depth ≤ d from hd))
  have hneg := channelParityCorr_not f (N.flatChannel eCoord)
  have habs : ε ≤ |channelParityCorr f (N.flatChannel eCoord)| := by
    rw [hflat]; exact hcorr.trans hy
  refine ⟨n', k, mRef, N, eCoord, hn'1, hScard, hk_bounds, ?_⟩
  rw [varParityGameWinProb_eq_expect, varParityGameWinProb_eq_expect,
    parityGameWinProb_eq_of_channel, parityGameWinProb_eq_of_channel, hneg]
  rcases le_or_gt 0 (channelParityCorr f (N.flatChannel eCoord)) with hge | hlt
  · left; rw [abs_of_nonneg hge] at habs; linarith
  · right; rw [abs_of_neg hlt] at habs; linarith

/-- **Lemma 3 (`lem:to-nlgs`, padded fixed-`2 ^ d` form)**: whenever `2 ^ d ≤ n + m`, padding
lightcones yields a fixed-block `(n', 2 ^ d, n + m - n' * 2 ^ d)` nonlocal channel `N` and
coordinate permutation `π : Fin (n' * 2 ^ d + m') ≃ Fin (n + m)` winning the parity game for
`f ∘ (· ∘ π.symm)` or its negation with advantage `≥ ε / 2` and
`n ≤ n' * (2 ^ d * (2 ^ d - 1) + 1)`. -/
theorem lemma3_to_nonlocal_game {n m d : ℕ} (hn : 1 ≤ n) (hfit : 2 ^ d ≤ n + m)
    (C : QNC0Circuit n m) (hd : C.depth ≤ d) (f : BooleanFunction (n + m)) {ε : ℝ}
    (hcorr : ε ≤ |channelParityCorr f C.channel|) :
    ∃ (n' : ℕ) (_ : n' * 2 ^ d ≤ n + m)
      (N : NonlocalChannel n' (2 ^ d) (n + m - n' * 2 ^ d))
      (π : Fin (n' * 2 ^ d + (n + m - n' * 2 ^ d)) ≃ Fin (n + m)),
      1 ≤ n' ∧ n ≤ n' * (2 ^ d * (2 ^ d - 1) + 1) ∧
      (1 / 2 + ε / 2 ≤ parityGameWinProb (fun z => f (z ∘ π.symm)) N ∨
        1 / 2 + ε / 2 ≤ parityGameWinProb (fun z => !f (z ∘ π.symm)) N) := by
  let L0 (u : Fin n) : Finset (Fin (n + m)) := forwardLightcone C.circuit {Fin.castAdd m u}
  obtain ⟨Smax, hSind_max, hSmax_card⟩ :=
    exists_independent_set_card_ge (n := n) (Δ := 2 ^ d * (2 ^ d - 1))
      (fun u v => ¬ Disjoint (L0 u) (L0 v)) (fun _ _ h => fun hd' => h hd'.symm)
      (fun u => conflict_graph_degree_le C.circuit hd u)
  let n' := min Smax.card ((n + m) / 2 ^ d)
  have hSmax_pos : 1 ≤ Smax.card := by
    by_contra h0; push Not at h0
    have : Smax.card = 0 := by omega
    rw [this, zero_mul] at hSmax_card; omega
  have hdiv_pos : 1 ≤ (n + m) / 2 ^ d := Nat.div_pos hfit (Nat.two_pow_pos d)
  have hn'1 : 1 ≤ n' := le_min hSmax_pos hdiv_pos
  have hnm : n' * 2 ^ d ≤ n + m :=
    (Nat.mul_le_mul_right (2 ^ d) (min_le_right _ _)).trans (Nat.div_mul_le_self (n + m) (2 ^ d))
  have hn'bound : n ≤ n' * (2 ^ d * (2 ^ d - 1) + 1) := by
    by_cases hle : Smax.card ≤ (n + m) / 2 ^ d
    · simpa [n', min_eq_left hle] using hSmax_card
    · have hn'eq : n' = (n + m) / 2 ^ d := min_eq_right (le_of_not_ge hle)
      have hrem : n + m < (n' + 1) * 2 ^ d := by
        rw [hn'eq, Nat.add_mul, one_mul]
        have hdm : ((n + m) / 2 ^ d) * 2 ^ d + (n + m) % 2 ^ d = n + m := by
          rw [mul_comm]; exact Nat.div_add_mod (n + m) (2 ^ d)
        have hlt := Nat.mod_lt (n + m) (Nat.two_pow_pos d)
        omega
      rcases d with _ | _ | d'
      · simp only [pow_zero, mul_one] at hrem
        simp only [pow_zero, Nat.sub_self, mul_zero, zero_add, mul_one]
        omega
      · rw [pow_one] at hrem ⊢
        omega
      · have h2ge4 : 4 ≤ 2 ^ (d' + 2) := by
          have : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
          rw [pow_add]; omega
        have hstep : 2 * 2 ^ (d' + 2) ≤ 2 ^ (d' + 2) * (2 ^ (d' + 2) - 1) + 1 := by
          have h3 : 3 ≤ 2 ^ (d' + 2) - 1 := by omega
          have := Nat.mul_le_mul_left (2 ^ (d' + 2)) h3
          omega
        have h2n' : n' + 1 ≤ 2 * n' := by omega
        calc
          n ≤ n + m := Nat.le_add_right n m
          _ ≤ (n' + 1) * 2 ^ (d' + 2) := hrem.le
          _ ≤ (2 * n') * 2 ^ (d' + 2) := Nat.mul_le_mul_right _ h2n'
          _ = n' * (2 * 2 ^ (d' + 2)) := by ring
          _ ≤ n' * (2 ^ (d' + 2) * (2 ^ (d' + 2) - 1) + 1) := Nat.mul_le_mul_left n' hstep
  obtain ⟨S, hSSmax, hScard⟩ :=
    Finset.exists_subset_card_eq (min_le_left Smax.card ((n + m) / 2 ^ d))
  have hSind : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (L0 u) (L0 v) := fun u hu v hv huv =>
    not_not.mp (hSind_max u (hSSmax hu) v (hSSmax hv) huv)
  let eS : Fin n' ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
  obtain ⟨y, hy⟩ := exists_assignment_abs_corr_ge C f S eS
  have hL0_card (i : Fin n') : (L0 (eS i).1).card ≤ 2 ^ d :=
    ((card_forwardLightcone_le C.circuit _).trans (by simp)).trans
      (Nat.pow_le_pow_right (by norm_num) (show C.circuit.depth ≤ d from hd))
  have hL0_disj (i j : Fin n') (hij : i ≠ j) : Disjoint (L0 (eS i).1) (L0 (eS j).1) :=
    hSind _ (eS i).2 _ (eS j).2 (fun h => hij (eS.injective (Subtype.ext h)))
  obtain ⟨L, hLsup, hLcard, hLdisj⟩ :=
    exists_padded_disjoint_sets (fun i => L0 (eS i).1) hL0_card hL0_disj hnm
  let eL (i : Fin n') : Fin (2 ^ d) ≃ L i :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hLcard i])).symm
  let m' := n + m - n' * 2 ^ d
  have hRcard : ((Finset.univ.biUnion L)ᶜ : Finset (Fin (n + m))).card = m' := by
    rw [Finset.card_compl, Fintype.card_fin,
      Finset.card_biUnion (fun i _ j _ hij => hLdisj i j hij)]
    simp [hLcard, m']
  let eR : Fin m' ≃ ((Finset.univ.biUnion L)ᶜ : Finset (Fin (n + m))) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRcard])).symm
  let N : NonlocalChannel n' (2 ^ d) m' :=
    qnc0ToVarNonlocalChannel C S eS y L hLsup hLdisj (fun _ => 2 ^ d) eL m' eR
  let eCoord : ((Σ _ : Fin n', Fin (2 ^ d)) ⊕ Fin m') ≃ Fin (n + m) :=
    { toFun := fun s => match s with
        | Sum.inl ⟨i, j⟩ => (eL i j).1
        | Sum.inr r => (eR r).1
      invFun := fun q =>
        if h : q ∈ Finset.univ.biUnion L then
          let i := Classical.choose (Finset.mem_biUnion.mp h)
          have hi : q ∈ L i := (Classical.choose_spec (Finset.mem_biUnion.mp h)).2
          Sum.inl ⟨i, (eL i).symm ⟨q, hi⟩⟩
        else Sum.inr (eR.symm ⟨q, Finset.mem_compl.mpr h⟩)
      left_inv := fun s => by
        rcases s with ⟨i, j⟩ | r
        · have hmem : (eL i j).1 ∈ Finset.univ.biUnion L :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (eL i j).2⟩
          simp only [dite_eq_left hmem]
          have hch : ∀ (i' : Fin n') (hi' : (eL i j).1 ∈ L i'),
              (Sum.inl ⟨i', (eL i').symm ⟨(eL i j).1, hi'⟩⟩ :
                (Σ _ : Fin n', Fin (2 ^ d)) ⊕ Fin m') = Sum.inl ⟨i, j⟩ := by
            intro i' hi'
            have hii' : i' = i := by
              by_contra hne; exact Finset.disjoint_left.mp (hLdisj i' i hne) hi' (eL i j).2
            subst hii'; simp
          exact hch _ _
        · have hnot : (eR r).1 ∉ Finset.univ.biUnion L := Finset.mem_compl.mp (eR r).2
          simp [hnot]
      right_inv := fun q => by
        by_cases h : q ∈ Finset.univ.biUnion L
        · simp only [dite_eq_left h]
          exact congrArg Subtype.val ((eL _).apply_symm_apply _)
        · simp [h] }
  let π : Fin (n' * 2 ^ d + m') ≃ Fin (n + m) := (fixedBlockEquiv n' (2 ^ d) m').symm.trans eCoord
  have hcomp_eq (g : BooleanFunction (n + m)) (z : Fin n' → Bool) :
      channelComp (fun u => g (u ∘ π.symm)) N.toBoolChannel z =
        channelComp g (C.channel ∘ spliceInput S eS y) z := by
    have hflat := qnc0ToVarNonlocalChannel_flatChannel C S eS y L hLsup hLdisj (fun _ => 2 ^ d)
      eL m' eR eCoord (fun _ _ => rfl) (fun _ => rfl) z
    rw [channelComp_eq_map, channelComp_eq_map, Function.comp_apply, ← hflat,
      NonlocalChannel.toBoolChannel_eq, VarNonlocalChannel.flatChannel_eq_map,
      VarNonlocalChannel.flatChannel_eq_map, PMF.map_comp, PMF.map_comp]
    congr 1; funext yr; dsimp only [Function.comp_apply]
    congr 1; funext q
    simp [π]
  have hcorr_eq : channelParityCorr (fun u => f (u ∘ π.symm)) N.toBoolChannel =
      channelParityCorr f (fun z => C.channel (spliceInput S eS y z)) := by
    simp only [channelParityCorr_eq_expect]
    refine Finset.expect_congr rfl fun z _ => ?_
    rw [hcomp_eq f z]; rfl
  have hneg := channelParityCorr_not (fun u => f (u ∘ π.symm)) N.toBoolChannel
  have habs : ε ≤ |channelParityCorr (fun u => f (u ∘ π.symm)) N.toBoolChannel| := by
    rw [hcorr_eq]; exact hcorr.trans hy
  refine ⟨n', hnm, N, π, hn'1, hn'bound, ?_⟩
  rw [parityGameWinProb_eq_expect, parityGameWinProb_eq_expect, parityGameWinProb_eq_of_channel,
    parityGameWinProb_eq_of_channel, hneg]
  rcases le_or_gt 0 (channelParityCorr (fun u => f (u ∘ π.symm)) N.toBoolChannel) with hge | hlt
  · left; rw [abs_of_nonneg hge] at habs; linarith
  · right; rw [abs_of_neg hlt] at habs; linarith

/-! ### Referee conditioning (`VarNonlocalChannel.conditionRef`) -/

/-- Marginal probability of referee outcome `r` in a nonlocal channel (independent of `x`). -/
@[expose] noncomputable def VarNonlocalChannel.refProb {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (r : Fin mRef → Bool) : ℝ :=
  ∑ yP : ∀ i, Fin (k i) → Bool, N.jointProb (fun _ => false) yP r

/-- Summing `jointProb x yP r` over all party outcomes `yP` equals `N.refProb r`, independent of
the input `x`. -/
theorem VarNonlocalChannel.sum_jointProb_eq_refProb {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (x : Fin n → Bool) (r : Fin mRef → Bool) :
    ∑ yP : ∀ i, Fin (k i) → Bool, N.jointProb x yP r = N.refProb r := by
  have haux (w : Fin n → Bool) :
      ((∑ yP : ∀ i, Fin (k i) → Bool, N.jointProb w yP r : ℝ) : ℂ) =
        star N.state.ofLp ⬝ᵥ
          (((1 : Matrix (∀ i, N.ι i) (∀ i, N.ι i) ℂ) ⊗ₖ N.refPovm.effect r) *ᵥ N.state.ofLp) := by
    push_cast
    simp_rw [VarNonlocalChannel.ofReal_jointProb, ← dotProduct_sum, ← Matrix.sum_mulVec]
    congr 2
    ext p q
    rw [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    simp only [VarNonlocalChannel.jointEffect_apply, ← Finset.sum_mul]
    congr 1
    rw [← Fintype.prod_sum (f := fun (i : Fin n) (yi : Fin (k i) → Bool) =>
      (N.povm i (w i)).effect yi (p.1 i) (q.1 i))]
    have h1 (i : Fin n) :
        ∑ yi : Fin (k i) → Bool, (N.povm i (w i)).effect yi (p.1 i) (q.1 i) =
          if p.1 i = q.1 i then 1 else 0 := by
      rw [← Matrix.sum_apply, (N.povm i (w i)).sum_effect, Matrix.one_apply]
    simp only [h1, Finset.prod_boole, Matrix.one_apply, funext_iff]
    by_cases hp : ∀ i, p.1 i = q.1 i <;> simp [hp]
  apply Complex.ofReal_injective
  rw [haux x, VarNonlocalChannel.refProb, haux (fun _ => false)]

theorem VarNonlocalChannel.refProb_nonneg {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (r : Fin mRef → Bool) : 0 ≤ N.refProb r :=
  Finset.sum_nonneg fun yP _ => N.jointProb_nonneg _ yP r

theorem VarNonlocalChannel.sum_refProb {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) : ∑ r : Fin mRef → Bool, N.refProb r = 1 := by
  simp only [VarNonlocalChannel.refProb]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact N.sum_jointProb (fun _ => false)

/-- Cholesky/Gram factor `A` satisfying `N.refPovm.effect r = Aᴴ * A`. -/
private noncomputable def VarNonlocalChannel.refFactor {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (r : Fin mRef → Bool) : Matrix N.ιRef N.ιRef ℂ :=
  Classical.choose (Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (N.refPovm.posSemidef r))

private theorem VarNonlocalChannel.refFactor_spec {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (r : Fin mRef → Bool) :
    N.refPovm.effect r = (N.refFactor r)ᴴ * N.refFactor r :=
  Classical.choose_spec
    (Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (N.refPovm.posSemidef r))

/-- Unnormalized post-measurement state `(I ⊗ A_r) |ψ⟩` conditioned on referee outcome `r`. -/
private noncomputable def VarNonlocalChannel.condVec {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (r : Fin mRef → Bool) :
    EuclideanSpace ℂ ((∀ i, N.ι i) × N.ιRef) :=
  WithLp.toLp 2 fun pq => ∑ q' : N.ιRef, N.refFactor r pq.2 q' * N.state.ofLp (pq.1, q')

private theorem VarNonlocalChannel.condVec_quad {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (r : Fin mRef → Bool)
    (x : Fin n → Bool) (yP : ∀ i, Fin (k i) → Bool) :
    star (N.condVec r).ofLp ⬝ᵥ
      ((Matrix.of fun (p q : (∀ i, N.ι i) × N.ιRef) =>
          (∏ i : Fin n, (N.povm i (x i)).effect (yP i) (p.1 i) (q.1 i)) *
            (1 : Matrix N.ιRef N.ιRef ℂ) p.2 q.2) *ᵥ (N.condVec r).ofLp) =
      (N.jointProb x yP r : ℂ) := by
  have hA : N.refPovm.effect r = (N.refFactor r)ᴴ * N.refFactor r := N.refFactor_spec r
  rw [VarNonlocalChannel.ofReal_jointProb]
  simp only [VarNonlocalChannel.jointEffect_apply, VarNonlocalChannel.condVec, Matrix.of_apply,
    Matrix.one_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, hA,
    Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul']
  set A := N.refFactor r
  change ∑ p : ∀ i, N.ι i, ∑ u : N.ιRef,
      (∑ q : N.ιRef, star (A u q) * star (N.state.ofLp (p, q))) *
        ∑ p' : ∀ i, N.ι i, ∑ q' : N.ιRef,
          (∏ i : Fin n, (N.povm i (x i)).effect (yP i) (p i) (p' i)) *
            (if u = q' then (1 : ℂ) else 0) *
            ∑ v : N.ιRef, A q' v * N.state.ofLp (p', v) =
    ∑ p : ∀ i, N.ι i, ∑ q : N.ιRef,
      star (N.state.ofLp (p, q)) *
        ∑ p' : ∀ i, N.ι i, ∑ v : N.ιRef,
          (∏ i : Fin n, (N.povm i (x i)).effect (yP i) (p i) (p' i)) *
            (∑ u : N.ιRef, star (A u q) * A u v) * N.state.ofLp (p', v)
  refine Finset.sum_congr rfl fun p _ => ?_
  have hinner (u : N.ιRef) :
      (∑ q : N.ιRef, star (A u q) * star (N.state.ofLp (p, q))) *
        ∑ p' : ∀ i, N.ι i, ∑ q' : N.ιRef,
          (∏ i : Fin n, (N.povm i (x i)).effect (yP i) (p i) (p' i)) *
            (if u = q' then (1 : ℂ) else 0) *
            ∑ v : N.ιRef, A q' v * N.state.ofLp (p', v) =
      ∑ q : N.ιRef, ∑ p' : ∀ i, N.ι i, ∑ v : N.ιRef,
        star (N.state.ofLp (p, q)) *
          ((∏ i : Fin n, (N.povm i (x i)).effect (yP i) (p i) (p' i)) *
            (star (A u q) * A u v) * N.state.ofLp (p', v)) := by
    have hq' (p' : ∀ i, N.ι i) :
        ∑ q' : N.ιRef,
          (∏ i : Fin n, (N.povm i (x i)).effect (yP i) (p i) (p' i)) *
            (if u = q' then (1 : ℂ) else 0) *
            ∑ v : N.ιRef, A q' v * N.state.ofLp (p', v) =
        ∑ v : N.ιRef,
          (∏ i : Fin n, (N.povm i (x i)).effect (yP i) (p i) (p' i)) *
            (A u v * N.state.ofLp (p', v)) := by
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte, mul_one, Finset.mul_sum]
      · intro q' _ hq'; simp [Ne.symm hq']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hq', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p' _ =>
      Finset.sum_congr rfl fun v _ => by ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum]

private theorem VarNonlocalChannel.norm_sq_condVec {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (r : Fin mRef → Bool) :
    ‖N.condVec r‖ ^ 2 = N.refProb r := by
  apply Complex.ofReal_injective
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    fun (yp : ∀ i, Fin (k i) → Bool) _ => N.condVec_quad r (fun _ => false) yp
  have htot : (∑ yp : ∀ i, Fin (k i) → Bool, (N.jointProb (fun _ => false) yp r : ℂ)) =
      (N.refProb r : ℂ) := by
    rw [VarNonlocalChannel.refProb]; push_cast; rfl
  rw [htot] at hsum
  rw [← hsum, ← dotProduct_sum, ← Matrix.sum_mulVec]
  have hone : (∑ yp : ∀ i, Fin (k i) → Bool,
      Matrix.of fun (p q : (∀ i, N.ι i) × N.ιRef) =>
        (∏ i : Fin n, (N.povm i false).effect (yp i) (p.1 i) (q.1 i)) *
          (1 : Matrix N.ιRef N.ιRef ℂ) p.2 q.2) = 1 := by
    ext p q
    rw [Matrix.sum_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, ← Finset.sum_mul]
    rw [← Fintype.prod_sum (f := fun (i : Fin n) (yi : Fin (k i) → Bool) =>
      (N.povm i false).effect yi (p.1 i) (q.1 i))]
    have h1 (i : Fin n) :
        ∑ yi : Fin (k i) → Bool, (N.povm i false).effect yi (p.1 i) (q.1 i) =
          if p.1 i = q.1 i then 1 else 0 := by
      rw [← Matrix.sum_apply, (N.povm i false).sum_effect, Matrix.one_apply]
    simp only [h1, Finset.prod_boole, Matrix.one_apply, Prod.ext_iff, funext_iff]
    by_cases hp : ∀ i, p.1 i = q.1 i <;> by_cases hq : p.2 = q.2 <;> simp [hp, hq]
  rw [hone, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun pq _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- Condition a nonlocal channel `N` on a referee outcome `r` with positive probability
`0 < N.refProb r`, yielding a referee-free `VarNonlocalChannel n k 0`. -/
noncomputable def VarNonlocalChannel.conditionRef {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (r : Fin mRef → Bool) (hr : 0 < N.refProb r) :
    VarNonlocalChannel n k 0 where
  ι := N.ι
  fintypeι := N.fintypeι
  decEqι := N.decEqι
  ιRef := N.ιRef
  fintypeRef := N.fintypeRef
  decEqRef := N.decEqRef
  povm := N.povm
  refPovm := POVM.const (fun i : Fin 0 => i.elim0)
  state := ((‖N.condVec r‖⁻¹ : ℝ) : ℂ) • N.condVec r
  norm_state := by
    have hpos : 0 < ‖N.condVec r‖ :=
      lt_of_le_of_ne (norm_nonneg _)
        (Ne.symm (sq_pos_iff.mp (by rw [N.norm_sq_condVec r]; exact hr)))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']

/-- Exact conditional joint probability of `N.conditionRef r hr`:
`jointProb_cond x yP = N.jointProb x yP r / N.refProb r`. -/
theorem VarNonlocalChannel.jointProb_conditionRef {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (r : Fin mRef → Bool) (hr : 0 < N.refProb r)
    (x : Fin n → Bool) (yP : ∀ i, Fin (k i) → Bool) (y0 : Fin 0 → Bool) :
    (N.conditionRef r hr).jointProb x yP y0 = N.jointProb x yP r / N.refProb r := by
  have hy0 : y0 = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
  subst hy0
  apply Complex.ofReal_injective
  rw [VarNonlocalChannel.ofReal_jointProb]
  change star (((‖N.condVec r‖⁻¹ : ℝ) : ℂ) • (N.condVec r).ofLp) ⬝ᵥ
      ((Matrix.of fun (p q : (∀ i, N.ι i) × N.ιRef) =>
          (∏ i : Fin n, (N.povm i (x i)).effect (yP i) (p.1 i) (q.1 i)) *
            (1 : Matrix N.ιRef N.ιRef ℂ) p.2 q.2) *ᵥ
        (((‖N.condVec r‖⁻¹ : ℝ) : ℂ) • (N.condVec r).ofLp)) = _
  rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
    N.condVec_quad r x yP]
  simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  push_cast
  rw [← N.norm_sq_condVec r, div_eq_mul_inv]
  push_cast
  rw [sq, mul_inv]
  ring

/-- Averaging over referee outcomes: for any `NonlocalChannel n k mRef` and `f`, there exists a
referee outcome `r` with `0 < N.refProb r` such that conditioning on `r` preserves (or increases)
`|channelParityCorr|`. -/
theorem exists_ref_outcome_abs_corr_ge {n k mRef : ℕ} (N : NonlocalChannel n k mRef)
    (f : BooleanFunction (n * k + mRef)) :
    ∃ (r : Fin mRef → Bool) (hr : 0 < N.refProb r),
      |channelParityCorr f N.toBoolChannel| ≤
        |channelParityCorr (fun y => f (Fin.append y r))
          (NonlocalChannel.toBoolChannel (N.conditionRef r hr))| := by
  -- Express `channelParityCorr f N.toBoolChannel = ∑ r, N.refProb r * corr_r`.
  have havg : channelParityCorr f N.toBoolChannel =
      ∑ r : Fin mRef → Bool,
        if hr : 0 < N.refProb r then
          N.refProb r *
            channelParityCorr (fun y => f (Fin.append y r))
              (NonlocalChannel.toBoolChannel (N.conditionRef r hr))
        else 0 := by
    have hpt (x : Fin n → Bool) :
        pmfSignExpect (channelComp f N.toBoolChannel x) =
          ∑ r : Fin mRef → Bool,
            if hr : 0 < N.refProb r then
              N.refProb r * pmfSignExpect
                (channelComp (fun y => f (Fin.append y r))
                  (NonlocalChannel.toBoolChannel (N.conditionRef r hr)) x)
            else 0 := by
      rw [channelComp_eq_map, ← pmfExpect_signVal, NonlocalChannel.toBoolChannel_eq,
        VarNonlocalChannel.flatChannel_eq_map]
      have hmap {α β : Type} [Fintype α] [Fintype β]
          (μ : PMF α) (g : α → β) (h : β → ℝ) :
          pmfExpect (μ.map g) h = pmfExpect μ (fun a => h (g a)) := by
        classical
        rw [pmfExpect_eq_sum, pmfExpect_eq_sum]
        have hstep (b : β) : (μ.map g b).toReal * h b =
            ∑ a : α, (if b = g a then (μ a).toReal else 0) * h b := by
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [PMF.apply_ne_top]),
              Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (g a)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmap, pmfExpect_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : 0 < N.refProb r
      · rw [dite_eq_left hr, channelComp_eq_map, ← pmfExpect_signVal,
          NonlocalChannel.toBoolChannel_eq, VarNonlocalChannel.flatChannel_eq_map, hmap,
          pmfExpect_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun yP _ => ?_
        rw [Fintype.sum_unique]
        simp only [VarNonlocalChannel.jointPMF_apply,
          ENNReal.toReal_ofReal (VarNonlocalChannel.jointProb_nonneg _ _ _ _),
          VarNonlocalChannel.jointProb_conditionRef N r hr x yP,
          ENNReal.toReal_ofReal (div_nonneg (N.jointProb_nonneg x yP r) hr.le)]
        rw [← mul_assoc, mul_div_cancel₀ _ hr.ne']
        congr 3; funext idx
        refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
        · rw [Fin.append_left, fixedBlockEquiv_symm_castAdd]
          conv_rhs =>
            rw [show a = Fin.castAdd 0 a from rfl, fixedBlockEquiv_symm_castAdd]
        · simp [Fin.append_right]
      · rw [dite_eq_right hr]
        have hr0 : N.refProb r = 0 := le_antisymm (not_lt.mp hr) (N.refProb_nonneg r)
        have hsum0 : ∑ yP : ∀ i, Fin k → Bool, N.jointProb x yP r = 0 := by
          rw [N.sum_jointProb_eq_refProb x r, hr0]
        refine Finset.sum_eq_zero fun yP _ => ?_
        have hj0 : N.jointProb x yP r = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => N.jointProb_nonneg x u r)).mp hsum0 yP
            (Finset.mem_univ _)
        simp [VarNonlocalChannel.jointPMF_apply, hj0]
    simp only [channelParityCorr_eq_expect, hpt, Finset.sum_mul, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : 0 < N.refProb r
    · simp only [dite_eq_left hr, mul_assoc, ← Finset.mul_expect]
    · simp [hr]
  by_contra hall
  push Not at hall
  have hlt : |channelParityCorr f N.toBoolChannel| < |channelParityCorr f N.toBoolChannel| := by
    calc
      |channelParityCorr f N.toBoolChannel|
        ≤ ∑ r : Fin mRef → Bool,
            |if hr : 0 < N.refProb r then
              N.refProb r *
                channelParityCorr (fun y => f (Fin.append y r))
                  (NonlocalChannel.toBoolChannel (N.conditionRef r hr))
            else 0| := by rw [havg]; exact Finset.abs_sum_le_sum_abs _ _
      _ < ∑ r : Fin mRef → Bool, N.refProb r * |channelParityCorr f N.toBoolChannel| := by
            have hex_pos : ∃ r : Fin mRef → Bool, 0 < N.refProb r := by
              by_contra hnone; push Not at hnone
              have h0 : ∑ r : Fin mRef → Bool, N.refProb r = 0 :=
                Finset.sum_eq_zero fun r _ => le_antisymm (hnone r) (N.refProb_nonneg r)
              linarith [N.sum_refProb]
            obtain ⟨r₀, hr₀⟩ := hex_pos
            refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
            · by_cases hr : 0 < N.refProb r
              · rw [dite_eq_left hr, abs_mul, abs_of_pos hr]
                exact mul_le_mul_of_nonneg_left (hall r hr).le hr.le
              · rw [dite_eq_right hr, abs_zero]
                exact mul_nonneg (N.refProb_nonneg r) (abs_nonneg _)
            · rw [dite_eq_left hr₀, abs_mul, abs_of_pos hr₀]
              exact mul_lt_mul_of_pos_left (hall r₀ hr₀) hr₀
      _ = |channelParityCorr f N.toBoolChannel| := by
            rw [← Finset.sum_mul, N.sum_refProb, one_mul]
  exact lt_irrefl _ hlt

/-! ### Even/odd pushforwards and `(n - 1)`-wise (block) indistinguishability (`eq:mu-nu`) -/

private theorem card_parity_eq {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
    (Finset.univ.filter fun x : Fin n → Bool => parity n x = b).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let flip0 (x : Fin n → Bool) : Fin n → Bool := Function.update x i₀ (!(x i₀))
  have hflip_par (x : Fin n → Bool) : parity n (flip0 x) = !(parity n x) := by
    have h1 := chi_eq_signVal_parityOn (S := Finset.univ) (flip0 x)
    have h2 := chi_eq_signVal_parityOn (S := Finset.univ) x
    have hchi : chi ℝ Finset.univ (flip0 x) = -chi ℝ Finset.univ x := by
      simp only [chi]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, (-1 : ℝ) ^ (flip0 x i).toNat =
          ∏ i ∈ Finset.univ.erase i₀, (-1 : ℝ) ^ (x i).toNat :=
        Finset.prod_congr rfl fun i hi => by simp [flip0, (Finset.mem_erase.mp hi).1]
      rw [hrest, ← neg_mul]
      congr 1
      cases hx : x i₀ <;> simp [flip0, hx]
    rw [h1, h2] at hchi
    change parityOn Finset.univ (flip0 x) = !(parityOn Finset.univ x)
    cases hp : parityOn Finset.univ x <;> cases hpf : parityOn Finset.univ (flip0 x) <;>
      simp [hp, hpf, signVal] at hchi ⊢ <;> norm_num at hchi
  have hbij : (Finset.univ.filter fun x : Fin n → Bool => parity n x = false).card =
      (Finset.univ.filter fun x : Fin n → Bool => parity n x = true).card := by
    refine Finset.card_nbij' flip0 flip0
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hflip_par, (Finset.mem_filter.mp hx).2]; rfl⟩)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hflip_par, (Finset.mem_filter.mp hx).2]; rfl⟩)
      (fun x _ => by funext i; by_cases hi : i = i₀ <;> simp [flip0, hi])
      (fun x _ => by funext i; by_cases hi : i = i₀ <;> simp [flip0, hi])
  have htot : (Finset.univ.filter fun x : Fin n → Bool => parity n x = false).card +
      (Finset.univ.filter fun x : Fin n → Bool => parity n x = true).card = 2 ^ n := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Bool))) (p := fun x => parity n x = false)
    have hnot : (Finset.univ.filter fun x : Fin n → Bool => ¬ parity n x = false) =
        Finset.univ.filter fun x : Fin n → Bool => parity n x = true := by
      ext x; cases parity n x <;> simp
    rw [hnot] at hsum
    simpa [Fintype.card_pi, Fintype.card_bool] using hsum
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  cases b <;> omega

/-- Uniform distribution `U_even` on even-parity `n`-bit strings (`1 ≤ n`). -/
@[expose] noncomputable def uniformEven (n : ℕ) (hn : 1 ≤ n) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun x => if parity n x = false then ((2 ^ (n - 1) : ℕ) : ENNReal)⁻¹ else 0) <| by
    rw [← Finset.sum_filter, Finset.sum_const, card_parity_eq hn false, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by positivity) (by simp)

/-- Uniform distribution `U_odd` on odd-parity `n`-bit strings (`1 ≤ n`). -/
@[expose] noncomputable def uniformOdd (n : ℕ) (hn : 1 ≤ n) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun x => if parity n x = true then ((2 ^ (n - 1) : ℕ) : ENNReal)⁻¹ else 0) <| by
    rw [← Finset.sum_filter, Finset.sum_const, card_parity_eq hn true, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by positivity) (by simp)

/-- Every strict marginal (`|T| ≤ n - 1`) of `uniformEven n` equals that of `uniformOdd n`. -/
theorem marginalPMF_uniformEven_eq_uniformOdd {n : ℕ} (hn : 1 ≤ n) {T : Finset (Fin n)}
    (hT : T.card ≤ n - 1) :
    marginalPMF (uniformEven n hn) T = marginalPMF (uniformOdd n hn) T := by
  have hne : T ≠ Finset.univ := fun h => by
    rw [h, Finset.card_univ, Fintype.card_fin] at hT; omega
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, i₀ ∉ T := by
    by_contra hall; push Not at hall
    exact hne (Finset.eq_univ_of_forall hall)
  let flip0 (x : Fin n → Bool) : Fin n → Bool := Function.update x i₀ (!(x i₀))
  have hflip_par (x : Fin n → Bool) : parity n (flip0 x) = !(parity n x) := by
    have h1 := chi_eq_signVal_parityOn (S := Finset.univ) (flip0 x)
    have h2 := chi_eq_signVal_parityOn (S := Finset.univ) x
    have hchi : chi ℝ Finset.univ (flip0 x) = -chi ℝ Finset.univ x := by
      simp only [chi]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, (-1 : ℝ) ^ (flip0 x i).toNat =
          ∏ i ∈ Finset.univ.erase i₀, (-1 : ℝ) ^ (x i).toNat :=
        Finset.prod_congr rfl fun i hi => by simp [flip0, (Finset.mem_erase.mp hi).1]
      rw [hrest, ← neg_mul]; congr 1
      cases hx : x i₀ <;> simp [flip0, hx]
    rw [h1, h2] at hchi
    change parityOn Finset.univ (flip0 x) = !(parityOn Finset.univ x)
    cases hp : parityOn Finset.univ x <;> cases hpf : parityOn Finset.univ (flip0 x) <;>
      simp [hp, hpf, signVal] at hchi ⊢ <;> norm_num at hchi
  ext y
  simp only [marginalPMF_eq_map, PMF.map_apply, tsum_fintype, uniformEven, uniformOdd,
    PMF.ofFintype_apply]
  refine Finset.sum_nbij' flip0 flip0 (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun x _ => by funext i; by_cases hi : i = i₀ <;> simp [flip0, hi])
    (fun x _ => by funext i; by_cases hi : i = i₀ <;> simp [flip0, hi])
    (fun x _ => ?_)
  have hres : (fun j : T => flip0 x j.1) = fun j : T => x j.1 := by
    funext ⟨j, hj⟩
    have hne' : j ≠ i₀ := fun h => hi₀ (h ▸ hj)
    simp [flip0, hne']
  rw [hres, hflip_par]
  cases parity n x <;> simp

/-- Exact parity-correlation-to-distinguishing-gap identity (`main.tex:527`):
`E_x[(f ∘ ch)(x) · Par_n(x)] = -(Pr[f(μ) = 1] - Pr[f(ν) = 1])`, where `μ = ch(U_even)` and
`ν = ch(U_odd)`. -/
theorem channelParityCorr_eq_distinguishing_gap {n N : ℕ} (hn : 1 ≤ n) (f : BooleanFunction N)
    (ch : BoolChannel n N) :
    let μ := (uniformEven n hn).bind ch
    let ν := (uniformOdd n hn).bind ch
    channelParityCorr f ch = -((μ.map f true).toReal - (ν.map f true).toReal) := by
  intro μ ν
  have hbind (ρ : PMF (Fin n → Bool)) :
      pmfExpect (ρ.bind ch) (fun y => signVal (f y)) =
        pmfExpect ρ (fun x => pmfSignExpect (channelComp f ch x)) := by
    simp only [pmfExpect_eq_sum, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [channelComp_eq_map, ← pmfExpect_signVal, pmfExpect_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hE (b : Bool) (ρ : PMF (Fin n → Bool))
      (hρ : ∀ x, (ρ x).toReal = if parity n x = b then (2 : ℝ)⁻¹ ^ (n - 1) else 0) :
      pmfExpect ρ (fun x => pmfSignExpect (channelComp f ch x)) =
        (2 : ℝ)⁻¹ ^ (n - 1) * ∑ x : Fin n → Bool with parity n x = b,
          pmfSignExpect (channelComp f ch x) := by
    rw [pmfExpect_eq_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by rw [hρ x]; split_ifs <;> ring
  have hEeven := hE false (uniformEven n hn) fun x => by
    simp only [uniformEven, PMF.ofFintype_apply]
    split_ifs <;> simp [inv_pow]
  have hEodd := hE true (uniformOdd n hn) fun x => by
    simp only [uniformOdd, PMF.ofFintype_apply]
    split_ifs <;> simp [inv_pow]
  have hsign (ρ : PMF (Fin N → Bool)) :
      pmfExpect ρ (fun y => signVal (f y)) = 1 - 2 * (ρ.map f true).toReal := by
    rw [pmfExpect_signVal, pmfSignExpect_eq_expect, pmfExpect_eq_sum, Fintype.sum_bool]
    have htot := sum_pmf_toReal (ρ.map f)
    rw [Fintype.sum_bool] at htot
    simp only [signVal_true, signVal_false, mul_neg, mul_one]; linarith
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have hcorr : channelParityCorr f ch =
      (pmfExpect μ (fun y => signVal (f y)) - pmfExpect ν (fun y => signVal (f y))) / 2 := by
    rw [hbind, hbind, hEeven, hEodd, channelParityCorr_eq_expect, Finset.expect_eq_sum_div_card]
    have hcard : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hcard, h2n, Finset.sum_filter, Finset.sum_filter, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [inv_pow, inv_mul_eq_div, div_div, mul_comm ((2 : ℝ) ^ (n - 1)) 2]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by cases parity n x <;> simp [signVal]
  rw [hcorr, hsign μ, hsign ν]
  ring

/-- General no-signaling indistinguishability lemma (`eq:mu-nu`): for any no-signaling channel `M`
on `n ≥ 1` inputs, `M(U_even)` and `M(U_odd)` agree on every marginal `S` whose backwards
lightcone `B(S) \ {⊥}` has size at most `n - 1`. -/
theorem nsc_pushforward_marginal_eq {n N : ℕ} (hn : 1 ≤ n) (M : NoSignalingChannel n N)
    {S : Finset (Fin N)} (hS : (lightconeImage M.backLightcone S).card ≤ n - 1) :
    marginalPMF ((uniformEven n hn).bind M.channel) S =
      marginalPMF ((uniformOdd n hn).bind M.channel) S := by
  let T := lightconeImage M.backLightcone S
  let extendT (u : T → Bool) : Fin n → Bool := fun i => if h : i ∈ T then u ⟨i, h⟩ else false
  have hfactor (ρ : PMF (Fin n → Bool)) :
      marginalPMF (ρ.bind M.channel) S =
        (marginalPMF ρ T).bind fun u => reducedChannel M.channel S (extendT u) := by
    rw [marginalPMF_eq_map, marginalPMF_eq_map, PMF.bind_map, PMF.map_bind]
    refine congrArg (ρ.bind ·) (funext fun x => ?_)
    exact M.reducedChannel_eq_of_eq_on_image S fun i hi => by
      have hiT : i ∈ T := hi
      simp [extendT, hiT]
  rw [hfactor (uniformEven n hn), hfactor (uniformOdd n hn),
    marginalPMF_uniformEven_eq_uniformOdd hn hS]

/-- Pushforwards of `U_even` and `U_odd` through a no-signaling channel are `(n - 1)`-wise
indistinguishable (`eq:mu-nu`). -/
theorem nsc_pushforward_kIndistinguishable {n N : ℕ} (hn : 1 ≤ n) (M : NoSignalingChannel n N) :
    KIndistinguishable (n - 1)
      ((uniformEven n hn).bind M.channel) ((uniformOdd n hn).bind M.channel) := by
  intro S hS
  refine nsc_pushforward_marginal_eq hn M ?_
  have hle : (lightconeImage M.backLightcone S).card ≤ S.card := by
    rw [lightconeImage_eq_biUnion]
    calc
      (S.biUnion fun j => match M.backLightcone j with | none => ∅ | some i => {i}).card
        ≤ ∑ j ∈ S,
            (match M.backLightcone j with | none => (∅ : Finset (Fin n)) | some i => {i}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ S, 1 :=
          Finset.sum_le_sum (f := fun j =>
            (match M.backLightcone j with | none => (∅ : Finset (Fin n)) | some i => {i}).card)
            fun j _ => by cases M.backLightcone j <;> simp
      _ = S.card := by simp
  exact hle.trans hS

/-- Pushforwards of `U_even` and `U_odd` through a referee-free fixed-block `(n, k, 0)` nonlocal
channel are blockwise `(n - 1)`-wise indistinguishable (`main.tex:648`). -/
theorem nonlocal_pushforward_blockKIndistinguishable {n k : ℕ} (hn : 1 ≤ n) (_hk : 0 < k)
    (N : NonlocalChannel n k 0) :
    BlockKIndistinguishable (blockIndex (m := n) (k := k)) (n - 1)
      ((uniformEven n hn).bind N.toBoolChannel)
      ((uniformOdd n hn).bind N.toBoolChannel) := by
  let M : NoSignalingChannel n (n * k + 0) := N.toNoSignalingChannel (fixedBlockEquiv n k 0)
  rw [blockKIndistinguishable_iff_expect_chi]
  intro S hS
  have hsub : lightconeImage M.backLightcone S ⊆ S.image (blockIndex (m := n) (k := k)) := by
    intro b hb
    rw [lightconeImage_eq_biUnion, Finset.mem_biUnion] at hb
    obtain ⟨j, hj, hbj⟩ := hb
    have hMb : M.backLightcone j = some (blockIndex (m := n) (k := k) j) := by
      dsimp only [M]
      rw [VarNonlocalChannel.toNoSignalingChannel_backLightcone]
      have hsym : (fixedBlockEquiv n k 0).symm j =
          Sum.inl ⟨blockIndex (m := n) (k := k) j,
            ⟨j.1 % k, Nat.mod_lt j.1 _hk⟩⟩ := by
        apply (fixedBlockEquiv n k 0).injective
        rw [Equiv.apply_symm_apply, fixedBlockEquiv_inl]
        ext
        simp only [Fin.val_castAdd, finProdFinEquiv, Equiv.coe_fn_mk, blockIndex_val]
        have hdm := Nat.div_add_mod j.1 k
        nlinarith
      rw [hsym]
    rw [hMb] at hbj
    rw [Finset.mem_singleton.mp hbj]
    exact Finset.mem_image_of_mem _ hj
  have hmarg := nsc_pushforward_marginal_eq hn M ((Finset.card_le_card hsub).trans hS)
  have hch : M.channel = N.toBoolChannel := by
    simp [M, NonlocalChannel.toBoolChannel_eq]
  rw [hch] at hmarg
  exact (marginalPMF_eq_iff_expect_chi _ _ S).mp hmarg S Finset.Subset.rfl

/-! ### Theorem 4 (`thm:approx-deg`) and Corollary 5 (`cor:deg`) -/

/-- Counterexample showing Theorem 4 (`thm:approx-deg`, `main.tex:571`) fails at `ε = 1`:
for every `n` and every `g : BooleanFunction n`, `deg̃_{1/2}[g] = 0` (witnessed by the constant
polynomial `1 / 2`), whereas `n / 2 ^ d - 1 > 0` for `n ≥ 2` and `d = 0`. -/
theorem thm_approx_deg_eps_one_counterexample {n : ℕ} (g : BooleanFunction n) :
    approxDegree (1 / 2 : ℝ≥0) g = 0 := by
  refine Nat.le_zero.mp (approxDegree_le_of_mem_lowDegree (p := fun _ => (1 / 2 : ℝ))
    (const_mem_lowDegree 0 (1 / 2)) fun x => ?_)
  cases g x <;> norm_num [bitVal]

/-- **Theorem 4 (`thm:approx-deg`, sharp repaired form)**: if `C : QNC0Circuit m mAnc` of depth
`≤ d` (`1 ≤ m`, `2 ^ d ≤ m + mAnc`) and `f : BooleanFunction (m + mAnc)` achieve parity correlation
`|E[(f ∘ C)(x) · Par_m(x)]| ≥ ε`, then for every `δ : ℝ≥0` with `2 * δ < ε`, there exist `m' ≥ 1`
with `m ≤ m' * (2 ^ d * (2 ^ d - 1) + 1)`, `m' * 2 ^ d ≤ m + mAnc`, an embedding
`e : Fin (m' * 2 ^ d) ↪ Fin (m + mAnc)` and fixed bits `a : Fin (m + mAnc) → Bool` such that
`g := restrictFun f e a` satisfies both `m' ≤ deg̃_δ[g]` (`= n / 2 ^ d`) and
`m' ≤ bdeg̃_{2 ^ d, δ}[g]`. -/
theorem thm_approx_deg {m mAnc d : ℕ} (hm : 1 ≤ m) (hfit : 2 ^ d ≤ m + mAnc)
    (C : QNC0Circuit m mAnc) (hd : C.depth ≤ d) (f : BooleanFunction (m + mAnc))
    {ε : ℝ} (hcorr : ε ≤ |channelParityCorr f C.channel|)
    {δ : ℝ≥0} (hδ : 2 * (δ : ℝ) < ε) :
    ∃ (m' : ℕ) (e : Fin (m' * 2 ^ d) ↪ Fin (m + mAnc)) (a : Fin (m + mAnc) → Bool),
      1 ≤ m' ∧ m ≤ m' * (2 ^ d * (2 ^ d - 1) + 1) ∧ m' * 2 ^ d ≤ m + mAnc ∧
      m' ≤ approxDegree δ (restrictFun f e a) ∧
      m' ≤ approxBlockDegree (blockIndex (m := m') (k := 2 ^ d)) δ (restrictFun f e a) := by
  obtain ⟨m', hnm, N, π, hm'1, hm'bound, hwin⟩ :=
    lemma3_to_nonlocal_game hm hfit C hd f hcorr
  have hNcorr : ε ≤ |channelParityCorr (fun z => f (z ∘ π.symm)) N.toBoolChannel| := by
    have hneg := channelParityCorr_not (fun z => f (z ∘ π.symm)) N.toBoolChannel
    rcases hwin with hw | hw
    · rw [parityGameWinProb_eq_expect, parityGameWinProb_eq_of_channel] at hw
      exact (by linarith : ε ≤ channelParityCorr (fun z => f (z ∘ π.symm)) N.toBoolChannel).trans
        (le_abs_self _)
    · rw [parityGameWinProb_eq_expect, parityGameWinProb_eq_of_channel, hneg] at hw
      exact (by linarith : ε ≤ -channelParityCorr (fun z => f (z ∘ π.symm)) N.toBoolChannel).trans
        (neg_le_abs _)
  obtain ⟨r, hr, hrcorr⟩ := exists_ref_outcome_abs_corr_ge N (fun z => f (z ∘ π.symm))
  let E : NonlocalChannel m' (2 ^ d) 0 := N.conditionRef r hr
  let e : Fin (m' * 2 ^ d) ↪ Fin (m + mAnc) :=
    ⟨fun i => π (Fin.castAdd (m + mAnc - m' * 2 ^ d) i), fun i j hij =>
      Fin.castAdd_injective _ _ (π.injective hij)⟩
  let a : Fin (m + mAnc) → Bool := fun q =>
    Fin.addCases (fun _ => false) r (π.symm q)
  have hgeq : (fun y : Fin (m' * 2 ^ d) → Bool => f (Fin.append y r ∘ π.symm)) =
      restrictFun f e a := by
    funext y; rw [restrictFun_apply]
    congr 1; funext q
    simp only [Function.comp_apply]
    cases hfind : (List.finRange (m' * 2 ^ d)).find? (fun i => e i == q) with
    | some i =>
      have hi : e i = q := by simpa using List.find?_some hfind
      have hi' : π (Fin.castAdd (m + mAnc - m' * 2 ^ d) i) = q := hi
      rw [← hi', π.symm_apply_apply, Fin.append_left]
    | none =>
      have hnone : ∀ i : Fin (m' * 2 ^ d), e i ≠ q := fun i hi => by
        have := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp [hi] at this
      have hsplit : ∃ j : Fin (m + mAnc - m' * 2 ^ d),
          π.symm q = Fin.natAdd (m' * 2 ^ d) j := by
        refine Fin.addCases
          (motive := fun w => w = π.symm q → ∃ j : Fin (m + mAnc - m' * 2 ^ d),
            π.symm q = Fin.natAdd (m' * 2 ^ d) j)
          (fun i hw => absurd (by
            change π (Fin.castAdd (m + mAnc - m' * 2 ^ d) i) = q
            rw [hw, π.apply_symm_apply]) (hnone i))
          (fun j hw => ⟨j, hw.symm⟩)
          (π.symm q) rfl
      obtain ⟨j, hj⟩ := hsplit
      simp [a, hj, Fin.append_right]
  have hgap := channelParityCorr_eq_distinguishing_gap hm'1 (restrictFun f e a) E.toBoolChannel
  let μ := (uniformEven m' hm'1).bind E.toBoolChannel
  let ν := (uniformOdd m' hm'1).bind E.toBoolChannel
  have hdist : 2 * (δ : ℝ) < |(μ.map (restrictFun f e a) true).toReal -
      (ν.map (restrictFun f e a) true).toReal| := by
    have h1 : ε ≤ |channelParityCorr (restrictFun f e a) E.toBoolChannel| := by
      rw [← hgeq]; exact hNcorr.trans hrcorr
    rw [hgap, abs_neg] at h1
    exact hδ.trans_le h1
  have hM : KIndistinguishable (m' - 1) μ ν := by
    simpa [μ, ν, VarNonlocalChannel.toNoSignalingChannel_channel, NonlocalChannel.toBoolChannel_eq]
      using nsc_pushforward_kIndistinguishable hm'1
        (E.toNoSignalingChannel (fixedBlockEquiv m' (2 ^ d) 0))
  have hB : BlockKIndistinguishable (blockIndex (m := m') (k := 2 ^ d)) (m' - 1) μ ν :=
    nonlocal_pushforward_blockKIndistinguishable hm'1 (Nat.two_pow_pos d) E
  have hnot_fooled : ¬ FooledByKIndist (m' - 1) (2 * δ) (restrictFun f e a) := fun hf => by
    have := hf μ ν hM
    linarith
  have hnot_bfooled :
      ¬ FooledByBlockKIndist (blockIndex (m := m') (k := 2 ^ d)) (m' - 1) (2 * δ)
        (restrictFun f e a) := fun hf => by
    have := hf μ ν hB
    linarith
  have hdeg_gt : ¬ approxDegree δ (restrictFun f e a) ≤ m' - 1 := by
    have hiff := bogdanov_approx_degree_iff (restrictFun f e a) (m' - 1) (2 * δ)
    have hhalf : (2 * δ : ℝ≥0) / 2 = δ := by ext; push_cast; ring
    rw [hhalf] at hiff
    exact mt hiff.mpr hnot_fooled
  have hbdeg_gt : ¬ approxBlockDegree (blockIndex (m := m') (k := 2 ^ d)) δ
      (restrictFun f e a) ≤ m' - 1 := by
    have hiff := blockwise_bogdanov_approx_degree_iff
      (blockIndex (m := m') (k := 2 ^ d)) (restrictFun f e a) (m' - 1) (2 * δ)
    have hhalf : (2 * δ : ℝ≥0) / 2 = δ := by ext; push_cast; ring
    rw [hhalf] at hiff
    exact mt hiff.mpr hnot_bfooled
  exact ⟨m', e, a, hm'1, hm'bound, hnm, by omega, by omega⟩

/-- **Corollary 5 (`cor:deg`, `main.tex:587-590`)**: if a function class `F` is closed under
inverse-polynomial restrictions and has sublinear `1/3`-approximate degree (`deg̃[F] = o(n)`),
then `F ∘ QNC0/qpoly` cannot achieve `Ω(1)` correlation with parity. -/
theorem cor_deg_of_sublinear_approxDeg (F : FunctionClass)
    (hclosed : ClosedUnderInvPolyRestrictions F)
    (hsub : ∀ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ g ∈ F n, (approxDeg g : ℝ) ≤ c * (n : ℝ))
    (d : ℕ) (p : ℕ → ℕ) (hp : PolynomiallyBounded p)
    (m : ℕ → ℕ) (hm : ∀ n, m n ≤ p n)
    (C : ∀ n, QNC0Circuit n (m n)) (hCd : ∀ n, (C n).depth ≤ d)
    (f : ∀ n, BooleanFunction (n + m n)) (hf : ∀ n, f n ∈ F (n + m n)) :
    Filter.Tendsto (fun n => channelParityCorr (f n) (C n).channel) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ≥0 := ⟨ε / 4, by positivity⟩
  have hδpos : 0 < (δ : ℝ) := by change 0 < ε / 4; linarith
  obtain ⟨K, hK⟩ := exists_const_approxDegree_le_mul_approxDeg hδpos
  let c : ℝ := 1 / (((K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d)
  have hcpos : 0 < c := by dsimp [c]; positivity
  obtain ⟨N₀, hN₀⟩ := hsub c hcpos
  -- Build a single polynomial `Q` bounding `n + p n ≤ Q(m' * 2^d)` whenever
  -- `n ≤ m' * (2^d * (2^d - 1) + 1)`.
  let D : ℕ := 2 ^ d * (2 ^ d - 1) + 1
  obtain ⟨C₀, degp, hpoly⟩ := polynomiallyBounded_iff_le.mp hp
  let Q : ℕ → ℕ := fun u => D * u + C₀ * (D * u + 1) ^ degp
  have hQpoly : PolynomiallyBounded Q := by
    rw [polynomiallyBounded_iff_le]
    refine ⟨D + C₀ * (D + 1) ^ degp, degp + 1, fun u => ?_⟩
    have h1 : D * u ≤ D * (u + 1) ^ (degp + 1) := by
      have : u ≤ (u + 1) ^ (degp + 1) :=
        (Nat.le_succ u).trans (Nat.le_self_pow (Nat.succ_ne_zero _) (u + 1))
      exact Nat.mul_le_mul_left D this
    have h2 : C₀ * (D * u + 1) ^ degp ≤ C₀ * (D + 1) ^ degp * (u + 1) ^ (degp + 1) := by
      have hdu : D * u + 1 ≤ (D + 1) * (u + 1) := by nlinarith
      calc
        C₀ * (D * u + 1) ^ degp
          ≤ C₀ * ((D + 1) * (u + 1)) ^ degp := Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hdu _)
        _ = C₀ * (D + 1) ^ degp * (u + 1) ^ degp := by rw [mul_pow, mul_assoc]
        _ ≤ C₀ * (D + 1) ^ degp * (u + 1) ^ (degp + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos u) (Nat.le_succ degp))
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 h2
  refine ⟨max (max 1 (2 ^ d)) (D * N₀), fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  by_contra hge
  push Not at hge
  have hn1 : 1 ≤ n := (le_max_left 1 (2 ^ d)).trans ((le_max_left _ _).trans hn)
  have hfit : 2 ^ d ≤ n + m n :=
    ((le_max_right 1 (2 ^ d)).trans ((le_max_left _ _).trans hn)).trans (Nat.le_add_right n _)
  have hδlt : 2 * (δ : ℝ) < ε := by change 2 * (ε / 4) < ε; linarith
  obtain ⟨m', e, a, hm'1, hm'bound, hnm, hdeg, _⟩ :=
    thm_approx_deg hn1 hfit (C n) (hCd n) (f n) hge hδlt
  have hNleQ : n + m n ≤ Q (m' * 2 ^ d) := by
    have hn_le : n ≤ D * (m' * 2 ^ d) := by
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      calc
        n ≤ m' * D := hm'bound
        _ = D * m' := mul_comm m' D
        _ ≤ D * (m' * 2 ^ d) := Nat.mul_le_mul_left D (Nat.le_mul_of_pos_right m' h2d)
    have hmn_le : m n ≤ C₀ * (D * (m' * 2 ^ d) + 1) ^ degp :=
      (hm n).trans ((hpoly n).trans
        (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (Nat.add_le_add_right hn_le 1) degp)))
    exact Nat.add_le_add hn_le hmn_le
  have hgF : restrictFun (f n) e a ∈ F (m' * 2 ^ d) :=
    hclosed Q hQpoly (f n) (hf n) hNleQ e a
  have hN0le : N₀ ≤ m' * 2 ^ d := by
    have hDN : D * N₀ ≤ n := (le_max_right _ _).trans hn
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h1 : D * N₀ ≤ D * (m' * 2 ^ d) := by
      calc
        D * N₀ ≤ n := hDN
        _ ≤ m' * D := hm'bound
        _ = D * m' := mul_comm m' D
        _ ≤ D * (m' * 2 ^ d) := Nat.mul_le_mul_left D (Nat.le_mul_of_pos_right m' h2d)
    exact Nat.le_of_mul_le_mul_left h1 (by dsimp [D]; omega)
  have hupper := hN₀ (m' * 2 ^ d) hN0le (restrictFun (f n) e a) hgF
  have hcomb : (m' : ℝ) ≤ (K : ℝ) * (c * ((m' * 2 ^ d : ℕ) : ℝ)) := by
    calc
      (m' : ℝ) ≤ (approxDegree δ (restrictFun (f n) e a) : ℝ) := by exact_mod_cast hdeg
      _ ≤ ((K * approxDeg (restrictFun (f n) e a) : ℕ) : ℝ) := by exact_mod_cast hK _
      _ = (K : ℝ) * (approxDeg (restrictFun (f n) e a) : ℝ) := by push_cast; rfl
      _ ≤ (K : ℝ) * (c * ((m' * 2 ^ d : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg K)
  have hrhs : (K : ℝ) * (c * ((m' * 2 ^ d : ℕ) : ℝ)) < (m' : ℝ) := by
    have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
    have hKpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    dsimp only [c]
    push_cast
    have heq : (K : ℝ) * (1 / (((K : ℝ) + 1) * (2 : ℝ) ^ d) * ((m' : ℝ) * (2 : ℝ) ^ d)) =
        ((K : ℝ) / ((K : ℝ) + 1)) * (m' : ℝ) := by
      field_simp [h2pos.ne', (by positivity : (K : ℝ) + 1 ≠ 0)]
    rw [heq]
    have hlt1 : (K : ℝ) / ((K : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  linarith


end Papers.arxiv_2311_13679
