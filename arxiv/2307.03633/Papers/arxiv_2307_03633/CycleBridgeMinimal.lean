module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Selvi Kara, Augustine O'Keefe,
   "The MorseResolutions package for Macaulay2", arXiv:2307.03633v1,
   https://arxiv.org/abs/2307.03633v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03633.CycleBridgeDefs
public import Papers.arxiv_2307_03633.CycleBridgeFriendly
public import Papers.arxiv_2307_03633.CycleBridgeMinimalPos

/-!
# Odd-Cycle Obstruction to Bridge-Minimality (`n ≥ 9`) and Table 1 Classification

This module formalizes the negative half of Table 1 (`main.tex:409-423`) and Section 4.1 of
Chau–Kara–O'Keefe (`arXiv:2307.03633`):

1. **Universal cycle-order pattern (`exists_odd_cycle_pattern_ord`)**: for every odd `n ≥ 3` and
   every linear order `ord₀` on `Fin n`, there exists `s : Fin n` with `s + 2 < s + 1` and
   `s + 3 < s + 4` under `ord₀`.
2. **Exact 8-cell `P₇` fiber and gradient walk obstruction (`odd n ≥ 9`)**: on the 6-edge subpath
   `E_s = {s, s+1, s+2, s+3, s+4, s+5}` (which has `9 ≤ n` distinct consecutive vertices), the
   entire fiber of cells with cover `V_s = {s, ..., s+6}` has 8 cells (`E_s`, four 5-cells `τ₁..τ₄`,
   three 4-cells `c₁₃, c₂₃, c₂₄`). Across all 4 subcases of `ord₀`, `c₂₃` is critical and one of
   `τ₁..τ₄` is critical of the same LCM with Morse differential coefficient `±1` (`IsUnit` in `ℤ`),
   forcing strict Betti drops `β_4 < morseRank _ _ 4` and `β_5 < morseRank _ _ 5` over every
   field `k : Type u` (`not_isCycleBridgeMinimal_of_odd_of_nine_le`).
3. **`C_9` strict Betti obstruction & Table 1 (`3 ≤ n ≤ 10`)**: `27 < morseRank _ _ 4` and
   `9 < morseRank _ _ 5` for every Barile–Macchia resolution of `C_9` (`main.tex:437-457`), and
   `table1_cycleGraph_classification` summarizing Columns 2 and 3 of Table 1.

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_03633

open MvPolynomial SimpleGraph

universe u

/-! ### 1. Universal Order Pattern on Odd Cycles -/

section OddPattern

private lemma discrete_ivt_bool {g : ℕ → Bool} :
    ∀ N : ℕ, g 0 = false → g N = true → ∃ k < N, g k = false ∧ g (k + 1) = true
  | 0, h0, hN => Bool.noConfusion (h0.symm.trans hN)
  | N + 1, h0, hN => by
    cases hgN : g N with
    | false => exact ⟨N, Nat.lt_succ_self N, hgN, hN⟩
    | true =>
      obtain ⟨k, hk, h1, h2⟩ := discrete_ivt_bool N h0 hgN
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩

/-- For every odd `n ≥ 3` and every total order `ord₀` on `Fin n`, there is an index `s : Fin n`
satisfying `s + 2 < s + 1` and `s + 3 < s + 4` under `ord₀`. -/
theorem exists_odd_cycle_pattern_ord {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n)
    (ord₀ : LinearOrder (Fin n)) :
    ∃ s : Fin n, @LT.lt _ ord₀.toLT (s + 2) (s + 1) ∧ @LT.lt _ ord₀.toLT (s + 3) (s + 4) := by
  let lt₀ : Fin n → Fin n → Prop := @LT.lt _ ord₀.toLT
  let decLt₀ : ∀ a b : Fin n, Decidable (lt₀ a b) := fun a b ↦ ord₀.toDecidableLT a b
  let dir : Fin n → Bool := fun i ↦ @decide (lt₀ i (i + 1)) (decLt₀ i (i + 1))
  let m : Fin n := @Finset.min' _ ord₀ Finset.univ ⟨0, Finset.mem_univ 0⟩
  have hm_lt : ∀ y : Fin n, y ≠ m → lt₀ m y := fun y hy ↦
    @lt_of_le_of_ne _ ord₀.toPartialOrder m y
      (@Finset.min'_le _ ord₀ Finset.univ y (Finset.mem_univ y)) hy.symm
  have hdir_m : dir m = true := by
    simp only [dir, decide_eq_true_eq]
    exact hm_lt (m + 1) (fin_add_one_ne_self (by omega) m)
  have hdir_pred : dir (m - 1) = false := by
    simp only [dir, decide_eq_false_iff_not, sub_add_cancel]
    exact @not_lt_of_gt _ ord₀.toPreorder _ _ (hm_lt (m - 1) (fin_sub_one_ne_self (by omega) m))
  rcases hodd with ⟨r, hr⟩
  let g : ℕ → Bool := fun k ↦ dir ((m - 1) + Fin.ofNat n (2 * k))
  have hg0 : g 0 = false := by
    simpa only [g, Nat.mul_zero, show Fin.ofNat n 0 = 0 from rfl, add_zero] using hdir_pred
  have hgn : Fin.ofNat n (2 * (r + 1)) = (1 : Fin n) :=
    Fin.ext (by simp only [Fin.val_ofNat, Fin.val_one' n, show 2 * (r + 1) = n + 1 by omega,
      Nat.add_mod_left])
  have hgN : g (r + 1) = true := by
    simpa only [g, hgn, sub_add_cancel] using hdir_m
  obtain ⟨k, _, hk0, hk1⟩ := discrete_ivt_bool (r + 1) hg0 hgN
  let t : Fin n := (m - 1) + Fin.ofNat n (2 * k)
  let s : Fin n := t - 1
  have ht1 : s + 1 = t := sub_add_cancel t 1
  have hfin_add : ∀ a b : ℕ, Fin.ofNat n (a + b) = Fin.ofNat n a + Fin.ofNat n b := fun a b ↦
    Fin.ext (by rw [Fin.val_ofNat, Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Nat.add_mod])
  have ht2 : s + 2 = t + 1 := by
    rw [← ht1, add_assoc, ← show Fin.ofNat n 1 = 1 from rfl, ← show Fin.ofNat n 2 = 2 from rfl,
      ← hfin_add]
  have hk_step : (m - 1) + Fin.ofNat n (2 * (k + 1)) = t + 2 := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, hfin_add, ← add_assoc]
    rfl
  have ht3 : t + 2 = s + 3 := by
    rw [← ht1, add_assoc, ← show Fin.ofNat n 1 = 1 from rfl, ← show Fin.ofNat n 2 = 2 from rfl,
      ← hfin_add]
    rfl
  have hs34 : (s + 3) + 1 = s + 4 := by
    rw [add_assoc, ← show Fin.ofNat n 3 = 3 from rfl, ← show Fin.ofNat n 1 = 1 from rfl,
      ← hfin_add]
    rfl
  refine ⟨s, ?_, ?_⟩
  · have hnot : ¬ lt₀ t (t + 1) := by simpa only [g, dir, decide_eq_false_iff_not] using hk0
    have hgt : lt₀ (t + 1) t :=
      (@lt_or_gt_of_ne _ ord₀ _ _ (fin_add_one_ne_self (by omega) t).symm).resolve_left
        hnot
    rwa [ht1, ht2]
  · simpa only [g, hk_step, ht3, dir, decide_eq_true_eq, hs34] using hk1

end OddPattern

/-! ### 2. Combinatorial `P₇` Fiber Geometry (`9 ≤ n`) -/

section P7Fiber

private def p7Edge {n : ℕ} [NeZero n] (s : Fin n) (i : ℕ) : Fin n := s + Fin.ofNat n i

private lemma p7Edge_zero {n : ℕ} [NeZero n] (s : Fin n) : p7Edge s 0 = s := by
  simp [p7Edge]

private lemma p7Edge_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (s : Fin n) (i : ℕ) :
    p7Edge s i + 1 = p7Edge s (i + 1) := by
  apply Fin.ext
  simp only [p7Edge, Fin.val_add, Fin.val_ofNat, Fin.val_one' n,
    Nat.mod_eq_of_lt (by omega : 1 < n), Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

private lemma p7Edge_sub_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (s : Fin n) (i : ℕ) :
    p7Edge s (i + 1) - 1 = p7Edge s i :=
  sub_eq_of_eq_add (p7Edge_add_one hn s i).symm

private lemma p7Edge_inj_lt {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) {a b : ℕ}
    (ha : a < 9) (hb : b < 9) : p7Edge s a = p7Edge s b ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg Fin.val (add_left_cancel h)
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    exact hv
  · intro h; rw [h]

private def p7Emb {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) : Fin 6 ↪ Fin n :=
  ⟨fun i ↦ p7Edge s i.1, fun a b h ↦
    Fin.ext ((p7Edge_inj_lt hn s (by omega) (by omega)).mp h)⟩

private def p7Sub {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) (U : Finset (Fin 6)) :
    Finset (Fin n) :=
  U.map (p7Emb hn s)

private def p7Cov {n : ℕ} [NeZero n] (s : Fin n) : Finset (Fin n) :=
  {p7Edge s 0, p7Edge s 1, p7Edge s 2, p7Edge s 3, p7Edge s 4, p7Edge s 5, p7Edge s 6}

private def uEs : Finset (Fin 6) := {0, 1, 2, 3, 4, 5}
private def uTau1 : Finset (Fin 6) := {0, 2, 3, 4, 5}
private def uTau2 : Finset (Fin 6) := {0, 1, 3, 4, 5}
private def uTau3 : Finset (Fin 6) := {0, 1, 2, 4, 5}
private def uTau4 : Finset (Fin 6) := {0, 1, 2, 3, 5}
private def uC13 : Finset (Fin 6) := {0, 1, 3, 5}
private def uC23 : Finset (Fin 6) := {0, 2, 3, 5}
private def uC24 : Finset (Fin 6) := {0, 2, 4, 5}

private def p7FiberU : Finset (Finset (Fin 6)) :=
  {uEs, uTau1, uTau2, uTau3, uTau4, uC13, uC23, uC24}

private def isP7CovU (U : Finset (Fin 6)) : Bool :=
  decide ((0 : Fin 6) ∈ U ∧ (5 : Fin 6) ∈ U ∧ ((1 : Fin 6) ∈ U ∨ (2 : Fin 6) ∈ U) ∧
    ((2 : Fin 6) ∈ U ∨ (3 : Fin 6) ∈ U) ∧ ((3 : Fin 6) ∈ U ∨ (4 : Fin 6) ∈ U))

private lemma isP7CovU_eq_true_iff (U : Finset (Fin 6)) :
    isP7CovU U = true ↔ (0 : Fin 6) ∈ U ∧ (5 : Fin 6) ∈ U ∧
      ((1 : Fin 6) ∈ U ∨ (2 : Fin 6) ∈ U) ∧ ((2 : Fin 6) ∈ U ∨ (3 : Fin 6) ∈ U) ∧
      ((3 : Fin 6) ∈ U ∨ (4 : Fin 6) ∈ U) := by
  simp only [isP7CovU, decide_eq_true_eq]

private lemma mem_p7FiberU_iff (U : Finset (Fin 6)) : U ∈ p7FiberU ↔ isP7CovU U = true := by
  revert U; decide

private lemma p7_fiber_card4 {U : Finset (Fin 6)} :
    U ∈ p7FiberU → U.card = 4 → U = uC13 ∨ U = uC23 ∨ U = uC24 := by
  revert U; decide

private lemma p7_fiber_card5 {U : Finset (Fin 6)} :
    U ∈ p7FiberU → U.card = 5 → U = uTau1 ∨ U = uTau2 ∨ U = uTau3 ∨ U = uTau4 := by
  revert U; decide

private lemma p7_fiber_card6 {U : Finset (Fin 6)} :
    U ∈ p7FiberU → U.card = 6 → U = uEs := by
  revert U; decide

private lemma mem_p7Sub_iff {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) (U : Finset (Fin 6))
    {v : Fin n} : v ∈ p7Sub hn s U ↔ ∃ i : Fin 6, i ∈ U ∧ p7Edge s i.1 = v := by
  simp only [p7Sub, Finset.mem_map, p7Emb]; exact Iff.rfl

private lemma p7Sub_inj {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) :
    Function.Injective (p7Sub hn s) :=
  Finset.map_injective (p7Emb hn s)

private lemma p7Edge_mem_p7Sub_iff {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (U : Finset (Fin 6)) {k : ℕ} (hk : k < 9) :
    p7Edge s k ∈ p7Sub hn s U ↔ ∃ h : k < 6, (⟨k, h⟩ : Fin 6) ∈ U := by
  rw [mem_p7Sub_iff]; refine ⟨fun ⟨i, hi, heq⟩ ↦ ?_, fun ⟨h, hi⟩ ↦ ⟨⟨k, h⟩, hi, rfl⟩⟩
  have hval := (p7Edge_inj_lt hn s (by omega) hk).mp heq
  subst hval; exact ⟨i.2, hi⟩

private lemma p7Edge_fin_mem_p7Sub_iff {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (U : Finset (Fin 6)) (i : Fin 6) : p7Edge s i.1 ∈ p7Sub hn s U ↔ i ∈ U := by
  rw [mem_p7Sub_iff]
  exact ⟨fun ⟨j, hj, heq⟩ ↦ (Fin.ext ((p7Edge_inj_lt hn s (by omega) (by omega)).mp heq)) ▸ hj,
    fun hi ↦ ⟨i, hi, rfl⟩⟩

private lemma p7Edge_sub_one_notMem_p7Sub {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (U : Finset (Fin 6)) : p7Edge s 0 - 1 ∉ p7Sub hn s U := by
  intro h; obtain ⟨i, _, hi⟩ := (mem_p7Sub_iff hn s U).mp h
  have h1 := congrArg (· + 1) hi
  rw [sub_add_cancel, p7Edge_add_one (by omega)] at h1
  have := (p7Edge_inj_lt hn s (by omega) (by omega)).mp h1
  omega

private lemma p7Edge_six_add_one_notMem_p7Cov {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) :
    p7Edge s 6 + 1 ∉ p7Cov s := by
  rw [p7Edge_add_one (by omega)]
  simp only [p7Cov, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    exact absurd ((p7Edge_inj_lt hn s (by omega) (by omega)).mp h) (by omega)

private lemma cycleCover_p7Sub_eq_iff {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (U : Finset (Fin 6)) : cycleCover n (p7Sub hn s U) = p7Cov s ↔ isP7CovU U = true := by
  have hsub : cycleCover n (p7Sub hn s U) ⊆ p7Cov s := by
    intro v hv
    rw [mem_cycleCover_iff, mem_p7Sub_iff, mem_p7Sub_iff] at hv
    rcases hv with ⟨i, _, rfl⟩ | ⟨i, _, hi⟩
    · fin_cases i <;> simp [p7Cov]
    · have hv' : v = p7Edge s (i.1 + 1) := by
        rw [← sub_add_cancel v 1, ← hi, p7Edge_add_one (by omega)]
      rw [hv']; fin_cases i <;> simp [p7Cov]
  have hmem_k : ∀ {k : ℕ}, k ≤ 6 →
      (p7Edge s k ∈ cycleCover n (p7Sub hn s U) ↔
        (∃ hk : k < 6, (⟨k, hk⟩ : Fin 6) ∈ U) ∨
        (∃ m : Fin 6, m.1 + 1 = k ∧ m ∈ U)) := fun {k} hk ↦ by
    rw [mem_cycleCover_iff, p7Edge_mem_p7Sub_iff hn s U (by omega)]
    refine or_congr_right ?_
    cases k with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, exists_false, iff_false]
      exact p7Edge_sub_one_notMem_p7Sub hn s U
    | succ k' =>
      rw [p7Edge_sub_one (by omega), p7Edge_mem_p7Sub_iff hn s U (by omega)]
      exact ⟨fun ⟨h', hm⟩ ↦ ⟨⟨k', h'⟩, rfl, hm⟩, fun ⟨m, hm, hmU⟩ ↦ by
        obtain rfl : m.1 = k' := by omega
        exact ⟨m.2, hmU⟩⟩
  constructor
  · intro hcov
    have hm : ∀ k, k ≤ 6 → p7Edge s k ∈ cycleCover n (p7Sub hn s U) := fun k hk ↦ by
      rw [hcov]; interval_cases k <;> simp [p7Cov]
    have h0 := (hmem_k (by omega : 0 ≤ 6)).mp (hm 0 (by omega))
    have h2 := (hmem_k (by omega : 2 ≤ 6)).mp (hm 2 (by omega))
    have h3 := (hmem_k (by omega : 3 ≤ 6)).mp (hm 3 (by omega))
    have h4 := (hmem_k (by omega : 4 ≤ 6)).mp (hm 4 (by omega))
    have h6 := (hmem_k (by omega : 6 ≤ 6)).mp (hm 6 (by omega))
    rcases h0 with ⟨_, h0⟩ | ⟨m, hm0, _⟩
    · rcases h6 with ⟨h6, _⟩ | ⟨m6, hm6, hm6U⟩
      · omega
      · have : m6 = 5 := Fin.ext (by omega)
        subst this
        refine (isP7CovU_eq_true_iff U).mpr ⟨h0, hm6U, ?_, ?_, ?_⟩
        · rcases h2 with ⟨_, h2⟩ | ⟨m2, hm2, hm2U⟩
          · exact Or.inr h2
          · obtain rfl : m2 = 1 := Fin.ext (by omega); exact Or.inl hm2U
        · rcases h3 with ⟨_, h3⟩ | ⟨m3, hm3, hm3U⟩
          · exact Or.inr h3
          · obtain rfl : m3 = 2 := Fin.ext (by omega); exact Or.inl hm3U
        · rcases h4 with ⟨_, h4⟩ | ⟨m4, hm4, hm4U⟩
          · exact Or.inr h4
          · obtain rfl : m4 = 3 := Fin.ext (by omega); exact Or.inl hm4U
    · omega
  · intro hcovU
    rcases (isP7CovU_eq_true_iff U).mp hcovU with ⟨h0, h5, h12, h23, h34⟩
    refine Finset.Subset.antisymm hsub fun v hv ↦ ?_
    simp only [p7Cov, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hmem_k (by omega : 0 ≤ 6)).mpr (Or.inl ⟨by omega, h0⟩)
    · exact (hmem_k (by omega : 1 ≤ 6)).mpr (Or.inr ⟨0, rfl, h0⟩)
    · exact (hmem_k (by omega : 2 ≤ 6)).mpr (h12.elim
        (fun h1 ↦ Or.inr ⟨1, rfl, h1⟩) (fun h2 ↦ Or.inl ⟨by omega, h2⟩))
    · exact (hmem_k (by omega : 3 ≤ 6)).mpr (h23.elim
        (fun h2 ↦ Or.inr ⟨2, rfl, h2⟩) (fun h3 ↦ Or.inl ⟨by omega, h3⟩))
    · exact (hmem_k (by omega : 4 ≤ 6)).mpr (h34.elim
        (fun h3 ↦ Or.inr ⟨3, rfl, h3⟩) (fun h4 ↦ Or.inl ⟨by omega, h4⟩))
    · exact (hmem_k (by omega : 5 ≤ 6)).mpr (Or.inl ⟨by omega, h5⟩)
    · exact (hmem_k (by omega : 6 ≤ 6)).mpr (Or.inr ⟨5, rfl, h5⟩)

private lemma cycleCover_eq_p7Cov_iff {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (S : Finset (Fin n)) :
    cycleCover n S = p7Cov s ↔ ∃ U ∈ p7FiberU, S = p7Sub hn s U := by
  constructor
  · intro hcov
    have hsub : S ⊆ p7Sub hn s Finset.univ := by
      intro u hu
      have hu1 : u ∈ p7Cov s := hcov ▸ mem_cycleCover_iff.mpr (Or.inl hu)
      have hu2 : u + 1 ∈ p7Cov s :=
        hcov ▸ mem_cycleCover_iff.mpr (Or.inr (by simpa only [add_sub_cancel_right] using hu))
      simp only [p7Cov, Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (p7Edge_mem_p7Sub_iff hn s _ (by omega)).mpr ⟨by omega, Finset.mem_univ _⟩
      · exact (p7Edge_mem_p7Sub_iff hn s _ (by omega)).mpr ⟨by omega, Finset.mem_univ _⟩
      · exact (p7Edge_mem_p7Sub_iff hn s _ (by omega)).mpr ⟨by omega, Finset.mem_univ _⟩
      · exact (p7Edge_mem_p7Sub_iff hn s _ (by omega)).mpr ⟨by omega, Finset.mem_univ _⟩
      · exact (p7Edge_mem_p7Sub_iff hn s _ (by omega)).mpr ⟨by omega, Finset.mem_univ _⟩
      · exact (p7Edge_mem_p7Sub_iff hn s _ (by omega)).mpr ⟨by omega, Finset.mem_univ _⟩
      · exact absurd hu2 (p7Edge_six_add_one_notMem_p7Cov hn s)
    let U : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ p7Edge s i.1 ∈ S
    have hSU : S = p7Sub hn s U := by
      ext u; rw [mem_p7Sub_iff]; refine ⟨fun hu ↦ ?_, fun ⟨i, hi, heq⟩ ↦ ?_⟩
      · obtain ⟨i, _, hi⟩ := (mem_p7Sub_iff hn s Finset.univ).mp (hsub hu)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hu⟩, hi⟩
      · exact heq ▸ (Finset.mem_filter.mp hi).2
    have hc : cycleCover n (p7Sub hn s U) = p7Cov s := hSU ▸ hcov
    exact ⟨U, (mem_p7FiberU_iff U).mpr ((cycleCover_p7Sub_eq_iff hn s U).mp hc), hSU⟩
  · rintro ⟨U, hU, rfl⟩
    exact (cycleCover_p7Sub_eq_iff hn s U).mpr ((mem_p7FiberU_iff U).mp hU)

private def uBridges (U : Finset (Fin 6)) : Finset (Fin 6) :=
  U.filter fun i ↦ i ≠ 0 ∧ i ≠ 5 ∧ i - 1 ∈ U ∧ i + 1 ∈ U

private lemma cycleBridges_p7Sub {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (U : Finset (Fin 6)) : cycleBridges n (p7Sub hn s U) = p7Sub hn s (uBridges U) := by
  ext v
  rw [mem_cycleBridges_iff, mem_p7Sub_iff hn s U, mem_p7Sub_iff hn s (uBridges U)]
  simp only [uBridges, Finset.mem_filter]
  constructor
  · rintro ⟨⟨i, hiU, rfl⟩, hbm, hbp⟩
    have h0 : i ≠ 0 := by rintro rfl; exact p7Edge_sub_one_notMem_p7Sub hn s U hbm
    have h5 : i ≠ 5 := by
      rintro rfl
      have h6 : p7Edge s 5 + 1 ∈ p7Sub hn s U := hbp
      rw [p7Edge_add_one (by omega), p7Edge_mem_p7Sub_iff hn s U (by omega)] at h6
      rcases h6 with ⟨hlt, _⟩; omega
    refine ⟨i, ⟨hiU, h0, h5, ?_, ?_⟩, rfl⟩
    · have hi1 : 1 ≤ i.1 := Fin.pos_iff_ne_zero.mpr h0
      have hsub : p7Edge s (i.1 - 1) ∈ p7Sub hn s U := by
        rwa [show p7Edge s (i.1 - 1) = p7Edge s i.1 - 1 from
          (sub_eq_of_eq_add (by rw [p7Edge_add_one (by omega)]; congr 1; omega)).symm]
      rw [p7Edge_mem_p7Sub_iff hn s U (by omega)] at hsub
      obtain ⟨_, hm⟩ := hsub
      convert hm using 1; apply Fin.ext; simp only [Fin.val_sub, Fin.val_one]; omega
    · have hi5 : i.1 ≠ 5 := Fin.val_ne_of_ne h5
      have hi_lt : i.1 < 6 := i.2
      have hadd : p7Edge s (i.1 + 1) ∈ p7Sub hn s U := by
        rw [← p7Edge_add_one (by omega)]; exact hbp
      rw [p7Edge_mem_p7Sub_iff hn s U (by omega)] at hadd
      obtain ⟨_, hm⟩ := hadd
      convert hm using 1; apply Fin.ext
      rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)]
  · rintro ⟨i, ⟨hiU, h0, h5, him, hip⟩, rfl⟩
    refine ⟨⟨i, hiU, rfl⟩, ?_, ?_⟩
    · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)
      have heq : p7Edge s i.1 - 1 = p7Edge s (i - 1).1 := by
        apply sub_eq_of_eq_add
        rw [p7Edge_add_one (by omega)]; congr 1
        simp only [Fin.val_sub, Fin.val_one]; omega
      exact heq ▸ (mem_p7Sub_iff hn s U).mpr ⟨i - 1, him, rfl⟩
    · have hi4 : i.1 ≤ 4 := by
        have := i.2; have := Fin.val_ne_of_ne h5; omega
      have heq : p7Edge s i.1 + 1 = p7Edge s (i + 1).1 := by
        rw [p7Edge_add_one (by omega)]; congr 1
        rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)]
      exact heq ▸ (mem_p7Sub_iff hn s U).mpr ⟨i + 1, hip, rfl⟩

private lemma uBridges_values :
    uBridges uEs = {1, 2, 3, 4} ∧ uBridges uTau1 = {3, 4} ∧ uBridges uTau2 = {4} ∧
    uBridges uTau3 = {1} ∧ uBridges uTau4 = {1, 2} ∧
    uBridges uC13 = ∅ ∧ uBridges uC23 = ∅ ∧ uBridges uC24 = ∅ := by decide

private lemma u_erases :
    uEs.erase 2 = uTau2 ∧ uEs.erase 3 = uTau3 ∧
    uTau1.erase 3 = uC24 ∧ uTau2.erase 4 = uC13 ∧
    uTau3.erase 1 = uC24 ∧ uTau4.erase 2 = uC13 := by decide

private lemma u_inserts :
    insert (1 : Fin 6) uC24 = uTau3 ∧ insert (3 : Fin 6) uC24 = uTau1 ∧
    insert (2 : Fin 6) uC13 = uTau4 ∧ insert (4 : Fin 6) uC13 = uTau2 := by decide

private lemma p7Sub_erase {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (U : Finset (Fin 6)) (i : Fin 6) :
    (p7Sub hn s U).erase (p7Edge s i.1) = p7Sub hn s (U.erase i) := by
  ext v; simp only [Finset.mem_erase, mem_p7Sub_iff]
  constructor
  · rintro ⟨hv, j, hjU, rfl⟩
    exact ⟨j, ⟨fun hji ↦ hv (hji ▸ rfl), hjU⟩, rfl⟩
  · rintro ⟨j, ⟨hji, hjU⟩, rfl⟩
    exact ⟨fun heq ↦ hji (Fin.ext ((p7Edge_inj_lt hn s (by omega) (by omega)).mp heq)), j, hjU, rfl⟩

private lemma p7Sub_insert {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (i : Fin 6) (U : Finset (Fin 6)) :
    insert (p7Edge s i.1) (p7Sub hn s U) = p7Sub hn s (insert i U) := by
  simp only [p7Sub, Finset.map_insert]; rfl

private lemma p7Sub_erase_tau1 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) :
    (p7Sub hn s uTau1).erase (p7Edge s 3) = p7Sub hn s uC24 :=
  (p7Sub_erase hn s uTau1 3).trans (congrArg (p7Sub hn s) u_erases.2.2.1)

private lemma p7Sub_erase_tau2 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) :
    (p7Sub hn s uTau2).erase (p7Edge s 4) = p7Sub hn s uC13 :=
  (p7Sub_erase hn s uTau2 4).trans (congrArg (p7Sub hn s) u_erases.2.2.2.1)

private lemma p7Sub_erase_tau3 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) :
    (p7Sub hn s uTau3).erase (p7Edge s 1) = p7Sub hn s uC24 :=
  (p7Sub_erase hn s uTau3 1).trans (congrArg (p7Sub hn s) u_erases.2.2.2.2.1)

private lemma p7Sub_erase_tau4 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) :
    (p7Sub hn s uTau4).erase (p7Edge s 2) = p7Sub hn s uC13 :=
  (p7Sub_erase hn s uTau4 2).trans (congrArg (p7Sub hn s) u_erases.2.2.2.2.2)

private lemma p7_sb_tau1 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n)) (h34 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 4))
    (h : (cycleBridges n (p7Sub hn s uTau1)).Nonempty) :
    cycleSmallestBridge n ord₀ (p7Sub hn s uTau1) h = p7Edge s 3 := by
  rw [cycleSmallestBridge_eq_iff, cycleBridges_p7Sub, uBridges_values.2.1]
  refine ⟨(p7Edge_fin_mem_p7Sub_iff hn s _ 3).mpr (by decide), fun i hi ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := (mem_p7Sub_iff hn s _).mp hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact @le_refl _ ord₀.toPreorder _
  · exact @le_of_lt _ ord₀.toPreorder _ _ h34

private lemma p7_sb_tau2 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n)) (h : (cycleBridges n (p7Sub hn s uTau2)).Nonempty) :
    cycleSmallestBridge n ord₀ (p7Sub hn s uTau2) h = p7Edge s 4 := by
  rw [cycleSmallestBridge_eq_iff, cycleBridges_p7Sub, uBridges_values.2.2.1]
  refine ⟨(p7Edge_fin_mem_p7Sub_iff hn s _ 4).mpr (by decide), fun i hi ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := (mem_p7Sub_iff hn s _).mp hi
  rw [Finset.mem_singleton] at hj; subst hj
  exact @le_refl _ ord₀.toPreorder _

private lemma p7_sb_tau3 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n)) (h : (cycleBridges n (p7Sub hn s uTau3)).Nonempty) :
    cycleSmallestBridge n ord₀ (p7Sub hn s uTau3) h = p7Edge s 1 := by
  rw [cycleSmallestBridge_eq_iff, cycleBridges_p7Sub, uBridges_values.2.2.2.1]
  refine ⟨(p7Edge_fin_mem_p7Sub_iff hn s _ 1).mpr (by decide), fun i hi ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := (mem_p7Sub_iff hn s _).mp hi
  rw [Finset.mem_singleton] at hj; subst hj
  exact @le_refl _ ord₀.toPreorder _

private lemma p7_sb_tau4 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n)) (h21 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 1))
    (h : (cycleBridges n (p7Sub hn s uTau4)).Nonempty) :
    cycleSmallestBridge n ord₀ (p7Sub hn s uTau4) h = p7Edge s 2 := by
  rw [cycleSmallestBridge_eq_iff, cycleBridges_p7Sub, uBridges_values.2.2.2.2.1]
  refine ⟨(p7Edge_fin_mem_p7Sub_iff hn s _ 2).mpr (by decide), fun i hi ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := (mem_p7Sub_iff hn s _).mp hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact @le_of_lt _ ord₀.toPreorder _ _ h21
  · exact @le_refl _ ord₀.toPreorder _

private lemma p7_sb_es_lt23 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n))
    (h21 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 1))
    (h34 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 4))
    (h23 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 3))
    (h : (cycleBridges n (p7Sub hn s uEs)).Nonempty) :
    cycleSmallestBridge n ord₀ (p7Sub hn s uEs) h = p7Edge s 2 := by
  rw [cycleSmallestBridge_eq_iff, cycleBridges_p7Sub, uBridges_values.1]
  refine ⟨(p7Edge_fin_mem_p7Sub_iff hn s _ 2).mpr (by decide), fun i hi ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := (mem_p7Sub_iff hn s _).mp hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact @le_of_lt _ ord₀.toPreorder _ _ h21
  · exact @le_refl _ ord₀.toPreorder _
  · exact @le_of_lt _ ord₀.toPreorder _ _ h23
  · exact @le_of_lt _ ord₀.toPreorder _ _ (@lt_trans _ ord₀.toPreorder _ _ _ h23 h34)

private lemma p7_sb_es_lt32 {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n))
    (h21 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 1))
    (h34 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 4))
    (h32 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 2))
    (h : (cycleBridges n (p7Sub hn s uEs)).Nonempty) :
    cycleSmallestBridge n ord₀ (p7Sub hn s uEs) h = p7Edge s 3 := by
  rw [cycleSmallestBridge_eq_iff, cycleBridges_p7Sub, uBridges_values.1]
  refine ⟨(p7Edge_fin_mem_p7Sub_iff hn s _ 3).mpr (by decide), fun i hi ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := (mem_p7Sub_iff hn s _).mp hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact @le_of_lt _ ord₀.toPreorder _ _ (@lt_trans _ ord₀.toPreorder _ _ _ h32 h21)
  · exact @le_of_lt _ ord₀.toPreorder _ _ h32
  · exact @le_refl _ ord₀.toPreorder _
  · exact @le_of_lt _ ord₀.toPreorder _ _ h34

private lemma p7_c23_isCycleCritical {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n))
    (h21 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 1))
    (h34 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 4)) :
    IsCycleCritical n ord₀ (p7Sub hn s uC23) := by
  rw [isCycleCritical_def]
  refine ⟨fun h ↦ ?_, fun i hiS h heq ↦ ?_⟩
  · rw [cycleBridges_p7Sub, uBridges_values.2.2.2.2.2.2.1, p7Sub, Finset.map_empty] at h
    exact False.elim (Finset.not_nonempty_empty h)
  · have hcov : cycleCover n (insert i (p7Sub hn s uC23)) = p7Cov s := by
      have hbr := cycleSmallestBridge_mem_cycleBridges n ord₀ h
      rw [heq] at hbr
      rw [← cycleCover_erase_of_mem_cycleBridges (by omega) hbr, Finset.erase_insert hiS,
        cycleCover_p7Sub_eq_iff]
      decide
    obtain ⟨U, hU, hUeq⟩ := (cycleCover_eq_p7Cov_iff hn s _).mp hcov
    have hcard5 : U.card = 5 := by
      have hcardS : (insert i (p7Sub hn s uC23)).card = 5 := by
        rw [Finset.card_insert_of_notMem hiS, p7Sub, Finset.card_map, show uC23.card = 4 by decide]
      rw [hUeq, p7Sub, Finset.card_map] at hcardS
      exact hcardS
    have hor := p7_fiber_card5 hU hcard5
    have hU_br : (cycleBridges n (p7Sub hn s U)).Nonempty := hUeq ▸ h
    have hsbU : cycleSmallestBridge n ord₀ (p7Sub hn s U) hU_br = i :=
      (cycleSmallestBridge_congr ord₀ hUeq.symm _ h).trans heq
    have her : (p7Sub hn s U).erase (cycleSmallestBridge n ord₀ (p7Sub hn s U) hU_br) =
        p7Sub hn s uC23 := by
      rw [hsbU, ← hUeq, Finset.erase_insert hiS]
    rcases hor with rfl | rfl | rfl | rfl
    · rw [p7_sb_tau1 hn s ord₀ h34, p7Sub_erase_tau1] at her
      exact absurd (p7Sub_inj hn s her) (by decide)
    · rw [p7_sb_tau2 hn s ord₀, p7Sub_erase_tau2] at her
      exact absurd (p7Sub_inj hn s her) (by decide)
    · rw [p7_sb_tau3 hn s ord₀, p7Sub_erase_tau3] at her
      exact absurd (p7Sub_inj hn s her) (by decide)
    · rw [p7_sb_tau4 hn s ord₀ h21, p7Sub_erase_tau4] at her
      exact absurd (p7Sub_inj hn s her) (by decide)

private lemma p7_tau_preimage_eq {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n)) (S' T : Finset (Fin n))
    (hT : T ∈ ({p7Sub hn s uTau1, p7Sub hn s uTau2, p7Sub hn s uTau3,
      p7Sub hn s uTau4} : Finset (Finset (Fin n))))
    (h' : (cycleBridges n S').Nonempty) (her : S'.erase (cycleSmallestBridge n ord₀ S' h') = T) :
    S' = p7Sub hn s uEs := by
  have hcov : cycleCover n S' = p7Cov s := by
    rw [← cycleCover_erase_of_mem_cycleBridges (by omega)
      (cycleSmallestBridge_mem_cycleBridges n ord₀ h'), her]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;>
      exact (cycleCover_p7Sub_eq_iff hn s _).mpr (by decide)
  obtain ⟨U, hU, rfl⟩ := (cycleCover_eq_p7Cov_iff hn s S').mp hcov
  have hcard : U.card = 6 := by
    have h1 := Finset.card_erase_add_one (cycleSmallestBridge_mem n ord₀ h')
    rw [her] at h1
    have hT5 : T.card = 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl <;>
        simp only [p7Sub, Finset.card_map] <;> decide
    rw [hT5, p7Sub, Finset.card_map] at h1
    omega
  exact congrArg (p7Sub hn s) (p7_fiber_card6 hU hcard)

end P7Fiber

/-! ### 3. Gradient-Walk Obstruction for Odd `n ≥ 9`, `C_9` Betti Drop, and Table 1 -/

section OddObstruction

private lemma p7_tau1_crit {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n)) (h34 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 4))
    (h13 : @LT.lt _ ord₀.toLT (p7Edge s 1) (p7Edge s 3))
    (h23 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 3))
    (h21 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 1)) :
    IsCycleCritical n ord₀ (p7Sub hn s uTau1) := by
  rw [isCycleCritical_def]; refine ⟨fun h ↦ ?_, fun i hiS h heq ↦ ?_⟩
  · have h3 : (p7Edge s 1) ∉ (p7Sub hn s uTau1).erase (cycleSmallestBridge n ord₀ _ h) := by
      rw [p7_sb_tau1 hn s ord₀ h34, p7Sub_erase_tau1]
      change p7Edge s (1 : Fin 6).1 ∉ p7Sub hn s uC24
      rw [p7Edge_fin_mem_p7Sub_iff]
      decide
    have hins : insert (p7Edge s 1) ((p7Sub hn s uTau1).erase (cycleSmallestBridge n ord₀ _ h)) =
        p7Sub hn s uTau3 := by
      rw [p7_sb_tau1 hn s ord₀ h34, p7Sub_erase_tau1]
      change insert (p7Edge s (1 : Fin 6).1) (p7Sub hn s uC24) = p7Sub hn s uTau3
      rw [p7Sub_insert, u_inserts.1]
    have hbr3 : (cycleBridges n (p7Sub hn s uTau3)).Nonempty := by
      rw [cycleBridges_p7Sub, uBridges_values.2.2.2.1]; simp [p7Sub]
    refine ⟨p7Edge s 1, h3, hins ▸ hbr3, ?_, ?_⟩
    · rw [cycleSmallestBridge_congr ord₀ hins _ hbr3, p7_sb_tau3 hn s ord₀]
    · rwa [p7_sb_tau1 hn s ord₀ h34]
  · have hS : insert i (p7Sub hn s uTau1) = p7Sub hn s uEs :=
      p7_tau_preimage_eq hn s ord₀ (insert i (p7Sub hn s uTau1)) (p7Sub hn s uTau1) (by simp)
        h (by rw [heq, Finset.erase_insert hiS])
    have heq_es : cycleSmallestBridge n ord₀ (p7Sub hn s uEs) (hS ▸ h) = i :=
      (cycleSmallestBridge_congr ord₀ hS.symm _ h).trans heq
    rw [p7_sb_es_lt23 hn s ord₀ h21 h34 h23] at heq_es
    exact hiS (heq_es ▸ (p7Edge_fin_mem_p7Sub_iff hn s uTau1 2).mpr (by decide))

private lemma p7_tau3_crit {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n)) (h34 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 4))
    (h31 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 1))
    (h23 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 3))
    (h21 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 1)) :
    IsCycleCritical n ord₀ (p7Sub hn s uTau3) := by
  rw [isCycleCritical_def]; refine ⟨fun h ↦ ?_, fun i hiS h heq ↦ ?_⟩
  · have h3 : (p7Edge s 3) ∉ (p7Sub hn s uTau3).erase (cycleSmallestBridge n ord₀ _ h) := by
      rw [p7_sb_tau3 hn s ord₀, p7Sub_erase_tau3]
      change p7Edge s (3 : Fin 6).1 ∉ p7Sub hn s uC24
      rw [p7Edge_fin_mem_p7Sub_iff]
      decide
    have hins : insert (p7Edge s 3) ((p7Sub hn s uTau3).erase (cycleSmallestBridge n ord₀ _ h)) =
        p7Sub hn s uTau1 := by
      rw [p7_sb_tau3 hn s ord₀, p7Sub_erase_tau3]
      change insert (p7Edge s (3 : Fin 6).1) (p7Sub hn s uC24) = p7Sub hn s uTau1
      rw [p7Sub_insert, u_inserts.2.1]
    have hbr1 : (cycleBridges n (p7Sub hn s uTau1)).Nonempty := by
      rw [cycleBridges_p7Sub, uBridges_values.2.1]; simp [p7Sub]
    refine ⟨p7Edge s 3, h3, hins ▸ hbr1, ?_, ?_⟩
    · rw [cycleSmallestBridge_congr ord₀ hins _ hbr1, p7_sb_tau1 hn s ord₀ h34]
    · rwa [p7_sb_tau3 hn s ord₀]
  · have hS : insert i (p7Sub hn s uTau3) = p7Sub hn s uEs :=
      p7_tau_preimage_eq hn s ord₀ (insert i (p7Sub hn s uTau3)) (p7Sub hn s uTau3) (by simp)
        h (by rw [heq, Finset.erase_insert hiS])
    have heq_es : cycleSmallestBridge n ord₀ (p7Sub hn s uEs) (hS ▸ h) = i :=
      (cycleSmallestBridge_congr ord₀ hS.symm _ h).trans heq
    rw [p7_sb_es_lt23 hn s ord₀ h21 h34 h23] at heq_es
    exact hiS (heq_es ▸ (p7Edge_fin_mem_p7Sub_iff hn s uTau3 2).mpr (by decide))

private lemma p7_tau2_crit {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n)) (h21 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 1))
    (h34 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 4))
    (h24 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 4))
    (h32 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 2)) :
    IsCycleCritical n ord₀ (p7Sub hn s uTau2) := by
  rw [isCycleCritical_def]; refine ⟨fun h ↦ ?_, fun i hiS h heq ↦ ?_⟩
  · have h2 : (p7Edge s 2) ∉ (p7Sub hn s uTau2).erase (cycleSmallestBridge n ord₀ _ h) := by
      rw [p7_sb_tau2 hn s ord₀, p7Sub_erase_tau2]
      change p7Edge s (2 : Fin 6).1 ∉ p7Sub hn s uC13
      rw [p7Edge_fin_mem_p7Sub_iff]
      decide
    have hins : insert (p7Edge s 2) ((p7Sub hn s uTau2).erase (cycleSmallestBridge n ord₀ _ h)) =
        p7Sub hn s uTau4 := by
      rw [p7_sb_tau2 hn s ord₀, p7Sub_erase_tau2]
      change insert (p7Edge s (2 : Fin 6).1) (p7Sub hn s uC13) = p7Sub hn s uTau4
      rw [p7Sub_insert, u_inserts.2.2.1]
    have hbr4 : (cycleBridges n (p7Sub hn s uTau4)).Nonempty := by
      rw [cycleBridges_p7Sub, uBridges_values.2.2.2.2.1]; simp [p7Sub]
    refine ⟨p7Edge s 2, h2, hins ▸ hbr4, ?_, ?_⟩
    · rw [cycleSmallestBridge_congr ord₀ hins _ hbr4, p7_sb_tau4 hn s ord₀ h21]
    · rwa [p7_sb_tau2 hn s ord₀]
  · have hS : insert i (p7Sub hn s uTau2) = p7Sub hn s uEs :=
      p7_tau_preimage_eq hn s ord₀ (insert i (p7Sub hn s uTau2)) (p7Sub hn s uTau2) (by simp)
        h (by rw [heq, Finset.erase_insert hiS])
    have heq_es : cycleSmallestBridge n ord₀ (p7Sub hn s uEs) (hS ▸ h) = i :=
      (cycleSmallestBridge_congr ord₀ hS.symm _ h).trans heq
    rw [p7_sb_es_lt32 hn s ord₀ h21 h34 h32] at heq_es
    exact hiS (heq_es ▸ (p7Edge_fin_mem_p7Sub_iff hn s uTau2 3).mpr (by decide))

private lemma p7_tau4_crit {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (ord₀ : LinearOrder (Fin n)) (h21 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 1))
    (h34 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 4))
    (h42 : @LT.lt _ ord₀.toLT (p7Edge s 4) (p7Edge s 2))
    (h32 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 2)) :
    IsCycleCritical n ord₀ (p7Sub hn s uTau4) := by
  rw [isCycleCritical_def]; refine ⟨fun h ↦ ?_, fun i hiS h heq ↦ ?_⟩
  · have h4 : (p7Edge s 4) ∉ (p7Sub hn s uTau4).erase (cycleSmallestBridge n ord₀ _ h) := by
      rw [p7_sb_tau4 hn s ord₀ h21, p7Sub_erase_tau4]
      change p7Edge s (4 : Fin 6).1 ∉ p7Sub hn s uC13
      rw [p7Edge_fin_mem_p7Sub_iff]
      decide
    have hins : insert (p7Edge s 4) ((p7Sub hn s uTau4).erase (cycleSmallestBridge n ord₀ _ h)) =
        p7Sub hn s uTau2 := by
      rw [p7_sb_tau4 hn s ord₀ h21, p7Sub_erase_tau4]
      change insert (p7Edge s (4 : Fin 6).1) (p7Sub hn s uC13) = p7Sub hn s uTau2
      rw [p7Sub_insert, u_inserts.2.2.2]
    have hbr2 : (cycleBridges n (p7Sub hn s uTau2)).Nonempty := by
      rw [cycleBridges_p7Sub, uBridges_values.2.2.1]; simp [p7Sub]
    refine ⟨p7Edge s 4, h4, hins ▸ hbr2, ?_, ?_⟩
    · rw [cycleSmallestBridge_congr ord₀ hins _ hbr2, p7_sb_tau2 hn s ord₀]
    · rwa [p7_sb_tau4 hn s ord₀ h21]
  · have hS : insert i (p7Sub hn s uTau4) = p7Sub hn s uEs :=
      p7_tau_preimage_eq hn s ord₀ (insert i (p7Sub hn s uTau4)) (p7Sub hn s uTau4) (by simp)
        h (by rw [heq, Finset.erase_insert hiS])
    have heq_es : cycleSmallestBridge n ord₀ (p7Sub hn s uEs) (hS ▸ h) = i :=
      (cycleSmallestBridge_congr ord₀ hS.symm _ h).trans heq
    rw [p7_sb_es_lt32 hn s ord₀ h21 h34 h32] at heq_es
    exact hiS (heq_es ▸ (p7Edge_fin_mem_p7Sub_iff hn s uTau4 3).mpr (by decide))

private lemma p7_bm_mem {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) (k : Type u) [Field k]
    (ord₀ : LinearOrder (Fin n)) (ord : LinearOrder (minimalMonomialGenFinset
      (cycleEdgeIdealLift n k))) (hord : ∀ a b, @LE.le _ ord₀.toLE a b ↔
      @LE.le _ ord.toLE (cycleGenEquivLift n k (by omega) a) (cycleGenEquivLift n k (by omega) b))
    {Utau U4 : Finset (Fin 6)} (b_tau : Fin 6)
    (hsb_tau : ∀ h, cycleSmallestBridge n ord₀ (p7Sub hn s Utau) h = p7Edge s b_tau.1)
    (hbr_tau : (cycleBridges n (p7Sub hn s Utau)).Nonempty)
    (her : Utau.erase b_tau = U4)
    (hU4 : U4 ∈ ({uC13, uC24} : Finset (Finset (Fin 6))))
    (hwin : ∀ (U' : Finset (Fin 6)) (h' : (cycleBridges n (p7Sub hn s U')).Nonempty),
      U' ∈ p7FiberU → (p7Sub hn s U').erase (cycleSmallestBridge n ord₀ (p7Sub hn s U') h') =
        p7Sub hn s U4 →
      @LE.le _ ord₀.toLE (p7Edge s b_tau.1) (cycleSmallestBridge n ord₀ (p7Sub hn s U') h')) :
    let e := cycleGenEquivLift n k (by omega)
    ((p7Sub hn s Utau).map e.toEmbedding, (p7Sub hn s U4).map e.toEmbedding) ∈
      barileMacchiaMatching (cycleEdgeIdealLift n k) ord := by
  rw [mem_barileMacchiaMatching_cycleLift_iff (by omega) k ord₀ ord hord]
  refine ⟨hbr_tau, by rw [hsb_tau, p7Sub_erase, her], fun S' h' hS'T ↦ ?_⟩
  have hcov : cycleCover n S' = p7Cov s := by
    rw [← cycleCover_erase_of_mem_cycleBridges (by omega)
      (cycleSmallestBridge_mem_cycleBridges n ord₀ h'), hS'T, cycleCover_p7Sub_eq_iff]
    rcases Finset.mem_insert.mp hU4 with rfl | hmem
    · decide
    · rw [Finset.mem_singleton.mp hmem]; decide
  obtain ⟨U', hU', rfl⟩ := (cycleCover_eq_p7Cov_iff hn s S').mp hcov
  rw [hsb_tau]
  exact hwin U' h' hU' hS'T

private lemma p7_walkSum_pruning {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n) (k : Type u)
    [Field k] (ord : LinearOrder (minimalMonomialGenFinset (cycleEdgeIdealLift n k)))
    {η : TaylorCell (cycleEdgeIdealLift n k)} (hsub : η ⊆ (p7Sub hn s uEs).map
      (cycleGenEquivLift n k (by omega)).toEmbedding) (hcard : η.card = 4)
    (hne : morseWalkSum ord (isHomogeneousAcyclicMatching_barileMacchiaMatching
      (cycleEdgeIdealLift n k) ord).2.1 η ((p7Sub hn s uC23).map
      (cycleGenEquivLift n k (by omega)).toEmbedding) ≠ 0) :
    let e := cycleGenEquivLift n k (by omega)
    η = (p7Sub hn s uC13).map e.toEmbedding ∨
      η = (p7Sub hn s uC23).map e.toEmbedding ∨
      η = (p7Sub hn s uC24).map e.toEmbedding := by
  let e := cycleGenEquivLift n k (by omega)
  let hA := isHomogeneousAcyclicMatching_barileMacchiaMatching (cycleEdgeIdealLift n k) ord
  have hle1 := cellLcmExp_le_of_morseWalkSum_ne_zero ord hA.isHomogeneousTaylorMatching hA.2.1 hne
  have hle2 : cellLcmExp η ≤ cellLcmExp ((p7Sub hn s uEs).map e.toEmbedding) :=
    cellLcmExp_mono hsub
  have heq_cov : cellLcmExp ((p7Sub hn s uC23).map e.toEmbedding) =
      cellLcmExp ((p7Sub hn s uEs).map e.toEmbedding) := by
    rw [← cellLcm_eq_cellLcm_iff, cellLcm_map_cycleGenEquivLift_eq_iff]
    exact ((cycleCover_p7Sub_eq_iff hn s _).mpr (by decide)).trans
      ((cycleCover_p7Sub_eq_iff hn s _).mpr (by decide)).symm
  have hlcm : cellLcm η = cellLcm ((p7Sub hn s uEs).map e.toEmbedding) :=
    cellLcm_eq_cellLcm_iff.mpr (le_antisymm hle2 (heq_cov ▸ hle1))
  let S := η.map e.symm.toEmbedding
  have hS : S.map e.toEmbedding = η := by ext m; simp [S]
  have hcov : cycleCover n S = p7Cov s := by
    rw [← hS, cellLcm_map_cycleGenEquivLift_eq_iff] at hlcm
    exact hlcm.trans ((cycleCover_p7Sub_eq_iff hn s _).mpr (by decide))
  obtain ⟨U, hU, hSU⟩ := (cycleCover_eq_p7Cov_iff hn s S).mp hcov
  have hUcard : U.card = 4 := by
    have h4 : (S.map e.toEmbedding).card = 4 := hS ▸ hcard
    rw [Finset.card_map, hSU, p7Sub, Finset.card_map] at h4
    exact h4
  rcases p7_fiber_card4 hU hUcard with rfl | rfl | rfl
  · exact Or.inl (by rw [← hS, hSU])
  · exact Or.inr (Or.inl (by rw [← hS, hSU]))
  · exact Or.inr (Or.inr (by rw [← hS, hSU]))

private lemma p7_gradCoeff_isUnit_of_exists {n : ℕ} [NeZero n] (hn : 9 ≤ n) (s : Fin n)
    (k : Type u) [Field k] (ord₀ : LinearOrder (Fin n))
    (ord : LinearOrder (minimalMonomialGenFinset (cycleEdgeIdealLift n k)))
    (h21 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 1))
    (h34 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 4))
    (hord : ∀ a b, @LE.le _ ord₀.toLE a b ↔
      @LE.le _ ord.toLE (cycleGenEquivLift n k (by omega) a)
        (cycleGenEquivLift n k (by omega) b)) :
    ∃ U5 ∈ ({uTau1, uTau2, uTau3, uTau4} : Finset (Finset (Fin 6))),
      IsCycleCritical n ord₀ (p7Sub hn s U5) ∧
      IsUnit (morseGradCoeff ord (isHomogeneousAcyclicMatching_barileMacchiaMatching
        (cycleEdgeIdealLift n k) ord).2.1
        ((p7Sub hn s U5).map (cycleGenEquivLift n k (by omega)).toEmbedding)
        ((p7Sub hn s uC23).map (cycleGenEquivLift n k (by omega)).toEmbedding)) := by
  classical
  let J := cycleEdgeIdealLift n k; let e := cycleGenEquivLift n k (by omega)
  let A := barileMacchiaMatching J ord
  let hA := isHomogeneousAcyclicMatching_barileMacchiaMatching J ord
  let c : Finset (Fin 6) → TaylorCell J := fun U ↦ (p7Sub hn s U).map e.toEmbedding
  have hcell_inj : Function.Injective c := fun _ _ h ↦
    p7Sub_inj hn s (Finset.map_injective e.toEmbedding h)
  have hcell_sub : ∀ U₁ U₂, U₁ ⊆ U₂ → c U₁ ⊆ c U₂ := fun _ _ h ↦
    Finset.map_subset_map.mpr (Finset.map_subset_map.mpr h)
  have hcell_not_sub : ∀ U₁ U₂, ¬ U₁ ⊆ U₂ → ¬ c U₁ ⊆ c U₂ := fun _ _ hns hs ↦
    hns (Finset.map_subset_map.mp (Finset.map_subset_map.mp hs))
  have hcell_card : ∀ U : Finset (Fin 6), (c U).card = U.card := fun U ↦ by
    simp [c, p7Sub]
  have hc23_crit : IsCriticalCell A (c uC23) :=
    (isCriticalCell_barileMacchia_map_cycleGenEquivLift (by omega) k ord₀ ord hord _).mpr
      (p7_c23_isCycleCritical hn s ord₀ h21 h34)
  have hws23 : morseWalkSum ord hA.2.1 (c uC23) (c uC23) = 1 := by
    rw [morseWalkSum_of_isCriticalCell ord hA.1 hA.2.1 hc23_crit hc23_crit rfl]
    simp only [ite_true]
  have hws_zero_other : ∀ {U5 : Finset (Fin 6)} {σ' : TaylorCell J},
      U5 ⊆ uEs → σ' ∈ (c U5).powersetCard 4 → σ' ≠ c uC13 → σ' ≠ c uC23 → σ' ≠ c uC24 →
      morseWalkSum ord hA.2.1 σ' (c uC23) = 0 := by
    intro U5 σ' h5 hmem h1 h2 h3; by_contra hne
    rw [Finset.mem_powersetCard] at hmem
    rcases p7_walkSum_pruning hn s k ord (hmem.1.trans (hcell_sub _ _ h5)) hmem.2 hne with
      heq | heq | heq
    · exact h1 heq
    · exact h2 heq
    · exact h3 heq
  have p7_tau_card_match : ∀ {Utau U4 : Finset (Fin 6)} (b_tau : Fin 6)
      (hsb : ∀ h, cycleSmallestBridge n ord₀ (p7Sub hn s Utau) h = p7Edge s b_tau.1)
      (hbr : (cycleBridges n (p7Sub hn s Utau)).Nonempty)
      (her : Utau.erase b_tau = U4) (hU4 : U4 ∈ ({uC13, uC24} : Finset (Finset (Fin 6))))
      (hwin : ∀ U' h', U' ∈ p7FiberU →
        (p7Sub hn s U').erase (cycleSmallestBridge n ord₀ (p7Sub hn s U') h') = p7Sub hn s U4 →
        @LE.le _ ord₀.toLE (p7Edge s b_tau.1)
          (cycleSmallestBridge n ord₀ (p7Sub hn s U') h')),
      (c Utau, c U4) ∈ A := fun {Utau U4} b_tau hsb hbr her hU4 hwin ↦
    p7_bm_mem hn s k ord₀ ord hord b_tau hsb hbr her hU4 hwin
  rcases @lt_or_gt_of_ne _ ord₀ (p7Edge s 2) (p7Edge s 3) (fun heq ↦
      absurd ((p7Edge_inj_lt hn s (by decide) (by decide)).mp heq) (by decide)) with h23 | h32
  · have h13ne : p7Edge s 1 ≠ p7Edge s 3 := fun heq ↦
      absurd ((p7Edge_inj_lt hn s (by decide) (by decide)).mp heq) (by decide)
    rcases @lt_or_gt_of_ne _ ord₀ (p7Edge s 1) (p7Edge s 3) h13ne with h13 | h31
    · -- Case A2: x2 < x3, x1 < x3 => tau1 critical, (tau3, c24) in A
      have hbr3 : (cycleBridges n (p7Sub hn s uTau3)).Nonempty := by
        rw [cycleBridges_p7Sub, uBridges_values.2.2.2.1]; simp [p7Sub]
      have hm3 : (c uTau3, c uC24) ∈ A := p7_tau_card_match 1 (p7_sb_tau3 hn s ord₀) hbr3
        u_erases.2.2.2.2.1 (by simp) fun U' h' hU' her ↦ by
        have hc5 : U'.card = 5 := by
          have h1 := Finset.card_erase_add_one (cycleSmallestBridge_mem n ord₀ h')
          rw [her, p7Sub, Finset.card_map, show uC24.card = 4 by decide] at h1
          rw [p7Sub, Finset.card_map] at h1; omega
        rcases p7_fiber_card5 hU' hc5 with rfl | rfl | rfl | rfl
        · rw [p7_sb_tau1 hn s ord₀ h34]; exact @le_of_lt _ ord₀.toPreorder _ _ h13
        · rw [p7_sb_tau2 hn s ord₀, p7Sub_erase_tau2] at her
          exact absurd (p7Sub_inj hn s her) (by decide)
        · rw [p7_sb_tau3 hn s ord₀]; exact @le_refl _ ord₀.toPreorder _
        · rw [p7_sb_tau4 hn s ord₀ h21, p7Sub_erase_tau4] at her
          exact absurd (p7Sub_inj hn s her) (by decide)
      have hws24 : morseWalkSum ord hA.2.1 (c uC24) (c uC23) = 0 := by
        rw [morseWalkSum_zigzag ord hA.1 hA.2.1 hm3 hc23_crit
          (by rw [hcell_card, hcell_card]; decide)]
        refine Finset.sum_eq_zero fun η hη ↦ ?_
        rw [Finset.mem_erase, Finset.mem_powersetCard, hcell_card] at hη
        rcases eq_or_ne (morseWalkSum ord hA.2.1 η (c uC23)) 0 with hz | hne
        · rw [hz, mul_zero]
        · exfalso
          rcases p7_walkSum_pruning hn s k ord
            (hη.2.1.trans (hcell_sub _ _ (by decide : uTau3 ⊆ uEs))) hη.2.2 hne with
            heq | heq | heq
          · have hs := hη.2.1; rw [heq] at hs; exact hcell_not_sub uC13 uTau3 (by decide) hs
          · have hs := hη.2.1; rw [heq] at hs; exact hcell_not_sub uC23 uTau3 (by decide) hs
          · exact hη.1 heq
      refine ⟨uTau1, by simp, p7_tau1_crit hn s ord₀ h34 h13 h23 h21, ?_⟩
      rw [morseGradCoeff_def, hcell_card, show uTau1.card - 1 = 4 by decide]
      rw [Finset.sum_eq_single (c uC23)]
      · rw [hws23, mul_one]
        exact isUnit_cellIncidence ord (hcell_sub uC23 uTau1 (by decide))
          (by rw [hcell_card, hcell_card]; decide)
      · intro σ' hσ' hne
        by_cases h13' : σ' = c uC13
        · subst h13'; exact absurd (Finset.mem_powersetCard.mp hσ').1
            (hcell_not_sub uC13 uTau1 (by decide))
        · by_cases h24' : σ' = c uC24
          · subst h24'; rw [hws24, mul_zero]
          · rw [hws_zero_other (by decide) hσ' h13' hne h24', mul_zero]
      · intro hnot; exact absurd (Finset.mem_powersetCard.mpr ⟨hcell_sub uC23 uTau1 (by decide),
          by rw [hcell_card]; decide⟩) hnot
    · -- Case A1: x2 < x3, x3 < x1 => tau3 critical, (tau1, c24) in A
      have hbr1 : (cycleBridges n (p7Sub hn s uTau1)).Nonempty := by
        rw [cycleBridges_p7Sub, uBridges_values.2.1]; simp [p7Sub]
      have hm1 : (c uTau1, c uC24) ∈ A := p7_tau_card_match 3 (p7_sb_tau1 hn s ord₀ h34) hbr1
        u_erases.2.2.1 (by simp) fun U' h' hU' her ↦ by
        have hc5 : U'.card = 5 := by
          have h1 := Finset.card_erase_add_one (cycleSmallestBridge_mem n ord₀ h')
          rw [her, p7Sub, Finset.card_map, show uC24.card = 4 by decide] at h1
          rw [p7Sub, Finset.card_map] at h1; omega
        rcases p7_fiber_card5 hU' hc5 with rfl | rfl | rfl | rfl
        · rw [p7_sb_tau1 hn s ord₀ h34]; exact @le_refl _ ord₀.toPreorder _
        · rw [p7_sb_tau2 hn s ord₀, p7Sub_erase_tau2] at her
          exact absurd (p7Sub_inj hn s her) (by decide)
        · rw [p7_sb_tau3 hn s ord₀]; exact @le_of_lt _ ord₀.toPreorder _ _ h31
        · rw [p7_sb_tau4 hn s ord₀ h21, p7Sub_erase_tau4] at her
          exact absurd (p7Sub_inj hn s her) (by decide)
      have hws24 : IsUnit (morseWalkSum ord hA.2.1 (c uC24) (c uC23)) := by
        rw [morseWalkSum_zigzag ord hA.1 hA.2.1 hm1 hc23_crit
          (by rw [hcell_card, hcell_card]; decide)]
        rw [Finset.sum_eq_single (c uC23)]
        · rw [hws23, mul_one]
          exact (isUnit_cellIncidence ord (hcell_sub uC24 uTau1 (by decide))
            (by rw [hcell_card, hcell_card]; decide)).neg.mul
            (isUnit_cellIncidence ord (hcell_sub uC23 uTau1 (by decide))
              (by rw [hcell_card, hcell_card]; decide))
        · intro η hη hne
          rw [Finset.mem_erase, Finset.mem_powersetCard, hcell_card] at hη
          by_cases h13' : η = c uC13
          · subst h13'; exact absurd hη.2.1 (hcell_not_sub uC13 uTau1 (by decide))
          · rw [hws_zero_other (U5 := uTau1) (by decide)
              (Finset.mem_powersetCard.mpr ⟨hη.2.1, by rw [hη.2.2]; decide⟩) h13' hne hη.1,
              mul_zero]
        · intro hnot; refine absurd (Finset.mem_erase.mpr ⟨fun h ↦
            absurd (hcell_inj h) (by decide), Finset.mem_powersetCard.mpr
            ⟨hcell_sub uC23 uTau1 (by decide), by rw [hcell_card, hcell_card]; decide⟩⟩) hnot
      refine ⟨uTau3, by simp, p7_tau3_crit hn s ord₀ h34 h31 h23 h21, ?_⟩
      rw [morseGradCoeff_def, hcell_card, show uTau3.card - 1 = 4 by decide]
      rw [Finset.sum_eq_single (c uC24)]
      · exact (isUnit_cellIncidence ord (hcell_sub uC24 uTau3 (by decide))
          (by rw [hcell_card, hcell_card]; decide)).mul hws24
      · intro σ' hσ' hne
        by_cases h13' : σ' = c uC13
        · subst h13'; exact absurd (Finset.mem_powersetCard.mp hσ').1
            (hcell_not_sub uC13 uTau3 (by decide))
        · by_cases h23' : σ' = c uC23
          · subst h23'; exact absurd (Finset.mem_powersetCard.mp hσ').1
              (hcell_not_sub uC23 uTau3 (by decide))
          · rw [hws_zero_other (by decide) hσ' h13' h23' hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_powersetCard.mpr ⟨hcell_sub uC24 uTau3 (by decide),
          by rw [hcell_card]; decide⟩) hnot
  · have h24ne : p7Edge s 2 ≠ p7Edge s 4 := fun heq ↦
      absurd ((p7Edge_inj_lt hn s (by decide) (by decide)).mp heq) (by decide)
    rcases @lt_or_gt_of_ne _ ord₀ (p7Edge s 2) (p7Edge s 4) h24ne with h24 | h42
    · -- Case B1: x3 < x2, x2 < x4 => tau2 critical, (tau4, c13) in A
      have hbr4 : (cycleBridges n (p7Sub hn s uTau4)).Nonempty := by
        rw [cycleBridges_p7Sub, uBridges_values.2.2.2.2.1]; simp [p7Sub]
      have hm4 : (c uTau4, c uC13) ∈ A := p7_tau_card_match 2 (p7_sb_tau4 hn s ord₀ h21) hbr4
        u_erases.2.2.2.2.2 (by simp) fun U' h' hU' her ↦ by
        have hc5 : U'.card = 5 := by
          have h1 := Finset.card_erase_add_one (cycleSmallestBridge_mem n ord₀ h')
          rw [her, p7Sub, Finset.card_map, show uC13.card = 4 by decide] at h1
          rw [p7Sub, Finset.card_map] at h1; omega
        rcases p7_fiber_card5 hU' hc5 with rfl | rfl | rfl | rfl
        · rw [p7_sb_tau1 hn s ord₀ h34, p7Sub_erase_tau1] at her
          exact absurd (p7Sub_inj hn s her) (by decide)
        · rw [p7_sb_tau2 hn s ord₀]; exact @le_of_lt _ ord₀.toPreorder _ _ h24
        · rw [p7_sb_tau3 hn s ord₀, p7Sub_erase_tau3] at her
          exact absurd (p7Sub_inj hn s her) (by decide)
        · rw [p7_sb_tau4 hn s ord₀ h21]; exact @le_refl _ ord₀.toPreorder _
      have hws13 : IsUnit (morseWalkSum ord hA.2.1 (c uC13) (c uC23)) := by
        rw [morseWalkSum_zigzag ord hA.1 hA.2.1 hm4 hc23_crit
          (by rw [hcell_card, hcell_card]; decide)]
        rw [Finset.sum_eq_single (c uC23)]
        · rw [hws23, mul_one]
          exact (isUnit_cellIncidence ord (hcell_sub uC13 uTau4 (by decide))
            (by rw [hcell_card, hcell_card]; decide)).neg.mul
            (isUnit_cellIncidence ord (hcell_sub uC23 uTau4 (by decide))
              (by rw [hcell_card, hcell_card]; decide))
        · intro η hη hne
          rw [Finset.mem_erase, Finset.mem_powersetCard, hcell_card] at hη
          by_cases h24' : η = c uC24
          · subst h24'; exact absurd hη.2.1 (hcell_not_sub uC24 uTau4 (by decide))
          · rw [hws_zero_other (U5 := uTau4) (by decide)
              (Finset.mem_powersetCard.mpr ⟨hη.2.1, by rw [hη.2.2]; decide⟩) hη.1 hne h24',
              mul_zero]
        · intro hnot; refine absurd (Finset.mem_erase.mpr ⟨fun h ↦
            absurd (hcell_inj h) (by decide), Finset.mem_powersetCard.mpr
            ⟨hcell_sub uC23 uTau4 (by decide), by rw [hcell_card, hcell_card]; decide⟩⟩) hnot
      refine ⟨uTau2, by simp, p7_tau2_crit hn s ord₀ h21 h34 h24 h32, ?_⟩
      rw [morseGradCoeff_def, hcell_card, show uTau2.card - 1 = 4 by decide]
      rw [Finset.sum_eq_single (c uC13)]
      · exact (isUnit_cellIncidence ord (hcell_sub uC13 uTau2 (by decide))
          (by rw [hcell_card, hcell_card]; decide)).mul hws13
      · intro σ' hσ' hne
        by_cases h23' : σ' = c uC23
        · subst h23'; exact absurd (Finset.mem_powersetCard.mp hσ').1
            (hcell_not_sub uC23 uTau2 (by decide))
        · by_cases h24' : σ' = c uC24
          · subst h24'; exact absurd (Finset.mem_powersetCard.mp hσ').1
              (hcell_not_sub uC24 uTau2 (by decide))
          · rw [hws_zero_other (by decide) hσ' hne h23' h24', mul_zero]
      · intro hnot; exact absurd (Finset.mem_powersetCard.mpr ⟨hcell_sub uC13 uTau2 (by decide),
          by rw [hcell_card]; decide⟩) hnot
    · -- Case B2: x3 < x2, x4 < x2 => tau4 critical, (tau2, c13) in A
      have hbr2 : (cycleBridges n (p7Sub hn s uTau2)).Nonempty := by
        rw [cycleBridges_p7Sub, uBridges_values.2.2.1]; simp [p7Sub]
      have hm2 : (c uTau2, c uC13) ∈ A := p7_tau_card_match 4 (p7_sb_tau2 hn s ord₀) hbr2
        u_erases.2.2.2.1 (by simp) fun U' h' hU' her ↦ by
        have hc5 : U'.card = 5 := by
          have h1 := Finset.card_erase_add_one (cycleSmallestBridge_mem n ord₀ h')
          rw [her, p7Sub, Finset.card_map, show uC13.card = 4 by decide] at h1
          rw [p7Sub, Finset.card_map] at h1; omega
        rcases p7_fiber_card5 hU' hc5 with rfl | rfl | rfl | rfl
        · rw [p7_sb_tau1 hn s ord₀ h34, p7Sub_erase_tau1] at her
          exact absurd (p7Sub_inj hn s her) (by decide)
        · rw [p7_sb_tau2 hn s ord₀]; exact @le_refl _ ord₀.toPreorder _
        · rw [p7_sb_tau3 hn s ord₀, p7Sub_erase_tau3] at her
          exact absurd (p7Sub_inj hn s her) (by decide)
        · rw [p7_sb_tau4 hn s ord₀ h21]; exact @le_of_lt _ ord₀.toPreorder _ _ h42
      have hws13 : morseWalkSum ord hA.2.1 (c uC13) (c uC23) = 0 := by
        rw [morseWalkSum_zigzag ord hA.1 hA.2.1 hm2 hc23_crit
          (by rw [hcell_card, hcell_card]; decide)]
        refine Finset.sum_eq_zero fun η hη ↦ ?_
        rw [Finset.mem_erase, Finset.mem_powersetCard, hcell_card] at hη
        rcases eq_or_ne (morseWalkSum ord hA.2.1 η (c uC23)) 0 with hz | hne
        · rw [hz, mul_zero]
        · exfalso
          rcases p7_walkSum_pruning hn s k ord
            (hη.2.1.trans (hcell_sub _ _ (by decide : uTau2 ⊆ uEs))) hη.2.2 hne with
            heq | heq | heq
          · exact hη.1 heq
          · have hs := hη.2.1; rw [heq] at hs; exact hcell_not_sub uC23 uTau2 (by decide) hs
          · have hs := hη.2.1; rw [heq] at hs; exact hcell_not_sub uC24 uTau2 (by decide) hs
      refine ⟨uTau4, by simp, p7_tau4_crit hn s ord₀ h21 h34 h42 h32, ?_⟩
      rw [morseGradCoeff_def, hcell_card, show uTau4.card - 1 = 4 by decide]
      rw [Finset.sum_eq_single (c uC23)]
      · rw [hws23, mul_one]
        exact isUnit_cellIncidence ord (hcell_sub uC23 uTau4 (by decide))
          (by rw [hcell_card, hcell_card]; decide)
      · intro σ' hσ' hne
        by_cases h13' : σ' = c uC13
        · subst h13'; rw [hws13, mul_zero]
        · by_cases h24' : σ' = c uC24
          · subst h24'; exact absurd (Finset.mem_powersetCard.mp hσ').1
              (hcell_not_sub uC24 uTau4 (by decide))
          · rw [hws_zero_other (by decide) hσ' h13' hne h24', mul_zero]
      · intro hnot; exact absurd (Finset.mem_powersetCard.mpr ⟨hcell_sub uC23 uTau4 (by decide),
          by rw [hcell_card]; decide⟩) hnot

private theorem cycleLift_odd_nine_le_strict_drop {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 9 ≤ n)
    (k : Type u) [Field k] (ord : LinearOrder (minimalMonomialGenFinset (cycleEdgeIdealLift n k))) :
    let J := cycleEdgeIdealLift n k; let A := barileMacchiaMatching J ord
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule J) 4 < morseRank J A 4 ∧
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule J) 5 < morseRank J A 5 := by
  let J := cycleEdgeIdealLift n k; let e := cycleGenEquivLift n k (by omega)
  let ord₀ : LinearOrder (Fin n) := @linearOrderOfEquiv _ _ ord e.symm
  have hord : ∀ a b : Fin n, @LE.le _ ord₀.toLE a b ↔ @LE.le _ ord.toLE (e a) (e b) :=
    fun a b ↦ @linearOrderOfEquiv_le_iff _ _ ord e.symm a b
  obtain ⟨s, hs21, hs34⟩ := exists_odd_cycle_pattern_ord hodd (by omega) ord₀
  have h21 : @LT.lt _ ord₀.toLT (p7Edge s 2) (p7Edge s 1) := by
    have h2 : Fin.ofNat n 2 = (2 : Fin n) := Fin.ext (by simp)
    have h1 : Fin.ofNat n 1 = (1 : Fin n) := Fin.ext (by simp)
    simpa only [p7Edge, h2, h1] using hs21
  have h34 : @LT.lt _ ord₀.toLT (p7Edge s 3) (p7Edge s 4) := by
    have h3 : Fin.ofNat n 3 = (3 : Fin n) := Fin.ext (by simp)
    have h4 : Fin.ofNat n 4 = (4 : Fin n) := Fin.ext (by simp)
    simpa only [p7Edge, h3, h4] using hs34
  obtain ⟨U5, hU5, hU5_crit, hunit⟩ := p7_gradCoeff_isUnit_of_exists hn s k ord₀ ord h21 h34 hord
  let hA := isHomogeneousAcyclicMatching_barileMacchiaMatching J ord
  have h5_crit : IsCriticalCell (barileMacchiaMatching J ord) ((p7Sub hn s U5).map e.toEmbedding) :=
    (isCriticalCell_barileMacchia_map_cycleGenEquivLift (by omega) k ord₀ ord hord _).mpr hU5_crit
  have h4_crit : IsCriticalCell (barileMacchiaMatching J ord)
      ((p7Sub hn s uC23).map e.toEmbedding) :=
    (isCriticalCell_barileMacchia_map_cycleGenEquivLift (by omega) k ord₀ ord hord _).mpr
      (p7_c23_isCycleCritical hn s ord₀ h21 h34)
  have h5_card : ((p7Sub hn s U5).map e.toEmbedding).card = 5 := by
    rw [Finset.card_map, p7Sub, Finset.card_map]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU5
    rcases hU5 with rfl | rfl | rfl | rfl <;> decide
  have h4_card : ((p7Sub hn s uC23).map e.toEmbedding).card = 4 := by
    rw [Finset.card_map, p7Sub, Finset.card_map]; decide
  let σ : MorseBasisIdx J (barileMacchiaMatching J ord) 5 := ⟨_, h5_card, h5_crit⟩
  let τ : MorseBasisIdx J (barileMacchiaMatching J ord) 4 := ⟨_, h4_card, h4_crit⟩
  have hlcm : cellLcm σ.1 = cellLcm τ.1 := by
    rw [cellLcm_map_cycleGenEquivLift_eq_iff,
      (cycleCover_p7Sub_eq_iff hn s uC23).mpr (by decide), (cycleCover_p7Sub_eq_iff hn s U5).mpr]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hU5
    rcases hU5 with rfl | rfl | rfl | rfl <;> decide
  have hnz : (morseGradCoeff ord hA.2.1 σ.1 τ.1 : k) ≠ 0 :=
    (hunit.map (Int.castRingHom k)).ne_zero
  exact mvPolyTotalBetti_quotient_lt_morseRank
    (isMonomialIdeal_cycleEdgeIdealLift n k) ord hA σ τ hlcm hnz

/-- **Non-bridge-minimality for all odd cycles `n ≥ 9`** (`k : Type u`): over every field
`k : Type u`, no total order yields a minimal Barile--Macchia resolution of
`cycleEdgeIdealLift n k`. -/
theorem not_isCycleBridgeMinimal_of_odd_of_nine_le {n : ℕ} (hodd : Odd n) (hn : 9 ≤ n)
    (k : Type u) [Field k] : ¬ IsCycleBridgeMinimal n k := by
  let _ : NeZero n := ⟨by omega⟩
  rw [isCycleBridgeMinimal_iff, isBridgeMinimal_iff]; rintro ⟨ord, hmin⟩
  have hlt := (cycleLift_odd_nine_le_strict_drop hodd hn k ord).1
  rw [barileMacchiaGradedResolution_def] at hmin
  have heq := mvPolyTotalBetti_quotient_eq_morseRank_sameUniv
    (isMonomialIdeal_cycleEdgeIdealLift n k) ord
    (isHomogeneousAcyclicMatching_barileMacchiaMatching _ ord) hmin 4
  omega

/-- Over every field `k : Type`, `edgeIdeal k (cycleGraph n)` is NOT bridge-minimal for any odd
`n ≥ 9`. -/
theorem not_isBridgeMinimal_cycleGraph_of_odd_of_nine_le (k : Type) [Field k] {n : ℕ}
    (hodd : Odd n) (hn : 9 ≤ n) :
    ¬ IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph n)) :=
  fun h ↦ not_isCycleBridgeMinimal_of_odd_of_nine_le hodd hn k
    ((isCycleBridgeMinimal_iff_isBridgeMinimal n k).mpr h)

/-- `cycleGraph 9` is NOT bridge-minimal (`IsCycleBridgeMinimal 9 k`) over every field `k : Type u`.
-/
theorem not_isCycleBridgeMinimal_nine (k : Type u) [Field k] : ¬ IsCycleBridgeMinimal 9 k :=
  not_isCycleBridgeMinimal_of_odd_of_nine_le (by decide) (by decide) k

/-- `edgeIdeal k (cycleGraph 9)` is NOT bridge-minimal over every field `k : Type`. -/
theorem not_isBridgeMinimal_cycleGraph_nine (k : Type) [Field k] :
    ¬ IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 9)) :=
  not_isBridgeMinimal_cycleGraph_of_odd_of_nine_le k (by decide) (by decide)

/-- Strict Betti drop for every Barile--Macchia resolution of `C_9` (`main.tex:446-455`): over any
field `k : Type u`, every ordering gives `27 < morseRank _ _ 4` and `9 < morseRank _ _ 5`. -/
theorem cycleGraph_nine_lift_betti_strict_drop (k : Type u) [Field k]
    (ord : LinearOrder (minimalMonomialGenFinset (cycleEdgeIdealLift 9 k))) :
    27 < morseRank (cycleEdgeIdealLift 9 k)
        (barileMacchiaMatching (cycleEdgeIdealLift 9 k) ord) 4 ∧
      9 < morseRank (cycleEdgeIdealLift 9 k)
        (barileMacchiaMatching (cycleEdgeIdealLift 9 k) ord) 5 := by
  have hdrop := cycleLift_odd_nine_le_strict_drop (by decide : Odd 9) (by decide : 9 ≤ 9) k ord
  have hb := totalBetti_cycleGraph_nine k
  have hbetti : ∀ i, TauCeti.mvPolyTotalBetti
      (TauCeti.mvPolyQuotientModule (cycleEdgeIdealLift 9 k)) i =
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule ((cycleGraph 9).edgeIdeal k)) i :=
    fun i ↦ TauCeti.mvPolyTotalBetti_quotient_renameEquiv (Equiv.ulift.{u} (α := Fin 9)).symm
      ((cycleGraph 9).edgeIdeal k) i
  dsimp only at hdrop
  rw [hbetti 4, hbetti 5, hb.2.2.2.2.1, hb.2.2.2.2.2.1] at hdrop
  exact hdrop

/-- Over every field `k : Type`, every Barile--Macchia resolution of `(cycleGraph 9).edgeIdeal k`
has strictly larger Morse ranks (`27 < morseRank _ _ 4` and `9 < morseRank _ _ 5`), hence its
`bMRanks` list can never equal `[1, 9, 27, 39, 27, 9, 2, 0, 0, 0]`. -/
theorem cycleGraph_nine_betti_strict_drop (k : Type) [Field k]
    (ord : LinearOrder (minimalMonomialGenFinset ((cycleGraph 9).edgeIdeal k))) :
    27 < morseRank ((cycleGraph 9).edgeIdeal k)
        (barileMacchiaMatching ((cycleGraph 9).edgeIdeal k) ord) 4 ∧
      9 < morseRank ((cycleGraph 9).edgeIdeal k)
        (barileMacchiaMatching ((cycleGraph 9).edgeIdeal k) ord) 5 := by
  let e := (Equiv.ulift.{0} (α := Fin 9)).symm
  let hI := isMonomialIdeal_edgeIdeal k (cycleGraph 9)
  let ord' := @linearOrderOfEquiv _ _ ord (renameGenEquiv e hI)
  have h1 := cycleGraph_nine_lift_betti_strict_drop k ord'
  rwa [morseRank_barileMacchiaMatching_map_renameGenEquiv e hI ord 4,
    morseRank_barileMacchiaMatching_map_renameGenEquiv e hI ord 5] at h1

/-- **Complete Table 1 classification (`3 ≤ n ≤ 10`, `main.tex:409-423`)**: over every field
`k : Type`, Column 2 (bridge-friendliness) holds iff `n ∈ {3, 5, 6}` and Column 3
(bridge-minimality) holds iff `n ∈ {3, 4, 5, 6, 7, 8, 10}`. -/
theorem table1_cycleGraph_classification (k : Type) [Field k] :
    (IsBridgeFriendly ((cycleGraph 3).edgeIdeal k) ∧
      ¬ IsBridgeFriendly ((cycleGraph 4).edgeIdeal k) ∧
      IsBridgeFriendly ((cycleGraph 5).edgeIdeal k) ∧
      IsBridgeFriendly ((cycleGraph 6).edgeIdeal k) ∧
      ¬ IsBridgeFriendly ((cycleGraph 7).edgeIdeal k) ∧
      ¬ IsBridgeFriendly ((cycleGraph 8).edgeIdeal k) ∧
      ¬ IsBridgeFriendly ((cycleGraph 9).edgeIdeal k) ∧
      ¬ IsBridgeFriendly ((cycleGraph 10).edgeIdeal k)) ∧
    (IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 3)) ∧
      IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 4)) ∧
      IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 5)) ∧
      IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 6)) ∧
      IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 7)) ∧
      IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 8)) ∧
      ¬ IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 9)) ∧
      IsBridgeMinimal (isMonomialIdeal_edgeIdeal k (cycleGraph 10))) :=
  ⟨cycleGraph_bridgeFriendly_classification k,
   isBridgeMinimal_cycleGraph_three k,
   isBridgeMinimal_cycleGraph_four k,
   isBridgeMinimal_cycleGraph_five k,
   isBridgeMinimal_cycleGraph_six k,
   isBridgeMinimal_cycleGraph_seven k,
   isBridgeMinimal_cycleGraph_eight k,
   not_isBridgeMinimal_cycleGraph_nine k,
   isBridgeMinimal_cycleGraph_ten k⟩

/-- Universe-polymorphic Table 1 classification over every field `k : Type u`. -/
theorem table1_cycleGraph_classification_univ (k : Type u) [Field k] :
    (IsBridgeFriendly ((cycleGraph 3).edgeIdeal k) ∧
      ¬ IsBridgeFriendly ((cycleGraph 4).edgeIdeal k) ∧
      IsBridgeFriendly ((cycleGraph 5).edgeIdeal k) ∧
      IsBridgeFriendly ((cycleGraph 6).edgeIdeal k) ∧
      ¬ IsBridgeFriendly ((cycleGraph 7).edgeIdeal k) ∧
      ¬ IsBridgeFriendly ((cycleGraph 8).edgeIdeal k) ∧
      ¬ IsBridgeFriendly ((cycleGraph 9).edgeIdeal k) ∧
      ¬ IsBridgeFriendly ((cycleGraph 10).edgeIdeal k)) ∧
    (IsCycleBridgeMinimal 3 k ∧ IsCycleBridgeMinimal 4 k ∧ IsCycleBridgeMinimal 5 k ∧
      IsCycleBridgeMinimal 6 k ∧ IsCycleBridgeMinimal 7 k ∧ IsCycleBridgeMinimal 8 k ∧
      ¬ IsCycleBridgeMinimal 9 k ∧ IsCycleBridgeMinimal 10 k) :=
  ⟨cycleGraph_bridgeFriendly_classification k,
   isCycleBridgeMinimal_three k,
   isCycleBridgeMinimal_four k,
   isCycleBridgeMinimal_five k,
   isCycleBridgeMinimal_six k,
   isCycleBridgeMinimal_seven k,
   isCycleBridgeMinimal_eight k,
   not_isCycleBridgeMinimal_nine k,
   isCycleBridgeMinimal_ten k⟩

end OddObstruction

end Papers.arxiv_2307_03633
