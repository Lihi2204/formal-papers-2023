module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.FourierModP
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6: Classical hardness of sampling `(X, majmod_p(X) ⊕ parity(X))`

This module formalizes Section 6 of `arXiv:2301.00995`:
* `BlockDecomposition` and `lem_viola_block_decomposition` (Viola's greedy block decomposition).
* `claim_f_passes` (Claim 6.6) and `claim_mmp_fail_stat_test` (Claim 6.7).
* `thm_classical_LB_with_GHZ_explicit` and `thm_classical_LB_with_GHZ` (Theorem 6.1).
* `cor_classical_circuit_LB_with_GHZ` (fan-in-2 classical circuit depth lower bound).
-/

public section

namespace Papers.arxiv_2301_00995

open Finset
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped Cslib.Probability.PMF

/-! ### Auxiliary TVD bound when `X`-outputs depend on fewer than `n` input bits -/

/-- The `X`-outputs (first `n` coordinates of a function into `{0, 1}^{n + 1}`) influenced by
input bit `i`. -/
def depOutputsX {ℓ n : ℕ} (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool) (i : Fin ℓ) :
    Finset (Fin n) :=
  Finset.univ.filter fun j => i ∈ depInputs f j.castSucc

theorem mem_depOutputsX_iff {ℓ n : ℕ} (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool)
    (i : Fin ℓ) (j : Fin n) :
    j ∈ depOutputsX f i ↔ i ∈ depInputs f j.castSucc := by
  classical
  simp [depOutputsX]

/-- If the first `n` output bits of `f` depend only on a set `S` of fewer than `n` input bits,
then `f(U)` has TVD at least `1/2` from `targetDist h` for any `h`. -/
theorem tvd_ge_half_of_dep_subset_card_lt {ℓ n : ℕ}
    (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool) (h : (Fin n → Bool) → Bool)
    (S : Finset (Fin ℓ)) (hS : S.card < n)
    (hdep : ∀ j : Fin n, depInputs f j.castSucc ⊆ S) :
    (1 / 2 : ℝ) ≤ tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist h) := by
  classical
  let imgX : Finset (Fin n → Bool) := Finset.univ.image fun u => Fin.init (f u)
  have himg_card : imgX.card ≤ 2 ^ S.card := by
    let restrict (u : Fin ℓ → Bool) : {i : Fin ℓ // i ∈ S} → Bool := fun i => u i.1
    let extend (v : {i : Fin ℓ // i ∈ S} → Bool) : Fin ℓ → Bool :=
      fun i => if hi : i ∈ S then v ⟨i, hi⟩ else false
    have hfactor : ∀ u : Fin ℓ → Bool,
        Fin.init (f u) = Fin.init (f (extend (restrict u))) := by
      intro u
      funext j
      simp only [Fin.init]
      exact eq_of_agree_depInputs f j.castSucc fun i hi => by
        have hiS : i ∈ S := hdep j hi
        simp [extend, restrict, hiS]
    have hsub : imgX ⊆ (Finset.univ : Finset ({i : Fin ℓ // i ∈ S} → Bool)).image
        (fun v => Fin.init (f (extend v))) := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨restrict u, Finset.mem_univ _, (hfactor u).symm⟩
    calc imgX.card
        ≤ ((Finset.univ : Finset ({i : Fin ℓ // i ∈ S} → Bool)).image
            (fun v => Fin.init (f (extend v)))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset ({i : Fin ℓ // i ∈ S} → Bool)).card := Finset.card_image_le
      _ = 2 ^ S.card := by simp [Fintype.card_bool]
  let T : Finset (Fin (n + 1) → Bool) := Finset.univ.filter fun z => Fin.init z ∈ imgX
  have hpT : ∑ z ∈ T, ((uniformOfFintype (Fin ℓ → Bool)).map f z).toReal = 1 := by
    rw [← Cslib.Probability.PMF.sum_toReal ((uniformOfFintype (Fin ℓ → Bool)).map f)]
    refine Finset.sum_subset (Finset.subset_univ T) fun z _ hz => ?_
    have hz' : z ∉ ((uniformOfFintype (Fin ℓ → Bool)).map f).support := by
      intro hmem
      rw [PMF.mem_support_map_iff] at hmem
      obtain ⟨u, _, rfl⟩ := hmem
      apply hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
    rw [(PMF.apply_eq_zero_iff _ z).mpr hz', ENNReal.toReal_zero]
  have hqT : ∑ z ∈ T, (targetDist h z).toReal ≤ 1 / 2 := by
    have hsum : ∑ z ∈ T, (targetDist h z).toReal = (imgX.card : ℝ) / (2 : ℝ) ^ n := by
      have h1 : ∑ z ∈ T, (targetDist h z).toReal =
          ∑ x : Fin n → Bool, ∑ b : Bool,
            if Fin.snoc x b ∈ T then (targetDist h (Fin.snoc x b)).toReal else 0 := by
        have hT_eq : T = Finset.univ.filter (· ∈ T) := by ext z; simp
        rw [hT_eq, Finset.sum_filter]
        let eSnoc : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun z => (Fin.init z, z (Fin.last n))
            left_inv := fun ⟨x, b⟩ => Prod.ext (by simp) (by simp)
            right_inv := fun z => Fin.snoc_init_self z }
        rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
        dsimp [eSnoc]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h1]
      have hinner : ∀ x : Fin n → Bool,
          ∑ b : Bool,
            (if Fin.snoc x b ∈ T then (targetDist h (Fin.snoc x b)).toReal else 0) =
          if x ∈ imgX then (2 : ℝ)⁻¹ ^ n else 0 := by
        intro x
        by_cases hx : x ∈ imgX
        · simp only [hx, ↓reduceIte]
          rw [Finset.sum_eq_single (h x)]
          · simp [T, Fin.init_snoc, hx, targetDist_apply, Fin.snoc_last]
          · intro b _ hb
            simp [targetDist_apply, Fin.snoc_last, Fin.init_snoc, hb]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · simp only [hx, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          simp [T, Fin.init_snoc, hx]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        inv_pow, div_eq_mul_inv]
    rw [hsum]
    have hpow : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ n / 2 := by
      have hle : 2 ^ (S.card + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hS
      have hle' : ((2 ^ (S.card + 1) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hle'
      rw [pow_succ] at hle'
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ hpos]
    calc (imgX.card : ℝ) ≤ (2 : ℝ) ^ S.card := by exact_mod_cast himg_card
      _ ≤ (2 : ℝ) ^ n / 2 := hpow
      _ = 1 / 2 * (2 : ℝ) ^ n := by ring
  have hle := abs_prob_sub_le_tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist h) T
  have hge : 1 / 2 ≤ ∑ z ∈ T, ((uniformOfFintype (Fin ℓ → Bool)).map f z).toReal -
      ∑ z ∈ T, (targetDist h z).toReal := by linarith
  exact hge.trans ((le_abs_self _).trans hle)

/-! ### Viola's greedy block decomposition (Lemma 6.2) -/

/-- A Viola-style block decomposition of a `d`-local function `f : {0, 1}^ℓ → {0, 1}^{n + 1}`:
`s` distinct input bits `xIdx r` (none influencing the final output bit) with pairwise disjoint
nonempty output blocks `blocks r = depOutputsX f (xIdx r)` of size at most `4 d`. -/
structure BlockDecomposition {ℓ n : ℕ} (d : ℕ) (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool) where
  /-- Number of independent blocks. -/
  s : ℕ
  /-- Selected input coordinates. -/
  xIdx : Fin s ↪ Fin ℓ
  /-- Output blocks `B_r = depOutputsX f (xIdx r)`. -/
  blocks : Fin s → Finset (Fin n)
  /-- Each block equals `depOutputsX f (xIdx r)`. -/
  blocks_eq : ∀ r, blocks r = depOutputsX f (xIdx r)
  /-- Each block is nonempty. -/
  blocks_nonempty : ∀ r, (blocks r).Nonempty
  /-- Each block has size at most `4 * d`. -/
  blocks_card_le : ∀ r, (blocks r).card ≤ 4 * d
  /-- Blocks are pairwise disjoint. -/
  blocks_disjoint : Pairwise fun r₁ r₂ => Disjoint (blocks r₁) (blocks r₂)
  /-- No selected input influences the last output bit `Fin.last n`. -/
  not_dep_last : ∀ r, xIdx r ∉ depInputs f (Fin.last n)

/-- Lemma 6.2 (`lem:viola_block_decomposition`, Viola 2012): every `d`-local function
`f : {0, 1}^ℓ → {0, 1}^{n + 1}` either has its `X`-outputs determined by fewer than `n` input bits
(giving TVD `≥ 1/2` from every `targetDist h`) or admits a `BlockDecomposition` with
`3 * n ≤ 4 * d + 16 * d ^ 2 * s` (so `s ≥ Ω(n / d²)`). -/
theorem lem_viola_block_decomposition {ℓ n d : ℕ}
    (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool) (hf : IsLocalFunction d f) :
    (∃ S : Finset (Fin ℓ), S.card < n ∧ ∀ j : Fin n, depInputs f j.castSucc ⊆ S) ∨
    (∃ D : BlockDecomposition d f, 3 * n ≤ 4 * d + 16 * d ^ 2 * D.s) := by
  classical
  let H : Finset (Fin ℓ) := Finset.univ.filter fun i => 4 * d < (depOutputsX f i).card
  let L0 : Finset (Fin ℓ) := depInputs f (Fin.last n)
  have hH_card : 4 * H.card ≤ n := by
    by_cases hd : d = 0
    · subst hd
      have hH0 : H = ∅ := by
        ext i
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt, Nat.mul_zero, Nat.le_zero]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [mem_depOutputsX_iff] at hj
        have hzero : (depInputs f j.castSucc).card = 0 := Nat.eq_zero_of_le_zero (hf j.castSucc)
        rw [Finset.card_eq_zero.mp hzero] at hj
        exact Finset.notMem_empty i hj
      simp [hH0]
    · have hsum_eq : ∑ i : Fin ℓ, (depOutputsX f i).card =
          ∑ j : Fin n, (depInputs f j.castSucc).card := by
        simp_rw [Finset.card_eq_sum_ones]
        have h1 : ∀ i : Fin ℓ, ∑ _j ∈ depOutputsX f i, (1 : ℕ) =
            ∑ j : Fin n, if i ∈ depInputs f j.castSucc then 1 else 0 := fun i => by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext j; simp [mem_depOutputsX_iff]) fun _ _ => rfl
        have h2 : ∀ j : Fin n, ∑ _i ∈ depInputs f j.castSucc, (1 : ℕ) =
            ∑ i : Fin ℓ, if i ∈ depInputs f j.castSucc then 1 else 0 := fun j => by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
        simp_rw [h1, h2]
        exact Finset.sum_comm
      have hsum_le : ∑ i ∈ H, (depOutputsX f i).card ≤ n * d := by
        calc ∑ i ∈ H, (depOutputsX f i).card
            ≤ ∑ i : Fin ℓ, (depOutputsX f i).card :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = ∑ j : Fin n, (depInputs f j.castSucc).card := hsum_eq
          _ ≤ ∑ _j : Fin n, d := Finset.sum_le_sum fun j _ => hf j.castSucc
          _ = n * d := by simp
      have hsum_ge : H.card * (4 * d) ≤ ∑ i ∈ H, (depOutputsX f i).card := by
        calc H.card * (4 * d) = ∑ _i ∈ H, (4 * d) := by simp
          _ ≤ ∑ i ∈ H, (depOutputsX f i).card :=
              Finset.sum_le_sum fun i hi => Nat.le_of_lt (Finset.mem_filter.mp hi).2
      have hmul : (4 * H.card) * d ≤ n * d := by
        calc (4 * H.card) * d = H.card * (4 * d) := by ring
          _ ≤ n * d := hsum_ge.trans hsum_le
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero hd)
  -- Consider all valid independent families I ⊆ Fin ℓ
  let Valid (I : Finset (Fin ℓ)) : Prop :=
    (∀ i ∈ I, i ∉ H ∧ i ∉ L0 ∧ (depOutputsX f i).Nonempty) ∧
    (∀ i₁ ∈ I, ∀ i₂ ∈ I, i₁ ≠ i₂ → Disjoint (depOutputsX f i₁) (depOutputsX f i₂))
  let fam : Finset (Finset (Fin ℓ)) := Finset.univ.filter Valid
  have hne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simp [Valid]⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := fam.exists_max_image Finset.card hne
  have hI_val : Valid I := (Finset.mem_filter.mp hI_mem).2
  let Used : Finset (Fin ℓ) :=
    I.biUnion fun i => (depOutputsX f i).biUnion fun j => depInputs f j.castSucc
  have hUsed_card : Used.card ≤ I.card * (4 * d ^ 2) := by
    calc Used.card
        ≤ ∑ i ∈ I, ((depOutputsX f i).biUnion fun j => depInputs f j.castSucc).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ I, ∑ j ∈ depOutputsX f i, (depInputs f j.castSucc).card :=
          Finset.sum_le_sum fun i _ => Finset.card_biUnion_le
      _ ≤ ∑ i ∈ I, ∑ _j ∈ depOutputsX f i, d :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hf j.castSucc
      _ = ∑ i ∈ I, (depOutputsX f i).card * d := by simp
      _ ≤ ∑ _i ∈ I, (4 * d) * d := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right d ?_
          have hnotH : i ∉ H := (hI_val.1 i hi).1
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotH
          exact hnotH
      _ = I.card * (4 * d ^ 2) := by simp [sq, mul_assoc]
  let S : Finset (Fin ℓ) := H ∪ L0 ∪ Used
  have hdep_S : ∀ j : Fin n, depInputs f j.castSucc ⊆ S := by
    intro j i hi
    by_contra hnotS
    simp only [S, Finset.mem_union, not_or] at hnotS
    obtain ⟨⟨hnotH, hnotL0⟩, hnotUsed⟩ := hnotS
    have hnonempty : (depOutputsX f i).Nonempty := ⟨j, (mem_depOutputsX_iff f i j).mpr hi⟩
    have hdisj : ∀ i' ∈ I, Disjoint (depOutputsX f i) (depOutputsX f i') := by
      intro i' hi'
      rw [Finset.disjoint_left]
      intro j' hj'1 hj'2
      apply hnotUsed
      exact Finset.mem_biUnion.mpr ⟨i', hi', Finset.mem_biUnion.mpr
        ⟨j', hj'2, (mem_depOutputsX_iff f i j').mp hj'1⟩⟩
    have hnotI : i ∉ I := by
      intro hiI
      apply hnotUsed
      exact Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_biUnion.mpr
        ⟨j, (mem_depOutputsX_iff f i j).mpr hi, hi⟩⟩
    have hval_ins : Valid (insert i I) := by
      refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
      · rcases Finset.mem_insert.mp ha with rfl | haI
        · exact ⟨hnotH, hnotL0, hnonempty⟩
        · exact hI_val.1 a haI
      · rcases Finset.mem_insert.mp ha with rfl | haI <;>
          rcases Finset.mem_insert.mp hb with rfl | hbI
        · exact absurd rfl hab
        · exact hdisj b hbI
        · exact (hdisj a haI).symm
        · exact hI_val.2 a haI b hbI hab
    have hcard_le := hI_max (insert i I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval_ins⟩)
    rw [Finset.card_insert_of_notMem hnotI] at hcard_le
    omega
  by_cases hSn : S.card < n
  · exact Or.inl ⟨S, hSn, hdep_S⟩
  · right
    let eI : Fin I.card ≃ {i : Fin ℓ // i ∈ I} := (Fintype.equivFinOfCardEq (by simp)).symm
    let D : BlockDecomposition d f :=
      { s := I.card
        xIdx := ⟨fun r => (eI r).1, fun r₁ r₂ h => eI.injective (Subtype.ext h)⟩
        blocks := fun r => depOutputsX f (eI r).1
        blocks_eq := fun _ => rfl
        blocks_nonempty := fun r => (hI_val.1 (eI r).1 (eI r).2).2.2
        blocks_card_le := fun r => by
          have hnotH := (hI_val.1 (eI r).1 (eI r).2).1
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotH
          exact hnotH
        blocks_disjoint := fun r₁ r₂ hne =>
          hI_val.2 (eI r₁).1 (eI r₁).2 (eI r₂).1 (eI r₂).2 fun h =>
            hne (eI.injective (Subtype.ext h))
        not_dep_last := fun r => (hI_val.1 (eI r).1 (eI r).2).2.1 }
    refine ⟨D, ?_⟩
    have hScard : S.card ≤ H.card + L0.card + Used.card := by
      calc S.card ≤ (H ∪ L0).card + Used.card := Finset.card_union_le _ _
        _ ≤ H.card + L0.card + Used.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hL0 : L0.card ≤ d := hf (Fin.last n)
    have h4S : 4 * n ≤ 4 * H.card + 4 * L0.card + 4 * Used.card := by omega
    have h4Used : 4 * Used.card ≤ 16 * d ^ 2 * D.s := by
      calc 4 * Used.card ≤ 4 * (I.card * (4 * d ^ 2)) := Nat.mul_le_mul_left 4 hUsed_card
        _ = 16 * d ^ 2 * D.s := by simp [D]; ring
    omega

/-! ### Statistical test `T = T_0 ∪ T_F ∪ T_S` (Claims 6.6 & 6.7) -/

section StatisticalTest

variable {ℓ n d : ℕ} {f : (Fin ℓ → Bool) → Fin (n + 1) → Bool} (D : BlockDecomposition d f)

/-- Set of selected input indices in `D`. -/
def BlockDecomposition.xSet : Finset (Fin ℓ) :=
  Finset.univ.image D.xIdx

/-- Combine block-input bits `x : Fin D.s → Bool` and remaining bits `y : {k // k ∉ D.xSet} → Bool`
into a full input `Fin ℓ → Bool`. -/
noncomputable def BlockDecomposition.combine (x : Fin D.s → Bool)
    (y : {k : Fin ℓ // k ∉ D.xSet} → Bool) : Fin ℓ → Bool :=
  fun k =>
    if hk : k ∈ D.xSet then
      x (Classical.choose (Finset.mem_image.mp hk))
    else y ⟨k, hk⟩

theorem BlockDecomposition.combine_xIdx (x : Fin D.s → Bool)
    (y : {k : Fin ℓ // k ∉ D.xSet} → Bool) (r : Fin D.s) :
    D.combine x y (D.xIdx r) = x r := by
  classical
  have hk : D.xIdx r ∈ D.xSet := Finset.mem_image_of_mem _ (Finset.mem_univ r)
  simp only [BlockDecomposition.combine, dite_eq_left hk]
  congr 1
  exact D.xIdx.injective (Classical.choose_spec (Finset.mem_image.mp hk)).2

theorem BlockDecomposition.combine_notMem (x : Fin D.s → Bool)
    (y : {k : Fin ℓ // k ∉ D.xSet} → Bool) {k : Fin ℓ} (hk : k ∉ D.xSet) :
    D.combine x y k = y ⟨k, hk⟩ := by
  classical
  simp [BlockDecomposition.combine, hk]

/-- Bijection between `Fin ℓ → Bool` and `(Fin D.s → Bool) × ({k // k ∉ D.xSet} → Bool)`. -/
noncomputable def BlockDecomposition.inputEquiv :
    (Fin ℓ → Bool) ≃ (Fin D.s → Bool) × ({k : Fin ℓ // k ∉ D.xSet} → Bool) where
  toFun u := (fun r => u (D.xIdx r), fun k => u k.1)
  invFun p := D.combine p.1 p.2
  left_inv u := by
    funext k
    by_cases hk : k ∈ D.xSet
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk
      exact D.combine_xIdx _ _ r
    · exact D.combine_notMem _ _ hk
  right_inv p := by
    ext r
    · exact D.combine_xIdx p.1 p.2 r
    · exact D.combine_notMem p.1 p.2 r.2

/-- Within block `r`, `f (D.combine x y) j.castSucc` depends only on `x r` and `y`. -/
theorem BlockDecomposition.eval_block_eq (y : {k : Fin ℓ // k ∉ D.xSet} → Bool)
    (r : Fin D.s) {j : Fin n} (hj : j ∈ D.blocks r) (x₁ x₂ : Fin D.s → Bool)
    (hx : x₁ r = x₂ r) :
    f (D.combine x₁ y) j.castSucc = f (D.combine x₂ y) j.castSucc := by
  refine eq_of_agree_depInputs f j.castSucc fun i hi => ?_
  by_cases hiX : i ∈ D.xSet
  · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hiX
    rw [D.combine_xIdx, D.combine_xIdx]
    have hmem : j ∈ D.blocks r' := by
      rw [D.blocks_eq, mem_depOutputsX_iff]; exact hi
    have hrr : r' = r := by
      by_contra hne
      exact Finset.disjoint_left.mp (D.blocks_disjoint hne) hmem hj
    subst hrr; exact hx
  · rw [D.combine_notMem _ _ hiX, D.combine_notMem _ _ hiX]

/-- Outside the union of all blocks, `f (D.combine x y) j.castSucc` does not depend on `x`. -/
theorem BlockDecomposition.eval_outside_eq (y : {k : Fin ℓ // k ∉ D.xSet} → Bool)
    {j : Fin n} (hj : ∀ r : Fin D.s, j ∉ D.blocks r) (x₁ x₂ : Fin D.s → Bool) :
    f (D.combine x₁ y) j.castSucc = f (D.combine x₂ y) j.castSucc := by
  refine eq_of_agree_depInputs f j.castSucc fun i hi => ?_
  by_cases hiX : i ∈ D.xSet
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hiX
    exfalso
    exact hj r (by rw [D.blocks_eq, mem_depOutputsX_iff]; exact hi)
  · rw [D.combine_notMem _ _ hiX, D.combine_notMem _ _ hiX]

/-- The final output bit `f (D.combine x y) (Fin.last n)` does not depend on `x`. -/
theorem BlockDecomposition.eval_last_eq (y : {k : Fin ℓ // k ∉ D.xSet} → Bool)
    (x₁ x₂ : Fin D.s → Bool) :
    f (D.combine x₁ y) (Fin.last n) = f (D.combine x₂ y) (Fin.last n) := by
  refine eq_of_agree_depInputs f (Fin.last n) fun i hi => ?_
  by_cases hiX : i ∈ D.xSet
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hiX
    exact absurd hi (D.not_dep_last r)
  · rw [D.combine_notMem _ _ hiX, D.combine_notMem _ _ hiX]

/-- The `r`-th block output given single bit `b` and fixing `y`. -/
noncomputable def BlockDecomposition.blockOut (y : {k : Fin ℓ // k ∉ D.xSet} → Bool)
    (_r : Fin D.s) (b : Bool) (j : Fin n) : Bool :=
  f (D.combine (fun _ => b) y) j.castSucc

/-- Block `r` is `y`-fixed if its output on `D.blocks r` is identical for `b = false` and `true`. -/
def BlockDecomposition.IsYFixed (y : {k : Fin ℓ // k ∉ D.xSet} → Bool) (r : Fin D.s) : Prop :=
  ∀ j ∈ D.blocks r, D.blockOut y r false j = D.blockOut y r true j

noncomputable instance (y : {k : Fin ℓ // k ∉ D.xSet} → Bool) (r : Fin D.s) :
    Decidable (D.IsYFixed y r) :=
  inferInstanceAs (Decidable (∀ j ∈ D.blocks r, D.blockOut y r false j = D.blockOut y r true j))

/-- Block `r` is `y`-zeroable if some bit `b : Bool` makes its output all-zero on `D.blocks r`. -/
def BlockDecomposition.IsYZeroable (y : {k : Fin ℓ // k ∉ D.xSet} → Bool) (r : Fin D.s) : Prop :=
  ∃ b : Bool, ∀ j ∈ D.blocks r, D.blockOut y r b j = false

/-- Statistical test `T_0`: at most `N_0` blocks are all-zero. -/
noncomputable def BlockDecomposition.testT0 (N₀ : ℕ) : Finset (Fin (n + 1) → Bool) :=
  Finset.univ.filter fun z =>
    (Finset.univ.filter fun r : Fin D.s => ∀ j ∈ D.blocks r, z j.castSucc = false).card ≤ N₀

/-- Statistical test `T_F`: strings produced by some `(x, y)` with at least `N_F` `y`-fixed
blocks. -/
noncomputable def BlockDecomposition.testTF (N_F : ℕ) : Finset (Fin (n + 1) → Bool) :=
  Finset.univ.filter fun z =>
    ∃ (x : Fin D.s → Bool) (y : {k : Fin ℓ // k ∉ D.xSet} → Bool),
      f (D.combine x y) = z ∧ N_F ≤ (Finset.univ.filter (D.IsYFixed y)).card

/-- Statistical test `T_S`: invalid strings where the last bit disagrees with `majmodParity p`. -/
def testTS (p n : ℕ) : Finset (Fin (n + 1) → Bool) :=
  Finset.univ.filter fun z => z (Fin.last n) ≠ majmodParity p (Fin.init z)

/-- Combined statistical test `T = T_0 ∪ T_F ∪ T_S`. -/
noncomputable def BlockDecomposition.testT (p N₀ N_F : ℕ) : Finset (Fin (n + 1) → Bool) :=
  D.testT0 N₀ ∪ D.testTF N_F ∪ testTS p n

/-- Claim 6.6 (`claim:f_passes`): `f(U)` passes the statistical test `T = T_0 ∪ T_F ∪ T_S` with
probability at least `1/2 - (1 + 8 d) / p - √p · exp(-((N_0 - N_F) / 2 - 1) / p²)`. -/
theorem claim_f_passes {p N₀ N_F : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1)
    (hdp : 4 * d < p) (hN : N_F + 2 ≤ N₀) :
    (1 / 2 : ℝ) - (1 + 8 * (d : ℝ)) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(((N₀ - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
      (((uniformOfFintype (Fin ℓ → Bool)).map f).toOuterMeasure
        (D.testT p N₀ N_F : Set (Fin (n + 1) → Bool))).toReal := by
  classical
  set bound : ℝ := (1 / 2 : ℝ) - (1 + 8 * (d : ℝ)) / (p : ℝ) -
      Real.sqrt p * Real.exp (-(((N₀ - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2)
  have hbound_le_one : bound ≤ 1 := by
    have h1 : (0 : ℝ) ≤ (1 + 8 * (d : ℝ)) / (p : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ Real.sqrt p *
        Real.exp (-(((N₀ - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) := by positivity
    simp only [bound]
    linarith
  -- Rewrite probability via D.inputEquiv and average over y
  rw [PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp only [Set.mem_preimage, Finset.mem_coe]
  have havg : ∑ u : Fin ℓ → Bool,
        (if f u ∈ D.testT p N₀ N_F then
          (uniformOfFintype (Fin ℓ → Bool) u).toReal else 0) =
      ∑ y : {k : Fin ℓ // k ∉ D.xSet} → Bool,
        ((uniformOfFintype ({k : Fin ℓ // k ∉ D.xSet} → Bool) y).toReal *
          ((uniformOfFintype (Fin D.s → Bool)).toOuterMeasure
            {x | f (D.combine x y) ∈ D.testT p N₀ N_F}).toReal) := by
    rw [← Equiv.sum_comp D.inputEquiv.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcard_eq : Fintype.card (Fin ℓ → Bool) =
        Fintype.card (Fin D.s → Bool) * Fintype.card ({k : Fin ℓ // k ∉ D.xSet} → Bool) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr D.inputEquiv
    have hprob : (uniformOfFintype (Fin ℓ → Bool) (D.combine x y)).toReal =
        (uniformOfFintype ({k : Fin ℓ // k ∉ D.xSet} → Bool) y).toReal *
          (uniformOfFintype (Fin D.s → Bool) x).toReal := by
      simp only [uniformOfFintype_apply, ENNReal.toReal_inv, hcard_eq, Nat.cast_mul,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv]
      ring
    change (if f (D.combine x y) ∈ D.testT p N₀ N_F then
        (uniformOfFintype (Fin ℓ → Bool) (D.combine x y)).toReal else 0) = _
    rw [hprob]
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> simp
  rw [havg]
  calc bound = ∑ y : {k : Fin ℓ // k ∉ D.xSet} → Bool,
          (uniformOfFintype ({k : Fin ℓ // k ∉ D.xSet} → Bool) y).toReal * bound := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    _ ≤ ∑ y : {k : Fin ℓ // k ∉ D.xSet} → Bool,
          (uniformOfFintype ({k : Fin ℓ // k ∉ D.xSet} → Bool) y).toReal *
            ((uniformOfFintype (Fin D.s → Bool)).toOuterMeasure
              {x | f (D.combine x y) ∈ D.testT p N₀ N_F}).toReal := by
        refine Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        -- Fix y and analyze the three cases
        let FixY : Finset (Fin D.s) := Finset.univ.filter (D.IsYFixed y)
        let ZeroY : Finset (Fin D.s) := Finset.univ.filter (D.IsYZeroable y)
        by_cases hFix : N_F ≤ FixY.card
        · -- Case 1: every x lands in T_F
          have hall : {x : Fin D.s → Bool | f (D.combine x y) ∈ D.testT p N₀ N_F} = Set.univ := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, BlockDecomposition.testT,
              Finset.mem_union]
            left; right
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, rfl, hFix⟩
          rw [hall, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          simp [hbound_le_one]
        · by_cases hZero : ZeroY.card ≤ N₀
          · -- Case 2: every x lands in T_0
            have hall : {x : Fin D.s → Bool | f (D.combine x y) ∈ D.testT p N₀ N_F} = Set.univ := by
              ext x
              simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, BlockDecomposition.testT,
                Finset.mem_union]
              left; left
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hsub : (Finset.univ.filter fun r : Fin D.s =>
                  ∀ j ∈ D.blocks r, f (D.combine x y) j.castSucc = false) ⊆ ZeroY := by
                intro r hr
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x r, fun j hj => ?_⟩
                have := (Finset.mem_filter.mp hr).2 j hj
                rw [BlockDecomposition.blockOut, D.eval_block_eq y r hj (fun _ => x r) x rfl]
                exact this
              exact (Finset.card_le_card hsub).trans hZero
            rw [hall, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            simp [hbound_le_one]
          · -- Case 3: J = ZeroY \ FixY has size at least N₀ - N_F ≥ 2
            let J : Finset (Fin D.s) := ZeroY \ FixY
            have hJ_card : N₀ - N_F ≤ J.card := by
              have hsub : ZeroY.card - FixY.card ≤ J.card := Finset.le_card_sdiff FixY ZeroY
              omega
            have hJ_ge2 : 2 ≤ J.card := by omega
            -- Lower bound by the event T_S
            have hmono : ((uniformOfFintype (Fin D.s → Bool)).toOuterMeasure
                {x | f (D.combine x y) ∈ testTS p n}).toReal ≤
                ((uniformOfFintype (Fin D.s → Bool)).toOuterMeasure
                  {x | f (D.combine x y) ∈ D.testT p N₀ N_F}).toReal := by
              rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
                Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
              refine Finset.sum_le_sum fun x _ => ?_
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd (Finset.mem_union_right _ h1) h2
              · exact ENNReal.toReal_nonneg
              · exact le_rfl
            refine le_trans ?_ hmono
            -- Condition on x outside J
            let splitJ := Equiv.piEquivPiSubtypeProd (fun r : Fin D.s => r ∈ J) (fun _ => Bool)
            have hcond : ∀ xOut : {r : Fin D.s // r ∉ J} → Bool,
                bound ≤ ((uniformOfFintype ({r : Fin D.s // r ∈ J} → Bool)).toOuterMeasure
                  {xIn | f (D.combine (splitJ.symm (xIn, xOut)) y) ∈ testTS p n}).toReal := by
              intro xOut
              let eJ : Fin J.card ≃ {r : Fin D.s // r ∈ J} :=
                (Fintype.equivFinOfCardEq (by simp)).symm
              -- For each r ∈ J, choose zeroBit r making block r all-zero
              have hzb : ∀ r : {r : Fin D.s // r ∈ J},
                  ∃ b : Bool, ∀ j ∈ D.blocks r.1, D.blockOut y r.1 b j = false :=
                fun r => (Finset.mem_filter.mp (Finset.mem_sdiff.mp r.2).1).2
              let zBit (r : {r : Fin D.s // r ∈ J}) : Bool := Classical.choose (hzb r)
              have hzBit_zero : ∀ r : {r : Fin D.s // r ∈ J}, ∀ j ∈ D.blocks r.1,
                  D.blockOut y r.1 (zBit r) j = false :=
                fun r => Classical.choose_spec (hzb r)
              -- Block weight function
              let blkWt (r : Fin D.s) (b : Bool) : ℕ :=
                ∑ j ∈ D.blocks r, (D.blockOut y r b j).toNat
              have hblkWt_zero : ∀ r : {r : Fin D.s // r ∈ J}, blkWt r.1 (zBit r) = 0 := by
                intro r
                exact Finset.sum_eq_zero fun j hj => by rw [hzBit_zero r j hj]; rfl
              have hblkWt_pos : ∀ r : {r : Fin D.s // r ∈ J}, 0 < blkWt r.1 (!zBit r) := by
                intro r
                have hnotFix : ¬ D.IsYFixed y r.1 := by
                  have := (Finset.mem_sdiff.mp r.2).2
                  simpa [FixY] using this
                unfold BlockDecomposition.IsYFixed at hnotFix
                push Not at hnotFix
                obtain ⟨j, hj, hne⟩ := hnotFix
                have htrue : D.blockOut y r.1 (!zBit r) j = true := by
                  have h0 := hzBit_zero r j hj
                  cases hzb' : zBit r <;> cases h1 : D.blockOut y r.1 false j <;>
                    cases h2 : D.blockOut y r.1 true j <;> simp_all
                have hle : (D.blockOut y r.1 (!zBit r) j).toNat ≤ blkWt r.1 (!zBit r) :=
                  Finset.single_le_sum (f := fun j => (D.blockOut y r.1 (!zBit r) j).toNat)
                    (fun _ _ => Nat.zero_le _) hj
                rw [htrue] at hle
                exact lt_of_lt_of_le Nat.zero_lt_one hle
              have hblkWt_le : ∀ r : {r : Fin D.s // r ∈ J}, blkWt r.1 (!zBit r) ≤ 4 * d := by
                intro r
                calc blkWt r.1 (!zBit r)
                    ≤ ∑ _j ∈ D.blocks r.1, 1 := Finset.sum_le_sum fun j _ => by
                      cases D.blockOut y r.1 (!zBit r) j <;> decide
                  _ = (D.blocks r.1).card := by simp
                  _ ≤ 4 * d := D.blocks_card_le r.1
              -- Constant part of Hamming weight (outside J)
              let UnionBlocks : Finset (Fin n) := Finset.univ.biUnion D.blocks
              let a0 : ℤ :=
                ((∑ j ∈ UnionBlocksᶜ, (f (D.combine (fun _ => false) y) j.castSucc).toNat +
                  ∑ r : {r : Fin D.s // r ∉ J}, blkWt r.1 (xOut r) : ℕ) : ℤ)
              let aVec : Fin J.card → ℤ := fun i => (blkWt (eJ i).1 (!zBit (eJ i)) : ℤ)
              let lastBit : Bool := f (D.combine (fun _ => false) y) (Fin.last n)
              -- Reindex xIn by r_i = xor (xIn (eJ i)) (zBit (eJ i))
              let reidx : (Fin J.card → Bool) ≃ ({r : Fin D.s // r ∈ J} → Bool) :=
                { toFun := fun v r => xor (v (eJ.symm r)) (zBit r)
                  invFun := fun xIn i => xor (xIn (eJ i)) (zBit (eJ i))
                  left_inv := fun v => by funext i; simp
                  right_inv := fun xIn => by funext r; simp }
              have hhw : ∀ v : Fin J.card → Bool,
                  (hammingWeight (Fin.init (f (D.combine (splitJ.symm (reidx v, xOut)) y))) : ℤ) =
                    a0 + ∑ i : Fin J.card, aVec i * ((v i).toNat : ℤ) := by
                intro v
                let xFull := splitJ.symm (reidx v, xOut)
                have hsplit_univ : hammingWeight (Fin.init (f (D.combine xFull y))) =
                    ∑ j ∈ UnionBlocksᶜ, (f (D.combine xFull y) j.castSucc).toNat +
                    ∑ r : Fin D.s, ∑ j ∈ D.blocks r, (f (D.combine xFull y) j.castSucc).toNat := by
                  simp only [hammingWeight_eq]
                  rw [← Finset.sum_compl_add_sum UnionBlocks]
                  congr 1
                  rw [Finset.sum_biUnion (fun r₁ _ r₂ _ hne => D.blocks_disjoint hne)]
                  rfl
                rw [hsplit_univ]
                have hout : ∑ j ∈ UnionBlocksᶜ, (f (D.combine xFull y) j.castSucc).toNat =
                    ∑ j ∈ UnionBlocksᶜ, (f (D.combine (fun _ => false) y) j.castSucc).toNat := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hnot : ∀ r : Fin D.s, j ∉ D.blocks r := by
                    intro r hr
                    exact Finset.mem_compl.mp hj (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩)
                  rw [D.eval_outside_eq y hnot xFull (fun _ => false)]
                have hblks : ∀ r : Fin D.s,
                    ∑ j ∈ D.blocks r, (f (D.combine xFull y) j.castSucc).toNat =
                      blkWt r (xFull r) := by
                  intro r
                  refine Finset.sum_congr rfl fun j hj => ?_
                  rw [BlockDecomposition.blockOut,
                    D.eval_block_eq y r hj xFull (fun _ => xFull r) rfl]
                simp_rw [hout, hblks]
                rw [← Finset.sum_add_sum_compl J]
                have hnotJ : ∑ r ∈ Jᶜ, blkWt r (xFull r) =
                    ∑ r : {r : Fin D.s // r ∉ J}, blkWt r.1 (xOut r) := by
                  rw [← Finset.sum_attach Jᶜ]
                  refine Finset.sum_nbij (fun r => (⟨r.1, Finset.mem_compl.mp r.2⟩ :
                      {r : Fin D.s // r ∉ J})) (fun _ _ => Finset.mem_univ _)
                    (fun a _ b _ h => by
                      dsimp only at h
                      exact Subtype.ext (congrArg (Subtype.val : {r : Fin D.s // r ∉ J} → _) h))
                    (fun ⟨r, hr⟩ _ => ⟨⟨r, Finset.mem_compl.mpr hr⟩, Finset.mem_univ _, rfl⟩)
                    fun r _ => ?_
                  simp [xFull, splitJ, Equiv.piEquivPiSubtypeProd, Finset.mem_compl.mp r.2]
                have hinJ : ∑ r ∈ J, blkWt r (xFull r) =
                    ∑ i : Fin J.card, blkWt (eJ i).1 (!zBit (eJ i)) * (v i).toNat := by
                  rw [← Finset.sum_attach J]
                  change ∑ r : {r : Fin D.s // r ∈ J}, blkWt r.1 (xFull r.1) = _
                  rw [← Equiv.sum_comp eJ]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have hxF : xFull (eJ i).1 = xor (v i) (zBit (eJ i)) := by
                    simp [xFull, splitJ, Equiv.piEquivPiSubtypeProd, (eJ i).2, reidx]
                  rw [hxF]
                  cases hv : v i
                  · simp [hblkWt_zero]
                  · simp
                rw [hnotJ, hinJ]
                push_cast [a0, aVec]
                ring
              -- Apply lem_MMP_of_sum!
              have hmmp := lem_MMP_of_sum hp hodd hJ_ge2 a0 aVec (4 * d)
                (fun i => by simp only [aVec]; exact_mod_cast hblkWt_pos (eJ i))
                (fun i => by simp only [aVec]; exact_mod_cast hblkWt_le (eJ i))
                hdp a0 aVec (!lastBit)
              have hmono_bound : bound ≤
                  (1 / 2 : ℝ) - (1 + 2 * ((4 * d : ℕ) : ℝ)) / (p : ℝ) -
                    Real.sqrt p * Real.exp (-((J.card / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) := by
                have hexp : Real.exp (-((J.card / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
                    Real.exp (-(((N₀ - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) := by
                  apply Real.exp_le_exp.mpr
                  have hle : (((N₀ - N_F) / 2 - 1 : ℕ) : ℝ) ≤ ((J.card / 2 - 1 : ℕ) : ℝ) := by
                    exact_mod_cast (show (N₀ - N_F) / 2 - 1 ≤ J.card / 2 - 1 by omega)
                  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by
                    have := hp.pos; positivity
                  rw [div_le_div_iff_of_pos_right hp2]
                  linarith
                have hmul := mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg p)
                have h8d : 2 * ((4 * d : ℕ) : ℝ) = 8 * (d : ℝ) := by push_cast; ring
                rw [h8d]
                simp only [bound]
                linarith
              refine (hmono_bound.trans hmmp).trans_eq ?_
              rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
                Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
                ← Equiv.sum_comp reidx]
              refine Finset.sum_congr rfl fun v _ => ?_
              have hprob : (uniformOfFintype (Fin J.card → Bool) v).toReal =
                  (uniformOfFintype ({r : Fin D.s // r ∈ J} → Bool) (reidx v)).toReal := by
                simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
                congr 2
                exact Fintype.card_congr reidx
              rw [hprob]
              have hiff : xor (mmMod p (a0 + ∑ i : Fin J.card, aVec i * ((v i).toNat : ℤ)))
                    (intParity (a0 + ∑ i : Fin J.card, aVec i * ((v i).toNat : ℤ))) = !lastBit ↔
                  f (D.combine (splitJ.symm (reidx v, xOut)) y) ∈ testTS p n := by
                rw [← hhw v, testTS, Finset.mem_filter]
                have hlast : f (D.combine (splitJ.symm (reidx v, xOut)) y) (Fin.last n) =
                    lastBit := D.eval_last_eq y _ _
                simp only [Finset.mem_univ, true_and, hlast, majmodParity_eq, majmod_eq, parity_eq]
                generalize mmMod p _ = b1
                generalize intParity _ = b2
                cases b1 <;> cases b2 <;> cases lastBit <;> decide
              by_cases hmem : f (D.combine (splitJ.symm (reidx v, xOut)) y) ∈ testTS p n
              · have hl := hiff.mpr hmem
                simp [hmem, hl]
              · have hl : ¬ (xor (mmMod p (a0 + ∑ i : Fin J.card, aVec i * ((v i).toNat : ℤ)))
                    (intParity (a0 + ∑ i : Fin J.card, aVec i * ((v i).toNat : ℤ))) = !lastBit) :=
                  fun h => hmem (hiff.mp h)
                simp [hmem, hl]
            -- Average hcond over xOut
            rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Equiv.sum_comp splitJ.symm,
              Fintype.sum_prod_type_right]
            calc bound = ∑ xOut : {r : Fin D.s // r ∉ J} → Bool,
                    (uniformOfFintype ({r : Fin D.s // r ∉ J} → Bool) xOut).toReal * bound := by
                  rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
              _ ≤ ∑ xOut : {r : Fin D.s // r ∉ J} → Bool,
                    (uniformOfFintype ({r : Fin D.s // r ∉ J} → Bool) xOut).toReal *
                      ((uniformOfFintype ({r : Fin D.s // r ∈ J} → Bool)).toOuterMeasure
                        {xIn | f (D.combine (splitJ.symm (xIn, xOut)) y) ∈ testTS p n}).toReal :=
                  Finset.sum_le_sum fun xOut _ =>
                    mul_le_mul_of_nonneg_left (hcond xOut) ENNReal.toReal_nonneg
              _ = _ := by
                  refine Finset.sum_congr rfl fun xOut _ => ?_
                  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun xIn _ => ?_
                  have hcard_eq : Fintype.card (Fin D.s → Bool) =
                      Fintype.card ({r : Fin D.s // r ∈ J} → Bool) *
                        Fintype.card ({r : Fin D.s // r ∉ J} → Bool) := by
                    rw [← Fintype.card_prod]
                    exact Fintype.card_congr splitJ
                  have hprob : (uniformOfFintype (Fin D.s → Bool)
                        (splitJ.symm (xIn, xOut))).toReal =
                      (uniformOfFintype ({r : Fin D.s // r ∉ J} → Bool) xOut).toReal *
                        (uniformOfFintype ({r : Fin D.s // r ∈ J} → Bool) xIn).toReal := by
                    simp only [uniformOfFintype_apply, ENNReal.toReal_inv, hcard_eq, Nat.cast_mul,
                      ENNReal.toReal_mul, mul_inv, ENNReal.toReal_natCast]
                    ring
                  rw [hprob]
                  by_cases hmem : f (D.combine (splitJ.symm (xIn, xOut)) y) ∈ testTS p n <;>
                    simp [hmem]

/-- Cardinality bound `|T_F| ≤ 2^{ℓ - N_F}` (used in Claim 6.7). -/
theorem card_testTF_le (N_F : ℕ) (hNF : N_F ≤ D.s) :
    (D.testTF N_F).card ≤ 2 ^ (ℓ - N_F) := by
  classical
  have hs_le : D.s ≤ ℓ := by
    have hcard : D.xSet.card = D.s := by
      simp [BlockDecomposition.xSet, Finset.card_image_of_injective _ D.xIdx.injective]
    rw [← hcard]
    exact (Finset.card_le_univ D.xSet).trans_eq (Fintype.card_fin ℓ)
  -- Partition T_F by y
  let GoodY : Finset ({k : Fin ℓ // k ∉ D.xSet} → Bool) :=
    Finset.univ.filter fun y => N_F ≤ (Finset.univ.filter (D.IsYFixed y)).card
  have hsub : D.testTF N_F ⊆ GoodY.biUnion fun y =>
      (Finset.univ : Finset (Fin D.s → Bool)).image fun x => f (D.combine x y) := by
    intro z hz
    obtain ⟨x, y, rfl, hfix⟩ := (Finset.mem_filter.mp hz).2
    exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  have hper_y : ∀ y ∈ GoodY,
      ((Finset.univ : Finset (Fin D.s → Bool)).image fun x => f (D.combine x y)).card ≤
        2 ^ (D.s - N_F) := by
    intro y hy
    let FixY : Finset (Fin D.s) := Finset.univ.filter (D.IsYFixed y)
    have hfix_ge : N_F ≤ FixY.card := (Finset.mem_filter.mp hy).2
    let FreeY : Finset (Fin D.s) := FixYᶜ
    have hFree_card : FreeY.card = D.s - FixY.card := by
      have hsum : FixY.card + FreeY.card = D.s :=
        (Finset.card_add_card_compl FixY).trans (Fintype.card_fin D.s)
      omega
    let extend (v : {r : Fin D.s // r ∈ FreeY} → Bool) : Fin D.s → Bool :=
      fun r => if hr : r ∈ FreeY then v ⟨r, hr⟩ else false
    have hfactor : ∀ x : Fin D.s → Bool,
        f (D.combine x y) = f (D.combine (extend fun r => x r.1) y) := by
      intro x
      funext idx
      refine Fin.lastCases ?_ (fun j => ?_) idx
      · exact D.eval_last_eq y _ _
      · by_cases hj : ∃ r : Fin D.s, j ∈ D.blocks r
        · obtain ⟨r, hr⟩ := hj
          by_cases hrFree : r ∈ FreeY
          · exact D.eval_block_eq y r hr x (extend fun r => x r.1) (by simp [extend, hrFree])
          · have hrFix : D.IsYFixed y r := by
              simp only [FreeY, Finset.mem_compl, FixY, Finset.mem_filter, Finset.mem_univ,
                true_and, not_not] at hrFree
              exact hrFree
            have h1 := D.eval_block_eq y r hr x (fun _ => x r) rfl
            have h2 := D.eval_block_eq y r hr (extend fun r => x r.1) (fun _ => false)
              (by simp [extend, hrFree])
            rw [h1, h2]
            change D.blockOut y r (x r) j = D.blockOut y r false j
            cases x r
            · rfl
            · exact (hrFix j hr).symm
        · push Not at hj
          exact D.eval_outside_eq y hj _ _
    have himg : ((Finset.univ : Finset (Fin D.s → Bool)).image fun x => f (D.combine x y)) ⊆
        (Finset.univ : Finset ({r : Fin D.s // r ∈ FreeY} → Bool)).image
          fun v => f (D.combine (extend v) y) := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨fun r => x r.1, Finset.mem_univ _, (hfactor x).symm⟩
    calc ((Finset.univ : Finset (Fin D.s → Bool)).image fun x => f (D.combine x y)).card
        ≤ ((Finset.univ : Finset ({r : Fin D.s // r ∈ FreeY} → Bool)).image
            fun v => f (D.combine (extend v) y)).card := Finset.card_le_card himg
      _ ≤ (Finset.univ : Finset ({r : Fin D.s // r ∈ FreeY} → Bool)).card := Finset.card_image_le
      _ = 2 ^ FreeY.card := by simp [Fintype.card_bool]
      _ ≤ 2 ^ (D.s - N_F) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY_card : Fintype.card ({k : Fin ℓ // k ∉ D.xSet} → Bool) = 2 ^ (ℓ - D.s) := by
    have hcard : D.xSet.card = D.s := by
      simp [BlockDecomposition.xSet, Finset.card_image_of_injective _ D.xIdx.injective]
    have hc : Fintype.card {k : Fin ℓ // k ∉ D.xSet} = ℓ - D.s := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard]
    simp [Fintype.card_bool, hc]
  calc (D.testTF N_F).card
      ≤ (GoodY.biUnion fun y =>
          (Finset.univ : Finset (Fin D.s → Bool)).image fun x => f (D.combine x y)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ y ∈ GoodY,
          ((Finset.univ : Finset (Fin D.s → Bool)).image fun x => f (D.combine x y)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ GoodY, 2 ^ (D.s - N_F) := Finset.sum_le_sum hper_y
    _ = GoodY.card * 2 ^ (D.s - N_F) := by simp
    _ ≤ Fintype.card ({k : Fin ℓ // k ∉ D.xSet} → Bool) * 2 ^ (D.s - N_F) :=
        Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ = 2 ^ (ℓ - D.s) * 2 ^ (D.s - N_F) := by rw [hY_card]
    _ = 2 ^ (ℓ - N_F) := by rw [← pow_add, show ℓ - D.s + (D.s - N_F) = ℓ - N_F by omega]

/-- Probability that `targetDist h` lands in `T_0` (via multiplicative Chernoff on disjoint
blocks). -/
theorem prob_targetDist_testT0_le (h : (Fin n → Bool) → Bool) (N₀ : ℕ)
    (hN₀ : (N₀ : ℝ) ≤ (1 / 2 : ℝ) * (D.s : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d)) :
    ((targetDist h).toOuterMeasure (D.testT0 N₀ : Set (Fin (n + 1) → Bool))).toReal ≤
      Real.exp (-(D.s : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) / 8) := by
  classical
  -- Push forward Uniform({0, 1}^n) to the product over blocks
  let blkType (r : Fin D.s) := {j : Fin n // j ∈ D.blocks r} → Bool
  let πBlk : PMF (∀ r : Fin D.s, blkType r) :=
    Cslib.Probability.PMF.pi fun r => uniformOfFintype (blkType r)
  let proj (x : Fin n → Bool) : ∀ r : Fin D.s, blkType r := fun r j => x j.1
  have hproj_eq : (uniformOfFintype (Fin n → Bool)).map proj = πBlk := by
    let UnionBlocks : Finset (Fin n) := Finset.univ.biUnion D.blocks
    let splitU : (Fin n → Bool) ≃
        (∀ r : Fin D.s, blkType r) × ({j : Fin n // j ∉ UnionBlocks} → Bool) :=
      { toFun := fun x => (proj x, fun j => x j.1)
        invFun := fun p j =>
          if hj : j ∈ UnionBlocks then
            let r := Classical.choose (Finset.mem_biUnion.mp hj)
            p.1 r ⟨j, (Classical.choose_spec (Finset.mem_biUnion.mp hj)).2⟩
          else p.2 ⟨j, hj⟩
        left_inv := fun x => by
          funext j
          by_cases hj : j ∈ UnionBlocks
          · simp [hj, proj]
          · simp [hj]
        right_inv := fun p => by
          ext r j
          · have hjU : j.1 ∈ UnionBlocks :=
              Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, j.2⟩
            simp only [proj, dite_eq_left hjU]
            have hr_eq : Classical.choose (Finset.mem_biUnion.mp hjU) = r := by
              by_contra hne
              exact Finset.disjoint_left.mp (D.blocks_disjoint hne)
                (Classical.choose_spec (Finset.mem_biUnion.mp hjU)).2 j.2
            have hval : ∀ (r₁ r₂ : Fin D.s) (h₁ : j.1 ∈ D.blocks r₁) (h₂ : j.1 ∈ D.blocks r₂),
                r₁ = r₂ → p.1 r₁ ⟨j.1, h₁⟩ = p.1 r₂ ⟨j.1, h₂⟩ := by
              rintro r₁ _ h₁ h₂ rfl; rfl
            exact hval _ _ _ _ hr_eq
          · simp [r.2] }
    ext y
    rw [PMF.map_apply, tsum_fintype, ← Equiv.sum_comp splitU.symm, Fintype.sum_prod_type]
    have hsplit_proj : ∀ (a : ∀ r : Fin D.s, blkType r) (b : {j : Fin n // j ∉ UnionBlocks} → Bool),
        proj (splitU.symm (a, b)) = a := fun a b => by
      have := congrArg Prod.fst (splitU.apply_symm_apply (a, b))
      exact this
    simp_rw [hsplit_proj]
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, πBlk, Cslib.Probability.PMF.pi_apply]
      have hcard_prod : Fintype.card (Fin n → Bool) =
          (∏ r : Fin D.s, Fintype.card (blkType r)) *
            Fintype.card ({j : Fin n // j ∉ UnionBlocks} → Bool) := by
        rw [← Fintype.card_pi, ← Fintype.card_prod]
        exact Fintype.card_congr splitU
      have hne1 : ((∏ r : Fin D.s, Fintype.card (blkType r) : ℕ) : ENNReal) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => Fintype.card_ne_zero)
      have hne2 : (Fintype.card ({j : Fin n // j ∉ UnionBlocks} → Bool) : ENNReal) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hcard_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl hne1)
        (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
        mul_comm ((Fintype.card ({j : Fin n // j ∉ UnionBlocks} → Bool) : ENNReal)),
        mul_assoc, ENNReal.mul_inv_cancel hne2 (ENNReal.natCast_ne_top _),
        mul_one, Nat.cast_prod,
        ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top _))]
    · intro a _ hay; simp [hay.symm]
    · intro hc; exact absurd (Finset.mem_univ y) hc
  -- Express targetDist probability of T_0 via πBlk
  let score (r : Fin D.s) (v : blkType r) : ℝ :=
    if ∀ j : {j : Fin n // j ∈ D.blocks r}, v j = false then 1 else 0
  have hT0_eq : ((targetDist h).toOuterMeasure (D.testT0 N₀ : Set (Fin (n + 1) → Bool))).toReal =
      (πBlk.toOuterMeasure {y | ∑ r : Fin D.s, score r (y r) ≤ (N₀ : ℝ)}).toReal := by
    rw [targetDist_eq, PMF.toOuterMeasure_map_apply, ← hproj_eq,
      PMF.toOuterMeasure_map_apply]
    congr 2
    ext x
    simp only [Set.mem_preimage, Finset.mem_coe, BlockDecomposition.testT0, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.snoc_castSucc, Set.mem_ofPred_eq]
    have hsum : ∑ r : Fin D.s, score r (proj x r) =
        ((Finset.univ.filter fun r : Fin D.s => ∀ j ∈ D.blocks r, x j = false).card : ℝ) := by
      simp only [score, proj, Finset.sum_boole]
      congr 2
      ext r
      simp
    rw [hsum]
    exact_mod_cast Iff.rfl
  rw [hT0_eq]
  -- Apply multiplicative Chernoff lower tail with μ = D.s * (2⁻¹)^(4 d) and δ = 1/2
  set μ : ℝ := (D.s : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d)
  have hmean : μ ≤ ∑ r : Fin D.s, ∑ v : blkType r,
      (uniformOfFintype (blkType r) v).toReal * score r v := by
    have hper : ∀ r : Fin D.s, (2 : ℝ)⁻¹ ^ (4 * d) ≤
        ∑ v : blkType r, (uniformOfFintype (blkType r) v).toReal * score r v := by
      intro r
      have hsingle : ∑ v : blkType r, (uniformOfFintype (blkType r) v).toReal * score r v =
          (2 : ℝ)⁻¹ ^ (D.blocks r).card := by
        rw [Finset.sum_eq_single (fun _ => false)]
        · simp [score, uniformOfFintype_apply, blkType, ENNReal.toReal_inv, inv_pow]
        · intro v _ hv
          have hnot : ¬ ∀ j : {j : Fin n // j ∈ D.blocks r}, v j = false := fun hall =>
            hv (funext hall)
          simp only [score, hnot, ↓reduceIte, mul_zero]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [hsingle]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (D.blocks_card_le r)
    calc μ = ∑ _r : Fin D.s, (2 : ℝ)⁻¹ ^ (4 * d) := by simp [μ]
      _ ≤ _ := Finset.sum_le_sum fun r _ => hper r
  have hscore_range : ∀ r v, v ∈ (uniformOfFintype (blkType r)).support →
      score r v ∈ Set.Icc (0 : ℝ) 1 := by
    intro r v _; unfold score; split_ifs <;> simp
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
    (fun r => uniformOfFintype (blkType r)) score hscore_range hmean (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsub : {y : ∀ r : Fin D.s, blkType r | ∑ r : Fin D.s, score r (y r) ≤ (N₀ : ℝ)} ⊆
      {y : ∀ r : Fin D.s, blkType r | ∑ r : Fin D.s, score r (y r) ≤ (1 - 1 / 2) * μ} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    simp only [μ]
    linarith [hN₀]
  have hmono : (πBlk.toOuterMeasure {y | ∑ r : Fin D.s, score r (y r) ≤ (N₀ : ℝ)}).toReal ≤
      (πBlk.toOuterMeasure {y | ∑ r : Fin D.s, score r (y r) ≤ (1 - 1 / 2) * μ}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y ∈ {y : ∀ r : Fin D.s, blkType r | ∑ r : Fin D.s, score r (y r) ≤ (N₀ : ℝ)}
    · have hym := hsub hy
      simp only [hy, hym, ↓reduceIte, le_refl]
    · simp only [hy, ↓reduceIte]
      split_ifs <;> positivity
  refine hmono.trans (hch.trans_eq ?_)
  congr 1; simp only [μ]; ring

/-- Claim 6.7 (`claim:mmp_fail_stat_test`): explicit upper bound on
`Pr[(X, majmod_p(X) ⊕ parity(X)) ∈ T]`. -/
theorem claim_mmp_fail_stat_test (p N₀ N_F : ℕ) (hNF : N_F ≤ D.s)
    (hN₀ : (N₀ : ℝ) ≤ (1 / 2 : ℝ) * (D.s : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d)) :
    ((targetDist (majmodParity p)).toOuterMeasure
        (D.testT p N₀ N_F : Set (Fin (n + 1) → Bool))).toReal ≤
      (2 : ℝ) ^ (ℓ - N_F) / (2 : ℝ) ^ n + Real.exp (-(D.s : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) / 8) := by
  classical
  let μ := targetDist (majmodParity p (n := n))
  have hunion : (μ.toOuterMeasure (D.testT p N₀ N_F : Set (Fin (n + 1) → Bool))).toReal ≤
      (μ.toOuterMeasure (D.testT0 N₀ : Set (Fin (n + 1) → Bool))).toReal +
      (μ.toOuterMeasure (D.testTF N_F : Set (Fin (n + 1) → Bool))).toReal +
      (μ.toOuterMeasure (testTS p n : Set (Fin (n + 1) → Bool))).toReal := by
    simp_rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    simp only [Finset.mem_coe, BlockDecomposition.testT, Finset.mem_union]
    by_cases h1 : z ∈ D.testT0 N₀ <;> by_cases h2 : z ∈ D.testTF N_F <;>
      by_cases h3 : z ∈ testTS p n <;> simp [h1, h2, h3]
  have hTS : (μ.toOuterMeasure (testTS p n : Set (Fin (n + 1) → Bool))).toReal = 0 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_eq_zero fun z _ => ?_
    split_ifs with hz
    · simp only [Finset.mem_coe, testTS, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [μ, targetDist_apply, hz]
    · rfl
  have hTF : (μ.toOuterMeasure (D.testTF N_F : Set (Fin (n + 1) → Bool))).toReal ≤
      (2 : ℝ) ^ (ℓ - N_F) / (2 : ℝ) ^ n := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hsum_eq : (∑ a : Fin (n + 1) → Bool,
          @ite ℝ (a ∈ (D.testTF N_F : Set _)) (Classical.propDecidable _) (μ a).toReal 0) =
        ∑ a ∈ D.testTF N_F, (μ a).toReal := by
      have hfilt : D.testTF N_F = Finset.univ.filter (· ∈ D.testTF N_F) := by ext z; simp
      conv_rhs => rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ D.testTF N_F <;> simp [ha]
    rw [hsum_eq]
    refine (targetDist_support_card (majmodParity p) (D.testTF N_F)).trans ?_
    have hcard : ((D.testTF N_F).card : ℝ) ≤ (2 : ℝ) ^ (ℓ - N_F) := by
      exact_mod_cast card_testTF_le D N_F hNF
    exact div_le_div_of_nonneg_right hcard (by positivity)
  have hT0 := prob_targetDist_testT0_le D (majmodParity p) N₀ hN₀
  linarith

end StatisticalTest

/-! ### Explicit and asymptotic forms of Theorem 6.1 (`thm:classical_LB_with_GHZ`) -/

/-- Explicit non-asymptotic form of Theorem 6.1: for any `d`-local function `f` and valid
parameters `N_F, N_0`, the TVD from `(X, majmod_p(X) ⊕ parity(X))` satisfies the closed-form lower
bound. -/
theorem thm_classical_LB_with_GHZ_explicit {ℓ n d p N₀ N_F : ℕ}
    (hp : Nat.Prime p) (hodd : p % 2 = 1) (hdp : 4 * d < p) (hN : N_F + 2 ≤ N₀)
    (f : (Fin ℓ → Bool) → Fin (n + 1) → Bool) (hf : IsLocalFunction d f)
    (hNF_s : ∀ s : ℕ, 3 * n ≤ 4 * d + 16 * d ^ 2 * s →
      N_F ≤ s ∧ (N₀ : ℝ) ≤ (1 / 2 : ℝ) * (s : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d)) :
    ∀ sMin : ℕ, (∀ s : ℕ, 3 * n ≤ 4 * d + 16 * d ^ 2 * s → sMin ≤ s) →
    (1 / 2 : ℝ) - (1 + 8 * (d : ℝ)) / (p : ℝ) -
        Real.sqrt p * Real.exp (-(((N₀ - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) -
        (2 : ℝ) ^ (ℓ - N_F) / (2 : ℝ) ^ n -
        Real.exp (-(sMin : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) / 8) ≤
      tvd ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist (majmodParity p)) := by
  intro sMin hsMin
  rcases lem_viola_block_decomposition f hf with ⟨S, hS, hdep⟩ | ⟨D, hDs⟩
  · have hhalf := tvd_ge_half_of_dep_subset_card_lt f (majmodParity p) S hS hdep
    have h1 : (0 : ℝ) ≤ (1 + 8 * (d : ℝ)) / (p : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ Real.sqrt p *
        Real.exp (-(((N₀ - N_F) / 2 - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) := by positivity
    have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (ℓ - N_F) / (2 : ℝ) ^ n := by positivity
    have h4 : (0 : ℝ) ≤ Real.exp (-(sMin : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) / 8) := by positivity
    linarith
  · obtain ⟨hNF, hN₀⟩ := hNF_s D.s hDs
    have hpass := claim_f_passes D hp hodd hdp hN
    have hfail := claim_mmp_fail_stat_test D p N₀ N_F hNF hN₀
    have htvd := abs_toOuterMeasure_sub_le_tvd
      ((uniformOfFintype (Fin ℓ → Bool)).map f) (targetDist (majmodParity p))
      (D.testT p N₀ N_F : Set (Fin (n + 1) → Bool))
    have hs_le : (sMin : ℝ) ≤ (D.s : ℝ) := by exact_mod_cast hsMin D.s hDs
    have hexp_le : Real.exp (-(D.s : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) / 8) ≤
        Real.exp (-(sMin : ℝ) * (2 : ℝ)⁻¹ ^ (4 * d) / 8) := by
      apply Real.exp_le_exp.mpr
      have hfac : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (4 * d) / 8 := by positivity
      nlinarith
    have hsub := (le_abs_self _).trans htvd
    linarith

/-- Helper: `log x ≤ x ^ η / η` for `x > 0` and `η > 0`. -/
theorem real_log_le_rpow_div {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ x ^ η / η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)).trans (by linarith)
  rw [Real.log_rpow hx] at h1
  exact (le_div_iff₀' hη).mpr h1

/-- Helper: `exp (-y) ≤ 1 / y` for `y > 0`. -/
theorem real_exp_neg_le_inv {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 1 / y := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])

/-- Helper: `exp (-y) ≤ k! / y ^ k` for `y > 0` and any `k : ℕ`. -/
theorem real_exp_neg_le_factorial_div_pow {y : ℝ} (hy : 0 < y) (k : ℕ) :
    Real.exp (-y) ≤ (Nat.factorial k : ℝ) / y ^ k := by
  have h1 : y ^ k / (Nat.factorial k : ℝ) ≤ Real.exp y :=
    Real.pow_div_factorial_le_exp y hy.le k
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpow : (0 : ℝ) < y ^ k := pow_pos hy k
  rw [Real.exp_neg, div_eq_mul_inv, le_mul_inv_iff₀ hpow]
  rw [div_le_iff₀ hfac] at h1
  have hexp : (0 : ℝ) < Real.exp y := Real.exp_pos y
  have h2 : (Real.exp y)⁻¹ * y ^ k * Real.exp y = y ^ k := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hexp.le)]

/-- Helper: `n ^ γ ≥ M` holds eventually for `n : ℕ` whenever `γ > 0`. -/
theorem eventually_rpow_ge {γ : ℝ} (hγ : 0 < γ) (M : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, M ≤ (n : ℝ) ^ γ :=
  ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop M)

end Papers.arxiv_2301_00995
