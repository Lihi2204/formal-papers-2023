module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Ioan Todinca,
   "On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model",
   arXiv:2304.02360, https://arxiv.org/abs/2304.02360. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02360.ThresholdAlgo
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Lower-Bound Construction and Binomial Congestion Tail Bounds

This module provides the shared combinatorial and probabilistic infrastructure for Section 3,
Appendix A (Lemma 2 and Lemma 3, `k ≥ 7`), and Appendix B (`k = 6`, Theorem 1) of Fraigniaud,
Luce, and Todinca (`arXiv:2304.02360`):
* exact Binomial law and exponential upper/lower tail bounds for the number of well-colored paths
  among `D` pairwise vertex-disjoint paths under uniform `q`-coloring;
* the unified parameterized lower-bound graph `baseLowerGraph k hk Idx E L`, specializing to
  `G_k(N)` when `E` is complete bipartite `K_{N,N}` (`k ≥ 7`) and to `G_6(d)` when `E` is the
  `C_4`-free `d`-regular affine-plane incidence graph (`k = 6`);
* the involutive symmetry automorphism `baseLowerGraphSwap` swapping `S ∪ {u_0}` and
  `W ∪ {u_{k - 3}}`;
* the unified uniqueness proof `baseLowerGraph_unique_cycle` covering both `k ≥ 7` and `k = 6`
  (assuming `C_4`-freeness of `E`);
* a 1-Lipschitz distance-potential proof showing that for every threshold schedule `T` and every
  source `s = s^p`, the congestion at `u_{k - 3}` is at least the Binomial path-hit count `X`,
  yielding an unconditional upper bound on `color-BFS` detection probability over all colorings.

## Main definitions

* `Papers.arxiv_2304_02360.LowerV`: vertex type of `baseLowerGraph`.
* `Papers.arxiv_2304_02360.baseLowerGraph`: parameterized lower-bound graph (`k ≥ 6`).
* `Papers.arxiv_2304_02360.baseLowerCycle`: the planted `2k`-cycle `C*`.
* `Papers.arxiv_2304_02360.baseLowerGraphSwap`: involutive graph automorphism swapping
  `S ∪ {u_0}` and `W ∪ {u_{k - 3}}`.

## Main results

* `Papers.arxiv_2304_02360.uniform_binomial_exact`,
  `Papers.arxiv_2304_02360.uniform_binomial_tail_le`,
  `Papers.arxiv_2304_02360.uniform_binomial_zero_eq`: exact Binomial PMF and tail bounds.
* `Papers.arxiv_2304_02360.card_lowerV`, `Papers.arxiv_2304_02360.baseLowerGraph_deg_u0`,
  `Papers.arxiv_2304_02360.baseLowerGraph_deg_u_ksub3`,
  `Papers.arxiv_2304_02360.baseLowerGraph_deg_wMid_zero`: exact vertex counts and degrees.
-/

namespace Papers.arxiv_2304_02360

open Cslib.Probability

public section

/-! ### Exact Binomial law and tail bounds for disjoint color-coded paths -/

section BinomialBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of indices `a : Fin D` whose vertex set `P a` matches `target` under `col`. -/
def hitCount {q D : ℕ} (P : Fin D → Finset V) (target : V → Fin q) (col : V → Fin q) : ℕ :=
  (Finset.univ.filter fun a : Fin D ↦ ∀ v ∈ P a, col v = target v).card

lemma hitCount_eq {q D : ℕ} (P : Fin D → Finset V) (target : V → Fin q) (col : V → Fin q) :
    hitCount P target col =
      (Finset.univ.filter fun a : Fin D ↦ ∀ v ∈ P a, col v = target v).card := by
  rfl

/-- Exact count of `q`-colorings matching `target` on `P a` for precisely the indices `a ∈ A`. -/
lemma card_exact_hit_set {q D L : ℕ}
    (P : Fin D → Finset V)
    (hdisj : Pairwise fun a b ↦ Disjoint (P a) (P b))
    (hcard : ∀ a : Fin D, (P a).card = L)
    (target : V → Fin q) (A : Finset (Fin D)) :
    (Finset.univ.filter fun col : V → Fin q ↦
      (Finset.univ.filter fun a : Fin D ↦ ∀ v ∈ P a, col v = target v) = A).card =
      (q ^ L - 1) ^ (D - A.card) * q ^ (Fintype.card V - D * L) := by
  classical
  let U : Finset V := Finset.univ.biUnion P
  have hU_card : U.card = D * L := by
    rw [Finset.card_biUnion (fun a _ b _ hab ↦ hdisj hab)]
    simp [hcard]
  have hmemU : ∀ v : V, v ∈ U ↔ ∃ a : Fin D, v ∈ P a := by
    intro v; simp [U]
  have huniq : ∀ {v : V} {a b : Fin D}, v ∈ P a → v ∈ P b → a = b := by
    intro v a b ha hb
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) ha hb
  let Out := {v : V // v ∉ U} → Fin q
  let Miss (a : {a : Fin D // a ∉ A}) :=
    {g : {v : V // v ∈ P a.1} → Fin q // ∃ v, g v ≠ target v.1}
  let e : {col : V → Fin q //
      (Finset.univ.filter fun a : Fin D ↦ ∀ v ∈ P a, col v = target v) = A} ≃
      (Out × ∀ a : {a : Fin D // a ∉ A}, Miss a) :=
    { toFun := fun ⟨col, hcol⟩ ↦
        (fun x ↦ col x.1, fun a ↦ ⟨fun x ↦ col x.1, by
          by_contra hall
          push Not at hall
          have ha1 : a.1 ∈ Finset.univ.filter (fun b : Fin D ↦ ∀ v ∈ P b, col v = target v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ hall ⟨v, hv⟩⟩
          exact a.2 (hcol ▸ ha1)⟩)
      invFun := fun ⟨gOut, gMiss⟩ ↦
        ⟨fun v ↦
          if h : v ∈ U then
            let a := Classical.choose ((hmemU v).mp h)
            if ha : a ∈ A then target v
            else (gMiss ⟨a, ha⟩).1 ⟨v, Classical.choose_spec ((hmemU v).mp h)⟩
          else gOut ⟨v, h⟩, by
          have hmiss_eq : ∀ {a₁ a₂ : Fin D} (h₁ : a₁ ∉ A) (h₂ : a₂ ∉ A)
              (v : V) (hv₁ : v ∈ P a₁) (hv₂ : v ∈ P a₂), a₁ = a₂ →
              (gMiss ⟨a₁, h₁⟩).1 ⟨v, hv₁⟩ = (gMiss ⟨a₂, h₂⟩).1 ⟨v, hv₂⟩ := by
            rintro a₁ _ h₁ h₂ v hv₁ hv₂ rfl; rfl
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hall
            by_contra ha
            obtain ⟨⟨v, hv⟩, hne⟩ := (gMiss ⟨a, ha⟩).2
            have hvU : v ∈ U := (hmemU v).mpr ⟨a, hv⟩
            have hch : Classical.choose ((hmemU v).mp hvU) = a :=
              huniq (Classical.choose_spec ((hmemU v).mp hvU)) hv
            have hval := hall v hv
            simp only [hvU, ↓reduceDIte] at hval
            have ha' : Classical.choose ((hmemU v).mp hvU) ∉ A := by rwa [hch]
            simp only [ha', ↓reduceDIte] at hval
            have hcast := hmiss_eq ha' ha v (Classical.choose_spec ((hmemU v).mp hvU)) hv hch
            exact hne (hcast.symm.trans hval)
          · intro ha v hv
            have hvU : v ∈ U := (hmemU v).mpr ⟨a, hv⟩
            have hch : Classical.choose ((hmemU v).mp hvU) = a :=
              huniq (Classical.choose_spec ((hmemU v).mp hvU)) hv
            have ha' : Classical.choose ((hmemU v).mp hvU) ∈ A := by rwa [hch]
            simp only [hvU, ↓reduceDIte, ha']⟩
      left_inv := fun ⟨col, hcol⟩ ↦ by
        apply Subtype.ext
        funext v
        by_cases hv : v ∈ U
        · simp only [hv, ↓reduceDIte]
          set a := Classical.choose ((hmemU v).mp hv)
          have hva : v ∈ P a := Classical.choose_spec ((hmemU v).mp hv)
          by_cases ha : a ∈ A
          · simp only [ha, ↓reduceDIte]
            rw [← hcol] at ha
            exact ((Finset.mem_filter.mp ha).2 v hva).symm
          · simp only [ha, ↓reduceDIte]
        · simp only [hv, ↓reduceDIte]
      right_inv := fun ⟨gOut, gMiss⟩ ↦ by
        have hmiss_eq : ∀ {a₁ a₂ : Fin D} (h₁ : a₁ ∉ A) (h₂ : a₂ ∉ A)
            (v : V) (hv₁ : v ∈ P a₁) (hv₂ : v ∈ P a₂), a₁ = a₂ →
            (gMiss ⟨a₁, h₁⟩).1 ⟨v, hv₁⟩ = (gMiss ⟨a₂, h₂⟩).1 ⟨v, hv₂⟩ := by
          rintro a₁ _ h₁ h₂ v hv₁ hv₂ rfl; rfl
        apply Prod.ext
        · funext ⟨v, hv⟩
          simp only [hv, ↓reduceDIte]
        · funext ⟨a, ha⟩
          apply Subtype.ext
          funext ⟨v, hv⟩
          have hvU : v ∈ U := (hmemU v).mpr ⟨a, hv⟩
          have hch : Classical.choose ((hmemU v).mp hvU) = a :=
            huniq (Classical.choose_spec ((hmemU v).mp hvU)) hv
          have ha' : Classical.choose ((hmemU v).mp hvU) ∉ A := by rwa [hch]
          simp only [hvU, ↓reduceDIte, ha']
          exact hmiss_eq ha' ha v (Classical.choose_spec ((hmemU v).mp hvU)) hv hch }
  have hOut : Fintype.card Out = q ^ (Fintype.card V - D * L) := by
    simp only [Out, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_coe, hU_card]
  have hMiss : ∀ a : {a : Fin D // a ∉ A}, Fintype.card (Miss a) = q ^ L - 1 := fun a ↦ by
    let tFun : {v : V // v ∈ P a.1} → Fin q := fun v ↦ target v.1
    have hpred : ∀ g : {v : V // v ∈ P a.1} → Fin q, (∃ v, g v ≠ target v.1) ↔ g ≠ tFun :=
      fun g ↦ by simp [tFun, funext_iff]
    have hcard_all : Fintype.card ({v : V // v ∈ P a.1} → Fin q) = q ^ L := by
      simp [Fintype.card_fin, hcard a.1]
    have hcard_miss : Fintype.card (Miss a) =
        (Finset.univ.erase tFun).card := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
      · intro x _
        exact Finset.mem_erase.mpr ⟨(hpred x.1).mp x.2, Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro g hg
        exact ⟨⟨g, (hpred g).mpr (Finset.mem_erase.mp hg).1⟩, Finset.mem_univ _, rfl⟩
    rw [hcard_miss, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_all]
  have hcard_compl : Fintype.card {a : Fin D // a ∉ A} = D - A.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, hOut, Fintype.card_pi]
  simp only [hMiss, Finset.prod_const, Finset.card_univ, hcard_compl, mul_comm]

/-- Exact Binomial probability mass for `hitCount P target col = t` under uniform `q`-coloring. -/
theorem uniform_binomial_exact {q D L : ℕ} [NeZero q] (hq : 1 ≤ q)
    (P : Fin D → Finset V)
    (hdisj : Pairwise fun a b ↦ Disjoint (P a) (P b))
    (hcard : ∀ a : Fin D, (P a).card = L)
    (target : V → Fin q) (t : ℕ) :
    ((PMF.uniformOfFintype (V → Fin q)).toOuterMeasure
        {col | hitCount P target col = t}).toReal =
      (D.choose t : ℝ) * (((q : ℝ)⁻¹) ^ L) ^ t * (1 - ((q : ℝ)⁻¹) ^ L) ^ (D - t) := by
  classical
  let U : Finset V := Finset.univ.biUnion P
  have hDL_le : D * L ≤ Fintype.card V := by
    have hU : U.card = D * L := by
      rw [Finset.card_biUnion (fun a _ b _ hab ↦ hdisj hab)]; simp [hcard]
    rw [← hU]
    exact Finset.card_le_univ U
  have hprob : ((PMF.uniformOfFintype (V → Fin q)).toOuterMeasure
        {col | hitCount P target col = t}).toReal =
      ((Finset.univ.filter fun col : V → Fin q ↦ hitCount P target col = t).card : ℝ) /
        ((q : ℝ) ^ Fintype.card V) := by
    rw [PMF.toOuterMeasure_apply_toReal]
    trans ∑ col ∈ Finset.univ.filter fun col : V → Fin q ↦ hitCount P target col = t,
        ((q : ℝ) ^ Fintype.card V)⁻¹
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      by_cases hc : hitCount P target col = t
      · simp [hc, PMF.uniformOfFintype_apply, Fintype.card_fin]
      · simp [hc]
    · rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hprob]
  let subsets := (Finset.univ : Finset (Fin D)).powersetCard t
  have hpart : (Finset.univ.filter fun col : V → Fin q ↦ hitCount P target col = t) =
      subsets.biUnion fun A ↦ Finset.univ.filter fun col : V → Fin q ↦
        (Finset.univ.filter fun a : Fin D ↦ ∀ v ∈ P a, col v = target v) = A := by
    ext col
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨Finset.univ.filter fun a : Fin D ↦ ∀ v ∈ P a, col v = target v, ?_, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · rintro ⟨A, hA, hcol⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      have hAcard := (Finset.mem_powersetCard.mp hA).2
      have hAeq := (Finset.mem_filter.mp hcol).2
      rw [hitCount, hAeq, hAcard]
  have hdisj_sub : Set.PairwiseDisjoint (subsets : Set (Finset (Fin D)))
      (fun A ↦ Finset.univ.filter fun col : V → Fin q ↦
        (Finset.univ.filter fun a : Fin D ↦ ∀ v ∈ P a, col v = target v) = A) := by
    intro A₁ _ A₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro col h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Finset.card_biUnion hdisj_sub]
  have heach : ∀ A ∈ subsets,
      (Finset.univ.filter fun col : V → Fin q ↦
        (Finset.univ.filter fun a : Fin D ↦ ∀ v ∈ P a, col v = target v) = A).card =
      (q ^ L - 1) ^ (D - t) * q ^ (Fintype.card V - D * L) := fun A hA ↦ by
    rw [card_exact_hit_set P hdisj hcard target A, (Finset.mem_powersetCard.mp hA).2]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hsub_card : subsets.card = D.choose t := by
    simp [subsets, Finset.card_powersetCard]
  rw [hsub_card]
  by_cases ht : t ≤ D
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hqL_ge1 : 1 ≤ q ^ L := Nat.one_le_pow L q hq
    have hqL_pos : (0 : ℝ) < (q : ℝ) ^ L := pow_pos hq_pos L
    have hcast_sub : ((q ^ L - 1 : ℕ) : ℝ) = (q : ℝ) ^ L - 1 := by
      rw [Nat.cast_sub hqL_ge1, Nat.cast_pow, Nat.cast_one]
    have hsplit : (q : ℝ) ^ Fintype.card V =
        ((q : ℝ) ^ L) ^ t * ((q : ℝ) ^ L) ^ (D - t) * (q : ℝ) ^ (Fintype.card V - D * L) := by
      rw [← pow_add, Nat.add_sub_of_le ht, ← pow_mul, ← pow_add, mul_comm L D,
        Nat.add_sub_of_le hDL_le]
    have h1sub : 1 - ((q : ℝ)⁻¹) ^ L = ((q : ℝ) ^ L - 1) / ((q : ℝ) ^ L) := by
      rw [inv_pow]; field_simp
    have hinvL : ((q : ℝ)⁻¹ ^ L) ^ t = (((q : ℝ) ^ L) ^ t)⁻¹ := by
      rw [inv_pow, inv_pow]
    push_cast
    rw [hcast_sub, hsplit, h1sub, hinvL, div_pow]
    field_simp
  · have hchoose : D.choose t = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hchoose]

/-- Exact probability of zero well-colored paths: `Pr[hitCount = 0] = (1 - q^{-L})^D`. -/
theorem uniform_binomial_zero_eq {q D L : ℕ} [NeZero q] (hq : 1 ≤ q)
    (P : Fin D → Finset V)
    (hdisj : Pairwise fun a b ↦ Disjoint (P a) (P b))
    (hcard : ∀ a : Fin D, (P a).card = L)
    (target : V → Fin q) :
    ((PMF.uniformOfFintype (V → Fin q)).toOuterMeasure
        {col | hitCount P target col = 0}).toReal =
      (1 - ((q : ℝ)⁻¹) ^ L) ^ D := by
  simpa using uniform_binomial_exact hq P hdisj hcard target 0

/-- Exponential upper tail bound for `hitCount ≤ T` when `2 ≤ q`, `1 ≤ L`, and `1 ≤ D`:
`Pr[hitCount ≤ T] ≤ (T + 1) * D^T * (1 - q^{-L})^D`. -/
theorem uniform_binomial_tail_le {q D L : ℕ} [NeZero q] (hq : 2 ≤ q) (hL : 1 ≤ L) (hD : 1 ≤ D)
    (P : Fin D → Finset V)
    (hdisj : Pairwise fun a b ↦ Disjoint (P a) (P b))
    (hcard : ∀ a : Fin D, (P a).card = L)
    (target : V → Fin q) (T : ℕ) :
    ((PMF.uniformOfFintype (V → Fin q)).toOuterMeasure
        {col | hitCount P target col ≤ T}).toReal ≤
      (T + 1 : ℝ) * (D : ℝ) ^ T * (1 - ((q : ℝ)⁻¹) ^ L) ^ D := by
  classical
  have hsum_eq :
      ((PMF.uniformOfFintype (V → Fin q)).toOuterMeasure
        {col | hitCount P target col ≤ T}).toReal =
      ∑ t ∈ Finset.range (T + 1),
        ((PMF.uniformOfFintype (V → Fin q)).toOuterMeasure
          {col | hitCount P target col = t}).toReal := by
    simp only [PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    by_cases hle : hitCount P target col ≤ T
    · have hmem : hitCount P target col ∈ Finset.range (T + 1) :=
        Finset.mem_range.mpr (by omega)
      simp only [hle, ↓reduceIte]
      rw [Finset.sum_eq_single (hitCount P target col)]
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
    · simp only [hle, ↓reduceIte]
      rw [eq_comm, Finset.sum_eq_zero]
      intro t ht
      have hne : hitCount P target col ≠ t := by
        have := Finset.mem_range.mp ht; omega
      simp [hne]
  rw [hsum_eq]
  let r : ℝ := ((q : ℝ)⁻¹) ^ L
  have hr_le_half : r ≤ 1 / 2 := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hinv : (q : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hq2
    have hpow : ((q : ℝ)⁻¹) ^ L ≤ (1 / 2 : ℝ) ^ L := pow_le_pow_left₀ (by positivity) hinv L
    have hhalf : (1 / 2 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hL
    simpa [r] using hpow.trans hhalf
  have hr_le : r ≤ 1 - r := by linarith
  have h1r_nn : 0 ≤ 1 - r := by linarith
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hterm : ∀ t ∈ Finset.range (T + 1),
      ((PMF.uniformOfFintype (V → Fin q)).toOuterMeasure
        {col | hitCount P target col = t}).toReal ≤ (D : ℝ) ^ T * (1 - r) ^ D := by
    intro t ht
    have htT : t ≤ T := by have := Finset.mem_range.mp ht; omega
    rw [uniform_binomial_exact (by omega) P hdisj hcard target t]
    by_cases htD : t ≤ D
    · have hchoose : (D.choose t : ℝ) ≤ (D : ℝ) ^ t :=
        (Nat.choose_le_pow_div t D).trans
          (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos t))
      have hpowD : (D : ℝ) ^ t ≤ (D : ℝ) ^ T := pow_le_pow_right₀ hD_ge1 htT
      have hpowr : r ^ t * (1 - r) ^ (D - t) ≤ (1 - r) ^ D := by
        calc r ^ t * (1 - r) ^ (D - t)
            ≤ (1 - r) ^ t * (1 - r) ^ (D - t) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr_le t)
                (pow_nonneg h1r_nn _)
          _ = (1 - r) ^ (t + (D - t)) := (pow_add _ _ _).symm
          _ = (1 - r) ^ D := by rw [Nat.add_sub_of_le htD]
      calc (D.choose t : ℝ) * r ^ t * (1 - r) ^ (D - t)
          = (D.choose t : ℝ) * (r ^ t * (1 - r) ^ (D - t)) := by ring
        _ ≤ (D : ℝ) ^ T * (1 - r) ^ D :=
            mul_le_mul (hchoose.trans hpowD) hpowr (by positivity) (by positivity)
    · have hch0 : D.choose t = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, Nat.cast_zero, zero_mul, zero_mul]
      exact mul_nonneg (by positivity) (pow_nonneg h1r_nn D)
  calc ∑ t ∈ Finset.range (T + 1),
        ((PMF.uniformOfFintype (V → Fin q)).toOuterMeasure
          {col | hitCount P target col = t}).toReal
      ≤ ∑ _t ∈ Finset.range (T + 1), (D : ℝ) ^ T * (1 - r) ^ D := Finset.sum_le_sum hterm
    _ = (T + 1 : ℝ) * (D : ℝ) ^ T * (1 - r) ^ D := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end BinomialBounds

/-! ### Unified lower-bound graph family `baseLowerGraph` (`k ≥ 6`) -/

section BaseLowerGraphDef

/-- Vertex type of the unified lower-bound graph `baseLowerGraph k hk Idx E L` (Section 3 and
Appendices A–B of `arXiv:2304.02360`):
* `u j`: vertices `u_0, …, u_{2k - 1}` of the unique planted `2k`-cycle `C*`;
* `s p`: neighbors of `u_0` (`S`);
* `wLast q`: neighbors of `u_{k - 3}` (`W`);
* `wMid e j`: internal path vertices `w_0^{p,q}, …, w_{k - 5}^{p,q}` for each bipartite edge `e`;
* `v0 e r`, `vLast e r`: `L` private leaves attached to `w_0^{p,q}` and `w_{k - 5}^{p,q}` to make
  them heavy. -/
inductive LowerV (k : ℕ) (Idx : Type) (E : Idx → Idx → Prop) (L : ℕ) : Type
  | u (j : Fin (2 * k))
  | s (p : Idx)
  | wLast (q : Idx)
  | wMid (e : {pq : Idx × Idx // E pq.1 pq.2}) (j : Fin (k - 4))
  | v0 (e : {pq : Idx × Idx // E pq.1 pq.2}) (r : Fin L)
  | vLast (e : {pq : Idx × Idx // E pq.1 pq.2}) (r : Fin L)
  deriving DecidableEq

/-- Explicit equivalence exhibiting `LowerV` as a finite disjoint union of sums/products. -/
def lowerVEquiv (k : ℕ) (Idx : Type) (E : Idx → Idx → Prop) (L : ℕ) :
    LowerV k Idx E L ≃
      Fin (2 * k) ⊕ Idx ⊕ Idx ⊕
        ({pq : Idx × Idx // E pq.1 pq.2} × Fin (k - 4)) ⊕
        ({pq : Idx × Idx // E pq.1 pq.2} × Fin L) ⊕
        ({pq : Idx × Idx // E pq.1 pq.2} × Fin L) where
  toFun
    | .u j => Sum.inl j
    | .s p => Sum.inr (Sum.inl p)
    | .wLast q => Sum.inr (Sum.inr (Sum.inl q))
    | .wMid e j => Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, j))))
    | .v0 e r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, r)))))
    | .vLast e r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (e, r)))))
  invFun
    | Sum.inl j => .u j
    | Sum.inr (Sum.inl p) => .s p
    | Sum.inr (Sum.inr (Sum.inl q)) => .wLast q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, j)))) => .wMid e j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, r))))) => .v0 e r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (e, r))))) => .vLast e r
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with j | p | q | ⟨e, j⟩ | ⟨e, r⟩ | ⟨e, r⟩ <;> rfl

noncomputable instance instFintypeLowerV {k : ℕ} {Idx : Type} [Fintype Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ} :
    Fintype (LowerV k Idx E L) :=
  Fintype.ofEquiv _ (lowerVEquiv k Idx E L).symm

instance instNonemptyLowerV {k : ℕ} [NeZero (2 * k)] {Idx : Type} {E : Idx → Idx → Prop} {L : ℕ} :
    Nonempty (LowerV k Idx E L) :=
  ⟨.u ⟨0, Nat.pos_of_ne_zero (NeZero.ne (2 * k))⟩⟩

lemma card_lowerV (k : ℕ) (Idx : Type) [Fintype Idx] (E : Idx → Idx → Prop) [DecidableRel E]
    (L : ℕ) :
    Fintype.card (LowerV k Idx E L) =
      2 * k + 2 * Fintype.card Idx +
        Fintype.card {pq : Idx × Idx // E pq.1 pq.2} * (k - 4 + 2 * L) := by
  rw [Fintype.card_congr (lowerVEquiv k Idx E L)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Directed adjacency helper for `baseLowerGraph`. -/
@[expose] def baseLowerAdjHalf (k : ℕ) (_hk : 6 ≤ k) {Idx : Type} {E : Idx → Idx → Prop} {L : ℕ} :
    LowerV k Idx E L → LowerV k Idx E L → Prop
  | .u j₁, .u j₂ => (SimpleGraph.cycleGraph (2 * k)).Adj j₁ j₂
  | .u j, .s _ => j.val = 0
  | .u j, .wLast _ => j.val = k - 3
  | .s p, .wMid e j => e.1.1 = p ∧ j.val = 0
  | .wMid e₁ j₁, .wMid e₂ j₂ => e₁ = e₂ ∧ j₁.val + 1 = j₂.val
  | .wMid e j, .wLast q => e.1.2 = q ∧ j.val = k - 5
  | .wMid e₁ j, .v0 e₂ _ => e₁ = e₂ ∧ j.val = 0
  | .wMid e₁ j, .vLast e₂ _ => e₁ = e₂ ∧ j.val = k - 5
  | _, _ => False

lemma baseLowerAdjHalf_u_u {k : ℕ} {hk : 6 ≤ k} {Idx : Type} {E : Idx → Idx → Prop} {L : ℕ}
    (j₁ j₂ : Fin (2 * k)) :
    baseLowerAdjHalf k hk (Idx := Idx) (E := E) (L := L) (.u j₁) (.u j₂) ↔
      (SimpleGraph.cycleGraph (2 * k)).Adj j₁ j₂ :=
  Iff.rfl

lemma baseLowerAdjHalf_u_s {k : ℕ} {hk : 6 ≤ k} {Idx : Type} {E : Idx → Idx → Prop} {L : ℕ}
    (j : Fin (2 * k)) (p : Idx) :
    baseLowerAdjHalf k hk (E := E) (L := L) (.u j) (.s p) ↔ j.val = 0 :=
  Iff.rfl

lemma baseLowerAdjHalf_u_wLast {k : ℕ} {hk : 6 ≤ k} {Idx : Type} {E : Idx → Idx → Prop} {L : ℕ}
    (j : Fin (2 * k)) (q : Idx) :
    baseLowerAdjHalf k hk (E := E) (L := L) (.u j) (.wLast q) ↔ j.val = k - 3 :=
  Iff.rfl

/-- Parameterized lower-bound simple graph `baseLowerGraph k hk Idx E L` (`k ≥ 6`). -/
def baseLowerGraph (k : ℕ) (hk : 6 ≤ k) (Idx : Type) (E : Idx → Idx → Prop) (L : ℕ) :
    SimpleGraph (LowerV k Idx E L) where
  Adj x y := baseLowerAdjHalf k hk x y ∨ baseLowerAdjHalf k hk y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | h <;> cases x with
    | u j => exact (SimpleGraph.cycleGraph (2 * k)).loopless.irrefl j h
    | s _ => exact h
    | wLast _ => exact h
    | wMid e j => exact (by omega : j.val + 1 ≠ j.val) h.2
    | v0 _ _ => exact h
    | vLast _ _ => exact h⟩

lemma baseLowerGraph_adj_iff {k : ℕ} {hk : 6 ≤ k} {Idx : Type} {E : Idx → Idx → Prop} {L : ℕ}
    {x y : LowerV k Idx E L} :
    (baseLowerGraph k hk Idx E L).Adj x y ↔
      baseLowerAdjHalf k hk x y ∨ baseLowerAdjHalf k hk y x :=
  Iff.rfl

/-- The planted `2k`-cycle `C* = (u_0, u_1, …, u_{2k - 1})` in `baseLowerGraph`. -/
def baseLowerCycle (k : ℕ) (hk : 6 ≤ k) (Idx : Type) (E : Idx → Idx → Prop) (L : ℕ) :
    SimpleGraph.Copy (SimpleGraph.cycleGraph (2 * k)) (baseLowerGraph k hk Idx E L) where
  toHom :=
    { toFun := LowerV.u
      map_rel' := fun h ↦ Or.inl h }
  injective' := fun _ _ h ↦ by injection h

lemma baseLowerCycle_apply {k : ℕ} {hk : 6 ≤ k} {Idx : Type} {E : Idx → Idx → Prop} {L : ℕ}
    (j : Fin (2 * k)) :
    baseLowerCycle k hk Idx E L j = LowerV.u j := by rfl

/-- Involutive graph automorphism of `baseLowerGraph` swapping `S ∪ {u_0}` and `W ∪ {u_{k - 3}}`
given any involutive anti-automorphism `σ` of the bipartite relation `E`. -/
def baseLowerGraphSwap {k : ℕ} {hk : 6 ≤ k} {Idx : Type} {E : Idx → Idx → Prop} {L : ℕ}
    (σ : Idx ≃ Idx) (hσ_inv : Function.Involutive σ)
    (hσ_E : ∀ p q : Idx, E p q ↔ E (σ q) (σ p)) :
    baseLowerGraph k hk Idx E L ≃g baseLowerGraph k hk Idx E L := by
  have : NeZero (2 * k) := ⟨by omega⟩
  let uSwap : Fin (2 * k) → Fin (2 * k) := fun j ↦ (⟨k - 3, by omega⟩ : Fin (2 * k)) - j
  have huSwap_inv : ∀ j : Fin (2 * k), uSwap (uSwap j) = j := fun j ↦ sub_sub_cancel _ j
  have huSwap_adj : ∀ {j₁ j₂ : Fin (2 * k)},
      (SimpleGraph.cycleGraph (2 * k)).Adj j₁ j₂ ↔
        (SimpleGraph.cycleGraph (2 * k)).Adj (uSwap j₁) (uSwap j₂) := by
    intro j₁ j₂
    simp only [SimpleGraph.cycleGraph_adj', uSwap, sub_sub_sub_cancel_left]
    exact or_comm
  have hu0 : (uSwap ⟨0, by omega⟩).val = k - 3 := by simp [uSwap]
  have huk3 : (uSwap ⟨k - 3, by omega⟩).val = 0 := by simp [uSwap]
  let eSwap : {pq : Idx × Idx // E pq.1 pq.2} → {pq : Idx × Idx // E pq.1 pq.2} :=
    fun ⟨⟨p, q⟩, h⟩ ↦ ⟨(σ q, σ p), (hσ_E p q).mp h⟩
  have heSwap_inv : ∀ e, eSwap (eSwap e) = e := fun ⟨⟨p, q⟩, _⟩ ↦ by
    apply Subtype.ext; exact Prod.ext (hσ_inv p) (hσ_inv q)
  let jSwap : Fin (k - 4) → Fin (k - 4) := fun j ↦ ⟨k - 5 - j.val, by omega⟩
  have hjSwap_inv : ∀ j : Fin (k - 4), jSwap (jSwap j) = j := fun j ↦ by
    ext; dsimp only [jSwap]; omega
  let f : LowerV k Idx E L → LowerV k Idx E L
    | .u j => .u (uSwap j)
    | .s p => .wLast (σ p)
    | .wLast q => .s (σ q)
    | .wMid e j => .wMid (eSwap e) (jSwap j)
    | .v0 e r => .vLast (eSwap e) r
    | .vLast e r => .v0 (eSwap e) r
  have hf_inv : Function.Involutive f := fun x ↦ by
    cases x with
    | u j => exact congrArg LowerV.u (huSwap_inv j)
    | s p => exact congrArg LowerV.s (hσ_inv p)
    | wLast q => exact congrArg LowerV.wLast (hσ_inv q)
    | wMid e j => simp [f, heSwap_inv, hjSwap_inv]
    | v0 e r => simp [f, heSwap_inv]
    | vLast e r => simp [f, heSwap_inv]
  have hf_adj_half : ∀ x y : LowerV k Idx E L,
      baseLowerAdjHalf k hk x y → (baseLowerGraph k hk Idx E L).Adj (f x) (f y) := by
    intro x y h
    match x, y, h with
    | .u j₁, .u j₂, h => exact Or.inl (huSwap_adj.mp h)
    | .u j, .s _, h =>
      have hj : j = ⟨0, by omega⟩ := Fin.ext h
      subst hj
      exact Or.inl hu0
    | .u j, .wLast _, h =>
      have hj : j = ⟨k - 3, by omega⟩ := Fin.ext h
      subst hj
      exact Or.inl huk3
    | .s p, .wMid ⟨⟨p', q'⟩, he⟩ j, ⟨hp, hj0⟩ =>
      dsimp only at hp
      subst hp
      exact Or.inr ⟨rfl, by dsimp only [jSwap]; omega⟩
    | .wMid e₁ j₁, .wMid e₂ j₂, ⟨he, hstep⟩ =>
      subst he
      exact Or.inr ⟨rfl, by dsimp only [jSwap]; omega⟩
    | .wMid ⟨⟨p', q'⟩, he⟩ j, .wLast q, ⟨hq, hj5⟩ =>
      dsimp only at hq
      subst hq
      exact Or.inr ⟨rfl, by dsimp only [jSwap]; omega⟩
    | .wMid e₁ j, .v0 e₂ r, ⟨he, hj0⟩ =>
      subst he
      exact Or.inl ⟨rfl, by dsimp only [jSwap]; omega⟩
    | .wMid e₁ j, .vLast e₂ r, ⟨he, hj5⟩ =>
      subst he
      exact Or.inl ⟨rfl, by dsimp only [jSwap]; omega⟩
  have hf_adj : ∀ {x y}, (baseLowerGraph k hk Idx E L).Adj x y →
      (baseLowerGraph k hk Idx E L).Adj (f x) (f y) := fun h ↦ by
    rcases h with h | h
    · exact hf_adj_half _ _ h
    · exact (hf_adj_half _ _ h).symm
  exact
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_rel_iff' := fun {x y} ↦ ⟨fun h ↦ by
        change (baseLowerGraph k hk Idx E L).Adj (f x) (f y) at h
        have h' := hf_adj h
        rwa [hf_inv x, hf_inv y] at h', hf_adj⟩ }

lemma baseLowerGraphSwap_s {k : ℕ} {hk : 6 ≤ k} {Idx : Type} {E : Idx → Idx → Prop} {L : ℕ}
    (σ : Idx ≃ Idx) (hσ_inv : Function.Involutive σ)
    (hσ_E : ∀ p q : Idx, E p q ↔ E (σ q) (σ p)) (p : Idx) :
    baseLowerGraphSwap (k := k) (hk := hk) (L := L) σ hσ_inv hσ_E (.s p) = .wLast (σ p) := by
  rfl

lemma baseLowerGraphSwap_wLast {k : ℕ} {hk : 6 ≤ k} {Idx : Type} {E : Idx → Idx → Prop} {L : ℕ}
    (σ : Idx ≃ Idx) (hσ_inv : Function.Involutive σ)
    (hσ_E : ∀ p q : Idx, E p q ↔ E (σ q) (σ p)) (q : Idx) :
    baseLowerGraphSwap (k := k) (hk := hk) (L := L) σ hσ_inv hσ_E (.wLast q) = .s (σ q) := by
  rfl

/-! ### Exact degrees in `baseLowerGraph` -/

lemma baseLowerGraph_deg_v0 {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Fintype Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (e : {pq : Idx × Idx // E pq.1 pq.2}) (r : Fin L)
    [DecidableRel (baseLowerGraph k hk Idx E L).Adj] :
    (baseLowerGraph k hk Idx E L).degree (.v0 e r) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (baseLowerGraph k hk Idx E L).neighborFinset (.v0 e r) = {.wMid e ⟨0, by omega⟩} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, baseLowerGraph_adj_iff]
    cases x with
    | wMid e' j =>
      simp only [baseLowerAdjHalf, false_or, LowerV.wMid.injEq]
      constructor
      · rintro ⟨rfl, hj⟩; exact ⟨rfl, Fin.ext hj⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | _ => simp [baseLowerAdjHalf]
  rw [heq, Finset.card_singleton]

lemma baseLowerGraph_deg_vLast {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Fintype Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (e : {pq : Idx × Idx // E pq.1 pq.2}) (r : Fin L)
    [DecidableRel (baseLowerGraph k hk Idx E L).Adj] :
    (baseLowerGraph k hk Idx E L).degree (.vLast e r) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (baseLowerGraph k hk Idx E L).neighborFinset (.vLast e r) =
      {.wMid e ⟨k - 5, by omega⟩} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, baseLowerGraph_adj_iff]
    cases x with
    | wMid e' j =>
      simp only [baseLowerAdjHalf, false_or, LowerV.wMid.injEq]
      constructor
      · rintro ⟨rfl, hj⟩; exact ⟨rfl, Fin.ext hj⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | _ => simp [baseLowerAdjHalf]
  rw [heq, Finset.card_singleton]

lemma baseLowerGraph_deg_u0 (k : ℕ) (hk : 6 ≤ k) {Idx : Type} [Fintype Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    [DecidableRel (baseLowerGraph k hk Idx E L).Adj] :
    (baseLowerGraph k hk Idx E L).degree (.u ⟨0, by omega⟩) = Fintype.card Idx + 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let Sset : Finset (LowerV k Idx E L) := Finset.univ.image LowerV.s
  let Uset : Finset (LowerV k Idx E L) := {.u ⟨1, by omega⟩, .u ⟨2 * k - 1, by omega⟩}
  have hdisj : Disjoint Sset Uset := by
    rw [Finset.disjoint_left]
    intro x hxS hxU
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxS
    simp [Uset] at hxU
  have heq : (baseLowerGraph k hk Idx E L).neighborFinset (.u ⟨0, by omega⟩) = Sset ∪ Uset := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Sset, Uset, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, baseLowerGraph_adj_iff]
    cases x with
    | u j =>
      have hj := j.isLt
      simp only [baseLowerAdjHalf, SimpleGraph.cycleGraph_adj', reduceCtorEq, exists_false,
        false_or, LowerV.u.injEq, Fin.ext_iff]
      constructor
      · intro h
        have h' : (⟨0, by omega⟩ - j : Fin (2 * k)).val = 1 ∨
            (j - ⟨0, by omega⟩ : Fin (2 * k)).val = 1 := by tauto
        rcases h' with h | h
        · right
          rw [Fin.val_sub] at h
          dsimp only at h
          by_cases hj0 : j.val = 0
          · rw [hj0] at h; simp at h
          · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at h; omega
        · left
          rw [Fin.val_sub] at h
          dsimp only at h
          rw [Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hj] at h
          exact h
      · rintro (hj1 | hj2)
        · left; right
          rw [Fin.val_sub]
          dsimp only
          rw [hj1, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · left; left
          rw [Fin.val_sub]
          dsimp only
          rw [hj2, Nat.add_zero, show 2 * k - (2 * k - 1) = 1 by omega,
            Nat.mod_eq_of_lt (by omega)]
    | s p => simp [baseLowerAdjHalf]
    | wLast q =>
      simp only [baseLowerAdjHalf, or_false, reduceCtorEq, exists_false, or_self, iff_false]
      omega
    | _ => simp [baseLowerAdjHalf]
  have hpair : (LowerV.u ⟨1, by omega⟩ : LowerV k Idx E L) ≠ .u ⟨2 * k - 1, by omega⟩ := by
    intro h
    injection h with h'
    have hv := congrArg Fin.val h'
    dsimp only at hv
    omega
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun _ _ h ↦ by
    injection h), Finset.card_univ, Finset.card_pair hpair]

lemma baseLowerGraph_deg_wMid_zero {k : ℕ} {hk : 6 ≤ k} {Idx : Type} [Fintype Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    (e : {pq : Idx × Idx // E pq.1 pq.2})
    [DecidableRel (baseLowerGraph k hk Idx E L).Adj] :
    (baseLowerGraph k hk Idx E L).degree (.wMid e ⟨0, by omega⟩) = L + 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let Vset : Finset (LowerV k Idx E L) := Finset.univ.image (LowerV.v0 e)
  let Oset : Finset (LowerV k Idx E L) := {.s e.1.1, .wMid e ⟨1, by omega⟩}
  have hdisj : Disjoint Vset Oset := by
    rw [Finset.disjoint_left]
    intro x hxV hxO
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxV
    simp [Oset] at hxO
  have heq : (baseLowerGraph k hk Idx E L).neighborFinset (.wMid e ⟨0, by omega⟩) =
      Vset ∪ Oset := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Vset, Oset, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, baseLowerGraph_adj_iff]
    cases x with
    | s p =>
      simp only [baseLowerAdjHalf, false_or, reduceCtorEq, exists_false, LowerV.s.injEq, or_false]
      exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, trivial⟩⟩
    | wMid e' j =>
      simp only [baseLowerAdjHalf, reduceCtorEq, exists_false, false_or, LowerV.wMid.injEq]
      constructor
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact ⟨rfl, Fin.ext (by dsimp only; omega)⟩
        · simp at h
      · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    | wLast q =>
      simp only [baseLowerAdjHalf, or_false, reduceCtorEq, exists_false, or_self, iff_false]
      rintro ⟨_, h⟩; omega
    | v0 e' r =>
      simp only [baseLowerAdjHalf, or_false, LowerV.v0.injEq, reduceCtorEq, or_self]
      constructor
      · rintro ⟨rfl, _⟩; exact ⟨r, rfl, rfl⟩
      · rintro ⟨r', rfl, rfl⟩; exact ⟨rfl, trivial⟩
    | vLast e' r =>
      simp only [baseLowerAdjHalf, or_false, reduceCtorEq, exists_false, or_self, iff_false]
      rintro ⟨_, h⟩; omega
    | u _ => simp [baseLowerAdjHalf]
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun _ _ h ↦ by
    injection h), Finset.card_univ, Fintype.card_fin, Finset.card_pair (by intro h; cases h)]

lemma baseLowerGraph_deg_u_ksub3 (k : ℕ) (hk : 6 ≤ k) {Idx : Type} [Fintype Idx]
    {E : Idx → Idx → Prop} [DecidableRel E] {L : ℕ}
    [DecidableRel (baseLowerGraph k hk Idx E L).Adj] :
    (baseLowerGraph k hk Idx E L).degree (.u ⟨k - 3, by omega⟩) = Fintype.card Idx + 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let Wset : Finset (LowerV k Idx E L) := Finset.univ.image LowerV.wLast
  let Uset : Finset (LowerV k Idx E L) := {.u ⟨k - 4, by omega⟩, .u ⟨k - 2, by omega⟩}
  have hdisj : Disjoint Wset Uset := by
    rw [Finset.disjoint_left]
    intro x hxW hxU
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hxW
    simp [Uset] at hxU
  have heq : (baseLowerGraph k hk Idx E L).neighborFinset (.u ⟨k - 3, by omega⟩) =
      Wset ∪ Uset := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Wset, Uset, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, baseLowerGraph_adj_iff]
    cases x with
    | u j =>
      have hj := j.isLt
      simp only [baseLowerAdjHalf, SimpleGraph.cycleGraph_adj', reduceCtorEq, exists_false,
        false_or, LowerV.u.injEq, Fin.ext_iff]
      constructor
      · intro h
        have h' : (⟨k - 3, by omega⟩ - j : Fin (2 * k)).val = 1 ∨
            (j - ⟨k - 3, by omega⟩ : Fin (2 * k)).val = 1 := by tauto
        rcases h' with h | h
        · left
          rw [Fin.val_sub] at h
          dsimp only at h
          by_cases hle : j.val ≤ k - 3
          · rw [show 2 * k - j.val + (k - 3) = 2 * k + (k - 3 - j.val) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h
            omega
        · right
          rw [Fin.val_sub] at h
          dsimp only at h
          by_cases hle : k - 3 ≤ j.val
          · rw [show 2 * k - (k - 3) + j.val = 2 * k + (j.val - (k - 3)) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h
            omega
      · rintro (hj1 | hj2)
        · left; left
          rw [Fin.val_sub]
          dsimp only
          rw [hj1, show 2 * k - (k - 4) + (k - 3) = 2 * k + 1 by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · left; right
          rw [Fin.val_sub]
          dsimp only
          rw [hj2, show 2 * k - (k - 3) + (k - 2) = 2 * k + 1 by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    | wLast q => simp [baseLowerAdjHalf]
    | s p =>
      simp only [baseLowerAdjHalf, or_false, reduceCtorEq, exists_false, or_self, iff_false]
      omega
    | _ => simp [baseLowerAdjHalf]
  have hpair : (LowerV.u ⟨k - 4, by omega⟩ : LowerV k Idx E L) ≠ .u ⟨k - 2, by omega⟩ := by
    intro h
    injection h with h'
    have hv := congrArg Fin.val h'
    dsimp only at hv
    omega
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun _ _ h ↦ by
    injection h), Finset.card_univ, Finset.card_pair hpair]

end BaseLowerGraphDef

end

end Papers.arxiv_2304_02360
