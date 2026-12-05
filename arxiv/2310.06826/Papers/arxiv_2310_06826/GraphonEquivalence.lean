module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06826.Defs
public import Papers.arxiv_2310_06826.GraphonLimits

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Combinatorics.Hypergraph.PairColor.Basic
import TauCeti.Combinatorics.Hypergraph.PairColor.Density
import TauCeti.Combinatorics.Hypergraph.PairColor.Regular
import TauCeti.Combinatorics.Hypergraph.PairColor.Regularization
import TauCeti.MeasureTheory.Constructions.UnitInterval
import Papers.arxiv_2310_06826.CriticalEdges
import Papers.arxiv_2310_06826.GraphonBlockModel
import Papers.arxiv_2310_06826.GraphonBlockTiling
import Papers.arxiv_2310_06826.GraphonCounterexamples
import Papers.arxiv_2310_06826.GraphonMatchingBridge
import Papers.arxiv_2310_06826.PairColorMatching

/-!
# Graphon Equivalence for All `1 ≤ ℓ` (`Remark 6`)

Completes the finite-to-graphon direction and asymptotic limit equivalence of `Remark 6`
(`ECs_AP_cliques.tex`, lines 367–381) for all `1 ≤ ℓ : ℕ∞`:

- `exists_nat_gammaPrimeAt_le_graphonGammaPrimeInv_add`: for every finite `m ≥ 1` and `ε > 0`,
  `gammaPrimeAt m M ≤ graphonGammaPrimeInv m + ε` for all sufficiently large `M`.
- `gammaPrime_le_graphonGammaPrimeInv` and `graphonGammaPrimeInv_eq_gammaPrime`: exact equality
  `graphonGammaPrimeInv ℓ = gammaPrime ℓ` for all `1 ≤ ℓ : ℕ∞`.
- `tendsto_gammaPrimeAt` and `remark6_equiv`: convergence
  `Tendsto (gammaPrimeAt ℓ) atTop (𝓝 (gammaPrime ℓ))` showing that `limsup` in Question 5 can be
  replaced by `lim`.
-/

public section

namespace Papers.arxiv_2310_06826

open Finset Filter MeasureTheory SimpleGraph TauCeti
open scoped unitInterval Topology

/-! ### Helper 1: Regular-Pair Slot Matching and Exceptional Vertex Bound -/

private theorem build_slot_matching {M m k₁ q s : ℕ}
    (hk₁ : 1 ≤ k₁) (hq : 2 ≤ q) (hs : 16 ≤ s) (_hm : 1 ≤ m)
    (hqs_le : k₁ * q * s ≤ 2 * M) (h2M_le : 2 * M ≤ k₁ * q * (s + 1))
    (lam : VertexPair (2 * M) → ℕ) (hlam : ∀ e, lam e < m)
    (A : Fin k₁ → Finset (Fin (2 * M))) (B' : Fin k₁ → Fin q → Finset (Fin (2 * M)))
    (_hB'_subA : ∀ i x, B' i x ⊆ A i) (hB'_card : ∀ i x, #(B' i x) = s)
    (hB'_disj : ∀ i x j y, (i, x) ≠ (j, y) → Disjoint (B' i x) (B' j y))
    {ε' δ_trunc δ_hall ζ β ε_f : ℝ}
    (hε' : 0 < ε') (hδ_trunc : 0 < δ_trunc) (hδ_hall : δ_hall = δ_trunc / 2)
    (hδ_hall1 : δ_hall ≤ 1) (_hζ : 0 < ζ) (hβ : 0 < β) (hε_f : 0 < ε_f)
    (hreg_cond : 16 * (2 * ε_f) ≤ δ_hall ^ 3) (hζ_cond : ζ + ε_f ≤ δ_trunc / 3)
    (hloss_cond : 8 * ε_f / δ_hall ≤ ε' / 64)
    (hq_rem : ((k₁ : ℝ) + 1) * (m : ℝ) ≤ (ε' / 128) * (q : ℝ))
    (hs_rem : (1 : ℝ) / (s : ℝ) ≤ ε' / 128) (hβ_bd : β ≤ ε' / 128)
    (T : Fin k₁ → Fin k₁ → Fin m → ℝ) (_hT0 : ∀ i j t, 0 ≤ T i j t)
    (_hTsymm : ∀ i j t, T j i t = T i j t)
    (_hTsum : ∀ i : Fin k₁, ∑ j : Fin k₁, ∑ t : Fin m, T i j t = 1 / (k₁ : ℝ))
    (badCoarse : Fin k₁ → Fin k₁ → Prop)
    (hbad_bound : ∀ i j, ¬ badCoarse i j →
      (by classical exact (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
        IsBadFinePair (pairColorOfLabeling lam hlam) A B' ε_f (ζ + ε_f) i j uv.1 uv.2) : ℝ)) ≤
        β * (q : ℝ) ^ 2)
    (hT_bad : ∀ i j t, 0 < T i j t → badCoarse i j → t.val = m - 1)
    (hT_good : ∀ i j t, 0 < T i j t → ¬ badCoarse i j →
      δ_trunc ≤ (pairColorDensity (pairColorOfLabeling lam hlam) t (A i) (A j) : ℝ))
    (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ)
    (hcnt_symm : ∀ i j t, cnt j i t = cnt i j t)
    (hcnt_even : ∀ i t, cnt i i t = 2 * (cnt i i t / 2))
    (hcnt_sum : ∀ i, ∑ jt : Fin k₁ × Fin m, cnt i jt.1 jt.2 ≤ q)
    (hcnt_q_sub : ∀ i : Fin k₁,
      (q : ℝ) - ∑ jt : Fin k₁ × Fin m, (cnt i jt.1 jt.2 : ℝ) ≤ ((k₁ : ℝ) + 1) * (m : ℝ))
    (hcnt_T_pos : ∀ i j t, 0 < cnt i j t → 0 < T i j t) :
    let slotMap := slotSumMap cnt hcnt_symm hcnt_even hcnt_sum
    ∃ (perm : Fin k₁ → Equiv.Perm (Fin q))
      (μ : (⊤ : SimpleGraph (Fin (2 * M))).Subgraph) (hμ : μ.IsPerfectMatching)
      (ExcVerts : Finset (Fin (2 * M))),
      (ExcVerts.card : ℝ) ≤ (3 / 64) * ε' * (2 * M : ℝ) ∧
      ∀ w : Fin (2 * M), w ∉ ExcVerts → ∃ (p : SlotPairIdx cnt) (b : Bool),
        w ∈ B' (slotMap (p, b)).1 (perm (slotMap (p, b)).1 (slotMap (p, b)).2) ∧
        lam (matchedEdge hμ w) ≤ (slotPairLabel p).val := by
  classical
  let S := pairColorOfLabeling lam hlam
  let slotMap := slotSumMap cnt hcnt_symm hcnt_even hcnt_sum
  have hslotInj : Function.Injective slotMap :=
    slotSumMap_injective cnt hcnt_symm hcnt_even hcnt_sum
  let GoodP : Finset (SlotPairIdx cnt) :=
    Finset.univ.filter fun p ↦ ¬ badCoarse (slotPairCoarse p false) (slotPairCoarse p true)
  let fPair : SlotPairIdx cnt → (Fin k₁ × Fin q) × (Fin k₁ × Fin q) :=
    fun p ↦ (slotMap (p, false), slotMap (p, true))
  have hfPair_inj : Function.Injective fPair := fun p₁ p₂ heq ↦
    congrArg Prod.fst (hslotInj (Prod.ext_iff.mp heq).1)
  let PairsGood := GoodP.image fPair
  have hPairsGood : ∀ pair ∈ PairsGood, pair.1 ≠ pair.2 := by
    intro pair hpair heq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hpair
    exact absurd (hslotInj heq) (by simp)
  let isBad : Fin k₁ → Fin k₁ → Fin q → Fin q → Prop :=
    fun i j x y ↦ IsBadFinePair S A B' ε_f (ζ + ε_f) i j x y
  obtain ⟨perm, hperm⟩ := exists_perm_family_bad_count_le hk₁ hq PairsGood hPairsGood isBad
  let slotIdx : (SlotPairIdx cnt × Bool) → Fin k₁ × Fin q :=
    fun pb ↦ ((slotMap pb).1, perm (slotMap pb).1 (slotMap pb).2)
  have hslotIdx_neq : ∀ p : SlotPairIdx cnt, slotIdx (p, false) ≠ slotIdx (p, true) :=
    fun p heq ↦ by
      have h1 : (slotMap (p, false)).1 = (slotMap (p, true)).1 := (Prod.ext_iff.mp heq).1
      have h2 := (Prod.ext_iff.mp heq).2
      dsimp only [slotIdx] at h2
      have h2' : perm (slotMap (p, true)).1 (slotMap (p, false)).2 =
          perm (slotMap (p, true)).1 (slotMap (p, true)).2 := by
        calc perm (slotMap (p, true)).1 (slotMap (p, false)).2
            = perm (slotMap (p, false)).1 (slotMap (p, false)).2 := by rw [h1]
          _ = perm (slotMap (p, true)).1 (slotMap (p, true)).2 := h2
      have heq_m : slotMap (p, false) = slotMap (p, true) :=
        Prod.ext h1 ((perm (slotMap (p, true)).1).injective h2')
      exact absurd (hslotInj heq_m) (by simp)
  have hbranch_ex : ∀ p : SlotPairIdx cnt, ∃ dp : Finset (Fin (2 * M) × Fin (2 * M)),
      (∀ uv ∈ dp, uv.1 ∈ B' (slotIdx (p, false)).1 (slotIdx (p, false)).2 ∧
        uv.2 ∈ B' (slotIdx (p, true)).1 (slotIdx (p, true)).2) ∧
      Set.InjOn Prod.fst (dp : Set (Fin (2 * M) × Fin (2 * M))) ∧
      Set.InjOn Prod.snd (dp : Set (Fin (2 * M) × Fin (2 * M))) ∧
      (∀ uv ∈ dp, ∀ huv : uv.1 ≠ uv.2, lam (mkVertexPair uv.1 uv.2 huv) ≤ (slotPairLabel p).val) ∧
      dp.card ≤ s ∧
      (badCoarse (slotPairCoarse p false) (slotPairCoarse p true) → dp.card = s) ∧
      (¬ badCoarse (slotPairCoarse p false) (slotPairCoarse p true) →
        ¬ isBad (slotIdx (p, false)).1 (slotIdx (p, true)).1
          (slotIdx (p, false)).2 (slotIdx (p, true)).2 →
        ((s : ℝ) - (dp.card : ℝ)) ≤ (ε' / 64) * (s : ℝ)) := by
    intro p
    let i₀ := slotPairCoarse p false; let j₀ := slotPairCoarse p true
    let x₀ := (slotIdx (p, false)).2; let y₀ := (slotIdx (p, true)).2
    have hi₀ : (slotIdx (p, false)).1 = i₀ := slotSumMap_fst_eq _ _ _ _ p false
    have hj₀ : (slotIdx (p, true)).1 = j₀ := slotSumMap_fst_eq _ _ _ _ p true
    have hdisj_p : Disjoint (B' (slotIdx (p, false)).1 x₀) (B' (slotIdx (p, true)).1 y₀) :=
      hB'_disj _ _ _ _ (fun h ↦ hslotIdx_neq p (Prod.ext (Prod.ext_iff.mp h).1
        (Prod.ext_iff.mp h).2))
    have hcnt_pos : 0 < cnt i₀ j₀ (slotPairLabel p) := pos_cnt_of_slotPairIdx p
    have hT_pos : 0 < T i₀ j₀ (slotPairLabel p) := hcnt_T_pos i₀ j₀ (slotPairLabel p) hcnt_pos
    by_cases hbc : badCoarse i₀ j₀
    · have hc_val : (slotPairLabel p).val = m - 1 := hT_bad i₀ j₀ (slotPairLabel p) hT_pos hbc
      let e : ↥(B' (slotIdx (p, false)).1 x₀) ≃ ↥(B' (slotIdx (p, true)).1 y₀) :=
        Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hB'_card])
      let dp := (B' (slotIdx (p, false)).1 x₀).attach.image fun x ↦ (x.1, (e x).1)
      have hcard_dp : dp.card = s := by
        rw [Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ Subtype.ext (Prod.ext_iff.mp h).1),
          Finset.card_attach, hB'_card]
      refine ⟨dp, ?_, ?_, ?_, ?_, hcard_dp.le, fun _ ↦ hcard_dp, fun hnbc ↦ absurd hbc hnbc⟩
      · intro uv huv
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp huv
        exact ⟨x.2, (e x).2⟩
      · rintro uv₁ huv₁ uv₂ huv₂ hfst
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp huv₁
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp huv₂
        have : x₁ = x₂ := Subtype.ext hfst
        subst this; rfl
      · rintro uv₁ huv₁ uv₂ huv₂ hsnd
        obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp huv₁
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp huv₂
        have : e x₁ = e x₂ := Subtype.ext hsnd
        have : x₁ = x₂ := e.injective this
        subst this; rfl
      · intro uv _ huv
        have := hlam (mkVertexPair uv.1 uv.2 huv)
        omega
    · by_cases hbf : isBad i₀ j₀ x₀ y₀
      · refine ⟨∅, by simp, by simp, by simp, by simp, Nat.zero_le s,
          fun h ↦ absurd h hbc, fun _ hnb ↦ absurd (by simpa [hi₀, hj₀] using hbf) hnb⟩
      · have hbf' := (not_congr (isBadFinePair_iff S A B' ε_f (ζ + ε_f) i₀ j₀ x₀ y₀)).mp hbf
        have hreg : S.IsRegularPair (2 * ε_f) (B' i₀ x₀) (B' j₀ y₀) := by
          by_contra h
          exact hbf' (.inr (.inl h))
        have hdens_dev : ∀ c : Fin m,
            |(pairColorDensity S c (B' i₀ x₀) (B' j₀ y₀) : ℝ) -
              pairColorDensity S c (A i₀) (A j₀)| ≤ ζ + ε_f := fun c ↦
          not_lt.mp fun hlt ↦ hbf' (.inr (.inr ⟨c, hlt⟩))
        have hraw : δ_trunc ≤ (pairColorDensity S (slotPairLabel p) (A i₀) (A j₀) : ℝ) :=
          hT_good i₀ j₀ (slotPairLabel p) hT_pos hbc
        have hdev := (abs_le.mp (hdens_dev (slotPairLabel p))).1
        have hδ_pos : 0 < δ_hall := by linarith only [hδ_trunc, hδ_hall]
        have hdens : δ_hall ≤
            (pairColorDensity S (slotPairLabel p) (B' i₀ x₀) (B' j₀ y₀) : ℝ) := by
          linarith only [hraw, hdev, hζ_cond, hδ_hall, hδ_trunc]
        have hdisj_ij : Disjoint (B' i₀ x₀) (B' j₀ y₀) := by simpa [hi₀, hj₀] using hdisj_p
        obtain ⟨U_p, f_p, hU_sub, hU_loss, hf_inj, hf_mem, hf_col⟩ :=
          exists_color_matching_of_isRegularPair S hdisj_ij (by simp [hB'_card])
            (by rw [hB'_card]; omega) hδ_pos (by positivity : 0 < 2 * ε_f)
            hreg_cond hδ_hall1 hreg hdens
        let dp := U_p.image fun x ↦ (x, f_p x)
        have hdp_card : dp.card = U_p.card := Finset.card_image_of_injective _ fun x₁ x₂ h ↦
          (Prod.ext_iff.mp h).1
        refine ⟨dp, ?_, ?_, ?_, ?_, ?_, fun h ↦ absurd h hbc, fun _ _ ↦ ?_⟩
        · intro uv huv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp huv
          rw [hi₀, hj₀]; exact ⟨hU_sub hx, hf_mem x hx⟩
        · rintro uv₁ huv₁ uv₂ huv₂ hfst
          obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp huv₁
          obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp huv₂
          dsimp only at hfst; subst hfst; rfl
        · rintro uv₁ huv₁ uv₂ huv₂ hsnd
          obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp huv₁
          obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp huv₂
          dsimp only at hsnd; have : x₁ = x₂ := hf_inj hx₁ hx₂ hsnd; subst this; rfl
        · intro uv huv huv'
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp huv
          obtain ⟨hne, heq⟩ := (pairColorOfLabeling_colorOfPair_eq_some_iff lam hlam _).mp
            (hf_col x hx)
          exact le_of_eq heq
        · exact hdp_card.le.trans ((Finset.card_le_card hU_sub).trans_eq (hB'_card _ _))
        · have hdiff_eq : (B' i₀ x₀ \ U_p).card = s - dp.card := by
            rw [Finset.card_sdiff_of_subset hU_sub, hB'_card, hdp_card]
          have hloss1 : ((s - dp.card : ℕ) : ℝ) ≤ (4 * (2 * ε_f) / δ_hall) * (s : ℝ) := by
            rw [← hdiff_eq]; exact hU_loss.trans_eq (by rw [hB'_card])
          have hle_s : dp.card ≤ s :=
            hdp_card.le.trans ((Finset.card_le_card hU_sub).trans_eq (hB'_card _ _))
          rw [Nat.cast_sub hle_s] at hloss1
          have hmul : (8 * ε_f / δ_hall) * (s : ℝ) ≤ (ε' / 64) * (s : ℝ) :=
            mul_le_mul_of_nonneg_right hloss_cond (Nat.cast_nonneg _)
          have hloss2 : (4 * (2 * ε_f) / δ_hall) * (s : ℝ) = (8 * ε_f / δ_hall) * (s : ℝ) := by
            ring
          exact hloss1.trans (hloss2.symm ▸ hmul)
  choose dirPairs hdp_mem hdp_inj₁ hdp_inj₂ hdp_lam hdp_le hdp_bad hdp_good using hbranch_ex
  obtain ⟨μ, hμ, ExcVerts, hExc_card, hExc_cov, hExc_match⟩ :=
    exists_perfectMatching_extending_dirPairs B' hB'_disj perm slotMap hslotInj dirPairs
      hdp_mem hdp_inj₁ hdp_inj₂
  refine ⟨perm, μ, hμ, ExcVerts, ?_, fun w hw ↦ ?_⟩
  · have hsum_cnt_le : ∑ i : Fin k₁, ∑ jt : Fin k₁ × Fin m, cnt i jt.1 jt.2 ≤ k₁ * q := by
      calc ∑ i : Fin k₁, ∑ jt : Fin k₁ × Fin m, cnt i jt.1 jt.2
          ≤ ∑ _i : Fin k₁, q := Finset.sum_le_sum fun i _ ↦ hcnt_sum i
        _ = k₁ * q := by simp [Finset.sum_const, smul_eq_mul]
    have h2card : 2 * Fintype.card (SlotPairIdx cnt) ≤ k₁ * q := by
      rw [two_mul_card_slotPairIdx_eq cnt hcnt_symm hcnt_even]
      simpa only [Fintype.sum_prod_type] using hsum_cnt_le
    have h2s_le : 2 * s * Fintype.card (SlotPairIdx cnt) ≤ 2 * M := by
      calc 2 * s * Fintype.card (SlotPairIdx cnt)
          = s * (2 * Fintype.card (SlotPairIdx cnt)) := by ring
        _ ≤ s * (k₁ * q) := Nat.mul_le_mul_left s h2card
        _ = k₁ * q * s := by ring
        _ ≤ 2 * M := hqs_le
    have hsum_dp_le :
        ∑ p : SlotPairIdx cnt, (dirPairs p).card ≤ s * Fintype.card (SlotPairIdx cnt) :=
      (Finset.sum_le_sum fun p _ ↦ hdp_le p).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm])
    have h2dp_le : 2 * ∑ p : SlotPairIdx cnt, (dirPairs p).card ≤ 2 * M :=
      (Nat.mul_le_mul_left 2 hsum_dp_le).trans (by rw [← mul_assoc]; exact h2s_le)
    have hExc_eq : (ExcVerts.card : ℝ) =
        ((2 * M : ℝ) - 2 * (s : ℝ) * (Fintype.card (SlotPairIdx cnt) : ℝ)) +
        2 * ∑ p : SlotPairIdx cnt, ((s : ℝ) - ((dirPairs p).card : ℝ)) := by
      rw [hExc_card, Nat.cast_sub h2dp_le]
      push_cast
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have hkqs_le : (k₁ : ℝ) * (q : ℝ) * (s : ℝ) ≤ (2 * M : ℝ) := by exact_mod_cast hqs_le
    have htermA : (2 * M : ℝ) - 2 * (s : ℝ) * (Fintype.card (SlotPairIdx cnt) : ℝ) ≤
        (ε' / 64) * (2 * M : ℝ) := by
      have hpiece1 : (2 * M : ℝ) - (k₁ : ℝ) * (q : ℝ) * (s : ℝ) ≤ (ε' / 128) * (2 * M : ℝ) := by
        have h1 : (2 * M : ℝ) ≤ (k₁ : ℝ) * (q : ℝ) * ((s : ℝ) + 1) := by exact_mod_cast h2M_le
        have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
        have h2 : (1 : ℝ) ≤ (ε' / 128) * (s : ℝ) := by
          have hs' := hs_rem
          rwa [div_le_iff₀ hs_pos] at hs'
        calc (2 * M : ℝ) - (k₁ : ℝ) * (q : ℝ) * (s : ℝ)
            ≤ (k₁ : ℝ) * (q : ℝ) := by linarith only [h1]
          _ = (k₁ : ℝ) * (q : ℝ) * 1 := by ring
          _ ≤ (k₁ : ℝ) * (q : ℝ) * ((ε' / 128) * (s : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (ε' / 128) * ((k₁ : ℝ) * (q : ℝ) * (s : ℝ)) := by ring
          _ ≤ (ε' / 128) * (2 * M : ℝ) := mul_le_mul_of_nonneg_left hkqs_le (by positivity)
      have hpiece2 : (s : ℝ) * ((k₁ : ℝ) * (q : ℝ) -
          2 * (Fintype.card (SlotPairIdx cnt) : ℝ)) ≤ (ε' / 128) * (2 * M : ℝ) := by
        have hcnt_eq : (2 * (Fintype.card (SlotPairIdx cnt) : ℝ)) =
            ∑ i : Fin k₁, ∑ jt : Fin k₁ × Fin m, (cnt i jt.1 jt.2 : ℝ) := by
          have hnat := two_mul_card_slotPairIdx_eq cnt hcnt_symm hcnt_even
          have hcast : (2 * (Fintype.card (SlotPairIdx cnt) : ℝ)) =
              ∑ i : Fin k₁, ∑ j : Fin k₁, ∑ t : Fin m, (cnt i j t : ℝ) := by exact_mod_cast hnat
          simpa only [Fintype.sum_prod_type] using hcast
        have hdiff_sum : (k₁ : ℝ) * (q : ℝ) - ∑ i : Fin k₁, ∑ jt : Fin k₁ × Fin m,
            (cnt i jt.1 jt.2 : ℝ) ≤ (ε' / 128) * ((k₁ : ℝ) * (q : ℝ)) := by
          have hk1 : (k₁ : ℝ) * (q : ℝ) = ∑ _i : Fin k₁, (q : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          calc (k₁ : ℝ) * (q : ℝ) - ∑ i : Fin k₁, ∑ jt : Fin k₁ × Fin m, (cnt i jt.1 jt.2 : ℝ)
              = ∑ i : Fin k₁, ((q : ℝ) - ∑ jt : Fin k₁ × Fin m, (cnt i jt.1 jt.2 : ℝ)) := by
                rw [hk1, ← Finset.sum_sub_distrib]
            _ ≤ ∑ _i : Fin k₁, ((k₁ : ℝ) + 1) * (m : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ hcnt_q_sub i
            _ ≤ ∑ _i : Fin k₁, (ε' / 128) * (q : ℝ) := Finset.sum_le_sum fun _ _ ↦ hq_rem
            _ = (ε' / 128) * ((k₁ : ℝ) * (q : ℝ)) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
        have hs_mul_le : (s : ℝ) * ((k₁ : ℝ) * (q : ℝ) -
            ∑ i : Fin k₁, ∑ jt : Fin k₁ × Fin m, (cnt i jt.1 jt.2 : ℝ)) ≤
            (s : ℝ) * ((ε' / 128) * ((k₁ : ℝ) * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiff_sum (Nat.cast_nonneg s)
        rw [hcnt_eq]
        calc (s : ℝ) * ((k₁ : ℝ) * (q : ℝ) -
              ∑ i : Fin k₁, ∑ jt : Fin k₁ × Fin m, (cnt i jt.1 jt.2 : ℝ))
            ≤ (s : ℝ) * ((ε' / 128) * ((k₁ : ℝ) * (q : ℝ))) := hs_mul_le
          _ = (ε' / 128) * ((k₁ : ℝ) * (q : ℝ) * (s : ℝ)) := by ring
          _ ≤ (ε' / 128) * (2 * M : ℝ) := mul_le_mul_of_nonneg_left hkqs_le (by positivity)
      calc (2 * M : ℝ) - 2 * (s : ℝ) * (Fintype.card (SlotPairIdx cnt) : ℝ)
          = ((2 * M : ℝ) - (k₁ : ℝ) * (q : ℝ) * (s : ℝ)) +
            (s : ℝ) * ((k₁ : ℝ) * (q : ℝ) - 2 * (Fintype.card (SlotPairIdx cnt) : ℝ)) := by ring
        _ ≤ (ε' / 128) * (2 * M : ℝ) + (ε' / 128) * (2 * M : ℝ) := add_le_add hpiece1 hpiece2
        _ = (ε' / 64) * (2 * M : ℝ) := by ring
    let BadFineP : Finset (SlotPairIdx cnt) := GoodP.filter fun p ↦
      isBad (slotPairCoarse p false) (slotPairCoarse p true)
        (slotIdx (p, false)).2 (slotIdx (p, true)).2
    have hBadFineP_card : (BadFineP.card : ℝ) ≤ β * (k₁ : ℝ) * (q : ℝ) := by
      have hsub : BadFineP.image fPair ⊆ PairsGood.filter fun pair ↦
          isBad pair.1.1 pair.2.1 (perm pair.1.1 pair.1.2) (perm pair.2.1 pair.2.2) := by
        intro pair hpair
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hpair
        obtain ⟨hpGood, hpBad⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hpGood, rfl⟩, ?_⟩
        dsimp only [fPair, slotIdx] at hpBad ⊢
        have h1 : (slotMap (p, false)).1 = slotPairCoarse p false :=
          slotSumMap_fst_eq _ _ _ _ p false
        have h2 : (slotMap (p, true)).1 = slotPairCoarse p true :=
          slotSumMap_fst_eq _ _ _ _ p true
        simpa only [h1, h2] using hpBad
      have hle1 : (BadFineP.card : ℝ) ≤
          (#(PairsGood.filter fun pair ↦
            isBad pair.1.1 pair.2.1 (perm pair.1.1 pair.1.2) (perm pair.2.1 pair.2.2)) : ℝ) := by
        rw [← Finset.card_image_of_injective BadFineP hfPair_inj]
        exact_mod_cast Finset.card_le_card hsub
      have hsum_bnd : ∑ pair ∈ PairsGood,
          (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
            isBad pair.1.1 pair.2.1 uv.1 uv.2) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
          2 * β * (PairsGood.card : ℝ) := by
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
        have hq1pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq2]
        have hratio : (q : ℝ) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 2 := by
          rw [div_le_iff₀ (mul_pos hqpos hq1pos)]; nlinarith only [hq2, hqpos]
        calc ∑ pair ∈ PairsGood,
              (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
                isBad pair.1.1 pair.2.1 uv.1 uv.2) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1))
            ≤ ∑ _pair ∈ PairsGood, (β * (q : ℝ) ^ 2) / ((q : ℝ) * ((q : ℝ) - 1)) := by
              refine Finset.sum_le_sum fun pair hpair ↦ ?_
              obtain ⟨p, hpGood, rfl⟩ := Finset.mem_image.mp hpair
              have hnbc : ¬ badCoarse (fPair p).1.1 (fPair p).2.1 := by
                have := (Finset.mem_filter.mp hpGood).2
                rwa [slotSumMap_fst_eq, slotSumMap_fst_eq]
              exact div_le_div_of_nonneg_right (hbad_bound _ _ hnbc)
                (mul_pos hqpos hq1pos).le
          _ ≤ ∑ _pair ∈ PairsGood, (2 * β) := by
              refine Finset.sum_le_sum fun _ _ ↦ ?_
              calc (β * (q : ℝ) ^ 2) / ((q : ℝ) * ((q : ℝ) - 1))
                  = β * ((q : ℝ) ^ 2 / ((q : ℝ) * ((q : ℝ) - 1))) := by ring
                _ ≤ β * 2 := mul_le_mul_of_nonneg_left hratio hβ.le
                _ = 2 * β := by ring
          _ = 2 * β * (PairsGood.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hPairsGood_card : 2 * (PairsGood.card : ℝ) ≤ (k₁ : ℝ) * (q : ℝ) := by
        have h1 : PairsGood.card ≤ Fintype.card (SlotPairIdx cnt) :=
          Finset.card_image_le.trans (Finset.card_filter_le _ _ |>.trans_eq (Finset.card_univ))
        have h2 : (2 * Fintype.card (SlotPairIdx cnt) : ℝ) ≤ (k₁ : ℝ) * (q : ℝ) := by
          exact_mod_cast h2card
        have h3 : (PairsGood.card : ℝ) ≤ (Fintype.card (SlotPairIdx cnt) : ℝ) := by
          exact_mod_cast h1
        linarith only [h2, h3]
      calc (BadFineP.card : ℝ)
          ≤ (#(PairsGood.filter fun pair ↦
              isBad pair.1.1 pair.2.1 (perm pair.1.1 pair.1.2)
                (perm pair.2.1 pair.2.2)) : ℝ) := hle1
        _ ≤ ∑ pair ∈ PairsGood, (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
              isBad pair.1.1 pair.2.1 uv.1 uv.2) : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := hperm
        _ ≤ 2 * β * (PairsGood.card : ℝ) := hsum_bnd
        _ = β * (2 * (PairsGood.card : ℝ)) := by ring
        _ ≤ β * ((k₁ : ℝ) * (q : ℝ)) := mul_le_mul_of_nonneg_left hPairsGood_card hβ.le
        _ = β * (k₁ : ℝ) * (q : ℝ) := by ring
    have htermB : 2 * ∑ p : SlotPairIdx cnt, ((s : ℝ) - ((dirPairs p).card : ℝ)) ≤
        (ε' / 32) * (2 * M : ℝ) := by
      have hpt : ∀ p : SlotPairIdx cnt, (s : ℝ) - ((dirPairs p).card : ℝ) ≤
          (if p ∈ BadFineP then (s : ℝ) else 0) + (ε' / 64) * (s : ℝ) := fun p ↦ by
        by_cases hbc : badCoarse (slotPairCoarse p false) (slotPairCoarse p true)
        · rw [hdp_bad p hbc, sub_self]
          positivity
        · by_cases hbf : isBad (slotPairCoarse p false) (slotPairCoarse p true)
              (slotIdx (p, false)).2 (slotIdx (p, true)).2
          · have hpMem : p ∈ BadFineP :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩, hbf⟩
            simp only [hpMem, ↓reduceIte]
            have h0 : (0 : ℝ) ≤ ((dirPairs p).card : ℝ) := Nat.cast_nonneg _
            have h1 : (0 : ℝ) ≤ (ε' / 64) * (s : ℝ) := by positivity
            linarith only [h0, h1]
          · have hpNmem : p ∉ BadFineP := fun h ↦ hbf (Finset.mem_filter.mp h).2
            simp only [hpNmem, ↓reduceIte, zero_add]
            refine hdp_good p hbc ?_
            have h1 : (slotIdx (p, false)).1 = slotPairCoarse p false :=
              slotSumMap_fst_eq _ _ _ _ p false
            have h2 : (slotIdx (p, true)).1 = slotPairCoarse p true :=
              slotSumMap_fst_eq _ _ _ _ p true
            simpa only [h1, h2] using hbf
      have h2fint : (2 * (Fintype.card (SlotPairIdx cnt) : ℝ)) ≤ (k₁ : ℝ) * (q : ℝ) := by
        exact_mod_cast h2card
      have hsum_step1 : ∑ p : SlotPairIdx cnt, ((s : ℝ) - ((dirPairs p).card : ℝ)) ≤
          (BadFineP.card : ℝ) * (s : ℝ) +
            (Fintype.card (SlotPairIdx cnt) : ℝ) * ((ε' / 64) * (s : ℝ)) := by
        have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hpt p
        have heq : ∑ p : SlotPairIdx cnt,
              ((if p ∈ BadFineP then (s : ℝ) else 0) + (ε' / 64) * (s : ℝ)) =
            (BadFineP.card : ℝ) * (s : ℝ) +
              (Fintype.card (SlotPairIdx cnt) : ℝ) * ((ε' / 64) * (s : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
        exact hle.trans_eq heq
      have hsum_step2 : (BadFineP.card : ℝ) * (s : ℝ) +
            (Fintype.card (SlotPairIdx cnt) : ℝ) * ((ε' / 64) * (s : ℝ)) ≤
          (β * (k₁ : ℝ) * (q : ℝ)) * (s : ℝ) +
            (Fintype.card (SlotPairIdx cnt) : ℝ) * ((ε' / 64) * (s : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hBadFineP_card (Nat.cast_nonneg s)) le_rfl
      have h1_mul : 2 * β * ((k₁ : ℝ) * (q : ℝ) * (s : ℝ)) ≤
          2 * (ε' / 128) * (2 * M : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hβ_bd (by norm_num)) hkqs_le (by positivity)
          (by positivity : (0 : ℝ) ≤ 2 * (ε' / 128))
      have h2_mul : (ε' / 64) * ((2 * (Fintype.card (SlotPairIdx cnt) : ℝ)) * (s : ℝ)) ≤
          (ε' / 64) * ((k₁ : ℝ) * (q : ℝ) * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2fint (Nat.cast_nonneg s))
          (by positivity : (0 : ℝ) ≤ ε' / 64)
      have h3_mul : (ε' / 64) * ((k₁ : ℝ) * (q : ℝ) * (s : ℝ)) ≤ (ε' / 64) * (2 * M : ℝ) :=
        mul_le_mul_of_nonneg_left hkqs_le (by positivity : (0 : ℝ) ≤ ε' / 64)
      calc 2 * ∑ p : SlotPairIdx cnt, ((s : ℝ) - ((dirPairs p).card : ℝ))
          ≤ 2 * ((BadFineP.card : ℝ) * (s : ℝ) +
              (Fintype.card (SlotPairIdx cnt) : ℝ) * ((ε' / 64) * (s : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_step1 (by norm_num)
        _ ≤ 2 * ((β * (k₁ : ℝ) * (q : ℝ)) * (s : ℝ) +
              (Fintype.card (SlotPairIdx cnt) : ℝ) * ((ε' / 64) * (s : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_step2 (by norm_num)
        _ = 2 * β * ((k₁ : ℝ) * (q : ℝ) * (s : ℝ)) +
              (ε' / 64) * ((2 * (Fintype.card (SlotPairIdx cnt) : ℝ)) * (s : ℝ)) := by ring
        _ ≤ 2 * (ε' / 128) * (2 * M : ℝ) + (ε' / 64) * ((k₁ : ℝ) * (q : ℝ) * (s : ℝ)) :=
            add_le_add h1_mul h2_mul
        _ ≤ (ε' / 64) * (2 * M : ℝ) + (ε' / 64) * (2 * M : ℝ) := by
            have : 2 * (ε' / 128) * (2 * M : ℝ) = (ε' / 64) * (2 * M : ℝ) := by ring
            rw [this]
            exact add_le_add le_rfl h3_mul
        _ = (ε' / 32) * (2 * M : ℝ) := by ring
    calc (ExcVerts.card : ℝ)
        = ((2 * M : ℝ) - 2 * (s : ℝ) * (Fintype.card (SlotPairIdx cnt) : ℝ)) +
          2 * ∑ p : SlotPairIdx cnt, ((s : ℝ) - ((dirPairs p).card : ℝ)) := hExc_eq
      _ ≤ (ε' / 64) * (2 * M : ℝ) + (ε' / 32) * (2 * M : ℝ) := add_le_add htermA htermB
      _ = (3 / 64) * ε' * (2 * M : ℝ) := by ring
  · obtain ⟨p, b, hwb⟩ := hExc_cov w hw
    obtain ⟨uv, huv, he_eq, _, _⟩ := hExc_match p b w hwb hw
    have huv_ne : uv.1 ≠ uv.2 := by
      have hnd : ¬ (matchedEdge hμ w : Sym2 (Fin (2 * M))).IsDiag := (matchedEdge hμ w).2
      rw [he_eq, Sym2.mk_isDiag_iff] at hnd
      exact hnd
    have hme_eq : matchedEdge hμ w = mkVertexPair uv.1 uv.2 huv_ne :=
      Subtype.ext (he_eq.trans (coe_mkVertexPair _ _ _).symm)
    refine ⟨p, b, hwb, ?_⟩
    rw [hme_eq]
    exact hdp_lam p uv huv huv_ne

/-! ### Helper 2: Bounding Critical Edge Ratio from the Slot Matching -/

private theorem criticalRatioPrime_le_of_slot_matching {M m k₁ q s : ℕ}
    (hM1 : 1 ≤ M) (hs : 16 ≤ s) (hqs_le : k₁ * q * s ≤ 2 * M)
    (lam : VertexPair (2 * M) → ℕ) (hlam : ∀ e, lam e < m)
    (A : Fin k₁ → Finset (Fin (2 * M))) (hA_card : ∀ i, #(A i) ≤ q * (s + 1))
    (B' : Fin k₁ → Fin q → Finset (Fin (2 * M)))
    (hB'_subA : ∀ i x, B' i x ⊆ A i) (hB'_card : ∀ i x, #(B' i x) = s)
    (hB'_disj : ∀ i x j y, (i, x) ≠ (j, y) → Disjoint (B' i x) (B' j y))
    {ε' η_cut β ζ ε_f δ_trunc G_val m_tile : ℝ}
    (hε' : 0 < ε') (hε'1 : ε' ≤ 1) (hG_le1 : G_val ≤ 1)
    (hζ0 : 0 ≤ ζ) (hε_f0 : 0 ≤ ε_f) (hδ_trunc0 : 0 ≤ δ_trunc)
    (hN_rem : (1 : ℝ) / ((2 * M : ℝ) - 1) ≤ ε' / 32)
    (hη_cond : η_cut = ε' / 32) (hβ_cond : β = ε' / 128)
    (hm_trunc : (m : ℝ) * (ζ + ε_f + δ_trunc) ≤ ε' / 24)
    (hm_tile : m_tile ≤ ε' / 8)
    (T : Fin k₁ → Fin k₁ → Fin m → ℝ) (hT0 : ∀ i j t, 0 ≤ T i j t)
    (p' : Fin k₁ → Fin k₁ → Fin m → ℝ) (hp'0 : ∀ i j c, 0 ≤ p' i j c)
    (hp'_trunc : ∀ i j U,
      ∑ c ∈ U, (pairColorDensity (pairColorOfLabeling lam hlam) c (A i) (A j) : ℝ) ≤
        ∑ c ∈ U, p' i j c + (m : ℝ) * δ_trunc)
    (badCoarse : Fin k₁ → Fin k₁ → Prop) [DecidableRel badCoarse]
    (hbadCoarse_card : ((Finset.univ.filter fun ij : Fin k₁ × Fin k₁ ↦
      badCoarse ij.1 ij.2).card : ℝ) ≤ η_cut * (k₁ : ℝ) ^ 2)
    (hbad_bound : ∀ i j, ¬ badCoarse i j →
      (by classical exact (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
        IsBadFinePair (pairColorOfLabeling lam hlam) A B' ε_f (ζ + ε_f) i j uv.1 uv.2) : ℝ)) ≤
        β * (q : ℝ) ^ 2)
    (hprob_crit :
      ∑ ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter (fun ij ↦ ¬ badCoarse ij.1 ij.2),
        (∑ t₁ : Fin m, ∑ t₂ : Fin m,
          (∑ j₁ : Fin k₁, T ij.1 j₁ t₁) * (∑ j₂ : Fin k₁, T ij.2 j₂ t₂) *
          ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c) ≤
        G_val + m_tile)
    (cnt : Fin k₁ → Fin k₁ → Fin m → ℕ)
    (hcnt_symm : ∀ i j t, cnt j i t = cnt i j t)
    (hcnt_even : ∀ i t, cnt i i t = 2 * (cnt i i t / 2))
    (hcnt_sum : ∀ i, ∑ jt : Fin k₁ × Fin m, cnt i jt.1 jt.2 ≤ q)
    (hcnt_le : ∀ i j t, (cnt i j t : ℝ) ≤ (k₁ : ℝ) * (q : ℝ) * T i j t)
    (perm : Fin k₁ → Equiv.Perm (Fin q))
    (μ : (⊤ : SimpleGraph (Fin (2 * M))).Subgraph) (hμ : μ.IsPerfectMatching)
    (ExcVerts : Finset (Fin (2 * M)))
    (hExc_le : (ExcVerts.card : ℝ) ≤ (3 / 64) * ε' * (2 * M : ℝ))
    (hExc_cov : ∀ w : Fin (2 * M), w ∉ ExcVerts → ∃ (p : SlotPairIdx cnt) (b : Bool),
      w ∈ B' (slotSumMap cnt hcnt_symm hcnt_even hcnt_sum (p, b)).1
        (perm (slotSumMap cnt hcnt_symm hcnt_even hcnt_sum (p, b)).1
          (slotSumMap cnt hcnt_symm hcnt_even hcnt_sum (p, b)).2) ∧
      lam (matchedEdge hμ w) ≤ (slotPairLabel p).val) :
    criticalRatioPrime (2 * M) lam μ ≤ G_val + ε' := by
  classical
  let N := 2 * M
  let S := pairColorOfLabeling lam hlam
  let slotMap := slotSumMap cnt hcnt_symm hcnt_even hcnt_sum
  let slotB : SlotPairIdx cnt × Bool → Finset (Fin N) :=
    fun pb ↦ B' (slotMap pb).1 (perm (slotMap pb).1 (slotMap pb).2)
  let CritOrd : Finset (Fin N × Fin N) := Finset.univ.filter fun uv ↦
    ∃ huv : uv.1 ≠ uv.2, IsCriticalEdge lam μ (mkVertexPair uv.1 uv.2 huv)
  have h2crit : 2 * {e : VertexPair N | IsCriticalEdge lam μ e}.ncard ≤ CritOrd.card := by
    let CritF := Finset.univ.filter fun e : VertexPair N ↦ IsCriticalEdge lam μ e
    let CritLt := CritOrd.filter fun uv : Fin N × Fin N ↦ uv.1 < uv.2
    let CritGt := CritOrd.filter fun uv : Fin N × Fin N ↦ uv.2 < uv.1
    have hCritF_eq : CritF.card = {e : VertexPair N | IsCriticalEdge lam μ e}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [CritF]
    have hLt_eq : CritLt.card = CritF.card := by
      refine Finset.card_bij
        (fun uv _ ↦ if h : uv.1 < uv.2 then mkVertexPair uv.1 uv.2 h.ne else
          mkVertexPair ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne Nat.zero_ne_one))
        (fun uv huv ↦ by
          obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp huv
          obtain ⟨_, hcrit⟩ := (Finset.mem_filter.mp hmem).2
          simpa [hlt, CritF] using hcrit)
        (fun u₁ h₁ u₂ h₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp h₁).2
          have h2 := (Finset.mem_filter.mp h₂).2
          simp only [h1, ↓reduceDIte, h2] at heq
          have hv : s(u₁.1, u₁.2) = s(u₂.1, u₂.2) :=
            (coe_mkVertexPair _ _ _).symm.trans
              ((congrArg Subtype.val heq).trans (coe_mkVertexPair _ _ _))
          rcases Sym2.eq_iff.mp hv with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Prod.ext ha hb
          · exact absurd (ha ▸ h1) (not_lt.mpr (hb ▸ h2.le)))
        (fun e he ↦ by
          rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ a b =>
            have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hs
            have hce : IsCriticalEdge lam μ ⟨s(a, b), hs⟩ := (Finset.mem_filter.mp he).2
            rcases lt_or_gt_of_ne hab with hlt | hlt
            · have hmv : mkVertexPair a b hab = ⟨s(a, b), hs⟩ :=
                Subtype.ext (coe_mkVertexPair a b hab)
              refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨hab, by rwa [hmv]⟩⟩, hlt⟩, ?_⟩
              simp only [hlt, ↓reduceDIte]
              exact hmv
            · have hmv : mkVertexPair b a hab.symm = ⟨s(a, b), hs⟩ :=
                Subtype.ext ((coe_mkVertexPair b a hab.symm).trans Sym2.eq_swap)
              refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨hab.symm, by rwa [hmv]⟩⟩, hlt⟩, ?_⟩
              simp only [hlt, ↓reduceDIte]
              exact hmv)
    have hGt_eq : CritGt.card = CritLt.card := by
      refine Finset.card_bij (fun uv _ ↦ uv.swap) (fun uv huv ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun uv huv ↦ ?_)
      · obtain ⟨hmem, hgt⟩ := Finset.mem_filter.mp huv
        obtain ⟨hne, hcrit⟩ := (Finset.mem_filter.mp hmem).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨hne.symm, by rwa [mkVertexPair_symm]⟩⟩, hgt⟩
      · obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp huv
        obtain ⟨hne, hcrit⟩ := (Finset.mem_filter.mp hmem).2
        exact ⟨uv.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨hne.symm, by rwa [mkVertexPair_symm]⟩⟩, hlt⟩, Prod.swap_swap uv⟩
    have hdisj : Disjoint CritLt CritGt := Finset.disjoint_left.mpr fun uv h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hsub : CritLt ∪ CritGt ⊆ CritOrd :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_card := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
    omega
  let C_exc := CritOrd.filter fun uv ↦ uv.1 ∈ ExcVerts ∨ uv.2 ∈ ExcVerts
  let BadCoarseF := (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter fun ij ↦ badCoarse ij.1 ij.2
  let C_coarse := BadCoarseF.biUnion fun ij ↦ A ij.1 ×ˢ A ij.2
  let BadFineF := (Finset.univ : Finset ((Fin k₁ × Fin q) × (Fin k₁ × Fin q))).filter fun ixjy ↦
    ¬ badCoarse ixjy.1.1 ixjy.2.1 ∧
      IsBadFinePair S A B' ε_f (ζ + ε_f) ixjy.1.1 ixjy.2.1 ixjy.1.2 ixjy.2.2
  let C_fine := BadFineF.biUnion fun ixjy ↦ B' ixjy.1.1 ixjy.1.2 ×ˢ B' ixjy.2.1 ixjy.2.2
  let GoodSlotPairs : Finset ((SlotPairIdx cnt × Bool) × (SlotPairIdx cnt × Bool)) :=
    Finset.univ.filter fun pbp ↦
      ¬ badCoarse (slotMap pbp.1).1 (slotMap pbp.2).1 ∧
      ¬ IsBadFinePair S A B' ε_f (ζ + ε_f) (slotMap pbp.1).1 (slotMap pbp.2).1
        (perm (slotMap pbp.1).1 (slotMap pbp.1).2) (perm (slotMap pbp.2).1 (slotMap pbp.2).2)
  let GoodCritSet : ((SlotPairIdx cnt × Bool) × (SlotPairIdx cnt × Bool)) →
      Finset (Fin N × Fin N) := fun pbp ↦
    (slotB pbp.1 ×ˢ slotB pbp.2).filter fun uv ↦ ∃ huv : uv.1 ≠ uv.2,
      lam (mkVertexPair uv.1 uv.2 huv) <
        max (slotPairLabel pbp.1.1).val (slotPairLabel pbp.2.1).val
  let C_good := GoodSlotPairs.biUnion GoodCritSet
  have hcover : CritOrd ⊆ C_exc ∪ C_coarse ∪ C_fine ∪ C_good := by
    intro uv huv
    simp only [Finset.mem_union]
    by_cases he : uv.1 ∈ ExcVerts ∨ uv.2 ∈ ExcVerts
    · exact .inl (.inl (.inl (Finset.mem_filter.mpr ⟨huv, he⟩)))
    push Not at he
    obtain ⟨h1ne, h2ne⟩ := he
    obtain ⟨p₁, b₁, hu1, hlam1⟩ := hExc_cov uv.1 h1ne
    obtain ⟨p₂, b₂, hv2, hlam2⟩ := hExc_cov uv.2 h2ne
    let pb₁ : SlotPairIdx cnt × Bool := (p₁, b₁)
    let pb₂ : SlotPairIdx cnt × Bool := (p₂, b₂)
    let i := (slotMap pb₁).1; let j := (slotMap pb₂).1
    let x := perm i (slotMap pb₁).2; let y := perm j (slotMap pb₂).2
    by_cases hbc : badCoarse i j
    · refine .inl (.inl (.inr (Finset.mem_biUnion.mpr ⟨(i, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩,
        Finset.mem_product.mpr ⟨hB'_subA i x hu1, hB'_subA j y hv2⟩⟩)))
    by_cases hbf : IsBadFinePair S A B' ε_f (ζ + ε_f) i j x y
    · refine .inl (.inr (Finset.mem_biUnion.mpr ⟨((i, x), (j, y)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc, hbf⟩,
        Finset.mem_product.mpr ⟨hu1, hv2⟩⟩))
    · obtain ⟨huv_ne, hcrit⟩ := (Finset.mem_filter.mp huv).2
      rw [isCriticalEdge_iff_lt_max_of_isPerfectMatching lam hμ huv_ne] at hcrit
      refine .inr (Finset.mem_biUnion.mpr ⟨(pb₁, pb₂),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc, hbf⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1, hv2⟩, huv_ne, ?_⟩⟩)
      exact lt_of_lt_of_le hcrit (max_le_max hlam1 hlam2)
  have hC_exc : (C_exc.card : ℝ) ≤ (3 / 32) * ε' * (N : ℝ) ^ 2 := by
    have hsub : C_exc ⊆ (ExcVerts ×ˢ (Finset.univ : Finset (Fin N))) ∪
        ((Finset.univ : Finset (Fin N)) ×ˢ ExcVerts) := fun uv huv ↦ by
      rcases (Finset.mem_filter.mp huv).2 with h | h
      · exact Finset.mem_union.mpr (.inl (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩))
    have hle1 : C_exc.card ≤ 2 * ExcVerts.card * N := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
      linarith
    have hExc_le' : (ExcVerts.card : ℝ) ≤ (3 / 64) * ε' * (N : ℝ) := by simpa [N] using hExc_le
    calc (C_exc.card : ℝ) ≤ 2 * (ExcVerts.card : ℝ) * (N : ℝ) := by exact_mod_cast hle1
      _ ≤ 2 * ((3 / 64) * ε' * (N : ℝ)) * (N : ℝ) := by gcongr
      _ = (3 / 32) * ε' * (N : ℝ) ^ 2 := by ring
  have hkqs_le : (k₁ : ℝ) * (q : ℝ) * (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqs_le
  have hC_coarse : (C_coarse.card : ℝ) ≤ (ε' / 16) * (N : ℝ) ^ 2 := by
    have hbi : C_coarse.card ≤ ∑ ij ∈ BadCoarseF, (A ij.1 ×ˢ A ij.2).card :=
      Finset.card_biUnion_le
    have hterm : ∀ ij ∈ BadCoarseF, ((A ij.1 ×ˢ A ij.2).card : ℝ) ≤
        2 * (q : ℝ) ^ 2 * (s : ℝ) ^ 2 := fun ij _ ↦ by
      rw [Finset.card_product, Nat.cast_mul]
      have h1 : (#(A ij.1) : ℝ) ≤ (q : ℝ) * ((s : ℝ) + 1) := by exact_mod_cast hA_card ij.1
      have h2 : (#(A ij.2) : ℝ) ≤ (q : ℝ) * ((s : ℝ) + 1) := by exact_mod_cast hA_card ij.2
      have hs16 : (16 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hs_sq : ((s : ℝ) + 1) ^ 2 ≤ 2 * (s : ℝ) ^ 2 := by nlinarith
      calc (#(A ij.1) : ℝ) * (#(A ij.2) : ℝ)
          ≤ ((q : ℝ) * ((s : ℝ) + 1)) * ((q : ℝ) * ((s : ℝ) + 1)) := by gcongr
        _ = (q : ℝ) ^ 2 * ((s : ℝ) + 1) ^ 2 := by ring
        _ ≤ (q : ℝ) ^ 2 * (2 * (s : ℝ) ^ 2) := by gcongr
        _ = 2 * (q : ℝ) ^ 2 * (s : ℝ) ^ 2 := by ring
    calc (C_coarse.card : ℝ) ≤ ∑ ij ∈ BadCoarseF, ((A ij.1 ×ˢ A ij.2).card : ℝ) := by
          exact_mod_cast hbi
      _ ≤ ∑ _ij ∈ BadCoarseF, (2 * (q : ℝ) ^ 2 * (s : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (BadCoarseF.card : ℝ) * (2 * (q : ℝ) ^ 2 * (s : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (η_cut * (k₁ : ℝ) ^ 2) * (2 * (q : ℝ) ^ 2 * (s : ℝ) ^ 2) := by gcongr
      _ = 2 * η_cut * ((k₁ : ℝ) * (q : ℝ) * (s : ℝ)) ^ 2 := by ring
      _ ≤ 2 * (ε' / 32) * (N : ℝ) ^ 2 := by rw [hη_cond]; gcongr
      _ = (ε' / 16) * (N : ℝ) ^ 2 := by ring
  have hC_fine : (C_fine.card : ℝ) ≤ (ε' / 128) * (N : ℝ) ^ 2 := by
    have hbi : C_fine.card ≤
        ∑ ixjy ∈ BadFineF, (B' ixjy.1.1 ixjy.1.2 ×ˢ B' ixjy.2.1 ixjy.2.2).card :=
      Finset.card_biUnion_le
    have hterm : ∀ ixjy ∈ BadFineF, ((B' ixjy.1.1 ixjy.1.2 ×ˢ B' ixjy.2.1 ixjy.2.2).card : ℝ) =
        (s : ℝ) ^ 2 := fun ixjy _ ↦ by
      rw [Finset.card_product, hB'_card, hB'_card, Nat.cast_mul, sq]
    have hfib : (BadFineF.card : ℝ) ≤ (k₁ : ℝ) ^ 2 * (β * (q : ℝ) ^ 2) := by
      have hnat : BadFineF.card = ∑ ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter
          (fun ij ↦ ¬ badCoarse ij.1 ij.2),
          ((Finset.univ : Finset (Fin q × Fin q)).filter fun xy ↦
            IsBadFinePair S A B' ε_f (ζ + ε_f) ij.1 ij.2 xy.1 xy.2).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun ixjy : (Fin k₁ × Fin q) × (Fin k₁ × Fin q) ↦
            (ixjy.1.1, ixjy.2.1)) (s := BadFineF)
          (t := (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter fun ij ↦ ¬ badCoarse ij.1 ij.2)
          fun ixjy hmem ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2.1⟩]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hnbc : ¬ badCoarse ij.1 ij.2 := (Finset.mem_filter.mp hij).2
        refine Finset.card_bij (fun ixjy _ ↦ (ixjy.1.2, ixjy.2.2))
          (fun ixjy hmem ↦ ?_) (fun p₁ h₁ p₂ h₂ heq ↦ ?_) (fun xy hxy ↦ ?_)
        · obtain ⟨hmem1, heq_ij⟩ := Finset.mem_filter.mp hmem
          have hbf := (Finset.mem_filter.mp hmem1).2.2
          rw [show ixjy.1.1 = ij.1 from congrArg Prod.fst heq_ij,
            show ixjy.2.1 = ij.2 from congrArg Prod.snd heq_ij] at hbf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbf⟩
        · have e1 := (Finset.mem_filter.mp h₁).2
          have e2 := (Finset.mem_filter.mp h₂).2
          have hx := (Prod.ext_iff.mp heq).1
          have hy := (Prod.ext_iff.mp heq).2
          exact Prod.ext (Prod.ext ((congrArg Prod.fst e1).trans (congrArg Prod.fst e2).symm) hx)
            (Prod.ext ((congrArg Prod.snd e1).trans (congrArg Prod.snd e2).symm) hy)
        · exact ⟨((ij.1, xy.1), (ij.2, xy.2)), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnbc, (Finset.mem_filter.mp hxy).2⟩, rfl⟩,
            rfl⟩
      have hcast : (BadFineF.card : ℝ) = ∑ ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter
          (fun ij ↦ ¬ badCoarse ij.1 ij.2),
          (#((Finset.univ : Finset (Fin q × Fin q)).filter fun xy ↦
            IsBadFinePair S A B' ε_f (ζ + ε_f) ij.1 ij.2 xy.1 xy.2) : ℝ) := by
        exact_mod_cast hnat
      rw [hcast]
      calc ∑ ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter (fun ij ↦ ¬ badCoarse ij.1 ij.2),
            (#((Finset.univ : Finset (Fin q × Fin q)).filter fun xy ↦
              IsBadFinePair S A B' ε_f (ζ + ε_f) ij.1 ij.2 xy.1 xy.2) : ℝ)
          ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter
              (fun ij ↦ ¬ badCoarse ij.1 ij.2), (β * (q : ℝ) ^ 2) :=
            Finset.sum_le_sum fun ij hij ↦ hbad_bound ij.1 ij.2 (Finset.mem_filter.mp hij).2
        _ ≤ ∑ _ij : Fin k₁ × Fin k₁, (β * (q : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              rw [hβ_cond]; positivity
        _ = (k₁ : ℝ) ^ 2 * (β * (q : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; ring
    calc (C_fine.card : ℝ)
        ≤ ∑ ixjy ∈ BadFineF, ((B' ixjy.1.1 ixjy.1.2 ×ˢ B' ixjy.2.1 ixjy.2.2).card : ℝ) := by
          exact_mod_cast hbi
      _ = (BadFineF.card : ℝ) * (s : ℝ) ^ 2 := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k₁ : ℝ) ^ 2 * (β * (q : ℝ) ^ 2)) * (s : ℝ) ^ 2 := by gcongr
      _ = β * ((k₁ : ℝ) * (q : ℝ) * (s : ℝ)) ^ 2 := by ring
      _ ≤ (ε' / 128) * (N : ℝ) ^ 2 := by rw [hβ_cond]; gcongr
  have hC_good : (C_good.card : ℝ) ≤ (N : ℝ) ^ 2 * (G_val + ε' / 8 + ε' / 24) := by
    have hpt : ∀ pbp ∈ GoodSlotPairs, (GoodCritSet pbp).card ≤
        ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max (slotPairLabel pbp.1.1)
          (slotPairLabel pbp.2.1)),
          ((slotB pbp.1 ×ˢ slotB pbp.2).filter fun uv ↦ S.colorOfPair uv.1 uv.2 = some c).card :=
      fun ⟨pb₁, pb₂⟩ _ ↦ by
        refine (Finset.card_le_card (t := (Finset.univ.filter fun c : Fin m ↦
          c < max (slotPairLabel pb₁.1) (slotPairLabel pb₂.1)).biUnion fun c ↦
            (slotB pb₁ ×ˢ slotB pb₂).filter fun uv ↦ S.colorOfPair uv.1 uv.2 = some c)
          fun uv huv ↦ ?_).trans Finset.card_biUnion_le
        obtain ⟨hmem, huv_ne, hlt⟩ := Finset.mem_filter.mp huv
        let c₀ : Fin m := ⟨lam (mkVertexPair uv.1 uv.2 huv_ne), hlam _⟩
        have hlt_fin : c₀ < max (slotPairLabel pb₁.1) (slotPairLabel pb₂.1) :=
          lt_max_iff.mpr (by simpa [Fin.lt_def, c₀] using lt_max_iff.mp hlt)
        refine Finset.mem_biUnion.mpr ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_fin⟩,
          Finset.mem_filter.mpr ⟨hmem, ?_⟩⟩
        exact (pairColorOfLabeling_colorOfPair_eq_some_iff lam hlam c₀).mpr ⟨huv_ne, rfl⟩
    have hpt_r : ∀ pbp ∈ GoodSlotPairs, ((GoodCritSet pbp).card : ℝ) ≤ (s : ℝ) ^ 2 *
        ((∑ c ∈ Finset.univ.filter (fun c : Fin m ↦
          c < max (slotPairLabel pbp.1.1) (slotPairLabel pbp.2.1)),
          p' (slotMap pbp.1).1 (slotMap pbp.2).1 c) + (m : ℝ) * (ζ + ε_f + δ_trunc)) := by
      rintro ⟨pb₁, pb₂⟩ hpbp
      obtain ⟨_, _, hbf⟩ := Finset.mem_filter.mp hpbp
      let i := (slotMap pb₁).1; let j := (slotMap pb₂).1
      let x := perm i (slotMap pb₁).2; let y := perm j (slotMap pb₂).2
      have hbf' := (not_congr (isBadFinePair_iff S A B' ε_f (ζ + ε_f) i j x y)).mp hbf
      have hne_ix : (i, x) ≠ (j, y) := fun h ↦ hbf' (.inl h)
      have hdisj_B : Disjoint (slotB pb₁) (slotB pb₂) := hB'_disj i x j y hne_ix
      have hdens_dev : ∀ c : Fin m,
          (pairColorDensity S c (slotB pb₁) (slotB pb₂) : ℝ) ≤
            (pairColorDensity S c (A i) (A j) : ℝ) + (ζ + ε_f) := fun c ↦ by
        have hlt_not : ¬ ζ + ε_f < |(pairColorDensity S c (B' i x) (B' j y) : ℝ) -
            pairColorDensity S c (A i) (A j)| := fun h ↦ hbf' (.inr (.inr ⟨c, h⟩))
        have hle := (abs_le.mp (not_lt.mp hlt_not)).2
        change (pairColorDensity S c (B' i x) (B' j y) : ℝ) -
          pairColorDensity S c (A i) (A j) ≤ ζ + ε_f at hle
        linarith
      let U := Finset.univ.filter fun c : Fin m ↦
        c < max (slotPairLabel pb₁.1) (slotPairLabel pb₂.1)
      have hcard_c : ∀ c : Fin m,
          (((slotB pb₁ ×ˢ slotB pb₂).filter fun uv ↦ S.colorOfPair uv.1 uv.2 = some c).card :
            ℝ) = (pairColorDensity S c (slotB pb₁) (slotB pb₂) : ℝ) * (s : ℝ) ^ 2 := fun c ↦ by
        have hrat := pairColorDensity_mul_card_of_disjoint S c hdisj_B
        have hreal : (pairColorDensity S c (slotB pb₁) (slotB pb₂) : ℝ) *
            ((#(slotB pb₁) : ℝ) * (#(slotB pb₂) : ℝ)) =
            (((slotB pb₁ ×ˢ slotB pb₂).filter fun uv ↦
              S.colorOfPair uv.1 uv.2 = some c).card : ℝ) := by exact_mod_cast hrat
        rw [← hreal, show #(slotB pb₁) = s from hB'_card i x,
          show #(slotB pb₂) = s from hB'_card j y]
        ring
      have hU_le : (U.card : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
      have hsum_d : ∑ c ∈ U, (pairColorDensity S c (slotB pb₁) (slotB pb₂) : ℝ) ≤
          ∑ c ∈ U, p' i j c + (m : ℝ) * (ζ + ε_f + δ_trunc) := by
        calc ∑ c ∈ U, (pairColorDensity S c (slotB pb₁) (slotB pb₂) : ℝ)
            ≤ ∑ c ∈ U, ((pairColorDensity S c (A i) (A j) : ℝ) + (ζ + ε_f)) :=
              Finset.sum_le_sum fun c _ ↦ hdens_dev c
          _ = (∑ c ∈ U, (pairColorDensity S c (A i) (A j) : ℝ)) + (U.card : ℝ) * (ζ + ε_f) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          _ ≤ (∑ c ∈ U, p' i j c + (m : ℝ) * δ_trunc) + (m : ℝ) * (ζ + ε_f) := by
              have hc0 : Fin m := ⟨0, by
                have := hlam (mkVertexPair ⟨0, by omega⟩ ⟨1, by omega⟩
                  (Fin.ne_of_val_ne Nat.zero_ne_one)); omega⟩
              have hnn : 0 ≤ ζ + ε_f := by
                have hle := not_lt.mp fun h ↦ hbf' (.inr (.inr ⟨hc0, h⟩))
                linarith [abs_nonneg ((pairColorDensity S hc0 (B' i x) (B' j y) : ℝ) -
                  pairColorDensity S hc0 (A i) (A j))]
              gcongr
              exact hp'_trunc i j U
          _ = ∑ c ∈ U, p' i j c + (m : ℝ) * (ζ + ε_f + δ_trunc) := by ring
      calc ((GoodCritSet (pb₁, pb₂)).card : ℝ)
          ≤ ∑ c ∈ U, (((slotB pb₁ ×ˢ slotB pb₂).filter fun uv ↦
              S.colorOfPair uv.1 uv.2 = some c).card : ℝ) := by
            exact_mod_cast hpt (pb₁, pb₂) hpbp
        _ = (s : ℝ) ^ 2 * ∑ c ∈ U, (pairColorDensity S c (slotB pb₁) (slotB pb₂) : ℝ) := by
            simp_rw [hcard_c, ← Finset.sum_mul, mul_comm]
        _ ≤ (s : ℝ) ^ 2 * (∑ c ∈ U, p' i j c + (m : ℝ) * (ζ + ε_f + δ_trunc)) := by
            gcongr
    have hSlotAll_card : (Fintype.card (SlotPairIdx cnt × Bool) : ℝ) ≤ (k₁ : ℝ) * (q : ℝ) := by
      have h1 : Fintype.card (SlotPairIdx cnt × Bool) ≤ k₁ * q := by
        rw [Fintype.card_prod, Fintype.card_bool, mul_comm,
          two_mul_card_slotPairIdx_eq cnt hcnt_symm hcnt_even]
        simpa only [Fintype.sum_prod_type] using (Finset.sum_le_sum fun i _ ↦ hcnt_sum i).trans_eq
          (by simp [Finset.sum_const, smul_eq_mul])
      exact_mod_cast h1
    let GoodCoarseSlots : Finset ((SlotPairIdx cnt × Bool) × (SlotPairIdx cnt × Bool)) :=
      Finset.univ.filter fun pbp ↦ ¬ badCoarse (slotMap pbp.1).1 (slotMap pbp.2).1
    have hsum_main :
        ∑ pbp ∈ GoodSlotPairs, (s : ℝ) ^ 2 *
          ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦
            c < max (slotPairLabel pbp.1.1) (slotPairLabel pbp.2.1)),
            p' (slotMap pbp.1).1 (slotMap pbp.2).1 c ≤
        (N : ℝ) ^ 2 * (G_val + m_tile) := by
      let g : ((SlotPairIdx cnt × Bool) × (SlotPairIdx cnt × Bool)) → ℝ := fun pbp ↦
        (s : ℝ) ^ 2 * ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦
          c < max (slotPairLabel pbp.1.1) (slotPairLabel pbp.2.1)),
          p' (slotMap pbp.1).1 (slotMap pbp.2).1 c
      have hsub1 : GoodSlotPairs ⊆ GoodCoarseSlots := fun pbp h ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩
      have hle1 : ∑ pbp ∈ GoodSlotPairs, g pbp ≤ ∑ pbp ∈ GoodCoarseSlots, g pbp :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ ↦
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun c _ ↦ hp'0 _ _ c))
      let Bucket : Fin k₁ → Fin m → Finset (SlotPairIdx cnt × Bool) := fun i t ↦
        Finset.univ.filter fun pb ↦ (slotMap pb).1 = i ∧ slotPairLabel pb.1 = t
      have hBucket_card : ∀ i t, ((Bucket i t).card : ℝ) ≤
          (k₁ : ℝ) * (q : ℝ) * ∑ j₁ : Fin k₁, T i j₁ t := fun i t ↦ by
        rw [card_slotLabel_eq cnt hcnt_symm hcnt_even hcnt_sum i t, Nat.cast_sum]
        calc ∑ j₁ : Fin k₁, (cnt i j₁ t : ℝ)
            ≤ ∑ j₁ : Fin k₁, (k₁ : ℝ) * (q : ℝ) * T i j₁ t :=
              Finset.sum_le_sum fun j₁ _ ↦ hcnt_le i j₁ t
          _ = (k₁ : ℝ) * (q : ℝ) * ∑ j₁ : Fin k₁, T i j₁ t := by
              simp_rw [mul_assoc, ← Finset.mul_sum]
      have hfib_eq : ∑ pbp ∈ GoodCoarseSlots, g pbp =
          ∑ ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter (fun ij ↦ ¬ badCoarse ij.1 ij.2),
            ∑ t₁ : Fin m, ∑ t₂ : Fin m,
              ((Bucket ij.1 t₁).card : ℝ) * ((Bucket ij.2 t₂).card : ℝ) * (s : ℝ) ^ 2 *
                ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c := by
        let key : (SlotPairIdx cnt × Bool) × (SlotPairIdx cnt × Bool) →
            (Fin k₁ × Fin k₁) × (Fin m × Fin m) :=
          fun pbp ↦ (((slotMap pbp.1).1, (slotMap pbp.2).1),
            (slotPairLabel pbp.1.1, slotPairLabel pbp.2.1))
        let Tkeys := ((Finset.univ : Finset (Fin k₁ × Fin k₁)).filter
          (fun ij ↦ ¬ badCoarse ij.1 ij.2)) ×ˢ (Finset.univ : Finset (Fin m × Fin m))
        rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := Tkeys)
          (fun pbp hp ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _⟩)]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦ ?_
        have hfib_set : GoodCoarseSlots.filter (fun pbp ↦ key pbp = (ij, (t₁, t₂))) =
            Bucket ij.1 t₁ ×ˢ Bucket ij.2 t₂ := by
          ext ⟨pb₁, pb₂⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            GoodCoarseSlots, Bucket, key, Prod.ext_iff]
          have hij_nbc : ¬ badCoarse ij.1 ij.2 := (Finset.mem_filter.mp hij).2
          constructor
          · rintro ⟨_, ⟨hi, hj⟩, ⟨ht1, ht2⟩⟩; exact ⟨⟨hi, ht1⟩, ⟨hj, ht2⟩⟩
          · rintro ⟨⟨hi, ht1⟩, ⟨hj, ht2⟩⟩
            refine ⟨?_, ⟨hi, hj⟩, ⟨ht1, ht2⟩⟩
            rw [hi, hj]; exact hij_nbc
        rw [hfib_set]
        have hconst : ∀ pbp ∈ Bucket ij.1 t₁ ×ˢ Bucket ij.2 t₂, g pbp = (s : ℝ) ^ 2 *
            ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c :=
          fun ⟨pb₁, pb₂⟩ hmem ↦ by
            obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hmem
            obtain ⟨hi, ht1⟩ := (Finset.mem_filter.mp hm1).2
            obtain ⟨hj, ht2⟩ := (Finset.mem_filter.mp hm2).2
            simp only [g, hi, hj, ht1, ht2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
          Nat.cast_mul]
        ring
      have hterm_le : ∀ ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter
          (fun ij ↦ ¬ badCoarse ij.1 ij.2),
          ∑ t₁ : Fin m, ∑ t₂ : Fin m,
            ((Bucket ij.1 t₁).card : ℝ) * ((Bucket ij.2 t₂).card : ℝ) * (s : ℝ) ^ 2 *
              ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c ≤
          (N : ℝ) ^ 2 * ∑ t₁ : Fin m, ∑ t₂ : Fin m,
            (∑ j₁ : Fin k₁, T ij.1 j₁ t₁) * (∑ j₂ : Fin k₁, T ij.2 j₂ t₂) *
              ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c := by
        intro ij _
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t₂ _ ↦ ?_
        have h1 := hBucket_card ij.1 t₁
        have h2 := hBucket_card ij.2 t₂
        have hc_nn : 0 ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂),
            p' ij.1 ij.2 c := Finset.sum_nonneg fun c _ ↦ hp'0 _ _ c
        have hTsum_nn : ∀ i t, 0 ≤ ∑ j₁ : Fin k₁, T i j₁ t := fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ hT0 _ _ _
        have hmul1 : ((Bucket ij.1 t₁).card : ℝ) * ((Bucket ij.2 t₂).card : ℝ) ≤
            ((k₁ : ℝ) * (q : ℝ) * ∑ j₁, T ij.1 j₁ t₁) *
              ((k₁ : ℝ) * (q : ℝ) * ∑ j₂, T ij.2 j₂ t₂) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _)
            (mul_nonneg (by positivity) (hTsum_nn _ _))
        calc ((Bucket ij.1 t₁).card : ℝ) * ((Bucket ij.2 t₂).card : ℝ) * (s : ℝ) ^ 2 *
              ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c
            ≤ ((k₁ : ℝ) * (q : ℝ) * ∑ j₁, T ij.1 j₁ t₁) *
                ((k₁ : ℝ) * (q : ℝ) * ∑ j₂, T ij.2 j₂ t₂) * (s : ℝ) ^ 2 *
              ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hmul1 (sq_nonneg _)) hc_nn
          _ = ((k₁ : ℝ) * (q : ℝ) * (s : ℝ)) ^ 2 *
              ((∑ j₁, T ij.1 j₁ t₁) * (∑ j₂, T ij.2 j₂ t₂) *
                ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c) := by
              ring
          _ ≤ (N : ℝ) ^ 2 * ((∑ j₁, T ij.1 j₁ t₁) * (∑ j₂, T ij.2 j₂ t₂) *
                ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkqs_le 2)
                (mul_nonneg (mul_nonneg (hTsum_nn _ _) (hTsum_nn _ _)) hc_nn)
      calc ∑ pbp ∈ GoodSlotPairs, g pbp
          ≤ ∑ pbp ∈ GoodCoarseSlots, g pbp := hle1
        _ = ∑ ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter (fun ij ↦ ¬ badCoarse ij.1 ij.2),
              ∑ t₁ : Fin m, ∑ t₂ : Fin m,
                ((Bucket ij.1 t₁).card : ℝ) * ((Bucket ij.2 t₂).card : ℝ) * (s : ℝ) ^ 2 *
                  ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c :=
            hfib_eq
        _ ≤ ∑ ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter (fun ij ↦ ¬ badCoarse ij.1 ij.2),
              (N : ℝ) ^ 2 * ∑ t₁ : Fin m, ∑ t₂ : Fin m,
                (∑ j₁, T ij.1 j₁ t₁) * (∑ j₂, T ij.2 j₂ t₂) *
                  ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c :=
            Finset.sum_le_sum hterm_le
        _ = (N : ℝ) ^ 2 * ∑ ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter
              (fun ij ↦ ¬ badCoarse ij.1 ij.2),
              ∑ t₁ : Fin m, ∑ t₂ : Fin m,
                (∑ j₁, T ij.1 j₁ t₁) * (∑ j₂, T ij.2 j₂ t₂) *
                  ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c := by
            rw [Finset.mul_sum]
        _ ≤ (N : ℝ) ^ 2 * (G_val + m_tile) := by gcongr
    have hsum_err : ∑ _pbp ∈ GoodSlotPairs, (s : ℝ) ^ 2 * ((m : ℝ) * (ζ + ε_f + δ_trunc)) ≤
        (N : ℝ) ^ 2 * (ε' / 24) := by
      have hG_card : (GoodSlotPairs.card : ℝ) ≤ ((k₁ : ℝ) * (q : ℝ)) ^ 2 := by
        have h1 : (GoodSlotPairs.card : ℝ) ≤
            (Fintype.card ((SlotPairIdx cnt × Bool) × (SlotPairIdx cnt × Bool)) : ℝ) := by
          exact_mod_cast Finset.card_le_univ GoodSlotPairs
        rw [Fintype.card_prod, Nat.cast_mul, ← sq] at h1
        exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hSlotAll_card 2)
      have hnn_mt : 0 ≤ (m : ℝ) * (ζ + ε_f + δ_trunc) := by positivity
      calc ∑ _pbp ∈ GoodSlotPairs, (s : ℝ) ^ 2 * ((m : ℝ) * (ζ + ε_f + δ_trunc))
          = (GoodSlotPairs.card : ℝ) * ((s : ℝ) ^ 2 * ((m : ℝ) * (ζ + ε_f + δ_trunc))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k₁ : ℝ) * (q : ℝ)) ^ 2 * ((s : ℝ) ^ 2 * ((m : ℝ) * (ζ + ε_f + δ_trunc))) := by
            gcongr
        _ = ((k₁ : ℝ) * (q : ℝ) * (s : ℝ)) ^ 2 * ((m : ℝ) * (ζ + ε_f + δ_trunc)) := by ring
        _ ≤ (N : ℝ) ^ 2 * (ε' / 24) := by gcongr
    calc (C_good.card : ℝ)
        ≤ ∑ pbp ∈ GoodSlotPairs, ((GoodCritSet pbp).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ pbp ∈ GoodSlotPairs, ((s : ℝ) ^ 2 *
            ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦
              c < max (slotPairLabel pbp.1.1) (slotPairLabel pbp.2.1)),
              p' (slotMap pbp.1).1 (slotMap pbp.2).1 c +
            (s : ℝ) ^ 2 * ((m : ℝ) * (ζ + ε_f + δ_trunc))) := by
          refine Finset.sum_le_sum fun pbp hp ↦ ?_
          have h1 := hpt_r pbp hp
          linarith only [h1]
      _ = (∑ pbp ∈ GoodSlotPairs, (s : ℝ) ^ 2 *
            ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦
              c < max (slotPairLabel pbp.1.1) (slotPairLabel pbp.2.1)),
              p' (slotMap pbp.1).1 (slotMap pbp.2).1 c) +
            ∑ _pbp ∈ GoodSlotPairs, (s : ℝ) ^ 2 * ((m : ℝ) * (ζ + ε_f + δ_trunc)) :=
          Finset.sum_add_distrib
      _ ≤ (N : ℝ) ^ 2 * (G_val + m_tile) + (N : ℝ) ^ 2 * (ε' / 24) := add_le_add hsum_main hsum_err
      _ ≤ (N : ℝ) ^ 2 * (G_val + ε' / 8) + (N : ℝ) ^ 2 * (ε' / 24) := by gcongr
      _ = (N : ℝ) ^ 2 * (G_val + ε' / 8 + ε' / 24) := by ring
  have hCritOrd_le : (CritOrd.card : ℝ) ≤ (N : ℝ) ^ 2 * (G_val + (127 / 384) * ε') := by
    have hcard_u : CritOrd.card ≤ C_exc.card + C_coarse.card + C_fine.card + C_good.card :=
      (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    have hcard_r : (CritOrd.card : ℝ) ≤
        (C_exc.card : ℝ) + (C_coarse.card : ℝ) + (C_fine.card : ℝ) + (C_good.card : ℝ) := by
      exact_mod_cast hcard_u
    linarith only [hcard_r, hC_exc, hC_coarse, hC_fine, hC_good]
  have hN_ge2 : (2 : ℕ) ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
    linarith only [this]
  have hchoose_eq : (((2 * M).choose 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right, show 2 * M = N from rfl]
    have hdiv2 : 2 ∣ N * (N - 1) := by
      have : N = 2 * M := rfl; rw [this, mul_assoc]; exact dvd_mul_right _ _
    rw [Nat.cast_div hdiv2 (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N),
      Nat.cast_one]
    simp
  have hcrit_div : criticalRatioPrime (2 * M) lam μ ≤
      (CritOrd.card : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    rw [criticalRatioPrime_apply, hchoose_eq, div_div_eq_mul_div,
      div_le_div_iff₀ (mul_pos hN_pos hN1_pos) (mul_pos hN_pos hN1_pos)]
    have h2crit_r : 2 * ({e : VertexPair N | IsCriticalEdge lam μ e}.ncard : ℝ) ≤
        (CritOrd.card : ℝ) := by exact_mod_cast h2crit
    have hNprod : 0 < (N : ℝ) * ((N : ℝ) - 1) := mul_pos hN_pos hN1_pos
    exact mul_le_mul_of_nonneg_right (by linarith only [h2crit_r]) hNprod.le
  have hcrit_bound : (CritOrd.card : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) ≤
      (G_val + (127 / 384) * ε') * ((N : ℝ) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1))) := by
    rw [← mul_div_assoc, mul_comm (G_val + (127 / 384) * ε')]
    exact div_le_div_of_nonneg_right hCritOrd_le (mul_pos hN_pos hN1_pos).le
  have hG_nonneg : 0 ≤ G_val + (127 / 384) * ε' := by
    have hcrit_nn : 0 ≤ (CritOrd.card : ℝ) := Nat.cast_nonneg _
    by_contra hneg; push Not at hneg
    have hlt : (N : ℝ) ^ 2 * (G_val + (127 / 384) * ε') < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hN_pos) hneg
    linarith only [hcrit_nn, hCritOrd_le, hlt]
  have hG_le2 : G_val + (127 / 384) * ε' ≤ 2 := by linarith only [hG_le1, hε'1]
  have hN2_div : (N : ℝ) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1)) = 1 + 1 / ((N : ℝ) - 1) := by
    field_simp; ring
  have hdiv_le : (N : ℝ) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1)) ≤ 1 + ε' / 32 := by
    have hN_rem' : (1 : ℝ) / ((N : ℝ) - 1) ≤ ε' / 32 := by simpa [N] using hN_rem
    rw [hN2_div]
    linarith only [hN_rem']
  have hprod_le : (G_val + (127 / 384) * ε') * (1 + ε' / 32) ≤ G_val + ε' := by
    calc (G_val + (127 / 384) * ε') * (1 + ε' / 32)
        = G_val + (127 / 384) * ε' + (G_val + (127 / 384) * ε') * (ε' / 32) := by ring
      _ ≤ G_val + (127 / 384) * ε' + 2 * (ε' / 32) := by gcongr
      _ ≤ G_val + ε' := by linarith only [hε']
  calc criticalRatioPrime (2 * M) lam μ
      ≤ (CritOrd.card : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := hcrit_div
    _ ≤ (G_val + (127 / 384) * ε') * ((N : ℝ) ^ 2 / ((N : ℝ) * ((N : ℝ) - 1))) := hcrit_bound
    _ ≤ (G_val + (127 / 384) * ε') * (1 + ε' / 32) := by gcongr
    _ ≤ G_val + ε' := hprod_le

/-! ### Finite-to-Graphon Bound and Exact `Remark 6` Limit Equivalence -/

/-- For every finite label count `m ≥ 1` and `ε > 0`,
`gammaPrimeAt m M ≤ graphonGammaPrimeInv m + ε` for all sufficiently large `M`. -/
theorem exists_nat_gammaPrimeAt_le_graphonGammaPrimeInv_add (m : ℕ) (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      gammaPrimeAt (m : ℕ∞) M ≤ graphonGammaPrimeInv (m : ℕ∞) + ε := by
  classical
  have : NeZero m := ⟨by omega⟩
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let δ_trunc : ℝ := min (1 / (2 * (m : ℝ))) (ε' / (32 * (m : ℝ)))
  have hδ_trunc : 0 < δ_trunc := lt_min (by positivity) (by positivity)
  have hδ_trunc_m : δ_trunc ≤ 1 / (2 * (m : ℝ)) := min_le_left _ _
  have hδ_trunc_e : (m : ℝ) * δ_trunc ≤ ε' / 32 := by
    have hmpos : (0 : ℝ) < m := by positivity
    calc (m : ℝ) * δ_trunc ≤ (m : ℝ) * (ε' / (32 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hmpos.le
      _ = ε' / 32 := by field_simp
  let δ_hall : ℝ := δ_trunc / 2
  have hδ_hall : 0 < δ_hall := by positivity
  have hδ_hall1 : δ_hall ≤ 1 := by
    have h1m : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * m)
      exact one_div_le_one_div_of_le (by norm_num) this
    dsimp only [δ_hall]
    linarith
  let ζ : ℝ := δ_trunc / 6
  have hζ : 0 < ζ := by positivity
  let β : ℝ := ε' / 128
  have hβ : 0 < β := by positivity
  let η_cut : ℝ := ε' / 32
  have hη_cut : 0 < η_cut := by positivity
  let ε_f : ℝ := min (δ_hall ^ 3 / 32)
    (min (δ_trunc / 6) (min (δ_hall * ε' / 512) (min (1 / 2) (β * η_cut / 12))))
  have hε_f : 0 < ε_f :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hreg_cond : 16 * (2 * ε_f) ≤ δ_hall ^ 3 := by
    have h_ef1 : ε_f ≤ δ_hall ^ 3 / 32 := min_le_left _ _
    linarith
  have hε_f_trunc : ε_f ≤ δ_trunc / 6 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hζ_cond : ζ + ε_f ≤ δ_trunc / 3 := by dsimp only [ζ]; linarith only [hε_f_trunc]
  have hm_trunc : (m : ℝ) * (ζ + ε_f + δ_trunc) ≤ ε' / 24 := by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : ζ + ε_f + δ_trunc ≤ 4 / 3 * δ_trunc := by linarith only [hζ_cond]
    calc (m : ℝ) * (ζ + ε_f + δ_trunc) ≤ (m : ℝ) * (4 / 3 * δ_trunc) := by gcongr
      _ = 4 / 3 * ((m : ℝ) * δ_trunc) := by ring
      _ ≤ 4 / 3 * (ε' / 32) := by gcongr
      _ = ε' / 24 := by ring
  have hloss_cond : 8 * ε_f / δ_hall ≤ ε' / 64 := by
    have h1 : ε_f ≤ δ_hall * ε' / 512 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [div_le_iff₀ hδ_hall]
    linarith
  have hε_f_half : ε_f ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_f_bad : ε_f ≤ β * η_cut / 12 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  let η_energy : ℝ := β * η_cut * ζ ^ 2 / 12
  have hη_energy : 0 < η_energy := by positivity
  let K₀ : ℕ := Nat.ceil (3 / (β * η_cut)) + 1
  have hK₀ : 1 ≤ K₀ := by omega
  let ε_tile : ℝ := ε' / (16 * (m : ℝ) * ((m : ℝ) + 1))
  have hε_tile : 0 < ε_tile := by positivity
  obtain ⟨R, hR1, hR_bound⟩ := exists_nat_symm_tile_size m hm hε_tile
  have : NeZero R := ⟨by omega⟩
  let a_fn : ℕ → ℕ := fun k ↦ Nat.ceil (128 * ((k : ℝ) + 1) * (m : ℝ) / ε') + 2
  obtain ⟨B_bound, hB_pos, hStrongReg⟩ := exists_pairColor_strong_regular (κ := Fin m) hK₀
    hη_energy (fun _ ↦ ε_f) (fun _ ↦ hε_f) a_fn (fun _ ↦ by dsimp [a_fn]; omega)
  let S_min : ℕ := Nat.ceil (128 / ε') + 16
  let M₀ : ℕ := max 1 (B_bound * max (B_bound + 2) S_min)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_left 1 _).trans hM
  have hM_mul : B_bound * max (B_bound + 2) S_min ≤ M := (le_max_right 1 _).trans hM
  let N := 2 * M
  have hSmin_pos : 1 ≤ S_min := by dsimp [S_min]; omega
  have hB_le_N : B_bound ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    have hle : B_bound ≤ B_bound * max (B_bound + 2) S_min :=
      Nat.le_mul_of_pos_right B_bound (by omega)
    omega
  have hN_rem : (1 : ℝ) / ((2 * M : ℝ) - 1) ≤ ε' / 32 := by
    have hM_Smin : S_min ≤ M := (Nat.le_mul_of_pos_left _ hB_pos |>.trans
      (Nat.mul_le_mul_left B_bound (le_max_right _ _))).trans hM_mul
    dsimp only [S_min] at hM_Smin
    have h128 : 128 / ε' ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (128 / ε') ≤ M))
    have h32 : 32 / ε' ≤ 128 / ε' := by rw [div_le_div_iff_of_pos_right hε']; norm_num
    have h2M1 : 32 / ε' ≤ 2 * (M : ℝ) - 1 := by
      have h16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 16 ≤ M)
      linarith only [h128, h32, h16]
    have hpos2M1 : (0 : ℝ) < 2 * (M : ℝ) - 1 := by
      have : 0 < 32 / ε' := by positivity
      linarith only [this, h2M1]
    rw [div_le_div_iff₀ hpos2M1 (by norm_num)]
    rw [div_le_iff₀ hε'] at h2M1
    linarith only [h2M1]
  have hm_enat : (1 : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast hm
  have hG_le1 : graphonGammaPrimeInv (m : ℕ∞) ≤ 1 := by
    rw [graphonGammaPrimeInv_of_one_le hm_enat]
    refine csSup_le ⟨_, _, isGraphonLabeling_zero hm_enat, rfl⟩ ?_
    rintro _ ⟨w, _, rfl⟩; exact graphonMinCritInv_le_one w
  rw [gammaPrimeAt_def]
  refine csSup_le ⟨_, (fun _ ↦ 0), (fun _ ↦ by exact_mod_cast hm), rfl⟩ ?_
  rintro _ ⟨lam, hlam_enat, rfl⟩
  have hlam : ∀ e, lam e < m := fun e ↦ ENat.natCast_lt_natCast.mp (hlam_enat e)
  let S := pairColorOfLabeling lam hlam
  obtain ⟨P, Q, hQP, hPeq, hQeq, hPK, hQmul, hQbd, hQirreg, hQenergy⟩ := hStrongReg S hB_le_N
  have hPne : P.parts.Nonempty := Finset.card_pos.mp (by omega)
  have hQ_pos : 0 < #Q.parts := by
    have h1 : 1 ≤ a_fn #P.parts := by dsimp [a_fn]; omega
    have h2 : 1 ≤ #P.parts := by omega
    nlinarith only [h1, h2, hQmul]
  have hdiv_ge : max (B_bound + 2) S_min ≤ Fintype.card (Fin N) / #Q.parts := by
    rw [Nat.le_div_iff_mul_le hQ_pos, Fintype.card_fin]
    have h1 : max (B_bound + 2) S_min * #Q.parts ≤ max (B_bound + 2) S_min * B_bound :=
      Nat.mul_le_mul_left _ hQbd
    have h2 : max (B_bound + 2) S_min * B_bound ≤ M := by rw [Nat.mul_comm]; exact hM_mul
    omega
  have hs_ge : #Q.parts + 2 ≤ Fintype.card (Fin N) / #Q.parts :=
    (Nat.add_le_add_right hQbd 2).trans ((le_max_left _ _).trans hdiv_ge)
  obtain ⟨k₁, q, s, A, B, B', hk₁_eq, hk₁, hq1, hQcard, hs_eq, _, hA_mem, hB_info, hB_card,
    hA_card, hdisj, hdiv_bds, _⟩ := exists_uniform_subparts hQP hPeq hQeq hPne hs_ge
  have : NeZero k₁ := ⟨by omega⟩
  have hB'_subA : ∀ i x, B' i x ⊆ A i := fun i x ↦ (hB_info i x).2.2.1.trans (hB_info i x).2.1
  have hB'_card : ∀ i x, #(B' i x) = s := fun i x ↦ (hB_info i x).2.2.2
  have hB'_disj : ∀ i x j y, (i, x) ≠ (j, y) → Disjoint (B' i x) (B' j y) := fun i x j y h ↦
    (hdisj i x j y h).2
  have hs_Smin : S_min ≤ s := by
    rw [hs_eq, ← hQcard]
    exact (le_max_right _ _).trans hdiv_ge
  have hs16 : 16 ≤ s := (by dsimp [S_min]; omega : 16 ≤ S_min).trans hs_Smin
  have hs_rem : (1 : ℝ) / (s : ℝ) ≤ ε' / 128 := by
    have hSmin' := hs_Smin
    dsimp only [S_min] at hSmin'
    have h128 : 128 / ε' ≤ (s : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (128 / ε') ≤ s))
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    rw [div_le_div_iff₀ hs_pos (by norm_num)]
    rw [div_le_iff₀ hε'] at h128
    linarith only [h128]
  have ha_le_q : a_fn k₁ ≤ q := by
    have hk₁_pos : 0 < k₁ := by omega
    have h1 : k₁ * a_fn k₁ ≤ k₁ * q := by
      rw [mul_comm k₁ (a_fn k₁), ← hQcard, hk₁_eq]; exact hQmul
    exact Nat.le_of_mul_le_mul_left h1 hk₁_pos
  have hq2 : 2 ≤ q := (by dsimp [a_fn]; omega : 2 ≤ a_fn k₁).trans ha_le_q
  have hq_rem : ((k₁ : ℝ) + 1) * (m : ℝ) ≤ (ε' / 128) * (q : ℝ) := by
    have ha' := ha_le_q
    dsimp only [a_fn] at ha'
    have h1 : 128 * ((k₁ : ℝ) + 1) * (m : ℝ) / ε' ≤ (q : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (128 * ((k₁ : ℝ) + 1) * (m : ℝ) / ε') ≤ q))
    rw [div_le_iff₀ hε'] at h1
    linarith only [h1]
  have hN_le : N ≤ 2 * (k₁ * q * s) := by
    have h1 : N ≤ k₁ * q * (s + 1) := by simpa [Fintype.card_fin] using hdiv_bds.2
    have h2 : k₁ * q * (s + 1) ≤ k₁ * q * (2 * s) :=
      Nat.mul_le_mul_left _ (by omega)
    linarith only [h1, h2]
  have hqs_le : k₁ * q * s ≤ 2 * M := by simpa [Fintype.card_fin] using hdiv_bds.1
  have h2M_le : 2 * M ≤ k₁ * q * (s + 1) := by simpa [Fintype.card_fin] using hdiv_bds.2
  let badCoarse : Fin k₁ → Fin k₁ → Prop := IsBadCoarsePair S A B' ε_f (ζ + ε_f) β
  have hbad_symm : ∀ i j, badCoarse j i ↔ badCoarse i j := fun i j ↦
    isBadCoarsePair_comm S (pairColorOfLabeling_rev lam hlam) A B' ε_f (ζ + ε_f) β i j
  have hbadCoarse_ncard := ncard_badCoarsePair_le S hQP hk₁ (by omega) (by omega) hN_le
    A B B' hA_mem (fun i x ↦ ⟨(hB_info i x).1, (hB_info i x).2.1⟩)
    (fun i x ↦ (hB_info i x).2.2.1) hB'_card hB_card
    (fun i x j y h ↦ (hdisj i x j y h).1) hε_f hε_f_half hζ hβ
    (by simpa [Fintype.card_fin] using hQirreg) hQenergy
  have hbadCoarse_card : ((Finset.univ.filter fun ij : Fin k₁ × Fin k₁ ↦
      badCoarse ij.1 ij.2).card : ℝ) ≤ η_cut * (k₁ : ℝ) ^ 2 := by
    have hnc : {ij : Fin k₁ × Fin k₁ |
        IsBadCoarsePair S A B' ε_f (ζ + ε_f) β ij.1 ij.2}.ncard =
        (Finset.univ.filter fun ij : Fin k₁ × Fin k₁ ↦ badCoarse ij.1 ij.2).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext ij; simp [badCoarse]
    have hK₀_le : 3 / (β * η_cut) ≤ (K₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (3 / (β * η_cut)) ≤ K₀))
    have hk₁_ge : (K₀ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_eq ▸ hPK
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hkq_ge : 3 / (β * η_cut) ≤ (k₁ : ℝ) * (q : ℝ) :=
      hK₀_le.trans (hk₁_ge.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hq_ge1))
    have h1div : 1 / ((k₁ : ℝ) * (q : ℝ)) ≤ (β * η_cut) / 3 := by
      have hpos2 : 0 < (k₁ : ℝ) * (q : ℝ) := by positivity
      rw [div_le_div_iff₀ hpos2 (by norm_num)]
      rw [div_le_iff₀ (by positivity)] at hkq_ge
      linarith only [hkq_ge]
    have h4e : 4 * ε_f ≤ (β * η_cut) / 3 := by linarith only [hε_f_bad]
    have h4eta : 4 * η_energy / ζ ^ 2 = (β * η_cut) / 3 := by
      dsimp [η_energy]; field_simp; ring
    have hdiv_β : (1 / ((k₁ : ℝ) * (q : ℝ)) + 4 * ε_f + 4 * η_energy / ζ ^ 2) / β ≤ η_cut := by
      rw [div_le_iff₀ hβ]; linarith only [h1div, h4e, h4eta]
    have hk2_nn : (0 : ℝ) ≤ (k₁ : ℝ) ^ 2 := by positivity
    rw [← hnc]
    exact hbadCoarse_ncard.trans (mul_le_mul_of_nonneg_right hdiv_β hk2_nn)
  have hbad_bound : ∀ i j, ¬ badCoarse i j →
      (by classical exact (#((Finset.univ : Finset (Fin q × Fin q)).filter fun uv ↦
        IsBadFinePair S A B' ε_f (ζ + ε_f) i j uv.1 uv.2) : ℝ)) ≤ β * (q : ℝ) ^ 2 :=
    fun i j hij ↦ card_badFinePair_le_of_not_isBadCoarsePair S A B' ε_f (ζ + ε_f) β hij
  let p_raw : Fin k₁ → Fin k₁ → Fin m → ℝ := fun i j c ↦ (pairColorDensity S c (A i) (A j) : ℝ)
  have hp_raw_symm : ∀ i j c, p_raw j i c = p_raw i j c := fun i j c ↦ by
    dsimp only [p_raw]
    simpa [S, pairColorOfLabeling_rev] using
      congrArg (Rat.cast (K := ℝ)) (pairColorDensity_swap S c (A i) (A j))
  have hp_raw_nn : ∀ i j c, 0 ≤ p_raw i j c := fun i j c ↦ by
    dsimp only [p_raw]; exact_mod_cast pairColorDensity_nonneg S c (A i) (A j)
  have hp_raw_sum : ∀ i j, ∑ c : Fin m, p_raw i j c = 1 := fun i j ↦ by
    have hne_pair : ((A i ×ˢ A j).filter fun p ↦ p.1 ≠ p.2).Nonempty := by
      have hu_ex : (B' i ⟨0, by omega⟩).Nonempty := Finset.card_pos.mp (by rw [hB'_card]; omega)
      have hv_ex : (B' j ⟨1, by omega⟩).Nonempty := Finset.card_pos.mp (by rw [hB'_card]; omega)
      obtain ⟨u, hu⟩ := hu_ex
      obtain ⟨v, hv⟩ := hv_ex
      have hdis := hB'_disj i ⟨0, by omega⟩ j ⟨1, by omega⟩ (by simp [Fin.ext_iff])
      have huv : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdis hu (heq ▸ hv)
      exact ⟨(u, v), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hB'_subA i _ hu, hB'_subA j _ hv⟩, huv⟩⟩
    have hq_sum := sum_pairColorDensity S (A i) (A j) hne_pair
    dsimp only [p_raw]
    exact_mod_cast hq_sum
  obtain ⟨_, p', _, hp'_symm, hp'0, hp'1, _, hp'_nz, hp'_trunc⟩ :=
    exists_symm_truncated_prob hm p_raw hp_raw_symm hp_raw_nn hp_raw_sum hδ_trunc hδ_trunc_m
  have hex_c₀' : ∀ i j : Fin k₁, ∃ c : Fin m, 0 < p' i j c := fun i j ↦ by
    by_contra hnot; push Not at hnot
    have hle0 : ∑ c : Fin m, p' i j c ≤ 0 := Finset.sum_nonpos fun c _ ↦ hnot c
    linarith only [hp'1 i j, hle0]
  let c₀_half' : Fin k₁ → Fin k₁ → Fin m := fun i j ↦ (hex_c₀' i j).choose
  let c₀' : Fin k₁ → Fin k₁ → Fin m := fun i j ↦ if i ≤ j then c₀_half' i j else c₀_half' j i
  have hc₀'_symm : ∀ i j, c₀' j i = c₀' i j := fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [c₀', h.le, not_le.mpr h]
    · rfl
    · simp [c₀', h.le, not_le.mpr h]
  have hp'_c₀' : ∀ i j, 0 < p' i j (c₀' i j) := fun i j ↦ by
    dsimp only [c₀']; split_ifs
    · exact (hex_c₀' i j).choose_spec
    · rw [hp'_symm]; exact (hex_c₀' j i).choose_spec
  obtain ⟨tile, htile_symm, htile_bad, htile_good, htile_disc⟩ :=
    exists_symm_truncated_tiles hm hR1 p' c₀' hp'_symm hc₀'_symm hp'0 hp'1 hp'_c₀'
      badCoarse (fun i j ↦ hbad_symm i j) hε_tile hR_bound
  let W := blockTileGraphon k₁ R tile
  have hW_lab : IsGraphonLabeling (m : ℕ∞) W :=
    isGraphonLabeling_blockTileGraphon (m : ℕ∞) rfl tile htile_symm
  have hW_min_lt : graphonMinCritInv W < graphonGammaPrimeInv (m : ℕ∞) + ε' / 16 := by
    have hle : graphonMinCritInv W ≤ graphonGammaPrimeInv (m : ℕ∞) := by
      rw [graphonGammaPrimeInv_of_one_le hm_enat]
      refine le_csSup ⟨1, ?_⟩ ⟨W, hW_lab, rfl⟩
      rintro _ ⟨w, _, rfl⟩; exact graphonMinCritInv_le_one w
    linarith only [hle, hε']
  have hM_crit_ex : ∃ y ∈ graphonCriticalMeasure W '' {M : I → I | IsMPInvolution M},
      y < graphonGammaPrimeInv (m : ℕ∞) + ε' / 16 := by
    rw [graphonMinCritInv_def] at hW_min_lt
    obtain ⟨M₀_inv, hM₀_inv⟩ := exists_isMPInvolution
    exact exists_lt_of_csInf_lt ⟨_, M₀_inv, hM₀_inv, rfl⟩ hW_min_lt
  obtain ⟨_, ⟨M_inv, hM_inv, rfl⟩, hM_crit_lt⟩ := hM_crit_ex
  have hM_meas : Measurable M_inv :=
    ((isMPBij_iff M_inv).mp ((isFixedFreeMPBij_iff M_inv).mp
      ((isMPInvolution_iff M_inv).mp hM_inv).1).1).2.measurable
  let T : Fin k₁ → Fin k₁ → Fin m → ℝ := transMeasTile tile M_inv
  have hT0 : ∀ i j t, 0 ≤ T i j t := fun i j t ↦ transMeasTile_nonneg tile M_inv i j t
  have hTsymm : ∀ i j t, T j i t = T i j t := fun i j t ↦
    transMeasTile_symm tile htile_symm hM_inv j i t
  have hTsum : ∀ i : Fin k₁, ∑ j : Fin k₁, ∑ t : Fin m, T i j t = 1 / (k₁ : ℝ) := fun i ↦
    sum_transMeasTile_eq tile hM_meas i
  have hT_bad : ∀ i j t, 0 < T i j t → badCoarse i j → t.val = m - 1 := fun i j t hpos hbc ↦ by
    obtain ⟨a, b, hab⟩ := exists_of_transMeasTile_pos hpos
    rw [← hab]
    exact htile_bad i j a b hbc
  have hT_good : ∀ i j t, 0 < T i j t → ¬ badCoarse i j →
      δ_trunc ≤ (pairColorDensity S t (A i) (A j) : ℝ) := fun i j t hpos hnbc ↦ by
    obtain ⟨a, b, hab⟩ := exists_of_transMeasTile_pos hpos
    have hp_pos : 0 < p' i j t := by rw [← hab]; exact htile_good i j a b hnbc
    exact hp'_nz i j t hp_pos.ne'
  let cnt := allocCount q T
  obtain ⟨perm, μ, hμ, ExcVerts, hExc_le, hExc_cov⟩ :=
    build_slot_matching hk₁ hq2 hs16 hm hqs_le h2M_le lam hlam A B' hB'_subA hB'_card hB'_disj
      hε' hδ_trunc rfl hδ_hall1 hζ hβ hε_f hreg_cond hζ_cond hloss_cond hq_rem hs_rem
      le_rfl T hT0 hTsymm hTsum badCoarse hbad_bound hT_bad hT_good cnt (allocCount_symm q T)
      (allocCount_diag_even q T) (sum_allocCount_le hk₁ T hT0 hTsymm hTsum)
      (q_sub_sum_allocCount_le hk₁ T hTsymm hTsum)
      (fun i j t hpos ↦ pos_of_allocCount_pos T hTsymm hpos)
  have hprob_crit := sum_probCrit_sub_graphonCrit_le tile p' hp'1 badCoarse
    (by positivity : 0 ≤ ((m : ℝ) + 1) * ε_tile) htile_disc hM_meas
  have hm_tile_eq : (m : ℝ) * (((m : ℝ) + 1) * ε_tile) = ε' / 16 := by
    dsimp [ε_tile]; field_simp
  have hprob_crit' :
      ∑ ij ∈ (Finset.univ : Finset (Fin k₁ × Fin k₁)).filter (fun ij ↦ ¬ badCoarse ij.1 ij.2),
        (∑ t₁ : Fin m, ∑ t₂ : Fin m,
          (∑ j₁ : Fin k₁, T ij.1 j₁ t₁) * (∑ j₂ : Fin k₁, T ij.2 j₂ t₂) *
          ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ c < max t₁ t₂), p' ij.1 ij.2 c) ≤
      graphonGammaPrimeInv (m : ℕ∞) +
        (graphonCriticalMeasure W M_inv - graphonGammaPrimeInv (m : ℕ∞) + ε' / 16) := by
    have : graphonGammaPrimeInv (m : ℕ∞) +
        (graphonCriticalMeasure W M_inv - graphonGammaPrimeInv (m : ℕ∞) + ε' / 16) =
        graphonCriticalMeasure W M_inv + (m : ℝ) * (((m : ℝ) + 1) * ε_tile) := by
      rw [hm_tile_eq]; ring
    rw [this]; exact hprob_crit
  have hm_tile_le : graphonCriticalMeasure W M_inv - graphonGammaPrimeInv (m : ℕ∞) + ε' / 16 ≤
      ε' / 8 := by linarith only [hM_crit_lt]
  have hcrit_le := criticalRatioPrime_le_of_slot_matching hM1 hs16 hqs_le lam hlam A hA_card B'
    hB'_subA hB'_card hB'_disj hε' hε'1 hG_le1 hζ.le hε_f.le hδ_trunc.le
    hN_rem rfl rfl hm_trunc hm_tile_le T hT0 p' hp'0
    hp'_trunc badCoarse hbadCoarse_card hbad_bound hprob_crit' cnt (allocCount_symm q T)
    (allocCount_diag_even q T) (sum_allocCount_le hk₁ T hT0 hTsymm hTsum)
    (fun i j t ↦ cast_allocCount_le T hT0 hTsymm i j t) perm μ hμ ExcVerts hExc_le hExc_cov
  rw [minCriticalRatioPrime_def]
  have hbnd : BddBelow (criticalRatioPrime (2 * M) lam '' {μ | μ.IsPerfectMatching}) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; rw [criticalRatioPrime_apply]; positivity⟩
  exact (csInf_le hbnd ⟨μ, hμ, rfl⟩).trans (by linarith only [hcrit_le, hM_crit_lt, hε'_le])

/-- Reverse inequality `gammaPrime ℓ ≤ graphonGammaPrimeInv ℓ` for all `ℓ : ℕ∞` (`1 ≤ ℓ`). -/
theorem gammaPrime_le_graphonGammaPrimeInv {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    gammaPrime ℓ ≤ graphonGammaPrimeInv ℓ := by
  by_cases htop : ℓ = ⊤
  · subst htop; rw [prop_linfty_gammaPrime, graphonGammaPrimeInv_top]
  · let m := ℓ.toNat
    have hm_eq : (m : ℕ∞) = ℓ := ENat.natCast_toNat htop
    have hm : 1 ≤ m := ENat.natCast_le_natCast.mp (hm_eq.symm ▸ hℓ)
    rw [gammaPrime_of_one_le hℓ]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨M₀, hM₀⟩ := exists_nat_gammaPrimeAt_le_graphonGammaPrimeInv_add m hm (half_pos hε)
    have hlimsup : limsup (gammaPrimeAt ℓ) atTop ≤ graphonGammaPrimeInv ℓ + ε / 2 :=
      limsup_le_of_le (isCoboundedUnder_le_gammaPrimeAt ℓ)
        (eventually_atTop.mpr ⟨M₀, fun M hM ↦ hm_eq ▸ hM₀ M hM⟩)
    linarith

/-- Exact graphon equivalence `graphonGammaPrimeInv ℓ = gammaPrime ℓ` for all `ℓ : ℕ∞`
(`1 ≤ ℓ`). -/
theorem graphonGammaPrimeInv_eq_gammaPrime {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    graphonGammaPrimeInv ℓ = gammaPrime ℓ :=
  le_antisymm (graphonGammaPrimeInv_le_gammaPrime hℓ) (gammaPrime_le_graphonGammaPrimeInv hℓ)

/-- Convergence of the finite-`M` minimax ratio `gammaPrimeAt ℓ M` to `gammaPrime ℓ` as
`M → ∞`, showing that `limsup` in Question 5 can be replaced by `lim`. -/
theorem tendsto_gammaPrimeAt {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    Tendsto (gammaPrimeAt ℓ) atTop (𝓝 (gammaPrime ℓ)) := by
  by_cases htop : ℓ = ⊤
  · subst htop; rw [prop_linfty_gammaPrime]; exact tendsto_gammaPrimeAt_top
  · let m := ℓ.toNat
    have hm_eq : (m : ℕ∞) = ℓ := ENat.natCast_toNat htop
    have hm : 1 ≤ m := ENat.natCast_le_natCast.mp (hm_eq.symm ▸ hℓ)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := exists_nat_gammaPrimeAt_le_graphonGammaPrimeInv_add m hm (half_pos hε)
    have hgp_eq : graphonGammaPrimeInv ℓ = gammaPrime ℓ := graphonGammaPrimeInv_eq_gammaPrime hℓ
    have hgt : gammaPrime ℓ - ε / 2 < graphonGammaPrimeInv ℓ := by linarith
    rw [graphonGammaPrimeInv_of_one_le hℓ] at hgt
    have hne_w : (graphonMinCritInv '' {lam : I → I → ℝ | IsGraphonLabeling ℓ lam}).Nonempty :=
      ⟨_, _, isGraphonLabeling_zero hℓ, rfl⟩
    obtain ⟨_, ⟨lam, hlam, rfl⟩, hlam_gt⟩ := exists_lt_of_lt_csSup hne_w hgt
    obtain ⟨M₂, hM₂⟩ :=
      exists_nat_graphonMinCritInv_lt_gammaPrimeAt hℓ htop hlam (half_pos hε)
    refine ⟨max M₁ M₂, fun M hM ↦ ?_⟩
    have hup : gammaPrimeAt ℓ M ≤ gammaPrime ℓ + ε / 2 := by
      rw [← hgp_eq, ← hm_eq]; exact hM₁ M ((le_max_left M₁ M₂).trans hM)
    have hlo : gammaPrime ℓ - ε < gammaPrimeAt ℓ M := by
      linarith [hM₂ M ((le_max_right M₁ M₂).trans hM)]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Combined statement of `Remark 6`: graphon equivalence and convergence for all `1 ≤ ℓ : ℕ∞`. -/
theorem remark6_equiv {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    graphonGammaPrimeInv ℓ = gammaPrime ℓ ∧
      Tendsto (gammaPrimeAt ℓ) atTop (𝓝 (gammaPrime ℓ)) :=
  ⟨graphonGammaPrimeInv_eq_gammaPrime hℓ, tendsto_gammaPrimeAt hℓ⟩

end Papers.arxiv_2310_06826
