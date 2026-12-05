module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.Defs
public import Papers.arxiv_2309_01800.ListDecProps
public import Papers.arxiv_2309_01800.ListDecSchur
public import Papers.arxiv_2309_01800.ListDecConcavity

import PaperLib.Analysis.Convex.SchurConcave
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Schur-Convexity of Expected `ℓ`-Plurality and Strict Drop Below `p_*(q, ℓ, L)`

This module formalizes uniform evaluation, Schur-convexity of expected `ℓ`-plurality,
`LSet` cardinality/supremum bounds, and the strict drop of `fLR ℓ (Pqlp q ℓ p) (uniformDist L)`
below `pStarLR q ℓ L` (`list-rec-function-property.tex`) for
`arXiv:2309.01800v1`:

1. `fLR_one_eq_fLD`, `fLR_uniformDist_eq`, `fLR_uniformDist_uniformDist`.
2. `isSchurConvexOn_sum_plurL`: Schur-convexity of expected `ℓ`-plurality on the nonnegative
   orthant.
3. `sup_lSet_sum_mem_Icc`, `Pqlp_div_eq_uniformDist`, `fLR_Pqlp_lt_pStarLR`.

## Formalization Notes

- The concavity claim in `\label{prop:lrschur_convex}` and `\label{thm:lrconcave}` are false for
  `ℓ ≥ 2` and omitted here; see `ListRecProps.lean` for the remaining true parts and Markov gap.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2309_01800

section UniformEvaluationLR

private lemma maxOmegaLR_one_eq_maxOmega {q L : ℕ} (hq : 1 ≤ q) (ω : Fin L → ℝ)
    (x : Fin L → Fin q) : maxOmegaLR 1 ω x = maxOmega ω x := by
  have hq0 : 0 < q := by omega
  rw [maxOmegaLR_def, maxOmega_def]; simp only [hq, hq0, dite_true]
  refine le_antisymm (Finset.sup'_le _ _ fun A _ ↦ ?_) (Finset.sup'_le _ _ fun a _ ↦ ?_)
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp A.2
    exact (Finset.sum_congr rfl fun i _ ↦ by simp [ha]).le.trans
      (Finset.le_sup' (f := fun c : Fin q ↦ ∑ i : Fin L, if x i = c then ω i else 0)
        (Finset.mem_univ a))
  · let A : LSet q 1 := ⟨{a}, Finset.card_singleton a⟩
    exact (Finset.sum_congr rfl fun i _ ↦ by simp [A]).le.trans
      (Finset.le_sup' (f := fun B : LSet q 1 ↦ ∑ i : Fin L, if x i ∈ B.1 then ω i else 0)
        (Finset.mem_univ A))

/-- For `1 ≤ q`, `fLR 1 P ω` reduces to `fLD P ω`. -/
theorem fLR_one_eq_fLD {q L : ℕ} (hq : 1 ≤ q) (P : Fin q → ℝ) (ω : Fin L → ℝ) :
    fLR 1 P ω = fLD P ω := by
  rw [fLR_def, fLD_def]; congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by rw [maxOmegaLR_one_eq_maxOmega hq ω x]

/-- Explicit expression for `fLR ℓ P (uniformDist L)` in terms of `plurL`. -/
theorem fLR_uniformDist_eq {q ℓ L : ℕ} (hℓq : ℓ ≤ q) (hL : 0 < L) (P : Fin q → ℝ) :
    fLR ℓ P (uniformDist L) =
      1 - (L : ℝ)⁻¹ * ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * (plurL ℓ x : ℝ) := by
  have hL_nn : (0 : ℝ) ≤ (L : ℝ)⁻¹ := (inv_pos.mpr (Nat.cast_pos.mpr hL)).le
  obtain ⟨A₀, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq)
  let _ : Nonempty (LSet q ℓ) := ⟨⟨A₀, hA₀.2⟩⟩
  have hmax : ∀ x : Fin L → Fin q,
      maxOmegaLR ℓ (uniformDist L) x = (L : ℝ)⁻¹ * (plurL ℓ x : ℝ) := fun x ↦ by
    rw [maxOmegaLR_def]; simp only [hℓq, dite_true, plurL_def]
    have hterm : ∀ A : LSet q ℓ, (∑ i : Fin L, if x i ∈ A.1 then uniformDist L i else 0) =
        (L : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin L ↦ x i ∈ A.1).card : ℝ) := fun A ↦ by
      rw [← Finset.sum_filter, Finset.sum_congr rfl (fun i _ ↦ uniformDist_apply L i),
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [hterm]
    refine le_antisymm (Finset.sup'_le _ _ fun A _ ↦ mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Finset.le_sup (f := fun A : LSet q ℓ ↦
        (Finset.univ.filter fun i : Fin L ↦ x i ∈ A.1).card) (Finset.mem_univ A))) hL_nn) ?_
    obtain ⟨B₀, _, hB₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun A : LSet q ℓ ↦ (Finset.univ.filter fun i : Fin L ↦ x i ∈ A.1).card)
    rw [← Finset.sup'_eq_sup Finset.univ_nonempty, hB₀]
    exact Finset.le_sup' (fun A : LSet q ℓ ↦
      (L : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin L ↦ x i ∈ A.1).card : ℝ)) (Finset.mem_univ B₀)
  rw [fLR_def]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hmax x]; ring

/-- Evaluation of `fLR` at `(uniformDist q, uniformDist L)` equals `pStarLR q ℓ L`
(`list-rec-function-property.tex`). -/
theorem fLR_uniformDist_uniformDist {q ℓ L : ℕ} :
    fLR ℓ (uniformDist q) (uniformDist L) = pStarLR q ℓ L := by
  by_cases hL : 0 < L
  · by_cases hℓq : ℓ ≤ q
    · rw [fLR_uniformDist_eq hℓq hL (uniformDist q), pStarLR_def]; congr 1
      have hprod : ∀ x : Fin L → Fin q, (∏ i : Fin L, uniformDist q (x i)) = (q : ℝ)⁻¹ ^ L :=
        fun x ↦ by rw [Finset.prod_congr rfl (fun i _ ↦ uniformDist_apply q (x i)),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp_rw [hprod, ← Finset.mul_sum]; ring
    · have hemp : IsEmpty (LSet q ℓ) := ⟨fun A ↦ hℓq (A.2 ▸ by simpa using Finset.card_le_univ A.1)⟩
      have hplur : ∀ x : Fin L → Fin q, plurL ℓ x = 0 := fun x ↦ by
        rw [plurL_def, Finset.univ_eq_empty, Finset.sup_empty]; rfl
      rw [fLR_def, pStarLR_def]; simp [maxOmegaLR_def, hℓq, hplur]
  · have hL0 : L = 0 := by omega
    subst hL0; rw [fLR_def, pStarLR_def]; simp [maxOmegaLR_def, uniformDist_apply]

end UniformEvaluationLR

section SchurConvexityLR

private lemma bernstein_symm_pinch (m : ℕ) (ψ : ℕ → ℝ)
    (hψ_conv : ∀ k, k + 2 ≤ m → 2 * ψ (k + 1) ≤ ψ k + ψ (k + 2))
    (hψ_symm : ∀ k ≤ m, ψ (m - k) = ψ k)
    {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * ((1 - t) * x + t * y) ^ k * (t * x + (1 - t) * y) ^ (m - k) * ψ k ≤
    ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ k * y ^ (m - k) * ψ k := by
  by_cases hs : x + y = 0
  · rw [show x = 0 by linarith, show y = 0 by linarith]; simp
  · have hs_pos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hs)
    let α : ℝ := x / (x + y)
    let B := fun β : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * β ^ k * (1 - β) ^ (m - k) * ψ k
    have hscale : ∀ β : ℝ, ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℝ) * ((x + y) * β) ^ k * ((x + y) * (1 - β)) ^ (m - k) * ψ k =
        (x + y) ^ m * B β := fun β ↦ by
      dsimp only [B]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_pow, mul_pow, show (Nat.choose m k : ℝ) * ((x + y) ^ k * β ^ k) *
          ((x + y) ^ (m - k) * (1 - β) ^ (m - k)) * ψ k = ((x + y) ^ k * (x + y) ^ (m - k)) *
            ((Nat.choose m k : ℝ) * β ^ k * (1 - β) ^ (m - k) * ψ k) from by ring,
        ← pow_add, Nat.add_sub_of_le hkm]
    rw [show (1 - t) * x + t * y = (x + y) * ((1 - t) * α + t * (1 - α)) by
          dsimp only [α]; field_simp [hs_pos.ne']; ring,
      show t * x + (1 - t) * y = (x + y) * (1 - ((1 - t) * α + t * (1 - α))) by
          dsimp only [α]; field_simp [hs_pos.ne']; ring,
      hscale ((1 - t) * α + t * (1 - α)),
      show (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ k * y ^ (m - k) * ψ k) =
        (x + y) ^ m * B α by
          rw [← hscale α]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show (x + y) * α = x by dsimp only [α]; field_simp [hs_pos.ne'],
            show (x + y) * (1 - α) = y by dsimp only [α]; field_simp [hs_pos.ne']; ring]]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs_pos.le m)
    have hα0 : 0 ≤ α := div_nonneg hx hs_pos.le
    have hα1 : α ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
    have hconv := (bernstein_symm_convexOn m ψ hψ_conv).2 ⟨hα0, hα1⟩
      ⟨sub_nonneg.mpr hα1, by linarith⟩ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have hsymm : B (1 - α) = B α := by
      dsimp only [B]; rw [← Finset.sum_range_reflect _ (m + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show m + 1 - 1 - k = m - k by omega, Nat.choose_symm hkm, Nat.sub_sub_self hkm,
        sub_sub_cancel, hψ_symm k hkm]; ring
    change B ((1 - t) • α + t • (1 - α)) ≤ (1 - t) • B α + t • B (1 - α) at hconv
    simpa only [smul_eq_mul, hsymm, ← add_mul, sub_add_cancel, one_mul] using hconv

private lemma sum_powerset_eq_bernstein {L : ℕ} (I : Finset (Fin L)) (p₁ p₂ : ℝ) (ψ : ℕ → ℝ) :
    ∑ S ∈ I.powerset, p₁ ^ S.card * p₂ ^ (I.card - S.card) * ψ S.card =
      ∑ k ∈ Finset.range (I.card + 1),
        (Nat.choose I.card k : ℝ) * p₁ ^ k * p₂ ^ (I.card - k) * ψ k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := I.powerset) (t := Finset.range (I.card + 1))
    (g := Finset.card) (fun S hS ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : I.powerset.filter (fun S ↦ S.card = k) = I.powersetCard k := by
    ext S; simp [Finset.mem_powersetCard, Finset.mem_powerset]
  rw [hfilt, Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring

private lemma plurL_comp_equiv {q ℓ L : ℕ} (σ : Equiv.Perm (Fin q)) (x : Fin L → Fin q) :
    plurL ℓ (σ ∘ x) = plurL ℓ x := by
  have hle : ∀ (τ : Equiv.Perm (Fin q)) (y : Fin L → Fin q), plurL ℓ (τ ∘ y) ≤ plurL ℓ y := by
    intro τ y; rw [plurL_def, plurL_def]; refine Finset.sup_le fun A _ ↦ ?_
    let B : LSet q ℓ := ⟨A.1.map τ.symm.toEmbedding, by rw [Finset.card_map, A.2]⟩
    have hc : (Finset.univ.filter fun i : Fin L ↦ (τ ∘ y) i ∈ A.1).card =
        (Finset.univ.filter fun i : Fin L ↦ y i ∈ B.1).card := by
      congr 1; ext i; simp [B, Function.comp_apply]
    exact hc ▸ Finset.le_sup (f := fun C : LSet q ℓ ↦
      (Finset.univ.filter fun i : Fin L ↦ y i ∈ C.1).card) (Finset.mem_univ B)
  exact le_antisymm (hle σ x) (by simpa [Function.comp_def] using hle σ.symm (σ ∘ x))

private lemma mkX_mem_mask_fiber {q ℓ L : ℕ} (a b : Fin q) (hab : a ≠ b)
    (z : Fin L → Option (Fin q)) (hz : ∀ i : Fin L, z i ≠ some a ∧ z i ≠ some b)
    (I : Finset (Fin L)) (hI : I = Finset.univ.filter fun i : Fin L ↦ z i = none) (Q : Fin q → ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦
        (fun i ↦ if x i = a ∨ x i = b then none else some (x i)) = z),
      (∏ i : Fin L, Q (x i)) * (plurL ℓ x : ℝ)) =
    ∑ S ∈ I.powerset, (∏ i : Fin L, Q (Option.getD (z i) (if i ∈ S then a else b))) *
      (plurL ℓ (fun i ↦ Option.getD (z i) (if i ∈ S then a else b)) : ℝ) := by
  let mkX : Finset (Fin L) → (Fin L → Fin q) :=
    fun S i ↦ Option.getD (z i) (if i ∈ S then a else b)
  refine (Finset.sum_bij (fun S _ ↦ mkX S) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro S _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩
    rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
    · by_cases hiS : i ∈ S <;> simp [mkX, hzi, hiS]
    · have hca : c ≠ a := fun h ↦ (hz i).1 (hzi.trans (congrArg some h))
      have hcb : c ≠ b := fun h ↦ (hz i).2 (hzi.trans (congrArg some h))
      simp [mkX, hzi, hca, hcb]
  · intro S₁ hS₁ S₂ hS₂ heq; ext i
    have hsub : ∀ {S₁ S₂ : Finset (Fin L)}, S₁ ⊆ I →
        (∀ i, mkX S₁ i = mkX S₂ i) → i ∈ S₁ → i ∈ S₂ := fun hS₁ hmk hi ↦ by
      have hiI := hS₁ hi; rw [hI] at hiI
      have hv := hmk i
      simp only [mkX, (Finset.mem_filter.mp hiI).2, Option.getD_none, hi, ↓reduceIte] at hv
      split_ifs at hv with hi2 <;> [exact hi2; exact absurd hv hab]
    exact ⟨hsub (Finset.mem_powerset.mp hS₁) (congrFun heq),
      hsub (Finset.mem_powerset.mp hS₂) (fun k ↦ (congrFun heq k).symm)⟩
  · intro x hx
    refine ⟨I.filter (fun i ↦ x i = a), Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      funext fun i ↦ ?_⟩
    have hmi := congrFun (Finset.mem_filter.mp hx).2 i
    rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
    · have hiI : i ∈ I := hI ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩
      simp only [mkX, hzi, Option.getD_none, Finset.mem_filter, hiI, true_and] at hmi ⊢
      by_cases hxa : x i = a <;> by_cases hxb : x i = b <;> simp [hxa, hxb, hab.symm] at hmi ⊢
    · simp only [mkX, hzi, Option.getD_some] at hmi ⊢
      by_cases hxab : x i = a ∨ x i = b
      · simp [hxab] at hmi
      · simp only [hxab, ↓reduceIte, Option.some.injEq] at hmi; exact hmi.symm

private lemma mkX_prod_eq {q L : ℕ} (a b : Fin q) (z : Fin L → Option (Fin q))
    (I : Finset (Fin L)) (hI : I = Finset.univ.filter fun i : Fin L ↦ z i = none)
    (P Q : Fin q → ℝ) (hQ_out : ∀ i ∉ I, Q (Option.getD (z i) a) = P (Option.getD (z i) a))
    {S : Finset (Fin L)} (hS : S ∈ I.powerset) :
    (∏ i : Fin L, Q (Option.getD (z i) (if i ∈ S then a else b))) =
      (∏ i ∈ Finset.univ \ I, P (Option.getD (z i) a)) *
        (Q a ^ S.card * Q b ^ (I.card - S.card)) := by
  let mkX : Finset (Fin L) → (Fin L → Fin q) :=
    fun S i ↦ Option.getD (z i) (if i ∈ S then a else b)
  have hSI : S ⊆ I := Finset.mem_powerset.mp hS
  rw [← Finset.prod_sdiff (Finset.subset_univ I)]
  have h1 : ∏ i ∈ Finset.univ \ I, Q (mkX S i) =
      ∏ i ∈ Finset.univ \ I, P (Option.getD (z i) a) :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
      rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
      · exact absurd (hI ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩) hiI
      · simpa [mkX, hzi] using hQ_out i hiI
  have hS' : ∏ i ∈ S, Q (mkX S i) = Q a ^ S.card := by
    rw [Finset.prod_congr rfl (fun i hi ↦ show Q (mkX S i) = Q a by
        have hiI := hSI hi; rw [hI] at hiI
        simp [mkX, (Finset.mem_filter.mp hiI).2, hi]), Finset.prod_const]
  have hIS : ∏ i ∈ I \ S, Q (mkX S i) = Q b ^ (I.card - S.card) := by
    rw [Finset.prod_congr rfl (fun i hi ↦ show Q (mkX S i) = Q b by
        have hiI := (Finset.mem_sdiff.mp hi).1; rw [hI] at hiI
        simp [mkX, (Finset.mem_filter.mp hiI).2, (Finset.mem_sdiff.mp hi).2]),
      Finset.prod_const, Finset.card_sdiff_of_subset hSI]
  rw [h1, ← Finset.prod_sdiff hSI, hIS, hS']; ring

private lemma plurL_mkX_eq {q ℓ L : ℕ} (a b : Fin q)
    (z : Fin L → Option (Fin q)) (hz : ∀ i : Fin L, z i ≠ some a ∧ z i ≠ some b)
    (I : Finset (Fin L)) (hI : I = Finset.univ.filter fun i : Fin L ↦ z i = none) :
    let mkX : Finset (Fin L) → (Fin L → Fin q) :=
      fun S i ↦ Option.getD (z i) (if i ∈ S then a else b)
    let c0 : LSet q ℓ → ℕ := fun A ↦
      (Finset.univ.filter fun i : Fin L ↦ i ∉ I ∧ Option.getD (z i) a ∈ A.1).card
    let F0 := Finset.univ.filter fun A : LSet q ℓ ↦ (a ∈ A.1 ∧ b ∈ A.1) ∨ (a ∉ A.1 ∧ b ∉ A.1)
    let F1 := Finset.univ.filter fun A : LSet q ℓ ↦ a ∈ A.1 ∧ b ∉ A.1
    let M0 : ℕ := F0.sup fun A ↦ c0 A + if a ∈ A.1 then I.card else 0
    let C : ℕ := F1.sup c0
    ∀ S ∈ I.powerset,
      plurL ℓ (mkX S) =
        if F1.Nonempty then max M0 (C + max S.card (I.card - S.card)) else M0 := by
  intro mkX c0 F0 F1 M0 C S hS
  have hSI : S ⊆ I := Finset.mem_powerset.mp hS
  have hcnt : ∀ A : LSet q ℓ, (Finset.univ.filter fun i : Fin L ↦ mkX S i ∈ A.1).card =
      c0 A + if a ∈ A.1 then (if b ∈ A.1 then I.card else S.card)
             else (if b ∈ A.1 then I.card - S.card else 0) := fun A ↦ by
    rw [← Finset.card_filter_add_card_filter_not (fun i : Fin L ↦ i ∈ I)]
    have hout : ((Finset.univ.filter fun i : Fin L ↦ mkX S i ∈ A.1).filter
        fun i : Fin L ↦ ¬ i ∈ I).card = c0 A := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
      · have hiI : i ∈ I := hI ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩
        simp [hiI]
      · simp [mkX, hzi, show i ∉ I from fun h ↦ by simp [hI, hzi] at h, and_comm]
    have hsub : (Finset.univ.filter fun i : Fin L ↦ mkX S i ∈ A.1).filter
        (fun i : Fin L ↦ i ∈ I) = I.filter fun i : Fin L ↦ (if i ∈ S then a else b) ∈ A.1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hzi : i ∈ I → z i = none := fun hi ↦ by rw [hI] at hi; exact (Finset.mem_filter.mp hi).2
      exact ⟨fun ⟨hx, hi⟩ ↦ ⟨hi, by simpa [mkX, hzi hi] using hx⟩,
        fun ⟨hi, hx⟩ ↦ ⟨by simpa [mkX, hzi hi] using hx, hi⟩⟩
    have hin : ((Finset.univ.filter fun i : Fin L ↦ mkX S i ∈ A.1).filter
        fun i : Fin L ↦ i ∈ I).card =
        if a ∈ A.1 then (if b ∈ A.1 then I.card else S.card)
        else (if b ∈ A.1 then I.card - S.card else 0) := by
      rw [hsub]; by_cases ha : a ∈ A.1 <;> by_cases hb : b ∈ A.1
      · simp [ha, hb, show (I.filter fun i ↦ (if i ∈ S then a else b) ∈ A.1) = I from
          Finset.filter_true_of_mem fun i _ ↦ by split_ifs <;> assumption]
      · simp [ha, hb, show (I.filter fun i ↦ (if i ∈ S then a else b) ∈ A.1) = S from by
          ext i; simp only [Finset.mem_filter]
          exact ⟨fun ⟨_, h⟩ ↦ by split_ifs at h with hi <;> [exact hi; exact absurd h hb],
            fun hi ↦ ⟨hSI hi, by simp [hi, ha]⟩⟩]
      · simp [ha, hb, show (I.filter fun i ↦ (if i ∈ S then a else b) ∈ A.1) = I \ S from by
          ext i; simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨hiI, h⟩ ↦ ⟨hiI, fun hiS ↦ ha (by simpa [hiS] using h)⟩,
            fun ⟨hiI, hiS⟩ ↦ ⟨hiI, by simp [hiS, hb]⟩⟩, Finset.card_sdiff_of_subset hSI]
      · simp [ha, hb, show (I.filter fun i ↦ (if i ∈ S then a else b) ∈ A.1) = ∅ from
          Finset.filter_eq_empty_iff.mpr fun i _ ↦ by split_ifs <;> assumption]
    rw [hout, hin]; omega
  let sw : LSet q ℓ → LSet q ℓ := fun A ↦
    ⟨A.1.map (Equiv.swap a b).toEmbedding, by rw [Finset.card_map, A.2]⟩
  have hsw_c0 : ∀ A : LSet q ℓ, c0 (sw A) = c0 A := fun A ↦ by
    dsimp only [c0]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hiI : i ∈ I
    · simp [hiI]
    · rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
      · exact absurd (hI ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzi⟩) hiI
      · have hca : c ≠ a := fun h ↦ (hz i).1 (hzi.trans (congrArg some h))
        have hcb : c ≠ b := fun h ↦ (hz i).2 (hzi.trans (congrArg some h))
        simp only [hiI, not_false_eq_true, hzi, Option.getD_some, true_and, sw, Finset.mem_map,
          Equiv.coe_toEmbedding]
        exact ⟨fun ⟨y, hy, hyc⟩ ↦ by rwa [← (Equiv.swap a b).injective
            (hyc.trans (Equiv.swap_apply_of_ne_of_ne hca hcb).symm)],
          fun hcA ↦ ⟨c, hcA, Equiv.swap_apply_of_ne_of_ne hca hcb⟩⟩
  let F2 := Finset.univ.filter fun A : LSet q ℓ ↦ a ∉ A.1 ∧ b ∈ A.1
  have hsup_sw : ∀ F₁ F₂ : Finset (LSet q ℓ), (∀ A ∈ F₁, sw A ∈ F₂) → F₁.sup c0 ≤ F₂.sup c0 :=
    fun _ _ hF ↦ Finset.sup_le fun A hA ↦ (hsw_c0 A) ▸ Finset.le_sup (hF A hA)
  have hF2_eq : F2.sup c0 = C := le_antisymm
    (hsup_sw F2 F1 fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [sw, (Finset.mem_filter.mp hA).2.2], by simp [sw, (Finset.mem_filter.mp hA).2.1]⟩)
    (hsup_sw F1 F2 fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [sw, (Finset.mem_filter.mp hA).2.2], by simp [sw, (Finset.mem_filter.mp hA).2.1]⟩)
  have hF2_ne : F2.Nonempty ↔ F1.Nonempty :=
    ⟨fun ⟨A, hA⟩ ↦ ⟨sw A, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [sw, (Finset.mem_filter.mp hA).2.1, (Finset.mem_filter.mp hA).2.2]⟩⟩,
      fun ⟨A, hA⟩ ↦ ⟨sw A, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [sw, (Finset.mem_filter.mp hA).2.1, (Finset.mem_filter.mp hA).2.2]⟩⟩⟩
  let g : LSet q ℓ → ℕ := fun A ↦ c0 A + if a ∈ A.1 then (if b ∈ A.1 then I.card else S.card)
    else (if b ∈ A.1 then I.card - S.card else 0)
  rw [plurL_def]; simp_rw [hcnt]; change Finset.univ.sup g = _
  have hM0_le : M0 ≤ Finset.univ.sup g := Finset.sup_le fun A hA ↦ by
    rcases (Finset.mem_filter.mp hA).2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      exact (Finset.le_sup (f := g) (Finset.mem_univ A)).trans_eq' (by simp [g, ha, hb])
  have hsup_le : Finset.univ.sup g ≤
      if F1.Nonempty then max M0 (C + max S.card (I.card - S.card)) else M0 :=
    Finset.sup_le fun A _ ↦ by
      have hF0_le : ((a ∈ A.1 ∧ b ∈ A.1) ∨ (a ∉ A.1 ∧ b ∉ A.1)) →
          g A ≤ if F1.Nonempty then max M0 (C + max S.card (I.card - S.card)) else M0 := fun h ↦ by
        have hleM0 : g A ≤ M0 := (Finset.le_sup
          (f := fun B ↦ c0 B + if a ∈ B.1 then I.card else 0)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).trans_eq' (by
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [g, ha, hb])
        split_ifs <;> [exact le_max_of_le_left hleM0; exact hleM0]
      by_cases ha : a ∈ A.1 <;> by_cases hb : b ∈ A.1
      · exact hF0_le (Or.inl ⟨ha, hb⟩)
      · have hm : A ∈ F1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩
        simp only [show F1.Nonempty from ⟨A, hm⟩, ↓reduceIte, g, ha, hb]
        exact le_max_of_le_right (add_le_add (Finset.le_sup (f := c0) hm) (le_max_left _ _))
      · have hm : A ∈ F2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩
        simp only [hF2_ne.mp ⟨A, hm⟩, ↓reduceIte, g, ha, hb]
        exact le_max_of_le_right
          (add_le_add ((Finset.le_sup (f := c0) hm).trans_eq hF2_eq) (le_max_right _ _))
      · exact hF0_le (Or.inr ⟨ha, hb⟩)
  refine le_antisymm hsup_le ?_
  split_ifs with hne
  · refine max_le hM0_le ?_
    rcases le_total S.card (I.card - S.card) with hle | hle
    · rw [max_eq_right hle]
      obtain ⟨B₂, hB₂, hB₂_eq⟩ := Finset.exists_mem_eq_sup' (hF2_ne.mpr hne) c0
      rw [← hF2_eq, ← Finset.sup'_eq_sup (hF2_ne.mpr hne), hB₂_eq]
      exact (Finset.le_sup (f := g) (Finset.mem_univ B₂)).trans_eq' (by
        obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hB₂).2; simp [g, ha, hb])
    · rw [max_eq_left hle]
      obtain ⟨B₁, hB₁, hB₁_eq⟩ := Finset.exists_mem_eq_sup' hne c0
      dsimp only [C]; rw [← Finset.sup'_eq_sup hne, hB₁_eq]
      exact (Finset.le_sup (f := g) (Finset.mem_univ B₁)).trans_eq' (by
        obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hB₁).2; simp [g, ha, hb])
  · exact hM0_le

private lemma update_pair_ne {q : ℕ} (P : Fin q → ℝ) {a b c : Fin q} (hca : c ≠ a) (hcb : c ≠ b)
    (u v : ℝ) : Function.update (Function.update P a u) b v c = P c := by
  rw [Function.update_of_ne hcb, Function.update_of_ne hca]

private lemma sum_plurL_fiber_le {q ℓ L : ℕ} (P : Fin q → ℝ) (hP : ∀ i, 0 ≤ P i)
    {a b : Fin q} (hab : a ≠ b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (z : Fin L → Option (Fin q)) :
    let P' := Function.update (Function.update P a ((1 - t) * P a + t * P b)) b
      (t * P a + (1 - t) * P b)
    let mask : (Fin L → Fin q) → (Fin L → Option (Fin q)) :=
      fun x i ↦ if x i = a ∨ x i = b then none else some (x i)
    (∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦ mask x = z),
      (∏ i : Fin L, P' (x i)) * (plurL ℓ x : ℝ)) ≤
    ∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦ mask x = z),
      (∏ i : Fin L, P (x i)) * (plurL ℓ x : ℝ) := by
  classical
  intro P' mask
  by_cases hz : ∃ i : Fin L, z i = some a ∨ z i = some b
  · rw [Finset.filter_eq_empty_iff.mpr fun x _ hmask ↦ by
      obtain ⟨i, hi⟩ := hz; have hmi := congrFun hmask i; dsimp only [mask] at hmi
      split_ifs at hmi with hx <;> rcases hi with h | h <;> simp [h] at hmi <;> tauto]
    simp
  · push Not at hz
    let I : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦ z i = none
    let c0 : LSet q ℓ → ℕ := fun A ↦
      (Finset.univ.filter fun i : Fin L ↦ i ∉ I ∧ Option.getD (z i) a ∈ A.1).card
    let F0 := Finset.univ.filter fun A : LSet q ℓ ↦ (a ∈ A.1 ∧ b ∈ A.1) ∨ (a ∉ A.1 ∧ b ∉ A.1)
    let F1 := Finset.univ.filter fun A : LSet q ℓ ↦ a ∈ A.1 ∧ b ∉ A.1
    let M0 : ℕ := F0.sup fun A ↦ c0 A + if a ∈ A.1 then I.card else 0
    let C : ℕ := F1.sup c0
    let ψ : ℕ → ℝ := fun k ↦
      if F1.Nonempty then (max M0 (C + max k (I.card - k)) : ℝ) else (M0 : ℝ)
    let W : ℝ := ∏ i ∈ Finset.univ \ I, P (Option.getD (z i) a)
    have eval_fib (Q : Fin q → ℝ)
        (hQ_out : ∀ i ∉ I, Q (Option.getD (z i) a) = P (Option.getD (z i) a)) :
        (∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦ mask x = z),
          (∏ i : Fin L, Q (x i)) * (plurL ℓ x : ℝ)) =
        W * ∑ k ∈ Finset.range (I.card + 1),
          (Nat.choose I.card k : ℝ) * Q a ^ k * Q b ^ (I.card - k) * ψ k := by
      rw [mkX_mem_mask_fiber a b hab z hz I rfl Q]
      have hterm : ∀ S ∈ I.powerset,
          (∏ i : Fin L, Q (Option.getD (z i) (if i ∈ S then a else b))) *
            (plurL ℓ (fun i ↦ Option.getD (z i) (if i ∈ S then a else b)) : ℝ) =
            W * (Q a ^ S.card * Q b ^ (I.card - S.card) * ψ S.card) := fun S hS ↦ by
        rw [mkX_prod_eq a b z I rfl P Q hQ_out hS, plurL_mkX_eq a b z hz I rfl S hS]
        dsimp only [ψ]; split_ifs <;> simp only [Nat.cast_max, Nat.cast_add, mul_assoc] <;> rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_eq_bernstein]
    rw [eval_fib P' (fun i hiI ↦ by
      rcases Option.eq_none_or_eq_some (z i) with hzi | ⟨c, hzi⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩) hiI
      · simpa [P', hzi] using update_pair_ne P (fun h ↦ (hz i).1 (hzi ▸ congrArg some h))
          (fun h ↦ (hz i).2 (hzi ▸ congrArg some h)) _ _),
      eval_fib P (fun _ _ ↦ rfl),
      show P' a = (1 - t) * P a + t * P b by simp [P', Function.update_of_ne hab],
      show P' b = t * P a + (1 - t) * P b by simp [P', Function.update_self]]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hP _)
    refine bernstein_symm_pinch I.card ψ (fun k hk ↦ ?_) (fun k hk ↦ ?_) (hP a) (hP b) ht0 ht1
    · dsimp only [ψ]; split_ifs <;> [exact_mod_cast (by omega :
        2 * max M0 (C + max (k + 1) (I.card - (k + 1))) ≤
          max M0 (C + max k (I.card - k)) + max M0 (C + max (k + 2) (I.card - (k + 2)))); linarith]
    · dsimp only [ψ]; split_ifs <;> [rw [Nat.sub_sub_self hk, max_comm (I.card - k) k]; rfl]

/-- `P ↦ ∑ x, (∏ i, P (x i)) * (plurL ℓ x : ℝ)` is Schur-convex on the nonnegative orthant
(`list-rec-function-property.tex`). -/
theorem isSchurConvexOn_sum_plurL (q ℓ L : ℕ) :
    TauCeti.IsSchurConvexOn {P : Fin q → ℝ | ∀ i, 0 ≤ P i}
      (fun P ↦ ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * (plurL ℓ x : ℝ)) := by
  classical
  refine TauCeti.isSchurConvexOn_pi_of_pinch (convex_Ici 0) ?_ ?_
  · rw [TauCeti.isPermInvariantOn_def]; intro P _ σ
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ σ) _ _ fun x ↦ ?_
    rw [show (Equiv.piCongrRight fun _ : Fin L ↦ σ) x = σ ∘ x from rfl, plurL_comp_equiv]; rfl
  · intro P hP a b hab t ht
    let P' := Function.update (Function.update P a ((1 - t) * P a + t * P b)) b
      (t * P a + (1 - t) * P b)
    let mask : (Fin L → Fin q) → (Fin L → Option (Fin q)) :=
      fun x i ↦ if x i = a ∨ x i = b then none else some (x i)
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin L → Fin q)) mask
        (fun x ↦ (∏ i : Fin L, P' (x i)) * (plurL ℓ x : ℝ)),
      ← Finset.sum_fiberwise (Finset.univ : Finset (Fin L → Fin q)) mask
        (fun x ↦ (∏ i : Fin L, P (x i)) * (plurL ℓ x : ℝ))]
    exact Finset.sum_le_sum fun z _ ↦ sum_plurL_fiber_le P hP hab ht.1 ht.2 z

end SchurConvexityLR

section StrictDropPqlp

private lemma card_lSet_contains {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin q) :
    (Finset.univ.filter fun A : LSet q ℓ ↦ x ∈ A.1).card = Nat.choose (q - 1) (ℓ - 1) := by
  classical
  let s₀ : Finset (Fin q) := Finset.univ.erase x
  have heq : (Finset.univ.filter fun A : LSet q ℓ ↦ x ∈ A.1).card =
      (s₀.powersetCard (ℓ - 1)).card :=
    Finset.card_bij (fun A _ ↦ A.1.erase x)
      (fun A hA ↦ Finset.mem_powersetCard.mpr ⟨fun y hy ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩,
        by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hA).2, A.2]⟩)
      (fun A hA B hB hab ↦ Subtype.ext (by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hA).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hB).2, hab]))
      (fun B hB ↦ by
        have hxB : x ∉ B := fun hx ↦
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB).1 hx)).1 rfl
        exact ⟨⟨insert x B, by rw [Finset.card_insert_of_notMem hxB,
          (Finset.mem_powersetCard.mp hB).2]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x B⟩,
          Finset.erase_insert hxB⟩)
  rw [heq, Finset.card_powersetCard]; simp [s₀]

private lemma card_lSet (q ℓ : ℕ) : (Finset.univ : Finset (LSet q ℓ)).card = Nat.choose q ℓ := by
  rw [show (Finset.univ : Finset (LSet q ℓ)).card =
      ((Finset.univ : Finset (Fin q)).powersetCard ℓ).card from
    Finset.card_bij (fun A _ ↦ A.1) (fun A _ ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, A.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h) fun B hB ↦
      ⟨⟨B, (Finset.mem_powersetCard.mp hB).2⟩, Finset.mem_univ _, rfl⟩,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Bounds `ℓ / q ≤ sup_{|A|=ℓ} ∑_{x ∈ A} P x ≤ 1` for `P ∈ Δ([q])`. -/
theorem sup_lSet_sum_mem_Icc {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    {P : Fin q → ℝ} (hP : P ∈ Optimization.piStdSimplex (Fin q)) :
    let _ : Nonempty (LSet q ℓ) := by
      obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
        (by simpa using hℓq)
      exact ⟨⟨A, hA.2⟩⟩
    Finset.univ.sup' Finset.univ_nonempty (fun A : LSet q ℓ ↦ ∑ x ∈ A.1, P x) ∈
      Set.Icc ((ℓ : ℝ) / (q : ℝ)) 1 := by
  intro inst
  let p := Finset.univ.sup' Finset.univ_nonempty fun A : LSet q ℓ ↦ ∑ x ∈ A.1, P x
  have hP_prob := Optimization.mem_piStdSimplex_iff.mp hP
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < Nat.choose q ℓ := Nat.cast_pos.mpr (Nat.choose_pos hℓq)
  have hle1 : p ≤ 1 := Finset.sup'_le _ _ fun A _ ↦
    (Finset.sum_le_univ_sum_of_nonneg fun x ↦ hP_prob.nonneg x).trans_eq hP_prob.sum_eq_one
  have hdouble : (∑ A : LSet q ℓ, ∑ x ∈ A.1, P x) = (Nat.choose (q - 1) (ℓ - 1) : ℝ) := by
    rw [show (∑ A : LSet q ℓ, ∑ x ∈ A.1, P x) =
        ∑ A : LSet q ℓ, ∑ x : Fin q, if x ∈ A.1 then P x else 0 from
      Finset.sum_congr rfl fun A _ ↦ by rw [← Finset.sum_filter]; simp, Finset.sum_comm,
      Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, card_lSet_contains hℓ x, nsmul_eq_mul],
      ← Finset.mul_sum, hP_prob.sum_eq_one, mul_one]
  have hsum_le : (Nat.choose (q - 1) (ℓ - 1) : ℝ) ≤ (Nat.choose q ℓ : ℝ) * p := by
    rw [← hdouble]
    calc ∑ A : LSet q ℓ, ∑ x ∈ A.1, P x
        ≤ ∑ _A : LSet q ℓ, p := Finset.sum_le_sum fun A _ ↦
          Finset.le_sup' (fun A : LSet q ℓ ↦ ∑ x ∈ A.1, P x) (Finset.mem_univ A)
      _ = (Nat.choose q ℓ : ℝ) * p := by rw [Finset.sum_const, nsmul_eq_mul, card_lSet]
  have hid : (q : ℕ) * Nat.choose (q - 1) (ℓ - 1) = Nat.choose q ℓ * ℓ := by
    have h := Nat.add_one_mul_choose_eq (q - 1) (ℓ - 1)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hℓ] at h
  have hreal : (q : ℝ) * (Nat.choose (q - 1) (ℓ - 1) : ℝ) = (Nat.choose q ℓ : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast hid
  exact ⟨(div_le_iff₀ hq_pos).mpr (le_of_mul_le_mul_left (by nlinarith) hch_pos), hle1⟩

private lemma card_fin_filter_Ico_lr (q a b : ℕ) (hb : b ≤ q) :
    (Finset.univ.filter fun i : Fin q ↦ a ≤ i.1 ∧ i.1 < b).card = b - a := by
  rw [show (Finset.univ.filter fun i : Fin q ↦ a ≤ i.1 ∧ i.1 < b).card = (Finset.Ico a b).card from
    Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun s hs ↦ ⟨⟨s, (Finset.mem_Ico.mp hs).2.trans_le hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hs⟩, rfl⟩, Nat.card_Ico]

private lemma card_fin_filter_lt_lr (q m : ℕ) (hm : m ≤ q) :
    (Finset.univ.filter fun i : Fin q ↦ i.1 < m).card = m := by
  simpa using card_fin_filter_Ico_lr q 0 m hm

/-- At `p = ℓ / q`, `Pqlp q ℓ (ℓ / q)` equals `uniformDist q`. -/
theorem Pqlp_div_eq_uniformDist {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) :
    Pqlp q ℓ ((ℓ : ℝ) / (q : ℝ)) = uniformDist q := by
  ext a; rw [Pqlp_apply, uniformDist_apply]
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqℓ0 : (q : ℝ) - ℓ ≠ 0 := by have : (ℓ : ℝ) < q := Nat.cast_lt.mpr hℓq; linarith
  split_ifs <;> [field_simp [hq0, hqℓ0]; field_simp [hq0, hℓ0]]

private lemma fLR_Pqlp_one_eq_zero {q ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : 0 < L) :
    fLR ℓ (Pqlp q ℓ 1) (uniformDist L) = 0 := by
  classical
  have hA_card : (Finset.univ.filter fun a : Fin q ↦ ¬ a.1 < q - ℓ).card = ℓ := by
    have h := (Finset.univ : Finset (Fin q)).card_filter_add_card_filter_not (·.1 < q - ℓ)
    rw [card_fin_filter_lt_lr q (q - ℓ) (Nat.sub_le q ℓ), Finset.card_univ, Fintype.card_fin] at h
    omega
  let Atop : LSet q ℓ := ⟨Finset.univ.filter fun a : Fin q ↦ ¬ a.1 < q - ℓ, hA_card⟩
  have hsum : ∑ x : Fin L → Fin q, (∏ i : Fin L, Pqlp q ℓ 1 (x i)) * (plurL ℓ x : ℝ) = (L : ℝ) := by
    have hterm : ∀ x : Fin L → Fin q,
        (∏ i : Fin L, Pqlp q ℓ 1 (x i)) * (plurL ℓ x : ℝ) =
        (∏ i : Fin L, Pqlp q ℓ 1 (x i)) * (L : ℝ) := fun x ↦ by
      by_cases hx : ∀ i : Fin L, ¬ (x i).1 < q - ℓ
      · have hplur : plurL ℓ x = L := le_antisymm (plurL_le x) (by
          rw [plurL_def]
          have hsub : L ≤ (Finset.univ.filter fun i : Fin L ↦ x i ∈ Atop.1).card := by
            have hfilt : (Finset.univ.filter fun i : Fin L ↦ x i ∈ Atop.1) = Finset.univ := by
              ext i; simp [Atop]; have := hx i; omega
            rw [hfilt, Finset.card_univ, Fintype.card_fin]
          exact hsub.trans (Finset.le_sup
            (f := fun A : LSet q ℓ ↦ (Finset.univ.filter fun i : Fin L ↦ x i ∈ A.1).card)
            (Finset.mem_univ Atop)))
        rw [hplur]
      · push Not at hx; obtain ⟨i₀, hi₀⟩ := hx
        have hzero : ∏ i : Fin L, Pqlp q ℓ 1 (x i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [Pqlp_apply]; simp [hi₀])
        simp [hzero]
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.sum_mul,
      ← Fintype.prod_sum (fun _ : Fin L ↦ Pqlp q ℓ 1),
      (isProbDist_Pqlp hℓ hℓq zero_le_one le_rfl).sum_eq_one]; simp
  rw [fLR_uniformDist_eq hℓq.le hL (Pqlp q ℓ 1), hsum,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL.ne'), sub_self]

private lemma two_mul_mid_pow_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∀ m : ℕ, 2 ≤ m → 2 * ((x + y) / 2) ^ m < x ^ m + y ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hxy.ne)]
  | succ k hk ih =>
    have hpow : x ^ k < y ^ k := pow_lt_pow_left₀ hxy hx (by omega)
    have hmul : 2 * ((x + y) / 2) ^ (k + 1) < (x ^ k + y ^ k) * ((x + y) / 2) := by
      rw [pow_succ, ← mul_assoc]; exact mul_lt_mul_of_pos_right ih (by linarith)
    have hdiff : (x ^ (k + 1) + y ^ (k + 1)) - (x ^ k + y ^ k) * ((x + y) / 2) =
        (y ^ k - x ^ k) * (y - x) / 2 := by rw [pow_succ, pow_succ]; ring
    linarith [mul_pos (sub_pos.mpr hpow) (sub_pos.mpr hxy)]

private lemma majorizedBy_uniformDist {q : ℕ} {P : Fin q → ℝ}
    (hP : P ∈ Optimization.piStdSimplex (Fin q)) : TauCeti.MajorizedBy (uniformDist q) P := by
  have hP_prob := Optimization.mem_piStdSimplex_iff.mp hP
  have hq : 0 < q := by simpa using Fintype.card_pos_iff.mpr hP_prob.nonempty
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_,
    by rw [(isProbDist_uniformDist hq).sum_eq_one, hP_prob.sum_eq_one]⟩
  by_cases hkq : q ≤ k
  · rw [TauCeti.prefixSum_of_le hkq, TauCeti.prefixSum_of_le hkq, TauCeti.sum_decSort,
      TauCeti.sum_decSort, (isProbDist_uniformDist hq).sum_eq_one, hP_prob.sum_eq_one]
  · have hk_lt : k < q := lt_of_not_ge hkq
    rw [TauCeti.decSort_eq_self_of_antitone (fun _ _ _ ↦ by simp [uniformDist_apply]),
      TauCeti.prefixSum_def, Finset.sum_congr rfl (fun i _ ↦ uniformDist_apply q i),
      Finset.sum_const, card_fin_filter_lt_lr q k hk_lt.le, nsmul_eq_mul, ← div_eq_mul_inv]
    let F1 := Finset.univ.filter fun i : Fin q ↦ i.1 < k
    let F2 := Finset.univ.filter fun i : Fin q ↦ k ≤ i.1 ∧ i.1 < q
    let km : Fin q := ⟨k, hk_lt⟩
    have h1 : (k : ℝ) * TauCeti.decSort P km ≤ TauCeti.prefixSum k (TauCeti.decSort P) := by
      rw [TauCeti.prefixSum_def]
      have hc := Finset.card_nsmul_le_sum F1 (TauCeti.decSort P) (TauCeti.decSort P km)
        fun i hi ↦ TauCeti.decSort_antitone P (Fin.le_def.mpr
          (by have := (Finset.mem_filter.mp hi).2; dsimp [km]; omega))
      rwa [card_fin_filter_lt_lr q k hk_lt.le, nsmul_eq_mul] at hc
    have h2 : ∑ i ∈ F2, TauCeti.decSort P i ≤ ((q : ℝ) - k) * TauCeti.decSort P km := by
      have hc := Finset.sum_le_card_nsmul F2 (TauCeti.decSort P) (TauCeti.decSort P km)
        fun i hi ↦ TauCeti.decSort_antitone P (Fin.le_def.mpr
          (by have := (Finset.mem_filter.mp hi).2; dsimp [km]; omega))
      rwa [card_fin_filter_Ico_lr q k q le_rfl, nsmul_eq_mul, Nat.cast_sub hk_lt.le] at hc
    have hsplit : TauCeti.prefixSum k (TauCeti.decSort P) + ∑ i ∈ F2, TauCeti.decSort P i = 1 := by
      rw [TauCeti.prefixSum_def, show F2 = Finset.univ.filter fun i : Fin q ↦ ¬ i.1 < k from by
          ext i; have := i.2; simp only [F2, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Finset.sum_filter_add_sum_filter_not, TauCeti.sum_decSort, hP_prob.sum_eq_one]
    rw [div_le_iff₀ hqpos]
    nlinarith [sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr hk_lt.le), Nat.cast_nonneg (α := ℝ) k]

/-- Strict drop of `fLR ℓ (Pqlp q ℓ p) (uniformDist L)` below `pStarLR q ℓ L` for
`ℓ / q < p ≤ 1` when `1 ≤ ℓ < q` and `ℓ < L`
(`list-rec-function-property.tex`). -/
theorem fLR_Pqlp_lt_pStarLR {q ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ < L) {p : ℝ}
    (hp_gt : (ℓ : ℝ) / (q : ℝ) < p) (hp_le : p ≤ 1) :
    fLR ℓ (Pqlp q ℓ p) (uniformDist L) < pStarLR q ℓ L := by
  classical
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1
    have hPqp : Pqlp q 1 p = Pqp q p := by
      ext i; rw [Pqlp_apply, Pqp_apply]
      by_cases h1 : i.1 < q - 1 <;>
        [simp [h1, show ¬ (i.1 + 1 = q) by omega]; simp [h1, show i.1 + 1 = q by omega]]
    have hstar : pStarLR q 1 L = pStarLD q L := by
      rw [← fLR_uniformDist_uniformDist, ← fLD_uniformDist_uniformDist (by omega) (by omega),
        fLR_one_eq_fLD (by omega)]
    rw [hPqp, fLR_one_eq_fLD (by omega), hstar]
    exact fLD_Pqp_lt_pStarLD (by omega) (by omega) (by simpa using hp_gt) hp_le
  · have hℓ2 : 2 ≤ ℓ := by omega
    rcases eq_or_lt_of_le hp_le with rfl | hp_lt
    · rw [fLR_Pqlp_one_eq_zero hℓ hℓq (by omega)]; exact pStarLR_pos hℓ hℓq hL
    · let P := Pqlp q ℓ p
      have hP_prob := isProbDist_Pqlp hℓ hℓq (le_trans (by positivity) hp_gt.le) hp_lt.le
      have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
      have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
      have hqℓpos : (0 : ℝ) < (q : ℝ) - ℓ := by
        have : (ℓ : ℝ) < q := Nat.cast_lt.mpr hℓq; linarith
      let a : Fin q := ⟨0, by omega⟩; let b : Fin q := ⟨q - 1, by omega⟩
      have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
      have hPa : P a = (1 - p) / ((q : ℝ) - ℓ) := by
        rw [show P = Pqlp q ℓ p from rfl, Pqlp_apply]; simp [a, show 0 < q - ℓ by omega]
      have hPb : P b = p / (ℓ : ℝ) := by
        rw [show P = Pqlp q ℓ p from rfl, Pqlp_apply]; simp [b, show ¬ (q - 1 < q - ℓ) by omega]
      have hPa_pos : 0 < P a := hPa ▸ div_pos (sub_pos.mpr hp_lt) hqℓpos
      have hPa_lt_Pb : P a < P b := by
        rw [hPa, hPb, div_lt_div_iff₀ hqℓpos hℓpos]; linarith [(div_lt_iff₀ hqpos).mp hp_gt]
      let P' := Function.update
        (Function.update P a ((1 - (1 / 2 : ℝ)) * P a + (1 / 2 : ℝ) * P b))
        b ((1 / 2 : ℝ) * P a + (1 - (1 / 2 : ℝ)) * P b)
      have hP'b : P' b = (P a + P b) / 2 := by simp [P', Function.update_self]; ring
      have hP'a : P' a = (P a + P b) / 2 := by
        simp [P', Function.update_of_ne hab, Function.update_self]; ring
      have hP'_prob : P' ∈ Optimization.piStdSimplex (Fin q) := by
        rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
        refine ⟨fun i ↦ ?_, ?_⟩
        · dsimp only [P']; by_cases hib : i = b
          · subst hib; rw [Function.update_self]; linarith
          · rw [Function.update_of_ne hib]; by_cases hia : i = a
            · subst hia; rw [Function.update_self]; linarith
            · rw [Function.update_of_ne hia]; exact hP_prob.nonneg i
        · have hupd : ∀ i : Fin q, P' i = P i + (if i = a then (P b - P a) / 2 else 0) +
              (if i = b then (P a - P b) / 2 else 0) := fun i ↦ by
            dsimp only [P']
            by_cases hib : i = b <;> by_cases hia : i = a <;>
              simp [hib, hia, hab, hab.symm] <;> ring
          simp only [hupd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          simp; linarith [hP_prob.sum_eq_one]
      let mask : (Fin L → Fin q) → (Fin L → Option (Fin q)) :=
        fun x i ↦ if x i = a ∨ x i = b then none else some (x i)
      let z₀ : Fin L → Option (Fin q) := fun i ↦
        if hi : i.1 < ℓ - 1 then some ⟨i.1 + 1, by omega⟩ else none
      have hz₀ : ∀ i : Fin L, z₀ i ≠ some a ∧ z₀ i ≠ some b := fun i ↦ by
        dsimp only [z₀]; split_ifs <;> simp [a, b, Fin.ext_iff]; omega
      let I₀ : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦ z₀ i = none
      have hI₀_eq : I₀ = Finset.univ.filter fun i : Fin L ↦ ¬ i.1 < ℓ - 1 := by
        ext i; simp only [I₀, z₀, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp_all
      have hI₀_card : I₀.card = L - (ℓ - 1) := by
        rw [hI₀_eq, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, card_fin_filter_lt_lr L (ℓ - 1) (by omega)]
      let S₀ : Finset (Fin q) := Finset.univ.filter fun c : Fin q ↦ 1 ≤ c.1 ∧ c.1 < ℓ
      have hS₀_card : S₀.card = ℓ - 1 := card_fin_filter_Ico_lr q 1 ℓ hℓq.le
      let c0 : LSet q ℓ → ℕ := fun A ↦
        (Finset.univ.filter fun i : Fin L ↦ i ∉ I₀ ∧ Option.getD (z₀ i) a ∈ A.1).card
      have hc0_eq : ∀ A : LSet q ℓ, c0 A = (S₀ ∩ A.1).card := fun A ↦ by
        have hlt : ∀ {i : Fin L}, i ∉ I₀ → i.1 < ℓ - 1 := fun hi ↦ by
          by_contra hnot; exact hi (hI₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        refine Finset.card_bij (fun i _ ↦ Option.getD (z₀ i) a)
          (fun i hi ↦ by
            have h := (Finset.mem_filter.mp hi).2; have hi_lt := hlt h.1
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [z₀, hi_lt]; omega⟩, h.2⟩)
          (fun i₁ hi₁ i₂ hi₂ heq ↦ Fin.ext (by
            have hv := congrArg Fin.val heq
            simp only [z₀, hlt (Finset.mem_filter.mp hi₁).2.1,
              hlt (Finset.mem_filter.mp hi₂).2.1, dite_true, Option.getD_some] at hv; omega))
          (fun c hc ↦ by
            have hcS : 1 ≤ c.1 ∧ c.1 < ℓ := (Finset.mem_filter.mp (Finset.mem_inter.mp hc).1).2
            refine ⟨⟨c.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [hI₀_eq]; omega, by simp [z₀, show c.1 - 1 < ℓ - 1 by omega,
                show ⟨c.1 - 1 + 1, by omega⟩ = c from Fin.ext (by dsimp; omega),
                (Finset.mem_inter.mp hc).2]⟩, ?_⟩
            simp only [z₀, show c.1 - 1 < ℓ - 1 by omega, dite_true, Option.getD_some]
            exact Fin.ext (by dsimp; omega))
      let F0 := Finset.univ.filter fun A : LSet q ℓ ↦ (a ∈ A.1 ∧ b ∈ A.1) ∨ (a ∉ A.1 ∧ b ∉ A.1)
      let F1 := Finset.univ.filter fun A : LSet q ℓ ↦ a ∈ A.1 ∧ b ∉ A.1
      have haS₀ : a ∉ S₀ := by simp [S₀, a]
      have hbS₀ : b ∉ S₀ := by simp [S₀, b]; omega
      have hM0 : F0.sup (fun A ↦ c0 A + if a ∈ A.1 then I₀.card else 0) = L - 1 := by
        refine le_antisymm (Finset.sup_le fun A hA ↦ ?_) ?_
        · rcases (Finset.mem_filter.mp hA).2 with ⟨ha, hb⟩ | ⟨ha, _⟩
          · have hc0_le : c0 A ≤ ℓ - 2 := by
              rw [hc0_eq, show ℓ - 2 = ((A.1.erase a).erase b).card by
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
                  Finset.card_erase_of_mem ha, A.2]; omega]
              exact Finset.card_le_card fun c hc ↦ Finset.mem_erase.mpr
                ⟨fun h ↦ hbS₀ (h ▸ (Finset.mem_inter.mp hc).1), Finset.mem_erase.mpr
                  ⟨fun h ↦ haS₀ (h ▸ (Finset.mem_inter.mp hc).1), (Finset.mem_inter.mp hc).2⟩⟩
            simp only [ha, ↓reduceIte]; omega
          · have hc0_le : c0 A ≤ ℓ - 1 :=
              (hc0_eq A).symm ▸ hS₀_card ▸ Finset.card_le_card Finset.inter_subset_left
            simp only [ha, ↓reduceIte]; omega
        · let c₁ : Fin q := ⟨1, by omega⟩
          have hc₁ : c₁ ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [c₁]; omega⟩
          let A₂ : LSet q ℓ := ⟨insert a (insert b (S₀.erase c₁)), by
            rw [Finset.card_insert_of_notMem (by simp [a, hab, S₀]),
              Finset.card_insert_of_notMem (by simp [b, S₀]; omega),
              Finset.card_erase_of_mem hc₁, hS₀_card]; omega⟩
          have hc0_ge : ℓ - 2 ≤ c0 A₂ := (hc0_eq A₂).symm ▸ (by
            rw [Finset.card_erase_of_mem hc₁, hS₀_card]; omega : ℓ - 2 = (S₀.erase c₁).card) ▸
            Finset.card_le_card fun c hc ↦ Finset.mem_inter.mpr ⟨Finset.erase_subset _ _ hc,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)⟩
          exact (show L - 1 ≤ c0 A₂ + if a ∈ A₂.1 then I₀.card else 0 by
            simp only [show a ∈ A₂.1 by simp [A₂], ↓reduceIte]; omega).trans
            (Finset.le_sup (f := fun A : LSet q ℓ ↦ c0 A + if a ∈ A.1 then I₀.card else 0)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨by simp [A₂], by simp [A₂]⟩⟩))
      let A₁ : LSet q ℓ := ⟨insert a S₀, by rw [Finset.card_insert_of_notMem haS₀, hS₀_card]; omega⟩
      have hA₁_mem : A₁ ∈ F1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [A₁],
        by simp [A₁, hab.symm, hbS₀]⟩
      have hF1_ne : F1.Nonempty := ⟨A₁, hA₁_mem⟩
      have hC : F1.sup c0 = ℓ - 1 := le_antisymm
        (Finset.sup_le fun A _ ↦
          (hc0_eq A).symm ▸ hS₀_card ▸ Finset.card_le_card Finset.inter_subset_left)
        ((by rw [hc0_eq, Finset.inter_eq_left.mpr (Finset.subset_insert a S₀), hS₀_card] :
          c0 A₁ = ℓ - 1) ▸ Finset.le_sup (f := c0) hA₁_mem)
      let mkX₀ : Finset (Fin L) → (Fin L → Fin q) :=
        fun S i ↦ Option.getD (z₀ i) (if i ∈ S then a else b)
      have hplur_val : ∀ S ∈ I₀.powerset,
          plurL ℓ (mkX₀ S) = (L - 1) + if S = ∅ ∨ S = I₀ then 1 else 0 := fun S hS ↦ by
        have h1 := plurL_mkX_eq (ℓ := ℓ) a b z₀ hz₀ I₀ rfl S hS
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hF1_ne h)] at h1
        change _ = max (F0.sup fun A ↦ c0 A + if a ∈ A.1 then I₀.card else 0)
          (F1.sup c0 + max S.card (I₀.card - S.card)) at h1
        rw [h1, hM0, hC]
        by_cases h0 : S = ∅
        · subst h0; simp; omega
        · by_cases hI : S = I₀
          · subst hI; simp [h0]; omega
          · have hlt : S.card < I₀.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS, hI⟩)
            have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
            simp [h0, hI]; omega
      have hfib_lt : (∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦ mask x = z₀),
          (∏ i : Fin L, P' (x i)) * (plurL ℓ x : ℝ)) <
          ∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦ mask x = z₀),
            (∏ i : Fin L, P (x i)) * (plurL ℓ x : ℝ) := by
        have eval_z₀ (Q : Fin q → ℝ)
            (hQ_out : ∀ i ∉ I₀, Q (Option.getD (z₀ i) a) = P (Option.getD (z₀ i) a)) :
            (∑ x ∈ Finset.univ.filter (fun x : Fin L → Fin q ↦ mask x = z₀),
              (∏ i : Fin L, Q (x i)) * (plurL ℓ x : ℝ)) =
            (∏ i ∈ Finset.univ \ I₀, P (Option.getD (z₀ i) a)) *
              (((L : ℝ) - 1) * (Q a + Q b) ^ I₀.card + Q a ^ I₀.card + Q b ^ I₀.card) := by
          rw [mkX_mem_mask_fiber a b hab z₀ hz₀ I₀ rfl Q]
          have hterm : ∀ S ∈ I₀.powerset,
              (∏ i : Fin L, Q (mkX₀ S i)) * (plurL ℓ (mkX₀ S) : ℝ) =
                (∏ i ∈ Finset.univ \ I₀, P (Option.getD (z₀ i) a)) *
                  ((Q a ^ S.card * Q b ^ (I₀.card - S.card)) * ((L : ℝ) - 1) +
                    if S = ∅ ∨ S = I₀ then Q a ^ S.card * Q b ^ (I₀.card - S.card) else 0) :=
            fun S hS ↦ by
              rw [mkX_prod_eq a b z₀ I₀ rfl P Q hQ_out hS, hplur_val S hS]
              push_cast [show 1 ≤ L by omega]; split_ifs <;> ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← Finset.sum_mul]
          have hsum1 : ∑ S ∈ I₀.powerset, Q a ^ S.card * Q b ^ (I₀.card - S.card) =
              (Q a + Q b) ^ I₀.card := by
            have h1 := sum_powerset_eq_bernstein I₀ (Q a) (Q b) (fun _ ↦ 1)
            simp only [mul_one] at h1; rw [h1, add_pow]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          have hne : (∅ : Finset (Fin L)) ≠ I₀ := fun h ↦ by
            have := h ▸ hI₀_card; simp at this; omega
          have hsum2 : ∑ S ∈ I₀.powerset,
              (if S = ∅ ∨ S = I₀ then Q a ^ S.card * Q b ^ (I₀.card - S.card) else 0) =
              Q a ^ I₀.card + Q b ^ I₀.card := by
            rw [← Finset.sum_filter, show I₀.powerset.filter (fun S ↦ S = ∅ ∨ S = I₀) =
                ({∅, I₀} : Finset (Finset (Fin L))) from by
              ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
                Finset.mem_singleton, and_iff_right_iff_imp]; rintro (rfl | rfl) <;> simp,
              Finset.sum_pair hne]; simp; ring
          rw [hsum1, hsum2]; ring
        have hW_pos : 0 < ∏ i ∈ Finset.univ \ I₀, P (Option.getD (z₀ i) a) :=
          Finset.prod_pos fun i _ ↦ by
            rw [show P = Pqlp q ℓ p from rfl, Pqlp_apply]
            split_ifs <;> [exact div_pos (sub_pos.mpr hp_lt) hqℓpos;
              exact div_pos (lt_trans (by positivity) hp_gt) hℓpos]
        have hP'_out : ∀ i ∉ I₀,
            P' (Option.getD (z₀ i) a) = P (Option.getD (z₀ i) a) := fun i hi ↦ by
          rcases Option.eq_none_or_eq_some (z₀ i) with hzi | ⟨c, hzi⟩
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩) hi
          · simpa [P', hzi] using update_pair_ne P (fun h ↦ (hz₀ i).1 (hzi ▸ congrArg some h))
              (fun h ↦ (hz₀ i).2 (hzi ▸ congrArg some h)) _ _
        rw [eval_z₀ P' hP'_out, eval_z₀ P (fun _ _ ↦ rfl)]
        refine mul_lt_mul_of_pos_left ?_ hW_pos
        rw [hP'a, hP'b, show (P a + P b) / 2 + (P a + P b) / 2 = P a + P b by ring]
        linarith [two_mul_mid_pow_lt hPa_pos.le hPa_lt_Pb I₀.card (by omega)]
      have hsum_lt : (∑ x : Fin L → Fin q, (∏ i : Fin L, P' (x i)) * (plurL ℓ x : ℝ)) <
          ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * (plurL ℓ x : ℝ) := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin L → Fin q)) mask
            (fun x ↦ (∏ i : Fin L, P' (x i)) * (plurL ℓ x : ℝ)),
          ← Finset.sum_fiberwise (Finset.univ : Finset (Fin L → Fin q)) mask
            (fun x ↦ (∏ i : Fin L, P (x i)) * (plurL ℓ x : ℝ))]
        exact Finset.sum_lt_sum (fun z _ ↦
          sum_plurL_fiber_le (ℓ := ℓ) P hP_prob.nonneg hab (t := (1 / 2 : ℝ))
            (by norm_num) (by norm_num) z) ⟨z₀, Finset.mem_univ z₀, hfib_lt⟩
      have hschur : (∑ x : Fin L → Fin q,
            (∏ i : Fin L, uniformDist q (x i)) * (plurL ℓ x : ℝ)) ≤
          ∑ x : Fin L → Fin q, (∏ i : Fin L, P' (x i)) * (plurL ℓ x : ℝ) :=
        TauCeti.isSchurConvexOn_iff.mp (isSchurConvexOn_sum_plurL q ℓ L)
          (isProbDist_uniformDist (by omega)).nonneg
          (Optimization.mem_piStdSimplex_iff.mp hP'_prob).nonneg (majorizedBy_uniformDist hP'_prob)
      have hL_pos : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
      rw [← fLR_uniformDist_uniformDist, fLR_uniformDist_eq hℓq.le (by omega) (uniformDist q),
        fLR_uniformDist_eq hℓq.le (by omega) P]
      exact sub_lt_sub_left (mul_lt_mul_of_pos_left (hschur.trans_lt hsum_lt) hL_pos) 1

end StrictDropPqlp

end Papers.arxiv_2309_01800
