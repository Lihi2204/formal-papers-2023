module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baojian Zhou, Yifan Sun, Reza Babanezhad,
   "Fast Online Node Labeling for Very Large Graphs", arXiv:2305.16257 (v1),
   https://arxiv.org/abs/2305.16257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16257.Defs
import Mathlib.Algebra.Order.Star.Real

/-!
# Surrogate Loss, Convex Relaxation, and Online Regret Bounds (`arXiv:2305.16257v1`)

Formalizes Section 3.2 and Appendix C (`sect:appendix:regret-bound`, `appendix.tex:748-878`) of
Zhou, Sun, and Babanezhad (`arXiv:2305.16257v1`) under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2305_16257
open Matrix BigOperators

private lemma dotProduct_oneHot_left {k : ℕ} (c : Fin k) (y : Fin k → ℝ) :
    dotProduct (oneHot c) y = y c := by simp [dotProduct, oneHot_apply]

/-! ### 1. Simplex projection support and surrogate loss properties -/

/-- Prediction support `predSupport ψ` is nonempty whenever `k ≠ 0`. -/
theorem predSupport_nonempty {k : ℕ} [NeZero k] (ψ : Fin k → ℝ) : (predSupport ψ).Nonempty :=
  let ⟨i, hi⟩ := (isProbDist_simplexProjVec ψ).exists_pos; ⟨i, (mem_predSupport_iff ψ i).mpr hi⟩

/-- Upper bound `|S(ψ)| ≤ k` on the prediction support size. -/
theorem card_predSupport_le {k : ℕ} (ψ : Fin k → ℝ) : (predSupport ψ).card ≤ k := by
  simpa using (predSupport ψ).card_le_univ

/-- Coordinates outside `predSupport ψ` vanish under `simplexProjVec`. -/
theorem simplexProjVec_eq_zero_of_notMem_predSupport {k : ℕ} [NeZero k] {ψ : Fin k → ℝ}
    {c : Fin k} (hc : c ∉ predSupport ψ) : simplexProjVec ψ c = 0 :=
  le_antisymm (not_lt.mp ((mem_predSupport_iff ψ c).not.mp hc))
    ((isProbDist_simplexProjVec ψ).nonneg c)

/-- When `c ∉ S(ψ)`, the prediction support satisfies `|S(ψ)| ≤ k - 1`. -/
theorem card_predSupport_le_sub_one_of_notMem {k : ℕ} {ψ : Fin k → ℝ} {c : Fin k}
    (hc : c ∉ predSupport ψ) : (predSupport ψ).card ≤ k - 1 := by
  have hsub : predSupport ψ ⊆ Finset.univ.erase c :=
    fun i hi ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hc (by subst heq; exact hi), Finset.mem_univ i⟩
  simpa [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card hsub

/-- Threshold specification `q_i = max(ψ_i - τ, 0)` for `simplexProjVec ψ` (`main.tex:261`). -/
theorem exists_simplexProjVec_threshold {k : ℕ} [NeZero k] (ψ : Fin k → ℝ) :
    ∃ τ : ℝ, (∀ i, simplexProjVec ψ i = max (ψ i - τ) 0) ∧
      ∑ i : Fin k, simplexProjVec ψ i = 1 ∧ (∀ i, i ∈ predSupport ψ ↔ τ < ψ i) ∧
      τ = ((∑ i ∈ predSupport ψ, ψ i) - 1) / ((predSupport ψ).card : ℝ) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  obtain ⟨τ, hm0, hs0⟩ := Optimization.exists_projSimplex_eq_max (WithLp.toLp 2 ψ)
  have hmax : ∀ i, simplexProjVec ψ i = max (ψ i - τ) 0 := fun i ↦ by
    rw [simplexProjVec_apply, hm0 i, max_comm]
  have hm : ∀ i, i ∈ predSupport ψ ↔ τ < ψ i := fun i ↦ by
    rw [mem_predSupport_iff, hmax i, lt_max_iff]; simp [sub_pos]
  have hc : ((predSupport ψ).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (predSupport_nonempty ψ).card_pos.ne'
  have h1 : (1 : ℝ) = ∑ i ∈ predSupport ψ, (ψ i - τ) := by
    rw [← (isProbDist_simplexProjVec ψ).sum_eq_one, ← Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi ↦ simplexProjVec_eq_zero_of_notMem_predSupport hi)]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [hmax i, max_eq_left (sub_pos.mpr ((hm i).mp hi)).le]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  exact ⟨τ, hmax, by simpa [simplexProjVec_apply] using hs0, hm,
    (eq_div_iff hc).mpr (by linarith)⟩

/-- Exact formula `q_i = ψ_i - (∑_{j ∈ S(ψ)} ψ_j - 1) / |S(ψ)|` on `i ∈ S(ψ)`. -/
theorem simplexProjVec_eq_sub_of_mem_predSupport {k : ℕ} [NeZero k] {ψ : Fin k → ℝ} {i : Fin k}
    (hi : i ∈ predSupport ψ) : simplexProjVec ψ i =
      ψ i - ((∑ j ∈ predSupport ψ, ψ j) - 1) / ((predSupport ψ).card : ℝ) := by
  obtain ⟨τ, hmax, _, hmem, hτ⟩ := exists_simplexProjVec_threshold ψ
  rw [hmax i, max_eq_left (sub_pos.mpr ((hmem i).mp hi)).le, hτ]

/-- Expected 0-1 loss of `simplexProjPMF ψ` against `oneHot c` equals `1 - simplexProjVec ψ c`. -/
theorem expectedZeroOneLoss_simplexProjPMF {k : ℕ} [NeZero k] (ψ : Fin k → ℝ) (c : Fin k) :
    expectedZeroOneLoss (simplexProjPMF ψ) (oneHot c) = 1 - simplexProjVec ψ c := by
  rw [expectedZeroOneLoss_def]
  have hsum : ∑ j : Fin k, (simplexProjPMF ψ j).toReal * zeroOneLoss (oneHot j) (oneHot c) =
      ∑ j : Fin k, (simplexProjVec ψ j - if j = c then simplexProjVec ψ c else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [toReal_simplexProjPMF_apply, zeroOneLoss_oneHot]; split_ifs with h <;> simp [h]
  rw [hsum, Finset.sum_sub_distrib, (isProbDist_simplexProjVec ψ).sum_eq_one]; simp

/-- Outside `S(ψ)`, expected 0-1 loss equals `1` (`appendix.tex:808`). -/
theorem expectedZeroOneLoss_simplexProjPMF_of_notMem {k : ℕ} [NeZero k] {ψ : Fin k → ℝ}
    {c : Fin k} (hc : c ∉ predSupport ψ) :
    expectedZeroOneLoss (simplexProjPMF ψ) (oneHot c) = 1 := by
  rw [expectedZeroOneLoss_simplexProjPMF, simplexProjVec_eq_zero_of_notMem_predSupport hc]; simp

/-- On the prediction support (`c ∈ S(ψ)`), `φ_ψ(ψ, e_c) = 1 - q_c(ψ)`. -/
theorem surrogateLoss_self_of_mem_predSupport {k : ℕ} [NeZero k] {ψ : Fin k → ℝ} {c : Fin k}
    (hc : c ∈ predSupport ψ) : surrogateLoss ψ ψ c = 1 - simplexProjVec ψ c := by
  rw [surrogateLoss_def]
  simp only [hc, ite_true, simplexProjVec_eq_sub_of_mem_predSupport hc]; ring

/-- On `c ∈ S(ψ)`, `φ_ψ(ψ, e_c)` equals `𝔼_{ĉ ~ q(ψ)}[ℓ(e_ĉ, e_c)]`. -/
theorem surrogateLoss_self_eq_expectedZeroOneLoss_of_mem {k : ℕ} [NeZero k] {ψ : Fin k → ℝ}
    {c : Fin k} (hc : c ∈ predSupport ψ) :
    surrogateLoss ψ ψ c = expectedZeroOneLoss (simplexProjPMF ψ) (oneHot c) := by
  rw [surrogateLoss_self_of_mem_predSupport hc, expectedZeroOneLoss_simplexProjPMF]

/-- Outside the prediction support (`c ∉ S(ψ)`), `1 ≤ φ_ψ(ψ, e_c)` (`main.tex:268`). -/
theorem one_le_surrogateLoss_self_of_notMem {k : ℕ} (hk : 2 ≤ k) {ψ : Fin k → ℝ} {c : Fin k}
    (hc : c ∉ predSupport ψ) : 1 ≤ surrogateLoss ψ ψ c := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨τ, hmax, hsum, hm, _⟩ := exists_simplexProjVec_threshold ψ
  have hψc : ψ c ≤ τ := not_lt.mp fun hlt ↦ hc ((hm c).mpr hlt)
  have hS : (0 : ℝ) < (predSupport ψ).card := Nat.cast_pos.mpr (predSupport_nonempty ψ).card_pos
  have h2 : (Finset.univ.erase c).Nonempty := Finset.card_pos.mp (by simp; omega)
  rw [surrogateLoss_def]; simp only [hc, ite_false, h2, dite_true]
  have h1 : (1 : ℝ) ≤ ∑ r ∈ predSupport ψ, (ψ r - ψ c) := by
    rw [← hsum, ← Finset.sum_subset (Finset.subset_univ _)
      (fun r _ hr ↦ simplexProjVec_eq_zero_of_notMem_predSupport hr)]
    exact Finset.sum_le_sum fun r hr ↦ by
      rw [hmax r, max_eq_left (sub_pos.mpr ((hm r).mp hr)).le]; linarith
  have hsup_le : ∀ r ∈ predSupport ψ,
      ψ r - ψ c ≤ (Finset.univ.erase c).sup' h2 (fun u ↦ ψ u - ψ c) := fun r hr ↦
    Finset.le_sup' (fun u ↦ ψ u - ψ c)
      (Finset.mem_erase.mpr ⟨fun heq ↦ hc (by subst heq; exact hr), Finset.mem_univ r⟩)
  have hsup : ∑ r ∈ predSupport ψ, (ψ r - ψ c) ≤
      (Finset.univ.erase c).sup' h2 (fun r ↦ ψ r - ψ c) * ((predSupport ψ).card : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using Finset.sum_le_sum hsup_le
  have hdiv := (div_le_iff₀ hS).mpr (h1.trans hsup)
  exact (one_le_div (add_pos one_pos (div_pos one_pos hS))).mpr (by linarith)

/-! ### 2. One-hot competitor bounds, convex subgradient inequality, and norm bounds -/

/-- When `c ∈ S(ψ)`, `φ_ψ(e_{ĉ}, e_c) ≤ ℓ(e_{ĉ}, e_c)` (`appendix.tex:771`). -/
theorem surrogateLoss_oneHot_le_of_mem {k : ℕ} {ψ : Fin k → ℝ} {cHat c : Fin k}
    (hc : c ∈ predSupport ψ) :
    surrogateLoss ψ (oneHot cHat) c ≤ zeroOneLoss (oneHot cHat) (oneHot c) := by
  have hS : (0 : ℝ) < (predSupport ψ).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c, hc⟩)
  rw [surrogateLoss_def, zeroOneLoss_def, dotProduct_oneHot_left]; simp only [hc, ite_true]
  have hsum_le : ∑ i ∈ predSupport ψ, oneHot cHat i ≤ 1 := by
    by_cases hm : cHat ∈ predSupport ψ
    · rw [Finset.sum_eq_single cHat (fun _ _ hi ↦ oneHot_of_ne hi) (absurd hm), oneHot_self]
    · rw [Finset.sum_eq_zero fun i hi ↦ oneHot_of_ne fun heq ↦ hm (by subst heq; exact hi)]
      norm_num
  linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum_le) hS.le]

private lemma sup'_oneHot_sub {k : ℕ} (hk : 2 ≤ k) (cHat c : Fin k) :
    (Finset.univ.erase c).sup' (Finset.card_pos.mp (by simp; omega))
      (fun r ↦ oneHot cHat r - oneHot cHat c) = if cHat = c then -1 else 1 := by
  have h2 : (Finset.univ.erase c).Nonempty := Finset.card_pos.mp (by simp; omega)
  split_ifs with heq
  · subst heq; let ⟨r₀, hr₀⟩ := h2
    have h0 := oneHot_of_ne (Finset.mem_erase.mp hr₀).1; have h1 := oneHot_self cHat
    refine le_antisymm (Finset.sup'_le h2 _ fun r hr ↦ ?_)
      (by linarith [Finset.le_sup' (fun r ↦ oneHot cHat r - oneHot cHat cHat) hr₀])
    rw [oneHot_of_ne (Finset.mem_erase.mp hr).1, oneHot_self]; norm_num
  · have hm : cHat ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩
    have h0 := oneHot_of_ne (Ne.symm heq); have h1 := oneHot_self cHat
    refine le_antisymm (Finset.sup'_le h2 _ fun r _ ↦ ?_)
      (by linarith [Finset.le_sup' (fun r ↦ oneHot cHat r - oneHot cHat c) hm])
    rw [oneHot_of_ne (Ne.symm heq), sub_zero]; by_cases hrc : r = cHat <;> simp [hrc]

/-- Exact formula `φ_ψ(e_{ĉ}, e_c) = 2 ℓ(e_{ĉ}, e_c) / (1 + 1 / |S(ψ)|)` for `c ∉ S(ψ)`
(`appendix.tex:811`). -/
theorem surrogateLoss_oneHot_eq_of_notMem {k : ℕ} (hk : 2 ≤ k) {ψ : Fin k → ℝ} {cHat c : Fin k}
    (hc : c ∉ predSupport ψ) :
    surrogateLoss ψ (oneHot cHat) c =
      (2 * zeroOneLoss (oneHot cHat) (oneHot c)) / (1 + 1 / ((predSupport ψ).card : ℝ)) := by
  have h2 : (Finset.univ.erase c).Nonempty := Finset.card_pos.mp (by simp; omega)
  rw [surrogateLoss_def, zeroOneLoss_oneHot]; simp only [hc, ite_false, h2, dite_true]
  rw [sup'_oneHot_sub hk cHat c]; by_cases heq : cHat = c <;> simp [heq]; ring

/-- Multi-class competitor bound `φ_ψ(e_{ĉ}, e_c) ≤ 2(1 - 1/k) ℓ(e_{ĉ}, e_c)` when `c ∉ S(ψ)`
(`appendix.tex:812`). -/
theorem surrogateLoss_oneHot_le_of_notMem {k : ℕ} (hk : 2 ≤ k) {ψ : Fin k → ℝ} {cHat c : Fin k}
    (hc : c ∉ predSupport ψ) :
    surrogateLoss ψ (oneHot cHat) c ≤
      2 * (1 - 1 / (k : ℝ)) * zeroOneLoss (oneHot cHat) (oneHot c) := by
  have : NeZero k := ⟨by omega⟩
  rw [surrogateLoss_oneHot_eq_of_notMem hk hc, zeroOneLoss_oneHot]; split_ifs with heq
  · simp
  · have hs : (0 : ℝ) < (predSupport ψ).card := Nat.cast_pos.mpr (predSupport_nonempty ψ).card_pos
    have hsk := card_predSupport_le_sub_one_of_notMem hc
    have hsk1 : ((predSupport ψ).card : ℝ) + 1 ≤ k := by
      exact_mod_cast (by omega : (predSupport ψ).card + 1 ≤ k)
    set s : ℝ := ((predSupport ψ).card : ℝ); have hs1 : (0 : ℝ) < s + 1 := add_pos hs one_pos
    have hden : 0 < 1 + 1 / s := add_pos one_pos (div_pos one_pos hs)
    have h1 : (1 : ℝ) = (1 - 1 / (s + 1)) * (1 + 1 / s) := by
      rw [one_sub_div hs1.ne', one_add_div hs.ne']; field_simp; ring
    have h3 : 1 ≤ (1 - 1 / (k : ℝ)) * (1 + 1 / s) := h1.trans_le
      (mul_le_mul_of_nonneg_right (by linarith [one_div_le_one_div_of_le hs1 hsk1]) hden.le)
    rw [mul_one, mul_one, div_le_iff₀ hden]; linarith

/-- Per-round Rakhlin–Sridharan surrogate-loss inequality (`appendix.tex:771-772`). -/
theorem expectedZeroOneLoss_sub_surrogate_le {k : ℕ} [NeZero k] (hk : 2 ≤ k) (ψ : Fin k → ℝ)
    (cHat c : Fin k) :
    expectedZeroOneLoss (simplexProjPMF ψ) (oneHot c) -
        (if c ∈ predSupport ψ then zeroOneLoss (oneHot cHat) (oneHot c)
         else surrogateLoss ψ (oneHot cHat) c) ≤
      surrogateLoss ψ ψ c - surrogateLoss ψ (oneHot cHat) c := by
  by_cases hc : c ∈ predSupport ψ
  · simp only [hc, ite_true]; rw [surrogateLoss_self_eq_expectedZeroOneLoss_of_mem hc]
    linarith [surrogateLoss_oneHot_le_of_mem (cHat := cHat) hc]
  · simp only [hc, ite_false]; rw [expectedZeroOneLoss_simplexProjPMF_of_notMem hc]
    linarith [one_le_surrogateLoss_self_of_notMem hk hc]

/-- Convex subgradient inequality (`appendix.tex:777`). -/
theorem surrogateLoss_sub_le_dotProduct_surrogateSubgrad {k : ℕ} (hk : 2 ≤ k) (ψ h : Fin k → ℝ)
    (c : Fin k) :
    surrogateLoss ψ ψ c - surrogateLoss ψ h c ≤ dotProduct (surrogateSubgrad ψ c) (ψ - h) := by
  rw [surrogateLoss_def, surrogateLoss_def, surrogateSubgrad_def]
  by_cases hc : c ∈ predSupport ψ
  · simp only [hc, ite_true]
    have h1 : ∑ x : Fin k, (if x ∈ predSupport ψ then 1 / ((predSupport ψ).card : ℝ) else 0) *
        (ψ x - h x) = ((∑ i ∈ predSupport ψ, ψ i) - (∑ i ∈ predSupport ψ, h i)) /
          ((predSupport ψ).card : ℝ) := by
      simp only [ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
    simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h1,
      show ∑ x, oneHot c x * (ψ x - h x) = ψ c - h c from dotProduct_oneHot_left c (ψ - h)]
    exact le_of_eq (by ring)
  · have h1 : (Finset.univ.erase c).Nonempty := Finset.card_pos.mp (by simp; omega)
    simp only [hc, ite_false, h1, dite_true]
    obtain ⟨hrM, hrE⟩ := Classical.choose_spec
      ((Finset.univ.erase c).exists_mem_eq_sup' h1 (fun r ↦ ψ r - ψ c))
    set rS := Classical.choose ((Finset.univ.erase c).exists_mem_eq_sup' h1 (fun r ↦ ψ r - ψ c))
    have hdot : dotProduct (fun i ↦ (oneHot rS i - oneHot c i) /
        (1 + 1 / ((predSupport ψ).card : ℝ))) (ψ - h) =
        ((ψ rS - h rS) - (ψ c - h c)) / (1 + 1 / ((predSupport ψ).card : ℝ)) := by
      have h1d := dotProduct_oneHot_left rS (ψ - h); have h2d := dotProduct_oneHot_left c (ψ - h)
      simp only [dotProduct, Pi.sub_apply] at h1d h2d ⊢
      rw [← h1d, ← h2d, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdot, hrE, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Finset.le_sup' (fun r ↦ h r - h c) hrM])
      (add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg _)))

/-- General squared Euclidean norm bound `‖∇_t‖_2^2 ≤ 2(1 - 1/k)^2` (`2 ≤ k`). -/
theorem l2VecNorm_surrogateSubgrad_sq_le {k : ℕ} (hk : 2 ≤ k) (ψ : Fin k → ℝ) (c : Fin k) :
    l2VecNorm (surrogateSubgrad ψ c) ^ 2 ≤ 2 * (1 - 1 / (k : ℝ)) ^ 2 := by
  have : NeZero k := ⟨by omega⟩
  have hs : (0 : ℝ) < (predSupport ψ).card := Nat.cast_pos.mpr (predSupport_nonempty ψ).card_pos
  rw [l2VecNorm_sq, surrogateSubgrad_def]; set S := predSupport ψ; set s : ℝ := (S.card : ℝ)
  by_cases hc : c ∈ S
  · simp only [hc, ite_true]
    have h1 : ∑ i : Fin k, (if i ∈ S then 1 / s else 0) ^ 2 = 1 / s := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hi])]
      have hc1 : ∑ i ∈ S, (if i ∈ S then 1 / s else 0) ^ 2 = ∑ _i ∈ S, (1 / s) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ite_true]
      rw [hc1, Finset.sum_const, nsmul_eq_mul]; change s * (1 / s) ^ 2 = 1 / s; field_simp
    have h2 : ∑ i : Fin k, 2 * (if i ∈ S then 1 / s else 0) * oneHot c i = 2 / s := by
      rw [Finset.sum_eq_single c (fun _ _ hi ↦ by simp [hi]) (absurd (Finset.mem_univ c))]
      simp only [hc, ite_true, oneHot_self, mul_one]; ring
    have hexp : ∑ i : Fin k, ((if i ∈ S then 1 / s else 0) - oneHot c i) ^ 2 = 1 - 1 / s := by
      have h3 : ∑ i : Fin k, (oneHot c i) ^ 2 = 1 := by simp [oneHot_apply]
      have h4 : ∀ i : Fin k, ((if i ∈ S then 1 / s else 0) - oneHot c i) ^ 2 =
          (if i ∈ S then 1 / s else 0) ^ 2 - 2 * (if i ∈ S then 1 / s else 0) * oneHot c i +
            (oneHot c i) ^ 2 := fun _ ↦ by ring
      simp only [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]; ring
    rw [hexp]; have hsk : s ≤ k := by dsimp only [s, S]; exact_mod_cast card_predSupport_le ψ
    nlinarith [one_div_le_one_div_of_le hs hsk,
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk : (2 : ℝ) ≤ k)]
  · have h1 : (Finset.univ.erase c).Nonempty := Finset.card_pos.mp (by simp; omega)
    simp only [hc, ite_false, h1, dite_true]
    obtain ⟨hrM, _⟩ := Classical.choose_spec
      ((Finset.univ.erase c).exists_mem_eq_sup' h1 (fun r ↦ ψ r - ψ c))
    set rS := Classical.choose ((Finset.univ.erase c).exists_mem_eq_sup' h1 (fun r ↦ ψ r - ψ c))
    have hne : rS ≠ c := (Finset.mem_erase.mp hrM).1
    have hoh : ∑ i : Fin k, (oneHot rS i - oneHot c i) ^ 2 = 2 := by
      have hsq : ∀ i : Fin k, (oneHot rS i - oneHot c i) ^ 2 = oneHot rS i + oneHot c i :=
        fun i ↦ by by_cases h1 : i = rS <;> by_cases h2 : i = c <;> simp_all
      simp only [hsq, Finset.sum_add_distrib, sum_oneHot]; norm_num
    have hs1 : (0 : ℝ) < s + 1 := add_pos hs one_pos
    have hfac : ∑ i : Fin k, ((oneHot rS i - oneHot c i) / (1 + 1 / s)) ^ 2 =
        2 * (1 - 1 / (s + 1)) ^ 2 := by
      simp only [div_pow, ← Finset.sum_div, hoh]
      rw [one_add_div hs.ne', one_sub_div hs1.ne']; field_simp; ring
    rw [hfac]; have hsk : S.card ≤ k - 1 := card_predSupport_le_sub_one_of_notMem hc
    have hsk1 : s + 1 ≤ k := by dsimp only [s]; exact_mod_cast (by omega : S.card + 1 ≤ k)
    have hnn1 : 0 ≤ 1 - 1 / (s + 1) := by
      linarith [(div_le_one hs1).mpr (by linarith : (1 : ℝ) ≤ s + 1)]
    linarith [pow_le_pow_left₀ hnn1
      (by linarith [one_div_le_one_div_of_le hs1 hsk1] : 1 - 1 / (s + 1) ≤ 1 - 1 / k) 2]

/-- Uniform Euclidean norm bound `‖∇_t‖_2 ≤ √2` (`2 ≤ k`). -/
theorem l2VecNorm_surrogateSubgrad_le_sqrt_two {k : ℕ} (hk : 2 ≤ k) (ψ : Fin k → ℝ) (c : Fin k) :
    l2VecNorm (surrogateSubgrad ψ c) ≤ Real.sqrt 2 := by
  have hsq := l2VecNorm_surrogateSubgrad_sq_le hk ψ c
  have hnn : 0 ≤ 1 - 1 / (k : ℝ) := by
    linarith [(div_le_one (by positivity : (0 : ℝ) < k)).mpr
      (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ k)]
  have hle1 : 1 - 1 / (k : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / k by positivity]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- Constant norm bound `‖∇_t‖_2 ≤ 2` (`main.tex:439`, Remark 5.2). -/
theorem l2VecNorm_surrogateSubgrad_le_two {k : ℕ} (hk : 2 ≤ k) (ψ : Fin k → ℝ) (c : Fin k) :
    l2VecNorm (surrogateSubgrad ψ c) ≤ 2 :=
  (l2VecNorm_surrogateSubgrad_le_sqrt_two hk ψ c).trans
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

/-- Dimension-dependent bound `‖∇_t‖_2 ≤ √k` used in Algorithm 3 (`main.tex:455`). -/
theorem l2VecNorm_surrogateSubgrad_le_sqrt_card {k : ℕ} (hk : 2 ≤ k) (ψ : Fin k → ℝ)
    (c : Fin k) : l2VecNorm (surrogateSubgrad ψ c) ≤ Real.sqrt (k : ℝ) :=
  (l2VecNorm_surrogateSubgrad_le_sqrt_two hk ψ c).trans (Real.sqrt_le_sqrt (by exact_mod_cast hk))

/-- Sharp binary squared norm bound `‖∇_t‖_2^2 ≤ 1/2` (`k = 2`). -/
theorem l2VecNorm_surrogateSubgrad_sq_le_fin_two (ψ : Fin 2 → ℝ) (c : Fin 2) :
    l2VecNorm (surrogateSubgrad ψ c) ^ 2 ≤ 1 / 2 := by
  have h := l2VecNorm_surrogateSubgrad_sq_le (le_refl 2) ψ c; norm_num at h; exact h

/-- Sharp binary norm bound `‖∇_t‖_2 ≤ 1 / √2` (`k = 2`). -/
theorem l2VecNorm_surrogateSubgrad_le_fin_two (ψ : Fin 2 → ℝ) (c : Fin 2) :
    l2VecNorm (surrogateSubgrad ψ c) ≤ 1 / Real.sqrt 2 := by
  have h := Real.le_sqrt_of_sq_le (l2VecNorm_surrogateSubgrad_sq_le_fin_two ψ c)
  rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at h

/-! ### 3. Lemmas C.1, C.2, C.5, and literal-support counterexample -/

/-- Every column `F_{:, u}` of an allowed labeling `F ∈ ℱ` is a one-hot vector `e_c`. -/
theorem IsAllowedLabeling.col_eq_oneHot {k : ℕ} {V : Type*} {F : Matrix (Fin k) V ℝ}
    (hF : IsAllowedLabeling F) (u : V) : ∃ c : Fin k, (fun i ↦ F i u) = oneHot c := by
  obtain ⟨h01, hsum⟩ := isAllowedLabeling_iff.mp hF
  obtain ⟨c, hc⟩ : ∃ c : Fin k, F c u = 1 := by
    by_contra! hne
    have hz : ∀ i, F i u = 0 := fun i ↦ (h01 i u).elim id (fun h ↦ absurd h (hne i))
    have := hsum u; simp [hz] at this
  refine ⟨c, funext fun i ↦ ?_⟩
  by_cases hi : i = c
  · subst hi; simp [hc]
  · simp only [oneHot_of_ne hi]; refine (h01 i u).elim id fun h ↦ False.elim ?_
    have hnn : ∀ j, 0 ≤ F j u := fun j ↦
      (h01 j u).elim (fun hj ↦ by linarith) (fun hj ↦ by linarith)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, c} : Finset (Fin k))) fun j _ _ ↦ hnn j
    rw [Finset.sum_pair hi, hsum u] at h2; linarith

/-- Every column of an allowed labeling incurs nonnegative 0-1 loss against `oneHot y`. -/
theorem IsAllowedLabeling.zeroOneLoss_col_nonneg {k : ℕ} {V : Type*} {F : Matrix (Fin k) V ℝ}
    (hF : IsAllowedLabeling F) (u : V) (y : Fin k) :
    0 ≤ zeroOneLoss (fun i ↦ F i u) (oneHot y) := by
  obtain ⟨c, hc⟩ := hF.col_eq_oneHot u; rw [hc, zeroOneLoss_oneHot]; split_ifs <;> norm_num

/-- **Lemma C.1** (`lemma-4.1`, surrogate mixed-loss step, `appendix.tex:763-789`). -/
theorem lemma_C1_surrogate_step {k n : ℕ} {V : Type*} [NeZero k] (hk : 2 ≤ k)
    (ψ : Fin n → Fin k → ℝ) (v : Fin n → V) (y : Fin n → Fin k)
    {F : Matrix (Fin k) V ℝ} (hF : IsAllowedLabeling F) :
    ∑ t : Fin n, expectedZeroOneLoss (simplexProjPMF (ψ t)) (oneHot (y t)) -
        ∑ t : Fin n,
          (if y t ∈ predSupport (ψ t) then zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t))
           else surrogateLoss (ψ t) (fun i ↦ F i (v t)) (y t)) ≤
      ∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t - fun i ↦ F i (v t)) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun t _ ↦ ?_
  obtain ⟨c, hc⟩ := hF.col_eq_oneHot (v t); rw [hc]
  exact (expectedZeroOneLoss_sub_surrogate_le hk (ψ t) c (y t)).trans
    (surrogateLoss_sub_le_dotProduct_surrogateSubgrad hk (ψ t) (oneHot c) (y t))

/-- **Lemma C.2** (`appendix.tex:792-815`): multi-class pointwise regret inequality. -/
theorem lemma_C2_pointwise_regret_bound {k n : ℕ} {V : Type*} [NeZero k] (hk : 2 ≤ k)
    (ψ : Fin n → Fin k → ℝ) (v : Fin n → V) (y : Fin n → Fin k)
    {F : Matrix (Fin k) V ℝ} (hF : IsAllowedLabeling F) :
    ∑ t : Fin n, expectedZeroOneLoss (simplexProjPMF (ψ t)) (oneHot (y t)) ≤
      (2 * (1 - 1 / (k : ℝ)) *
          ∑ t ∈ Finset.univ.filter (fun t ↦ y t ∉ predSupport (ψ t)),
            zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t)) +
        ∑ t ∈ Finset.univ.filter (fun t ↦ y t ∈ predSupport (ψ t)),
          zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t))) +
      ∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t - fun i ↦ F i (v t)) := by
  classical
  have hC1 := lemma_C1_surrogate_step hk ψ v y hF
  set f := fun t : Fin n ↦ if y t ∈ predSupport (ψ t)
    then zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t))
    else surrogateLoss (ψ t) (fun i ↦ F i (v t)) (y t)
  have hin : ∑ t ∈ Finset.univ.filter (fun t ↦ y t ∈ predSupport (ψ t)), f t =
      ∑ t ∈ Finset.univ.filter (fun t ↦ y t ∈ predSupport (ψ t)),
        zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t)) := Finset.sum_congr rfl fun t ht ↦ by
    simp only [f, (Finset.mem_filter.mp ht).2, ite_true]
  have hout : ∑ t ∈ Finset.univ.filter (fun t ↦ y t ∉ predSupport (ψ t)), f t ≤
      2 * (1 - 1 / (k : ℝ)) * ∑ t ∈ Finset.univ.filter (fun t ↦ y t ∉ predSupport (ψ t)),
        zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have hnot : y t ∉ predSupport (ψ t) := (Finset.mem_filter.mp ht).2
    obtain ⟨c, hc⟩ := hF.col_eq_oneHot (v t)
    simp only [f, hnot, ite_false, hc]; exact surrogateLoss_oneHot_le_of_notMem hk hnot
  linarith [Finset.sum_filter_add_sum_filter_not Finset.univ (fun t ↦ y t ∈ predSupport (ψ t)) f]

private lemma bddAbove_subgrad_diff_image {k n : ℕ} {V : Type*} [Fintype V]
    (Kinv : Matrix V V ℝ) (lam : ℝ) (ψ : Fin n → Fin k → ℝ) (v : Fin n → V)
    (y : Fin n → Fin k) :
    BddAbove ((fun F : Matrix (Fin k) V ℝ ↦
      ∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t - fun i ↦ F i (v t))) ''
      {F | IsSmoothLabeling Kinv lam F}) := by
  refine ⟨∑ t : Fin n, ∑ i : Fin k,
    (surrogateSubgrad (ψ t) (y t) i * ψ t i + |surrogateSubgrad (ψ t) (y t) i|), ?_⟩
  rintro _ ⟨F, hF, rfl⟩; refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : |F i (v t)| ≤ 1 := by
    rcases (isAllowedLabeling_iff.mp (isSmoothLabeling_iff.mp hF).1).1 i (v t) with h | h <;>
      simp [h]
  have h2 : -(surrogateSubgrad (ψ t) (y t) i * F i (v t)) ≤ |surrogateSubgrad (ψ t) (y t) i| := by
    nlinarith [neg_le_abs (surrogateSubgrad (ψ t) (y t) i * F i (v t)),
      abs_mul (surrogateSubgrad (ψ t) (y t) i) (F i (v t)),
      mul_le_mul_of_nonneg_left h1 (abs_nonneg (surrogateSubgrad (ψ t) (y t) i))]
  simp only [Pi.sub_apply]; linarith

/-- Quantifier-free form of **Lemma C.5** (`appendix.tex:872-877`). -/
theorem scaledOnlineRegret_le_of_forall_isSmoothLabeling {k n : ℕ} {V : Type*} [Fintype V]
    [NeZero k] (hk : 2 ≤ k) (Kinv : Matrix V V ℝ) (lam : ℝ) (ψ : Fin n → Fin k → ℝ)
    (v : Fin n → V) (y : Fin n → Fin k)
    (hFne : {F : Matrix (Fin k) V ℝ | IsSmoothLabeling Kinv lam F}.Nonempty) {B : ℝ}
    (hB : ∀ F : Matrix (Fin k) V ℝ, IsSmoothLabeling Kinv lam F →
      ∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t - fun i ↦ F i (v t)) ≤ B) :
    scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam v
      (fun t ↦ simplexProjPMF (ψ t)) y ≤ B := by
  rw [scaledOnlineRegret_def]
  have h1k : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  have hα : 0 < 2 * (1 - 1 / (k : ℝ)) := by linarith
  set E := ∑ t : Fin n, expectedZeroOneLoss (simplexProjPMF (ψ t)) (oneHot (y t))
  suffices h : (E - B) / (2 * (1 - 1 / (k : ℝ))) ≤ sInf ((fun F : Matrix (Fin k) V ℝ ↦
      ∑ t : Fin n, zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t))) ''
      {F | IsSmoothLabeling Kinv lam F}) by linarith [(div_le_iff₀ hα).mp h]
  refine le_csInf (hFne.image _) ?_; rintro _ ⟨F, hF, rfl⟩
  have hAllow := (isSmoothLabeling_iff.mp hF).1
  have hC1 := lemma_C1_surrogate_step hk ψ v y hAllow; have hFB := hB F hF
  have hterm : ∑ t : Fin n, (if y t ∈ predSupport (ψ t)
        then zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t))
        else surrogateLoss (ψ t) (fun i ↦ F i (v t)) (y t)) ≤
      (2 * (1 - 1 / (k : ℝ))) * ∑ t : Fin n, zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases ht : y t ∈ predSupport (ψ t)
    · simp only [ht, ite_true]; nlinarith [hAllow.zeroOneLoss_col_nonneg (v t) (y t)]
    · obtain ⟨c, hc⟩ := hAllow.col_eq_oneHot (v t)
      simp only [ht, ite_false, hc]; exact surrogateLoss_oneHot_le_of_notMem hk ht
  dsimp only; rw [div_le_iff₀ hα]; linarith

/-- **Lemma C.5** (`appendix.tex:872-877`): supremum form of the scaled online regret bound. -/
theorem lemma_C5_scaledOnlineRegret_le_sSup {k n : ℕ} {V : Type*} [Fintype V] [NeZero k]
    (hk : 2 ≤ k) (Kinv : Matrix V V ℝ) (lam : ℝ) (ψ : Fin n → Fin k → ℝ) (v : Fin n → V)
    (y : Fin n → Fin k)
    (hFne : {F : Matrix (Fin k) V ℝ | IsSmoothLabeling Kinv lam F}.Nonempty) :
    scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam v
        (fun t ↦ simplexProjPMF (ψ t)) y ≤
      sSup ((fun F : Matrix (Fin k) V ℝ ↦
        ∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t - fun i ↦ F i (v t))) ''
        {F | IsSmoothLabeling Kinv lam F}) :=
  scaledOnlineRegret_le_of_forall_isSmoothLabeling hk Kinv lam ψ v y hFne fun F hF ↦
    le_csSup (bddAbove_subgrad_diff_image Kinv lam ψ v y) ⟨F, hF, rfl⟩

/-- The `main.tex:433` scaling `(2k - 1)/k` is at most `2(1 - 1/k)`. -/
theorem scaledOnlineRegret_paper_scale_le {k n : ℕ} {V : Type*} [Fintype V] (hk : 1 ≤ k)
    (Kinv : Matrix V V ℝ) (lam : ℝ) (v : Fin n → V) (q : Fin n → PMF (Fin k))
    (y : Fin n → Fin k) :
    scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) Kinv lam v q y ≤
      scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam v q y := by
  rw [scaledOnlineRegret_def, scaledOnlineRegret_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hα : 2 * (1 - 1 / (k : ℝ)) ≤ (2 * (k : ℝ) - 1) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]; have hk_ne := hk_pos.ne'; field_simp; linarith
  have hinf_nn : 0 ≤ sInf ((fun F : Matrix (Fin k) V ℝ ↦
      ∑ t : Fin n, zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t))) ''
      {F | IsSmoothLabeling Kinv lam F}) :=
    Real.sInf_nonneg fun _ ⟨F, hF, hEq⟩ ↦ hEq ▸ Finset.sum_nonneg fun t _ ↦
      (isSmoothLabeling_iff.mp hF).1.zeroOneLoss_col_nonneg (v t) (y t)
  nlinarith

/-- At `k = 2`, `2 * (1 - 1 / 2) = 1`, recovering `onlineRegret` (`main.tex:436`). -/
theorem scaledOnlineRegret_fin_two_eq_onlineRegret {n : ℕ} {V : Type*} [Fintype V]
    (Kinv : Matrix V V ℝ) (lam : ℝ) (v : Fin n → V) (q : Fin n → PMF (Fin 2))
    (y : Fin n → Fin 2) :
    scaledOnlineRegret (2 * (1 - 1 / (2 : ℝ))) Kinv lam v q y = onlineRegret Kinv lam v q y := by
  rw [onlineRegret_def]; norm_num

/-- Unscaled binary specialization (`k = 2`) of **Lemma C.1** (`lemma-4.1`,
`appendix.tex:760-790`). -/
theorem lemma_C1_onlineRegret_fin_two {n : ℕ} {V : Type*} [Fintype V]
    (Kinv : Matrix V V ℝ) (lam : ℝ) (ψ : Fin n → Fin 2 → ℝ) (v : Fin n → V)
    (y : Fin n → Fin 2)
    (hFne : {F : Matrix (Fin 2) V ℝ | IsSmoothLabeling Kinv lam F}.Nonempty) :
    onlineRegret Kinv lam v (fun t ↦ simplexProjPMF (ψ t)) y ≤
      sSup ((fun F : Matrix (Fin 2) V ℝ ↦
        ∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t - fun i ↦ F i (v t))) ''
        {F | IsSmoothLabeling Kinv lam F}) := by
  rw [← scaledOnlineRegret_fin_two_eq_onlineRegret]
  exact lemma_C5_scaledOnlineRegret_le_sSup (le_refl 2) Kinv lam ψ v y hFne

/-- Counterexample refuting literal vector-support `vecSupport` (`main.tex:267`,
`appendix.tex:771, 808`) on `ψ = ![0, -2]`. -/
theorem counterexample_literal_vecSupport_surrogate :
    let ψ : Fin 2 → ℝ := ![0, -2]
    (0 : Fin 2) ∉ vecSupport ψ ∧ vecSupport ψ = {(1 : Fin 2)} ∧
      simplexProjVec ψ = ![1, 0] ∧ (0 : Fin 2) ∈ predSupport ψ ∧
      expectedZeroOneLoss (simplexProjPMF ψ) (oneHot (0 : Fin 2)) = 0 ∧
      expectedZeroOneLoss (simplexProjPMF ψ) (oneHot (0 : Fin 2)) ≠ 1 := by
  intro ψ
  have hlp : WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) = Optimization.projSimplex (WithLp.toLp 2 ψ) :=
    Optimization.eq_projSimplex_of_eq_max (lam := -1)
      (fun i ↦ by fin_cases i <;> norm_num [ψ]) (by simp [Fin.sum_univ_two])
  have hproj : simplexProjVec ψ = ![1, 0] := by ext i; rw [simplexProjVec_apply, ← hlp]
  have hloss : expectedZeroOneLoss (simplexProjPMF ψ) (oneHot (0 : Fin 2)) = 0 := by
    rw [expectedZeroOneLoss_simplexProjPMF, hproj]; norm_num
  exact ⟨by rw [mem_vecSupport_iff]; simp [ψ],
    by ext i; rw [mem_vecSupport_iff, Finset.mem_singleton]; fin_cases i <;> simp [ψ],
    hproj, by rw [mem_predSupport_iff, hproj]; norm_num, hloss, by norm_num [hloss]⟩

/-! ### 4. Convex relaxation inclusion, Lemma C.4, Lemma C.3, and literal counterexample -/

/-- Positive definiteness of `K⁻¹ / (2λ) + I / (2n)` for `K⁻¹ ≽ 0`, `λ > 0`, `[Nonempty V]`. -/
theorem regularizedKernel_inv_posDef {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {Kinv : Matrix V V ℝ} (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ((1 / (2 * lam)) • Kinv +
      (1 / (2 * (Fintype.card V : ℝ))) • (1 : Matrix V V ℝ)).PosDef := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact Matrix.PosDef.posSemidef_add (hK.smul (by positivity))
    (Matrix.PosDef.one.smul (by positivity))

/-- Invertibility of `K⁻¹ / (2λ) + I / (2n)` for `K⁻¹ ≽ 0`, `λ > 0`, `[Nonempty V]`. -/
theorem regularizedKernel_inv_isUnit {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {Kinv : Matrix V V ℝ} (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit ((1 / (2 * lam)) • Kinv +
      (1 / (2 * (Fintype.card V : ℝ))) • (1 : Matrix V V ℝ)) :=
  (regularizedKernel_inv_posDef hK hlam).isUnit

/-- Positive definiteness of `regularizedKernel Kinv lam` (`main.tex:240`). -/
theorem regularizedKernel_posDef {V : Type*} [Fintype V] [Nonempty V]
    {Kinv : Matrix V V ℝ} (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (regularizedKernel Kinv lam).PosDef := by
  classical rw [regularizedKernel_def]; exact (regularizedKernel_inv_posDef hK hlam).inv

/-- Exact inverse identity `(M_{λ,β})⁻¹ = K⁻¹ / (2λ) + I / (2n)`. -/
theorem regularizedKernel_inv_eq {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {Kinv : Matrix V V ℝ} (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (regularizedKernel Kinv lam)⁻¹ =
      (1 / (2 * lam)) • Kinv + (1 / (2 * (Fintype.card V : ℝ))) • (1 : Matrix V V ℝ) := by
  rw [regularizedKernel_def]
  exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (regularizedKernel_inv_isUnit hK hlam)))

/-- Convex relaxation inclusion `ℱ_{λ,β} ⊆ F̄_{λ,β}` (`main.tex:238`). -/
theorem IsSmoothLabeling.isRelaxedLabeling {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {Kinv : Matrix V V ℝ} (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    {F : Matrix (Fin k) V ℝ} (hF : IsSmoothLabeling Kinv lam F) :
    IsRelaxedLabeling (regularizedKernel Kinv lam) F := by
  classical
  obtain ⟨hAllow, hSmooth⟩ := isSmoothLabeling_iff.mp hF
  obtain ⟨h01, hcol⟩ := isAllowedLabeling_iff.mp hAllow
  rw [isRelaxedLabeling_def, regularizedKernel_inv_eq hK hlam, quadSmoothness_def]
  have h1 : ∑ i : Fin k, dotProduct (F i) ((1 : Matrix V V ℝ) *ᵥ F i) = (Fintype.card V : ℝ) := by
    calc _ = ∑ j : V, ∑ i : Fin k, F i j * F i j := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl
            fun i _ ↦ by simp
      _ = ∑ j : V, ∑ i : Fin k, F i j := Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl
          fun i _ ↦ by rcases h01 i j with h | h <;> simp [h]
      _ = (Fintype.card V : ℝ) := by simp [hcol]
  have hsplit : ∑ i : Fin k, dotProduct (F i) (((1 / (2 * lam)) • Kinv +
      (1 / (2 * (Fintype.card V : ℝ))) • (1 : Matrix V V ℝ)) *ᵥ F i) =
      (1 / (2 * lam)) * quadSmoothness Kinv F +
        (1 / (2 * (Fintype.card V : ℝ))) * (Fintype.card V : ℝ) := by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, quadSmoothness_def, h1]
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have ht1 : (1 / (2 * lam)) * quadSmoothness Kinv F ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hSmooth (by positivity)).trans_eq (by field_simp)
  have ht2 : (1 / (2 * (Fintype.card V : ℝ))) * (Fintype.card V : ℝ) = 1 / 2 := by field_simp
  rw [hsplit]; linarith

private lemma unnormLaplacian_posSemidef_local {V : Type*} [Fintype V] (G : EdgeWeightedGraph V) :
    G.unnormLaplacian.PosSemidef := by
  classical
  have hsymm : G.unnormLaplacian.IsSymm := by
    rw [G.unnormLaplacian_def, G.degDiag_def]; exact (Matrix.isSymm_diagonal _).sub G.isSymm_weight
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]) fun x ↦ ?_
  rw [star_trivial]
  have hcomm : ∑ u : V, ∑ v : V, G.weight u v * x v ^ 2 =
      ∑ u : V, ∑ v : V, G.weight u v * x u ^ 2 :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [G.weight_comm])
  have hsq : dotProduct x (G.unnormLaplacian *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 := by
    rw [G.unnormLaplacian_def, sub_mulVec, dotProduct_sub]
    have hD : dotProduct x (G.degDiag *ᵥ x) = ∑ u : V, ∑ v : V, G.weight u v * x u ^ 2 := by
      simp only [dotProduct, G.degDiag_def, mulVec_diagonal, G.weightedDeg_def, Finset.sum_mul,
        Finset.mul_sum]; congr! 2 with u _ v _; ring
    have hW : dotProduct x (G.weight *ᵥ x) = ∑ u : V, ∑ v : V, G.weight u v * x u * x v := by
      simp only [dotProduct, mulVec, Finset.mul_sum]; congr! 2 with u _ v _; ring
    have hrhs : ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 =
        (∑ u, ∑ v, G.weight u v * x u ^ 2) - 2 * (∑ u, ∑ v, G.weight u v * x u * x v) +
          ∑ u, ∑ v, G.weight u v * x v ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr! 2 with u _ v _; ring
    rw [hD, hW, hrhs, hcomm]; ring
  rw [hsq]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (G.weight_nonneg u v) (sq_nonneg _))

/-- Counterexample refuting `main.tex:236` (`F M Fᵀ` instead of `F M⁻¹ Fᵀ`) on `K_4`. -/
theorem counterexample_paper_literal_relaxed_labeling :
    let G := EdgeWeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
    let F : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i _ ↦ oneHot (0 : Fin 2) i
    IsSmoothLabeling G.kernelInv1 2 F ∧ quadSmoothness G.kernelInv1 F = 0 ∧
      quadSmoothness (regularizedKernel G.kernelInv1 2) F = 32 ∧
      ¬ IsPaperLiteralRelaxedLabeling (regularizedKernel G.kernelInv1 2) F := by
  intro G F
  have hF_allow : IsAllowedLabeling F :=
    isAllowedLabeling_iff.mpr ⟨fun i j ↦ by fin_cases i <;> simp [F], fun j ↦ by simp [F]⟩
  have hL_ones : G.unnormLaplacian *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = 0 := by
    ext u; rw [G.unnormLaplacian_def, sub_mulVec, Pi.sub_apply, G.degDiag_def, mulVec_diagonal,
      mul_one, G.weightedDeg_def, mulVec, dotProduct]; simp
  have hF0 : F 0 = fun _ : Fin 4 ↦ (1 : ℝ) := by ext j; simp [F]
  have hF1 : F 1 = 0 := by ext j; simp [F]
  have hsmooth_val : quadSmoothness G.kernelInv1 F = 0 := by
    rw [quadSmoothness_def, G.kernelInv1_def, Fin.sum_univ_two, hF0, hF1, hL_ones]; simp
  set A : Matrix (Fin 4) (Fin 4) ℝ := ((1 : ℝ) / (2 * 2)) • G.kernelInv1 +
    (1 / (2 * (Fintype.card (Fin 4) : ℝ))) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hunit := regularizedKernel_inv_isUnit (unnormLaplacian_posSemidef_local G)
    (lam := (2 : ℝ)) (by norm_num)
  have hA_mul : regularizedKernel G.kernelInv1 2 * A = 1 := by
    rw [regularizedKernel_def]; exact Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (by simpa [A, G.kernelInv1_def] using hunit))
  have hA_ones : A *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = (1 / 8 : ℝ) • (fun _ : Fin 4 ↦ (1 : ℝ)) := by
    simp only [A, add_mulVec, smul_mulVec, G.kernelInv1_def, hL_ones, smul_zero, zero_add,
      one_mulVec, Fintype.card_fin]; norm_num
  have hM_ones : regularizedKernel G.kernelInv1 2 *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = fun _ ↦ 8 := by
    have hstep := congr_arg ((8 : ℝ) • ·) (show regularizedKernel G.kernelInv1 2 *ᵥ
      (A *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ))) = fun _ : Fin 4 ↦ (1 : ℝ) by
        rw [mulVec_mulVec, hA_mul, one_mulVec])
    rw [hA_ones, mulVec_smul, smul_smul] at hstep; norm_num at hstep
    ext u; simpa using congr_fun hstep u
  have hquad_M : quadSmoothness (regularizedKernel G.kernelInv1 2) F = 32 := by
    rw [quadSmoothness_def, Fin.sum_univ_two, hF0, hF1, hM_ones]; simp [dotProduct]; norm_num
  exact ⟨isSmoothLabeling_iff.mpr ⟨hF_allow, by linarith⟩, hsmooth_val, hquad_M,
    by rw [isPaperLiteralRelaxedLabeling_iff, hquad_M]; norm_num⟩

/-- Bridge identity `tr(F A Fᵀ) = quadSmoothness A F`. -/
theorem trace_mul_mul_transpose_eq_quadSmoothness {k : ℕ} {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (F : Matrix (Fin k) V ℝ) :
    (F * A * Fᵀ).trace = quadSmoothness A F := by
  rw [quadSmoothness_def, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Optimal solution `F^* = -(1 / √(tr(Y M Yᵀ))) • (Y M)` (`appendix.tex:852`). -/
noncomputable def traceOptMinimizer {k : ℕ} {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (Y : Matrix (Fin k) V ℝ) : Matrix (Fin k) V ℝ :=
  -(1 / Real.sqrt (Y * M * Yᵀ).trace) • (Y * M)

/-- Unfolding identity for `traceOptMinimizer`. -/
theorem traceOptMinimizer_def {k : ℕ} {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (Y : Matrix (Fin k) V ℝ) :
    traceOptMinimizer M Y = -(1 / Real.sqrt (Y * M * Yᵀ).trace) • (Y * M) := by rfl

private lemma trace_ymyt_nonneg {k : ℕ} {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.PosSemidef) (Y : Matrix (Fin k) V ℝ) : 0 ≤ (Y * M * Yᵀ).trace :=
  (by simpa [conjTranspose_eq_transpose_of_trivial] using
    hM.mul_mul_conjTranspose_same Y : (Y * M * Yᵀ).PosSemidef).trace_nonneg

private lemma trace_cauchy_schwarz_of_posSemidef {k : ℕ} {V : Type*} [Fintype V]
    {C : Matrix V V ℝ} (hC : C.PosSemidef) (U W : Matrix (Fin k) V ℝ) :
    ((U * C * Wᵀ).trace) ^ 2 ≤ (U * C * Uᵀ).trace * (W * C * Wᵀ).trace := by
  have hC_symm : Cᵀ = C := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  have hWU : (W * C * Uᵀ).trace = (U * C * Wᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hC_symm, Matrix.mul_assoc]
  have hq : ∀ t : ℝ, 0 ≤ (U * C * Uᵀ).trace + 2 * t * (U * C * Wᵀ).trace +
      t ^ 2 * (W * C * Wᵀ).trace := fun t ↦ by
    have h := trace_ymyt_nonneg hC (U + t • W)
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hWU]
      at h
    linarith
  set a := (U * C * Uᵀ).trace; set b := (U * C * Wᵀ).trace; set c := (W * C * Wᵀ).trace
  rcases eq_or_lt_of_le (trace_ymyt_nonneg hC W) with hc0 | hcp
  · have hc0' : c = 0 := hc0.symm
    have hb0 : b = 0 := by
      by_contra hne; have h1 := hq (-(a + 1) / (2 * b)); rw [hc0', mul_zero, add_zero] at h1
      have h2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp
      linarith
    rw [hb0, hc0']; norm_num
  · have h1 := hq (-b / c)
    have h2 : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by field_simp; ring
    rw [h2] at h1; exact (div_le_iff₀ hcp).mp (by linarith)

private lemma mul_inv_mul_transpose_eq {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) (Y : Matrix (Fin k) V ℝ) :
    (Y * M) * M⁻¹ * (Y * M)ᵀ = Y * M * Yᵀ := by
  have hM_symm : Mᵀ = M := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hM_mul_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  rw [Matrix.transpose_mul, hM_symm]; simp only [Matrix.mul_assoc, hM_mul_inv, Matrix.mul_one]

/-- Lower bound in **Lemma C.4** (`lemma:4.4`, `appendix.tex:846-855`). -/
theorem trace_opt_min_le {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) (Y F : Matrix (Fin k) V ℝ)
    (hF : (F * M⁻¹ * Fᵀ).trace ≤ 1) : -Real.sqrt (Y * M * Yᵀ).trace ≤ (F * Yᵀ).trace := by
  have hM_symm : Mᵀ = M := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hMinv_mul : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  have hcs := trace_cauchy_schwarz_of_posSemidef hM.inv.posSemidef F (Y * M)
  have hleft : F * M⁻¹ * (Y * M)ᵀ = F * Yᵀ := by
    rw [Matrix.transpose_mul, hM_symm]
    calc F * M⁻¹ * (M * Yᵀ) = F * (M⁻¹ * M) * Yᵀ := by simp only [Matrix.mul_assoc]
      _ = F * Yᵀ := by rw [hMinv_mul, Matrix.mul_one]
  rw [hleft, mul_inv_mul_transpose_eq hM Y] at hcs
  have hYM_nn := trace_ymyt_nonneg hM.posSemidef Y
  have hsq : ((F * Yᵀ).trace) ^ 2 ≤ (Y * M * Yᵀ).trace := by nlinarith
  linarith [(abs_le.mp (Real.abs_le_sqrt hsq)).1]

private lemma trace_traceOptMinimizer_eq_of_pos {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) {Y : Matrix (Fin k) V ℝ} (hpos : 0 < (Y * M * Yᵀ).trace) :
    (traceOptMinimizer M Y * M⁻¹ * (traceOptMinimizer M Y)ᵀ).trace = 1 := by
  set s := Real.sqrt (Y * M * Yᵀ).trace
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [traceOptMinimizer_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, mul_inv_mul_transpose_eq hM Y]
  simp only [smul_eq_mul]
  calc -(1 / s) * (-(1 / s) * (Y * M * Yᵀ).trace) = -(1 / s) * (-(1 / s) * s ^ 2) := by
          rw [Real.sq_sqrt hpos.le]
    _ = 1 := by field_simp

/-- Primal feasibility of `traceOptMinimizer M Y`: `tr(F^* M⁻¹ (F^*)ᵀ) ≤ 1`. -/
theorem trace_traceOptMinimizer_le_one {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) (Y : Matrix (Fin k) V ℝ) :
    (traceOptMinimizer M Y * M⁻¹ * (traceOptMinimizer M Y)ᵀ).trace ≤ 1 := by
  rcases eq_or_lt_of_le (trace_ymyt_nonneg hM.posSemidef Y) with h0 | hpos
  · rw [traceOptMinimizer_def, ← h0]; simp
  · exact (trace_traceOptMinimizer_eq_of_pos hM hpos).le

/-- Sharp feasibility `tr(F^* M⁻¹ (F^*)ᵀ) = 1` when `Y ≠ 0`. -/
theorem trace_traceOptMinimizer_eq_one {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) {Y : Matrix (Fin k) V ℝ} (hY : Y ≠ 0) :
    (traceOptMinimizer M Y * M⁻¹ * (traceOptMinimizer M Y)ᵀ).trace = 1 := by
  refine trace_traceOptMinimizer_eq_of_pos hM ?_
  rw [trace_mul_mul_transpose_eq_quadSmoothness, quadSmoothness_def]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, Y i ≠ 0 := by
    by_contra! h0; exact hY (Matrix.ext fun i j ↦ congr_fun (h0 i) j)
  exact Finset.sum_pos' (fun i _ ↦ by simpa using hM.posSemidef.dotProduct_mulVec_nonneg (Y i))
    ⟨i₀, Finset.mem_univ i₀, by simpa using hM.dotProduct_mulVec_pos hi₀⟩

/-- Attainment of the optimal value `tr(F^* Yᵀ) = -√(tr(Y M Yᵀ))` (`appendix.tex:854`). -/
theorem trace_traceOptMinimizer_mul_transpose {k : ℕ} {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.PosDef) (Y : Matrix (Fin k) V ℝ) :
    (traceOptMinimizer M Y * Yᵀ).trace = -Real.sqrt (Y * M * Yᵀ).trace := by
  have hYM_nn := trace_ymyt_nonneg hM.posSemidef Y
  rw [traceOptMinimizer_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  set s := Real.sqrt (Y * M * Yᵀ).trace
  by_cases hs : s = 0
  · simp [hs]
  · calc -(1 / s) * (Y * M * Yᵀ).trace = -(1 / s) * s ^ 2 := by rw [Real.sq_sqrt hYM_nn]
      _ = -s := by field_simp

/-- **Lemma C.4** (`lemma:4.4`, `equ:trace-opt`, `appendix.tex:846-870`). -/
theorem trace_opt_min {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.PosDef) (Y : Matrix (Fin k) V ℝ) :
    (∀ F : Matrix (Fin k) V ℝ, (F * M⁻¹ * Fᵀ).trace ≤ 1 →
      -Real.sqrt (Y * M * Yᵀ).trace ≤ (F * Yᵀ).trace) ∧
      (traceOptMinimizer M Y * M⁻¹ * (traceOptMinimizer M Y)ᵀ).trace ≤ 1 ∧
      (Y ≠ 0 → (traceOptMinimizer M Y * M⁻¹ * (traceOptMinimizer M Y)ᵀ).trace = 1) ∧
      (traceOptMinimizer M Y * Yᵀ).trace = -Real.sqrt (Y * M * Yᵀ).trace :=
  ⟨fun F hF ↦ trace_opt_min_le hM Y F hF, trace_traceOptMinimizer_le_one hM Y,
    fun hY ↦ trace_traceOptMinimizer_eq_one hM hY, trace_traceOptMinimizer_mul_transpose hM Y⟩

/-- Aggregate subgradient matrix `G ∈ ℝ^{k × V}` summing `g t` over rounds `t` visiting `u`. -/
noncomputable def aggGradMatrix {k n : ℕ} {V : Type*} (g : Fin n → Fin k → ℝ)
    (v : Fin n → V) : Matrix (Fin k) V ℝ :=
  Matrix.of fun i u ↦ by classical exact ∑ t : Fin n with v t = u, g t i

/-- Entry formula for `aggGradMatrix` when `V` carries `[DecidableEq V]`. -/
theorem aggGradMatrix_apply {k n : ℕ} {V : Type*} [DecidableEq V] (g : Fin n → Fin k → ℝ)
    (v : Fin n → V) (i : Fin k) (u : V) :
    aggGradMatrix g v i u = ∑ t : Fin n with v t = u, g t i := by
  classical
  simp only [aggGradMatrix, Matrix.of_apply]; convert rfl

/-- When `v` is injective, column `v t` of `aggGradMatrix g v` equals `g t`. -/
theorem aggGradMatrix_apply_of_injective {k n : ℕ} {V : Type*} (g : Fin n → Fin k → ℝ)
    {v : Fin n → V} (hv : Function.Injective v) (i : Fin k) (t : Fin n) :
    aggGradMatrix g v i (v t) = g t i := by
  classical
  rw [aggGradMatrix_apply]
  exact Finset.sum_eq_single t (fun s hs hne ↦ False.elim (hne (hv (Finset.mem_filter.mp hs).2)))
    (fun h ↦ False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩)))

/-- When `e : Fin n ≃ V`, column `u` of `aggGradMatrix g e` equals `g (e.symm u)`. -/
theorem aggGradMatrix_of_equiv {k n : ℕ} {V : Type*} (g : Fin n → Fin k → ℝ) (e : Fin n ≃ V) :
    aggGradMatrix g e = Matrix.of fun i u ↦ g (e.symm u) i := by
  ext i u; rw [← e.apply_symm_apply u, aggGradMatrix_apply_of_injective g e.injective]; simp

/-- When `V = Fin n` and `v = id`, `aggGradMatrix g id` has columns `g t`. -/
theorem aggGradMatrix_id {k n : ℕ} (g : Fin n → Fin k → ℝ) :
    aggGradMatrix g (id : Fin n → Fin n) = Matrix.of fun i t ↦ g t i := by
  ext i t; simpa using aggGradMatrix_apply_of_injective g Function.injective_id i t

/-- Linear pairing identity `∑ t, g_tᵀ F_{:, v t} = tr(F Gᵀ)`. -/
theorem sum_dotProduct_eq_trace_mul_aggGradMatrix_transpose {k n : ℕ} {V : Type*} [Fintype V]
    (g : Fin n → Fin k → ℝ) (v : Fin n → V) (F : Matrix (Fin k) V ℝ) :
    ∑ t : Fin n, dotProduct (g t) (fun i ↦ F i (v t)) = (F * (aggGradMatrix g v)ᵀ).trace := by
  classical
  rw [Matrix.trace]
  calc ∑ t : Fin n, dotProduct (g t) (fun i ↦ F i (v t))
      = ∑ i : Fin k, ∑ t : Fin n, F i (v t) * g t i := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦
          Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = ∑ i : Fin k, ∑ u : V, ∑ t ∈ Finset.univ.filter (fun t ↦ v t = u), F i (v t) * g t i :=
        Finset.sum_congr rfl fun i _ ↦
          (Finset.sum_fiberwise Finset.univ v (fun t ↦ F i (v t) * g t i)).symm
    _ = ∑ i : Fin k, (F * (aggGradMatrix g v)ᵀ) i i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [aggGradMatrix_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]

private lemma neg_sqrt_le_sum_dotProduct {k n : ℕ} {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hM : M.PosDef) (g : Fin n → Fin k → ℝ) (v : Fin n → V) {F : Matrix (Fin k) V ℝ}
    (hF : IsRelaxedLabeling M F) :
    -Real.sqrt (quadSmoothness M (aggGradMatrix g v)) ≤
      ∑ t : Fin n, dotProduct (g t) (fun i ↦ F i (v t)) := by
  classical
  rw [isRelaxedLabeling_def, ← trace_mul_mul_transpose_eq_quadSmoothness] at hF
  rw [sum_dotProduct_eq_trace_mul_aggGradMatrix_transpose,
    ← trace_mul_mul_transpose_eq_quadSmoothness]
  exact trace_opt_min_le hM (aggGradMatrix g v) F hF

/-- **Lemma C.3** (`appendix.tex:838`):
`-inf_{F ∈ F̄} ∑_t g_tᵀ F_{:, v t} = √(quadSmoothness)`. -/
theorem neg_sInf_isRelaxedLabeling_eq_sqrt_quadSmoothness {k n : ℕ} {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.PosDef) (g : Fin n → Fin k → ℝ) (v : Fin n → V) :
    -sInf ((fun F : Matrix (Fin k) V ℝ ↦
        ∑ t : Fin n, dotProduct (g t) (fun i ↦ F i (v t))) '' {F | IsRelaxedLabeling M F}) =
      Real.sqrt (quadSmoothness M (aggGradMatrix g v)) := by
  classical
  set Y := aggGradMatrix g v
  set obj := fun F : Matrix (Fin k) V ℝ ↦ ∑ t : Fin n, dotProduct (g t) (fun i ↦ F i (v t))
  have hFstar_rel : IsRelaxedLabeling M (traceOptMinimizer M Y) := by
    rw [isRelaxedLabeling_def, ← trace_mul_mul_transpose_eq_quadSmoothness]
    exact trace_traceOptMinimizer_le_one hM Y
  have hFstar_val : obj (traceOptMinimizer M Y) = -Real.sqrt (quadSmoothness M Y) := by
    rw [show obj (traceOptMinimizer M Y) = (traceOptMinimizer M Y * Yᵀ).trace from
        sum_dotProduct_eq_trace_mul_aggGradMatrix_transpose g v _,
      trace_traceOptMinimizer_mul_transpose hM Y, trace_mul_mul_transpose_eq_quadSmoothness]
  have hlb : ∀ y ∈ obj '' {F | IsRelaxedLabeling M F}, -Real.sqrt (quadSmoothness M Y) ≤ y := by
    rintro _ ⟨F, hF, rfl⟩; exact neg_sqrt_le_sum_dotProduct hM g v hF
  have hinf_eq : sInf (obj '' {F | IsRelaxedLabeling M F}) = -Real.sqrt (quadSmoothness M Y) :=
    le_antisymm (hFstar_val ▸ csInf_le ⟨_, hlb⟩ ⟨traceOptMinimizer M Y, hFstar_rel, rfl⟩)
      (le_csInf ⟨_, ⟨traceOptMinimizer M Y, hFstar_rel, rfl⟩⟩ hlb)
  rw [hinf_eq, neg_neg]

/-- **Lemma C.3** (`appendix.tex:842`): `-inf_{F ∈ ℱ} ∑_t g_tᵀ F_{:, v t} ≤ √(quadSmoothness)`. -/
theorem neg_sInf_isSmoothLabeling_le_sqrt_quadSmoothness {k n : ℕ} {V : Type*} [Fintype V]
    [Nonempty V] {Kinv : Matrix V V ℝ} (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (g : Fin n → Fin k → ℝ) (v : Fin n → V)
    (hFne : {F : Matrix (Fin k) V ℝ | IsSmoothLabeling Kinv lam F}.Nonempty) :
    -sInf ((fun F : Matrix (Fin k) V ℝ ↦
        ∑ t : Fin n, dotProduct (g t) (fun i ↦ F i (v t))) ''
        {F | IsSmoothLabeling Kinv lam F}) ≤
      Real.sqrt (quadSmoothness (regularizedKernel Kinv lam) (aggGradMatrix g v)) := by
  classical
  have hM := regularizedKernel_posDef hK hlam
  rw [← neg_sInf_isRelaxedLabeling_eq_sqrt_quadSmoothness hM g v]
  refine neg_le_neg (csInf_le_csInf
    ⟨-Real.sqrt (quadSmoothness (regularizedKernel Kinv lam) (aggGradMatrix g v)), ?_⟩
    (hFne.image _) ?_)
  · rintro _ ⟨F, hF, rfl⟩; exact neg_sqrt_le_sum_dotProduct hM g v hF
  · rintro _ ⟨F, hF, rfl⟩; exact ⟨F, hF.isRelaxedLabeling hK hlam, rfl⟩

/-- Combined online regret bound from Lemmas C.5 and C.3 (`appendix.tex:835-877`). -/
theorem scaledOnlineRegret_le_sum_subgrad_add_sqrt_quadSmoothness {k n : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] [NeZero k] (hk : 2 ≤ k) {Kinv : Matrix V V ℝ}
    (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (ψ : Fin n → Fin k → ℝ)
    (v : Fin n → V) (y : Fin n → Fin k)
    (hFne : {F : Matrix (Fin k) V ℝ | IsSmoothLabeling Kinv lam F}.Nonempty) :
    scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam v
        (fun t ↦ simplexProjPMF (ψ t)) y ≤
      (∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t)) +
        Real.sqrt (quadSmoothness (regularizedKernel Kinv lam)
          (aggGradMatrix (fun t ↦ surrogateSubgrad (ψ t) (y t)) v)) := by
  refine scaledOnlineRegret_le_of_forall_isSmoothLabeling hk Kinv lam ψ v y hFne fun F hF ↦ ?_
  have h1 := neg_sqrt_le_sum_dotProduct (regularizedKernel_posDef hK hlam)
    (fun t ↦ surrogateSubgrad (ψ t) (y t)) v (hF.isRelaxedLabeling hK hlam)
  have h2 : ∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t))
      (ψ t - fun i ↦ F i (v t)) =
      (∑ t, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t)) -
        ∑ t, dotProduct (surrogateSubgrad (ψ t) (y t)) (fun i ↦ F i (v t)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ dotProduct_sub _ _ _
  linarith

/-- Specialization of the combined regret bound when `∑ t, ∇_tᵀ ψ_t ≤ 0`. -/
theorem scaledOnlineRegret_le_sqrt_quadSmoothness_of_nonpos {k n : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] [NeZero k] (hk : 2 ≤ k) {Kinv : Matrix V V ℝ}
    (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (ψ : Fin n → Fin k → ℝ)
    (v : Fin n → V) (y : Fin n → Fin k)
    (hFne : {F : Matrix (Fin k) V ℝ | IsSmoothLabeling Kinv lam F}.Nonempty)
    (hψ : ∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t) ≤ 0) :
    scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam v
        (fun t ↦ simplexProjPMF (ψ t)) y ≤
      Real.sqrt (quadSmoothness (regularizedKernel Kinv lam)
        (aggGradMatrix (fun t ↦ surrogateSubgrad (ψ t) (y t)) v)) := by
  linarith [scaledOnlineRegret_le_sum_subgrad_add_sqrt_quadSmoothness hk hK hlam ψ v y hFne]

/-- Bijective node-ordering specialization (`e : Fin n ≃ V`). -/
theorem scaledOnlineRegret_le_sum_subgrad_add_sqrt_quadSmoothness_equiv {k n : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] [NeZero k] (hk : 2 ≤ k) {Kinv : Matrix V V ℝ}
    (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (ψ : Fin n → Fin k → ℝ)
    (e : Fin n ≃ V) (y : Fin n → Fin k)
    (hFne : {F : Matrix (Fin k) V ℝ | IsSmoothLabeling Kinv lam F}.Nonempty) :
    scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam e
        (fun t ↦ simplexProjPMF (ψ t)) y ≤
      (∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t)) +
        Real.sqrt (quadSmoothness (regularizedKernel Kinv lam)
          (Matrix.of fun i u ↦ surrogateSubgrad (ψ (e.symm u)) (y (e.symm u)) i)) := by
  have h := scaledOnlineRegret_le_sum_subgrad_add_sqrt_quadSmoothness hk hK hlam ψ e y hFne
  rwa [aggGradMatrix_of_equiv] at h

/-- Identity node-ordering specialization (`V = Fin n`, `v = id`). -/
theorem scaledOnlineRegret_le_sum_subgrad_add_sqrt_quadSmoothness_id {k n : ℕ} [NeZero n]
    [NeZero k] (hk : 2 ≤ k) {Kinv : Matrix (Fin n) (Fin n) ℝ} (hK : Kinv.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (ψ : Fin n → Fin k → ℝ) (y : Fin n → Fin k)
    (hFne : {F : Matrix (Fin k) (Fin n) ℝ | IsSmoothLabeling Kinv lam F}.Nonempty) :
    scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam id
        (fun t ↦ simplexProjPMF (ψ t)) y ≤
      (∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t)) +
        Real.sqrt (quadSmoothness (regularizedKernel Kinv lam)
          (Matrix.of fun i t ↦ surrogateSubgrad (ψ t) (y t) i)) := by
  have h := scaledOnlineRegret_le_sum_subgrad_add_sqrt_quadSmoothness hk hK hlam ψ id y hFne
  rwa [aggGradMatrix_id] at h

end Papers.arxiv_2305_16257
