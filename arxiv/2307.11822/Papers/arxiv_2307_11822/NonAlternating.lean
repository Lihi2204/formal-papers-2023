module

/- Source paper attribution (adapted work):
   Adapted from: Projesh Nath Choudhury and Shivangi Yadav, "Sign regular matrices and variation
   diminution: Single-vector tests and characterizations, following Schoenberg, Gantmacher-Krein,
   and Motzkin", arXiv:2307.11822, https://arxiv.org/abs/2307.11822,
   https://doi.org/10.1090/proc/17026. Copyright (c) 2023-2024 Projesh Nath Choudhury and
   Shivangi Yadav, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.SignRegularity.Order
public import PaperLib.Analysis.SignRegularity.SignVariations

/-!
# Variation Diminution on Non-Alternating Orthants and Singular `SSR_{n - 1}` Obstructions

Sharpness of the alternating bi-orthant test set in single-vector characterizations of strict sign
regularity: every square `n × n` real matrix that is strictly sign-regular of order `n - 1` with
pattern `ε` already satisfies the strong variation-diminishing inequality
`S⁺(A x₀) ≤ S⁻(x₀)` and the `ε_r ε_{r + 1}` endpoint-sign matching condition (with `ε₀ := 1`) on
every nowhere-zero vector `x₀` having at least two consecutive coordinates of the same sign.
Combined with the existence of singular rank-`(n - 1)` matrices in `SSR_{n - 1}(ε)` for every
`n ≥ 1` and sign pattern `ε`, this shows that no test set drawn exclusively from non-alternating
open bi-orthants can characterize full strict sign regularity.

## Main declarations

* `Matrix.weakSignChanges_le_sub_two_of_exists_succ_mul_pos`: any vector having two consecutive
  entries of the same strict sign has length at least `2` and at most `n - 2` weak sign changes.
* `Matrix.strongSignChanges_mulVec_le_of_ssrPred_nonAlternating`: every `n × n` real matrix in
  `SSR_{n - 1}(ε)` satisfies `S⁺(A x₀) ≤ S⁻(x₀)` and the `ε_r ε_{r + 1}` endpoint-sign law on
  every nowhere-zero non-alternating vector `x₀`.
* `Matrix.strongSignChanges_mulVec_endpoint_sign_of_ssrPred_nonAlternating`: companion endpoint-sign
  form stating `S⁻(x₀) ≤ n - 2` and expressing the extremal `S⁺`-completion signs directly in terms
  of the first and last coordinates of `x₀`.
* `Matrix.exists_singular_ssrPred_satisfying_nonAlternating_vd`: for every `n ≥ 1` and sign
  pattern `ε`, there exists a singular rank-`(n - 1)` matrix in `SSR_{n - 1}(ε)` that fails to be
  strictly sign-regular yet satisfies variation diminution and endpoint-sign matching on all
  nowhere-zero non-alternating vectors.
* `Matrix.nonAlternating_vd_witness_finThree`: concrete `Fin 3` witness instantiating the
  non-alternating theorem on a singular `SSR_2` matrix and `x₀ = ![1, 1, -1]` (attaining equality
  `S⁺(A x₀) = S⁻(x₀) = 1` with a zero leading coordinate), contrasted with the alternating kernel
  vector `![1, -2, 1]`.

## Source correspondence

* `SSR-VD-v7.tex` (`arXiv:2307.11822`):
  - `\label{SSR_test_vector_not_biorthant}` ->
    `Matrix.weakSignChanges_le_sub_two_of_exists_succ_mul_pos`,
    `Matrix.strongSignChanges_mulVec_le_of_ssrPred_nonAlternating`,
    `Matrix.strongSignChanges_mulVec_endpoint_sign_of_ssrPred_nonAlternating`
  - Singular `SSR_{n - 1}(ε)` construction following `\label{SSR_test_vector_not_biorthant}` ->
    `Papers.arxiv_2307_11822.exists_singular_ssrPred_satisfying_nonAlternating_vd`
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2307_11822

open Matrix

/-! ### 1. Non-alternating weak sign-variation bound -/

section NonAlternatingBound

/-- A vector having two consecutive coordinates of the same strict sign has length at least `2`
and at most `n - 2` weak sign variations. -/
theorem weakSignChanges_le_sub_two_of_exists_succ_mul_pos {n : ℕ} {R : Type*}
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {x₀ : Fin n → R}
    (hx₀_same : ∃ i : Fin (n - 1),
      0 < x₀ ⟨i.1, by omega⟩ * x₀ ⟨i.1 + 1, by omega⟩) :
    weakSignChanges x₀ ≤ n - 2 ∧ 2 ≤ n := by
  obtain ⟨i, hi⟩ := hx₀_same
  have hi2 : i.1 < n - 1 := i.2
  have hn : 2 ≤ n := by omega
  refine ⟨?_, hn⟩
  set a : R := x₀ ⟨i.1, by omega⟩
  set b : R := x₀ ⟨i.1 + 1, by omega⟩
  have ha : a ≠ 0 := fun h ↦ by rw [h, zero_mul] at hi; exact lt_irrefl 0 hi
  have hb : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at hi; exact lt_irrefl 0 hi
  have hsame : SignType.sign a * SignType.sign b = 1 := by rw [← sign_mul, sign_pos hi]
  let l := List.ofFn x₀
  let l₁ := l.take (i.1 + 1)
  let l₂ := l.drop (i.1 + 1)
  have hsplit : List.signVariations l =
      List.signVariations l₁ +
        (if List.lastSign l₁ * List.firstSign l₂ = -1 then 1 else 0) +
        List.signVariations l₂ := by
    conv_lhs => rw [← List.take_append_drop (i.1 + 1) l]
    exact List.signVariations_append l₁ l₂
  have hlast₁ : List.lastSign l₁ = SignType.sign a := by
    have htake : l₁ = l.take i.1 ++ [a] := by
      dsimp only [l₁]
      rw [List.take_succ_eq_append_getElem (by simp [l]; omega)]
      simp [l, a]
    rw [htake, List.lastSign_append, List.lastSign_singleton,
      ite_eq_right (sign_ne_zero.mpr ha)]
  have hfirst₂ : List.firstSign l₂ = SignType.sign b := by
    have hdrop : l₂ = b :: l.drop (i.1 + 2) := by
      dsimp only [l₂]
      rw [List.drop_eq_getElem_cons (by simp [l]; omega)]
      simp [l, b]
    rw [hdrop, List.firstSign_cons_of_ne_zero _ hb]
  have hno_jump : List.lastSign l₁ * List.firstSign l₂ ≠ -1 := by
    rw [hlast₁, hfirst₂, hsame]; decide
  have hl₁_ofFn : l₁ = List.ofFn (fun j : Fin (i.1 + 1) ↦ x₀ ⟨j.1, by omega⟩) :=
    List.ext_getElem (by simp [l₁, l]; omega) fun _ _ _ ↦ by
      simp only [l₁, l, List.getElem_take, List.getElem_ofFn]
  have hl₂_ofFn : l₂ = List.ofFn (fun j : Fin (n - (i.1 + 1)) ↦ x₀ ⟨i.1 + 1 + j.1, by omega⟩) :=
    List.ext_getElem (by simp [l₂, l]) fun _ _ _ ↦ by
      simp only [l₂, l, List.getElem_drop, List.getElem_ofFn]
  have hv₁ : List.signVariations l₁ ≤ i.1 := by
    rw [hl₁_ofFn, ← weakSignChanges_def]
    simpa using weakSignChanges_le_sub_one (fun j : Fin (i.1 + 1) ↦ x₀ ⟨j.1, by omega⟩)
  have hv₂ : List.signVariations l₂ ≤ n - (i.1 + 1) - 1 := by
    rw [hl₂_ofFn, ← weakSignChanges_def]
    exact weakSignChanges_le_sub_one (fun j : Fin (n - (i.1 + 1)) ↦ x₀ ⟨i.1 + 1 + j.1, by omega⟩)
  rw [weakSignChanges_def]
  change List.signVariations l ≤ n - 2
  rw [hsplit, ite_eq_right hno_jump]
  omega

end NonAlternatingBound

/-! ### 2. Private block-partition and determinantal engine -/

section BlockPartitionEngine

private lemma unitsInt_sq_real (u : ℤˣ) : (u : ℝ) * (u : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma unitsInt_eq_one_of_pos_real {u : ℤˣ} (hu : 0 < (u : ℝ)) : u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · norm_num at hu

private lemma strictMono_perm_eq_one {p : ℕ} {τ : Equiv.Perm (Fin p)} (hτ : StrictMono τ) :
    τ = 1 := by
  have hfun : ⇑τ = id :=
    hτ.eq_of_range_eq strictMono_id (by simp [τ.surjective.range_eq])
  exact Equiv.ext fun a ↦ congr_fun hfun a

private lemma strictMono_orderEmb_eq {m p : ℕ} {f : Fin p → Fin m} (hf : StrictMono f) :
    ⇑((Finset.univ.image f).orderEmbOfFin
      (by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin])) =
      f := by
  have hcard : (Finset.univ.image f).card = p := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  refine ((Finset.univ.image f).orderEmbOfFin hcard).strictMono.eq_of_range_eq hf ?_
  ext x; simp [Finset.range_orderEmbOfFin]

private lemma exists_unique_block_of_partition {n r : ℕ} {s : Fin (r + 2) → ℕ}
    (hs_mono : StrictMono s) (hs0 : s 0 = 0) (hslast : s (Fin.last (r + 1)) = n) (k : Fin n) :
    ∃! b : Fin (r + 1), s b.castSucc ≤ k.1 ∧ k.1 < s b.succ := by
  have huniq : ∀ b₁ b₂ : Fin (r + 1),
      (s b₁.castSucc ≤ k.1 ∧ k.1 < s b₁.succ) →
      (s b₂.castSucc ≤ k.1 ∧ k.1 < s b₂.succ) → b₁ = b₂ := by
    intro b₁ b₂ h₁ h₂
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · have hle : s b₁.succ ≤ s b₂.castSucc :=
        hs_mono.monotone (show b₁.succ ≤ b₂.castSucc by change b₁.1 + 1 ≤ b₂.1; exact hlt)
      omega
    · rfl
    · have hle : s b₂.succ ≤ s b₁.castSucc :=
        hs_mono.monotone (show b₂.succ ≤ b₁.castSucc by change b₂.1 + 1 ≤ b₁.1; exact hgt)
      omega
  let T : Finset (Fin (r + 2)) := Finset.univ.filter fun j ↦ s j ≤ k.1
  have hT : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hs0]; omega⟩⟩
  let j₀ := T.max' hT
  have hj₀_le : s j₀ ≤ k.1 := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
  have hj₀_lt : j₀.1 < r + 1 := by
    by_contra hge
    have heq : j₀ = Fin.last (r + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [heq, hslast] at hj₀_le
    exact Nat.not_le_of_lt k.2 hj₀_le
  let b₀ : Fin (r + 1) := ⟨j₀.1, hj₀_lt⟩
  have hb₀_lo : s b₀.castSucc ≤ k.1 := by
    have : b₀.castSucc = j₀ := Fin.ext rfl
    rwa [this]
  have hb₀_hi : k.1 < s b₀.succ := by
    by_contra hle
    have hmem : b₀.succ ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hle⟩
    have hmax := Finset.le_max' T b₀.succ hmem
    have hval : j₀.1 + 1 ≤ j₀.1 := hmax
    omega
  exact ⟨b₀, ⟨hb₀_lo, hb₀_hi⟩, fun b hb ↦ huniq b b₀ hb ⟨hb₀_lo, hb₀_hi⟩⟩

private lemma abs_mul_sign_eq_self {σ : ℤˣ} {b : ℕ} {a : ℝ}
    (h : 0 ≤ (σ : ℝ) * (-1 : ℝ) ^ b * a) :
    |a| * ((σ : ℝ) * (-1 : ℝ) ^ b) = a := by
  have hu : (σ : ℝ) * (-1 : ℝ) ^ b = 1 ∨ (σ : ℝ) * (-1 : ℝ) ^ b = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; norm_num [← two_mul, pow_mul]
    · right; norm_num [pow_succ, ← two_mul, pow_mul]
    · right; norm_num [← two_mul, pow_mul]
    · left; norm_num [pow_succ, ← two_mul, pow_mul]
  rcases hu with h1 | hneg
  · rw [h1] at h ⊢; rw [one_mul] at h; rw [mul_one, abs_of_nonneg h]
  · rw [hneg] at h ⊢; rw [neg_one_mul] at h
    have ha : a ≤ 0 := by linarith
    rw [abs_of_nonpos ha]; ring

private lemma det_blockWeight_submatrix {n r p : ℕ} {s : Fin (r + 2) → ℕ}
    (hs_mono : StrictMono s) (x : Fin n → ℝ)
    {rows : Fin p → Fin n} {cols : Fin p → Fin (r + 1)}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ((Matrix.of fun (k : Fin n) (b : Fin (r + 1)) ↦
        if s b.castSucc ≤ k.1 ∧ k.1 < s b.succ then |x k| else 0).submatrix rows cols).det =
      ∏ a : Fin p,
        if s (cols a).castSucc ≤ (rows a).1 ∧ (rows a).1 < s (cols a).succ then |x (rows a)|
        else 0 := by
  let W : Matrix (Fin n) (Fin (r + 1)) ℝ :=
    Matrix.of fun k b ↦ if s b.castSucc ≤ k.1 ∧ k.1 < s b.succ then |x k| else 0
  change (W.submatrix rows cols).det = _
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin p))]
  · simp [W]
  · intro τ _ hτ
    suffices hprod : ∏ a : Fin p, W (rows (τ a)) (cols a) = 0 by simp [hprod]
    by_contra hne
    have hmem : ∀ a : Fin p,
        s (cols a).castSucc ≤ (rows (τ a)).1 ∧ (rows (τ a)).1 < s (cols a).succ := by
      intro a
      have ha : W (rows (τ a)) (cols a) ≠ 0 :=
        fun h0 ↦ hne (Finset.prod_eq_zero (Finset.mem_univ a) h0)
      by_contra hcond
      exact ha (by simp [W, hcond])
    have hτ_mono : StrictMono τ := by
      intro a b hab
      have hcb : (cols a).succ ≤ (cols b).castSucc := by
        change (cols a).1 + 1 ≤ (cols b).1; exact hcols hab
      have hlt : rows (τ a) < rows (τ b) :=
        Nat.lt_of_lt_of_le (hmem a).2 ((hs_mono.monotone hcb).trans (hmem b).1)
      exact hrows.lt_iff_lt.mp hlt
    exact hτ (strictMono_perm_eq_one hτ_mono)
  · intro h1; exact (h1 (Finset.mem_univ 1)).elim

private lemma exists_ssr_blockMatrix_of_ssrPred {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsStrictlySignRegularOfOrderWith (n - 1) ε)
    {x : Fin n → ℝ} (hx : x ≠ 0) (hr : weakSignChanges x + 2 ≤ n) :
    let r := weakSignChanges x
    ∃ (σ : ℤˣ) (Y : Matrix (Fin n) (Fin (r + 1)) ℝ),
      SignType.sign (σ : ℤ) = firstNonzeroSign x ∧
        Y.IsStrictlySignRegularWith ε ∧
        Y *ᵥ (fun b : Fin (r + 1) ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1) = A *ᵥ x := by
  dsimp only
  set r := weakSignChanges x
  obtain ⟨σ, s, hσ, hs_mono, hs0, hslast, hs_sign, hs_nz⟩ := exists_signBlockPartition hx
  let W : Matrix (Fin n) (Fin (r + 1)) ℝ :=
    Matrix.of fun k b ↦ if s b.castSucc ≤ k.1 ∧ k.1 < s b.succ then |x k| else 0
  let d : Fin (r + 1) → ℝ := fun b ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1
  refine ⟨σ, A * W, hσ, ?_, ?_⟩
  · intro p hp1 rows cols hrows hcols
    have hpr : p ≤ r + 1 := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
    have hp_pred : p ≤ n - 1 := by omega
    rw [det_submatrix_mul_eq_sum_powersetCard, Finset.mul_sum]
    have hW_nn : ∀ (u : {u : Finset (Fin n) // u.card = p}),
        0 ≤ (W.submatrix (u.1.orderEmbOfFin u.2) cols).det := fun u ↦ by
      rw [det_blockWeight_submatrix hs_mono x (u.1.orderEmbOfFin u.2).strictMono hcols]
      refine Finset.prod_nonneg fun a _ ↦ ?_
      split_ifs
      · exact abs_nonneg _
      · exact le_rfl
    have hterm_nn : ∀ u : {u : Finset (Fin n) // u.card = p},
        0 ≤ (ε p : ℝ) * ((A.submatrix rows (u.1.orderEmbOfFin u.2)).det *
          (W.submatrix (u.1.orderEmbOfFin u.2) cols).det) := fun u ↦ by
      rw [← mul_assoc]
      exact mul_nonneg (hA hp1 hp_pred hrows (u.1.orderEmbOfFin u.2).strictMono).le (hW_nn u)
    choose kf hkf_lo hkf_hi hkf_nz using hs_nz
    let k : Fin p → Fin n := fun a ↦ kf (cols a)
    have hk_mono : StrictMono k := fun a b hab ↦ by
      have hcb : (cols a).succ ≤ (cols b).castSucc := by
        change (cols a).1 + 1 ≤ (cols b).1; exact hcols hab
      exact Nat.lt_of_lt_of_le (hkf_hi (cols a)) ((hs_mono.monotone hcb).trans (hkf_lo (cols b)))
    let u₀ : {u : Finset (Fin n) // u.card = p} :=
      ⟨Finset.univ.image k, by
        rw [Finset.card_image_of_injective _ hk_mono.injective, Finset.card_univ, Fintype.card_fin]⟩
    have hu₀_eq : ⇑(u₀.1.orderEmbOfFin u₀.2) = k := strictMono_orderEmb_eq hk_mono
    have hW_pos : 0 < (W.submatrix (u₀.1.orderEmbOfFin u₀.2) cols).det := by
      rw [hu₀_eq, det_blockWeight_submatrix hs_mono x hk_mono hcols]
      refine Finset.prod_pos fun a _ ↦ ?_
      rw [ite_eq_left ⟨hkf_lo (cols a), hkf_hi (cols a)⟩]
      exact abs_pos.mpr (hkf_nz (cols a))
    have hpos : 0 < (ε p : ℝ) * ((A.submatrix rows (u₀.1.orderEmbOfFin u₀.2)).det *
        (W.submatrix (u₀.1.orderEmbOfFin u₀.2) cols).det) := by
      rw [← mul_assoc]
      exact mul_pos (hA hp1 hp_pred hrows (u₀.1.orderEmbOfFin u₀.2).strictMono) hW_pos
    exact Finset.sum_pos' (fun u _ ↦ hterm_nn u) ⟨u₀, Finset.mem_univ _, hpos⟩
  · rw [← Matrix.mulVec_mulVec]
    congr 1
    ext k
    obtain ⟨b₀, hb₀, hb₀_uniq⟩ := exists_unique_block_of_partition hs_mono hs0 hslast k
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single b₀]
    · simp only [W, Matrix.of_apply, ite_eq_left hb₀]
      exact abs_mul_sign_eq_self (hs_sign b₀ k hb₀.1 hb₀.2)
    · intro b _ hbb₀
      have hnot : ¬ (s b.castSucc ≤ k.1 ∧ k.1 < s b.succ) := fun h ↦ hbb₀ (hb₀_uniq b h)
      simp [W, hnot]
    · intro h; exact (h (Finset.mem_univ b₀)).elim

private lemma mulVec_submatrix_alt_ne_zero {n r : ℕ} {ε : ℕ → ℤˣ}
    {Y : Matrix (Fin n) (Fin (r + 1)) ℝ} (hY : Y.IsStrictlySignRegularWith ε)
    (σ : ℤˣ) {f : Fin (r + 1) → Fin n} (hf : StrictMono f) :
    (Y *ᵥ (fun b : Fin (r + 1) ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1)) ∘ f ≠ 0 := by
  let d : Fin (r + 1) → ℝ := fun b ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1
  let Y₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Y.submatrix f id
  have hmul : Y₀ *ᵥ d = (Y *ᵥ d) ∘ f := by
    ext a; simp [Y₀, mulVec, dotProduct]
  intro h0
  rw [← hmul] at h0
  have hdet_smul : Y₀.det • d = 0 := by
    calc Y₀.det • d
        = (Y₀.det • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) *ᵥ d := by
          rw [smul_mulVec, one_mulVec]
      _ = (Y₀.adjugate * Y₀) *ᵥ d := by rw [Matrix.adjugate_mul]
      _ = Y₀.adjugate *ᵥ (Y₀ *ᵥ d) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have h0_entry := congr_fun hdet_smul 0
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, d, Fin.val_zero, pow_zero, mul_one]
    at h0_entry
  have hdet0 : Y₀.det = 0 := by
    calc Y₀.det = Y₀.det * ((σ : ℝ) * (σ : ℝ)) := by rw [unitsInt_sq_real, mul_one]
      _ = (Y₀.det * (σ : ℝ)) * (σ : ℝ) := by ring
      _ = 0 := by rw [h0_entry, zero_mul]
  exact (hY.submatrix hf strictMono_id).det_ne_zero (Nat.succ_pos r) hdet0

private lemma strongSignChanges_le_of_ssr_blockMatrix {n r : ℕ} {ε : ℕ → ℤˣ}
    {Y : Matrix (Fin n) (Fin (r + 1)) ℝ} (hY : Y.IsStrictlySignRegularWith ε)
    (σ : ℤˣ) (hrn : r + 2 ≤ n) :
    strongSignChanges (Y *ᵥ (fun b : Fin (r + 1) ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1)) ≤ r := by
  let d : Fin (r + 1) → ℝ := fun b ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1
  let w : Fin n → ℝ := Y *ᵥ d
  change strongSignChanges w ≤ r
  have hw_ne : w ≠ 0 := by
    have hsub := mulVec_submatrix_alt_ne_zero hY σ
      (f := Fin.castLE (by omega : r + 1 ≤ n)) (Fin.strictMono_castLE (by omega))
    intro h0; exact hsub (by ext a; simp [w, d, h0])
  by_contra hgt
  have hge : r + 1 ≤ strongSignChanges w := Nat.lt_of_not_ge hgt
  obtain ⟨idx, θ, hidx, hsign⟩ :=
    (le_strongSignChanges_iff_exists_strictMono hw_ne (r + 1)).mp hge
  let M : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
    Matrix.of fun j ↦ Fin.cons (w (idx j)) (fun b ↦ Y (idx j) b)
  let v : Fin (r + 2) → ℝ := Fin.cons (-1) d
  have hMv : M *ᵥ v = 0 := by
    ext j
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [Pi.zero_apply, M, v, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    change w (idx j) * (-1) + (Y *ᵥ d) (idx j) = 0
    change w (idx j) * (-1) + w (idx j) = 0
    ring
  have hMdet : M.det = 0 := by
    have hsmul : M.det • v = 0 := by
      calc M.det • v
          = (M.det • (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ)) *ᵥ v := by
            rw [smul_mulVec, one_mulVec]
        _ = (M.adjugate * M) *ᵥ v := by rw [Matrix.adjugate_mul]
        _ = M.adjugate *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hMv, Matrix.mulVec_zero]
    have h0 := congr_fun hsmul 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, Fin.cons_zero] at h0
    linarith
  have hsub_eq : ∀ j : Fin (r + 2),
      M.submatrix j.succAbove Fin.succ = Y.submatrix (idx ∘ j.succAbove) id := by
    intro j; ext a b; simp [M]
  have hexp : ∑ j : Fin (r + 2),
      (-1 : ℝ) ^ j.1 * w (idx j) * (Y.submatrix (idx ∘ j.succAbove) id).det = 0 := by
    have hdet := Matrix.det_succ_column_zero M
    rw [hMdet] at hdet
    simpa [M, hsub_eq] using hdet.symm
  have hsum_zero : ∑ j : Fin (r + 2),
      ((θ : ℝ) * (-1 : ℝ) ^ j.1 * w (idx j)) *
        ((ε (r + 1) : ℝ) * (Y.submatrix (idx ∘ j.succAbove) id).det) = 0 := by
    have hmul := congrArg (((θ : ℝ) * (ε (r + 1) : ℝ)) * ·) hexp
    rw [mul_zero, Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hmul
    ring
  have hnn : ∀ j : Fin (r + 2),
      0 ≤ ((θ : ℝ) * (-1 : ℝ) ^ j.1 * w (idx j)) *
        ((ε (r + 1) : ℝ) * (Y.submatrix (idx ∘ j.succAbove) id).det) := fun j ↦
    mul_nonneg (hsign j)
      (hY (Nat.succ_pos r) (hidx.comp j.strictMono_succAbove) strictMono_id).le
  have hnz : ∃ j₀ : Fin (r + 2), w (idx j₀) ≠ 0 := by
    have hsub := mulVec_submatrix_alt_ne_zero hY σ (f := idx ∘ Fin.castSucc)
      (hidx.comp Fin.strictMono_castSucc)
    by_contra hall; push Not at hall
    exact hsub (funext fun a ↦ hall a.castSucc)
  obtain ⟨j₀, hj₀⟩ := hnz
  have hj₀_ne : (θ : ℝ) * (-1 : ℝ) ^ j₀.1 * w (idx j₀) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (by exact_mod_cast θ.ne_zero) (pow_ne_zero _ (by norm_num))) hj₀
  have hpos : 0 < ((θ : ℝ) * (-1 : ℝ) ^ j₀.1 * w (idx j₀)) *
      ((ε (r + 1) : ℝ) * (Y.submatrix (idx ∘ j₀.succAbove) id).det) :=
    mul_pos (lt_of_le_of_ne (hsign j₀) hj₀_ne.symm)
      (hY (Nat.succ_pos r) (hidx.comp j₀.strictMono_succAbove) strictMono_id)
  have hsum_pos := Finset.sum_pos' (fun j _ ↦ hnn j) ⟨j₀, Finset.mem_univ _, hpos⟩
  linarith

private lemma firstStrongSign_eq_of_ssr_blockMatrix {n r : ℕ} {ε : ℕ → ℤˣ}
    {Y : Matrix (Fin n) (Fin (r + 1)) ℝ} (hY : Y.IsStrictlySignRegularWith ε)
    (σ : ℤˣ) (hrn : r + 2 ≤ n)
    (heq : strongSignChanges (Y *ᵥ (fun b : Fin (r + 1) ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1)) = r) :
    firstStrongSign (Y *ᵥ (fun b : Fin (r + 1) ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1)) =
      SignType.sign (((if r = 0 then (1 : ℤˣ) else ε r) * ε (r + 1) : ℤˣ) : ℤ) *
        SignType.sign (σ : ℤ) := by
  let d : Fin (r + 1) → ℝ := fun b ↦ (σ : ℝ) * (-1 : ℝ) ^ b.1
  let w : Fin n → ℝ := Y *ᵥ d
  change strongSignChanges w = r at heq
  change firstStrongSign w = _
  have hw_ne : w ≠ 0 := by
    have hsub := mulVec_submatrix_alt_ne_zero hY σ
      (f := Fin.castLE (by omega : r + 1 ≤ n)) (Fin.strictMono_castLE (by omega))
    intro h0; exact hsub (by ext a; simp [w, d, h0])
  obtain ⟨idx, θ, hidx, hsign⟩ :=
    (le_strongSignChanges_iff_exists_strictMono hw_ne r).mp heq.ge
  have hθ : SignType.sign (θ : ℤ) = firstStrongSign w :=
    sign_eq_firstStrongSign_of_strongSignChanges_eq hw_ne heq hidx hsign
  let Y₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Y.submatrix idx id
  have hY₀d : Y₀ *ᵥ d = w ∘ idx := by ext a; simp [Y₀, w, mulVec, dotProduct]
  have hY₀adj : Y₀.det • d = Y₀.adjugate *ᵥ (w ∘ idx) := by
    calc Y₀.det • d
        = (Y₀.det • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)) *ᵥ d := by
          rw [smul_mulVec, one_mulVec]
      _ = (Y₀.adjugate * Y₀) *ᵥ d := by rw [Matrix.adjugate_mul]
      _ = Y₀.adjugate *ᵥ (Y₀ *ᵥ d) := by rw [Matrix.mulVec_mulVec]
      _ = Y₀.adjugate *ᵥ (w ∘ idx) := by rw [hY₀d]
  have hcramer := congr_fun hY₀adj 0
  simp only [Pi.smul_apply, smul_eq_mul, d, Fin.val_zero, pow_zero, mul_one, mulVec, dotProduct,
    Function.comp_apply] at hcramer
  let εr : ℤˣ := if r = 0 then 1 else ε r
  have hminor_pos : ∀ j : Fin (r + 1),
      0 < (εr : ℝ) * (Y₀.submatrix j.succAbove (0 : Fin (r + 1)).succAbove).det := by
    intro j
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp [εr, Matrix.det_isEmpty]
    · have hne0 : r ≠ 0 := hrpos.ne'
      have hsub : Y₀.submatrix j.succAbove (0 : Fin (r + 1)).succAbove =
          Y.submatrix (idx ∘ j.succAbove) (0 : Fin (r + 1)).succAbove := by
        ext a b; simp [Y₀]
      rw [hsub]
      simpa [εr, hne0] using
        hY hrpos (hidx.comp j.strictMono_succAbove) (0 : Fin (r + 1)).strictMono_succAbove
  have hsum_eq : (θ : ℝ) * (εr : ℝ) * (Y₀.det * (σ : ℝ)) =
      ∑ j : Fin (r + 1),
        ((θ : ℝ) * (-1 : ℝ) ^ j.1 * w (idx j)) *
          ((εr : ℝ) * (Y₀.submatrix j.succAbove (0 : Fin (r + 1)).succAbove).det) := by
    rw [hcramer, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, add_zero]
    ring
  have hnz : ∃ j₀ : Fin (r + 1), w (idx j₀) ≠ 0 := by
    have hsub := mulVec_submatrix_alt_ne_zero hY σ hidx
    by_contra hall; push Not at hall
    exact hsub (funext hall)
  obtain ⟨j₀, hj₀⟩ := hnz
  have hj₀_ne : (θ : ℝ) * (-1 : ℝ) ^ j₀.1 * w (idx j₀) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (by exact_mod_cast θ.ne_zero) (pow_ne_zero _ (by norm_num))) hj₀
  have hsum_pos : 0 < (θ : ℝ) * (εr : ℝ) * (Y₀.det * (σ : ℝ)) := by
    rw [hsum_eq]
    exact Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (hsign j) (hminor_pos j).le)
      ⟨j₀, Finset.mem_univ _,
        mul_pos (lt_of_le_of_ne (hsign j₀) hj₀_ne.symm) (hminor_pos j₀)⟩
  have hfactor : (θ : ℝ) * (εr : ℝ) * (Y₀.det * (σ : ℝ)) =
      (((θ * σ * εr * ε (r + 1) : ℤˣ) : ℤ) : ℝ) * ((ε (r + 1) : ℝ) * Y₀.det) := by
    have hsq := unitsInt_sq_real (ε (r + 1))
    simp only [Units.val_mul, Int.cast_mul]
    calc (θ : ℝ) * (εr : ℝ) * (Y₀.det * (σ : ℝ))
        = (θ : ℝ) * (σ : ℝ) * (εr : ℝ) * ((ε (r + 1) : ℝ) * (ε (r + 1) : ℝ)) * Y₀.det := by
          rw [hsq]; ring
      _ = (θ : ℝ) * (σ : ℝ) * (εr : ℝ) * (ε (r + 1) : ℝ) * ((ε (r + 1) : ℝ) * Y₀.det) := by
          ring
  have hY₀_pos : 0 < (ε (r + 1) : ℝ) * Y₀.det := hY (Nat.succ_pos r) hidx strictMono_id
  rw [hfactor] at hsum_pos
  have hu_pos : 0 < (((θ * σ * εr * ε (r + 1) : ℤˣ) : ℤ) : ℝ) :=
    pos_of_mul_pos_left hsum_pos hY₀_pos.le
  have hu_eq : θ * σ * εr * ε (r + 1) = 1 := unitsInt_eq_one_of_pos_real hu_pos
  have hθ_eq : θ = (εr * ε (r + 1)) * σ := by
    rcases Int.units_eq_one_or θ with rfl | rfl <;>
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or εr with h2 | h2 <;>
      rcases Int.units_eq_one_or (ε (r + 1)) with h1 | h1 <;>
      simp [h1, h2] at hu_eq ⊢
  rw [← hθ, hθ_eq, Units.val_mul, sign_mul]

private lemma firstNonzeroSign_eq_sign_zero_of_ne_zero {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (h0 : x ⟨0, hn⟩ ≠ 0) :
    firstNonzeroSign x = SignType.sign (x ⟨0, hn⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [firstNonzeroSign_def, List.ofFn_succ,
    List.firstSign_cons_of_ne_zero _ (show x 0 ≠ 0 from h0)]
  rfl

private lemma lastNonzeroSign_eq_sign_last_of_ne_zero {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hlast : x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≠ 0) :
    lastNonzeroSign x = SignType.sign (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  rw [← firstNonzeroSign_rev]
  simpa [Fin.rev] using firstNonzeroSign_eq_sign_zero_of_ne_zero hn
    (show (x ∘ Fin.rev) ⟨0, hn⟩ ≠ 0 by simpa [Fin.rev] using hlast)

end BlockPartitionEngine

/-! ### 3. Variation diminution on non-alternating vectors and singular `SSR_{n - 1}` obstruction -/

section MainTheorems

/-- Every `n × n` real matrix `A` that is strictly sign-regular of order `n - 1` with pattern `ε`
satisfies the variation-diminishing inequality `S⁺(A x₀) ≤ S⁻(x₀)` on every vector `x₀` with no
zero entries and at least two successive coordinates of the same sign; moreover, whenever
`A x₀ ≠ 0` and `S⁺(A x₀) = S⁻(x₀) = r`, both extremal `S⁺`-completion signs of `A x₀` equal
`ε_r ε_{r + 1}` (with `ε₀ := 1`) times the corresponding nonzero endpoint signs of `x₀`. -/
theorem strongSignChanges_mulVec_le_of_ssrPred_nonAlternating {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsStrictlySignRegularOfOrderWith (n - 1) ε)
    {x₀ : Fin n → ℝ} (hx₀_ne : ∀ i : Fin n, x₀ i ≠ 0)
    (hx₀_same : ∃ i : Fin (n - 1),
      0 < x₀ ⟨i.1, by omega⟩ * x₀ ⟨i.1 + 1, by omega⟩) :
    strongSignChanges (A *ᵥ x₀) ≤ weakSignChanges x₀ ∧
      (A *ᵥ x₀ ≠ 0 → strongSignChanges (A *ᵥ x₀) = weakSignChanges x₀ →
        let r := weakSignChanges x₀
        let sgn : SignType :=
          SignType.sign (((if r = 0 then (1 : ℤˣ) else ε r) * ε (r + 1) : ℤˣ) : ℤ)
        firstStrongSign (A *ᵥ x₀) = sgn * firstNonzeroSign x₀ ∧
          lastStrongSign (A *ᵥ x₀) = sgn * lastNonzeroSign x₀) := by
  obtain ⟨hr_le, hn2⟩ := weakSignChanges_le_sub_two_of_exists_succ_mul_pos hx₀_same
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ hx₀_ne ⟨0, by omega⟩ (congr_fun h0 _)
  have hrn : weakSignChanges x₀ + 2 ≤ n := by omega
  obtain ⟨σ, Y, hσ, hY, hYd⟩ := exists_ssr_blockMatrix_of_ssrPred hA hx₀ hrn
  have hle : strongSignChanges (A *ᵥ x₀) ≤ weakSignChanges x₀ := by
    rw [← hYd]; exact strongSignChanges_le_of_ssr_blockMatrix hY σ hrn
  refine ⟨hle, fun _ heq ↦ ?_⟩
  have hf : firstStrongSign (A *ᵥ x₀) =
      SignType.sign
        (((if weakSignChanges x₀ = 0 then (1 : ℤˣ) else ε (weakSignChanges x₀)) *
          ε (weakSignChanges x₀ + 1) : ℤˣ) : ℤ) * firstNonzeroSign x₀ := by
    rw [← hσ, ← hYd]
    exact firstStrongSign_eq_of_ssr_blockMatrix hY σ hrn (hYd.symm ▸ heq)
  refine ⟨hf, ?_⟩
  rw [lastStrongSign_eq_pow_mul_firstStrongSign, lastNonzeroSign_eq_pow_mul_firstNonzeroSign,
    heq, hf, mul_left_comm]

/-- Companion endpoint-sign form of `strongSignChanges_mulVec_le_of_ssrPred_nonAlternating`: under
the same hypotheses with `0 < n`, `S⁻(x₀) ≤ n - 2`, and whenever `A x₀ ≠ 0` and
`S⁺(A x₀) = S⁻(x₀) = r`, the first and last strong signs of `A x₀` equal `ε_r ε_{r + 1}` (with
`ε₀ := 1`) times `SignType.sign (x₀ 0)` and `SignType.sign (x₀ (n - 1))`, respectively. -/
theorem strongSignChanges_mulVec_endpoint_sign_of_ssrPred_nonAlternating {n : ℕ} (hn : 0 < n)
    {ε : ℕ → ℤˣ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrderWith (n - 1) ε)
    {x₀ : Fin n → ℝ} (hx₀_ne : ∀ i : Fin n, x₀ i ≠ 0)
    (hx₀_same : ∃ i : Fin (n - 1),
      0 < x₀ ⟨i.1, by omega⟩ * x₀ ⟨i.1 + 1, by omega⟩)
    (hAx : A *ᵥ x₀ ≠ 0) (heq : strongSignChanges (A *ᵥ x₀) = weakSignChanges x₀) :
    let r := weakSignChanges x₀
    let sgn : SignType :=
      SignType.sign (((if r = 0 then (1 : ℤˣ) else ε r) * ε (r + 1) : ℤˣ) : ℤ)
    r ≤ n - 2 ∧
      firstStrongSign (A *ᵥ x₀) = sgn * SignType.sign (x₀ ⟨0, hn⟩) ∧
      lastStrongSign (A *ᵥ x₀) =
        sgn * SignType.sign (x₀ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  have hr_le := (weakSignChanges_le_sub_two_of_exists_succ_mul_pos hx₀_same).1
  have ⟨hfirst, hlast⟩ :=
    (strongSignChanges_mulVec_le_of_ssrPred_nonAlternating hA hx₀_ne hx₀_same).2 hAx heq
  rw [firstNonzeroSign_eq_sign_zero_of_ne_zero hn (hx₀_ne ⟨0, hn⟩)] at hfirst
  rw [lastNonzeroSign_eq_sign_last_of_ne_zero hn
    (hx₀_ne ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)] at hlast
  exact ⟨hr_le, hfirst, hlast⟩

/-- Obstruction to characterizing strict sign regularity using non-alternating test vectors: for
every `n ≥ 1` and sign pattern `ε`, there exists a singular `n × n` real matrix `A` of rank `n - 1`
that is strictly sign-regular of order `n - 1` with pattern `ε` (hence not strictly sign-regular),
yet satisfies both the variation-diminishing inequality `S⁺(A x₀) ≤ S⁻(x₀)` and the
`ε_r ε_{r + 1}` endpoint-sign matching condition on every nowhere-zero non-alternating vector
`x₀`. -/
theorem exists_singular_ssrPred_satisfying_nonAlternating_vd {n : ℕ} (hn : 1 ≤ n)
    (ε : ℕ → ℤˣ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsStrictlySignRegularOfOrderWith (n - 1) ε ∧
        A.det = 0 ∧ A.rank = n - 1 ∧ ¬ A.IsStrictlySignRegular ∧
        ∀ x₀ : Fin n → ℝ, (∀ i : Fin n, x₀ i ≠ 0) →
          (∃ i : Fin (n - 1), 0 < x₀ ⟨i.1, by omega⟩ * x₀ ⟨i.1 + 1, by omega⟩) →
          strongSignChanges (A *ᵥ x₀) ≤ weakSignChanges x₀ ∧
            (A *ᵥ x₀ ≠ 0 → strongSignChanges (A *ᵥ x₀) = weakSignChanges x₀ →
              let r := weakSignChanges x₀
              let sgn : SignType :=
                SignType.sign (((if r = 0 then (1 : ℤˣ) else ε r) * ε (r + 1) : ℤˣ) : ℤ)
              firstStrongSign (A *ᵥ x₀) = sgn * firstNonzeroSign x₀ ∧
                lastStrongSign (A *ᵥ x₀) = sgn * lastNonzeroSign x₀) := by
  obtain ⟨A, hA, hdet, hrank⟩ := exists_isStrictlySignRegularOfOrderWith_pred_det_eq_zero hn ε
  exact ⟨A, hA, hdet, hrank, fun hSSR ↦ hSSR.det_ne_zero hn hdet,
    fun _ hx₀_ne hx₀_same ↦
      strongSignChanges_mulVec_le_of_ssrPred_nonAlternating hA hx₀_ne hx₀_same⟩

end MainTheorems

/-! ### 4. Concrete `Fin 3` witness -/

section ConcreteWitness

/-- Concrete `Fin 3` witness: the singular `3 × 3` matrix with rows `(1, 2, 3)`, `(2, 2, 2)`,
`(3, 2, 1)` is strictly sign-regular of order `2` with alternating pattern `ε k = (-1) ^ (k - 1)`
and `det = 0` (hence not strictly sign-regular). On the non-alternating vector `x₀ = ![1, 1, -1]`,
`A *ᵥ x₀ = ![0, 2, 4]` satisfies `S⁺(A x₀) = S⁻(x₀) = 1` and matches the `ε₁ ε₂ = -1` endpoint-sign
law (`firstStrongSign = -1`, `lastStrongSign = 1`), whereas on the alternating vector
`v = ![1, -2, 1]`, `A *ᵥ v = 0` gives `S⁺(A v) = 3 > 2 = S⁻(v)`. -/
theorem nonAlternating_vd_witness_finThree :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
      | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 2
      | 2, 0 => 3 | 2, 1 => 2 | _, _ => 1
    let ε : ℕ → ℤˣ := fun k ↦ (-1) ^ (k - 1)
    let x₀ : Fin 3 → ℝ := ![1, 1, -1]
    let v : Fin 3 → ℝ := ![1, -2, 1]
    A.IsStrictlySignRegularOfOrderWith 2 ε ∧ A.det = 0 ∧ ¬ A.IsStrictlySignRegular ∧
      A *ᵥ x₀ = ![0, 2, 4] ∧ weakSignChanges x₀ = 1 ∧ strongSignChanges (A *ᵥ x₀) = 1 ∧
      firstStrongSign (A *ᵥ x₀) = -1 ∧ lastStrongSign (A *ᵥ x₀) = 1 ∧
      A *ᵥ v = 0 ∧ weakSignChanges v < strongSignChanges (A *ᵥ v) := by
  intro A ε x₀ v
  have hdet : A.det = 0 := by rw [det_fin_three]; norm_num [A]
  have hSSR2 : A.IsStrictlySignRegularOfOrderWith 2 ε := by
    rw [isStrictlySignRegularOfOrderWith_iff_hasSignedContiguousMinorsOfOrderWith]
    intro r hr1 hr2 i₀ j₀ hi hj
    interval_cases r
    · rw [contiguousSubmatrix_def, det_fin_one]
      have : i₀ < 3 := by omega
      have : j₀ < 3 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A, ε]
    · rw [contiguousSubmatrix_def, det_fin_two]
      have : i₀ < 2 := by omega
      have : j₀ < 2 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A, ε]
  have hAx₀ : A *ᵥ x₀ = ![0, 2, 4] := by
    ext i; fin_cases i <;> simp [A, x₀, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hAx₀_ne : A *ᵥ x₀ ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun h0 1
    rw [hAx₀] at h1
    norm_num at h1
  have hx₀_ne : ∀ i : Fin 3, x₀ i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hx₀_same : ∃ i : Fin (3 - 1), 0 < x₀ ⟨i.1, by omega⟩ * x₀ ⟨i.1 + 1, by omega⟩ :=
    ⟨0, by norm_num [x₀]⟩
  have hwx₀ : weakSignChanges x₀ = 1 := by
    rw [weakSignChanges_def, show List.ofFn x₀ = [(1 : ℝ), 1, -1] by simp [x₀, List.ofFn_succ],
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
      List.signVariations_singleton]
    simp [sign_pos (show (0 : ℝ) < 1 by norm_num), sign_neg (show (-1 : ℝ) < 0 by norm_num)]
  have hvd := strongSignChanges_mulVec_le_of_ssrPred_nonAlternating hSSR2 hx₀_ne hx₀_same
  have hge1 : 1 ≤ strongSignChanges (A *ᵥ x₀) := by
    have hcard := card_zero_le_strongSignChanges (A *ᵥ x₀)
    have hmem : (0 : Fin 3) ∈ Finset.univ.filter fun i : Fin 3 ↦ (A *ᵥ x₀) i = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [hAx₀]; rfl⟩
    exact (Finset.one_le_card.mpr ⟨0, hmem⟩).trans hcard
  have hsAx₀ : strongSignChanges (A *ᵥ x₀) = 1 := le_antisymm (hwx₀ ▸ hvd.1) hge1
  have hend := hvd.2 hAx₀_ne (hsAx₀.trans hwx₀.symm)
  have hf_x₀ : firstNonzeroSign x₀ = 1 := by
    rw [firstNonzeroSign_eq_sign_zero_of_ne_zero (by decide) (hx₀_ne 0)]
    exact sign_pos (by norm_num [x₀])
  have hl_x₀ : lastNonzeroSign x₀ = -1 := by
    rw [lastNonzeroSign_eq_sign_last_of_ne_zero (by decide) (hx₀_ne 2)]
    exact sign_neg (by norm_num [x₀])
  have hsgn : SignType.sign
      (((if weakSignChanges x₀ = 0 then (1 : ℤˣ) else ε (weakSignChanges x₀)) *
        ε (weakSignChanges x₀ + 1) : ℤˣ) : ℤ) = -1 := by
    rw [hwx₀]; decide
  have hf_Ax₀ : firstStrongSign (A *ᵥ x₀) = -1 := by
    dsimp only at hend
    rw [hend.1, hsgn, hf_x₀]; decide
  have hl_Ax₀ : lastStrongSign (A *ᵥ x₀) = 1 := by
    dsimp only at hend
    rw [hend.2, hsgn, hl_x₀]; decide
  have hAv : A *ᵥ v = 0 := by
    ext i; fin_cases i <;> simp [A, v, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hlt_v : weakSignChanges v < strongSignChanges (A *ᵥ v) := by
    rw [hAv, strongSignChanges_zero]
    exact (weakSignChanges_le_sub_one v).trans_lt (by decide)
  exact ⟨hSSR2, hdet, fun hSSR ↦ hSSR.det_ne_zero (by decide) hdet,
    hAx₀, hwx₀, hsAx₀, hf_Ax₀, hl_Ax₀, hAv, hlt_v⟩

end ConcreteWitness

end Papers.arxiv_2307_11822
