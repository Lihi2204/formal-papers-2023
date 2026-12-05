module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Fang, Fang-Wei Fu, Bin Chen, Shu-Tao
   Xia, "Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes",
   arXiv:2303.06287 (v1), https://arxiv.org/abs/2303.06287. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.06287/README.md.
-/

public import Papers.arxiv_2303_06287.Defs
public import PaperLib.InformationTheory.Coding.SpherePacking

/-!
# Hamming-Type Bounds and Perfect Locally Repairable Codes (`arXiv:2303.06287v1`, Section 1)

This module formalizes the ambient-subspace sphere-packing bound, the explicit Wang–Zhang–Lin
Hamming-type bound for locally repairable codes with disjoint local repair groups, its
distance-$5$ and distance-$6$ specialization, and perfect locally repairable codes from Section 1 of
Weijun Fang, Fang-Wei Fu, Bin Chen, and Shu-Tao Xia, *Singleton-Optimal LRCs and Perfect LRCs via
Cyclic and Constacyclic Codes* (`arXiv:2303.06287v1`), under standard Lean axioms on canonical
`TauCeti` and `PaperLib` coding-theory carriers.

## Main declarations

* `Papers.arxiv_2303_06287.subspaceWeightBall`,
  `Papers.arxiv_2303_06287.subspace_sphere_packing_bound`,
  `Papers.arxiv_2303_06287.subspace_sphere_packing_bound_div`,
  `Papers.arxiv_2303_06287.subspace_sphere_packing_bound_minDist`
* `Papers.arxiv_2303_06287.hammingBeta`,
  `Papers.arxiv_2303_06287.zeroSumWeightCount`,
  `Papers.arxiv_2303_06287.cast_zeroSumWeightCount_eq_hammingBeta`,
  `Papers.arxiv_2303_06287.hammingLRCBallVolume`
* `Papers.arxiv_2303_06287.card_subspaceWeightBall_disjointRepairDual`,
  `Papers.arxiv_2303_06287.hamming_lrc_sphere_packing_bound`,
  `Papers.arxiv_2303_06287.hamming_lrc_sphere_packing_bound_div`
* `Papers.arxiv_2303_06287.hammingLRCBallVolume_two_eq`,
  `Papers.arxiv_2303_06287.hammingLRCDistFiveSixDenom`,
  `Papers.arxiv_2303_06287.hamming_lrc_bound_dist_five_or_six`,
  `Papers.arxiv_2303_06287.hamming_lrc_bound_dist_five_or_six_div`
* `Papers.arxiv_2303_06287.IsPerfectLRC`,
  `Papers.arxiv_2303_06287.IsPerfectLRCAt`,
  `Papers.arxiv_2303_06287.isPerfectLRC_iff_exists_disjoint_repair_subspace_eq`,
  `Papers.arxiv_2303_06287.isPerfectLRCAt_dist_five_iff`,
  `Papers.arxiv_2303_06287.isPerfectLRCAt_dist_six_iff`

## Source correspondence

* Section 1, Equation (2) (`\label{2}`, lines 92–95): `subspaceWeightBall`,
  `subspace_sphere_packing_bound`, `subspace_sphere_packing_bound_div`,
  `subspace_sphere_packing_bound_minDist`.
* Section 1, Equation (3) (`\label{3}`, lines 96–99): `hammingBeta`, `hammingLRCBallVolume`,
  `card_subspaceWeightBall_disjointRepairDual`, `hamming_lrc_sphere_packing_bound`,
  `hamming_lrc_sphere_packing_bound_div`.
* Section 1, Equation (4) (`\label{4}`, lines 100–103): `hammingLRCBallVolume_two_eq`,
  `hammingLRCDistFiveSixDenom`, `hamming_lrc_bound_dist_five_or_six`,
  `hamming_lrc_bound_dist_five_or_six_div`.
* Section 1, Definition 2 (Perfect LRCs, lines 104–106): `IsPerfectLRC`, `IsPerfectLRCAt`,
  `isPerfectLRC_iff_exists_disjoint_repair_subspace_eq`, `isPerfectLRCAt_dist_five_iff`,
  `isPerfectLRCAt_dist_six_iff`.
-/

public section

namespace Papers.arxiv_2303_06287

open Finset TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

/-! ### Ambient Subspace Sphere-Packing Bound -/

section SubspaceSpherePacking

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The set of vectors in an ambient linear code `V : LinearCode F (Fin n)` of Hamming weight at
most `t`. -/
noncomputable def subspaceWeightBall {n : ℕ} (V : LinearCode F (Fin n)) (t : ℕ) :
    Finset (Fin n → F) := by
  classical exact Finset.univ.filter fun v : Fin n → F ↦ v ∈ V ∧ hammingNorm v ≤ t

/-- Definitional expansion of `subspaceWeightBall`. -/
theorem subspaceWeightBall_def {n : ℕ} (V : LinearCode F (Fin n)) (t : ℕ)
    [DecidablePred fun v : Fin n → F ↦ v ∈ V ∧ hammingNorm v ≤ t] :
    subspaceWeightBall V t =
      Finset.univ.filter fun v : Fin n → F ↦ v ∈ V ∧ hammingNorm v ≤ t := by
  ext v
  unfold subspaceWeightBall
  simp

/-- Membership characterization for `subspaceWeightBall`. -/
@[simp, grind =]
theorem mem_subspaceWeightBall {n : ℕ} {V : LinearCode F (Fin n)} {t : ℕ} {v : Fin n → F} :
    v ∈ subspaceWeightBall V t ↔ v ∈ V ∧ hammingNorm v ≤ t := by
  classical
  unfold subspaceWeightBall
  simp

/-- The zero vector always belongs to `subspaceWeightBall V t`. -/
theorem zero_mem_subspaceWeightBall {n : ℕ} (V : LinearCode F (Fin n)) (t : ℕ) :
    (0 : Fin n → F) ∈ subspaceWeightBall V t := by
  simp [V.zero_mem]

/-- `subspaceWeightBall V t` is always nonempty. -/
theorem subspaceWeightBall_nonempty {n : ℕ} (V : LinearCode F (Fin n)) (t : ℕ) :
    (subspaceWeightBall V t).Nonempty :=
  ⟨0, zero_mem_subspaceWeightBall V t⟩

/-- `subspaceWeightBall V t` has cardinality at least `1`. -/
theorem one_le_card_subspaceWeightBall {n : ℕ} (V : LinearCode F (Fin n)) (t : ℕ) :
    1 ≤ (subspaceWeightBall V t).card :=
  Finset.card_pos.mpr (subspaceWeightBall_nonempty V t)

/-- At radius `0`, `subspaceWeightBall V 0` consists solely of the zero vector. -/
theorem subspaceWeightBall_zero {n : ℕ} (V : LinearCode F (Fin n)) :
    subspaceWeightBall V 0 = {0} := by
  ext v
  simp only [mem_subspaceWeightBall, Nat.le_zero, hammingNorm_eq_zero, Finset.mem_singleton]
  exact ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨h0 ▸ V.zero_mem, h0⟩⟩

/-- At radius `0`, `subspaceWeightBall V 0` has cardinality `1`. -/
theorem card_subspaceWeightBall_zero {n : ℕ} (V : LinearCode F (Fin n)) :
    (subspaceWeightBall V 0).card = 1 := by
  rw [subspaceWeightBall_zero, Finset.card_singleton]

/-- Every element of `subspaceWeightBall V t` lies in `V`, so its cardinality is at most
`|F| ^ dim_F(V)`. -/
theorem card_subspaceWeightBall_le_pow {n : ℕ} (V : LinearCode F (Fin n)) (t : ℕ) :
    (subspaceWeightBall V t).card ≤ Fintype.card F ^ Module.finrank F V := by
  let _ : Fintype V := Fintype.ofFinite V
  let emb : subspaceWeightBall V t → V := fun x ↦ ⟨x.1, (mem_subspaceWeightBall.mp x.2).1⟩
  have hinj : Function.Injective emb := fun _ _ hxy ↦
    Subtype.ext (congrArg (fun z : V ↦ (z : Fin n → F)) hxy)
  calc
    (subspaceWeightBall V t).card = Fintype.card (subspaceWeightBall V t) :=
      (Fintype.card_coe _).symm
    _ ≤ Fintype.card V := Fintype.card_le_of_injective emb hinj
    _ = Fintype.card F ^ Module.finrank F V := Module.card_eq_pow_finrank (K := F)

/-- **Ambient-subspace sphere-packing bound** (cardinal form): if `C ≤ V` are `F`-linear codes in
`Fin n → F` and either `C` is subsingleton or `2 * t + 1 ≤ d(C)`, then
`|F| ^ dim_F(C) * |subspaceWeightBall V t| ≤ |F| ^ dim_F(V)`. -/
theorem subspace_sphere_packing_bound {n : ℕ} {C V : LinearCode F (Fin n)} (hCV : C ≤ V)
    {t : ℕ}
    (hd : (C : Set (Fin n → F)).Subsingleton ∨
      2 * t + 1 ≤ (C : Set (Fin n → F)).hammingMinDist) :
    Fintype.card F ^ Module.finrank F C * (subspaceWeightBall V t).card ≤
      Fintype.card F ^ Module.finrank F V := by
  rcases hd with hsub | hd
  · have hC_bot : C = ⊥ := by
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx ↦ hsub hx (Submodule.zero_mem C), fun hx ↦ hx ▸ Submodule.zero_mem C⟩
    rw [hC_bot, finrank_bot, pow_zero, one_mul]
    exact card_subspaceWeightBall_le_pow V t
  · let _ : Fintype C := Fintype.ofFinite C
    let _ : Fintype V := Fintype.ofFinite V
    let φ : C × subspaceWeightBall V t → V := fun p ↦
      ⟨p.1.1 + p.2.1, V.add_mem (hCV p.1.2) (mem_subspaceWeightBall.mp p.2.2).1⟩
    have hinj : Function.Injective φ := by
      rintro ⟨c₁, e₁⟩ ⟨c₂, e₂⟩ hpq
      have hsum : c₁.1 + e₁.1 = c₂.1 + e₂.1 :=
        congrArg (fun z : V ↦ (z : Fin n → F)) hpq
      by_cases hc : c₁ = c₂
      · subst hc
        have he : e₁.1 = e₂.1 := add_left_cancel hsum
        exact Prod.ext rfl (Subtype.ext he)
      · exfalso
        have hc_ne : c₁.1 ≠ c₂.1 := fun hval ↦ hc (Subtype.ext hval)
        have hdiff : c₁.1 - c₂.1 = e₂.1 - e₁.1 :=
          sub_eq_sub_iff_add_eq_add.mpr (hsum.trans (add_comm _ _))
        have hd_le : (C : Set (Fin n → F)).hammingMinDist ≤ hammingDist c₁.1 c₂.1 :=
          Set.hammingMinDist_le c₁.2 c₂.2 hc_ne
        have he₁ : hammingNorm e₁.1 ≤ t := (mem_subspaceWeightBall.mp e₁.2).2
        have he₂ : hammingNorm e₂.1 ≤ t := (mem_subspaceWeightBall.mp e₂.2).2
        have hwt_le : hammingDist c₁.1 c₂.1 ≤ 2 * t := by
          rw [hammingDist_eq_hammingNorm_sub, hdiff, sub_eq_add_neg]
          have htri := hammingNorm_add_le e₂.1 (-e₁.1)
          have hneg : hammingNorm (-e₁.1) = hammingNorm e₁.1 := by
            simp [hammingNorm]
          omega
        omega
    have hcard_le : Fintype.card (C × subspaceWeightBall V t) ≤ Fintype.card V :=
      Fintype.card_le_of_injective φ hinj
    have hcardC : Fintype.card C = Fintype.card F ^ Module.finrank F C :=
      Module.card_eq_pow_finrank (K := F) (V := C)
    have hcardV : Fintype.card V = Fintype.card F ^ Module.finrank F V :=
      Module.card_eq_pow_finrank (K := F) (V := V)
    rw [Fintype.card_prod, Fintype.card_coe, hcardC, hcardV] at hcard_le
    exact hcard_le

/-- **Ambient-subspace sphere-packing bound** (rational division form): for `C ≤ V` with `C`
subsingleton or `2 * t + 1 ≤ d(C)`,
`|F| ^ dim_F(C) ≤ |F| ^ dim_F(V) / |subspaceWeightBall V t|`. -/
theorem subspace_sphere_packing_bound_div {n : ℕ} {C V : LinearCode F (Fin n)} (hCV : C ≤ V)
    {t : ℕ}
    (hd : (C : Set (Fin n → F)).Subsingleton ∨
      2 * t + 1 ≤ (C : Set (Fin n → F)).hammingMinDist) :
    (Fintype.card F : ℚ) ^ Module.finrank F C ≤
      (Fintype.card F : ℚ) ^ Module.finrank F V / ((subspaceWeightBall V t).card : ℚ) := by
  have hpos : (0 : ℚ) < ((subspaceWeightBall V t).card : ℚ) :=
    Nat.cast_pos.mpr (one_le_card_subspaceWeightBall V t)
  rw [le_div_iff₀ hpos]
  exact_mod_cast subspace_sphere_packing_bound hCV hd

/-- **Ambient-subspace sphere-packing bound** at error-correction radius `t = (d(C) - 1) / 2`,
holding unconditionally for every subcode `C ≤ V`. -/
theorem subspace_sphere_packing_bound_minDist {n : ℕ} {C V : LinearCode F (Fin n)} (hCV : C ≤ V) :
    Fintype.card F ^ Module.finrank F C *
        (subspaceWeightBall V (((C : Set (Fin n → F)).hammingMinDist - 1) / 2)).card ≤
      Fintype.card F ^ Module.finrank F V := by
  refine subspace_sphere_packing_bound hCV ?_
  by_cases hsub : (C : Set (Fin n → F)).Subsingleton
  · exact .inl hsub
  · right
    have hnt : (C : Set (Fin n → F)).Nontrivial := Set.not_subsingleton_iff.mp hsub
    have hd_pos : 1 ≤ (C : Set (Fin n → F)).hammingMinDist :=
      Set.hammingMinDist_pos_iff.mpr hnt
    omega

end SubspaceSpherePacking

/-! ### Single-Block Parity-Check Weight Enumerator and LRC Ball Volume -/

section WeightEnumerator

/-- Number of weight-`i` vectors orthogonal to a full-support row of length `r + 1` over an
alphabet of size `q`, given explicitly by
$\beta(r, i) = \frac{1}{q}\bigl((q - 1)^i + (-1)^i (q - 1)\bigr)\binom{r + 1}{i}$. -/
def hammingBeta (q r i : ℕ) : ℚ :=
  (((q : ℚ) - 1) ^ i + (-1 : ℚ) ^ i * ((q : ℚ) - 1)) / (q : ℚ) * (Nat.choose (r + 1) i : ℚ)

/-- Definitional expansion of `hammingBeta`. -/
theorem hammingBeta_def (q r i : ℕ) :
    hammingBeta q r i =
      (((q : ℚ) - 1) ^ i + (-1 : ℚ) ^ i * ((q : ℚ) - 1)) / (q : ℚ) *
        (Nat.choose (r + 1) i : ℚ) := by
  rfl

/-- At weight `0` and positive alphabet size `q`, `hammingBeta q r 0 = 1`. -/
@[simp, grind =]
theorem hammingBeta_zero {q : ℕ} (hq : 0 < q) (r : ℕ) :
    hammingBeta q r 0 = 1 := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [hammingBeta_def]
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
  field_simp [hq0]
  ring

/-- At weight `1`, `hammingBeta q r 1 = 0`. -/
@[simp, grind =]
theorem hammingBeta_one (q r : ℕ) :
    hammingBeta q r 1 = 0 := by
  rw [hammingBeta_def]
  simp

/-- At weight `2` and positive alphabet size `q`,
`hammingBeta q r 2 = (q - 1) * (r + 1).choose 2`. -/
theorem hammingBeta_two {q : ℕ} (hq : 0 < q) (r : ℕ) :
    hammingBeta q r 2 = ((q : ℚ) - 1) * (Nat.choose (r + 1) 2 : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [hammingBeta_def]
  congr 1
  field_simp [hq0]
  ring

/-- Closed half-integer form `hammingBeta q r 2 = ((r + 1) * r / 2) * (q - 1)` for `0 < q`. -/
theorem hammingBeta_two_eq_half {q : ℕ} (hq : 0 < q) (r : ℕ) :
    hammingBeta q r 2 = (((r : ℚ) + 1) * (r : ℚ) / 2) * ((q : ℚ) - 1) := by
  rw [hammingBeta_two hq r, Nat.choose_two_right, Nat.add_sub_cancel]
  have hdvd : 2 ∣ (r + 1) * r := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
    · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
  rw [Nat.cast_div hdvd (by norm_num)]
  push_cast
  ring

/-- Number of vectors in `Fin m → F` of Hamming weight `i` whose entries sum to `0`. -/
def zeroSumWeightCount (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m i : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin m → F ↦ ∑ j : Fin m, u j = 0 ∧ hammingNorm u = i).card

/-- Definitional expansion of `zeroSumWeightCount`. -/
theorem zeroSumWeightCount_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m i : ℕ) :
    zeroSumWeightCount F m i =
      (Finset.univ.filter fun u : Fin m → F ↦ ∑ j : Fin m, u j = 0 ∧ hammingNorm u = i).card := by
  rfl

private def fullSupportZeroSumCount (F : Type*) [Field F] [Fintype F] [DecidableEq F] (i : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin i → F ↦ (∀ j : Fin i, u j ≠ 0) ∧ ∑ j : Fin i, u j = 0).card

private lemma card_noZero_pi (F : Type*) [Field F] [Fintype F] [DecidableEq F] (i : ℕ) :
    (Finset.univ.filter fun v : Fin i → F ↦ ∀ j : Fin i, v j ≠ 0).card =
      (Fintype.card F - 1) ^ i := by
  let S := Finset.univ.filter fun v : Fin i → F ↦ ∀ j : Fin i, v j ≠ 0
  let φ : S → (Fin i → {x : F // x ≠ 0}) := fun v j ↦ ⟨v.1 j, (Finset.mem_filter.mp v.2).2 j⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun v₁ v₂ hv ↦ Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun hv j)),
      fun w ↦ ?_⟩
    refine ⟨⟨fun j ↦ (w j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (w j).2⟩⟩, ?_⟩
    ext j
    rfl
  have h0 : Fintype.card {x : F // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
  calc
    S.card = Fintype.card S := (Fintype.card_coe _).symm
    _ = Fintype.card (Fin i → {x : F // x ≠ 0}) := Fintype.card_of_bijective hbij
    _ = (Fintype.card {x : F // x ≠ 0}) ^ i := by simp
    _ = (Fintype.card F - 1) ^ i := by
      rw [Fintype.card_subtype_compl, h0]

private lemma fullSupportZeroSumCount_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    fullSupportZeroSumCount F 0 = 1 := by
  simp [fullSupportZeroSumCount]

private lemma fullSupportZeroSumCount_succ_add (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (i : ℕ) :
    fullSupportZeroSumCount F (i + 1) + fullSupportZeroSumCount F i = (Fintype.card F - 1) ^ i := by
  let U := Finset.univ.filter fun v : Fin i → F ↦ ∀ j : Fin i, v j ≠ 0
  let U0 := U.filter fun v : Fin i → F ↦ ∑ j : Fin i, v j = 0
  let U1 := U.filter fun v : Fin i → F ↦ ¬ ∑ j : Fin i, v j = 0
  have hU0 : U0.card = fullSupportZeroSumCount F i := by
    have hfilt : U0 = Finset.univ.filter fun v : Fin i → F ↦
        (∀ j : Fin i, v j ≠ 0) ∧ ∑ j : Fin i, v j = 0 := by
      ext v
      simp [U0, U]
    rw [hfilt, fullSupportZeroSumCount]
  have hU1 : U1.card = fullSupportZeroSumCount F (i + 1) := by
    rw [fullSupportZeroSumCount]
    refine Finset.card_bij (fun v _ ↦ Fin.snoc v (- ∑ j : Fin i, v j)) ?_ ?_ ?_
    · intro v hv
      simp only [U1, U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun j ↦ ?_, ?_⟩
      · induction j using Fin.lastCases with
        | last => simp [Fin.snoc_last, neg_ne_zero.mpr hv.2]
        | cast k => simp [Fin.snoc_castSucc, hv.1 k]
      · rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
    · intro v₁ _ v₂ _ hsnoc
      ext j
      have hj := congrFun hsnoc j.castSucc
      simpa [Fin.snoc_castSucc] using hj
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨Fin.init u, ?_, ?_⟩
      · simp only [U1, U, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun k ↦ hu.1 k.castSucc, ?_⟩
        have hsum := hu.2
        rw [Fin.sum_univ_castSucc] at hsum
        intro hinit0
        change ∑ k : Fin i, u k.castSucc = 0 at hinit0
        rw [hinit0, zero_add] at hsum
        exact hu.1 (Fin.last i) hsum
      · ext j
        refine Fin.lastCases ?_ (fun k ↦ by simp [Fin.snoc_castSucc, Fin.init]) j
        have hsum := hu.2
        rw [Fin.sum_univ_castSucc] at hsum
        simp only [Fin.snoc_last, Fin.init]
        exact (eq_neg_of_add_eq_zero_right hsum).symm
  have hpart := Finset.card_filter_add_card_filter_not
    (p := fun v : Fin i → F ↦ ∑ j : Fin i, v j = 0) (s := U)
  rw [show U.filter (fun v : Fin i → F ↦ ∑ j : Fin i, v j = 0) = U0 from rfl,
    show U.filter (fun v : Fin i → F ↦ ¬ ∑ j : Fin i, v j = 0) = U1 from rfl,
    hU0, hU1, card_noZero_pi] at hpart
  linarith

private lemma cast_fullSupportZeroSumCount_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (i : ℕ) :
    (Fintype.card F : ℚ) * (fullSupportZeroSumCount F i : ℚ) =
      ((Fintype.card F : ℚ) - 1) ^ i + (-1 : ℚ) ^ i * ((Fintype.card F : ℚ) - 1) := by
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  induction i with
  | zero =>
    rw [fullSupportZeroSumCount_zero]
    simp only [Nat.cast_one, mul_one, pow_zero, one_mul]
    ring
  | succ i ih =>
    have hrec : (fullSupportZeroSumCount F (i + 1) : ℚ) + (fullSupportZeroSumCount F i : ℚ) =
        ((Fintype.card F : ℚ) - 1) ^ i := by
      have hnat := fullSupportZeroSumCount_succ_add F i
      have hcast : ((fullSupportZeroSumCount F (i + 1) + fullSupportZeroSumCount F i : ℕ) : ℚ) =
          (((Fintype.card F - 1) ^ i : ℕ) : ℚ) := congrArg Nat.cast hnat
      push_cast [Nat.cast_sub hq1] at hcast
      exact hcast
    calc
      (Fintype.card F : ℚ) * (fullSupportZeroSumCount F (i + 1) : ℚ) =
          (Fintype.card F : ℚ) * (((Fintype.card F : ℚ) - 1) ^ i -
            (fullSupportZeroSumCount F i : ℚ)) := by
        congr 1
        linarith
      _ = (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) ^ i -
            (Fintype.card F : ℚ) * (fullSupportZeroSumCount F i : ℚ) := by ring
      _ = (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) ^ i -
            (((Fintype.card F : ℚ) - 1) ^ i + (-1 : ℚ) ^ i * ((Fintype.card F : ℚ) - 1)) := by
        rw [ih]
      _ = ((Fintype.card F : ℚ) - 1) ^ (i + 1) +
            (-1 : ℚ) ^ (i + 1) * ((Fintype.card F : ℚ) - 1) := by
        rw [pow_succ, pow_succ]
        ring

private lemma card_support_filter_zeroSum (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (S : Finset (Fin m)) :
    (Finset.univ.filter fun u : Fin m → F ↦ ∑ j : Fin m, u j = 0 ∧ wordSupport u = S).card =
      fullSupportZeroSumCount F S.card := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  rw [fullSupportZeroSumCount]
  refine Finset.card_bij
    (fun (u : Fin m → F) _ (k : Fin S.card) ↦ u (e k).1) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hk_mem : (e k).1 ∈ wordSupport u := by
        rw [hu.2]
        exact (e k).2
      exact mem_wordSupport.mp hk_mem
    · have hsum_supp : ∑ x ∈ wordSupport u, u x = 0 := by
        rw [← hu.1]
        refine Finset.sum_subset (f := u) (Finset.subset_univ (wordSupport u)) fun x _ hx ↦ ?_
        simp only [mem_wordSupport, not_not] at hx
        exact hx
      rw [hu.2] at hsum_supp
      calc
        ∑ k : Fin S.card, u (e k).1 = ∑ x : S, u x.1 :=
          Equiv.sum_comp e.toEquiv fun x : S ↦ u x.1
        _ = ∑ x ∈ S, u x := Finset.sum_coe_sort S u
        _ = 0 := hsum_supp
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    ext i
    by_cases hi : i ∈ S
    · let k : Fin S.card := e.symm ⟨i, hi⟩
      have hk : (e k).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      simpa [hk] using congrFun heq k
    · have h1 : u₁ i = 0 := by
        by_contra hne
        have : i ∈ wordSupport u₁ := mem_wordSupport.mpr hne
        rw [hu₁.2] at this
        exact hi this
      have h2 : u₂ i = 0 := by
        by_contra hne
        have : i ∈ wordSupport u₂ := mem_wordSupport.mpr hne
        rw [hu₂.2] at this
        exact hi this
      rw [h1, h2]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    let u : Fin m → F := fun i ↦ if hi : i ∈ S then v (e.symm ⟨i, hi⟩) else 0
    refine ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsupp : wordSupport u = S := by
        ext i
        simp only [mem_wordSupport, u]
        by_cases hi : i ∈ S
        · simp [hi, hv.1]
        · simp [hi]
      refine ⟨?_, hsupp⟩
      have hsum_supp : ∑ i : Fin m, u i = ∑ i ∈ wordSupport u, u i := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
        simp only [mem_wordSupport, not_not] at hx
        exact hx
      rw [hsum_supp, hsupp, ← Finset.sum_coe_sort S u]
      calc
        ∑ x : S, u x.1 = ∑ k : Fin S.card, u (e k).1 :=
          (Equiv.sum_comp e.toEquiv fun x : S ↦ u x.1).symm
        _ = ∑ k : Fin S.card, v k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [u, (e k).2]
        _ = 0 := hv.2
    · ext k
      simp [u, (e k).2]

private lemma zeroSumWeightCount_eq_choose_mul (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m i : ℕ) :
    zeroSumWeightCount F m i = m.choose i * fullSupportZeroSumCount F i := by
  rw [zeroSumWeightCount_def]
  let Q := (Finset.univ : Finset (Fin m)).powersetCard i
  have hP_eq :
      (Finset.univ.filter fun u : Fin m → F ↦ ∑ j : Fin m, u j = 0 ∧ hammingNorm u = i) =
        Q.biUnion fun S ↦
          Finset.univ.filter fun u : Fin m → F ↦ ∑ j : Fin m, u j = 0 ∧ wordSupport u = S := by
    ext u
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    refine ⟨fun ⟨hsum, hwt⟩ ↦ ⟨wordSupport u, ?_, hsum, rfl⟩, ?_⟩
    · rw [card_wordSupport, hwt]
    · rintro ⟨S, hScard, hsum, rfl⟩
      exact ⟨hsum, by rw [← card_wordSupport, hScard]⟩
  have hdisj : (Q : Set (Finset (Fin m))).PairwiseDisjoint fun S ↦
      Finset.univ.filter fun u : Fin m → F ↦ ∑ j : Fin m, u j = 0 ∧ wordSupport u = S := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    exact hne (hu₁.2.symm.trans hu₂.2)
  rw [hP_eq, Finset.card_biUnion hdisj]
  have hcongr : ∀ S ∈ Q,
      (Finset.univ.filter fun u : Fin m → F ↦ ∑ j : Fin m, u j = 0 ∧ wordSupport u = S).card =
        fullSupportZeroSumCount F i := fun S hS ↦ by
    rw [card_support_filter_zeroSum, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Exact combinatorial identity: the number of zero-sum vectors of Hamming weight `i` in
`Fin (r + 1) → F` equals `hammingBeta (Fintype.card F) r i`. -/
theorem cast_zeroSumWeightCount_eq_hammingBeta (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (r i : ℕ) :
    (zeroSumWeightCount F (r + 1) i : ℚ) = hammingBeta (Fintype.card F) r i := by
  have hq0 : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [zeroSumWeightCount_eq_choose_mul, Nat.cast_mul, hammingBeta_def]
  have hfull := cast_fullSupportZeroSumCount_eq F i
  have hdiv : (fullSupportZeroSumCount F i : ℚ) =
      (((Fintype.card F : ℚ) - 1) ^ i + (-1 : ℚ) ^ i * ((Fintype.card F : ℚ) - 1)) /
        (Fintype.card F : ℚ) := by
    rw [eq_div_iff hq0, mul_comm]
    exact hfull
  rw [hdiv]
  ring

/-- Nonnegativity of `hammingBeta (Fintype.card F) r i` for every finite field `F`. -/
theorem hammingBeta_card_nonneg (F : Type*) [Field F] [Fintype F] (r i : ℕ) :
    0 ≤ hammingBeta (Fintype.card F) r i := by
  classical
  rw [← cast_zeroSumWeightCount_eq_hammingBeta F r i]
  exact Nat.cast_nonneg _

/-- Total number of low-weight vectors across `ℓ` disjoint parity-check blocks of size `r + 1`
up to weight `t`:
$$\sum_{0 \le i_1 + \dots + i_\ell \le t} \prod_{j=1}^{\ell} \beta(r, i_j).$$ -/
def hammingLRCBallVolume (q r ℓ t : ℕ) : ℚ :=
  ∑ w ∈ (Finset.univ : Finset (Fin ℓ → Fin (t + 1))).filter
    (fun w ↦ ∑ j : Fin ℓ, (w j : ℕ) ≤ t),
    ∏ j : Fin ℓ, hammingBeta q r (w j : ℕ)

/-- Definitional expansion of `hammingLRCBallVolume`. -/
theorem hammingLRCBallVolume_def (q r ℓ t : ℕ) :
    hammingLRCBallVolume q r ℓ t =
      ∑ w ∈ (Finset.univ : Finset (Fin ℓ → Fin (t + 1))).filter
        (fun w ↦ ∑ j : Fin ℓ, (w j : ℕ) ≤ t),
        ∏ j : Fin ℓ, hammingBeta q r (w j : ℕ) := by
  rfl

/-- At radius `0` and positive alphabet size `q`, `hammingLRCBallVolume q r ℓ 0 = 1`. -/
theorem hammingLRCBallVolume_zero {q : ℕ} (hq : 0 < q) (r ℓ : ℕ) :
    hammingLRCBallVolume q r ℓ 0 = 1 := by
  have huniv : ((Finset.univ : Finset (Fin ℓ → Fin 1)).filter
      fun w ↦ ∑ j : Fin ℓ, (w j : ℕ) ≤ 0) = {0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun _ ↦ funext fun j ↦ Subsingleton.elim _ _, fun h0 ↦ by simp [h0]⟩
  rw [hammingLRCBallVolume_def, huniv, Finset.sum_singleton]
  simp [hammingBeta_zero hq r]

/-- Positivity of `hammingLRCBallVolume (Fintype.card F) r ℓ t` for every finite field `F`. -/
theorem hammingLRCBallVolume_card_pos (F : Type*) [Field F] [Fintype F] (r ℓ t : ℕ) :
    0 < hammingLRCBallVolume (Fintype.card F) r ℓ t := by
  let W := (Finset.univ : Finset (Fin ℓ → Fin (t + 1))).filter
    fun w ↦ ∑ j : Fin ℓ, (w j : ℕ) ≤ t
  have h0_mem : (0 : Fin ℓ → Fin (t + 1)) ∈ W := by
    simp [W]
  have h0_val : (∏ j : Fin ℓ, hammingBeta (Fintype.card F) r ((0 : Fin ℓ → Fin (t + 1)) j : ℕ)) =
      1 := by
    simp [hammingBeta_zero Fintype.card_pos r]
  have hnonneg : ∀ w ∈ W, 0 ≤ ∏ j : Fin ℓ, hammingBeta (Fintype.card F) r (w j : ℕ) :=
    fun w _ ↦ Finset.prod_nonneg fun j _ ↦ hammingBeta_card_nonneg F r _
  rw [hammingLRCBallVolume_def]
  calc
    (0 : ℚ) < 1 := zero_lt_one
    _ = ∏ j : Fin ℓ, hammingBeta (Fintype.card F) r ((0 : Fin ℓ → Fin (t + 1)) j : ℕ) :=
      h0_val.symm
    _ ≤ ∑ w ∈ W, ∏ j : Fin ℓ, hammingBeta (Fintype.card F) r (w j : ℕ) :=
      Finset.single_le_sum hnonneg h0_mem

end WeightEnumerator

/-! ### Wang–Zhang–Lin Hamming-Type Bound for Disjoint Repair Groups -/

section DisjointRepairGroupBound

private lemma exists_disjointRepairEquiv {F : Type*} [Field F] [DecidableEq F] {n r : ℕ}
    (S : Finset (Fin n → F))
    (hS_norm : ∀ h ∈ S, hammingNorm h = r + 1)
    (hS_disj : (S : Set (Fin n → F)).PairwiseDisjoint wordSupport)
    (hS_cov : ∀ i : Fin n, ∃ h ∈ S, h i ≠ 0) :
    ∃ (eS : Fin S.card ≃ S) (equivIdx : Fin S.card × Fin (r + 1) ≃ Fin n),
      S.card = n / (r + 1) ∧
      (∀ j s, equivIdx (j, s) ∈ wordSupport (eS j).1) ∧
      (∀ j s, (eS j).1 (equivIdx (j, s)) ≠ 0) ∧
      (∀ j j' s, j ≠ j' → (eS j).1 (equivIdx (j', s)) = 0) := by
  let ℓ := S.card
  let eS : Fin ℓ ≃ S := S.equivFin.symm
  let h : Fin ℓ → (Fin n → F) := fun j ↦ (eS j).1
  have hh_mem : ∀ j : Fin ℓ, h j ∈ S := fun j ↦ (eS j).2
  have hh_card : ∀ j : Fin ℓ, (wordSupport (h j)).card = r + 1 := fun j ↦ by
    rw [card_wordSupport, hS_norm (h j) (hh_mem j)]
  let eB : ∀ j : Fin ℓ, Fin (r + 1) ≃ wordSupport (h j) := fun j ↦
    (wordSupport (h j)).equivFinOfCardEq (hh_card j) |>.symm
  let σ : Fin ℓ × Fin (r + 1) → Fin n := fun p ↦ (eB p.1 p.2).1
  have hσ_mem : ∀ j s, σ (j, s) ∈ wordSupport (h j) := fun j s ↦ (eB j s).2
  have hσ_ne : ∀ j s, h j (σ (j, s)) ≠ 0 := fun j s ↦ mem_wordSupport.mp (hσ_mem j s)
  have hσ_bij : Function.Bijective σ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ heq
      have hi1 : σ (j₁, s₁) ∈ wordSupport (h j₁) := hσ_mem j₁ s₁
      have hi2 : σ (j₁, s₁) ∈ wordSupport (h j₂) := by
        rw [heq]
        exact hσ_mem j₂ s₂
      have hj_eq : j₁ = j₂ := by
        by_contra hj_ne
        have hh_ne : h j₁ ≠ h j₂ := fun hval ↦ hj_ne (eS.injective (Subtype.ext hval))
        have hdisj := hS_disj (hh_mem j₁) (hh_mem j₂) hh_ne
        exact Finset.disjoint_left.mp hdisj hi1 hi2
      subst hj_eq
      have hs_eq : eB j₁ s₁ = eB j₁ s₂ := Subtype.ext heq
      exact Prod.ext rfl ((eB j₁).injective hs_eq)
    · intro i
      obtain ⟨g, hgS, hgi⟩ := hS_cov i
      let j : Fin ℓ := eS.symm ⟨g, hgS⟩
      have hj_eq : h j = g := congrArg Subtype.val (eS.apply_symm_apply ⟨g, hgS⟩)
      have hi_mem : i ∈ wordSupport (h j) := by
        rw [hj_eq]
        exact mem_wordSupport.mpr hgi
      let s : Fin (r + 1) := (eB j).symm ⟨i, hi_mem⟩
      refine ⟨(j, s), ?_⟩
      exact congrArg Subtype.val ((eB j).apply_symm_apply ⟨i, hi_mem⟩)
  let equivIdx : Fin ℓ × Fin (r + 1) ≃ Fin n := Equiv.ofBijective σ hσ_bij
  have hn_eq : ℓ * (r + 1) = n := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr equivIdx
  have hℓ_eq : ℓ = n / (r + 1) := by
    rw [← hn_eq, Nat.mul_div_cancel _ (Nat.succ_pos r)]
  refine ⟨eS, equivIdx, hℓ_eq, hσ_mem, hσ_ne, fun j j' s hne ↦ ?_⟩
  have hh_ne : h j ≠ h j' := fun hval ↦ hne (eS.injective (Subtype.ext hval))
  have hdisj := hS_disj (hh_mem j) (hh_mem j') hh_ne
  have hnot_mem : σ (j', s) ∉ wordSupport (h j) :=
    Finset.disjoint_right.mp hdisj (hσ_mem j' s)
  by_contra hnz
  exact hnot_mem (mem_wordSupport.mpr hnz)

private noncomputable def disjointRepairLinEquiv {F : Type*} [Field F] {n ℓ r : ℕ}
    (h : Fin ℓ → (Fin n → F)) (equivIdx : Fin ℓ × Fin (r + 1) ≃ Fin n)
    (hσ_ne : ∀ j s, h j (equivIdx (j, s)) ≠ 0) :
    (Fin n → F) ≃ₗ[F] (Fin ℓ → Fin (r + 1) → F) where
  toFun v j s := h j (equivIdx (j, s)) * v (equivIdx (j, s))
  map_add' v₁ v₂ := by
    ext j s
    simp [mul_add]
  map_smul' a v := by
    ext j s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  invFun u i :=
    let p := equivIdx.symm i
    (h p.1 i)⁻¹ * u p.1 p.2
  left_inv v := by
    ext i
    have hp : equivIdx (equivIdx.symm i) = i := equivIdx.apply_symm_apply i
    have hne : h (equivIdx.symm i).1 i ≠ 0 := by
      have h0 := hσ_ne (equivIdx.symm i).1 (equivIdx.symm i).2
      rwa [show equivIdx ((equivIdx.symm i).1, (equivIdx.symm i).2) = i from hp] at h0
    change (h (equivIdx.symm i).1 i)⁻¹ *
        (h (equivIdx.symm i).1 (equivIdx (equivIdx.symm i)) * v (equivIdx (equivIdx.symm i))) =
      v i
    rw [hp, inv_mul_cancel_left₀ hne]
  right_inv u := by
    ext j s
    have hp : equivIdx.symm (equivIdx (j, s)) = (j, s) := equivIdx.symm_apply_apply (j, s)
    have hne : h j (equivIdx (j, s)) ≠ 0 := hσ_ne j s
    change h j (equivIdx (j, s)) *
        ((h (equivIdx.symm (equivIdx (j, s))).1 (equivIdx (j, s)))⁻¹ *
          u (equivIdx.symm (equivIdx (j, s))).1 (equivIdx.symm (equivIdx (j, s))).2) = u j s
    rw [hp]
    exact mul_inv_cancel_left₀ hne (u j s)

private lemma disjointRepairLinEquiv_apply {F : Type*} [Field F] {n ℓ r : ℕ}
    (h : Fin ℓ → (Fin n → F)) (equivIdx : Fin ℓ × Fin (r + 1) ≃ Fin n)
    (hσ_ne : ∀ j s, h j (equivIdx (j, s)) ≠ 0) (v : Fin n → F) (j : Fin ℓ) (s : Fin (r + 1)) :
    disjointRepairLinEquiv h equivIdx hσ_ne v j s =
      h j (equivIdx (j, s)) * v (equivIdx (j, s)) :=
  rfl

private lemma hammingNorm_disjointRepairLinEquiv {F : Type*} [Field F] [DecidableEq F]
    {n ℓ r : ℕ} (h : Fin ℓ → (Fin n → F)) (equivIdx : Fin ℓ × Fin (r + 1) ≃ Fin n)
    (hσ_ne : ∀ j s, h j (equivIdx (j, s)) ≠ 0) (v : Fin n → F) :
    hammingNorm v = ∑ j : Fin ℓ, hammingNorm (disjointRepairLinEquiv h equivIdx hσ_ne v j) := by
  let Ψ := disjointRepairLinEquiv h equivIdx hσ_ne
  have hcard_eq : (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).card =
      (Finset.univ.filter fun p : Fin ℓ × Fin (r + 1) ↦ Ψ v p.1 p.2 ≠ 0).card := by
    refine (Finset.card_bij (fun p _ ↦ equivIdx p) ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hp' : h p.1 (equivIdx (p.1, p.2)) * v (equivIdx (p.1, p.2)) ≠ 0 := hp.2
      rw [Prod.mk.eta] at hp'
      exact right_ne_zero_of_mul hp'
    · intro _ _ _ _ hp
      exact equivIdx.injective hp
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨equivIdx.symm i, ?_, equivIdx.apply_symm_apply i⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hp : equivIdx (equivIdx.symm i) = i := equivIdx.apply_symm_apply i
      change h (equivIdx.symm i).1 (equivIdx ((equivIdx.symm i).1, (equivIdx.symm i).2)) *
          v (equivIdx ((equivIdx.symm i).1, (equivIdx.symm i).2)) ≠ 0
      rw [Prod.mk.eta, hp]
      have hne : h (equivIdx.symm i).1 i ≠ 0 := by
        have h0 := hσ_ne (equivIdx.symm i).1 (equivIdx.symm i).2
        rwa [Prod.mk.eta, hp] at h0
      exact mul_ne_zero hne hi.2
  calc
    hammingNorm v = (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).card := rfl
    _ = (Finset.univ.filter fun p : Fin ℓ × Fin (r + 1) ↦ Ψ v p.1 p.2 ≠ 0).card := hcard_eq
    _ = ∑ j : Fin ℓ, (Finset.univ.filter fun s : Fin (r + 1) ↦ Ψ v j s ≠ 0).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ (⟨p.1, p.2⟩ : Sigma fun _ : Fin ℓ ↦ Fin (r + 1))) ?_ ?_ ?_
      · intro p hp
        simpa using hp
      · intro _ _ _ _ hp
        exact Prod.ext (congrArg Sigma.fst hp) (eq_of_heq (Sigma.ext_iff.mp hp).2)
      · intro q hq
        refine ⟨(q.1, q.2), ?_, rfl⟩
        simpa using hq
    _ = ∑ j : Fin ℓ, hammingNorm (Ψ v j) := rfl

private lemma mem_disjointRepairDual_iff {F : Type*} [Field F] {n r : ℕ}
    (S : Finset (Fin n → F)) (eS : Fin S.card ≃ S)
    (equivIdx : Fin S.card × Fin (r + 1) ≃ Fin n)
    (hσ_ne : ∀ j s, (eS j).1 (equivIdx (j, s)) ≠ 0)
    (hσ_zero : ∀ j j' s, j ≠ j' → (eS j).1 (equivIdx (j', s)) = 0)
    (v : Fin n → F) :
    v ∈ Submodule.euclideanDual (Submodule.span F (S : Set (Fin n → F))) ↔
      ∀ j : Fin S.card, ∑ s : Fin (r + 1),
        disjointRepairLinEquiv (fun j ↦ (eS j).1) equivIdx hσ_ne v j s = 0 := by
  let h : Fin S.card → (Fin n → F) := fun j ↦ (eS j).1
  have hdual_iff :
      v ∈ Submodule.euclideanDual (Submodule.span F (S : Set (Fin n → F))) ↔
        ∀ j : Fin S.card, ∑ i : Fin n, h j i * v i = 0 := by
    rw [Submodule.mem_euclideanDual]
    refine ⟨fun hv j ↦ ?_, fun hv y hy ↦ ?_⟩
    · simpa [dotProduct] using hv (h j) (Submodule.subset_span (eS j).2)
    · refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by simp [add_dotProduct, hx, hy])
        (fun a x _ hx ↦ by simp [smul_dotProduct, hx]) hy
      obtain ⟨j, hj⟩ := eS.surjective ⟨g, hg⟩
      have hj_val : h j = g := congrArg Subtype.val hj
      rw [← hj_val]
      simpa [dotProduct] using hv j
  rw [hdual_iff]
  refine forall_congr' fun j ↦ ?_
  have hsum_reindex : ∑ i : Fin n, h j i * v i =
      ∑ p : Fin S.card × Fin (r + 1), h j (equivIdx p) * v (equivIdx p) :=
    (Equiv.sum_comp equivIdx fun i ↦ h j i * v i).symm
  rw [hsum_reindex, Fintype.sum_prod_type]
  have hsingle :
      ∑ j' : Fin S.card, ∑ s : Fin (r + 1), h j (equivIdx (j', s)) * v (equivIdx (j', s)) =
        ∑ s : Fin (r + 1),
          disjointRepairLinEquiv h equivIdx hσ_ne v j s := by
    rw [Finset.sum_eq_single j]
    · rfl
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      change (eS j).1 (equivIdx (j', s)) * v (equivIdx (j', s)) = 0
      rw [hσ_zero j j' s hj'.symm, zero_mul]
    · intro hj_abs
      exact absurd (Finset.mem_univ j) hj_abs
  rw [hsingle]

private noncomputable def zeroSumBlocksSubmodule (F : Type*) [Field F] (ℓ r : ℕ) :
    Submodule F (Fin ℓ → Fin (r + 1) → F) where
  carrier := {u | ∀ j : Fin ℓ, ∑ s : Fin (r + 1), u j s = 0}
  zero_mem' j := by simp
  add_mem' hu₁ hu₂ j := by simp [Finset.sum_add_distrib, hu₁ j, hu₂ j]
  smul_mem' a u hu j := by simp [← Finset.mul_sum, hu j]

private lemma finrank_zeroSumBlocksSubmodule (F : Type*) [Field F] (ℓ r : ℕ) :
    Module.finrank F (zeroSumBlocksSubmodule F ℓ r) = r * ℓ := by
  let sumLin : (Fin ℓ → Fin (r + 1) → F) →ₗ[F] (Fin ℓ → F) :=
    { toFun := fun u j ↦ ∑ s : Fin (r + 1), u j s
      map_add' := fun u₁ u₂ ↦ by
        ext j
        simp [Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by
        ext j
        simp [← Finset.mul_sum] }
  have hker_W : LinearMap.ker sumLin = zeroSumBlocksSubmodule F ℓ r := by
    ext u
    simp [LinearMap.mem_ker, sumLin, zeroSumBlocksSubmodule, funext_iff]
  have hrange_top : LinearMap.range sumLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨fun j s ↦ if s = 0 then y j else 0, ?_⟩
    ext j
    simp [sumLin]
  have hrk := LinearMap.finrank_range_add_finrank_ker sumLin
  rw [hrange_top, hker_W, finrank_top, Module.finrank_fin_fun, Module.finrank_pi_fintype] at hrk
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hrk
  have hmul : ℓ * (r + 1) = ℓ + r * ℓ := by ring
  omega

private lemma card_zeroSumBlocks_ball (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ℓ r t : ℕ) :
    (((Finset.univ : Finset (Fin ℓ → Fin (r + 1) → F)).filter
        fun u ↦ (∀ j : Fin ℓ, ∑ s : Fin (r + 1), u j s = 0) ∧
          ∑ j : Fin ℓ, hammingNorm (u j) ≤ t).card : ℚ) =
      hammingLRCBallVolume (Fintype.card F) r ℓ t := by
  let B_W := (Finset.univ : Finset (Fin ℓ → Fin (r + 1) → F)).filter
    fun u ↦ (∀ j : Fin ℓ, ∑ s : Fin (r + 1), u j s = 0) ∧ ∑ j : Fin ℓ, hammingNorm (u j) ≤ t
  let W_idx := (Finset.univ : Finset (Fin ℓ → Fin (t + 1))).filter
    fun w ↦ ∑ j : Fin ℓ, (w j : ℕ) ≤ t
  let fiber : (Fin ℓ → Fin (t + 1)) → Finset (Fin ℓ → Fin (r + 1) → F) := fun w ↦
    (Finset.univ : Finset (Fin ℓ → Fin (r + 1) → F)).filter
      fun u ↦ ∀ j : Fin ℓ, ∑ s : Fin (r + 1), u j s = 0 ∧ hammingNorm (u j) = (w j : ℕ)
  have hBW_eq : B_W = W_idx.biUnion fiber := by
    ext u
    simp only [B_W, W_idx, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    refine ⟨fun ⟨hsum, hwt⟩ ↦ ?_, ?_⟩
    · have hlt : ∀ j : Fin ℓ, hammingNorm (u j) < t + 1 := fun j ↦ by
        have hj : hammingNorm (u j) ≤ ∑ j' : Fin ℓ, hammingNorm (u j') :=
          Finset.single_le_sum (f := fun j' ↦ hammingNorm (u j'))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      refine ⟨fun j ↦ ⟨hammingNorm (u j), hlt j⟩, hwt, fun j ↦ ⟨hsum j, rfl⟩⟩
    · rintro ⟨w, hw, huw⟩
      refine ⟨fun j ↦ (huw j).1, ?_⟩
      have hcongr : ∑ j : Fin ℓ, hammingNorm (u j) = ∑ j : Fin ℓ, (w j : ℕ) :=
        Finset.sum_congr rfl fun j _ ↦ (huw j).2
      omega
  have hdisj_fiber : (W_idx : Set (Fin ℓ → Fin (t + 1))).PairwiseDisjoint fiber := by
    intro w₁ _ w₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    apply hne
    ext j
    exact (hu₁ j).2.symm.trans (hu₂ j).2
  have hcard_fiber : ∀ w ∈ W_idx,
      (fiber w).card = ∏ j : Fin ℓ, zeroSumWeightCount F (r + 1) (w j : ℕ) := by
    intro w _
    let Block : Fin ℓ → Type _ := fun j ↦
      {x : Fin (r + 1) → F // ∑ s : Fin (r + 1), x s = 0 ∧ hammingNorm x = (w j : ℕ)}
    let ψ : fiber w → (∀ j : Fin ℓ, Block j) := fun u j ↦
      ⟨u.1 j, (Finset.mem_filter.mp u.2).2 j⟩
    have hψ_bij : Function.Bijective ψ := by
      refine ⟨fun u₁ u₂ hu ↦ Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun hu j)),
        fun b ↦ ?_⟩
      refine ⟨⟨fun j ↦ (b j).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ (b j).2⟩⟩, ?_⟩
      ext j
      rfl
    calc
      (fiber w).card = Fintype.card (fiber w) := (Fintype.card_coe _).symm
      _ = Fintype.card (∀ j : Fin ℓ, Block j) := Fintype.card_of_bijective hψ_bij
      _ = ∏ j : Fin ℓ, Fintype.card (Block j) := Fintype.card_pi
      _ = ∏ j : Fin ℓ, zeroSumWeightCount F (r + 1) (w j : ℕ) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [zeroSumWeightCount_def, Fintype.card_subtype]
  change (B_W.card : ℚ) = hammingLRCBallVolume (Fintype.card F) r ℓ t
  rw [hBW_eq, Finset.card_biUnion hdisj_fiber, Finset.sum_congr rfl hcard_fiber, Nat.cast_sum,
    hammingLRCBallVolume_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact cast_zeroSumWeightCount_eq_hammingBeta F r (w j : ℕ)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma card_subspaceWeightBall_disjointRepairDual_aux {n r : ℕ}
    (S : Finset (Fin n → F))
    (hS_norm : ∀ h ∈ S, hammingNorm h = r + 1)
    (hS_disj : (S : Set (Fin n → F)).PairwiseDisjoint wordSupport)
    (hS_cov : ∀ i : Fin n, ∃ h ∈ S, h i ≠ 0) :
    let V : LinearCode F (Fin n) := Submodule.euclideanDual (Submodule.span F (S : Set (Fin n → F)))
    S.card = n / (r + 1) ∧
      Module.finrank F V = r * (n / (r + 1)) ∧
      ∀ t : ℕ, ((subspaceWeightBall V t).card : ℚ) =
        hammingLRCBallVolume (Fintype.card F) r (n / (r + 1)) t := by
  intro V
  obtain ⟨eS, equivIdx, hℓ_eq, _, hσ_ne, hσ_zero⟩ :=
    exists_disjointRepairEquiv S hS_norm hS_disj hS_cov
  let h : Fin S.card → (Fin n → F) := fun j ↦ (eS j).1
  let Ψ : (Fin n → F) ≃ₗ[F] (Fin S.card → Fin (r + 1) → F) :=
    disjointRepairLinEquiv h equivIdx hσ_ne
  let W := zeroSumBlocksSubmodule F S.card r
  have hmem_V_iff : ∀ v : Fin n → F, v ∈ V ↔ Ψ v ∈ W := fun v ↦
    mem_disjointRepairDual_iff S eS equivIdx hσ_ne hσ_zero v
  let ΨV : V ≃ₗ[F] W :=
    { toFun := fun v ↦ ⟨Ψ v.1, (hmem_V_iff v.1).mp v.2⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (Ψ.map_add v₁.1 v₂.1)
      map_smul' := fun a v ↦ Subtype.ext (Ψ.map_smul a v.1)
      invFun := fun u ↦
        ⟨Ψ.symm u.1, (hmem_V_iff (Ψ.symm u.1)).mpr (by rw [Ψ.apply_symm_apply]; exact u.2)⟩
      left_inv := fun v ↦ Subtype.ext (Ψ.left_inv v.1)
      right_inv := fun u ↦ Subtype.ext (Ψ.right_inv u.1) }
  refine ⟨hℓ_eq, ?_, ?_⟩
  · rw [ΨV.finrank_eq, finrank_zeroSumBlocksSubmodule, hℓ_eq]
  · intro t
    have hcard_ball : (subspaceWeightBall V t).card =
        ((Finset.univ : Finset (Fin S.card → Fin (r + 1) → F)).filter
          fun u ↦ (∀ j : Fin S.card, ∑ s : Fin (r + 1), u j s = 0) ∧
            ∑ j : Fin S.card, hammingNorm (u j) ≤ t).card := by
      refine Finset.card_bij (fun v _ ↦ Ψ v) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvV, hwt⟩ := mem_subspaceWeightBall.mp hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(hmem_V_iff v).mp hvV, ?_⟩
        rwa [← hammingNorm_disjointRepairLinEquiv h equivIdx hσ_ne v]
      · intro v₁ _ v₂ _ heq
        exact Ψ.injective heq
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨Ψ.symm u, ?_, Ψ.apply_symm_apply u⟩
        rw [mem_subspaceWeightBall]
        refine ⟨(hmem_V_iff (Ψ.symm u)).mpr (by simpa [W, zeroSumBlocksSubmodule] using hu.1), ?_⟩
        rw [hammingNorm_disjointRepairLinEquiv h equivIdx hσ_ne, Ψ.apply_symm_apply]
        exact hu.2
    rw [hcard_ball, card_zeroSumBlocks_ball, hℓ_eq]

/-- For any family `S` of dual checks of weight `r + 1` whose supports partition `Fin n`,
the dual space `V = Submodule.euclideanDual (Submodule.span F S)` has `S.card = n / (r + 1)`,
dimension `r * (n / (r + 1))`, and radius-`t` ball volume
`hammingLRCBallVolume (Fintype.card F) r (n / (r + 1)) t`. -/
theorem card_subspaceWeightBall_disjointRepairDual {n r : ℕ}
    (S : Finset (Fin n → F))
    (hS_norm : ∀ h ∈ S, hammingNorm h = r + 1)
    (hS_disj : (S : Set (Fin n → F)).PairwiseDisjoint wordSupport)
    (hS_cov : ∀ i : Fin n, ∃ h ∈ S, h i ≠ 0) :
    let V : LinearCode F (Fin n) := Submodule.euclideanDual (Submodule.span F (S : Set (Fin n → F)))
    S.card = n / (r + 1) ∧
      Module.finrank F V = r * (n / (r + 1)) ∧
      ∀ t : ℕ, ((subspaceWeightBall V t).card : ℚ) =
        hammingLRCBallVolume (Fintype.card F) r (n / (r + 1)) t :=
  card_subspaceWeightBall_disjointRepairDual_aux S hS_norm hS_disj hS_cov

/-- **Wang–Zhang–Lin Hamming-type bound** (product form): for any `F`-linear code
`C : LinearCode F (Fin n)` with disjoint local repair groups of locality `r`,
$$|F|^{\dim_F(C)} \cdot \sum_{0 \le i_1 + \dots + i_\ell \le \lfloor(d-1)/2\rfloor}
\prod_{j=1}^{\ell} \beta(r, i_j) \le |F|^{r \lfloor n / (r + 1) \rfloor}.$$ -/
theorem hamming_lrc_sphere_packing_bound {n r : ℕ} {C : LinearCode F (Fin n)}
    (hloc : HasDisjointRepairGroups C r) :
    ((Fintype.card F : ℚ) ^ Module.finrank F C) *
        hammingLRCBallVolume (Fintype.card F) r (n / (r + 1))
          (((C : Set (Fin n → F)).hammingMinDist - 1) / 2) ≤
      (Fintype.card F : ℚ) ^ (r * (n / (r + 1))) := by
  obtain ⟨S, hS, hdisj, hcov⟩ := hasDisjointRepairGroups_iff.mp hloc
  let V : LinearCode F (Fin n) := Submodule.euclideanDual (Submodule.span F (S : Set (Fin n → F)))
  have hCV : C ≤ V := by
    intro c hc
    rw [Submodule.mem_euclideanDual]
    intro x hx
    refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by simp [add_dotProduct, ha, hb])
      (fun a y _ hy ↦ by simp [smul_dotProduct, hy]) hx
    have hg_dual := (hS g hg).1
    rw [Submodule.mem_euclideanDual] at hg_dual
    rw [dotProduct_comm]
    exact hg_dual c hc
  obtain ⟨_, hfinV, hballV⟩ := card_subspaceWeightBall_disjointRepairDual S
    (fun h hh ↦ (hS h hh).2) hdisj hcov
  have hsp : ((Fintype.card F : ℚ) ^ Module.finrank F C) *
      ((subspaceWeightBall V (((C : Set (Fin n → F)).hammingMinDist - 1) / 2)).card : ℚ) ≤
      (Fintype.card F : ℚ) ^ Module.finrank F V := by
    exact_mod_cast subspace_sphere_packing_bound_minDist hCV
  rw [hfinV, hballV] at hsp
  exact hsp

/-- **Wang–Zhang–Lin Hamming-type bound** (rational division form): for any `F`-linear code
`C : LinearCode F (Fin n)` with disjoint local repair groups of locality `r`,
$$|F|^{\dim_F(C)} \le \frac{|F|^{r \lfloor n / (r + 1) \rfloor}}
{\sum_{0 \le i_1 + \dots + i_\ell \le \lfloor(d-1)/2\rfloor} \prod_{j=1}^{\ell} \beta(r, i_j)}.$$ -/
theorem hamming_lrc_sphere_packing_bound_div {n r : ℕ} {C : LinearCode F (Fin n)}
    (hloc : HasDisjointRepairGroups C r) :
    (Fintype.card F : ℚ) ^ Module.finrank F C ≤
      (Fintype.card F : ℚ) ^ (r * (n / (r + 1))) /
        hammingLRCBallVolume (Fintype.card F) r (n / (r + 1))
          (((C : Set (Fin n → F)).hammingMinDist - 1) / 2) := by
  rw [le_div_iff₀ (hammingLRCBallVolume_card_pos F r (n / (r + 1)) _)]
  exact hamming_lrc_sphere_packing_bound hloc

end DisjointRepairGroupBound

/-! ### Distance-5/6 Specialization and Perfect LRCs -/

section DistanceFiveSixAndPerfect

/-- Explicit evaluation of `hammingLRCBallVolume q r ℓ 2` for `0 < q`:
because `hammingBeta q r 1 = 0`, only the all-zero weight vector and single-block weight-`2`
vectors contribute, giving $1 + \ell \frac{(r + 1)r}{2}(q - 1)$. -/
theorem hammingLRCBallVolume_two_eq {q : ℕ} (hq : 0 < q) (r ℓ : ℕ) :
    hammingLRCBallVolume q r ℓ 2 =
      1 + (ℓ : ℚ) * (((r : ℚ) + 1) * (r : ℚ) / 2) * ((q : ℚ) - 1) := by
  let W := (Finset.univ : Finset (Fin ℓ → Fin 3)).filter fun w ↦ ∑ j : Fin ℓ, (w j : ℕ) ≤ 2
  let W₀ : Finset (Fin ℓ → Fin 3) :=
    {0} ∪ Finset.univ.image fun j₀ : Fin ℓ ↦ (Pi.single j₀ 2 : Fin ℓ → Fin 3)
  have hsum_eq : ∑ w ∈ W, ∏ j : Fin ℓ, hammingBeta q r (w j : ℕ) =
      ∑ w ∈ W₀, ∏ j : Fin ℓ, hammingBeta q r (w j : ℕ) := by
    refine (Finset.sum_subset (fun w hw ↦ ?_) (fun w hw hnot ↦ ?_)).symm
    · simp only [W₀, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hw
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | ⟨j₀, rfl⟩
      · simp
      · have hsum_single :
            ∑ j : Fin ℓ, ((Pi.single j₀ (2 : Fin 3) : Fin ℓ → Fin 3) j : ℕ) = 2 := by
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hj
            simp [Pi.single_eq_of_ne hj]
          · intro hj
            exact absurd (Finset.mem_univ j₀) hj
        omega
    · simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hex_one : ∃ j : Fin ℓ, w j = 1 := by
        by_contra hno_one
        push Not at hno_one
        have h02 : ∀ j : Fin ℓ, w j = 0 ∨ w j = 2 := fun j ↦ by
          have hj_lt : (w j : ℕ) < 3 := (w j).2
          have hj_ne1 : (w j : ℕ) ≠ 1 := fun h1 ↦ hno_one j (Fin.ext h1)
          have hval : (w j : ℕ) = 0 ∨ (w j : ℕ) = 2 := by omega
          rcases hval with h0 | h2
          · exact .inl (Fin.ext h0)
          · exact .inr (Fin.ext h2)
        have hnz_card : (Finset.univ.filter fun j : Fin ℓ ↦ w j ≠ 0).card ≤ 1 := by
          by_contra hgt
          push Not at hgt
          obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp hgt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have hw₁ : (w j₁ : ℕ) = 2 := by
            rcases h02 j₁ with h0 | h2
            · exact absurd h0 hj₁
            · simp [h2]
          have hw₂ : (w j₂ : ℕ) = 2 := by
            rcases h02 j₂ with h0 | h2
            · exact absurd h0 hj₂
            · simp [h2]
          have hsub : ({j₁, j₂} : Finset (Fin ℓ)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun j : Fin ℓ ↦ (w j : ℕ)) hsub fun _ _ _ ↦ Nat.zero_le _
          rw [Finset.sum_pair hj12, hw₁, hw₂] at hle
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnz_card with hcard0 | hcard1
        · apply hnot
          simp only [W₀, Finset.mem_union, Finset.mem_singleton]
          left
          ext j
          by_contra hj_ne
          have hj_ne' : w j ≠ 0 := fun h0 ↦ hj_ne (congrArg Fin.val h0)
          have hmem : j ∈ Finset.univ.filter fun j : Fin ℓ ↦ w j ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne'⟩
          have hpos := Finset.card_pos.mpr ⟨j, hmem⟩
          omega
        · obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hcard1
          apply hnot
          simp only [W₀, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and]
          right
          refine ⟨j₀, ?_⟩
          ext j
          by_cases hj : j = j₀
          · subst hj
            have hmem : j ∈ ({j} : Finset (Fin ℓ)) := Finset.mem_singleton_self j
            rw [← hj₀_eq, Finset.mem_filter] at hmem
            rcases h02 j with h0 | h2
            · exact absurd h0 hmem.2
            · simp [h2]
          · have hnot_mem : j ∉ ({j₀} : Finset (Fin ℓ)) := Finset.notMem_singleton.mpr hj
            rw [← hj₀_eq, Finset.mem_filter] at hnot_mem
            have hwj0 : w j = 0 := by
              by_contra hnz
              exact hnot_mem ⟨Finset.mem_univ j, hnz⟩
            simp [Pi.single_eq_of_ne hj, hwj0]
      obtain ⟨j₁, hj₁⟩ := hex_one
      exact Finset.prod_eq_zero (Finset.mem_univ j₁) (by simp [hj₁])
  have hdisj : Disjoint ({0} : Finset (Fin ℓ → Fin 3))
      (Finset.univ.image fun j₀ : Fin ℓ ↦ (Pi.single j₀ 2 : Fin ℓ → Fin 3)) := by
    rw [Finset.disjoint_left]
    intro w hw0 hwimg
    rw [Finset.mem_singleton] at hw0
    rcases Finset.mem_image.mp hwimg with ⟨j₀, _, hj₀⟩
    have hval := congrFun (hj₀.trans hw0) j₀
    simp at hval
  have hinj_single : Set.InjOn (fun j₀ : Fin ℓ ↦ (Pi.single j₀ 2 : Fin ℓ → Fin 3))
      (Finset.univ : Finset (Fin ℓ)) := by
    intro j₁ _ j₂ _ heq
    by_contra hj12
    have hval := congrFun heq j₁
    simp [Pi.single_eq_of_ne hj12] at hval
  rw [hammingLRCBallVolume_def, hsum_eq, Finset.sum_union hdisj, Finset.sum_singleton,
    Finset.sum_image hinj_single]
  have h0_term : (∏ j : Fin ℓ, hammingBeta q r ((0 : Fin ℓ → Fin 3) j : ℕ)) = 1 := by
    simp [hammingBeta_zero hq r]
  have hsingle_term : ∀ j₀ : Fin ℓ,
      (∏ j : Fin ℓ, hammingBeta q r ((Pi.single j₀ (2 : Fin 3) : Fin ℓ → Fin 3) j : ℕ)) =
        (((r : ℚ) + 1) * (r : ℚ) / 2) * ((q : ℚ) - 1) := by
    intro j₀
    rw [Finset.prod_eq_single j₀]
    · simp [hammingBeta_two_eq_half hq r]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj, hammingBeta_zero hq r]
    · intro hj
      exact absurd (Finset.mem_univ j₀) hj
  rw [h0_term, Finset.sum_congr rfl fun j₀ _ ↦ hsingle_term j₀, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- When `n = ℓ * (r + 1)` and `0 < q`, `hammingLRCBallVolume q r ℓ 2` simplifies to
$\frac{rn}{2}(q - 1) + 1$. -/
theorem hammingLRCBallVolume_two_eq_of_mul {q r ℓ : ℕ} (hq : 0 < q) :
    hammingLRCBallVolume q r ℓ 2 =
      ((r : ℚ) * ((ℓ * (r + 1) : ℕ) : ℚ) / 2) * ((q : ℚ) - 1) + 1 := by
  rw [hammingLRCBallVolume_two_eq hq r ℓ]
  push_cast
  ring

/-- Natural-number denominator $\frac{rn}{2}(q - 1) + 1$ appearing in the distance-$5$ and
distance-$6$ Hamming-type bound for locally repairable codes. -/
def hammingLRCDistFiveSixDenom (q n r : ℕ) : ℕ :=
  r * n * (q - 1) / 2 + 1

/-- Definitional expansion of `hammingLRCDistFiveSixDenom`. -/
theorem hammingLRCDistFiveSixDenom_def (q n r : ℕ) :
    hammingLRCDistFiveSixDenom q n r = r * n * (q - 1) / 2 + 1 := by
  rfl

/-- Whenever `r + 1 ∣ n`, `2` divides `r * n * (q - 1)`. -/
theorem two_dvd_mul_mul_sub_one_of_add_one_dvd {q n r : ℕ} (hdvd : r + 1 ∣ n) :
    2 ∣ r * n * (q - 1) := by
  obtain ⟨ℓ, rfl⟩ := hdvd
  have h2 : 2 ∣ r * (r + 1) := by
    rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  obtain ⟨m, hm⟩ := h2
  exact ⟨m * ℓ * (q - 1), by calc
    r * ((r + 1) * ℓ) * (q - 1) = r * (r + 1) * ℓ * (q - 1) := by ring
    _ = 2 * m * ℓ * (q - 1) := by rw [hm]
    _ = 2 * (m * ℓ * (q - 1)) := by ring⟩

/-- When `1 ≤ q` and `r + 1 ∣ n`, the rational cast of `hammingLRCDistFiveSixDenom q n r` equals
`hammingLRCBallVolume q r (n / (r + 1)) 2` and $\frac{rn}{2}(q - 1) + 1$. -/
theorem cast_hammingLRCDistFiveSixDenom_eq_ballVolume {q n r : ℕ} (hq : 1 ≤ q)
    (hdvd : r + 1 ∣ n) :
    (hammingLRCDistFiveSixDenom q n r : ℚ) = hammingLRCBallVolume q r (n / (r + 1)) 2 := by
  have hdvd2 := two_dvd_mul_mul_sub_one_of_add_one_dvd (q := q) hdvd
  rw [hammingLRCDistFiveSixDenom_def, Nat.cast_add, Nat.cast_one,
    Nat.cast_div hdvd2 (by norm_num)]
  push_cast [Nat.cast_sub hq]
  obtain ⟨ℓ, rfl⟩ := hdvd
  have hdiv : (r + 1) * ℓ / (r + 1) = ℓ := Nat.mul_div_right ℓ (Nat.succ_pos r)
  rw [hdiv, hammingLRCBallVolume_two_eq (by omega : 0 < q) r ℓ]
  push_cast
  ring

/-- **Distance-$5$ and distance-$6$ Hamming-type bound** (natural-number product form): for any
`F`-linear code `C : LinearCode F (Fin n)` with disjoint local repair groups of locality `r` and
minimum Hamming distance `5` or `6`,
$$|F|^{\dim_F(C)} \cdot \left(\frac{rn}{2}(|F| - 1) + 1\right) \le |F|^{\frac{rn}{r + 1}}.$$ -/
theorem hamming_lrc_bound_dist_five_or_six {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} {C : LinearCode F (Fin n)}
    (hloc : HasDisjointRepairGroups C r)
    (hd : (C : Set (Fin n → F)).hammingMinDist = 5 ∨
      (C : Set (Fin n → F)).hammingMinDist = 6) :
    Fintype.card F ^ Module.finrank F C * hammingLRCDistFiveSixDenom (Fintype.card F) n r ≤
      Fintype.card F ^ (r * (n / (r + 1))) := by
  have hdvd : r + 1 ∣ n := by
    simpa [Fintype.card_fin] using hloc.add_one_dvd_card
  have hrad : ((C : Set (Fin n → F)).hammingMinDist - 1) / 2 = 2 := by
    rcases hd with h5 | h6
    · rw [h5]
    · rw [h6]
  have hmain := hamming_lrc_sphere_packing_bound hloc
  rw [hrad, ← cast_hammingLRCDistFiveSixDenom_eq_ballVolume Fintype.card_pos hdvd] at hmain
  exact_mod_cast hmain

/-- **Distance-$5$ and distance-$6$ Hamming-type bound** (rational division form): for any
`F`-linear code `C : LinearCode F (Fin n)` with disjoint local repair groups of locality `r` and
minimum Hamming distance `5` or `6`,
$$|F|^{\dim_F(C)} \le \frac{|F|^{\frac{rn}{r + 1}}}{\frac{rn}{2}(|F| - 1) + 1}.$$ -/
theorem hamming_lrc_bound_dist_five_or_six_div {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} {C : LinearCode F (Fin n)}
    (hloc : HasDisjointRepairGroups C r)
    (hd : (C : Set (Fin n → F)).hammingMinDist = 5 ∨
      (C : Set (Fin n → F)).hammingMinDist = 6) :
    (Fintype.card F : ℚ) ^ Module.finrank F C ≤
      (Fintype.card F : ℚ) ^ (r * (n / (r + 1))) /
        (((r : ℚ) * (n : ℚ) / 2) * ((Fintype.card F : ℚ) - 1) + 1) := by
  have hdvd : r + 1 ∣ n := by
    simpa [Fintype.card_fin] using hloc.add_one_dvd_card
  have hnat := hamming_lrc_bound_dist_five_or_six hloc hd
  have hcast : ((Fintype.card F : ℚ) ^ Module.finrank F C) *
      (hammingLRCDistFiveSixDenom (Fintype.card F) n r : ℚ) ≤
      (Fintype.card F : ℚ) ^ (r * (n / (r + 1))) := by
    exact_mod_cast hnat
  have hdenom_eq : (hammingLRCDistFiveSixDenom (Fintype.card F) n r : ℚ) =
      ((r : ℚ) * (n : ℚ) / 2) * ((Fintype.card F : ℚ) - 1) + 1 := by
    have hdvd2 := two_dvd_mul_mul_sub_one_of_add_one_dvd (q := Fintype.card F) hdvd
    rw [hammingLRCDistFiveSixDenom_def, Nat.cast_add, Nat.cast_one,
      Nat.cast_div hdvd2 (by norm_num)]
    push_cast [Nat.cast_sub Fintype.card_pos]
    ring
  have hpos : (0 : ℚ) < ((r : ℚ) * (n : ℚ) / 2) * ((Fintype.card F : ℚ) - 1) + 1 := by
    rw [← hdenom_eq]
    exact Nat.cast_pos.mpr (by simp [hammingLRCDistFiveSixDenom_def])
  rw [hdenom_eq] at hcast
  rwa [le_div_iff₀ hpos]

/-- A linear code `C : LinearCode F (Fin n)` of positive dimension is a **perfect LRC** with
disjoint local repair groups of locality `r ≥ 1` if it achieves the Wang–Zhang–Lin Hamming-type
bound with equality. -/
def IsPerfectLRC {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (r : ℕ) : Prop :=
  1 ≤ Module.finrank F C ∧ 1 ≤ r ∧ HasDisjointRepairGroups C r ∧
    ((Fintype.card F : ℚ) ^ Module.finrank F C) *
        hammingLRCBallVolume (Fintype.card F) r (n / (r + 1))
          (((C : Set (Fin n → F)).hammingMinDist - 1) / 2) =
      (Fintype.card F : ℚ) ^ (r * (n / (r + 1)))

/-- Definitional expansion of `IsPerfectLRC`. -/
theorem isPerfectLRC_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (r : ℕ) :
    IsPerfectLRC C r =
      (1 ≤ Module.finrank F C ∧ 1 ≤ r ∧ HasDisjointRepairGroups C r ∧
        ((Fintype.card F : ℚ) ^ Module.finrank F C) *
            hammingLRCBallVolume (Fintype.card F) r (n / (r + 1))
              (((C : Set (Fin n → F)).hammingMinDist - 1) / 2) =
          (Fintype.card F : ℚ) ^ (r * (n / (r + 1)))) := by
  rfl

/-- Logical characterization of `IsPerfectLRC`. -/
@[simp, grind =]
theorem isPerfectLRC_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {C : LinearCode F (Fin n)} {r : ℕ} :
    IsPerfectLRC C r ↔
      1 ≤ Module.finrank F C ∧ 1 ≤ r ∧ HasDisjointRepairGroups C r ∧
        ((Fintype.card F : ℚ) ^ Module.finrank F C) *
            hammingLRCBallVolume (Fintype.card F) r (n / (r + 1))
              (((C : Set (Fin n → F)).hammingMinDist - 1) / 2) =
          (Fintype.card F : ℚ) ^ (r * (n / (r + 1))) :=
  Iff.rfl

/-- Parameter-explicit form of `IsPerfectLRC`: `C` is a perfect `(n, k, d; r)`-LRC if
`Module.finrank F C = k`, `(C : Set (Fin n → F)).hammingMinDist = d`, and `IsPerfectLRC C r`. -/
def IsPerfectLRCAt {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (k d r : ℕ) : Prop :=
  Module.finrank F C = k ∧
    (C : Set (Fin n → F)).hammingMinDist = d ∧
    IsPerfectLRC C r

/-- Definitional expansion of `IsPerfectLRCAt`. -/
theorem isPerfectLRCAt_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (k d r : ℕ) :
    IsPerfectLRCAt C k d r =
      (Module.finrank F C = k ∧
        (C : Set (Fin n → F)).hammingMinDist = d ∧
        IsPerfectLRC C r) := by
  rfl

/-- Logical characterization of `IsPerfectLRCAt`. -/
@[simp, grind =]
theorem isPerfectLRCAt_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {C : LinearCode F (Fin n)} {k d r : ℕ} :
    IsPerfectLRCAt C k d r ↔
      Module.finrank F C = k ∧
        (C : Set (Fin n → F)).hammingMinDist = d ∧
        IsPerfectLRC C r :=
  Iff.rfl

/-- Equivalence between `IsPerfectLRC C r` and achieving equality in the ambient-subspace
sphere-packing bound for the dual subspace `V` of a disjoint repair-group partition. -/
theorem isPerfectLRC_iff_exists_disjoint_repair_subspace_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    {C : LinearCode F (Fin n)} :
    IsPerfectLRC C r ↔
      1 ≤ Module.finrank F C ∧ 1 ≤ r ∧
        ∃ S : Finset (Fin n → F),
          (∀ h ∈ S, h ∈ Submodule.euclideanDual C ∧ hammingNorm h = r + 1) ∧
          (S : Set (Fin n → F)).PairwiseDisjoint wordSupport ∧
          (∀ i : Fin n, ∃ h ∈ S, h i ≠ 0) ∧
          let V : LinearCode F (Fin n) :=
            Submodule.euclideanDual (Submodule.span F (S : Set (Fin n → F)))
          Fintype.card F ^ Module.finrank F C *
              (subspaceWeightBall V (((C : Set (Fin n → F)).hammingMinDist - 1) / 2)).card =
            Fintype.card F ^ Module.finrank F V := by
  rw [isPerfectLRC_iff, hasDisjointRepairGroups_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨⟨S, hS, hdisj, hcov⟩, heq⟩
    refine ⟨S, hS, hdisj, hcov, ?_⟩
    dsimp only
    obtain ⟨_, hfinV, hballV⟩ := card_subspaceWeightBall_disjointRepairDual S
      (fun h hh ↦ (hS h hh).2) hdisj hcov
    have hcast : ((Fintype.card F ^ Module.finrank F C *
        (subspaceWeightBall (Submodule.euclideanDual (Submodule.span F (S : Set (Fin n → F))))
          (((C : Set (Fin n → F)).hammingMinDist - 1) / 2)).card : ℕ) : ℚ) =
        ((Fintype.card F ^ Module.finrank F
          (Submodule.euclideanDual (Submodule.span F (S : Set (Fin n → F)))) : ℕ) : ℚ) := by
      push_cast
      rw [hfinV, hballV]
      exact heq
    exact Nat.cast_injective hcast
  · rintro ⟨S, hS, hdisj, hcov, heq⟩
    refine ⟨⟨S, hS, hdisj, hcov⟩, ?_⟩
    dsimp only at heq
    obtain ⟨_, hfinV, hballV⟩ := card_subspaceWeightBall_disjointRepairDual S
      (fun h hh ↦ (hS h hh).2) hdisj hcov
    have hcast : ((Fintype.card F : ℚ) ^ Module.finrank F C) *
        ((subspaceWeightBall (Submodule.euclideanDual (Submodule.span F (S : Set (Fin n → F))))
          (((C : Set (Fin n → F)).hammingMinDist - 1) / 2)).card : ℚ) =
        (Fintype.card F : ℚ) ^ Module.finrank F
          (Submodule.euclideanDual (Submodule.span F (S : Set (Fin n → F)))) := by
      exact_mod_cast heq
    rwa [hfinV, hballV] at hcast

/-- Characterization of perfect `(n, k, 5; r)`-LRCs via the closed distance-$5$ denominator
`hammingLRCDistFiveSixDenom (Fintype.card F) n r`. -/
theorem isPerfectLRCAt_dist_five_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k r : ℕ} {C : LinearCode F (Fin n)} :
    IsPerfectLRCAt C k 5 r ↔
      Module.finrank F C = k ∧
        (C : Set (Fin n → F)).hammingMinDist = 5 ∧
        1 ≤ k ∧ 1 ≤ r ∧ HasDisjointRepairGroups C r ∧
        Fintype.card F ^ k * hammingLRCDistFiveSixDenom (Fintype.card F) n r =
          Fintype.card F ^ (r * (n / (r + 1))) := by
  rw [isPerfectLRCAt_iff, isPerfectLRC_iff]
  constructor
  · rintro ⟨rfl, hd, hk, hr, hloc, heq⟩
    have hdvd : r + 1 ∣ n := by
      simpa [Fintype.card_fin] using hloc.add_one_dvd_card
    rw [hd, show (5 - 1) / 2 = 2 from rfl,
      ← cast_hammingLRCDistFiveSixDenom_eq_ballVolume Fintype.card_pos hdvd] at heq
    exact ⟨rfl, hd, hk, hr, hloc, by exact_mod_cast heq⟩
  · rintro ⟨rfl, hd, hk, hr, hloc, heq⟩
    have hdvd : r + 1 ∣ n := by
      simpa [Fintype.card_fin] using hloc.add_one_dvd_card
    refine ⟨rfl, hd, hk, hr, hloc, ?_⟩
    rw [hd, show (5 - 1) / 2 = 2 from rfl,
      ← cast_hammingLRCDistFiveSixDenom_eq_ballVolume Fintype.card_pos hdvd]
    exact_mod_cast heq

/-- Characterization of perfect `(n, k, 6; r)`-LRCs via the closed distance-$6$ denominator
`hammingLRCDistFiveSixDenom (Fintype.card F) n r`. -/
theorem isPerfectLRCAt_dist_six_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k r : ℕ} {C : LinearCode F (Fin n)} :
    IsPerfectLRCAt C k 6 r ↔
      Module.finrank F C = k ∧
        (C : Set (Fin n → F)).hammingMinDist = 6 ∧
        1 ≤ k ∧ 1 ≤ r ∧ HasDisjointRepairGroups C r ∧
        Fintype.card F ^ k * hammingLRCDistFiveSixDenom (Fintype.card F) n r =
          Fintype.card F ^ (r * (n / (r + 1))) := by
  rw [isPerfectLRCAt_iff, isPerfectLRC_iff]
  constructor
  · rintro ⟨rfl, hd, hk, hr, hloc, heq⟩
    have hdvd : r + 1 ∣ n := by
      simpa [Fintype.card_fin] using hloc.add_one_dvd_card
    rw [hd, show (6 - 1) / 2 = 2 from rfl,
      ← cast_hammingLRCDistFiveSixDenom_eq_ballVolume Fintype.card_pos hdvd] at heq
    exact ⟨rfl, hd, hk, hr, hloc, by exact_mod_cast heq⟩
  · rintro ⟨rfl, hd, hk, hr, hloc, heq⟩
    have hdvd : r + 1 ∣ n := by
      simpa [Fintype.card_fin] using hloc.add_one_dvd_card
    refine ⟨rfl, hd, hk, hr, hloc, ?_⟩
    rw [hd, show (6 - 1) / 2 = 2 from rfl,
      ← cast_hammingLRCDistFiveSixDenom_eq_ballVolume Fintype.card_pos hdvd]
    exact_mod_cast heq

end DistanceFiveSixAndPerfect

end Papers.arxiv_2303_06287
