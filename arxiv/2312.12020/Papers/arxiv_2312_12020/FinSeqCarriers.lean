module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q. M. Danish Lohani, Ashutosh Tiwari, Mohd
   Shoaib Khan, "Spatial Metric Space for Pattern Recognition Problems", arXiv:2312.12020,
   https://arxiv.org/abs/2312.12020. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_12020/README.md.
-/

public import Papers.arxiv_2312_12020.Defs
public import Papers.arxiv_2312_12020.DifferenceOperators

/-!
# Multivalued Bounded Variation and Finite-Support AIFS Carriers (`arXiv:2312.12020`, Section 3.2)

This module formalizes the sequence-space carriers introduced in Section 3.2 of Q. M. Danish Lohani,
Ashutosh Tiwari, and Mohd Shoaib Khan, *Spatial Metric Space for Pattern Recognition Problems*
(`arXiv:2312.12020`, CC0 1.0):

1. **Axis decompositions and multivalued bounded variation** (`IsMultivaluedAbsBV`): reduction of
   `novelDivDiff` along the membership and non-membership axes to `diffOp`, equivalence of
   `IsMultivaluedAbsBV` with coordinatewise `diffOp` summability, vector-space closure, and
   concrete AIFS membership/non-membership witnesses.
2. **Finite-support sequences** (`FinSupportPairSeq`): real vector space of sequences `PairSeq`
   vanishing at indices `j ≥ k`, all satisfying `IsMultivaluedAbsBV`.
3. **Finite-support AIFS sequences** (`AIFSFinSeq`): sequences supported on `{0, …, k - 1}` taking
   values in the Atanassov simplex, equipped with the pointwise inclusion order, `orderIsoAIFSFin`
   to `IntuitionisticFuzzy.AIFS (Fin k)`, embeddings `toFinSupport`/`toAIFS`, and `ofList`.

## Main declarations

All declarations live in `Papers.arxiv_2312_12020`:
- `novelDivDiff_fst_zero`, `novelDivDiff_zero_snd`, `novelDivDiff_eq_fst_zero_add_zero_snd`.
- `IsMultivaluedAbsBV`, `isMultivaluedAbsBV_iff`, `isMultivaluedAbsBV_iff_diffOp_summable`,
  `isMultivaluedAbsBV_zero`, `IsMultivaluedAbsBV.add`, `IsMultivaluedAbsBV.neg`,
  `IsMultivaluedAbsBV.sub`, `IsMultivaluedAbsBV.smul`, `exists_aifs_isMultivaluedAbsBV`,
  `exists_aifs_not_isMultivaluedAbsBV`.
- `FinSupportPairSeq`, `FinSupportPairSeq.isMultivaluedAbsBV`.
- `AIFSFinSeq`, `AIFSFinSeq.compl`, `AIFSFinSeq.toFinSupport`, `AIFSFinSeq.ofFinSupport`,
  `AIFSFinSeq.toAIFS`, `AIFSFinSeq.toAIFSFin`, `AIFSFinSeq.ofAIFSFin`, `AIFSFinSeq.orderIsoAIFSFin`,
  `AIFSFinSeq.ofList`.

## Source correspondence

All citations refer to Section 3.2 of `main.tex`
(`arXiv:2312.12020`), under `Papers.arxiv_2312_12020`:
- Definition of multivalued absolutely summable bounded variation (lines 567–580):
  `IsMultivaluedAbsBV`, `isMultivaluedAbsBV_iff_diffOp_summable`,
  `exists_aifs_isMultivaluedAbsBV`, `exists_aifs_not_isMultivaluedAbsBV`.
- Finite-support sequence collection `y̲^k` (Theorem 3.3, lines 583–585; Theorem 3.5, line 947):
  `FinSupportPairSeq`, `AIFSFinSeq`, `AIFSFinSeq.orderIsoAIFSFin`.

## Formalization Notes

In line 584, `μ_{j+1}, ν_{j+1} = 0, ∀ j > k` is paired with `μ_j^e, ν_j^e = 0` for `j > k` in
Theorem 3.5 (line 947) and metrics summing only over `{1, …, k}`, so vanishing past `k` (`j ≥ k`
in 0-indexed Lean) is required for separation of points.
-/

@[expose] public section

namespace Papers.arxiv_2312_12020

/-! ### 1. Multivalued Absolutely Summable Bounded Variation -/

section MultivaluedAbsBV

/-- Along the membership axis `j ↦ ((y j).1, 0)`, `novelDivDiff` equals `diffOp` on `j ↦ (y j).1`.
-/
theorem novelDivDiff_fst_zero (y : PairSeq) (k : ℕ) :
    novelDivDiff (fun j ↦ ((y j).1, (0 : ℝ))) k = diffOp (fun j ↦ (y j).1) k := by
  rw [novelDivDiff_eq_diffOp_sub]; change diffOp (fun j ↦ (y j).1) k - diffOp (0 : ℕ → ℝ) k = _
  rw [diffOp_zero, Pi.zero_apply, sub_zero]

/-- Along the non-membership axis `j ↦ (0, (y j).2)`, `novelDivDiff` equals `-diffOp` on
`j ↦ (y j).2`. -/
theorem novelDivDiff_zero_snd (y : PairSeq) (k : ℕ) :
    novelDivDiff (fun j ↦ ((0 : ℝ), (y j).2)) k = -diffOp (fun j ↦ (y j).2) k := by
  rw [novelDivDiff_eq_diffOp_sub]; change diffOp (0 : ℕ → ℝ) k - diffOp (fun j ↦ (y j).2) k = _
  rw [diffOp_zero, Pi.zero_apply, zero_sub]

/-- Decomposition of `novelDivDiff y` into its membership-axis and non-membership-axis parts. -/
theorem novelDivDiff_eq_fst_zero_add_zero_snd (y : PairSeq) (k : ℕ) :
    novelDivDiff y k =
      novelDivDiff (fun j ↦ ((y j).1, 0)) k + novelDivDiff (fun j ↦ (0, (y j).2)) k := by
  rw [novelDivDiff_eq_diffOp_sub, novelDivDiff_fst_zero, novelDivDiff_zero_snd, sub_eq_add_neg]

/-- Multivalued absolutely summable bounded variation on `PairSeq`. -/
def IsMultivaluedAbsBV (y : PairSeq) : Prop :=
  Summable (fun k ↦ |novelDivDiff (fun j ↦ ((y j).1, 0)) k|) ∧
    Summable (fun k ↦ |novelDivDiff y k|)

@[simp, grind =] lemma isMultivaluedAbsBV_iff (y : PairSeq) :
    IsMultivaluedAbsBV y ↔
      Summable (fun k ↦ |novelDivDiff (fun j ↦ ((y j).1, 0)) k|) ∧
        Summable (fun k ↦ |novelDivDiff y k|) := Iff.rfl

/-- `IsMultivaluedAbsBV y` holds iff `diffOp` is absolutely summable on both coordinates of `y`. -/
theorem isMultivaluedAbsBV_iff_diffOp_summable (y : PairSeq) :
    IsMultivaluedAbsBV y ↔
      Summable (fun k ↦ |diffOp (fun j ↦ (y j).1) k|) ∧
        Summable (fun k ↦ |diffOp (fun j ↦ (y j).2) k|) := by
  rw [isMultivaluedAbsBV_iff]; simp_rw [novelDivDiff_fst_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (h1.add h2)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (h1.add h2)⟩⟩
  · have hsub : diffOp (fun j ↦ (y j).2) k = diffOp (fun j ↦ (y j).1) k - novelDivDiff y k := by
      rw [novelDivDiff_eq_diffOp_sub]; ring
    rw [hsub]; exact abs_sub _ _
  · rw [novelDivDiff_eq_diffOp_sub]; exact abs_sub _ _

/-- The zero sequence has multivalued absolutely summable bounded variation. -/
theorem isMultivaluedAbsBV_zero : IsMultivaluedAbsBV 0 := by
  rw [isMultivaluedAbsBV_iff_diffOp_summable]
  change Summable (fun k ↦ |diffOp (0 : ℕ → ℝ) k|) ∧ Summable (fun k ↦ |diffOp (0 : ℕ → ℝ) k|)
  simp only [diffOp_zero, Pi.zero_apply, abs_zero]; exact ⟨summable_zero, summable_zero⟩

/-- Pointwise addition preserves `IsMultivaluedAbsBV`. -/
theorem IsMultivaluedAbsBV.add {y x : PairSeq}
    (hy : IsMultivaluedAbsBV y) (hx : IsMultivaluedAbsBV x) : IsMultivaluedAbsBV (y + x) := by
  rw [isMultivaluedAbsBV_iff_diffOp_summable] at hy hx ⊢
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hy.1.add hx.1),
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hy.2.add hx.2)⟩
  · change |diffOp ((fun j ↦ (y j).1) + (fun j ↦ (x j).1)) k| ≤ _
    rw [diffOp_add, Pi.add_apply]; exact abs_add_le _ _
  · change |diffOp ((fun j ↦ (y j).2) + (fun j ↦ (x j).2)) k| ≤ _
    rw [diffOp_add, Pi.add_apply]; exact abs_add_le _ _

/-- Pointwise negation preserves `IsMultivaluedAbsBV`. -/
theorem IsMultivaluedAbsBV.neg {y : PairSeq} (hy : IsMultivaluedAbsBV y) :
    IsMultivaluedAbsBV (-y) := by
  rw [isMultivaluedAbsBV_iff_diffOp_summable] at hy ⊢; refine ⟨?_, ?_⟩
  · change Summable (fun k ↦ |diffOp (-(fun j ↦ (y j).1)) k|)
    simp only [diffOp_neg, Pi.neg_apply, abs_neg]; exact hy.1
  · change Summable (fun k ↦ |diffOp (-(fun j ↦ (y j).2)) k|)
    simp only [diffOp_neg, Pi.neg_apply, abs_neg]; exact hy.2

/-- Pointwise subtraction preserves `IsMultivaluedAbsBV`. -/
theorem IsMultivaluedAbsBV.sub {y x : PairSeq}
    (hy : IsMultivaluedAbsBV y) (hx : IsMultivaluedAbsBV x) : IsMultivaluedAbsBV (y - x) :=
  sub_eq_add_neg y x ▸ hy.add hx.neg

/-- Scalar multiplication preserves `IsMultivaluedAbsBV`. -/
theorem IsMultivaluedAbsBV.smul {y : PairSeq} (r : ℝ) (hy : IsMultivaluedAbsBV y) :
    IsMultivaluedAbsBV (r • y) := by
  rw [isMultivaluedAbsBV_iff_diffOp_summable] at hy ⊢; refine ⟨?_, ?_⟩
  · change Summable (fun k ↦ |diffOp (r • (fun j ↦ (y j).1)) k|)
    simp only [diffOp_smul, Pi.smul_apply, smul_eq_mul, abs_mul]; exact hy.1.mul_left |r|
  · change Summable (fun k ↦ |diffOp (r • (fun j ↦ (y j).2)) k|)
    simp only [diffOp_smul, Pi.smul_apply, smul_eq_mul, abs_mul]; exact hy.2.mul_left |r|

/-- Positive AIFS witness: there exists a nonzero AIFS sequence satisfying `IsMultivaluedAbsBV`. -/
theorem exists_aifs_isMultivaluedAbsBV :
    ∃ A : IntuitionisticFuzzy.AIFS ℕ, toPairSeq A ≠ 0 ∧ IsMultivaluedAbsBV (toPairSeq A) := by
  let A : IntuitionisticFuzzy.AIFS ℕ :=
    { mem := fun k ↦ if k = 0 then 1 else 0, nonMem := fun _ ↦ 0
      mem_nonneg := fun _ ↦ by split_ifs <;> norm_num, nonMem_nonneg := fun _ ↦ le_refl 0
      mem_add_nonMem_le_one := fun _ ↦ by split_ifs <;> norm_num }
  refine ⟨A, fun h0 ↦ ?_, ?_⟩
  · have h := congr_arg Prod.fst (congr_fun h0 0)
    simp only [toPairSeq_apply, Pi.zero_apply, Prod.fst_zero, A, ↓reduceIte] at h; norm_num at h
  · rw [isMultivaluedAbsBV_iff_diffOp_summable]
    refine ⟨summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases k with _ | _ | k
      · exact False.elim (hk.1 rfl)
      · exact False.elim (hk.2 rfl)
      · simp [diffOp_succ_idx, toPairSeq_apply, A]
    · change Summable (fun k ↦ |diffOp (0 : ℕ → ℝ) k|)
      simp only [diffOp_zero, Pi.zero_apply, abs_zero]; exact summable_zero

/-- Negative AIFS witness: the alternating `(1, 0), (0, 1)` sequence fails `IsMultivaluedAbsBV`. -/
theorem exists_aifs_not_isMultivaluedAbsBV :
    ∃ A : IntuitionisticFuzzy.AIFS ℕ, ¬ IsMultivaluedAbsBV (toPairSeq A) := by
  let A : IntuitionisticFuzzy.AIFS ℕ :=
    { mem := fun k ↦ if Even k then 1 else 0, nonMem := fun k ↦ if Even k then 0 else 1
      mem_nonneg := fun _ ↦ by split_ifs <;> norm_num
      nonMem_nonneg := fun _ ↦ by split_ifs <;> norm_num
      mem_add_nonMem_le_one := fun _ ↦ by split_ifs <;> norm_num }
  refine ⟨A, fun hBV ↦ ?_⟩
  have h1 := ((isMultivaluedAbsBV_iff_diffOp_summable (toPairSeq A)).mp hBV).1
  have hconst : (fun k ↦ |diffOp (fun j ↦ (toPairSeq A j).1) k|) = fun _ ↦ (1 : ℝ) := by
    funext k; rcases k with _ | k
    · simp [diffOp_zero_idx, toPairSeq_apply, A]
    · simp only [diffOp_succ_idx, toPairSeq_apply, A]
      rcases Nat.even_or_odd k with hk | hk
      · simp [hk, Nat.even_add_one.not.mpr (not_not.mpr hk)]
      · have hk0 : ¬ Even k := Nat.not_even_iff_odd.mpr hk
        simp [hk0, Nat.even_add_one.mpr hk0]
  have ht := h1.tendsto_atTop_zero; rw [hconst] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end MultivaluedAbsBV

/-! ### 2. Finite-Support Two-Dimensional Sequences and Finite AIFS Sequences -/

/-- The real vector space of two-dimensional sequences `y : PairSeq` vanishing for all `j ≥ k`. -/
structure FinSupportPairSeq (k : ℕ) where
  /-- The underlying two-dimensional real sequence `ℕ → ℝ × ℝ`. -/
  toFun : PairSeq
  /-- Vanishing of the sequence at all indices `j ≥ k`. -/
  support_zero : ∀ j ≥ k, toFun j = 0

attribute [coe] FinSupportPairSeq.toFun

namespace FinSupportPairSeq

variable {k : ℕ}

/-- Coercion from `FinSupportPairSeq k` to `ℕ → ℝ × ℝ`. -/
instance instCoeFun : CoeFun (FinSupportPairSeq k) (fun _ ↦ ℕ → ℝ × ℝ) := ⟨toFun⟩

@[simp] lemma mk_apply (f : PairSeq) (hf : ∀ j ≥ k, f j = 0) (j : ℕ) :
    (⟨f, hf⟩ : FinSupportPairSeq k) j = f j := rfl

/-- Pointwise extensionality for `FinSupportPairSeq k`. -/
@[ext] theorem ext {y x : FinSupportPairSeq k} (h : ∀ j, y j = x j) : y = x := by
  cases y; cases x; congr; exact funext h

/-- Extensionality on `{0, …, k - 1}` for `FinSupportPairSeq k`. -/
theorem ext_lt {y x : FinSupportPairSeq k} (h : ∀ j < k, y j = x j) : y = x :=
  ext fun j ↦ if hj : j < k then h j hj else by
    rw [y.support_zero j (not_lt.mp hj), x.support_zero j (not_lt.mp hj)]

/-- Every `y : FinSupportPairSeq k` vanishes at indices `j ≥ k`. -/
theorem apply_eq_zero_of_le (y : FinSupportPairSeq k) {j : ℕ} (hj : k ≤ j) : y j = 0 :=
  y.support_zero j hj

/-- Zero element of `FinSupportPairSeq k`. -/
instance instZero : Zero (FinSupportPairSeq k) := ⟨⟨0, fun _ _ ↦ rfl⟩⟩
/-- Pointwise addition on `FinSupportPairSeq k`. -/
instance instAdd : Add (FinSupportPairSeq k) := ⟨fun y x ↦ ⟨y.toFun + x.toFun, fun j hj ↦ by
  change y j + x j = 0; rw [y.support_zero j hj, x.support_zero j hj, add_zero]⟩⟩
/-- Pointwise negation on `FinSupportPairSeq k`. -/
instance instNeg : Neg (FinSupportPairSeq k) := ⟨fun y ↦ ⟨-y.toFun, fun j hj ↦ by
  change -y j = 0; rw [y.support_zero j hj, neg_zero]⟩⟩
/-- Pointwise subtraction on `FinSupportPairSeq k`. -/
instance instSub : Sub (FinSupportPairSeq k) := ⟨fun y x ↦ ⟨y.toFun - x.toFun, fun j hj ↦ by
  change y j - x j = 0; rw [y.support_zero j hj, x.support_zero j hj, sub_self]⟩⟩
/-- Scalar multiplication by `ℕ` on `FinSupportPairSeq k`. -/
instance instSMulNat : SMul ℕ (FinSupportPairSeq k) := ⟨fun n y ↦ ⟨n • y.toFun, fun j hj ↦ by
  change n • y j = 0; rw [y.support_zero j hj, smul_zero]⟩⟩
/-- Scalar multiplication by `ℤ` on `FinSupportPairSeq k`. -/
instance instSMulInt : SMul ℤ (FinSupportPairSeq k) := ⟨fun n y ↦ ⟨n • y.toFun, fun j hj ↦ by
  change n • y j = 0; rw [y.support_zero j hj, smul_zero]⟩⟩
/-- Scalar multiplication by `ℝ` on `FinSupportPairSeq k`. -/
instance instSMulReal : SMul ℝ (FinSupportPairSeq k) := ⟨fun r y ↦ ⟨r • y.toFun, fun j hj ↦ by
  change r • y j = 0; rw [y.support_zero j hj, smul_zero]⟩⟩

@[simp, grind =] lemma zero_apply (j : ℕ) : (0 : FinSupportPairSeq k) j = 0 := rfl
@[simp, grind =] lemma add_apply (y x : FinSupportPairSeq k) (j : ℕ) : (y + x) j = y j + x j := rfl
@[simp, grind =] lemma neg_apply (y : FinSupportPairSeq k) (j : ℕ) : (-y) j = -y j := rfl
@[simp, grind =] lemma sub_apply (y x : FinSupportPairSeq k) (j : ℕ) : (y - x) j = y j - x j := rfl
@[simp, grind =] lemma nsmul_apply (n : ℕ) (y : FinSupportPairSeq k) (j : ℕ) :
    (n • y) j = n • y j := rfl
@[simp, grind =] lemma zsmul_apply (n : ℤ) (y : FinSupportPairSeq k) (j : ℕ) :
    (n • y) j = n • y j := rfl
@[simp, grind =] lemma smul_apply (r : ℝ) (y : FinSupportPairSeq k) (j : ℕ) :
    (r • y) j = r • y j := rfl

/-- Underlying `PairSeq` of `0 : FinSupportPairSeq k` is `0`. -/
theorem coe_zero : ((0 : FinSupportPairSeq k) : PairSeq) = 0 := rfl
/-- Underlying `PairSeq` of `y + x` is `(y : PairSeq) + (x : PairSeq)`. -/
theorem coe_add (y x : FinSupportPairSeq k) :
    ((y + x : FinSupportPairSeq k) : PairSeq) = y + x := rfl
/-- Underlying `PairSeq` of `-y` is `-(y : PairSeq)`. -/
theorem coe_neg (y : FinSupportPairSeq k) : ((-y : FinSupportPairSeq k) : PairSeq) = -y := rfl
/-- Underlying `PairSeq` of `y - x` is `(y : PairSeq) - (x : PairSeq)`. -/
theorem coe_sub (y x : FinSupportPairSeq k) :
    ((y - x : FinSupportPairSeq k) : PairSeq) = y - x := rfl
/-- Underlying `PairSeq` of `r • y` is `r • (y : PairSeq)`. -/
theorem coe_smul (r : ℝ) (y : FinSupportPairSeq k) :
    ((r • y : FinSupportPairSeq k) : PairSeq) = r • (y : PairSeq) := rfl

/-- Default inhabitant `0` of `FinSupportPairSeq k`. -/
instance instInhabited : Inhabited (FinSupportPairSeq k) := ⟨0⟩

/-- Additive commutative group structure on `FinSupportPairSeq k`. -/
instance instAddCommGroup : AddCommGroup (FinSupportPairSeq k) where
  add_assoc a b c := ext fun j ↦ add_assoc (a j) (b j) (c j)
  zero_add a := ext fun j ↦ zero_add (a j)
  add_zero a := ext fun j ↦ add_zero (a j)
  nsmul := (· • ·)
  nsmul_zero a := ext fun j ↦ zero_nsmul (a j)
  nsmul_succ n a := ext fun j ↦ succ_nsmul (a j) n
  zsmul := (· • ·)
  zsmul_zero' a := ext fun j ↦ zero_zsmul (a j)
  zsmul_succ' n a := ext fun j ↦ SubNegMonoid.zsmul_succ' n (a j)
  zsmul_neg' n a := ext fun j ↦ SubNegMonoid.zsmul_neg' n (a j)
  neg_add_cancel a := ext fun j ↦ neg_add_cancel (a j)
  sub_eq_add_neg a b := ext fun j ↦ sub_eq_add_neg (a j) (b j)
  add_comm a b := ext fun j ↦ add_comm (a j) (b j)

/-- Real vector space structure on `FinSupportPairSeq k`. -/
instance instModuleReal : Module ℝ (FinSupportPairSeq k) where
  one_smul a := ext fun j ↦ one_smul ℝ (a j)
  mul_smul r s a := ext fun j ↦ mul_smul r s (a j)
  smul_zero r := ext fun _ ↦ smul_zero r
  smul_add r a b := ext fun j ↦ smul_add r (a j) (b j)
  add_smul r s a := ext fun j ↦ add_smul r s (a j)
  zero_smul a := ext fun j ↦ zero_smul ℝ (a j)

/-- At length `k = 0`, `FinSupportPairSeq 0` is a subsingleton. -/
instance instSubsingletonZero : Subsingleton (FinSupportPairSeq 0) :=
  ⟨fun _ _ ↦ ext_lt fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩

/-- Every `y : FinSupportPairSeq k` has multivalued absolutely summable bounded variation. -/
theorem isMultivaluedAbsBV (y : FinSupportPairSeq k) : IsMultivaluedAbsBV y := by
  rw [isMultivaluedAbsBV_iff_diffOp_summable]
  refine ⟨summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun j hj ↦ ?_,
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun j hj ↦ ?_⟩ <;>
  · rw [Finset.mem_range, not_lt] at hj; rcases j with _ | j
    · omega
    · simp only [diffOp_succ_idx]
      rw [y.support_zero (j + 1) (by omega), y.support_zero j (by omega)]
      simp

end FinSupportPairSeq

/-- The collection `y̲^k` of two-dimensional AIFS sequences supported on `{0, …, k - 1}`. -/
structure AIFSFinSeq (k : ℕ) where
  /-- The underlying two-dimensional real sequence `ℕ → ℝ × ℝ`. -/
  toFun : PairSeq
  /-- Nonnegativity of membership grades on `{0, …, k - 1}`. -/
  fst_nonneg : ∀ j < k, 0 ≤ (toFun j).1
  /-- Nonnegativity of non-membership grades on `{0, …, k - 1}`. -/
  snd_nonneg : ∀ j < k, 0 ≤ (toFun j).2
  /-- Atanassov simplex bound `μ_j + ν_j ≤ 1` on `{0, …, k - 1}`. -/
  fst_add_snd_le_one : ∀ j < k, (toFun j).1 + (toFun j).2 ≤ 1
  /-- Vanishing of both coordinates for all `j ≥ k`. -/
  support_zero : ∀ j ≥ k, toFun j = 0

attribute [coe] AIFSFinSeq.toFun

namespace AIFSFinSeq

variable {k : ℕ}

/-- Coercion from `AIFSFinSeq k` to `ℕ → ℝ × ℝ`. -/
instance instCoeFun : CoeFun (AIFSFinSeq k) (fun _ ↦ ℕ → ℝ × ℝ) := ⟨toFun⟩

@[simp] lemma mk_apply (f : PairSeq) (h1 : ∀ j < k, 0 ≤ (f j).1) (h2 : ∀ j < k, 0 ≤ (f j).2)
    (h3 : ∀ j < k, (f j).1 + (f j).2 ≤ 1) (h4 : ∀ j ≥ k, f j = 0) (j : ℕ) :
    (⟨f, h1, h2, h3, h4⟩ : AIFSFinSeq k) j = f j := rfl

/-- Pointwise extensionality for `AIFSFinSeq k`. -/
@[ext] theorem ext {y x : AIFSFinSeq k} (h : ∀ j, y j = x j) : y = x := by
  cases y; cases x; congr; exact funext h

/-- Extensionality on `{0, …, k - 1}` for `AIFSFinSeq k`. -/
theorem ext_lt {y x : AIFSFinSeq k} (h : ∀ j < k, y j = x j) : y = x :=
  ext fun j ↦ if hj : j < k then h j hj else by
    rw [y.support_zero j (not_lt.mp hj), x.support_zero j (not_lt.mp hj)]

/-- Every `y : AIFSFinSeq k` vanishes at indices `j ≥ k`. -/
theorem apply_eq_zero_of_le (y : AIFSFinSeq k) {j : ℕ} (hj : k ≤ j) : y j = 0 :=
  y.support_zero j hj

/-- Membership coordinates of `y : AIFSFinSeq k` are nonnegative at every `j : ℕ`. -/
theorem fst_nonneg_all (y : AIFSFinSeq k) (j : ℕ) : 0 ≤ (y j).1 :=
  if hj : j < k then y.fst_nonneg j hj else by rw [y.support_zero j (not_lt.mp hj)]; exact le_rfl
/-- Non-membership coordinates of `y : AIFSFinSeq k` are nonnegative at every `j : ℕ`. -/
theorem snd_nonneg_all (y : AIFSFinSeq k) (j : ℕ) : 0 ≤ (y j).2 :=
  if hj : j < k then y.snd_nonneg j hj else by rw [y.support_zero j (not_lt.mp hj)]; exact le_rfl
/-- At every index `j : ℕ`, `(y j).1 + (y j).2 ≤ 1`. -/
theorem fst_add_snd_le_one_all (y : AIFSFinSeq k) (j : ℕ) : (y j).1 + (y j).2 ≤ 1 :=
  if hj : j < k then y.fst_add_snd_le_one j hj else by
    rw [y.support_zero j (not_lt.mp hj)]; norm_num
/-- At every index `j : ℕ`, `(y j).1 ≤ 1`. -/
theorem fst_le_one_all (y : AIFSFinSeq k) (j : ℕ) : (y j).1 ≤ 1 := by
  linarith [y.snd_nonneg_all j, y.fst_add_snd_le_one_all j]
/-- At every index `j : ℕ`, `(y j).2 ≤ 1`. -/
theorem snd_le_one_all (y : AIFSFinSeq k) (j : ℕ) : (y j).2 ≤ 1 := by
  linarith [y.fst_nonneg_all j, y.fst_add_snd_le_one_all j]
/-- At every index `j : ℕ`, `(y j).1 - (y j).2 ∈ Set.Icc (-1) 1`. -/
theorem fst_sub_snd_mem_Icc (y : AIFSFinSeq k) (j : ℕ) :
    (y j).1 - (y j).2 ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [y.fst_nonneg_all j, y.snd_le_one_all j],
    by linarith [y.fst_le_one_all j, y.snd_nonneg_all j]⟩

/-- Zero element `(0, 0)` of `AIFSFinSeq k`. -/
instance instZero : Zero (AIFSFinSeq k) :=
  ⟨⟨0, fun _ _ ↦ le_refl 0, fun _ _ ↦ le_refl 0, fun _ _ ↦ zero_add (0 : ℝ) ▸ zero_le_one,
    fun _ _ ↦ rfl⟩⟩

@[simp, grind =] lemma zero_apply (j : ℕ) : (0 : AIFSFinSeq k) j = 0 := rfl
/-- Default inhabitant `0` of `AIFSFinSeq k`. -/
instance instInhabited : Inhabited (AIFSFinSeq k) := ⟨0⟩
/-- At length `k = 0`, `AIFSFinSeq 0` is a subsingleton. -/
instance instSubsingletonZero : Subsingleton (AIFSFinSeq 0) :=
  ⟨fun _ _ ↦ ext_lt fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩

/-- Coordinate-swapped Atanassov complement `j ↦ ((y j).2, (y j).1)` on `AIFSFinSeq k`. -/
def compl (y : AIFSFinSeq k) : AIFSFinSeq k where
  toFun j := (y j).swap
  fst_nonneg j hj := y.snd_nonneg j hj
  snd_nonneg j hj := y.fst_nonneg j hj
  fst_add_snd_le_one j hj := add_comm (y j).2 (y j).1 ▸ y.fst_add_snd_le_one j hj
  support_zero j hj := by rw [y.support_zero j hj]; rfl

@[simp, grind =] lemma compl_apply (y : AIFSFinSeq k) (j : ℕ) : y.compl j = (y j).swap := rfl
@[simp, grind =] lemma compl_compl (y : AIFSFinSeq k) : y.compl.compl = y :=
  ext fun j ↦ Prod.swap_swap (y j)

/-- Forget the AIFS simplex bounds to view `y : AIFSFinSeq k` as a `FinSupportPairSeq k`. -/
def toFinSupport (y : AIFSFinSeq k) : FinSupportPairSeq k := ⟨y.toFun, y.support_zero⟩
@[simp, grind =] lemma toFinSupport_apply (y : AIFSFinSeq k) (j : ℕ) : y.toFinSupport j = y j := rfl

/-- The forgetful map `toFinSupport : AIFSFinSeq k → FinSupportPairSeq k` is injective. -/
theorem toFinSupport_injective : Function.Injective (toFinSupport (k := k)) :=
  fun _ _ h ↦ ext fun j ↦ congr_arg (fun z : FinSupportPairSeq k ↦ z j) h

@[simp, grind =] lemma toFinSupport_eq_iff {y x : AIFSFinSeq k} :
    y.toFinSupport = x.toFinSupport ↔ y = x := toFinSupport_injective.eq_iff

/-- Every `y : AIFSFinSeq k` has multivalued absolutely summable bounded variation. -/
theorem isMultivaluedAbsBV (y : AIFSFinSeq k) : IsMultivaluedAbsBV y :=
  y.toFinSupport.isMultivaluedAbsBV

/-- Construct an `AIFSFinSeq k` from a `FinSupportPairSeq k` satisfying AIFS bounds on `< k`. -/
def ofFinSupport (y : FinSupportPairSeq k) (hfst : ∀ j < k, 0 ≤ (y j).1)
    (hsnd : ∀ j < k, 0 ≤ (y j).2) (hsum : ∀ j < k, (y j).1 + (y j).2 ≤ 1) : AIFSFinSeq k :=
  ⟨y.toFun, hfst, hsnd, hsum, y.support_zero⟩

@[simp, grind =] lemma ofFinSupport_apply (y : FinSupportPairSeq k) (hfst : ∀ j < k, 0 ≤ (y j).1)
    (hsnd : ∀ j < k, 0 ≤ (y j).2) (hsum : ∀ j < k, (y j).1 + (y j).2 ≤ 1) (j : ℕ) :
    ofFinSupport y hfst hsnd hsum j = y j := rfl

/-- Embed `y : AIFSFinSeq k` into `IntuitionisticFuzzy.AIFS ℕ` (with `(0, 0)` for `j ≥ k`). -/
def toAIFS (y : AIFSFinSeq k) : IntuitionisticFuzzy.AIFS ℕ where
  mem j := (y j).1
  nonMem j := (y j).2
  mem_nonneg := y.fst_nonneg_all
  nonMem_nonneg := y.snd_nonneg_all
  mem_add_nonMem_le_one := y.fst_add_snd_le_one_all

@[simp, grind =] lemma toAIFS_mem (y : AIFSFinSeq k) (j : ℕ) : y.toAIFS.mem j = (y j).1 := rfl
@[simp, grind =] lemma toAIFS_nonMem (y : AIFSFinSeq k) (j : ℕ) : y.toAIFS.nonMem j = (y j).2 := rfl
@[simp, grind =] lemma toPairSeq_toAIFS (y : AIFSFinSeq k) :
    toPairSeq y.toAIFS = (y : PairSeq) := by funext j; rw [toPairSeq_apply]; rfl

/-- The embedding `toAIFS : AIFSFinSeq k → IntuitionisticFuzzy.AIFS ℕ` is injective. -/
theorem toAIFS_injective : Function.Injective (toAIFS (k := k)) := fun _ _ h ↦
  ext fun j ↦ Prod.ext (congr_arg (fun A : IntuitionisticFuzzy.AIFS ℕ ↦ A.mem j) h)
    (congr_arg (fun A : IntuitionisticFuzzy.AIFS ℕ ↦ A.nonMem j) h)

@[simp, grind =] lemma toAIFS_eq_iff {y x : AIFSFinSeq k} : y.toAIFS = x.toAIFS ↔ y = x :=
  toAIFS_injective.eq_iff

/-- Restrict `y : AIFSFinSeq k` to `IntuitionisticFuzzy.AIFS (Fin k)`. -/
def toAIFSFin (y : AIFSFinSeq k) : IntuitionisticFuzzy.AIFS (Fin k) where
  mem i := (y i.1).1
  nonMem i := (y i.1).2
  mem_nonneg i := y.fst_nonneg i.1 i.2
  nonMem_nonneg i := y.snd_nonneg i.1 i.2
  mem_add_nonMem_le_one i := y.fst_add_snd_le_one i.1 i.2

@[simp, grind =] lemma toAIFSFin_mem (y : AIFSFinSeq k) (i : Fin k) :
    y.toAIFSFin.mem i = (y i.1).1 := rfl
@[simp, grind =] lemma toAIFSFin_nonMem (y : AIFSFinSeq k) (i : Fin k) :
    y.toAIFSFin.nonMem i = (y i.1).2 := rfl

/-- Extend `A : IntuitionisticFuzzy.AIFS (Fin k)` by zero for `j ≥ k` to an `AIFSFinSeq k`. -/
def ofAIFSFin (A : IntuitionisticFuzzy.AIFS (Fin k)) : AIFSFinSeq k where
  toFun j := if hj : j < k then (A.mem ⟨j, hj⟩, A.nonMem ⟨j, hj⟩) else 0
  fst_nonneg j hj := by simp only [hj, ↓reduceDIte]; exact A.mem_nonneg ⟨j, hj⟩
  snd_nonneg j hj := by simp only [hj, ↓reduceDIte]; exact A.nonMem_nonneg ⟨j, hj⟩
  fst_add_snd_le_one j hj := by simp only [hj, ↓reduceDIte]; exact A.mem_add_nonMem_le_one ⟨j, hj⟩
  support_zero _ hj := by simp [not_lt.mpr hj]

@[simp, grind =] lemma ofAIFSFin_apply_of_lt (A : IntuitionisticFuzzy.AIFS (Fin k)) {j : ℕ}
    (hj : j < k) : ofAIFSFin A j = (A.mem ⟨j, hj⟩, A.nonMem ⟨j, hj⟩) := by
  change (if h : j < k then (A.mem ⟨j, h⟩, A.nonMem ⟨j, h⟩) else 0) = _; simp only [hj, ↓reduceDIte]
@[simp, grind =] lemma ofAIFSFin_apply_of_le (A : IntuitionisticFuzzy.AIFS (Fin k)) {j : ℕ}
    (hj : k ≤ j) : ofAIFSFin A j = 0 := (ofAIFSFin A).support_zero j hj
@[simp, grind =] lemma toAIFSFin_ofAIFSFin (A : IntuitionisticFuzzy.AIFS (Fin k)) :
    (ofAIFSFin A).toAIFSFin = A := by ext i <;> simp
@[simp, grind =] lemma ofAIFSFin_toAIFSFin (y : AIFSFinSeq k) : ofAIFSFin y.toAIFSFin = y :=
  ext_lt fun _ hj ↦ by simp [hj]

/-- Pointwise Atanassov inclusion partial order on `AIFSFinSeq k`. -/
instance instPartialOrder : PartialOrder (AIFSFinSeq k) where
  le y x := ∀ j < k, (y j).1 ≤ (x j).1 ∧ (x j).2 ≤ (y j).2
  le_refl _ _ _ := ⟨le_refl _, le_refl _⟩
  le_trans _ _ _ hyx hxz j hj := ⟨(hyx j hj).1.trans (hxz j hj).1, (hxz j hj).2.trans (hyx j hj).2⟩
  le_antisymm _ _ hyx hxy := ext_lt fun j hj ↦
    Prod.ext (le_antisymm (hyx j hj).1 (hxy j hj).1) (le_antisymm (hxy j hj).2 (hyx j hj).2)

@[simp, grind =] lemma le_iff {y x : AIFSFinSeq k} :
    y ≤ x ↔ ∀ j < k, (y j).1 ≤ (x j).1 ∧ (x j).2 ≤ (y j).2 := Iff.rfl

/-- Inclusion on `AIFSFinSeq k` agrees with inclusion of `toAIFS` in `IntuitionisticFuzzy.AIFS ℕ`.
-/
theorem toAIFS_le_toAIFS_iff {y x : AIFSFinSeq k} : y.toAIFS ≤ x.toAIFS ↔ y ≤ x := by
  rw [IntuitionisticFuzzy.AIFS.le_iff, le_iff]
  refine ⟨fun h j _ ↦ h j, fun h j ↦ if hj : j < k then h j hj else ?_⟩
  simp only [toAIFS_mem, toAIFS_nonMem, y.support_zero j (not_lt.mp hj),
    x.support_zero j (not_lt.mp hj), Prod.fst_zero, Prod.snd_zero, le_refl, and_self]

/-- Canonical order isomorphism between `AIFSFinSeq k` and `IntuitionisticFuzzy.AIFS (Fin k)`. -/
def orderIsoAIFSFin (k : ℕ) : AIFSFinSeq k ≃o IntuitionisticFuzzy.AIFS (Fin k) where
  toFun := toAIFSFin
  invFun := ofAIFSFin
  left_inv := ofAIFSFin_toAIFSFin
  right_inv := toAIFSFin_ofAIFSFin
  map_rel_iff' := by
    intro y x; rw [IntuitionisticFuzzy.AIFS.le_iff, le_iff]
    exact ⟨fun h j hj ↦ h ⟨j, hj⟩, fun h i ↦ h i.1 i.2⟩

@[simp, grind =] lemma orderIsoAIFSFin_apply (y : AIFSFinSeq k) :
    orderIsoAIFSFin k y = y.toAIFSFin := rfl
@[simp, grind =] lemma orderIsoAIFSFin_symm_apply (A : IntuitionisticFuzzy.AIFS (Fin k)) :
    (orderIsoAIFSFin k).symm A = ofAIFSFin A := rfl

/-- Construct an `AIFSFinSeq L.length` from a list `L : List (ℝ × ℝ)` of Atanassov grade pairs. -/
def ofList (L : List (ℝ × ℝ))
    (h : ∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1) : AIFSFinSeq L.length where
  toFun j := if hj : j < L.length then L[j] else 0
  fst_nonneg j hj := by simp only [hj, ↓reduceDIte]; exact (h L[j] (List.getElem_mem hj)).1
  snd_nonneg j hj := by simp only [hj, ↓reduceDIte]; exact (h L[j] (List.getElem_mem hj)).2.1
  fst_add_snd_le_one j hj := by
    simp only [hj, ↓reduceDIte]; exact (h L[j] (List.getElem_mem hj)).2.2
  support_zero _ hj := by simp [not_lt.mpr hj]

@[simp, grind =] lemma ofList_apply_of_lt (L : List (ℝ × ℝ))
    (h : ∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1) {j : ℕ} (hj : j < L.length) :
    ofList L h j = L[j] := by
  change (if h' : j < L.length then L[j] else 0) = L[j]; simp only [hj, ↓reduceDIte]
@[simp, grind =] lemma ofList_apply_of_le (L : List (ℝ × ℝ))
    (h : ∀ p ∈ L, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1) {j : ℕ} (hj : L.length ≤ j) :
    ofList L h j = 0 := (ofList L h).support_zero j hj

end AIFSFinSeq

end Papers.arxiv_2312_12020
