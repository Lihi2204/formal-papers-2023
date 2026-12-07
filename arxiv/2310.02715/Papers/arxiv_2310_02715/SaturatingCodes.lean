module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v2), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AlmostMDS
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.SubspaceAvoidance
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.GaloisField

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Covering Codes, Almost MDS Codes, and Projective Saturating Sets

This module formalizes the foundational coding-theoretic and projective-geometric definitions and
correspondences from Section 1 and Subsection 2.1 of Davydov, Marcugini, and Pambianco
(`arXiv:2310.02715v2`) under standard Lean axioms:

1. **Finite projective spaces and point counts**: `PG F N := Projectivization F (Fin (N + 1) → F)`,
   `theta N q = (q ^ (N + 1) - 1) / (q - 1)`, geometric-sum and recurrence identities, and exact
   cardinalities of `PG F N` and projective subspaces.
2. **Linear covering codes and almost MDS codes**: `[n, n - r]_q R` linear covering codes
   (`IsCoveringCode`), `[n, n - r, d]_q R` codes (`IsCoveringCodeWithDist`), almost MDS codes
   (`TauCeti.IsAMDS`), the codimension bound `R ≤ r`, and the syndrome-column characterization of
   covering radius.
3. **Projective `ρ`-covering and `ρ`-saturating sets**: coordinate-free definitions of
   `IsRhoCovered` and `IsSaturatingSet` on `Projectivization F V`, monotonicity, and the Steinitz
   equivalence between `ρ`-covering by `(ρ + 1)`-element independent subsets and spanning by subsets
   of cardinality at most `ρ + 1`.
4. **Parity-check / saturating-set correspondence and the length function**: `parityCheckOfPointSet`
   and `codeOfPointSet`, equivalence between `(R - 1)`-saturating sets in `PG F N` and
   `[n, n - (N + 1)]_q R` covering codes, minimum-distance and AMDS/MDS criteria in `PG F R`,
   unconditional existence for all `1 ≤ R ≤ r`, field-isomorphism invariance of `lengthFun` and
   `minSaturatingSize`, the fundamental identity
   `lengthFun F r R = minSaturatingSize F (r - 1) (R - 1)`, prime-power indexed functions
   `qLengthFun` and `qMinSaturatingSize`, and concrete non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2310_02715.PG`, `Papers.arxiv_2310_02715.theta`,
  `Papers.arxiv_2310_02715.card_PG_eq_theta`, `Papers.arxiv_2310_02715.ncard_subspace_eq_theta`.
* `Papers.arxiv_2310_02715.IsCoveringCode`, `Papers.arxiv_2310_02715.IsCoveringCodeWithDist`,
  `TauCeti.IsAMDS`, `Papers.arxiv_2310_02715.IsCoveringCodeWithDist.isAMDS_iff`,
  `Papers.arxiv_2310_02715.isParityCheckMatrix_coveringRadius_le_iff`.
* `Papers.arxiv_2310_02715.IsRhoCovered`, `Papers.arxiv_2310_02715.IsSaturatingSet`,
  `Papers.arxiv_2310_02715.forall_isRhoCovered_iff_forall_mem_span_card_le`.
* `Papers.arxiv_2310_02715.parityCheckOfPointSet`, `Papers.arxiv_2310_02715.codeOfPointSet`,
  `Papers.arxiv_2310_02715.isSaturatingSet_iff_isCoveringCode_codeOfPointSet`,
  `Papers.arxiv_2310_02715.isAMDS_codeOfPointSet_iff`,
  `Papers.arxiv_2310_02715.isMDS_codeOfPointSet_iff`.
* `Papers.arxiv_2310_02715.lengthFun`, `Papers.arxiv_2310_02715.minSaturatingSize`,
  `Papers.arxiv_2310_02715.lengthFun_eq_minSaturatingSize`,
  `Papers.arxiv_2310_02715.qLengthFun`, `Papers.arxiv_2310_02715.qMinSaturatingSize`,
  `Papers.arxiv_2310_02715.qLengthFun_eq_qMinSaturatingSize`.

## Source correspondence

* `main.tex` (`arXiv:2310.02715v2`):
  * Lines 116–125: `IsCoveringCode`, `IsCoveringCodeWithDist`, `TauCeti.IsAMDS`,
    `IsCoveringCodeWithDist.isAMDS_iff`, `isParityCheckMatrix_coveringRadius_le_iff`, `lengthFun`,
    `qLengthFun`.
  * Lines 131–149, 254–264: `PG`, `theta`, `card_PG_eq_theta`,
    `ncard_subspace_eq_theta`, `IsRhoCovered`, `IsSaturatingSet`,
    `forall_isRhoCovered_iff_forall_mem_span_card_le`, `parityCheckOfPointSet`, `codeOfPointSet`,
    `isSaturatingSet_iff_isCoveringCode_codeOfPointSet`, `minSaturatingSize`,
    `qMinSaturatingSize`, `lengthFun_eq_minSaturatingSize`, `qLengthFun_eq_qMinSaturatingSize`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_02715

open Finset Function Matrix Set

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### 1. Projective space carrier `PG F N` and point-count function `theta` -/

/-- The `N`-dimensional coordinate projective space $\mathrm{PG}(N, F) = \mathbb{P}_F(F^{N+1})$
over a field `F`. -/
abbrev PG (F : Type*) [Field F] (N : ℕ) : Type _ :=
  Projectivization F (Fin (N + 1) → F)

/-- Finite-type instance on `PG F N` over a finite field `F`. -/
noncomputable scoped instance instFintypePG (F : Type*) [Field F] [Fintype F] (N : ℕ) :
    Fintype (PG F N) :=
  Fintype.ofFinite (PG F N)

/-- The projective point-count function $\theta_{N, q} = (q^{N + 1} - 1) / (q - 1)$. -/
def theta (N q : ℕ) : ℕ :=
  (q ^ (N + 1) - 1) / (q - 1)

/-- Definitional expansion of `theta`. -/
theorem theta_def (N q : ℕ) : theta N q = (q ^ (N + 1) - 1) / (q - 1) := by
  rfl

private lemma sub_one_mul_geom_sum (N : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (q - 1) * (∑ i ∈ Finset.range (N + 1), q ^ i) = q ^ (N + 1) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ q ^ (N + 1) := Nat.one_le_pow _ _ hq
    have hpow' : 1 ≤ q ^ (N + 1 + 1) := Nat.one_le_pow _ _ hq
    zify [hq, hpow, hpow']; ring

/-- For `2 ≤ q`, `theta N q` equals the geometric sum $\sum_{i = 0}^N q^i$. -/
theorem theta_eq_geom_sum {q : ℕ} (hq : 2 ≤ q) (N : ℕ) :
    theta N q = ∑ i ∈ Finset.range (N + 1), q ^ i := by
  rw [theta_def, ← sub_one_mul_geom_sum N (by omega)]
  exact Nat.mul_div_cancel_left _ (by omega)

/-- At dimension `N = 0` and `2 ≤ q`, `theta 0 q = 1`. -/
@[simp, grind =]
theorem theta_zero {q : ℕ} (hq : 2 ≤ q) : theta 0 q = 1 := by
  rw [theta_eq_geom_sum hq]; simp

/-- At dimension `N = 1` and `2 ≤ q`, `theta 1 q = q + 1`. -/
theorem theta_one {q : ℕ} (hq : 2 ≤ q) : theta 1 q = q + 1 := by
  rw [theta_eq_geom_sum hq, Finset.sum_range_succ, Finset.sum_range_one]; simp [add_comm]

/-- Fraction-free identity `(q - 1) * theta N q = q ^ (N + 1) - 1` for `1 ≤ q`. -/
theorem sub_one_mul_theta (N : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (q - 1) * theta N q = q ^ (N + 1) - 1 := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp [theta_def]
  · rw [theta_eq_geom_sum hq2, sub_one_mul_geom_sum N hq]

/-- One-step recurrence `theta (N + 1) q = theta N q + q ^ (N + 1)` for `2 ≤ q`. -/
theorem theta_succ (N : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    theta (N + 1) q = theta N q + q ^ (N + 1) := by
  rw [theta_eq_geom_sum hq, theta_eq_geom_sum hq, Finset.sum_range_succ]

/-- Difference identity `theta (N + 1) q - theta N q = q ^ (N + 1)` for `2 ≤ q`. -/
theorem theta_succ_sub_theta (N : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    theta (N + 1) q - theta N q = q ^ (N + 1) := by
  rw [theta_succ N hq]; omega

/-- Positivity `0 < theta N q` for `2 ≤ q`. -/
theorem theta_pos (N : ℕ) {q : ℕ} (hq : 2 ≤ q) : 0 < theta N q := by
  rw [theta_eq_geom_sum hq, Finset.sum_range_succ']; positivity

/-- Monotonicity of `theta N q` in the dimension `N` when `2 ≤ q`. -/
theorem theta_mono_left {N₁ N₂ q : ℕ} (hq : 2 ≤ q) (hN : N₁ ≤ N₂) :
    theta N₁ q ≤ theta N₂ q := by
  rw [theta_eq_geom_sum hq, theta_eq_geom_sum hq]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

/-- Over a finite field `F`, `PG F N` has exact cardinality `theta N (Fintype.card F)`. -/
theorem card_PG_eq_theta (F : Type*) [Field F] [Fintype F] (N : ℕ) :
    Fintype.card (PG F N) = theta N (Fintype.card F) := by
  rw [← Nat.card_eq_fintype_card, Projectivization.card_eq_pow_finrank_sub_one_div,
    Module.finrank_fin_fun, Nat.card_eq_fintype_card, theta_def]

/-- Over a finite field `F`, any projective subspace `L : Projectivization.Subspace F V` whose
underlying submodule has `F`-dimension `m + 1` contains `theta m (Fintype.card F)` points. -/
theorem ncard_subspace_eq_theta {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    {L : Projectivization.Subspace F V} {m : ℕ} (hL : Module.finrank F L.submodule = m + 1) :
    (L : Set (Projectivization F V)).ncard = theta m (Fintype.card F) := by
  have : Module.Finite F L.submodule := Module.finite_of_finrank_eq_succ hL
  rw [← Nat.card_coe_set_eq, Projectivization.Subspace.card_eq_pow_finrank_sub_one_div, hL,
    Nat.card_eq_fintype_card, theta_def]

/-! ### 2. Linear covering codes `[n, n - r, d]_q R` and almost MDS (`TauCeti.IsAMDS`) codes -/

/-- A linear code `C ≤ Fin n → F` over a finite field `F` is an `[n, n - r]_F R` covering code if
it has codimension `r` (`r ≤ n` and `finrank F C + r = n`) and exact covering radius `R`. -/
def IsCoveringCode {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (r R : ℕ) : Prop :=
  let _ := Classical.decEq F
  r ≤ n ∧ Module.finrank F C + r = n ∧ TauCeti.coveringRadius (C : Set (Fin n → F)) = R

/-- Definitional expansion of `IsCoveringCode`. -/
theorem isCoveringCode_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (r R : ℕ) :
    IsCoveringCode C r R =
      (let _ := Classical.decEq F
       r ≤ n ∧ Module.finrank F C + r = n ∧
         TauCeti.coveringRadius (C : Set (Fin n → F)) = R) := by
  rfl

@[simp, grind =]
theorem isCoveringCode_iff {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {r R : ℕ} :
    IsCoveringCode C r R ↔
      let _ := Classical.decEq F
      r ≤ n ∧ Module.finrank F C + r = n ∧
        TauCeti.coveringRadius (C : Set (Fin n → F)) = R := by
  rfl

/-- Dimension formula `Module.finrank F C = n - r` for an `[n, n - r]_F R` covering code. -/
theorem IsCoveringCode.finrank_eq {F : Type*} [Field F] [Fintype F] {n r R : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (h : IsCoveringCode C r R) :
    Module.finrank F C = n - r := by
  have := h.2.1; omega

/-- Redundancy upper bound `R ≤ r` for any `[n, n - r]_F R` linear covering code. -/
theorem IsCoveringCode.coveringRadius_le_codim {F : Type*} [Field F] [Fintype F]
    {n r R : ℕ} {C : TauCeti.LinearCode F (Fin n)} (h : IsCoveringCode C r R) :
    R ≤ r := by
  let _ := Classical.decEq F
  have hle := TauCeti.LinearCode.coveringRadius_le_card_sub_finrank C
  rw [Fintype.card_fin, h.2.2] at hle
  have hdim := h.2.1; omega

/-- A linear code `C ≤ Fin n → F` is an `[n, n - r, d]_F R` covering code if it is an
`[n, n - r]_F R` covering code and has minimum Hamming distance `d`. -/
def IsCoveringCodeWithDist {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (r d R : ℕ) : Prop :=
  IsCoveringCode C r R ∧ (C : Set (Fin n → F)).hammingMinDist = d

/-- Definitional expansion of `IsCoveringCodeWithDist`. -/
theorem isCoveringCodeWithDist_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (r d R : ℕ) :
    IsCoveringCodeWithDist C r d R =
      (IsCoveringCode C r R ∧ (C : Set (Fin n → F)).hammingMinDist = d) := by
  rfl

@[simp, grind =]
theorem isCoveringCodeWithDist_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {r d R : ℕ} :
    IsCoveringCodeWithDist C r d R ↔
      IsCoveringCode C r R ∧ (C : Set (Fin n → F)).hammingMinDist = d := by
  rfl

/-- For an `[n, n - r, d]_F R` covering code with `1 ≤ r`, being almost MDS is equivalent to
having minimum distance equal to its codimension (`d = r`). -/
theorem IsCoveringCodeWithDist.isAMDS_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r d R : ℕ} {C : TauCeti.LinearCode F (Fin n)} (hr : 1 ≤ r)
    (h : IsCoveringCodeWithDist C r d R) :
    TauCeti.IsAMDS C ↔ d = r := by
  rcases h with ⟨⟨_, hdim, _⟩, rfl⟩
  rw [TauCeti.isAMDS_def, Fintype.card_fin]
  refine ⟨fun ⟨_, hamds⟩ ↦ by omega, fun hd ↦ ⟨fun hbot ↦ ?_, by omega⟩⟩
  subst hbot
  have hsub : ((⊥ : TauCeti.LinearCode F (Fin n)) : Set (Fin n → F)).Subsingleton :=
    fun x hx y hy ↦ by rw [SetLike.mem_coe, Submodule.mem_bot] at hx hy; exact hx.trans hy.symm
  have hzero := Set.hammingMinDist_eq_zero_of_subsingleton hsub
  omega

private lemma mulVec_eq_sum_col {F ρ ι : Type*} [Field F] [Fintype ι]
    (H : Matrix ρ ι F) (x : ι → F) :
    H *ᵥ x = ∑ j, x j • H.col j := by
  ext i; simp [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, mul_comm]

private lemma hammingDist_eq_norm_sub {F ι : Type*} [AddCommGroup F] [DecidableEq F] [Fintype ι]
    (x y : ι → F) : hammingDist x y = hammingNorm (x - y) := by
  rw [hammingDist_comm, hammingDist_eq_hammingNorm, sub_eq_neg_add, add_comm]

/-- For an `r × n` matrix `H`, `H.mulVecLin` is surjective if and only if `H.rank = r`. -/
theorem surjective_mulVecLin_iff_rank_eq {F : Type*} [Field F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) :
    Function.Surjective H.mulVecLin ↔ H.rank = r := by
  rw [← LinearMap.range_eq_top, Matrix.rank]
  exact ⟨fun h ↦ by rw [h, finrank_top, Module.finrank_fin_fun],
    fun h ↦ Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun])⟩

/-- For an `r × n` matrix `H`, `H.mulVecLin` is surjective if and only if the rows of `H` are
linearly independent over `F`. -/
theorem surjective_mulVecLin_iff_linearIndependent_row {F : Type*} [Field F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) :
    Function.Surjective H.mulVecLin ↔ LinearIndependent F H.row := by
  rw [surjective_mulVecLin_iff_rank_eq, H.rank_eq_finrank_span_row,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin, eq_comm]

/-- **Syndrome-column characterization of covering radius**: for a linear code `C ≤ Fin n → F`
with surjective parity-check matrix `H : Matrix (Fin r) (Fin n) F`, `C` has covering radius at
most `R` if and only if every syndrome `y : Fin r → F` is a linear combination of at most `R`
columns of `H`. -/
theorem isParityCheckMatrix_coveringRadius_le_iff {F : Type*} [Field F] [Fintype F]
    {n r R : ℕ} {C : TauCeti.LinearCode F (Fin n)} {H : Matrix (Fin r) (Fin n) F}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    (let _ := Classical.decEq F
     TauCeti.coveringRadius (C : Set (Fin n → F)) ≤ R) ↔
      ∀ y : Fin r → F, ∃ s : Finset (Fin n), s.card ≤ R ∧
        ∃ c : Fin n → F, (∀ j ∉ s, c j = 0) ∧ ∑ j ∈ s, c j • H.col j = y := by
  classical
  rw [TauCeti.coveringRadius_le_iff ⟨0, C.zero_mem⟩]
  constructor
  · intro hcov y
    obtain ⟨x, hx⟩ := hsurj y
    rw [Matrix.mulVecLin_apply] at hx
    obtain ⟨z, hzC, hball⟩ := hcov x
    rw [TauCeti.mem_hammingBall, hammingDist_comm, hammingDist_eq_norm_sub] at hball
    let c : Fin n → F := x - z
    let s : Finset (Fin n) := Finset.univ.filter fun j ↦ c j ≠ 0
    have hc_out : ∀ j ∉ s, c j = 0 := fun j hj ↦ by simpa [s] using hj
    have hz0 : H *ᵥ z = 0 := (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH z).mp hzC
    refine ⟨s, hball, c, hc_out, ?_⟩
    have htot : ∑ j : Fin n, c j • H.col j = y := by
      rw [← mulVec_eq_sum_col, Matrix.mulVec_sub, hx, hz0, sub_zero]
    rw [← htot]
    exact Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [hc_out j hj]
  · intro hsyn x
    obtain ⟨s, hs_card, c, hc_out, hsum⟩ := hsyn (H *ᵥ x)
    have hmul_c : H *ᵥ c = H *ᵥ x := by
      rw [mulVec_eq_sum_col, ← hsum]
      exact (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [hc_out j hj]).symm
    refine ⟨x - c, ?_, ?_⟩
    · exact (TauCeti.LinearCode.isParityCheckMatrix_iff_mem.mp hH (x - c)).mpr
        (by rw [Matrix.mulVec_sub, hmul_c, sub_self])
    · rw [TauCeti.mem_hammingBall, hammingDist_comm, hammingDist_eq_norm_sub]
      have hdiff : x - (x - c) = c := by abel
      rw [hdiff]
      have hsub : (Finset.univ.filter fun j : Fin n ↦ c j ≠ 0) ⊆ s := fun j hj ↦
        by_contra fun hjs ↦ (Finset.mem_filter.mp hj).2 (hc_out j hjs)
      exact (Finset.card_le_card hsub).trans hs_card

/-! ### 3. Projective `ρ`-covering and `ρ`-saturating sets -/

section ProjectiveSaturating

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A projective point `P : Projectivization F V` is `ρ`-covered by `S ⊆ Projectivization F V` if
`P` lies in the projective subspace spanned by `ρ + 1` projectively independent points of `S`. -/
def IsRhoCovered (S : Set (Projectivization F V)) (ρ : ℕ) (P : Projectivization F V) : Prop :=
  ∃ T : Finset (Projectivization F V), (T : Set (Projectivization F V)) ⊆ S ∧
    T.card = ρ + 1 ∧ Projectivization.Independent (fun x : T ↦ x.1) ∧
    P ∈ Projectivization.Subspace.span (T : Set (Projectivization F V))

/-- Definitional expansion of `IsRhoCovered`. -/
theorem isRhoCovered_def (S : Set (Projectivization F V)) (ρ : ℕ) (P : Projectivization F V) :
    IsRhoCovered S ρ P =
      (∃ T : Finset (Projectivization F V), (T : Set (Projectivization F V)) ⊆ S ∧
        T.card = ρ + 1 ∧ Projectivization.Independent (fun x : T ↦ x.1) ∧
        P ∈ Projectivization.Subspace.span (T : Set (Projectivization F V))) := by
  rfl

@[simp, grind =]
theorem isRhoCovered_iff {S : Set (Projectivization F V)} {ρ : ℕ} {P : Projectivization F V} :
    IsRhoCovered S ρ P ↔
      ∃ T : Finset (Projectivization F V), (T : Set (Projectivization F V)) ⊆ S ∧
        T.card = ρ + 1 ∧ Projectivization.Independent (fun x : T ↦ x.1) ∧
        P ∈ Projectivization.Subspace.span (T : Set (Projectivization F V)) := by
  rfl

/-- Enlarging the point set `S` preserves `IsRhoCovered`. -/
theorem IsRhoCovered.mono {S₁ S₂ : Set (Projectivization F V)} (hS : S₁ ⊆ S₂)
    {ρ : ℕ} {P : Projectivization F V} (h : IsRhoCovered S₁ ρ P) :
    IsRhoCovered S₂ ρ P := by
  rcases h with ⟨T, hTS, hcard, hind, hmem⟩
  exact ⟨T, hTS.trans hS, hcard, hind, hmem⟩

/-- A point set `S ⊆ Projectivization F V` is `ρ`-saturating if `S` `ρ`-covers every point of
`Projectivization F V` and `ρ` is the least natural number with this property. -/
def IsSaturatingSet (S : Set (Projectivization F V)) (ρ : ℕ) : Prop :=
  (∀ P : Projectivization F V, IsRhoCovered S ρ P) ∧
    ∀ ρ' < ρ, ¬ ∀ P : Projectivization F V, IsRhoCovered S ρ' P

/-- Definitional expansion of `IsSaturatingSet`. -/
theorem isSaturatingSet_def (S : Set (Projectivization F V)) (ρ : ℕ) :
    IsSaturatingSet S ρ =
      ((∀ P : Projectivization F V, IsRhoCovered S ρ P) ∧
        ∀ ρ' < ρ, ¬ ∀ P : Projectivization F V, IsRhoCovered S ρ' P) := by
  rfl

@[simp, grind =]
theorem isSaturatingSet_iff {S : Set (Projectivization F V)} {ρ : ℕ} :
    IsSaturatingSet S ρ ↔
      (∀ P : Projectivization F V, IsRhoCovered S ρ P) ∧
        ∀ ρ' < ρ, ¬ ∀ P : Projectivization F V, IsRhoCovered S ρ' P := by
  rfl

/-- Pointwise `0`-covering by `S` is equivalent to membership in `S`. -/
@[grind =]
theorem isRhoCovered_zero_iff {S : Set (Projectivization F V)} {P : Projectivization F V} :
    IsRhoCovered S 0 P ↔ P ∈ S := by
  rw [isRhoCovered_iff]
  constructor
  · rintro ⟨T, hTS, hcard, _, hmem⟩
    obtain ⟨Q, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.coe_singleton] at hTS hmem
    have hle : P.submodule ≤ Q.submodule := by
      have h1 := (Submodule.mem_projectivization_iff_submodule_le
        (Projectivization.Subspace.span {Q}).submodule P).mp
        (by rwa [Projectivization.Subspace.submodule.symm_apply_apply])
      rwa [Projectivization.Subspace.submodule_span_singleton] at h1
    have hPQ : P = Q := Projectivization.submodule_injective
      (Submodule.eq_of_le_of_finrank_eq hle (P.finrank_submodule.trans Q.finrank_submodule.symm))
    exact hPQ ▸ hTS (Set.mem_singleton Q)
  · intro hPS
    refine ⟨{P}, by simpa using hPS, Finset.card_singleton P, ?_, ?_⟩
    · exact Projectivization.inGeneralPosition_one (fun x : Projectivization F V ↦ x)
        {P} (by simp)
    · rw [Finset.coe_singleton]
      exact Projectivization.Subspace.subset_span {P} (Set.mem_singleton P)

/-- A subset `S ⊆ Projectivization F V` is `0`-saturating if and only if `S = Set.univ`. -/
theorem isSaturatingSet_zero_iff {S : Set (Projectivization F V)} :
    IsSaturatingSet S 0 ↔ S = Set.univ := by
  rw [isSaturatingSet_iff, Set.eq_univ_iff_forall]
  simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true, isRhoCovered_zero_iff]

end ProjectiveSaturating

section SteinitzEquivalence

private lemma mem_span_iff_rep_mem_span {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Set (Projectivization F V)} {P : Projectivization F V} :
    P ∈ Projectivization.Subspace.span S ↔
      P.rep ∈ Submodule.span F (Projectivization.rep '' S) := by
  rw [← Projectivization.Subspace.submodule_span_eq_span_rep,
    Projectivization.Subspace.mem_submodule_iff _ P.rep_ne_zero, P.mk_rep]

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Steinitz equivalence for projective `ρ`-covering**: in a finite-dimensional vector space `V`
over a field `F` with `ρ + 1 ≤ Module.finrank F V`, a set `S ⊆ Projectivization F V` `ρ`-covers
every projective point via `ρ + 1` independent points of `S` if and only if every projective point
lies in the projective span of at most `ρ + 1` points of `S`. -/
theorem forall_isRhoCovered_iff_forall_mem_span_card_le {S : Set (Projectivization F V)} {ρ : ℕ}
    (hρ : ρ + 1 ≤ Module.finrank F V) :
    (∀ P : Projectivization F V, IsRhoCovered S ρ P) ↔
      ∀ P : Projectivization F V, ∃ T : Finset (Projectivization F V),
        (T : Set (Projectivization F V)) ⊆ S ∧ T.card ≤ ρ + 1 ∧
          P ∈ Projectivization.Subspace.span (T : Set (Projectivization F V)) := by
  refine ⟨fun h P ↦ let ⟨T, hTS, hcard, _, hmem⟩ := h P; ⟨T, hTS, hcard.le, hmem⟩, fun h P ↦ ?_⟩
  classical
  have hspan_top : Submodule.span F (Projectivization.rep '' S) = ⊤ := by
    rw [← Projectivization.Subspace.submodule_span_eq_span_rep]
    have htop : Projectivization.Subspace.span S = ⊤ := eq_top_iff.mpr fun Q _ ↦ by
      obtain ⟨T, hTS, _, hQT⟩ := h Q
      exact Projectivization.Subspace.span_le_span hTS hQT
    rw [htop]; exact Projectivization.Subspace.submodule.map_top
  obtain ⟨T₀, hT₀S, hT₀card, hPT₀⟩ := h P
  obtain ⟨b₁, hb₁T₀, -, hT₀span, hb₁_li⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty F Projectivization.rep)
      (Set.empty_subset (T₀ : Set (Projectivization F V)))
  have hb₁_fin : b₁.Finite := T₀.finite_toSet.subset hb₁T₀
  have hP_b₁ : P.rep ∈ Submodule.span F (Projectivization.rep '' b₁) := by
    refine (Submodule.span_le.mpr ?_) (mem_span_iff_rep_mem_span.mp hPT₀)
    rintro _ ⟨x, hx, rfl⟩
    exact hT₀span ⟨x, hx, rfl⟩
  obtain ⟨b₂, hb₂S, hb₁b₂, hSspan, hb₂_li⟩ :=
    exists_linearIndepOn_extension hb₁_li (hb₁T₀.trans hT₀S)
  have hb₂_span : Submodule.span F (Set.range fun x : b₂ ↦ x.1.rep) = ⊤ := by
    rw [eq_top_iff, ← hspan_top, Submodule.span_le]
    rintro _ ⟨x, hxS, rfl⟩
    have hx : x.rep ∈ Submodule.span F (Projectivization.rep '' b₂) := hSspan ⟨x, hxS, rfl⟩
    have himg : Projectivization.rep '' b₂ = Set.range (fun y : b₂ ↦ y.1.rep) := by ext v; simp
    rwa [himg] at hx
  let basis₂ : Module.Basis b₂ F V := Module.Basis.mk hb₂_li hb₂_span.ge
  have hb₂_fin : b₂.Finite := Module.Finite.finite_basis basis₂
  let B₁ := hb₁_fin.toFinset
  let B₂ := hb₂_fin.toFinset
  have hB₁B₂ : B₁ ⊆ B₂ := fun x hx ↦
    hb₂_fin.mem_toFinset.mpr (hb₁b₂ (hb₁_fin.mem_toFinset.mp hx))
  have hB₁_card : B₁.card ≤ ρ + 1 :=
    (Finset.card_le_card fun x hx ↦ hb₁T₀ (hb₁_fin.mem_toFinset.mp hx)).trans hT₀card
  have hB₂_card : B₂.card = Module.finrank F V := by
    let _ : Fintype b₂ := hb₂_fin.fintype
    rw [Module.finrank_eq_card_basis basis₂]; exact hb₂_fin.card_toFinset
  obtain ⟨T, hB₁T, hTB₂, hT_card⟩ :=
    Finset.exists_subsuperset_card_eq hB₁B₂ hB₁_card (by omega : ρ + 1 ≤ B₂.card)
  refine ⟨T, fun x hx ↦ hb₂S (hb₂_fin.mem_toFinset.mp (hTB₂ hx)), hT_card, ?_, ?_⟩
  · rw [Projectivization.independent_iff]
    exact hb₂_li.mono fun x hx ↦ hb₂_fin.mem_toFinset.mp (hTB₂ hx)
  · rw [mem_span_iff_rep_mem_span]
    exact Submodule.span_mono (Set.image_mono fun x hx ↦ hB₁T (hb₁_fin.mem_toFinset.mpr hx)) hP_b₁

/-- Global `ρ`-covering is monotone in `ρ` up to `Module.finrank F V - 1`. -/
theorem forall_isRhoCovered_mono_rho {S : Set (Projectivization F V)} {ρ₁ ρ₂ : ℕ}
    (h12 : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ + 1 ≤ Module.finrank F V)
    (h : ∀ P : Projectivization F V, IsRhoCovered S ρ₁ P) :
    ∀ P : Projectivization F V, IsRhoCovered S ρ₂ P := by
  rw [forall_isRhoCovered_iff_forall_mem_span_card_le hρ₂]
  exact fun P ↦ let ⟨T, hTS, hcard, _, hmem⟩ := h P; ⟨T, hTS, by omega, hmem⟩

/-- For `1 ≤ ρ` and `ρ + 1 ≤ Module.finrank F V`, `S` is `ρ`-saturating if and only if `S`
`ρ`-covers every point and fails to `(ρ - 1)`-cover every point. -/
theorem isSaturatingSet_iff_of_one_le {S : Set (Projectivization F V)} {ρ : ℕ}
    (h1 : 1 ≤ ρ) (hρ : ρ + 1 ≤ Module.finrank F V) :
    IsSaturatingSet S ρ ↔
      (∀ P : Projectivization F V, IsRhoCovered S ρ P) ∧
        ¬ ∀ P : Projectivization F V, IsRhoCovered S (ρ - 1) P := by
  rw [isSaturatingSet_iff]
  exact and_congr_right' ⟨fun h ↦ h (ρ - 1) (by omega),
    fun h ρ' hlt hcov ↦ h (forall_isRhoCovered_mono_rho (by omega) (by omega) hcov)⟩

end SteinitzEquivalence

/-! ### 4. Parity-check / saturating-set correspondence and Eq. (1.1) -/

section PointSetCode

/-- The `(N + 1) × n` parity-check matrix whose `j`-th column is the representative vector of the
`j`-th point of `S ⊆ PG F N` under `e : Fin n ≃ S`. -/
noncomputable def parityCheckOfPointSet {F : Type*} [Field F] {N n : ℕ} {S : Finset (PG F N)}
    (e : Fin n ≃ S) : Matrix (Fin (N + 1)) (Fin n) F :=
  Matrix.of fun i j ↦ (e j).1.rep i

/-- Definitional expansion of `parityCheckOfPointSet`. -/
theorem parityCheckOfPointSet_def {F : Type*} [Field F] {N n : ℕ} {S : Finset (PG F N)}
    (e : Fin n ≃ S) :
    parityCheckOfPointSet e = Matrix.of fun i j ↦ (e j).1.rep i := by
  rfl

@[simp, grind =]
theorem parityCheckOfPointSet_apply {F : Type*} [Field F] {N n : ℕ} {S : Finset (PG F N)}
    (e : Fin n ≃ S) (i : Fin (N + 1)) (j : Fin n) :
    parityCheckOfPointSet e i j = (e j).1.rep i := by
  rfl

@[simp, grind =]
theorem col_parityCheckOfPointSet {F : Type*} [Field F] {N n : ℕ} {S : Finset (PG F N)}
    (e : Fin n ≃ S) (j : Fin n) :
    (parityCheckOfPointSet e).col j = (e j).1.rep := by
  rfl

/-- The linear code of length `n` checked by `parityCheckOfPointSet e`. -/
noncomputable def codeOfPointSet {F : Type*} [Field F] {N n : ℕ} {S : Finset (PG F N)}
    (e : Fin n ≃ S) : TauCeti.LinearCode F (Fin n) :=
  (parityCheckOfPointSet e).checkedBy

/-- Definitional expansion of `codeOfPointSet`. -/
theorem codeOfPointSet_def {F : Type*} [Field F] {N n : ℕ} {S : Finset (PG F N)}
    (e : Fin n ≃ S) :
    codeOfPointSet e = (parityCheckOfPointSet e).checkedBy := by
  rfl

/-- `parityCheckOfPointSet e` is a parity-check matrix for `codeOfPointSet e`. -/
theorem isParityCheckMatrix_parityCheckOfPointSet {F : Type*} [Field F] {N n : ℕ}
    {S : Finset (PG F N)} (e : Fin n ≃ S) :
    (codeOfPointSet e).IsParityCheckMatrix (parityCheckOfPointSet e) :=
  Matrix.isParityCheckMatrix_checkedBy (parityCheckOfPointSet e)

@[simp, grind =]
theorem mem_codeOfPointSet_iff {F : Type*} [Field F] {N n : ℕ} {S : Finset (PG F N)}
    {e : Fin n ≃ S} {x : Fin n → F} :
    x ∈ codeOfPointSet e ↔ ∑ j : Fin n, x j • (e j).1.rep = 0 := by
  rw [codeOfPointSet_def, Matrix.mem_checkedBy_iff, mulVec_eq_sum_col]; simp

private lemma forall_mem_span_card_le_iff_column_comb {F : Type*} [Field F] {N n : ℕ}
    {S : Finset (PG F N)} (e : Fin n ≃ S) (k : ℕ) :
    (∀ P : PG F N, ∃ T : Finset (PG F N),
      (T : Set (PG F N)) ⊆ (S : Set (PG F N)) ∧ T.card ≤ k ∧
        P ∈ Projectivization.Subspace.span (T : Set (PG F N))) ↔
    (∀ y : Fin (N + 1) → F, ∃ s : Finset (Fin n), s.card ≤ k ∧
      ∃ c : Fin n → F, (∀ j ∉ s, c j = 0) ∧
        ∑ j ∈ s, c j • (parityCheckOfPointSet e).col j = y) := by
  classical
  constructor
  · intro hcov y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨∅, Nat.zero_le k, 0, fun _ _ ↦ rfl, Finset.sum_empty⟩
    · obtain ⟨T, hTS, hTcard, hPT⟩ := hcov (Projectivization.mk F y hy)
      let emb : {x // x ∈ T} ↪ Fin n :=
        ⟨fun x ↦ e.symm ⟨x.1, hTS x.2⟩, fun x₁ x₂ h ↦ Subtype.ext <| by
          have heq : (⟨x₁.1, hTS x₁.2⟩ : S) = ⟨x₂.1, hTS x₂.2⟩ := e.symm.injective h
          exact congrArg (Subtype.val : S → PG F N) heq⟩
      let s : Finset (Fin n) := T.attach.map emb
      have hs_card : s.card ≤ k := by simpa [s] using hTcard
      have hy_mem : y ∈ Submodule.span F (Set.range fun j : s ↦ (e j.1).1.rep) := by
        have hP_sub : y ∈ (Projectivization.Subspace.span (T : Set (PG F N))).submodule :=
          (Projectivization.Subspace.mem_submodule_iff _ hy).mpr hPT
        rw [Projectivization.Subspace.submodule_span_eq_span_rep] at hP_sub
        refine Submodule.span_mono ?_ hP_sub
        rintro _ ⟨x, hxT, rfl⟩
        have hmem_s : emb ⟨x, hxT⟩ ∈ s := Finset.mem_map_of_mem emb (Finset.mem_attach T ⟨x, hxT⟩)
        refine ⟨⟨emb ⟨x, hxT⟩, hmem_s⟩, ?_⟩
        change (e (e.symm ⟨x, hTS hxT⟩)).1.rep = x.rep
        simp
      obtain ⟨c₀, hc₀⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy_mem
      let c : Fin n → F := fun j ↦ if hj : j ∈ s then c₀ ⟨j, hj⟩ else 0
      refine ⟨s, hs_card, c, fun j hj ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hj, ?_⟩
      rw [← hc₀, ← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [col_parityCheckOfPointSet]; dsimp [c]
        split_ifs with hmem
        · rfl
        · exact absurd j.2 hmem
  · intro hcomb P
    obtain ⟨s, hs_card, c, _, hsum⟩ := hcomb P.rep
    let T : Finset (PG F N) := s.image fun j ↦ (e j).1
    have hTS : (T : Set (PG F N)) ⊆ (S : Set (PG F N)) := fun _ hx ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e j).2
    refine ⟨T, hTS, Finset.card_image_le.trans hs_card, ?_⟩
    rw [mem_span_iff_rep_mem_span, ← hsum]
    exact sum_mem fun j hj ↦ Submodule.smul_mem _ (c j) (Submodule.subset_span
      ⟨(e j).1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj), rfl⟩)

private lemma surjective_mulVecLin_parityCheckOfPointSet_of_forall_isRhoCovered
    {F : Type*} [Field F] {N n ρ : ℕ} {S : Finset (PG F N)} (e : Fin n ≃ S)
    (hcov : ∀ P : PG F N, IsRhoCovered (S : Set (PG F N)) ρ P) :
    Function.Surjective (parityCheckOfPointSet e).mulVecLin := by
  have hcomb := (forall_mem_span_card_le_iff_column_comb e (ρ + 1)).mp fun P ↦
    let ⟨T, hTS, hcard, _, hmem⟩ := hcov P; ⟨T, hTS, hcard.le, hmem⟩
  intro y
  obtain ⟨s, _, c, hc_out, hsum⟩ := hcomb y
  refine ⟨c, ?_⟩
  rw [Matrix.mulVecLin_apply, mulVec_eq_sum_col, ← hsum]
  exact (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [hc_out j hj]).symm

private lemma rank_and_finrank_codeOfPointSet {F : Type*} [Field F] {N n ρ : ℕ}
    {S : Finset (PG F N)} (e : Fin n ≃ S)
    (hcov : ∀ P : PG F N, IsRhoCovered (S : Set (PG F N)) ρ P) :
    Function.Surjective (parityCheckOfPointSet e).mulVecLin ∧
      N + 1 ≤ n ∧ Module.finrank F (codeOfPointSet e) + (N + 1) = n := by
  have hsurj := surjective_mulVecLin_parityCheckOfPointSet_of_forall_isRhoCovered e hcov
  have hrank : (parityCheckOfPointSet e).rank = N + 1 :=
    (surjective_mulVecLin_iff_rank_eq _).mp hsurj
  have hle_n : N + 1 ≤ n := by
    have := Matrix.rank_le_card_width (parityCheckOfPointSet e)
    rwa [hrank, Fintype.card_fin] at this
  refine ⟨hsurj, hle_n, ?_⟩
  rw [codeOfPointSet_def, Matrix.finrank_checkedBy, Fintype.card_fin, hrank]; omega

/-- **One-to-one correspondence between saturating sets and covering codes**: for an indexed point
set `e : Fin n ≃ S` in `PG F N` and `1 ≤ R ≤ N + 1`, `S` is `(R - 1)`-saturating in `PG F N` if and
only if `codeOfPointSet e` is an `[n, n - (N + 1)]_F R` covering code. -/
theorem isSaturatingSet_iff_isCoveringCode_codeOfPointSet
    {F : Type*} [Field F] [Fintype F] {N n R : ℕ} {S : Finset (PG F N)}
    (e : Fin n ≃ S) (hR : 1 ≤ R) (hRN : R ≤ N + 1) :
    IsSaturatingSet (S : Set (PG F N)) (R - 1) ↔
      IsCoveringCode (codeOfPointSet e) (N + 1) R := by
  classical
  have hdim_amb : Module.finrank F (Fin (N + 1) → F) = N + 1 := Module.finrank_fin_fun F
  constructor
  · rintro ⟨hcov, hmin⟩
    obtain ⟨hsurj, hle_n, hfinrank⟩ := rank_and_finrank_codeOfPointSet e hcov
    have hcov_le : TauCeti.coveringRadius (codeOfPointSet e : Set (Fin n → F)) ≤ R := by
      rw [isParityCheckMatrix_coveringRadius_le_iff
        (isParityCheckMatrix_parityCheckOfPointSet e) hsurj,
        ← forall_mem_span_card_le_iff_column_comb e R]
      have hcov' := (forall_isRhoCovered_iff_forall_mem_span_card_le
        (S := (S : Set (PG F N))) (ρ := R - 1) (by omega)).mp hcov
      simpa [Nat.sub_add_cancel hR] using hcov'
    refine ⟨hle_n, hfinrank, le_antisymm hcov_le ?_⟩
    by_contra hlt; push Not at hlt
    have hle_sub : TauCeti.coveringRadius (codeOfPointSet e : Set (Fin n → F)) ≤ R - 1 := by omega
    rw [isParityCheckMatrix_coveringRadius_le_iff
      (isParityCheckMatrix_parityCheckOfPointSet e) hsurj] at hle_sub
    rcases eq_or_lt_of_le hR with rfl | hR2
    · obtain ⟨s, hs0, c, _, hsum⟩ := hle_sub (Pi.single (0 : Fin (N + 1)) (1 : F))
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs0), Finset.sum_empty] at hsum
      have h0 := congrFun hsum.symm (0 : Fin (N + 1))
      simp at h0
    · have hspan := (forall_mem_span_card_le_iff_column_comb e (R - 1)).mpr hle_sub
      have hrho2 : ∀ P : PG F N, IsRhoCovered (S : Set (PG F N)) (R - 2) P := by
        rw [forall_isRhoCovered_iff_forall_mem_span_card_le (by omega)]
        simpa [show R - 2 + 1 = R - 1 by omega] using hspan
      exact hmin (R - 2) (by omega) hrho2
  · rintro ⟨hle_n, hfinrank, hcov_eq⟩
    have hrank_le : (parityCheckOfPointSet e).rank ≤ N + 1 := by
      simpa [Fintype.card_fin] using Matrix.rank_le_card_height (parityCheckOfPointSet e)
    have hrank : (parityCheckOfPointSet e).rank = N + 1 := by
      rw [codeOfPointSet_def, Matrix.finrank_checkedBy, Fintype.card_fin] at hfinrank; omega
    have hsurj : Function.Surjective (parityCheckOfPointSet e).mulVecLin :=
      (surjective_mulVecLin_iff_rank_eq _).mpr hrank
    have hcov_R : ∀ P : PG F N, IsRhoCovered (S : Set (PG F N)) (R - 1) P := by
      rw [forall_isRhoCovered_iff_forall_mem_span_card_le (by omega)]
      have hle_R : TauCeti.coveringRadius (codeOfPointSet e : Set (Fin n → F)) ≤ R := hcov_eq.le
      rw [isParityCheckMatrix_coveringRadius_le_iff
        (isParityCheckMatrix_parityCheckOfPointSet e) hsurj,
        ← forall_mem_span_card_le_iff_column_comb e R] at hle_R
      simpa [Nat.sub_add_cancel hR] using hle_R
    refine ⟨hcov_R, fun ρ' hlt hcov' ↦ ?_⟩
    have hle' : TauCeti.coveringRadius (codeOfPointSet e : Set (Fin n → F)) ≤ ρ' + 1 := by
      rw [isParityCheckMatrix_coveringRadius_le_iff
        (isParityCheckMatrix_parityCheckOfPointSet e) hsurj,
        ← forall_mem_span_card_le_iff_column_comb e (ρ' + 1)]
      exact fun P ↦ let ⟨T, hTS, hcard, _, hmem⟩ := hcov' P; ⟨T, hTS, hcard.le, hmem⟩
    omega

/-- For `1 ≤ R`, every `(R - 1)`-saturating finite point set `S` in `PG F R` has strictly more
than `R + 1` points (`R + 1 < n`). -/
theorem lt_card_of_isSaturatingSet_sub_one {F : Type*} [Field F] {R n : ℕ}
    {S : Finset (PG F R)} (e : Fin n ≃ S) (hR : 1 ≤ R)
    (hsat : IsSaturatingSet (S : Set (PG F R)) (R - 1)) :
    R + 1 < n := by
  obtain ⟨hsurj, hle_n, _⟩ := rank_and_finrank_codeOfPointSet e hsat.1
  refine lt_of_le_of_ne hle_n fun heq ↦ ?_
  subst heq
  let v : Fin (R + 1) → (Fin (R + 1) → F) := fun j ↦ (e j).1.rep
  have hspan_top : Submodule.span F (Set.range v) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨c, hc⟩ := hsurj y
    rw [Matrix.mulVecLin_apply, mulVec_eq_sum_col] at hc
    rw [← hc]; exact sum_mem fun j _ ↦ Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)
  have hli : LinearIndependent F v := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan_top, finrank_top,
      Module.finrank_fin_fun, Fintype.card_fin]
  let b : Module.Basis (Fin (R + 1)) F (Fin (R + 1) → F) := Module.Basis.mk hli hspan_top.ge
  let w : Fin (R + 1) → F := ∑ j : Fin (R + 1), b j
  have hw_repr : ∀ j : Fin (R + 1), b.repr w j = 1 := fun j ↦ by
    simp [w, map_sum, Finsupp.single_apply]
  have hw0 : w ≠ 0 := fun h0 ↦ one_ne_zero ((hw_repr 0).symm.trans (by simp [h0]))
  obtain ⟨T, hTS, hT_card, _, hPT⟩ := hsat.1 (Projectivization.mk F w hw0)
  have hT_lt : T.card < S.card := by
    rw [← Fintype.card_coe S, ← Fintype.card_congr e, Fintype.card_fin]; omega
  have hssub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨fun x hx ↦ hTS hx, fun hEq ↦ hT_lt.ne (congrArg Finset.card hEq)⟩
  obtain ⟨x₀, hx₀S, hx₀T⟩ := Finset.exists_of_ssubset hssub
  let j₀ : Fin (R + 1) := e.symm ⟨x₀, hx₀S⟩
  have hw_span : w ∈ Submodule.span F (Projectivization.rep '' (T : Set (PG F R))) := by
    rw [← Projectivization.Subspace.submodule_span_eq_span_rep]
    exact (Projectivization.Subspace.mem_submodule_iff _ hw0).mpr hPT
  let φ : (Fin (R + 1) → F) →ₗ[F] F := (Finsupp.lapply j₀).comp b.repr.toLinearMap
  have hφ_zero : ∀ u ∈ Submodule.span F (Projectivization.rep '' (T : Set (PG F R))), φ u = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ (map_zero φ) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
      (fun a _ _ h₁ ↦ by simp [h₁]) hu
    rintro _ ⟨x, hxT, rfl⟩
    let j : Fin (R + 1) := e.symm ⟨x, hTS hxT⟩
    have hjj₀ : j ≠ j₀ := fun h ↦ hx₀T <| by
      have heq_x : x = x₀ := congrArg Subtype.val (e.symm.injective h)
      exact heq_x ▸ hxT
    have hbj : b j = x.rep := by simp [b, v, j]
    rw [← hbj]; simp [φ, hjj₀]
  exact one_ne_zero ((hw_repr j₀).symm.trans (hφ_zero w hw_span))

/-- For `1 ≤ R` and an `(R - 1)`-saturating set `S` in `PG F R`, `codeOfPointSet e` is nonzero. -/
theorem codeOfPointSet_ne_bot {F : Type*} [Field F] {R n : ℕ} {S : Finset (PG F R)}
    (e : Fin n ≃ S) (hR : 1 ≤ R) (hsat : IsSaturatingSet (S : Set (PG F R)) (R - 1)) :
    codeOfPointSet e ≠ ⊥ := by
  have hlt := lt_card_of_isSaturatingSet_sub_one e hR hsat
  obtain ⟨_, _, hfinrank⟩ := rank_and_finrank_codeOfPointSet e hsat.1
  intro hbot; rw [hbot, finrank_bot] at hfinrank; omega

/-- If `S ⊆ PG F R` (`1 ≤ R`) is `(R - 1)`-saturating and in `R`-general position, the minimum
distance of `codeOfPointSet e` satisfies `R + 1 ≤ d ≤ R + 2`. -/
theorem hammingMinDist_codeOfPointSet_bounds {F : Type*} [Field F] [DecidableEq F] {R n : ℕ}
    {S : Finset (PG F R)} (e : Fin n ≃ S) (hR : 1 ≤ R)
    (hsat : IsSaturatingSet (S : Set (PG F R)) (R - 1))
    (hgp : Projectivization.InGeneralPosition R (fun x : S ↦ x.1)) :
    R + 1 ≤ (codeOfPointSet e : Set (Fin n → F)).hammingMinDist ∧
      (codeOfPointSet e : Set (Fin n → F)).hammingMinDist ≤ R + 2 := by
  have hne := codeOfPointSet_ne_bot e hR hsat
  obtain ⟨_, _, hfinrank⟩ := rank_and_finrank_codeOfPointSet e hsat.1
  refine ⟨?_, ?_⟩
  · rw [TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hne
      (isParityCheckMatrix_parityCheckOfPointSet e) (by omega)]
    intro s hs
    have hind := (hgp.comp_injective e.injective) s (by omega)
    rwa [Projectivization.independent_iff] at hind
  · have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hne
    rw [Fintype.card_fin] at hsing; omega

/-- Under the hypotheses of `hammingMinDist_codeOfPointSet_bounds`, `codeOfPointSet e` is MDS if
and only if `S` is in `(R + 1)`-general position in `PG F R`. -/
theorem isMDS_codeOfPointSet_iff {F : Type*} [Field F] [DecidableEq F] {R n : ℕ}
    {S : Finset (PG F R)} (e : Fin n ≃ S) (hR : 1 ≤ R)
    (hsat : IsSaturatingSet (S : Set (PG F R)) (R - 1)) :
    TauCeti.IsMDS (codeOfPointSet e) ↔
      Projectivization.InGeneralPosition (R + 1) (fun x : S ↦ x.1) := by
  have hne := codeOfPointSet_ne_bot e hR hsat
  obtain ⟨_, _, hfinrank⟩ := rank_and_finrank_codeOfPointSet e hsat.1
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hne
  rw [Fintype.card_fin] at hsing
  rw [TauCeti.isMDS_iff_of_ne_bot hne, Fintype.card_fin]
  have heq : (Module.finrank F (codeOfPointSet e) +
      (codeOfPointSet e : Set (Fin n → F)).hammingMinDist = n + 1) ↔
      R + 2 ≤ (codeOfPointSet e : Set (Fin n → F)).hammingMinDist := by omega
  rw [heq, TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hne
    (isParityCheckMatrix_parityCheckOfPointSet e) (by omega),
    ← Projectivization.inGeneralPosition_comp_equiv_iff e, Projectivization.inGeneralPosition_iff]
  refine forall_congr' fun s ↦ ?_
  rw [Projectivization.independent_iff]
  exact ⟨fun h hs ↦ h (by omega), fun h hs ↦ h (by omega)⟩

/-- If `S ⊆ PG F R` (`1 ≤ R`) is `(R - 1)`-saturating and in `R`-general position,
`codeOfPointSet e` is almost MDS if and only if `S` is not in `(R + 1)`-general position (i.e.,
some `R + 1` points of `S` lie in a common hyperplane). -/
theorem isAMDS_codeOfPointSet_iff {F : Type*} [Field F] [DecidableEq F] {R n : ℕ}
    {S : Finset (PG F R)} (e : Fin n ≃ S) (hR : 1 ≤ R)
    (hsat : IsSaturatingSet (S : Set (PG F R)) (R - 1))
    (hgp : Projectivization.InGeneralPosition R (fun x : S ↦ x.1)) :
    TauCeti.IsAMDS (codeOfPointSet e) ↔
      ¬ Projectivization.InGeneralPosition (R + 1) (fun x : S ↦ x.1) := by
  have hne := codeOfPointSet_ne_bot e hR hsat
  have hbounds := hammingMinDist_codeOfPointSet_bounds e hR hsat hgp
  obtain ⟨_, _, hfinrank⟩ := rank_and_finrank_codeOfPointSet e hsat.1
  rw [← isMDS_codeOfPointSet_iff e hR hsat, TauCeti.isMDS_iff_of_ne_bot hne,
    TauCeti.isAMDS_iff_of_ne_bot hne, Fintype.card_fin]
  omega

/-- Under the hypotheses of `isAMDS_codeOfPointSet_iff`, `codeOfPointSet e` has minimum distance
`R + 1` if and only if `S` is not in `(R + 1)`-general position. -/
theorem hammingMinDist_codeOfPointSet_eq_add_one_iff {F : Type*} [Field F] [DecidableEq F]
    {R n : ℕ} {S : Finset (PG F R)} (e : Fin n ≃ S) (hR : 1 ≤ R)
    (hsat : IsSaturatingSet (S : Set (PG F R)) (R - 1))
    (hgp : Projectivization.InGeneralPosition R (fun x : S ↦ x.1)) :
    (codeOfPointSet e : Set (Fin n → F)).hammingMinDist = R + 1 ↔
      ¬ Projectivization.InGeneralPosition (R + 1) (fun x : S ↦ x.1) := by
  have hne := codeOfPointSet_ne_bot e hR hsat
  obtain ⟨_, _, hfinrank⟩ := rank_and_finrank_codeOfPointSet e hsat.1
  rw [← isAMDS_codeOfPointSet_iff e hR hsat hgp, TauCeti.isAMDS_iff_of_ne_bot hne,
    Fintype.card_fin]
  omega

/-- Combined covering-code and AMDS package for `codeOfPointSet e` when `S ⊆ PG F R` (`1 ≤ R`) is
`(R - 1)`-saturating, in `R`-general position, and not in `(R + 1)`-general position. -/
theorem isCoveringCodeWithDist_codeOfPointSet_of_not_inGeneralPosition
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {R n : ℕ} {S : Finset (PG F R)}
    (e : Fin n ≃ S) (hR : 1 ≤ R)
    (hsat : IsSaturatingSet (S : Set (PG F R)) (R - 1))
    (hgp : Projectivization.InGeneralPosition R (fun x : S ↦ x.1))
    (hngp : ¬ Projectivization.InGeneralPosition (R + 1) (fun x : S ↦ x.1)) :
    IsCoveringCodeWithDist (codeOfPointSet e) (R + 1) (R + 1) R ∧
      TauCeti.IsAMDS (codeOfPointSet e) :=
  ⟨⟨(isSaturatingSet_iff_isCoveringCode_codeOfPointSet e hR (by omega)).mp hsat,
      (hammingMinDist_codeOfPointSet_eq_add_one_iff e hR hsat hgp).mpr hngp⟩,
    (isAMDS_codeOfPointSet_iff e hR hsat hgp).mpr hngp⟩

end PointSetCode

/-! ### 5. Unconditional existence, `lengthFun`, `minSaturatingSize`, and Eq. (1.1) -/

private lemma single_ne_zero_fin (F : Type*) [Field F] {m : ℕ} (j : Fin m) :
    (Pi.single j (1 : F) : Fin m → F) ≠ 0 := by
  intro h
  have := congrFun h j
  simp at this

/-- For every field `F` and `ρ ≤ N`, there exists a `ρ`-saturating set in `PG F N`. -/
theorem exists_isSaturatingSet (F : Type*) [Field F] {N ρ : ℕ} (hρ : ρ ≤ N) :
    ∃ S : Set (PG F N), IsSaturatingSet S ρ := by
  classical
  let idx : Fin ρ → Fin (N + 1) := fun i ↦ ⟨i.1, by omega⟩
  let basisPt : Fin ρ → PG F N := fun i ↦
    Projectivization.mk F (Pi.single (idx i) (1 : F)) (single_ne_zero_fin F (idx i))
  let U : Submodule F (Fin (N + 1) → F) :=
    { carrier := {v | ∀ i : Fin ρ, v (idx i) = 0}
      add_mem' := fun ha hb i ↦ by simp [ha i, hb i]
      zero_mem' := fun _ ↦ rfl
      smul_mem' := fun _ _ hx i ↦ by simp [hx i] }
  let S : Set (PG F N) := Set.range basisPt ∪ (U.projectivization : Set (PG F N))
  have hbasis_inj : Function.Injective basisPt := fun i₁ i₂ heq ↦ by
    by_contra hne
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _
      (single_ne_zero_fin F (idx i₁)) (single_ne_zero_fin F (idx i₂))).mp heq
    have hval := congrFun hc (idx i₁)
    have hidx : idx i₁ ≠ idx i₂ := fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin (N + 1) → ℕ) h))
    simp [Pi.single_eq_of_ne hidx] at hval
  have hbasis_last : ∀ i : Fin ρ, (basisPt i).rep (Fin.last N) = 0 := fun i ↦ by
    let v_i : Fin (N + 1) → F := Pi.single (idx i) (1 : F)
    have hv_i : v_i ≠ 0 := single_ne_zero_fin F (idx i)
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v_i hv_i
    have hidx : (Fin.last N : Fin (N + 1)) ≠ idx i := fun h ↦ by
      have hv : N = i.1 := congrArg Fin.val h
      omega
    have hrep : (basisPt i).rep = (a : F) • v_i := by
      simpa [basisPt, v_i, Units.smul_def] using ha.symm
    simp [hrep, v_i, Pi.single_eq_of_ne hidx]
  have hother_coord : ∀ Q ∈ S, ∀ i : Fin ρ, Q ≠ basisPt i → Q.rep (idx i) = 0 := by
    rintro Q (⟨k, rfl⟩ | hQU) i hne
    · have hki : k ≠ i := fun h ↦ hne (congrArg basisPt h)
      let v_k : Fin (N + 1) → F := Pi.single (idx k) (1 : F)
      have hv_k : v_k ≠ 0 := single_ne_zero_fin F (idx k)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v_k hv_k
      have hidx : idx i ≠ idx k := fun h ↦ hki (Fin.ext (congrArg Fin.val h).symm)
      have hrep : (basisPt k).rep = (a : F) • v_k := by
        simpa [basisPt, v_k, Units.smul_def] using ha.symm
      simp [hrep, v_k, Pi.single_eq_of_ne hidx]
    · exact ((Submodule.mk_mem_projectivization_iff U Q.rep_ne_zero).mp (by rwa [Q.mk_rep])) i
  refine ⟨S, ?_, ?_⟩
  · rw [forall_isRhoCovered_iff_forall_mem_span_card_le (by simp; omega)]
    intro P
    let x := P.rep
    let x₁ : Fin (N + 1) → F := fun j ↦ if j.1 < ρ then x j else 0
    let x₂ : Fin (N + 1) → F := x - x₁
    have hx₂U : x₂ ∈ U := fun i ↦ by simp [x₂, x₁, idx, i.2]
    let T₁ : Finset (PG F N) := Finset.univ.image basisPt
    have hT₁S : (T₁ : Set (PG F N)) ⊆ S := fun _ hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Or.inl ⟨i, rfl⟩
    have hT₁_card : T₁.card = ρ := by
      rw [Finset.card_image_of_injective _ hbasis_inj, Finset.card_univ, Fintype.card_fin]
    have hx₁_span : x₁ ∈ Submodule.span F (Projectivization.rep '' (T₁ : Set (PG F N))) := by
      have hx₁_sum : x₁ = ∑ i : Fin ρ, x (idx i) • Pi.single (idx i) (1 : F) := by
        ext j
        simp only [x₁, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
        by_cases hj : j.1 < ρ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
          have hterm : ∀ i : Fin ρ,
              (if j = idx i then x (idx i) else 0) = if i = ⟨j.1, hj⟩ then x j else 0 := fun i ↦ by
            by_cases hij : i = ⟨j.1, hj⟩
            · subst hij; simp [idx]
            · have hne : j ≠ idx i := fun h ↦ hij (Fin.ext (congrArg Fin.val h).symm)
              simp [hij, hne]
          simp_rw [hterm]; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
          exact (Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr
            fun h ↦ absurd (h ▸ i.2) hj).symm
      rw [hx₁_sum]
      refine sum_mem fun i _ ↦ Submodule.smul_mem _ _ ?_
      let v_i : Fin (N + 1) → F := Pi.single (idx i) (1 : F)
      have hv_i : v_i ≠ 0 := single_ne_zero_fin F (idx i)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v_i hv_i
      have hsingle : v_i = ((a⁻¹ : Fˣ) : F) • (basisPt i).rep := by
        change v_i = a⁻¹ • (basisPt i).rep
        rw [show (basisPt i).rep = a • v_i from ha.symm, inv_smul_smul]
      change v_i ∈ Submodule.span F (Projectivization.rep '' (T₁ : Set (PG F N)))
      rw [hsingle]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨basisPt i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)), rfl⟩)
    rcases eq_or_ne x₂ 0 with hx₂0 | hx₂_ne
    · refine ⟨T₁, hT₁S, by omega, ?_⟩
      have hx_eq : P.rep = x₁ := sub_eq_zero.mp hx₂0
      rw [mem_span_iff_rep_mem_span, hx_eq]; exact hx₁_span
    · let Q₂ : PG F N := Projectivization.mk F x₂ hx₂_ne
      have hQ₂S : Q₂ ∈ S := Or.inr ((Submodule.mk_mem_projectivization_iff U hx₂_ne).mpr hx₂U)
      let T : Finset (PG F N) := insert Q₂ T₁
      refine ⟨T, by rw [Finset.coe_insert]; exact Set.insert_subset hQ₂S hT₁S,
        (Finset.card_insert_le Q₂ T₁).trans (by omega), ?_⟩
      rw [mem_span_iff_rep_mem_span, show P.rep = x₁ + x₂ by simp [x, x₂]]
      refine add_mem (Submodule.span_mono
        (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert Q₂ T₁))) hx₁_span) ?_
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F x₂ hx₂_ne
      have hx₂_rep : x₂ = ((a⁻¹ : Fˣ) : F) • Q₂.rep := by
        change _ = a⁻¹ • Q₂.rep
        rw [show Q₂.rep = a • x₂ from ha.symm, inv_smul_smul]
      rw [hx₂_rep]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨Q₂, Finset.mem_coe.mpr (Finset.mem_insert_self Q₂ T₁), rfl⟩)
  · intro ρ' hlt hcov'
    let w : Fin (N + 1) → F := fun _ ↦ 1
    have hw0 : w ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    obtain ⟨T, hTS, hT_card, _, hPT⟩ := hcov' (Projectivization.mk F w hw0)
    have hw_span : w ∈ Submodule.span F (Projectivization.rep '' (T : Set (PG F N))) := by
      rw [← Projectivization.Subspace.submodule_span_eq_span_rep]
      exact (Projectivization.Subspace.mem_submodule_iff _ hw0).mpr hPT
    have hbasis_mem : ∀ i : Fin ρ, basisPt i ∈ T := fun i ↦ by
      by_contra hiT
      let π : (Fin (N + 1) → F) →ₗ[F] F := LinearMap.proj (idx i)
      have hzero : ∀ u ∈ Submodule.span F (Projectivization.rep '' (T : Set (PG F N))),
          π u = 0 := fun u hu ↦
        Submodule.span_induction (fun _ ⟨Q, hQT, hQu⟩ ↦ hQu ▸
          hother_coord Q (hTS hQT) i (fun hEq ↦ hiT (hEq ▸ hQT)))
          (map_zero π) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hu
      exact one_ne_zero ((show π w = 1 from rfl).symm.trans (hzero w hw_span))
    have hex_last : ∃ Q ∈ T, Q.rep (Fin.last N) ≠ 0 := by
      by_contra hall0; push Not at hall0
      let π : (Fin (N + 1) → F) →ₗ[F] F := LinearMap.proj (Fin.last N)
      have hzero : ∀ u ∈ Submodule.span F (Projectivization.rep '' (T : Set (PG F N))),
          π u = 0 := fun u hu ↦
        Submodule.span_induction (fun _ ⟨Q, hQT, hQu⟩ ↦ hQu ▸ hall0 Q hQT)
          (map_zero π) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hu
      exact one_ne_zero ((show π w = 1 from rfl).symm.trans (hzero w hw_span))
    obtain ⟨Q₀, hQ₀T, hQ₀_last⟩ := hex_last
    let T₁ : Finset (PG F N) := Finset.univ.image basisPt
    have hQ₀_not_T₁ : Q₀ ∉ T₁ := fun hmem ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem; exact hQ₀_last (hbasis_last i)
    have hins_sub : insert Q₀ T₁ ⊆ T := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx₁
      · exact hQ₀T
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₁; exact hbasis_mem i
    have hins_card : (insert Q₀ T₁).card = ρ + 1 := by
      rw [Finset.card_insert_of_notMem hQ₀_not_T₁,
        Finset.card_image_of_injective _ hbasis_inj, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hins_sub; omega

/-- Over any finite field `F` and `1 ≤ R ≤ r`, there exists an `[n, n - r]_F R` linear covering
code of some finite length `n`. -/
theorem exists_isCoveringCode (F : Type*) [Field F] [Fintype F]
    {r R : ℕ} (hR : 1 ≤ R) (hr : R ≤ r) :
    ∃ (n : ℕ) (C : TauCeti.LinearCode F (Fin n)), IsCoveringCode C r R := by
  classical
  obtain ⟨S, hS⟩ := exists_isSaturatingSet F (N := r - 1) (ρ := R - 1) (by omega)
  let S_fin : Finset (PG F (r - 1)) := S.toFinset
  let e : Fin (Fintype.card S_fin) ≃ S_fin := (Fintype.equivFin S_fin).symm
  have hS_coe : (S_fin : Set (PG F (r - 1))) = S := Set.coe_toFinset S
  rw [← hS_coe] at hS
  have hcov := (isSaturatingSet_iff_isCoveringCode_codeOfPointSet e hR (by omega)).mp hS
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hcov
  exact ⟨Fintype.card S_fin, codeOfPointSet e, hcov⟩

/-- **The length function** $\ell_F(r, R)$: the minimum possible length `n` of an `[n, n - r]_F R`
linear covering code over a finite field `F`. -/
noncomputable def lengthFun (F : Type*) [Field F] [Fintype F] (r R : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ C : TauCeti.LinearCode F (Fin n), IsCoveringCode C r R}

/-- Definitional characterization of `lengthFun`. -/
theorem lengthFun_def (F : Type*) [Field F] [Fintype F] (r R : ℕ) :
    lengthFun F r R = sInf {n : ℕ | ∃ C : TauCeti.LinearCode F (Fin n), IsCoveringCode C r R} := by
  rfl

/-- Any `[n, n - r]_F R` covering code gives an upper bound `lengthFun F r R ≤ n`. -/
theorem lengthFun_le {F : Type*} [Field F] [Fintype F] {n r R : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsCoveringCode C r R) :
    lengthFun F r R ≤ n := by
  rw [lengthFun_def]
  exact Nat.sInf_le (s := {m : ℕ | ∃ D : TauCeti.LinearCode F (Fin m), IsCoveringCode D r R})
    ⟨C, hC⟩

/-- For `1 ≤ R ≤ r`, `lengthFun F r R` is attained by an `[ell, ell - r]_F R` covering code. -/
theorem exists_isCoveringCode_lengthFun (F : Type*) [Field F] [Fintype F]
    {r R : ℕ} (hR : 1 ≤ R) (hr : R ≤ r) :
    ∃ C : TauCeti.LinearCode F (Fin (lengthFun F r R)), IsCoveringCode C r R := by
  rw [lengthFun_def]
  obtain ⟨n, C, hC⟩ := exists_isCoveringCode F hR hr
  exact Nat.sInf_mem (s := {m : ℕ | ∃ D : TauCeti.LinearCode F (Fin m), IsCoveringCode D r R})
    ⟨n, C, hC⟩

/-- **Minimum saturating set size** $s_F(N, \rho)$: the minimum cardinality of a `ρ`-saturating
subset of `PG F N`. -/
noncomputable def minSaturatingSize (F : Type*) [Field F] (N ρ : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ S : Set (PG F N), S.ncard = n ∧ IsSaturatingSet S ρ}

/-- Definitional expansion of `minSaturatingSize`. -/
theorem minSaturatingSize_def (F : Type*) [Field F] (N ρ : ℕ) :
    minSaturatingSize F N ρ =
      sInf {n : ℕ | ∃ S : Set (PG F N), S.ncard = n ∧ IsSaturatingSet S ρ} := by
  rfl

/-- Any `ρ`-saturating set `S ⊆ PG F N` satisfies `minSaturatingSize F N ρ ≤ S.ncard`. -/
theorem minSaturatingSize_le {F : Type*} [Field F] {N ρ : ℕ}
    {S : Set (PG F N)} (hS : IsSaturatingSet S ρ) :
    minSaturatingSize F N ρ ≤ S.ncard := by
  rw [minSaturatingSize_def]
  exact Nat.sInf_le (s := {m : ℕ | ∃ T : Set (PG F N), T.ncard = m ∧ IsSaturatingSet T ρ})
    ⟨S, rfl, hS⟩

/-- For `ρ ≤ N`, `minSaturatingSize F N ρ` is attained by a `ρ`-saturating set in `PG F N`. -/
theorem exists_isSaturatingSet_minSaturatingSize (F : Type*) [Field F] [Finite F]
    {N ρ : ℕ} (hρ : ρ ≤ N) :
    ∃ S : Set (PG F N), S.ncard = minSaturatingSize F N ρ ∧ IsSaturatingSet S ρ := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [minSaturatingSize_def]
  obtain ⟨S, hS⟩ := exists_isSaturatingSet F hρ
  exact Nat.sInf_mem (s := {m : ℕ | ∃ T : Set (PG F N), T.ncard = m ∧ IsSaturatingSet T ρ})
    ⟨S.ncard, S, rfl, hS⟩

/-! ### 6. Field ring-isomorphism invariance and Eq. (1.1) -/

private def piRingEquivSemilinear {F₁ F₂ : Type*} [Field F₁] [Field F₂] (e : F₁ ≃+* F₂) (m : ℕ) :
    (Fin m → F₁) ≃ₛₗ[(e : F₁ →+* F₂)] (Fin m → F₂) where
  toFun x i := e (x i)
  invFun y i := e.symm (y i)
  left_inv x := funext fun i ↦ e.symm_apply_apply (x i)
  right_inv y := funext fun i ↦ e.apply_symm_apply (y i)
  map_add' x y := funext fun i ↦ map_add e (x i) (y i)
  map_smul' c x := funext fun i ↦ map_mul e c (x i)

private lemma isCoveringCode_transport {K₁ K₂ : Type*} [Field K₁] [Fintype K₁]
    [Field K₂] [Fintype K₂] (σ : K₁ ≃+* K₂) {n r R : ℕ}
    {C : TauCeti.LinearCode K₁ (Fin n)} (hC : IsCoveringCode C r R) :
    ∃ C' : TauCeti.LinearCode K₂ (Fin n), IsCoveringCode C' r R := by
  classical
  rcases hC with ⟨hrn, hdim, hcov⟩
  let φ := piRingEquivSemilinear σ n
  let C' : TauCeti.LinearCode K₂ (Fin n) := C.map φ.toLinearMap
  have hfinrank : Module.finrank K₂ C' = Module.finrank K₁ C := by
    let g := φ.submoduleMap C
    simpa only [Cardinal.toNat_lift, Module.finrank] using
      (congrArg Cardinal.toNat
        (lift_rank_eq_of_equiv_equiv (σ : K₁ →+* K₂) g.toAddEquiv σ.bijective
          (fun a x ↦ g.map_smulₛₗ a x))).symm
  have hdist : ∀ x y : Fin n → K₁, hammingDist (φ x) (φ y) = hammingDist x y := fun x y ↦ by
    simp [hammingDist, φ, piRingEquivSemilinear, σ.injective.eq_iff]
  have hcov_iff : ∀ k : ℕ,
      TauCeti.coveringRadius (C' : Set (Fin n → K₂)) ≤ k ↔
        TauCeti.coveringRadius (C : Set (Fin n → K₁)) ≤ k := fun k ↦ by
    rw [TauCeti.coveringRadius_le_iff ⟨0, C'.zero_mem⟩,
      TauCeti.coveringRadius_le_iff ⟨0, C.zero_mem⟩]
    constructor
    · intro h x
      obtain ⟨z', hz', hball⟩ := h (φ x)
      obtain ⟨z, hzC, rfl⟩ := Submodule.mem_map.mp hz'
      rw [TauCeti.mem_hammingBall] at hball
      change hammingDist (φ z) (φ x) ≤ k at hball
      rw [hdist] at hball
      exact ⟨z, hzC, TauCeti.mem_hammingBall.mpr hball⟩
    · intro h y
      obtain ⟨z, hzC, hball⟩ := h (φ.symm y)
      refine ⟨φ z, Submodule.mem_map_of_mem hzC, ?_⟩
      rw [TauCeti.mem_hammingBall] at hball ⊢
      have hy : y = φ (φ.symm y) := (φ.apply_symm_apply y).symm
      rw [hy, hdist]; exact hball
  refine ⟨C', hrn, by rw [hfinrank, hdim], le_antisymm ((hcov_iff R).mpr hcov.le) ?_⟩
  by_contra hlt
  have hle : TauCeti.coveringRadius (C : Set (Fin n → K₁)) ≤
      TauCeti.coveringRadius (C' : Set (Fin n → K₂)) := (hcov_iff _).mp le_rfl
  omega

/-- Field isomorphism invariance of `lengthFun`: isomorphic finite fields have identical length
functions. -/
theorem lengthFun_congr {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂] [Fintype F₂]
    (e : F₁ ≃+* F₂) (r R : ℕ) :
    lengthFun F₁ r R = lengthFun F₂ r R := by
  rw [lengthFun_def, lengthFun_def]; congr 1; ext n; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨C, hC⟩ ↦ isCoveringCode_transport e hC,
    fun ⟨C', hC'⟩ ↦ isCoveringCode_transport e.symm hC'⟩

private lemma isRhoCovered_image_semilinear {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (σ : K₁ ≃+* K₂) {N : ℕ} (S : Set (PG K₁ N)) (k : ℕ)
    (hcov : ∀ P : PG K₁ N, IsRhoCovered S k P) :
    ∀ Q : PG K₂ N, IsRhoCovered
      (Projectivization.semilinearMapEquiv (piRingEquivSemilinear σ (N + 1)) '' S) k Q := by
  intro Q
  let φ := piRingEquivSemilinear σ (N + 1)
  let ψ : PG K₁ N ≃ PG K₂ N := Projectivization.semilinearMapEquiv φ
  obtain ⟨T, hTS, hT_card, hT_ind, hPT⟩ := hcov (ψ.symm Q)
  let T' : Finset (PG K₂ N) := T.map ψ.toEmbedding
  refine ⟨T', ?_, by simpa [T'] using hT_card, ?_, ?_⟩
  · intro q hq
    obtain ⟨x, hxT, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hq)
    exact ⟨x, hTS hxT, rfl⟩
  · have hind_map := hT_ind.semilinearMap φ.toLinearMap φ.injective
    let eqT : T' ≃ T :=
      ⟨fun y ↦ ⟨ψ.symm y.1, by
          obtain ⟨x, hxT, hxy⟩ := Finset.mem_map.mp y.2
          have hxy' : x = ψ.symm y.1 := (Equiv.symm_apply_eq ψ).mpr hxy.symm |>.symm
          exact hxy' ▸ hxT⟩,
        fun x ↦ ⟨ψ x.1, Finset.mem_map_of_mem ψ.toEmbedding x.2⟩,
        fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1),
        fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)⟩
    have hcomp : Projectivization.Independent
        (fun y : T' ↦ (Projectivization.map φ.toLinearMap φ.injective) (eqT y).1) :=
      Projectivization.independent_iff.mpr
        ((Projectivization.independent_iff.mp hind_map).comp eqT eqT.injective)
    convert hcomp using 1
    ext y
    exact (ψ.apply_symm_apply y.1).symm
  · have hmap_mem : Projectivization.map φ.toLinearMap φ.injective (ψ.symm Q) ∈
        Projectivization.Subspace.map φ.toLinearMap φ.injective
          (Projectivization.Subspace.span (T : Set (PG K₁ N))) :=
      (Projectivization.Subspace.mem_map_iff φ.toLinearMap φ.injective _).mpr
        ⟨ψ.symm Q, hPT, rfl⟩
    change ψ (ψ.symm Q) ∈ Projectivization.Subspace.map φ.toLinearMap φ.injective
      (Projectivization.Subspace.span (T : Set (PG K₁ N))) at hmap_mem
    rw [ψ.apply_symm_apply] at hmap_mem
    have hle : Projectivization.Subspace.map φ.toLinearMap φ.injective
        (Projectivization.Subspace.span (T : Set (PG K₁ N))) ≤
        Projectivization.Subspace.span (T' : Set (PG K₂ N)) := by
      rw [Projectivization.Subspace.map_le_iff_le_comap,
        Projectivization.Subspace.span_le_subspace_iff]
      intro x hxT
      rw [SetLike.mem_coe, Projectivization.Subspace.mem_comap_iff]
      exact Projectivization.Subspace.subset_span _
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem ψ.toEmbedding hxT))
    exact hle hmap_mem

private lemma isSaturatingSet_image_semilinear {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (σ : K₁ ≃+* K₂) {N ρ : ℕ} {S : Set (PG K₁ N)} (hS : IsSaturatingSet S ρ) :
    IsSaturatingSet
      (Projectivization.semilinearMapEquiv (piRingEquivSemilinear σ (N + 1)) '' S) ρ := by
  rcases hS with ⟨hcov, hmin⟩
  let ψ : PG K₁ N ≃ PG K₂ N :=
    Projectivization.semilinearMapEquiv (piRingEquivSemilinear σ (N + 1))
  refine ⟨isRhoCovered_image_semilinear σ S ρ hcov, fun ρ' hlt hcov' ↦ hmin ρ' hlt ?_⟩
  have hback := isRhoCovered_image_semilinear σ.symm (ψ '' S) ρ' hcov'
  have himg :
      Projectivization.semilinearMapEquiv (piRingEquivSemilinear σ.symm (N + 1)) '' (ψ '' S) =
        S := by
    ext x; simp only [Set.mem_image]; constructor
    · rintro ⟨_, ⟨z, hzS, rfl⟩, rfl⟩
      have hsymm :
          Projectivization.semilinearMapEquiv (piRingEquivSemilinear σ.symm (N + 1)) (ψ z) = z :=
        ψ.symm_apply_apply z
      rwa [hsymm]
    · exact fun hxS ↦ ⟨ψ x, ⟨x, hxS, rfl⟩, ψ.symm_apply_apply x⟩
  rwa [himg] at hback

/-- Field isomorphism invariance of `minSaturatingSize`: isomorphic fields have identical
minimum saturating set sizes. -/
theorem minSaturatingSize_congr {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (N ρ : ℕ) :
    minSaturatingSize F₁ N ρ = minSaturatingSize F₂ N ρ := by
  rw [minSaturatingSize_def, minSaturatingSize_def]; congr 1; ext n; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, rfl, hS⟩
    let ψ := Projectivization.semilinearMapEquiv (piRingEquivSemilinear e (N + 1))
    exact ⟨ψ '' S, Set.ncard_image_of_injective S ψ.injective,
      isSaturatingSet_image_semilinear e hS⟩
  · rintro ⟨S', rfl, hS'⟩
    let ψ := Projectivization.semilinearMapEquiv (piRingEquivSemilinear e.symm (N + 1))
    exact ⟨ψ '' S', Set.ncard_image_of_injective S' ψ.injective,
      isSaturatingSet_image_semilinear e.symm hS'⟩

/-- **Fundamental equality between the length function and minimum saturating set size**: for every
finite field `F` and `1 ≤ R ≤ r`, `lengthFun F r R = minSaturatingSize F (r - 1) (R - 1)`. -/
theorem lengthFun_eq_minSaturatingSize (F : Type*) [Field F] [Fintype F]
    {r R : ℕ} (hR : 1 ≤ R) (hr : R ≤ r) :
    lengthFun F r R = minSaturatingSize F (r - 1) (R - 1) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS_card, hS_sat⟩ :=
      exists_isSaturatingSet_minSaturatingSize F (N := r - 1) (ρ := R - 1) (by omega)
    let S_fin : Finset (PG F (r - 1)) := S.toFinset
    let e : Fin (Fintype.card S_fin) ≃ S_fin := (Fintype.equivFin S_fin).symm
    have hS_coe : (S_fin : Set (PG F (r - 1))) = S := Set.coe_toFinset S
    rw [← hS_coe] at hS_sat
    have hcov := (isSaturatingSet_iff_isCoveringCode_codeOfPointSet e hR (by omega)).mp hS_sat
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hcov
    have hn_eq : Fintype.card S_fin = minSaturatingSize F (r - 1) (R - 1) := by
      rw [Fintype.card_coe, ← hS_card, ← hS_coe, Set.ncard_coe_finset]
    exact hn_eq ▸ lengthFun_le hcov
  · set n := lengthFun F r R
    obtain ⟨C, _, hdim, hcov_eq⟩ := exists_isCoveringCode_lengthFun F hR hr
    obtain ⟨H₀, hH₀, hli₀⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C
    have hrow_eq : (r - 1) + 1 = Fintype.card (Fin n) - Module.finrank F C := by
      rw [Fintype.card_fin]; omega
    let reidx : Fin ((r - 1) + 1) ≃ Fin (Fintype.card (Fin n) - Module.finrank F C) :=
      finCongr hrow_eq
    let H : Matrix (Fin ((r - 1) + 1)) (Fin n) F := H₀.submatrix reidx id
    have hH : C.IsParityCheckMatrix H := by
      rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem] at hH₀ ⊢
      intro x; rw [hH₀ x]
      constructor
      · exact fun hx ↦ funext fun i ↦ congrFun hx (reidx i)
      · intro hx; ext i
        have hi := congrFun hx (reidx.symm i)
        simpa [H, Matrix.mulVec, dotProduct] using hi
    have hsurj : Function.Surjective H.mulVecLin :=
      (surjective_mulVecLin_iff_linearIndependent_row H).mpr (hli₀.comp reidx reidx.injective)
    let J : Finset (Fin n) := Finset.univ.filter fun j ↦ H.col j ≠ 0
    have hj_ne : ∀ j ∈ J, H.col j ≠ 0 := fun j hj ↦ (Finset.mem_filter.mp hj).2
    let S_fin : Finset (PG F (r - 1)) :=
      J.attach.image fun j ↦ Projectivization.mk F (H.col j.1) (hj_ne j.1 j.2)
    let S : Set (PG F (r - 1)) := (S_fin : Set (PG F (r - 1)))
    have hS_ncard : S.ncard ≤ n := by
      rw [Set.ncard_coe_finset]
      exact Finset.card_image_le.trans
        (by rw [Finset.card_attach]; exact (Finset.card_le_univ J).trans_eq (Fintype.card_fin n))
    have hbridge : ∀ k : ℕ,
        (∀ y : Fin ((r - 1) + 1) → F, ∃ s : Finset (Fin n), s.card ≤ k ∧
          ∃ c : Fin n → F, (∀ j ∉ s, c j = 0) ∧ ∑ j ∈ s, c j • H.col j = y) ↔
        (∀ P : PG F (r - 1), ∃ T : Finset (PG F (r - 1)),
          (T : Set (PG F (r - 1))) ⊆ S ∧ T.card ≤ k ∧
            P ∈ Projectivization.Subspace.span (T : Set (PG F (r - 1)))) := fun k ↦ by
      constructor
      · intro hcomb P
        obtain ⟨s, hs_card, c, _, hsum⟩ := hcomb P.rep
        let s' : Finset (Fin n) := s.filter fun j ↦ H.col j ≠ 0
        have hs'_ne : ∀ j ∈ s', H.col j ≠ 0 := fun j hj ↦ (Finset.mem_filter.mp hj).2
        let T : Finset (PG F (r - 1)) := s'.attach.image fun j ↦
          Projectivization.mk F (H.col j.1) (hs'_ne j.1 j.2)
        have hTS : (T : Set (PG F (r - 1))) ⊆ S := by
          intro p hp
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
          have hjJ : j.1 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, hs'_ne j.1 j.2⟩
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨j.1, hjJ⟩, Finset.mem_attach _ _, rfl⟩)
        have hT_card : T.card ≤ k := by
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_attach]
          exact (Finset.card_filter_le _ _).trans hs_card
        have hsum' : ∑ j ∈ s', c j • H.col j = P.rep := by
          rw [← hsum]
          exact Finset.sum_subset (Finset.filter_subset _ s) fun j hjs hjs' ↦ by
            have hj0 : H.col j = 0 := by simpa [s', hjs] using hjs'
            simp [hj0]
        refine ⟨T, hTS, hT_card, ?_⟩
        rw [mem_span_iff_rep_mem_span, ← hsum', ← Finset.sum_attach s']
        refine sum_mem fun j _ ↦ Submodule.smul_mem _ (c j.1) ?_
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (H.col j.1) (hs'_ne j.1 j.2)
        have hcol_eq : H.col j.1 =
            ((a⁻¹ : Fˣ) : F) • (Projectivization.mk F (H.col j.1) (hs'_ne j.1 j.2)).rep := by
          rw [← ha, ← Units.smul_def, inv_smul_smul]
        rw [hcol_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨Projectivization.mk F (H.col j.1) (hs'_ne j.1 j.2),
            Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach _ j)), rfl⟩)
      · intro hspan y
        rcases eq_or_ne y 0 with rfl | hy
        · exact ⟨∅, Nat.zero_le k, 0, fun _ _ ↦ rfl, Finset.sum_empty⟩
        · obtain ⟨T, hTS, hT_card, hPT⟩ := hspan (Projectivization.mk F y hy)
          have hpre : ∀ x : T, ∃ j : J,
              Projectivization.mk F (H.col j.1) (hj_ne j.1 j.2) = x.1 := fun x ↦ by
            obtain ⟨j, _, hjx⟩ := Finset.mem_image.mp (hTS x.2); exact ⟨j, hjx⟩
          choose g hg using hpre
          let s : Finset (Fin n) := T.attach.image fun x ↦ (g x).1
          have hs_card : s.card ≤ k :=
            Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hT_card)
          have hy_mem : y ∈ Submodule.span F (Set.range fun j : s ↦ H.col j.1) := by
            have hy_rep : y ∈ Submodule.span F (Projectivization.rep '' (T : Set (PG F (r - 1)))) :=
              by
                rw [← Projectivization.Subspace.submodule_span_eq_span_rep]
                exact (Projectivization.Subspace.mem_submodule_iff _ hy).mpr hPT
            refine Submodule.span_le.mpr ?_ hy_rep
            rintro _ ⟨p, hpT, rfl⟩
            let x : T := ⟨p, hpT⟩
            obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F
              (H.col (g x).1) (hj_ne (g x).1 (g x).2)
            have hp_rep : p.rep = (a : F) • H.col (g x).1 := by
              have hmk := congrArg Projectivization.rep (hg x)
              simpa [x, Units.smul_def] using hmk.symm.trans ha.symm
            rw [hp_rep]
            exact Submodule.smul_mem _ _ (Submodule.subset_span
              ⟨⟨(g x).1, Finset.mem_image_of_mem _ (Finset.mem_attach T x)⟩, rfl⟩)
          obtain ⟨c₀, hc₀⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy_mem
          let c : Fin n → F := fun j ↦ if hj : j ∈ s then c₀ ⟨j, hj⟩ else 0
          refine ⟨s, hs_card, c, fun j hj ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hj, ?_⟩
          rw [← hc₀, ← Finset.sum_coe_sort s]
          exact Finset.sum_congr rfl fun j _ ↦ by
            dsimp [c]; split_ifs with hmem
            · rfl
            · exact absurd j.2 hmem
    have hS_sat : IsSaturatingSet S (R - 1) := by
      refine ⟨?_, fun ρ' hlt hcov' ↦ ?_⟩
      · rw [forall_isRhoCovered_iff_forall_mem_span_card_le (by simp; omega)]
        have hle_R : TauCeti.coveringRadius (C : Set (Fin n → F)) ≤ R := hcov_eq.le
        rw [isParityCheckMatrix_coveringRadius_le_iff hH hsurj, hbridge R] at hle_R
        simpa [Nat.sub_add_cancel hR] using hle_R
      · have hle' : TauCeti.coveringRadius (C : Set (Fin n → F)) ≤ ρ' + 1 := by
          rw [isParityCheckMatrix_coveringRadius_le_iff hH hsurj, hbridge (ρ' + 1)]
          exact fun P ↦ let ⟨T, hTS, hcard, _, hmem⟩ := hcov' P; ⟨T, hTS, hcard.le, hmem⟩
        omega
    exact (minSaturatingSize_le hS_sat).trans hS_ncard

/-! ### 7. Prime-power indexed functions `qLengthFun` and `qMinSaturatingSize` -/

/-- Prime-power indexed length function $\ell_q(r, R)$, defined via `GaloisField p k` when `q = p^k`
is a prime power and returning `0` when `¬ IsPrimePow q`. -/
noncomputable def qLengthFun (q r R : ℕ) : ℕ :=
  if hq : IsPrimePow q then
    let h := (isPrimePow_nat_iff q).mp hq
    let p := h.choose
    let k := h.choose_spec.choose
    have : Fact p.Prime := ⟨h.choose_spec.choose_spec.1⟩
    let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
    lengthFun (GaloisField p k) r R
  else 0

/-- Definitional expansion of `qLengthFun`. -/
theorem qLengthFun_def (q r R : ℕ) :
    qLengthFun q r R =
      if hq : IsPrimePow q then
        let h := (isPrimePow_nat_iff q).mp hq
        let p := h.choose
        let k := h.choose_spec.choose
        have : Fact p.Prime := ⟨h.choose_spec.choose_spec.1⟩
        let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
        lengthFun (GaloisField p k) r R
      else 0 := by
  rfl

/-- When `q` is not a prime power, `qLengthFun q r R = 0`. -/
@[simp]
theorem qLengthFun_of_not_isPrimePow {q : ℕ} (hq : ¬ IsPrimePow q) (r R : ℕ) :
    qLengthFun q r R = 0 := by
  rw [qLengthFun_def]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hq

/-- Prime-power indexed minimum saturating set size $s_q(N, \rho)$, defined via `GaloisField p k`
when `q = p^k` is a prime power and returning `0` when `¬ IsPrimePow q`. -/
noncomputable def qMinSaturatingSize (q N ρ : ℕ) : ℕ :=
  if hq : IsPrimePow q then
    let h := (isPrimePow_nat_iff q).mp hq
    let p := h.choose
    let k := h.choose_spec.choose
    have : Fact p.Prime := ⟨h.choose_spec.choose_spec.1⟩
    minSaturatingSize (GaloisField p k) N ρ
  else 0

/-- Definitional expansion of `qMinSaturatingSize`. -/
theorem qMinSaturatingSize_def (q N ρ : ℕ) :
    qMinSaturatingSize q N ρ =
      if hq : IsPrimePow q then
        let h := (isPrimePow_nat_iff q).mp hq
        let p := h.choose
        let k := h.choose_spec.choose
        have : Fact p.Prime := ⟨h.choose_spec.choose_spec.1⟩
        minSaturatingSize (GaloisField p k) N ρ
      else 0 := by
  rfl

/-- When `q` is not a prime power, `qMinSaturatingSize q N ρ = 0`. -/
@[simp]
theorem qMinSaturatingSize_of_not_isPrimePow {q : ℕ} (hq : ¬ IsPrimePow q) (N ρ : ℕ) :
    qMinSaturatingSize q N ρ = 0 := by
  rw [qMinSaturatingSize_def]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hq

/-- For every finite field `F`, `qLengthFun (Fintype.card F) r R = lengthFun F r R`. -/
@[simp]
theorem qLengthFun_eq_lengthFun (F : Type*) [Field F] [Fintype F] (r R : ℕ) :
    qLengthFun (Fintype.card F) r R = lengthFun F r R := by
  have hq : IsPrimePow (Fintype.card F) := FiniteField.isPrimePow_card F
  rw [qLengthFun_def]
  split_ifs
  set h := (isPrimePow_nat_iff (Fintype.card F)).mp hq
  set p := h.choose
  set k := h.choose_spec.choose
  obtain ⟨hp, hk, hpk⟩ := h.choose_spec.choose_spec
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]
  exact lengthFun_congr (FiniteField.ringEquivOfCardEq hcard) r R

/-- For every finite field `F`,
`qMinSaturatingSize (Fintype.card F) N ρ = minSaturatingSize F N ρ`. -/
@[simp]
theorem qMinSaturatingSize_eq_minSaturatingSize (F : Type*) [Field F] [Fintype F] (N ρ : ℕ) :
    qMinSaturatingSize (Fintype.card F) N ρ = minSaturatingSize F N ρ := by
  have hq : IsPrimePow (Fintype.card F) := FiniteField.isPrimePow_card F
  rw [qMinSaturatingSize_def]
  split_ifs
  set h := (isPrimePow_nat_iff (Fintype.card F)).mp hq
  set p := h.choose
  set k := h.choose_spec.choose
  obtain ⟨hp, hk, hpk⟩ := h.choose_spec.choose_spec
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hpk]
  exact minSaturatingSize_congr (FiniteField.ringEquivOfCardEq hcard) N ρ

/-- Prime-power indexed form of $\ell_q(r, R) = s_q(r - 1, R - 1)$ for any prime power `q` and
`1 ≤ R ≤ r`. -/
theorem qLengthFun_eq_qMinSaturatingSize {q r R : ℕ} (hq : IsPrimePow q)
    (hR : 1 ≤ R) (hr : R ≤ r) :
    qLengthFun q r R = qMinSaturatingSize q (r - 1) (R - 1) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : p ^ k = Fintype.card (GaloisField p k) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  rw [hcard, qLengthFun_eq_lengthFun, qMinSaturatingSize_eq_minSaturatingSize]
  exact lengthFun_eq_minSaturatingSize (GaloisField p k) hR hr

/-! ### 8. Exact `ρ = 0` / `R = 1` formulas and concrete non-vacuity witnesses -/

/-- Over any finite field `F`, the minimum size of a `0`-saturating set in `PG F N` is
`theta N (Fintype.card F)` (attained uniquely by `Set.univ`). -/
@[simp]
theorem minSaturatingSize_zero (F : Type*) [Field F] [Fintype F] (N : ℕ) :
    minSaturatingSize F N 0 = theta N (Fintype.card F) := by
  rw [minSaturatingSize_def]
  have hset : {n : ℕ | ∃ S : Set (PG F N), S.ncard = n ∧ IsSaturatingSet S 0} =
      {theta N (Fintype.card F)} := by
    ext n
    simp only [Set.mem_ofPred_eq, isSaturatingSet_zero_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, rfl, rfl⟩
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_PG_eq_theta]
    · rintro rfl
      refine ⟨Set.univ, ?_, rfl⟩
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_PG_eq_theta]
  rw [hset, csInf_singleton]

/-- Over any finite field `F` and `1 ≤ r`, the minimum length of a covering-radius-`1` linear code
of codimension `r` is `theta (r - 1) (Fintype.card F)` (the projective Hamming length). -/
@[simp]
theorem lengthFun_one (F : Type*) [Field F] [Fintype F] {r : ℕ} (hr : 1 ≤ r) :
    lengthFun F r 1 = theta (r - 1) (Fintype.card F) := by
  rw [lengthFun_eq_minSaturatingSize F le_rfl hr, Nat.sub_self, minSaturatingSize_zero]

/-- Concrete non-vacuity witness: in the binary projective line $\mathrm{PG}(1, 2)$, the minimum
size of a `0`-saturating set is `3`. -/
theorem minSaturatingSize_zmod_two_one_zero :
    minSaturatingSize (ZMod 2) 1 0 = 3 := by
  rw [minSaturatingSize_zero, ZMod.card, theta_def]; decide

/-- Concrete non-vacuity witness: the binary length function at codimension `3` and covering
radius `1` equals `7` (realized by the `[7, 4, 3]_2 1` binary Hamming code). -/
theorem lengthFun_zmod_two_three_one :
    lengthFun (ZMod 2) 3 1 = 7 := by
  rw [lengthFun_one (ZMod 2) (by omega), ZMod.card, theta_def]; decide

/-- Concrete non-vacuity witness for `qLengthFun`: $\ell_2(3, 1) = 7$. -/
theorem qLengthFun_two_three_one :
    qLengthFun 2 3 1 = 7 := by
  have h2 : (2 : ℕ) = Fintype.card (ZMod 2) := (ZMod.card 2).symm
  rw [h2, qLengthFun_eq_lengthFun]; exact lengthFun_zmod_two_three_one

end Papers.arxiv_2310_02715
