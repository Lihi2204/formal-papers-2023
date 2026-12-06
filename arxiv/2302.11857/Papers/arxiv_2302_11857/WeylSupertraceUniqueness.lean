module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitry Leites, Irina Shchepochkina,
   "Supertraces on queerified algebras", arXiv:2302.11857, https://arxiv.org/abs/2302.11857v1,
   DOI: https://doi.org/10.1007/s40598-023-00232-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11857.WeylSupertrace
public import Papers.arxiv_2302_11857.QueerSuperBigrading

/-!
# Uniqueness of Supertraces on $W_n$, Absence of Ungraded Traces, and Queerification $q(W_n)$

Formalization of the uniqueness and parity theorems for supertraces on the Weyl superalgebra
$W_n$ (`[Va3, Mon]`, Section 5.2 line 341 and Section 3.1 line 258), non-existence of ungraded Lie
traces on $W_\sigma$ (Section 5.2 lines 339–340), and the Case 3 queerification consequences for
$q(W_n)$ (`main.tex` Section 2.3 / Case 3 `\label{2.2}`) of Dimitry Leites and Irina Shchepochkina,
*"Supertraces on queerified algebras"* (`arXiv:2302.11857v1`), under standard Lean axioms.

## Main declarations

- **Uniqueness of supertraces on $W_\sigma(K)$ (`\label{Le}`, L341; `\label{3.1}`, L258)**:
  - `Papers.arxiv_2302_11857.universalPbwBasis_sub_const_mem_derived_weyl`:
    over any characteristic-`0` field `K`, every PBW monomial `universalPbwBasis K σ (α, β)` differs
    from a scalar multiple of `1` by an element of `[W_σ, W_σ]_s`.
  - `Papers.arxiv_2302_11857.weylAlgebra_eq_span_one_sup_derived`:
    `⊤ = (K ∙ (1 : WeylAlgebra K σ)) ⊔ derivedSubmodule (weylSuperGrading K σ)`.
  - `Papers.arxiv_2302_11857.supertrace_weylAlgebra_eq_smul_of_eq_one`:
    uniqueness up to a scalar multiple of any supertrace on `W_σ(K)`.
  - `Papers.arxiv_2302_11857.supertrace_weylFin_eq_smul_lebedev`,
    `Papers.arxiv_2302_11857.oddSupertrace_weylFin_eq_zero`,
    `Papers.arxiv_2302_11857.finrank_supertraceSubmodule_weylFin`,
    `Papers.arxiv_2302_11857.finrank_evenSupertraceSubmodule_weylFin`:
    on `W_n(K)` (`CharZero K`), every supertrace is a scalar multiple of `lebedevSupertraceFin K n`,
    every odd supertrace vanishes, and both the supertrace and even-supertrace spaces are
    `1`-dimensional.
- **Non-existence of ungraded Lie traces on $W_\sigma$ (`\label{Le}`, L339–340)**:
  - `Papers.arxiv_2302_11857.weylAlgebra_one_mem_derived`,
    `Papers.arxiv_2302_11857.weylAlgebra_trace_one_eq_zero`,
    `Papers.arxiv_2302_11857.weylAlgebra_derived_eq_top_of_charZero`,
    `Papers.arxiv_2302_11857.weylAlgebra_trace_eq_zero_of_charZero`:
    for `[Nonempty σ]`, `1 ∈ [W_σ^L, W_σ^L]` over any commutative ring `R`, so every ungraded trace
    kills `1`; over a characteristic-`0` field `K`, `[W_σ^L, W_σ^L] = ⊤` and every ungraded trace
    is identically `0`.
- **Consequences for the queerified Weyl superalgebra $q(W_\sigma)$**:
  - `Papers.arxiv_2302_11857.queerWeyl_no_evenSupertrace`,
    `Papers.arxiv_2302_11857.queerWeyl_derivedSubmodule_eq_top`,
    `Papers.arxiv_2302_11857.queerWeyl_no_nonzero_supertrace`:
    over a characteristic-`0` field `K` with `[Nonempty σ]`, `[q(W_\sigma), q(W_\sigma)]_s = ⊤`, so
    `q(W_\sigma)` admits **no** nonzero supertraces (neither even nor odd).

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 3.1 (`\label{3.1}`, lines 258–260) and Section 5.2 (`\label{Le}`, lines 339–342).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

public section

open scoped DirectSum
open Superalgebra LieSuperalgebra WeylAlgebra

/-! ### Uniqueness of supertraces on $W_\sigma(K)$ (`\label{Le}`, L341; `\label{3.1}`, L258) -/

section Uniqueness

attribute [local instance] LieSuperalgebra.ofGradedAlgebra

private lemma add_mem_derivedSubmodule_weyl {K σ : Type*} [Field K] {x y : WeylAlgebra K σ}
    {i j : ZMod 2} (hx : x ∈ weylSuperGrading K σ i) (hy : y ∈ weylSuperGrading K σ j) :
    x * y - koszulSign i j • (y * x) ∈ LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
  have hbr : (LieSuperalgebra.ofGradedAlgebra (weylSuperGrading K σ)).bracket x y =
      x * y - koszulSign i j • (y * x) := by
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (weylSuperGrading K σ) hx hy,
      supercommutator_def]
  rw [← hbr]
  exact LieSuperalgebra.bracket_mem_derivedSubmodule (weylSuperGrading K σ) x y

private lemma D_pow_mul_X_self {R σ : Type*} [CommRing R] (i : σ) (d : ℕ) :
    WeylAlgebra.D R i ^ d * WeylAlgebra.X R i =
      WeylAlgebra.X R i * WeylAlgebra.D R i ^ d + (d : R) • WeylAlgebra.D R i ^ (d - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, ← mul_assoc (WeylAlgebra.D R i),
      WeylAlgebra.D_mul_X_self, add_mul, one_mul, mul_smul_comm, ← pow_succ']
    cases d with
    | zero => simp
    | succ k =>
      have hsucc : (k + 1 : ℕ) - 1 = k := by omega
      rw [hsucc, ← pow_succ', show k + 1 + 1 - 1 = k + 1 by omega]
      push_cast
      rw [mul_assoc (WeylAlgebra.X R i), ← pow_succ', add_assoc]
      congr 1
      simp only [add_smul, one_smul]; abel

private lemma single_add_erase_sub_one {σ : Type*} (i : σ) (α : σ →₀ ℕ) (hα : 1 ≤ α i) :
    Finsupp.single i 1 + (Finsupp.single i (α i - 1) + α.erase i) = α := by
  classical
  ext k
  by_cases hk : k = i
  · subst hk; simp; omega
  · simp [Finsupp.erase_ne hk, hk]

private lemma single_one_add_sub_one_erase {σ : Type*} (i : σ) (α : σ →₀ ℕ) :
    Finsupp.single i (((Finsupp.single i 1 + α : σ →₀ ℕ) i) - 1) +
      (Finsupp.single i 1 + α).erase i = α := by
  classical
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Finsupp.erase_ne hk, hk]

private lemma universalPbwBasis_mul_X {R σ : Type*} [CommRing R] (i : σ) (α β : σ →₀ ℕ) :
    WeylAlgebra.universalPbwBasis R σ (α, β) * WeylAlgebra.X R i =
      WeylAlgebra.universalPbwBasis R σ (Finsupp.single i 1 + α, β) +
        (β i : R) •
          WeylAlgebra.universalPbwBasis R σ (α, Finsupp.single i (β i - 1) + β.erase i) := by
  classical
  have hcommX : Commute (WeylAlgebra.XMonomial R (α.erase i) *
      WeylAlgebra.DMonomial R (β.erase i)) (WeylAlgebra.X R i) := by
    have hXmon : Commute (WeylAlgebra.X R i) (WeylAlgebra.XMonomial R (α.erase i)) := by
      have hid : ∀ γ : σ →₀ ℕ, Commute (WeylAlgebra.X R i) (WeylAlgebra.XMonomial R γ) := by
        intro γ
        induction γ using Finsupp.induction with
        | zero => rw [XMonomial_zero]; exact Commute.one_right _
        | single_add j d γ _ _ ih =>
          rw [XMonomial_add, XMonomial_single]
          exact ((WeylAlgebra.commute_X i j).pow_right d).mul_right ih
      exact hid (α.erase i)
    have hDmon : Commute (WeylAlgebra.DMonomial R (β.erase i)) (WeylAlgebra.X R i) := by
      have hid : ∀ {γ : σ →₀ ℕ}, γ i = 0 →
          Commute (WeylAlgebra.X R i) (WeylAlgebra.DMonomial R γ) := by
        intro γ hγ
        induction γ using Finsupp.induction with
        | zero => rw [DMonomial_zero]; exact Commute.one_right _
        | single_add j d γ _ hd ih =>
          have hij : j ≠ i := by rintro rfl; simp [hd] at hγ
          have hγi : γ i = 0 := (Nat.add_eq_zero_iff.mp (by simpa using hγ)).2
          rw [DMonomial_add, DMonomial_single]
          exact (((WeylAlgebra.commute_D_X_of_ne hij).symm).pow_right d).mul_right (ih hγi)
      exact (hid Finsupp.erase_same).symm
    exact hXmon.symm.mul_left hDmon
  have hs_same : (Finsupp.single i 1 + α : σ →₀ ℕ) i = 1 + α i := by simp
  have hs_erase : (Finsupp.single i 1 + α).erase i = α.erase i := by
    ext j; by_cases hji : j = i <;> simp [hji, Finsupp.erase_ne]
  have hs_same' : (Finsupp.single i (β i - 1) + β.erase i : σ →₀ ℕ) i = β i - 1 := by simp
  have hs_erase' : (Finsupp.single i (β i - 1) + β.erase i).erase i = β.erase i := by
    ext j; by_cases hji : j = i <;> simp [hji, Finsupp.erase_ne]
  rw [universalPbwBasis_split_at i α β, mul_assoc, hcommX.eq, ← mul_assoc,
    mul_assoc (WeylAlgebra.X R i ^ α i), D_pow_mul_X_self, mul_add, add_mul,
    ← mul_assoc (WeylAlgebra.X R i ^ α i), mul_smul_comm, smul_mul_assoc,
    show WeylAlgebra.X R i ^ α i * WeylAlgebra.X R i = WeylAlgebra.X R i ^ (1 + α i) by
      rw [add_comm, pow_succ]]
  rw [universalPbwBasis_split_at i (Finsupp.single i 1 + α) β, hs_same, hs_erase,
    universalPbwBasis_split_at i α (Finsupp.single i (β i - 1) + β.erase i),
    hs_same', hs_erase']

private lemma odd_pbw_mem_derivedSubmodule_weyl {K σ : Type*} [Field K] [CharZero K]
    (α β : σ →₀ ℕ) (hodd : pbwParity (α, β) = 1) :
    WeylAlgebra.universalPbwBasis K σ (α, β) ∈
      LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
  classical
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hne : α ≠ β := by
    intro heq
    subst heq
    have hp0 : pbwParity (α, α) = 0 := by
      rw [pbwParity_apply, ← two_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hp0] at hodd
    exact absurd hodd (by decide)
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hne
  let E := WeylAlgebra.X K j * WeylAlgebra.D K j
  have hE : E ∈ weylSuperGrading K σ 0 := by
    simpa [E, h11] using SetLike.mul_mem_graded (X_mem_weylSuperGrading_one (R := K) j)
      (D_mem_weylSuperGrading_one (R := K) j)
  have hM : WeylAlgebra.universalPbwBasis K σ (α, β) ∈ weylSuperGrading K σ 1 :=
    hodd ▸ universalPbwBasis_mem_weylSuperGrading _
  have hcomm_br : E * WeylAlgebra.universalPbwBasis K σ (α, β) -
      WeylAlgebra.universalPbwBasis K σ (α, β) * E ∈
      LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
    have hb := add_mem_derivedSubmodule_weyl hE hM
    rwa [koszulSign_zero_left, one_smul] at hb
  have hcomm_eval : E * WeylAlgebra.universalPbwBasis K σ (α, β) -
      WeylAlgebra.universalPbwBasis K σ (α, β) * E =
      ((α j : K) - (β j : K)) • WeylAlgebra.universalPbwBasis K σ (α, β) := by
    have hL : E * WeylAlgebra.universalPbwBasis K σ (α, β) =
        WeylAlgebra.X K j * WeylAlgebra.universalPbwBasis K σ (α, Finsupp.single j 1 + β) +
          (α j : K) • WeylAlgebra.universalPbwBasis K σ (α, β) := by
      rw [show E * WeylAlgebra.universalPbwBasis K σ (α, β) =
          WeylAlgebra.X K j * (WeylAlgebra.D K j * WeylAlgebra.universalPbwBasis K σ (α, β)) by
        simp [E, mul_assoc], D_mul_universalPbwBasis, mul_add, mul_smul_comm]
      congr 1
      rcases Nat.eq_zero_or_pos (α j) with h0 | hpos
      · simp [h0]
      · congr 1
        rw [X_mul_universalPbwBasis, single_add_erase_sub_one j α hpos]
    have hR : WeylAlgebra.universalPbwBasis K σ (α, β) * E =
        WeylAlgebra.X K j * WeylAlgebra.universalPbwBasis K σ (α, Finsupp.single j 1 + β) +
          (β j : K) • WeylAlgebra.universalPbwBasis K σ (α, β) := by
      rw [show WeylAlgebra.universalPbwBasis K σ (α, β) * E =
          (WeylAlgebra.universalPbwBasis K σ (α, β) * WeylAlgebra.X K j) * WeylAlgebra.D K j by
        simp [E, mul_assoc], universalPbwBasis_mul_X, add_mul, smul_mul_assoc,
        universalPbwBasis_mul_D, ← X_mul_universalPbwBasis, universalPbwBasis_mul_D]
      congr 1
      rcases Nat.eq_zero_or_pos (β j) with h0 | hpos
      · simp [h0]
      · congr 1
        rw [single_add_erase_sub_one j β hpos]
    rw [hL, hR, add_sub_add_left_eq_sub, ← sub_smul]
  rw [hcomm_eval] at hcomm_br
  have hcoef : ((α j : K) - (β j : K)) ≠ 0 := by
    intro h0
    exact hj (Nat.cast_injective (sub_eq_zero.mp h0))
  have hmem := Submodule.smul_mem (LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ))
    (((α j : K) - (β j : K))⁻¹) hcomm_br
  rwa [smul_smul, inv_mul_cancel₀ hcoef, one_smul] at hmem

private lemma super_anticommutator_step_X {K σ : Type*} [Field K]
    (i : σ) (α β : σ →₀ ℕ) (hodd : pbwParity (α, β) = 1) :
    (β i : K) • WeylAlgebra.universalPbwBasis K σ
        (α, Finsupp.single i (β i - 1) + β.erase i) +
      2 • WeylAlgebra.universalPbwBasis K σ (Finsupp.single i 1 + α, β) ∈
      LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
  have hM : WeylAlgebra.universalPbwBasis K σ (α, β) ∈ weylSuperGrading K σ 1 :=
    hodd ▸ universalPbwBasis_mem_weylSuperGrading _
  have hb := add_mem_derivedSubmodule_weyl (X_mem_weylSuperGrading_one (R := K) i) hM
  rw [koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, X_mul_universalPbwBasis,
    universalPbwBasis_mul_X] at hb
  have hsum : WeylAlgebra.universalPbwBasis K σ (Finsupp.single i 1 + α, β) +
      (WeylAlgebra.universalPbwBasis K σ (Finsupp.single i 1 + α, β) +
        (β i : K) • WeylAlgebra.universalPbwBasis K σ
          (α, Finsupp.single i (β i - 1) + β.erase i)) =
      (β i : K) • WeylAlgebra.universalPbwBasis K σ
        (α, Finsupp.single i (β i - 1) + β.erase i) +
      2 • WeylAlgebra.universalPbwBasis K σ (Finsupp.single i 1 + α, β) := by
    rw [two_nsmul]; abel
  rwa [hsum] at hb

private lemma super_anticommutator_step_D {K σ : Type*} [Field K]
    (i : σ) (α β : σ →₀ ℕ) (hodd : pbwParity (α, β) = 1) :
    (α i : K) • WeylAlgebra.universalPbwBasis K σ
        (Finsupp.single i (α i - 1) + α.erase i, β) +
      2 • WeylAlgebra.universalPbwBasis K σ (α, Finsupp.single i 1 + β) ∈
      LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
  have hM : WeylAlgebra.universalPbwBasis K σ (α, β) ∈ weylSuperGrading K σ 1 :=
    hodd ▸ universalPbwBasis_mem_weylSuperGrading _
  have hb := add_mem_derivedSubmodule_weyl (D_mem_weylSuperGrading_one (R := K) i) hM
  rw [koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, D_mul_universalPbwBasis,
    universalPbwBasis_mul_D] at hb
  have hsum : WeylAlgebra.universalPbwBasis K σ (α, Finsupp.single i 1 + β) +
      (α i : K) • WeylAlgebra.universalPbwBasis K σ
        (Finsupp.single i (α i - 1) + α.erase i, β) +
      WeylAlgebra.universalPbwBasis K σ (α, Finsupp.single i 1 + β) =
      (α i : K) • WeylAlgebra.universalPbwBasis K σ
        (Finsupp.single i (α i - 1) + α.erase i, β) +
      2 • WeylAlgebra.universalPbwBasis K σ (α, Finsupp.single i 1 + β) := by
    rw [two_nsmul]; abel
  rwa [hsum] at hb

private lemma pbwParity_add_single_left_odd {σ : Type*} (i : σ) (α β : σ →₀ ℕ)
    (heven : pbwParity (α, β) = 0) :
    pbwParity (Finsupp.single i 1 + α, β) = 1 := by
  have hsum : ∀ u v : σ →₀ ℕ,
      ((u + v).sum fun _ n ↦ n) = (u.sum fun _ n ↦ n) + (v.sum fun _ n ↦ n) :=
    fun u v ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hs1 : ((Finsupp.single i 1).sum fun _ n ↦ n) = 1 := Finsupp.sum_single_index rfl
  rw [pbwParity_apply] at heven ⊢
  rw [hsum, hs1]
  have hnat : 1 + (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) =
      1 + ((α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n)) := by omega
  rw [hnat, Nat.cast_add, Nat.cast_one, heven, add_zero]

private lemma pbwParity_sub_single_left_odd {σ : Type*} (i : σ)
    (α β : σ →₀ ℕ) (hα : 1 ≤ α i) (heven : pbwParity (α, β) = 0) :
    pbwParity (Finsupp.single i (α i - 1) + α.erase i, β) = 1 := by
  classical
  have hsum : ∀ u v : σ →₀ ℕ,
      ((u + v).sum fun _ n ↦ n) = (u.sum fun _ n ↦ n) + (v.sum fun _ n ↦ n) :=
    fun u v ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hs : ((Finsupp.single i (α i - 1)).sum fun _ n ↦ n) = α i - 1 :=
    Finsupp.sum_single_index rfl
  have hαeq : (α.sum fun _ n ↦ n) = α i + ((α.erase i).sum fun _ n ↦ n) := by
    conv_lhs => rw [← Finsupp.single_add_erase i α]
    rw [hsum, Finsupp.sum_single_index rfl]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [pbwParity_apply] at heven ⊢
  rw [hsum, hs]
  have hnat : (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) =
      ((α i - 1 + (α.erase i).sum (fun _ n ↦ n)) + β.sum (fun _ n ↦ n)) + 1 := by
    rw [hαeq]; omega
  rw [hnat, Nat.cast_add, Nat.cast_one] at heven
  calc
    (((α i - 1 + (α.erase i).sum fun _ n ↦ n) + β.sum fun _ n ↦ n : ℕ) : ZMod 2)
      = (((α i - 1 + (α.erase i).sum fun _ n ↦ n) + β.sum fun _ n ↦ n : ℕ) : ZMod 2) +
          (1 + 1) := by rw [h11, add_zero]
    _ = ((((α i - 1 + (α.erase i).sum fun _ n ↦ n) + β.sum fun _ n ↦ n : ℕ) : ZMod 2) + 1) +
          1 := by ring
    _ = 0 + 1 := by rw [heven]
    _ = 1 := zero_add 1

private lemma pbw_step_drop_X {K σ : Type*} [Field K] [CharZero K] (i : σ) (α β : σ →₀ ℕ)
    (hα : 1 ≤ α i) (heven : pbwParity (α, β) = 0) :
    ∃ c : K,
      WeylAlgebra.universalPbwBasis K σ (α, β) -
          c • WeylAlgebra.universalPbwBasis K σ
            (Finsupp.single i (α i - 1) + α.erase i, Finsupp.single i (β i - 1) + β.erase i) ∈
        LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
  classical
  let α' := Finsupp.single i (α i - 1) + α.erase i
  have hαeq : Finsupp.single i 1 + α' = α := single_add_erase_sub_one i α hα
  have hodd : pbwParity (α', β) = 1 := pbwParity_sub_single_left_odd i α β hα heven
  have hmem := super_anticommutator_step_X (K := K) i α' β hodd
  rw [hαeq] at hmem
  have hmem' := Submodule.smul_mem (LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ))
    ((2 : K)⁻¹) hmem
  rw [smul_add, smul_smul, ← Nat.cast_smul_eq_nsmul K 2, smul_smul] at hmem'
  have hinv2 : (2 : K)⁻¹ * ((2 : ℕ) : K) = 1 := by norm_num
  rw [hinv2, one_smul] at hmem'
  refine ⟨-((2 : K)⁻¹ * (β i : K)), ?_⟩
  rwa [neg_smul, sub_neg_eq_add, add_comm]

private lemma pbw_step_drop_D_even {K σ : Type*} [Field K] [CharZero K] (i : σ) (α β : σ →₀ ℕ)
    (hα : α i = 0) (hβ : 1 ≤ β i) (heven : pbwParity (α, β) = 0) :
    WeylAlgebra.universalPbwBasis K σ (α, β) ∈
      LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
  classical
  let β' := Finsupp.single i (β i - 1) + β.erase i
  have hβeq : Finsupp.single i 1 + β' = β := single_add_erase_sub_one i β hβ
  have hodd : pbwParity (α, β') = 1 := by
    have hsum : ∀ u v : σ →₀ ℕ,
        ((u + v).sum fun _ n ↦ n) = (u.sum fun _ n ↦ n) + (v.sum fun _ n ↦ n) :=
      fun u v ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    have hs : ((Finsupp.single i (β i - 1)).sum fun _ n ↦ n) = β i - 1 :=
      Finsupp.sum_single_index rfl
    have hβsum : (β.sum fun _ n ↦ n) = β i + ((β.erase i).sum fun _ n ↦ n) := by
      conv_lhs => rw [← Finsupp.single_add_erase i β]
      rw [hsum, Finsupp.sum_single_index rfl]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [pbwParity_apply] at heven ⊢
    rw [hsum, hs]
    have hnat : (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) =
        ((α.sum fun _ n ↦ n) + (β i - 1 + (β.erase i).sum (fun _ n ↦ n))) + 1 := by
      rw [hβsum]; omega
    rw [hnat, Nat.cast_add, Nat.cast_one] at heven
    calc
      (((α.sum fun _ n ↦ n) + (β i - 1 + (β.erase i).sum fun _ n ↦ n) : ℕ) : ZMod 2)
        = (((α.sum fun _ n ↦ n) + (β i - 1 + (β.erase i).sum fun _ n ↦ n) : ℕ) : ZMod 2) +
            (1 + 1) := by rw [h11, add_zero]
      _ = ((((α.sum fun _ n ↦ n) + (β i - 1 + (β.erase i).sum fun _ n ↦ n) : ℕ) : ZMod 2) +
            1) + 1 := by ring
      _ = 0 + 1 := by rw [heven]
      _ = 1 := zero_add 1
  have hmem := super_anticommutator_step_D (K := K) i α β' hodd
  rw [hα, Nat.cast_zero, zero_smul, zero_add, hβeq] at hmem
  have hmem' := Submodule.smul_mem (LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ))
    ((2 : K)⁻¹) hmem
  rw [← Nat.cast_smul_eq_nsmul K 2, smul_smul] at hmem'
  have hinv2 : (2 : K)⁻¹ * ((2 : ℕ) : K) = 1 := by norm_num
  rwa [hinv2, one_smul] at hmem'

private lemma total_sum_step_lt {σ : Type*} (i : σ) (α β : σ →₀ ℕ) (hα : 1 ≤ α i) :
    ((Finsupp.single i (α i - 1) + α.erase i).sum fun _ n ↦ n) +
        ((Finsupp.single i (β i - 1) + β.erase i).sum fun _ n ↦ n) <
      (α.sum fun _ n ↦ n) + (β.sum fun _ n ↦ n) := by
  classical
  have hsum : ∀ u v : σ →₀ ℕ,
      ((u + v).sum fun _ n ↦ n) = (u.sum fun _ n ↦ n) + (v.sum fun _ n ↦ n) :=
    fun u v ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hsα : (α.sum fun _ n ↦ n) = α i + ((α.erase i).sum fun _ n ↦ n) := by
    conv_lhs => rw [← Finsupp.single_add_erase i α]
    rw [hsum, Finsupp.sum_single_index rfl]
  have hsβ : (β.sum fun _ n ↦ n) = β i + ((β.erase i).sum fun _ n ↦ n) := by
    conv_lhs => rw [← Finsupp.single_add_erase i β]
    rw [hsum, Finsupp.sum_single_index rfl]
  rw [hsum, hsum, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, hsα, hsβ]
  omega

/-- Over any characteristic-`0` field `K`, every PBW basis monomial `universalPbwBasis K σ (α, β)`
differs from a scalar multiple of `1` by an element of `[W_σ, W_σ]_s`. -/
theorem universalPbwBasis_sub_const_mem_derived_weyl {K σ : Type*} [Field K] [CharZero K]
    (α β : σ →₀ ℕ) :
    ∃ c : K, WeylAlgebra.universalPbwBasis K σ (α, β) - c • (1 : WeylAlgebra K σ) ∈
      LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
  classical
  let deg : (σ →₀ ℕ) × (σ →₀ ℕ) → ℕ := fun p ↦ (p.1.sum fun _ n ↦ n) + (p.2.sum fun _ n ↦ n)
  suffices h : ∀ d : ℕ, ∀ α β : σ →₀ ℕ, deg (α, β) = d →
      ∃ c : K, WeylAlgebra.universalPbwBasis K σ (α, β) - c • (1 : WeylAlgebra K σ) ∈
        LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) from
    h (deg (α, β)) α β rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro α β hd
    rcases eq_zero_or_eq_one (pbwParity (α, β)) with heven | hodd
    · by_cases hα0 : α = 0
      · subst hα0
        by_cases hβ0 : β = 0
        · subst hβ0
          refine ⟨1, ?_⟩
          have h1 : WeylAlgebra.universalPbwBasis K σ (0, 0) = 1 := by
            simp [universalPbwBasis_apply]
          rw [h1, one_smul, sub_self]
          exact Submodule.zero_mem _
        · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hβ0
          have hbi : 1 ≤ β i := Nat.pos_of_ne_zero (by simpa using hi)
          exact ⟨0, by
            rw [zero_smul, sub_zero]
            exact pbw_step_drop_D_even i 0 β rfl hbi heven⟩
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hα0
        have hai : 1 ≤ α i := Nat.pos_of_ne_zero (by simpa using hi)
        obtain ⟨c₁, hc₁⟩ := pbw_step_drop_X (K := K) i α β hai heven
        let α' := Finsupp.single i (α i - 1) + α.erase i
        let β' := Finsupp.single i (β i - 1) + β.erase i
        have hlt : deg (α', β') < d := by
          rw [← hd]
          exact total_sum_step_lt i α β hai
        obtain ⟨c₂, hc₂⟩ := ih (deg (α', β')) hlt α' β' rfl
        refine ⟨c₁ * c₂, ?_⟩
        have heq : WeylAlgebra.universalPbwBasis K σ (α, β) - (c₁ * c₂) • (1 : WeylAlgebra K σ) =
            (WeylAlgebra.universalPbwBasis K σ (α, β) -
              c₁ • WeylAlgebra.universalPbwBasis K σ (α', β')) +
            c₁ • (WeylAlgebra.universalPbwBasis K σ (α', β') - c₂ • (1 : WeylAlgebra K σ)) := by
          rw [smul_sub, smul_smul]; abel
        rw [heq]
        exact Submodule.add_mem _ hc₁ (Submodule.smul_mem _ c₁ hc₂)
    · exact ⟨0, by
        rw [zero_smul, sub_zero]
        exact odd_pbw_mem_derivedSubmodule_weyl α β hodd⟩

/-- Over any characteristic-`0` field `K`, `WeylAlgebra K σ = K · 1 + [W_σ, W_σ]_s`. -/
theorem weylAlgebra_eq_span_one_sup_derived (K σ : Type*) [Field K] [CharZero K] :
    (⊤ : Submodule K (WeylAlgebra K σ)) =
      (K ∙ (1 : WeylAlgebra K σ)) ⊔ LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
  have hmem : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ),
      WeylAlgebra.universalPbwBasis K σ p ∈
        (K ∙ (1 : WeylAlgebra K σ)) ⊔ LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
    intro p
    obtain ⟨c, hc⟩ := universalPbwBasis_sub_const_mem_derived_weyl (K := K) p.1 p.2
    have hdecomp : WeylAlgebra.universalPbwBasis K σ p =
        c • (1 : WeylAlgebra K σ) + (WeylAlgebra.universalPbwBasis K σ p - c • 1) := by abel
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right hc)
  have hle : Submodule.span K (Set.range (WeylAlgebra.universalPbwBasis K σ)) ≤
      (K ∙ (1 : WeylAlgebra K σ)) ⊔ LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact hmem p
  rw [(WeylAlgebra.universalPbwBasis K σ).span_eq] at hle
  exact (eq_top_iff.mpr hle).symm

/-- **Uniqueness of supertraces on $W_\sigma(K)$** (`main.tex` L341, `[Va3, Mon]`):
over any characteristic-`0` field `K`, any supertrace `T` on
`(WeylAlgebra K σ, weylSuperGrading K σ)` satisfies `T w = T 1 * S w` whenever `S` is a
supertrace with `S 1 = 1`. -/
theorem supertrace_weylAlgebra_eq_smul_of_eq_one {K σ : Type*} [Field K] [CharZero K]
    {T S : WeylAlgebra K σ →ₗ[K] K}
    (hT : IsSupertrace (weylSuperGrading K σ) T)
    (hS : IsSupertrace (weylSuperGrading K σ) S) (hS1 : S 1 = 1) :
    T = T 1 • S := by
  ext w
  have hw : w ∈ (K ∙ (1 : WeylAlgebra K σ)) ⊔
      LieSuperalgebra.derivedSubmodule (weylSuperGrading K σ) := by
    rw [← weylAlgebra_eq_span_one_sup_derived K σ]
    trivial
  rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
  have hTv : T v = 0 :=
    (isSupertrace_iff_derivedSubmodule_le (weylSuperGrading K σ) T).mp hT hv
  have hSv : S v = 0 :=
    (isSupertrace_iff_derivedSubmodule_le (weylSuperGrading K σ) S).mp hS hv
  simp only [map_add, LinearMap.smul_apply, map_smul, smul_eq_mul, hTv, add_zero, hSv, hS1,
    mul_one]
  ring

/-- Over any characteristic-`0` field `K`, every supertrace `T` on `W_n = WeylAlgebra K (Fin n)` is
a scalar multiple of Lebedev's supertrace `lebedevSupertraceFin K n` (`main.tex`, L341). -/
theorem supertrace_weylFin_eq_smul_lebedev {K : Type*} [Field K] [CharZero K] (n : ℕ)
    {T : WeylAlgebra K (Fin n) →ₗ[K] K} (hT : IsSupertrace (weylSuperGrading K (Fin n)) T) :
    T = ((2 : K) ^ n * T 1) • lebedevSupertraceFin K n := by
  have hL : IsSupertrace (weylSuperGrading K (Fin n)) (lebedevSupertraceFin K n) :=
    (lebedevSupertraceFin_isEvenSupertrace K n).1
  let S : WeylAlgebra K (Fin n) →ₗ[K] K := (2 : K) ^ n • lebedevSupertraceFin K n
  have hS : IsSupertrace (weylSuperGrading K (Fin n)) S :=
    (supertraceSubmodule (weylSuperGrading K (Fin n))).smul_mem ((2 : K) ^ n) hL
  have hS1 : S 1 = 1 := by
    simp only [S, LinearMap.smul_apply, smul_eq_mul, lebedevSupertraceFin_one]
    rw [← mul_pow, mul_invOf_self, one_pow]
  have hEq := supertrace_weylAlgebra_eq_smul_of_eq_one hT hS hS1
  have hEq' : T = (T 1) • ((2 : K) ^ n • lebedevSupertraceFin K n) := hEq
  rwa [smul_smul, mul_comm (T 1) ((2 : K) ^ n)] at hEq'

/-- Over any characteristic-`0` field `K`, every **odd** supertrace on `W_n` vanishes
identically. -/
theorem oddSupertrace_weylFin_eq_zero {K : Type*} [Field K] [CharZero K] (n : ℕ)
    {T : WeylAlgebra K (Fin n) →ₗ[K] K}
    (hT : IsOddSupertrace (weylSuperGrading K (Fin n)) T) :
    T = 0 := by
  have h1 : (1 : WeylAlgebra K (Fin n)) ∈ weylSuperGrading K (Fin n) 0 :=
    SetLike.GradedOne.one_mem
  have hT1 : T 1 = 0 := hT.2 1 h1
  rw [supertrace_weylFin_eq_smul_lebedev n hT.1, hT1, mul_zero, zero_smul]

/-- Over any characteristic-`0` field `K`, `supertraceSubmodule (weylSuperGrading K (Fin n))`
has dimension `1` (spanned by `lebedevSupertraceFin K n`). -/
theorem finrank_supertraceSubmodule_weylFin (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Module.finrank K (supertraceSubmodule (weylSuperGrading K (Fin n))) = 1 := by
  let L₀ : supertraceSubmodule (weylSuperGrading K (Fin n)) :=
    ⟨lebedevSupertraceFin K n, (lebedevSupertraceFin_isEvenSupertrace K n).1⟩
  have hne : L₀ ≠ 0 := fun h ↦ lebedevSupertraceFin_ne_zero K n (congrArg Subtype.val h)
  have htop :
      Submodule.span K ({L₀} : Set (supertraceSubmodule (weylSuperGrading K (Fin n)))) = ⊤ := by
    refine eq_top_iff.mpr fun ⟨T, hT⟩ _ ↦ Submodule.mem_span_singleton.mpr ?_
    refine ⟨(2 : K) ^ n * T 1, Subtype.ext ?_⟩
    exact (supertrace_weylFin_eq_smul_lebedev n hT).symm
  rw [← finrank_top K (supertraceSubmodule (weylSuperGrading K (Fin n))), ← htop,
    finrank_span_singleton hne]

/-- Over any characteristic-`0` field `K`, `evenSupertraceSubmodule (weylSuperGrading K (Fin n))`
has dimension `1`. -/
theorem finrank_evenSupertraceSubmodule_weylFin (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Module.finrank K (evenSupertraceSubmodule (weylSuperGrading K (Fin n))) = 1 := by
  let L₀ : evenSupertraceSubmodule (weylSuperGrading K (Fin n)) :=
    ⟨lebedevSupertraceFin K n, lebedevSupertraceFin_isEvenSupertrace K n⟩
  have hne : L₀ ≠ 0 := fun h ↦ lebedevSupertraceFin_ne_zero K n (congrArg Subtype.val h)
  have htop : Submodule.span K
      ({L₀} : Set (evenSupertraceSubmodule (weylSuperGrading K (Fin n)))) = ⊤ := by
    refine eq_top_iff.mpr fun ⟨T, hT⟩ _ ↦ Submodule.mem_span_singleton.mpr ?_
    refine ⟨(2 : K) ^ n * T 1, Subtype.ext ?_⟩
    exact (supertrace_weylFin_eq_smul_lebedev n hT.1).symm
  rw [← finrank_top K (evenSupertraceSubmodule (weylSuperGrading K (Fin n))), ← htop,
    finrank_span_singleton hne]

end Uniqueness

/-! ### Non-existence of ungraded traces on $W_\sigma$ (`\label{Le}`, L339–340) -/

section UngradedLieTraces

attribute [local instance] assocLieRing assocLieAlgebra

/-- For `[Nonempty σ]`, `1 = [D i, X i]` belongs to the ungraded Lie derived ideal `[W_σ^L, W_σ^L]`
over any commutative ring `R` (`main.tex`, lines 339–340). -/
theorem weylAlgebra_one_mem_derived (R σ : Type*) [CommRing R] [Nonempty σ] :
    (1 : WeylAlgebra R σ) ∈ LieAlgebra.derivedSeries R (WeylAlgebra R σ) 1 := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  have h1 : (1 : WeylAlgebra R σ) = ⁅WeylAlgebra.D R i, WeylAlgebra.X R i⁆ := by
    rw [Ring.lie_def, WeylAlgebra.D_mul_X_self, add_comm, add_sub_cancel_right]
  rw [h1]
  exact LieSubmodule.lie_mem_lie trivial trivial

/-- Consequently, every ungraded Lie trace on `WeylAlgebra R σ` (`[Nonempty σ]`) vanishes at
`1 : WeylAlgebra R σ` (`main.tex`, line 340). -/
theorem weylAlgebra_trace_one_eq_zero {R σ : Type*} [CommRing R] [Nonempty σ]
    {T : WeylAlgebra R σ →ₗ[R] R} (hT : IsLieTrace R (WeylAlgebra R σ) T) :
    T 1 = 0 :=
  (isLieTrace_iff_derivedSeries_le R (WeylAlgebra R σ) T).mp hT
    (weylAlgebra_one_mem_derived R σ)

private lemma universalPbwBasis_mem_lieDerived_weyl {K σ : Type*} [Field K] [CharZero K]
    [Nonempty σ] (α β : σ →₀ ℕ) :
    WeylAlgebra.universalPbwBasis K σ (α, β) ∈
      LieAlgebra.derivedSeries K (WeylAlgebra K σ) 1 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty σ›
  have hmul : ((α i + 1 : ℕ) : K) • WeylAlgebra.universalPbwBasis K σ (α, β) =
      ⁅WeylAlgebra.D K i, WeylAlgebra.universalPbwBasis K σ (Finsupp.single i 1 + α, β)⁆ := by
    rw [Ring.lie_def, D_mul_universalPbwBasis, universalPbwBasis_mul_D,
      single_one_add_sub_one_erase, add_sub_cancel_left]
    simp [add_comm]
  have hmem : ((α i + 1 : ℕ) : K) • WeylAlgebra.universalPbwBasis K σ (α, β) ∈
      LieAlgebra.derivedSeries K (WeylAlgebra K σ) 1 := by
    rw [hmul]
    exact LieSubmodule.lie_mem_lie trivial trivial
  have hne : ((α i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (α i))
  have hsm := (LieAlgebra.derivedSeries K (WeylAlgebra K σ) 1).smul_mem
    (((α i + 1 : ℕ) : K)⁻¹) hmem
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm

/-- Over a characteristic-`0` field `K` with `[Nonempty σ]`, the ungraded derived Lie ideal
`[W_σ^L, W_σ^L]` equals all of `W_σ` (consistency with simplicity of the associative algebra `W_n`,
`main.tex`, line 339). -/
theorem weylAlgebra_derived_eq_top_of_charZero (K σ : Type*) [Field K] [CharZero K] [Nonempty σ] :
    LieAlgebra.derivedSeries K (WeylAlgebra K σ) 1 = ⊤ := by
  rw [eq_top_iff]
  intro w _
  change w ∈ (LieAlgebra.derivedSeries K (WeylAlgebra K σ) 1).toSubmodule
  have hle : Submodule.span K (Set.range (WeylAlgebra.universalPbwBasis K σ)) ≤
      (LieAlgebra.derivedSeries K (WeylAlgebra K σ) 1).toSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨α, β⟩, rfl⟩
    exact universalPbwBasis_mem_lieDerived_weyl α β
  rw [(WeylAlgebra.universalPbwBasis K σ).span_eq] at hle
  exact hle trivial

/-- Over a characteristic-`0` field `K` with `[Nonempty σ]`, there are **no** nonzero ungraded Lie
traces on `WeylAlgebra K σ` (`main.tex`, lines 339–340). -/
theorem weylAlgebra_trace_eq_zero_of_charZero {K σ : Type*} [Field K] [CharZero K] [Nonempty σ]
    {T : WeylAlgebra K σ →ₗ[K] K} (hT : IsLieTrace K (WeylAlgebra K σ) T) :
    T = 0 := by
  ext w
  have hw : w ∈ LieAlgebra.derivedSeries K (WeylAlgebra K σ) 1 := by
    rw [weylAlgebra_derived_eq_top_of_charZero K σ]
    trivial
  exact (isLieTrace_iff_derivedSeries_le K (WeylAlgebra K σ) T).mp hT hw

end UngradedLieTraces

/-! ### Queerified Weyl superalgebra $q(W_\sigma)$: vanishing of all supertraces -/

section QueerWeyl

attribute [local instance] assocLieRing case2LieAlgebra case2LieSuperalgebra
  queerSuperLieSuperalgebra

/-- Over any commutative ring `R` with `2` invertible, every even supertrace on the Case 3 Lie
queerification `q(W_\sigma)` vanishes (`main.tex`, Case 3, line 248). -/
theorem queerWeyl_no_evenSupertrace {R σ : Type*} [CommRing R] [Invertible (2 : R)]
    {T : QueerAssoc (WeylAlgebra R σ) →ₗ[R] R}
    (hT : IsEvenSupertrace (queerSuperGrading (weylSuperGrading R σ)) T) :
    T = 0 :=
  evenSupertrace_queerSuper_eq_zero_of_invertible_two (weylSuperGrading R σ) hT

private lemma X_mul_D_universalPbwBasis_sub_right {K σ : Type*} [Field K] (i : σ)
    (α β : σ →₀ ℕ) :
    (WeylAlgebra.X K i * WeylAlgebra.D K i) * WeylAlgebra.universalPbwBasis K σ (α, β) -
      WeylAlgebra.universalPbwBasis K σ (α, β) * (WeylAlgebra.X K i * WeylAlgebra.D K i) =
      ((α i : K) - (β i : K)) • WeylAlgebra.universalPbwBasis K σ (α, β) := by
  classical
  have hL : (WeylAlgebra.X K i * WeylAlgebra.D K i) * WeylAlgebra.universalPbwBasis K σ (α, β) =
      WeylAlgebra.X K i * WeylAlgebra.universalPbwBasis K σ (α, Finsupp.single i 1 + β) +
        (α i : K) • WeylAlgebra.universalPbwBasis K σ (α, β) := by
    rw [mul_assoc, D_mul_universalPbwBasis, mul_add, mul_smul_comm]
    congr 1
    rcases Nat.eq_zero_or_pos (α i) with h0 | hpos
    · simp [h0]
    · congr 1
      rw [X_mul_universalPbwBasis, single_add_erase_sub_one i α hpos]
  have hR : WeylAlgebra.universalPbwBasis K σ (α, β) * (WeylAlgebra.X K i * WeylAlgebra.D K i) =
      WeylAlgebra.X K i * WeylAlgebra.universalPbwBasis K σ (α, Finsupp.single i 1 + β) +
        (β i : K) • WeylAlgebra.universalPbwBasis K σ (α, β) := by
    rw [← mul_assoc, universalPbwBasis_mul_X, add_mul, smul_mul_assoc,
      universalPbwBasis_mul_D, ← X_mul_universalPbwBasis, universalPbwBasis_mul_D]
    congr 1
    rcases Nat.eq_zero_or_pos (β i) with h0 | hpos
    · simp [h0]
    · congr 1
      rw [single_add_erase_sub_one i β hpos]
  rw [hL, hR, add_sub_add_left_eq_sub, ← sub_smul]

/-- Over a characteristic-`0` field `K` with `[Nonempty σ]`, the supercommutant
`[q(W_\sigma), q(W_\sigma)]_s` equals all of `q(W_\sigma)`. -/
theorem queerWeyl_derivedSubmodule_eq_top (K σ : Type*) [Field K] [CharZero K] [Nonempty σ] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ)) = ⊤ := by
  classical
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hinl0 : ∀ x ∈ weylSuperGrading K σ 0,
      queerInl x ∈ LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ)) := by
    intro x hx
    have hmem : queerInl x ∈ queerSuperBigrading (weylSuperGrading K σ) (0, 0) := by
      rw [queerSuperBigrading_zero_zero]
      exact ⟨x, hx, rfl⟩
    rw [← case3_unital_derivedSubmodule_inf_zero_zero (weylSuperGrading K σ)] at hmem
    exact hmem.1
  have hpi1 : ∀ a ∈ weylSuperGrading K σ 1,
      queerPi a ∈ LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ)) := by
    intro a ha
    have hmem : queerPi a ∈ queerSuperBigrading (weylSuperGrading K σ) (1, 0) := by
      rw [queerSuperBigrading_one_zero]
      exact ⟨a, ha, rfl⟩
    rw [← case3_unital_derivedSubmodule_inf_one_zero (weylSuperGrading K σ)] at hmem
    exact hmem.1
  have hinl1 : ∀ a ∈ weylSuperGrading K σ 1,
      queerInl a ∈ LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ)) := by
    intro a ha
    have hsub : weylSuperGrading K σ 1 ≤
        (LieSuperalgebra.derivedSubmodule
            (queerSuperGrading (weylSuperGrading K σ))).comap
          (queerInlLinearMap K (WeylAlgebra K σ)) := by
      rw [weylSuperGrading_def, Submodule.span_le]
      rintro _ ⟨⟨α, β⟩, hp, rfl⟩
      have hne : α ≠ β := by
        intro heq; subst heq
        have hp0 : pbwParity (α, α) = 0 := by
          rw [pbwParity_apply, ← two_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [hp0] at hp; exact absurd hp (by decide)
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hne
      have hevenE : WeylAlgebra.X K j * WeylAlgebra.D K j ∈ weylSuperGrading K σ 0 := by
        simpa [h11] using SetLike.mul_mem_graded (X_mem_weylSuperGrading_one (R := K) j)
          (D_mem_weylSuperGrading_one (R := K) j)
      have hoddM : WeylAlgebra.universalPbwBasis K σ (α, β) ∈ weylSuperGrading K σ 1 :=
        hp ▸ universalPbwBasis_mem_weylSuperGrading _
      have hbr : (queerSuperLieSuperalgebra (weylSuperGrading K σ)).bracket
          (queerInl (WeylAlgebra.X K j * WeylAlgebra.D K j))
          (queerInl (WeylAlgebra.universalPbwBasis K σ (α, β))) =
          queerInl (((α j : K) - (β j : K)) • WeylAlgebra.universalPbwBasis K σ (α, β)) := by
        rw [case3_bracket_even_odd _ hevenE hoddM, X_mul_D_universalPbwBasis_sub_right]
      have hcoef : ((α j : K) - (β j : K)) ≠ 0 := by
        intro h0
        exact hj (Nat.cast_injective (sub_eq_zero.mp h0))
      have hmem_br : queerInl (((α j : K) - (β j : K)) •
          WeylAlgebra.universalPbwBasis K σ (α, β)) ∈
          LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ)) := by
        rw [← hbr]
        exact LieSuperalgebra.bracket_mem_derivedSubmodule
          (queerSuperGrading (weylSuperGrading K σ)) _ _
      have hsm := Submodule.smul_mem
        (LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ)))
        (((α j : K) - (β j : K))⁻¹) hmem_br
      have heq : (((α j : K) - (β j : K))⁻¹) •
          queerInl (((α j : K) - (β j : K)) • WeylAlgebra.universalPbwBasis K σ (α, β)) =
          queerInl (WeylAlgebra.universalPbwBasis K σ (α, β)) := by
        rw [show queerInl (((α j : K) - (β j : K)) • WeylAlgebra.universalPbwBasis K σ (α, β)) =
            ((α j : K) - (β j : K)) • queerInl (WeylAlgebra.universalPbwBasis K σ (α, β)) from
            (queerInlLinearMap K (WeylAlgebra K σ)).map_smul _ _,
          smul_smul, inv_mul_cancel₀ hcoef, one_smul]
      change queerInl (WeylAlgebra.universalPbwBasis K σ (α, β)) ∈
        LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ))
      rwa [heq] at hsm
    exact hsub ha
  have hpi0 : ∀ x ∈ weylSuperGrading K σ 0,
      queerPi x ∈ LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ)) := by
    obtain ⟨i₀⟩ := ‹Nonempty σ›
    intro x hx
    have hsub : weylSuperGrading K σ 0 ≤
        (LieSuperalgebra.derivedSubmodule
            (queerSuperGrading (weylSuperGrading K σ))).comap
          (queerPiLinearMap K (WeylAlgebra K σ)) := by
      rw [weylSuperGrading_def, Submodule.span_le]
      rintro _ ⟨⟨α, β⟩, hp, rfl⟩
      have hoddB : WeylAlgebra.universalPbwBasis K σ (Finsupp.single i₀ 1 + α, β) ∈
          weylSuperGrading K σ 1 :=
        (pbwParity_add_single_left_odd i₀ α β hp) ▸ universalPbwBasis_mem_weylSuperGrading _
      have hbr : (queerSuperLieSuperalgebra (weylSuperGrading K σ)).bracket
          (queerInl (WeylAlgebra.D K i₀))
          (queerPi (WeylAlgebra.universalPbwBasis K σ (Finsupp.single i₀ 1 + α, β))) =
          queerPi (((α i₀ + 1 : ℕ) : K) • WeylAlgebra.universalPbwBasis K σ (α, β)) := by
        rw [case3_bracket_odd_piOdd _ (D_mem_weylSuperGrading_one i₀) hoddB,
          D_mul_universalPbwBasis, universalPbwBasis_mul_D,
          single_one_add_sub_one_erase, add_sub_cancel_left]
        simp [add_comm]
      have hne : ((α i₀ + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (α i₀))
      have hmem_br : queerPi (((α i₀ + 1 : ℕ) : K) • WeylAlgebra.universalPbwBasis K σ (α, β)) ∈
          LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ)) := by
        rw [← hbr]
        exact LieSuperalgebra.bracket_mem_derivedSubmodule
          (queerSuperGrading (weylSuperGrading K σ)) _ _
      have hsm := Submodule.smul_mem
        (LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ)))
        (((α i₀ + 1 : ℕ) : K)⁻¹) hmem_br
      have heq : (((α i₀ + 1 : ℕ) : K)⁻¹) •
          queerPi (((α i₀ + 1 : ℕ) : K) • WeylAlgebra.universalPbwBasis K σ (α, β)) =
          queerPi (WeylAlgebra.universalPbwBasis K σ (α, β)) := by
        rw [show queerPi (((α i₀ + 1 : ℕ) : K) • WeylAlgebra.universalPbwBasis K σ (α, β)) =
            ((α i₀ + 1 : ℕ) : K) • queerPi (WeylAlgebra.universalPbwBasis K σ (α, β)) from
            (queerPiLinearMap K (WeylAlgebra K σ)).map_smul _ _,
          smul_smul, inv_mul_cancel₀ hne, one_smul]
      change queerPi (WeylAlgebra.universalPbwBasis K σ (α, β)) ∈
        LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ))
      rwa [heq] at hsm
    exact hsub hx
  refine eq_top_iff.mpr fun z _ ↦ ?_
  have hz : z = queerInl (proj (weylSuperGrading K σ) 0 z.fst) +
      queerInl (proj (weylSuperGrading K σ) 1 z.fst) +
      (queerPi (proj (weylSuperGrading K σ) 0 z.snd) +
        queerPi (proj (weylSuperGrading K σ) 1 z.snd)) := by
    conv_lhs => rw [eq_queerInl_add_queerPi z,
      ← proj_zero_add_proj_one (weylSuperGrading K σ) z.fst,
      ← proj_zero_add_proj_one (weylSuperGrading K σ) z.snd]
    ext <;> simp
  rw [hz]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (hinl0 _ (proj_mem _ 0 _)) (hinl1 _ (proj_mem _ 1 _)))
    (Submodule.add_mem _ (hpi0 _ (proj_mem _ 0 _)) (hpi1 _ (proj_mem _ 1 _)))

/-- Over a characteristic-`0` field `K` with `[Nonempty σ]`, `q(W_\sigma)` admits **no** nonzero
supertraces (neither even nor odd). -/
theorem queerWeyl_no_nonzero_supertrace {K σ : Type*} [Field K] [CharZero K] [Nonempty σ]
    {T : QueerAssoc (WeylAlgebra K σ) →ₗ[K] K}
    (hT : IsSupertrace (queerSuperGrading (weylSuperGrading K σ)) T) :
    T = 0 := by
  ext z
  have hz : z ∈ LieSuperalgebra.derivedSubmodule (queerSuperGrading (weylSuperGrading K σ)) := by
    rw [queerWeyl_derivedSubmodule_eq_top K σ]
    trivial
  exact (isSupertrace_iff_derivedSubmodule_le (queerSuperGrading (weylSuperGrading K σ)) T).mp
    hT hz

end QueerWeyl

end

end Papers.arxiv_2302_11857
