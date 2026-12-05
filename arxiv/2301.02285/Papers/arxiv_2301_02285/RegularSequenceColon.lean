module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Polstra, "Primary Decompositions of
   Regular Sequences", arXiv:2301.02285v1, https://arxiv.org/abs/2301.02285v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Regular.RegularSequence
public import Papers.arxiv_2301_02285.SharpsLemma

import Mathlib.Algebra.BigOperators.Fin

/-!
# Permutable Regular Sequences, Multi-Index Colon Identities, and Short Exact Sequences

This module formalizes the multi-index notation (`Main.tex:195-202`), the permutable regular
sequence colon identity `(x^(n + e_i)) : x_i = (x^n)` (`Main.tex:203`), the fundamental short exact
sequence (`Main.tex:224`), and the inductive diagram chase (`Main.tex:228-235`) of Thomas Polstra,
*Primary Decompositions of Regular Sequences* (`arXiv:2301.02285v1`):

1. **Multi-index notation (`Main.tex:195-202`)**:
   - `seqPow x n` (`\underline{x}^{\underline{n}} = x_1^{n_1}, \ldots, x_t^{n_t}`) and
     `seqPowIdeal x n` (`(\underline{x}^{\underline{n}})`).
   - `basisVec i` (`e_i \in \mathbb{N}^{\oplus t}`), `onesVec t` (`\underline{1}`),
     `vecAbs n` (`|\underline{n}| = n_1 + \cdots + n_t`), `vecDot n n'` (`\underline{n} \cdot
     \underline{n}'`), and `replaceCoordOne n i`
     (`\underline{n} - (\underline{n} \cdot e_i - 1)e_i`, proved equal to `Function.update n i 1`
     whenever `1 ≤ n i`).
2. **Permutable regular sequences and the colon identity (`Main.tex:203, 224`)**:
   - Power stability: if `x : Fin t → R` is a permutable (weakly) regular sequence, then for any
     `n : Fin t → ℕ` (with `1 ≤ n i` for full regularity), `seqPow x n` is a permutable (weakly)
     regular sequence (`IsPermutableWeaklyRegular.of_seqPow`, `IsPermutableRegular.of_seqPow`).
   - Colon identity (`Main.tex:203`): `(seqPowIdeal x (n + basisVec i)).colon {x i} =
     seqPowIdeal x n` for every permutable weakly regular sequence `x` and `n : Fin t → ℕ`.
   - Short exact sequence (`Main.tex:224`): for `1 ≤ n' i`,
     `0 → R ⧸ (x^{n'}) →[· x_i] R ⧸ (x^{n' + e_i}) →[π] R ⧸ (x^{n' - (n' · e_i - 1)e_i}) → 0`
     is a short exact sequence of `R`-modules (`seqPowMulMap_injective`,
     `seqPowQuotMap_surjective`, `exact_seqPowMulMap_seqPowQuotMap`), and the diagram chase of
     `Main.tex:228-235` holds whenever a compatible lift `ψ` exists
     (`combinedEmbeddingMap_injective`).

## Main declarations

* `Papers.arxiv_2301_02285.seqPow`, `Papers.arxiv_2301_02285.seqPowIdeal`,
  `Papers.arxiv_2301_02285.basisVec`, `Papers.arxiv_2301_02285.onesVec`,
  `Papers.arxiv_2301_02285.vecAbs`, `Papers.arxiv_2301_02285.vecDot`,
  `Papers.arxiv_2301_02285.replaceCoordOne`,
  `Papers.arxiv_2301_02285.replaceCoordOne_eq_update`.
* `Papers.arxiv_2301_02285.IsPermutableWeaklyRegular`,
  `Papers.arxiv_2301_02285.IsPermutableRegular`,
  `Papers.arxiv_2301_02285.IsPermutableWeaklyRegular.of_seqPow`,
  `Papers.arxiv_2301_02285.IsPermutableRegular.of_seqPow`.
* `Papers.arxiv_2301_02285.seqPowIdeal_add_basisVec_colon_singleton`:
  `(\underline{x}^{\underline{n} + e_i}) : x_i = (\underline{x}^{\underline{n}})` (`Main.tex:203`).
* `Papers.arxiv_2301_02285.seqPowMulMap`, `Papers.arxiv_2301_02285.seqPowQuotMap`,
  `Papers.arxiv_2301_02285.seqPowMulMap_injective`,
  `Papers.arxiv_2301_02285.seqPowQuotMap_surjective`,
  `Papers.arxiv_2301_02285.exact_seqPowMulMap_seqPowQuotMap`: short exact sequence
  (`Main.tex:224`).
* `Papers.arxiv_2301_02285.combinedEmbeddingMap`,
  `Papers.arxiv_2301_02285.combinedEmbeddingMap_injective`: diagram chase (`Main.tex:228-235`).

## Source correspondence

* `Main.tex` (`arXiv:2301.02285v1`):
  - Multi-index notation (`Main.tex:195-202`): `seqPow`, `seqPowIdeal`, `basisVec`, `onesVec`,
    `vecAbs`, `vecDot`, `replaceCoordOne`, `replaceCoordOne_eq_update`.
  - Colon identity (`Main.tex:203`): `seqPowIdeal_add_basisVec_colon_singleton`,
    `IsPermutableRegular.seqPowIdeal_add_basisVec_colon_singleton`.
  - Short exact sequence and diagram step (`Main.tex:224-235`): `seqPowMulMap`, `seqPowQuotMap`,
    `seqPowMulMap_injective`, `seqPowQuotMap_surjective`, `exact_seqPowMulMap_seqPowQuotMap`,
    `combinedEmbeddingMap`, `combinedEmbeddingMap_injective`.

## Formalization Notes

None in the multi-index definitions, colon identity (`Main.tex:203`), or short exact sequence
(`Main.tex:224`). See `README.md#formalization-notes` for the discussion of Theorem 2.2.
-/

public section

namespace Papers.arxiv_2301_02285

open Ideal Submodule RingTheory.Sequence
open scoped Pointwise

universe u

/-! ### Multi-Index Notation (`Main.tex:195-202`) -/

section MultiIndexNotation

variable {R : Type u} [CommRing R] {t : ℕ}

/-- Componentwise power sequence `\underline{x}^{\underline{n}} = (x_1^{n_1}, \ldots, x_t^{n_t})`
(`Main.tex:198`). -/
def seqPow (x : Fin t → R) (n : Fin t → ℕ) : Fin t → R :=
  fun i ↦ x i ^ n i

@[simp]
theorem seqPow_apply (x : Fin t → R) (n : Fin t → ℕ) (i : Fin t) :
    seqPow x n i = x i ^ n i := by
  unfold seqPow
  rfl

/-- The ideal `(\underline{x}^{\underline{n}}) = (x_1^{n_1}, \ldots, x_t^{n_t})` generated by
`seqPow x n` (`Main.tex:122, 198`). -/
def seqPowIdeal (x : Fin t → R) (n : Fin t → ℕ) : Ideal R :=
  Ideal.ofList (List.ofFn (seqPow x n))

/-- Definitional expansion of `seqPowIdeal`. -/
theorem seqPowIdeal_def (x : Fin t → R) (n : Fin t → ℕ) :
    seqPowIdeal x n = Ideal.ofList (List.ofFn (seqPow x n)) := by
  unfold seqPowIdeal
  rfl

/-- `seqPowIdeal x n` coincides with `Ideal.span (Set.range (seqPow x n))`. -/
theorem seqPowIdeal_eq_span_range (x : Fin t → R) (n : Fin t → ℕ) :
    seqPowIdeal x n = Ideal.span (Set.range (seqPow x n)) := by
  unfold seqPowIdeal Ideal.ofList
  congr 1
  ext r
  simp [List.mem_ofFn]

/-- Every generator `x i ^ n i` belongs to `seqPowIdeal x n`. -/
theorem pow_mem_seqPowIdeal (x : Fin t → R) (n : Fin t → ℕ) (i : Fin t) :
    x i ^ n i ∈ seqPowIdeal x n := by
  rw [seqPowIdeal_eq_span_range]
  exact Ideal.subset_span ⟨i, seqPow_apply x n i⟩

/-- Coordinatewise order `n ≤ n'` reverses inclusion of `seqPowIdeal`: if `n ≤ n'`, then
`seqPowIdeal x n' ≤ seqPowIdeal x n`. -/
theorem seqPowIdeal_anti (x : Fin t → R) {n n' : Fin t → ℕ} (h : n ≤ n') :
    seqPowIdeal x n' ≤ seqPowIdeal x n := by
  rw [seqPowIdeal_eq_span_range, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [seqPow_apply]
  have hpow : x i ^ n' i = x i ^ (n' i - n i) * x i ^ n i := by
    rw [← pow_add, Nat.sub_add_cancel (h i)]
  rw [hpow]
  exact Ideal.mul_mem_left _ _ (pow_mem_seqPowIdeal x n i)

/-- The `i`-th standard basis vector `e_i \in \mathbb{N}^{\oplus t}` with `1` in coordinate `i`
and `0` elsewhere (`Main.tex:199`). -/
def basisVec (i : Fin t) : Fin t → ℕ :=
  fun j ↦ if j = i then 1 else 0

@[simp]
theorem basisVec_self (i : Fin t) : basisVec i i = 1 := by
  unfold basisVec
  simp

theorem basisVec_ne {i j : Fin t} (h : j ≠ i) : basisVec i j = 0 := by
  unfold basisVec
  simp [h]

/-- The all-ones vector `\underline{1} = (1, \ldots, 1) \in \mathbb{N}^{\oplus t}`
(`Main.tex:200`). -/
def onesVec (t : ℕ) : Fin t → ℕ :=
  fun _ ↦ 1

@[simp]
theorem onesVec_apply (i : Fin t) : onesVec t i = 1 := by
  unfold onesVec
  rfl

@[simp]
theorem seqPow_onesVec (x : Fin t → R) : seqPow x (onesVec t) = x := by
  ext i
  simp

/-- The `ℓ¹` weight `|\underline{n}| = n_1 + \cdots + n_t` (`Main.tex:124, 212`). -/
def vecAbs (n : Fin t → ℕ) : ℕ :=
  ∑ i : Fin t, n i

/-- Definitional expansion of `vecAbs`. -/
theorem vecAbs_def (n : Fin t → ℕ) : vecAbs n = ∑ i : Fin t, n i := by
  unfold vecAbs
  rfl

@[simp]
theorem vecAbs_onesVec (t : ℕ) : vecAbs (onesVec t) = t := by
  unfold vecAbs onesVec
  simp

@[simp]
theorem vecAbs_add_basisVec (n : Fin t → ℕ) (i : Fin t) :
    vecAbs (n + basisVec i) = vecAbs n + 1 := by
  unfold vecAbs basisVec
  simp [Pi.add_apply, Finset.sum_add_distrib]

/-- The dot product `\underline{n} \cdot \underline{n}'` on `\mathbb{N}^{\oplus t}`
(`Main.tex:201`). -/
def vecDot (n n' : Fin t → ℕ) : ℕ :=
  ∑ i : Fin t, n i * n' i

@[simp]
theorem vecDot_basisVec_right (n : Fin t → ℕ) (i : Fin t) :
    vecDot n (basisVec i) = n i := by
  unfold vecDot basisVec
  simp

/-- The coordinate replacement vector `\underline{n} - (\underline{n} \cdot e_i - 1)e_i`
(`Main.tex:201`). -/
def replaceCoordOne (n : Fin t → ℕ) (i : Fin t) : Fin t → ℕ :=
  fun j ↦ n j - (vecDot n (basisVec i) - 1) * basisVec i j

/-- As observed in `Main.tex:201`, when `1 ≤ n i`,
`\underline{n} - (\underline{n} \cdot e_i - 1)e_i` is the element of `\mathbb{N}^{\oplus t}`
obtained by replacing the `i`-th coordinate of `n` with `1` (`Function.update n i 1`). -/
theorem replaceCoordOne_eq_update {n : Fin t → ℕ} {i : Fin t} (hi : 1 ≤ n i) :
    replaceCoordOne n i = Function.update n i 1 := by
  unfold replaceCoordOne
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [vecDot_basisVec_right, basisVec_self, mul_one, Function.update_self]
    omega
  · simp [basisVec_ne hj, Function.update_of_ne hj]

end MultiIndexNotation

/-! ### Permutable Regular Sequences and Power Stability (`Main.tex:195-203`) -/

section PermutableRegular

variable {R : Type u} [CommRing R]

/-- A sequence `x : Fin t → R` is a permutable weakly regular sequence on `R` if every permutation
of `List.ofFn x` is weakly regular on `R`. -/
def IsPermutableWeaklyRegular {t : ℕ} (x : Fin t → R) : Prop :=
  ∀ l : List R, l.Perm (List.ofFn x) → IsWeaklyRegular R l

/-- A sequence `x : Fin t → R` is a permutable regular sequence on `R` (`Main.tex:120, 203, 208`)
if every permutation of `List.ofFn x` is a regular sequence on `R`. -/
def IsPermutableRegular {t : ℕ} (x : Fin t → R) : Prop :=
  ∀ l : List R, l.Perm (List.ofFn x) → RingTheory.Sequence.IsRegular R l

@[simp]
theorem isPermutableWeaklyRegular_iff {t : ℕ} (x : Fin t → R) :
    IsPermutableWeaklyRegular x ↔
      ∀ l : List R, l.Perm (List.ofFn x) → IsWeaklyRegular R l := by
  unfold IsPermutableWeaklyRegular
  rfl

@[simp]
theorem isPermutableRegular_iff {t : ℕ} (x : Fin t → R) :
    IsPermutableRegular x ↔
      ∀ l : List R, l.Perm (List.ofFn x) → RingTheory.Sequence.IsRegular R l := by
  unfold IsPermutableRegular
  rfl

theorem IsPermutableRegular.isRegular_ofFn {t : ℕ} {x : Fin t → R}
    (hx : IsPermutableRegular x) :
    RingTheory.Sequence.IsRegular R (List.ofFn x) :=
  hx (List.ofFn x) (List.Perm.refl _)

theorem IsPermutableRegular.toIsPermutableWeaklyRegular {t : ℕ} {x : Fin t → R}
    (hx : IsPermutableRegular x) : IsPermutableWeaklyRegular x :=
  fun l hl ↦ (hx l hl).toIsWeaklyRegular

theorem IsPermutableRegular.seqPowIdeal_ne_top {t : ℕ} {x : Fin t → R}
    (hx : IsPermutableRegular x) : seqPowIdeal x (onesVec t) ≠ ⊤ := by
  have hreg := hx (List.ofFn x) (List.Perm.refl _)
  have hne := hreg.top_ne_smul
  intro htop
  apply hne
  rw [seqPowIdeal, seqPow_onesVec] at htop
  rw [htop]
  simp [smul_eq_mul]

/-- Every element `x i` of a permutable regular sequence is a regular element (`IsSMulRegular R`)
and a non-unit (`¬ IsUnit (x i)`). -/
theorem IsPermutableRegular.isSMulRegular_and_not_isUnit {t : ℕ} {x : Fin t → R}
    (hx : IsPermutableRegular x) (i : Fin t) :
    IsSMulRegular R (x i) ∧ ¬ IsUnit (x i) := by
  have hmem : x i ∈ List.ofFn x := List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨s, t', hst⟩ := List.mem_iff_append.mp hmem
  have hperm : (x i :: (s ++ t')).Perm (List.ofFn x) := by
    rw [hst]
    exact List.perm_middle.symm
  have hreg := hx (x i :: (s ++ t')) hperm
  refine ⟨((isRegular_cons_iff R (x i) (s ++ t')).mp hreg).1, fun hu ↦ ?_⟩
  apply hx.seqPowIdeal_ne_top
  rw [Ideal.eq_top_iff_one]
  obtain ⟨u, hu_eq⟩ := hu
  have hmemIdeal : (u : R) ∈ seqPowIdeal x (onesVec t) := by
    have hxi : x i ∈ seqPowIdeal x (onesVec t) := by
      simpa using pow_mem_seqPowIdeal x (onesVec t) i
    rwa [← hu_eq] at hxi
  have h1 : (1 : R) = ↑u⁻¹ * (u : R) := (Units.inv_mul u).symm
  rw [h1]
  exact Ideal.mul_mem_left _ _ hmemIdeal

/-- **Two-element power regularity lemma.** If `a` is regular on an `R`-module `M` and `b` is
regular on `QuotSMulTop a M`, then `b` is regular on `QuotSMulTop (a ^ k) M` for every `k : ℕ`. -/
private theorem isSMulRegular_quotSMulTop_pow {M : Type*} [AddCommGroup M] [Module R M]
    {a b : R} (ha : IsSMulRegular M a) (hb : IsSMulRegular (QuotSMulTop a M) b) (k : ℕ) :
    IsSMulRegular (QuotSMulTop (a ^ k) M) b := by
  induction k with
  | zero =>
    rw [pow_zero, isSMulRegular_on_quot_iff_lsmul_comap_le]
    intro m _
    rw [one_smul]
    exact Submodule.mem_top
  | succ k ih =>
    rw [isSMulRegular_on_quot_iff_lsmul_comap_le] at hb ih ⊢
    intro m hm
    rw [Submodule.mem_comap, LinearMap.lsmul_apply] at hm
    have hm' : b • m ∈ (a ^ k • (⊤ : Submodule R M)) := by
      rcases (Submodule.mem_smul_pointwise_iff_exists (b • m) (a ^ (k + 1)) ⊤).mp hm with
        ⟨w, _, hw⟩
      refine (Submodule.mem_smul_pointwise_iff_exists (b • m) (a ^ k) ⊤).mpr ⟨a • w,
        Submodule.mem_top, ?_⟩
      rw [smul_smul, ← pow_succ, hw]
    have hmk : m ∈ (a ^ k • (⊤ : Submodule R M)) := ih hm'
    rcases (Submodule.mem_smul_pointwise_iff_exists m (a ^ k) ⊤).mp hmk with ⟨u, _, rfl⟩
    rcases (Submodule.mem_smul_pointwise_iff_exists (b • a ^ k • u) (a ^ (k + 1)) ⊤).mp hm with
      ⟨v, _, hv⟩
    have hbu : b • u = a • v := by
      apply (ha.pow k)
      calc a ^ k • (b • u)
        _ = b • (a ^ k • u) := smul_comm (a ^ k) b u
        _ = a ^ (k + 1) • v := hv.symm
        _ = a ^ k • (a • v) := by rw [pow_succ, mul_smul]
    have hbu_mem : u ∈ (a • (⊤ : Submodule R M)).comap (LinearMap.lsmul R M b) := by
      rw [Submodule.mem_comap, LinearMap.lsmul_apply, hbu]
      exact (Submodule.mem_smul_pointwise_iff_exists (a • v) a ⊤).mpr ⟨v, Submodule.mem_top, rfl⟩
    have hu_mem : u ∈ (a • (⊤ : Submodule R M)) := hb hbu_mem
    rcases (Submodule.mem_smul_pointwise_iff_exists u a ⊤).mp hu_mem with ⟨z, _, rfl⟩
    refine (Submodule.mem_smul_pointwise_iff_exists (a ^ k • a • z) (a ^ (k + 1)) ⊤).mpr
      ⟨z, Submodule.mem_top, ?_⟩
    rw [pow_succ, mul_smul]

/-- Commutativity of successive `QuotSMulTop` quotients:
`QuotSMulTop a (QuotSMulTop b M) ≃ₗ[R] QuotSMulTop b (QuotSMulTop a M)`. -/
private def quotSMulTopCommEquiv (a b : R) (M : Type*) [AddCommGroup M] [Module R M] :
    QuotSMulTop a (QuotSMulTop b M) ≃ₗ[R] QuotSMulTop b (QuotSMulTop a M) :=
  (QuotSMulTop.congr a (Submodule.quotEquivOfEq _ _
    (by rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul])).symm).trans
    ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopOuter M a [b]).symm.trans
      ((Submodule.quotEquivOfEq _ _ (by
          simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
          rw [sup_comm])).trans
        ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopOuter M b [a]).trans
          (QuotSMulTop.congr b (Submodule.quotEquivOfEq _ _
            (by rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul]))))))

/-- Head power stability for permutable weakly regular lists: if every permutation of `a :: suf` is
weakly regular on `M`, then `a ^ k :: suf` is weakly regular on `M`. -/
private theorem isWeaklyRegular_pow_cons_of_forall_perm (a : R) (k : ℕ) :
    ∀ (suf : List R) {M : Type u} [AddCommGroup M] [Module R M],
      (∀ l : List R, l.Perm (a :: suf) → IsWeaklyRegular M l) →
        IsWeaklyRegular M (a ^ k :: suf)
  | [], M, _, _, h => by
    rw [isWeaklyRegular_singleton_iff]
    have ha : IsSMulRegular M a :=
      (isWeaklyRegular_singleton_iff M a).mp (h [a] (List.Perm.refl _))
    exact ha.pow k
  | b :: suf', M, _, _, h => by
    have hab : IsWeaklyRegular M (a :: b :: suf') := h (a :: b :: suf') (List.Perm.refl _)
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff] at hab
    obtain ⟨ha, hb, _⟩ := hab
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff]
    refine ⟨ha.pow k, isSMulRegular_quotSMulTop_pow ha hb k, ?_⟩
    have h_on_b : ∀ l : List R, l.Perm (a :: suf') → IsWeaklyRegular (QuotSMulTop b M) l := by
      intro l hl
      have hbl : IsWeaklyRegular M (b :: l) :=
        h (b :: l) ((hl.cons b).trans (List.Perm.swap a b suf'))
      exact ((isWeaklyRegular_cons_iff M b l).mp hbl).2
    have ih := isWeaklyRegular_pow_cons_of_forall_perm a k suf' (M := QuotSMulTop b M) h_on_b
    have ih' : IsWeaklyRegular (QuotSMulTop (a ^ k) (QuotSMulTop b M)) suf' :=
      ((isWeaklyRegular_cons_iff (QuotSMulTop b M) (a ^ k) suf').mp ih).2
    exact (LinearEquiv.isWeaklyRegular_congr (quotSMulTopCommEquiv (a ^ k) b M) suf').mp ih'

/-- Middle power stability for permutable weakly regular lists: if every permutation of
`a :: (pre ++ suf)` is weakly regular on `M`, then `pre ++ a ^ k :: suf` is weakly regular on
`M`. -/
private theorem isWeaklyRegular_append_pow_cons_of_forall_perm (a : R) (k : ℕ) :
    ∀ (pre suf : List R) {M : Type u} [AddCommGroup M] [Module R M],
      (∀ l : List R, l.Perm (a :: (pre ++ suf)) → IsWeaklyRegular M l) →
        IsWeaklyRegular M (pre ++ a ^ k :: suf)
  | [], suf, M, _, _, h => isWeaklyRegular_pow_cons_of_forall_perm a k suf h
  | b :: pre', suf, M, _, _, h => by
    rw [List.cons_append, isWeaklyRegular_cons_iff]
    have hb_head : IsWeaklyRegular M (b :: a :: (pre' ++ suf)) :=
      h (b :: a :: (pre' ++ suf)) (List.Perm.swap a b (pre' ++ suf))
    refine ⟨((isWeaklyRegular_cons_iff M b _).mp hb_head).1, ?_⟩
    apply isWeaklyRegular_append_pow_cons_of_forall_perm a k pre' suf (M := QuotSMulTop b M)
    intro l hl
    have hbl : IsWeaklyRegular M (b :: l) :=
      h (b :: l) ((hl.cons b).trans (List.Perm.swap a b (pre' ++ suf)))
    exact ((isWeaklyRegular_cons_iff M b l).mp hbl).2

/-- Single-entry power replacement in a permutable weakly regular list preserves weak regularity of
all permutations. -/
private theorem forall_perm_isWeaklyRegular_pow_cons {M : Type u} [AddCommGroup M] [Module R M]
    (a : R) (k : ℕ) (rest : List R)
    (h : ∀ l : List R, l.Perm (a :: rest) → IsWeaklyRegular M l) :
    ∀ l' : List R, l'.Perm (a ^ k :: rest) → IsWeaklyRegular M l' := by
  intro l' hl'
  have hmem : a ^ k ∈ l' := hl'.symm.subset List.mem_cons_self
  obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hmem
  have hrest : (pre ++ suf).Perm rest :=
    (List.perm_middle.symm.trans hl').cons_inv
  apply isWeaklyRegular_append_pow_cons_of_forall_perm a k pre suf
  intro l hl
  exact h l (hl.trans (hrest.cons a))

/-- Iterated power replacement along any list of `(element, exponent)` pairs preserves weak
regularity of all permutations. -/
private theorem forall_perm_isWeaklyRegular_map_pow :
    ∀ (pairs : List (R × ℕ)) (acc : List R) {M : Type u} [AddCommGroup M] [Module R M],
      (∀ l : List R, l.Perm (pairs.map Prod.fst ++ acc) → IsWeaklyRegular M l) →
        ∀ l' : List R,
          l'.Perm (pairs.map (fun p ↦ p.1 ^ p.2) ++ acc) → IsWeaklyRegular M l'
  | [], acc, M, _, _, h, l', hl' => h l' hl'
  | (a, k) :: pairs', acc, M, _, _, h, l', hl' => by
    have hstep : ∀ l : List R,
        l.Perm (a ^ k :: (pairs'.map Prod.fst ++ acc)) → IsWeaklyRegular M l := by
      apply forall_perm_isWeaklyRegular_pow_cons a k (pairs'.map Prod.fst ++ acc)
      intro l hl
      exact h l hl
    have hstep' : ∀ l : List R,
        l.Perm (pairs'.map Prod.fst ++ (a ^ k :: acc)) → IsWeaklyRegular M l := by
      intro l hl
      exact hstep l (hl.trans List.perm_middle)
    have ih := forall_perm_isWeaklyRegular_map_pow pairs' (a ^ k :: acc) (M := M) hstep'
    exact ih l' (hl'.trans List.perm_middle.symm)

/-- **Power stability of permutable weakly regular sequences.** If `x : Fin t → R` is a permutable
weakly regular sequence, then `seqPow x n` (`x_1^{n_1}, \ldots, x_t^{n_t}`) is a permutable weakly
regular sequence for every `n : Fin t → ℕ`. -/
theorem IsPermutableWeaklyRegular.of_seqPow {t : ℕ} {x : Fin t → R}
    (hx : IsPermutableWeaklyRegular x) (n : Fin t → ℕ) :
    IsPermutableWeaklyRegular (seqPow x n) := by
  intro l' hl'
  let pairs : List (R × ℕ) := List.ofFn (fun i : Fin t ↦ (x i, n i))
  have hfst : pairs.map Prod.fst = List.ofFn x := by
    ext i
    simp [pairs]
  have hpow : pairs.map (fun p ↦ p.1 ^ p.2) = List.ofFn (seqPow x n) := by
    ext i
    simp [pairs]
  apply forall_perm_isWeaklyRegular_map_pow pairs [] (M := R)
  · intro l hl
    rw [List.append_nil, hfst] at hl
    exact hx l hl
  · rw [List.append_nil, hpow]
    exact hl'

/-- **Power stability of permutable regular sequences.** If `x : Fin t → R` is a permutable regular
sequence and `1 ≤ n i` for all `i : Fin t`, then `seqPow x n` is a permutable regular sequence. -/
theorem IsPermutableRegular.of_seqPow {t : ℕ} {x : Fin t → R}
    (hx : IsPermutableRegular x) {n : Fin t → ℕ} (hn : ∀ i, 1 ≤ n i) :
    IsPermutableRegular (seqPow x n) := by
  intro l hl
  refine ⟨hx.toIsPermutableWeaklyRegular.of_seqPow n l hl, ?_⟩
  have hideal : Ideal.ofList l = seqPowIdeal x n := by
    unfold seqPowIdeal Ideal.ofList
    congr 1
    ext r
    exact hl.mem_iff
  have hle : seqPowIdeal x n ≤ seqPowIdeal x (onesVec t) := seqPowIdeal_anti x hn
  intro htop
  apply hx.seqPowIdeal_ne_top
  change (⊤ : Ideal R) = Ideal.ofList l • (⊤ : Ideal R) at htop
  simp only [smul_eq_mul, Ideal.mul_top, hideal] at htop
  exact top_unique (htop.le.trans hle)

end PermutableRegular

/-! ### The Colon Identity
`(\underline{x}^{\underline{n} + e_i}) : x_i = (\underline{x}^{\underline{n}})` (`Main.tex:203`) -/

section ColonIdentity

variable {R : Type u} [CommRing R] {t : ℕ}

private theorem ne_of_mem_erase_finRange {i j : Fin t} (hj : j ∈ (List.finRange t).erase i) :
    j ≠ i := by
  have hnodup : List.Nodup (i :: (List.finRange t).erase i) :=
    (List.nodup_finRange t).perm (List.perm_cons_erase (List.mem_finRange i))
  exact fun h ↦ (List.nodup_cons.mp hnodup).1 (h ▸ hj)

/-- The ideal generated by `{x j ^ n j | j ≠ i}`, i.e. all generators of `seqPowIdeal x n` except
the `i`-th generator. -/
def otherGeneratorsIdeal (x : Fin t → R) (n : Fin t → ℕ) (i : Fin t) : Ideal R :=
  Ideal.ofList (((List.finRange t).erase i).map (seqPow x n))

/-- Decomposition of `seqPowIdeal x n` as `otherGeneratorsIdeal x n i ⊔ Ideal.span {x i ^ n i}`. -/
theorem seqPowIdeal_eq_otherGeneratorsIdeal_sup (x : Fin t → R) (n : Fin t → ℕ) (i : Fin t) :
    seqPowIdeal x n = otherGeneratorsIdeal x n i ⊔ Ideal.span {x i ^ n i} := by
  have hperm : (i :: (List.finRange t).erase i).Perm (List.finRange t) :=
    (List.perm_cons_erase (List.mem_finRange i)).symm
  have hmap : ((i :: (List.finRange t).erase i).map (seqPow x n)).Perm
      (List.ofFn (seqPow x n)) := by
    rw [List.ofFn_eq_map]
    exact hperm.map (seqPow x n)
  have hlist : Ideal.ofList (List.ofFn (seqPow x n)) =
      Ideal.ofList ((i :: (List.finRange t).erase i).map (seqPow x n)) := by
    unfold Ideal.ofList
    congr 1
    ext r
    exact hmap.symm.mem_iff
  rw [seqPowIdeal_def, hlist, List.map_cons, Ideal.ofList_cons, sup_comm]
  rfl

/-- `otherGeneratorsIdeal x (n + basisVec i) i = otherGeneratorsIdeal x n i` because
`(n + basisVec i) j = n j` for all `j ≠ i`. -/
theorem otherGeneratorsIdeal_add_basisVec (x : Fin t → R) (n : Fin t → ℕ) (i : Fin t) :
    otherGeneratorsIdeal x (n + basisVec i) i = otherGeneratorsIdeal x n i := by
  unfold otherGeneratorsIdeal
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have hjne : j ≠ i := ne_of_mem_erase_finRange hj
  simp [Pi.add_apply, basisVec_ne hjne]

/-- If `x : Fin t → R` is a permutable weakly regular sequence, then for every `n : Fin t → ℕ` and
`i : Fin t`, `x i` is regular on `R ⧸ otherGeneratorsIdeal x n i`. -/
theorem IsPermutableWeaklyRegular.isSMulRegular_quot_otherGeneratorsIdeal
    {x : Fin t → R} (hx : IsPermutableWeaklyRegular x) (n : Fin t → ℕ) (i : Fin t) :
    IsSMulRegular (R ⧸ otherGeneratorsIdeal x n i) (x i) := by
  let n' : Fin t → ℕ := Function.update n i 1
  have hn'_other : otherGeneratorsIdeal x n' i = otherGeneratorsIdeal x n i := by
    unfold otherGeneratorsIdeal
    congr 1
    refine List.map_congr_left fun j hj ↦ ?_
    have hjne : j ≠ i := ne_of_mem_erase_finRange hj
    simp [n', Function.update_of_ne hjne]
  have hperm_idx : (((List.finRange t).erase i) ++ [i]).Perm (List.finRange t) :=
    List.perm_append_comm.trans (List.perm_cons_erase (List.mem_finRange i)).symm
  have hperm : ((((List.finRange t).erase i).map (seqPow x n')) ++ [x i]).Perm
      (List.ofFn (seqPow x n')) := by
    have h1 := hperm_idx.map (seqPow x n')
    rw [List.map_append, List.map_singleton, ← List.ofFn_eq_map] at h1
    have hxi : seqPow x n' i = x i := by simp [n']
    rwa [hxi] at h1
  have hweak := hx.of_seqPow n' _ hperm
  rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff] at hweak
  have hsmul : (Ideal.ofList (((List.finRange t).erase i).map (seqPow x n')) • ⊤ : Ideal R) =
      otherGeneratorsIdeal x n i := by
    simp only [smul_eq_mul, Ideal.mul_top]
    exact hn'_other
  have hweak2 := hweak.2
  rwa [hsmul] at hweak2

/-- **The regular-sequence colon identity (`Main.tex:203`).** If `x_1, \ldots, x_t` is a permutable
weakly regular sequence in `R` and `n : Fin t → ℕ`, then
`(\underline{x}^{\underline{n} + e_i}) : x_i = (\underline{x}^{\underline{n}})`. -/
theorem seqPowIdeal_add_basisVec_colon_singleton {x : Fin t → R}
    (hx : IsPermutableWeaklyRegular x) (n : Fin t → ℕ) (i : Fin t) :
    (seqPowIdeal x (n + basisVec i)).colon {x i} = seqPowIdeal x n := by
  have hreg := hx.isSMulRegular_quot_otherGeneratorsIdeal n i
  rw [isSMulRegular_on_quot_iff_lsmul_comap_le] at hreg
  rw [seqPowIdeal_eq_otherGeneratorsIdeal_sup x (n + basisVec i) i,
    otherGeneratorsIdeal_add_basisVec,
    seqPowIdeal_eq_otherGeneratorsIdeal_sup x n i]
  have hni : (n + basisVec i) i = n i + 1 := by simp [Pi.add_apply]
  rw [hni]
  ext r
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
  · rw [Submodule.mem_sup] at hr
    obtain ⟨u, hu, v, hv, huv⟩ := hr
    rw [Ideal.mem_span_singleton] at hv
    obtain ⟨s, rfl⟩ := hv
    have hdiff : x i * (r - x i ^ n i * s) ∈ otherGeneratorsIdeal x n i := by
      have heq : x i * (r - x i ^ n i * s) = u := by
        calc x i * (r - x i ^ n i * s)
          _ = r * x i - x i ^ (n i + 1) * s := by ring
          _ = (u + x i ^ (n i + 1) * s) - x i ^ (n i + 1) * s := by rw [huv]
          _ = u := add_sub_cancel_right u _
      rw [heq]
      exact hu
    have hmem : r - x i ^ n i * s ∈ otherGeneratorsIdeal x n i :=
      hreg hdiff
    have hr_eq : r = (r - x i ^ n i * s) + x i ^ n i * s := (sub_add_cancel r _).symm
    rw [hr_eq]
    exact Submodule.add_mem_sup hmem (Ideal.mem_span_singleton.mpr ⟨s, rfl⟩)
  · rw [Submodule.mem_sup] at hr
    obtain ⟨u, hu, v, hv, rfl⟩ := hr
    rw [Ideal.mem_span_singleton] at hv
    obtain ⟨s, rfl⟩ := hv
    rw [add_mul]
    refine Submodule.add_mem_sup (Ideal.mul_mem_right (x i) _ hu)
      (Ideal.mem_span_singleton.mpr ⟨s, by ring⟩)

/-- Variant of `seqPowIdeal_add_basisVec_colon_singleton` for permutable regular sequences
(`Main.tex:203`). -/
theorem IsPermutableRegular.seqPowIdeal_add_basisVec_colon_singleton {x : Fin t → R}
    (hx : IsPermutableRegular x) (n : Fin t → ℕ) (i : Fin t) :
    (seqPowIdeal x (n + basisVec i)).colon {x i} = seqPowIdeal x n :=
  Papers.arxiv_2301_02285.seqPowIdeal_add_basisVec_colon_singleton
    hx.toIsPermutableWeaklyRegular n i

end ColonIdentity

/-! ### The Fundamental Short Exact Sequence (`Main.tex:224`) and Diagram Chase -/

section ShortExactSequence

variable {R : Type u} [CommRing R] {t : ℕ}

/-- Multiplication by `x i` descends to an `R`-linear map
`\cdot x_i : R ⧸ (\underline{x}^{\underline{n}'}) →ₗ[R] R ⧸ (\underline{x}^{\underline{n}' + e_i})`
(`Main.tex:224`). -/
def seqPowMulMap (x : Fin t → R) (n' : Fin t → ℕ) (i : Fin t) :
    (R ⧸ seqPowIdeal x n') →ₗ[R] R ⧸ seqPowIdeal x (n' + basisVec i) :=
  Submodule.liftQ (seqPowIdeal x n')
    ((Submodule.mkQ (seqPowIdeal x (n' + basisVec i))).comp (LinearMap.lsmul R R (x i))) (by
      intro r hr
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.lsmul_apply, smul_eq_mul,
        Submodule.mkQ_apply]
      change Ideal.Quotient.mk (seqPowIdeal x (n' + basisVec i)) (x i * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [seqPowIdeal_eq_otherGeneratorsIdeal_sup x n' i] at hr
      rw [seqPowIdeal_eq_otherGeneratorsIdeal_sup x (n' + basisVec i) i,
        otherGeneratorsIdeal_add_basisVec]
      have hni : (n' + basisVec i) i = n' i + 1 := by simp [Pi.add_apply]
      rw [hni]
      rw [Submodule.mem_sup] at hr
      obtain ⟨u, hu, v, hv, rfl⟩ := hr
      rw [Ideal.mem_span_singleton] at hv
      obtain ⟨s, rfl⟩ := hv
      rw [mul_add]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ (x i) hu)
        (Ideal.mem_span_singleton.mpr ⟨s, by ring⟩))

@[simp]
theorem seqPowMulMap_mk (x : Fin t → R) (n' : Fin t → ℕ) (i : Fin t) (r : R) :
    seqPowMulMap x n' i (Ideal.Quotient.mk (seqPowIdeal x n') r) =
      Ideal.Quotient.mk (seqPowIdeal x (n' + basisVec i)) (x i * r) := by
  unfold seqPowMulMap
  rfl

/-- When `1 ≤ n' i`, `(\underline{x}^{\underline{n}' + e_i}) + (x_i) =
(\underline{x}^{\underline{n}' - (\underline{n}' \cdot e_i - 1)e_i})`. -/
theorem seqPowIdeal_add_basisVec_sup_span {x : Fin t → R} {n' : Fin t → ℕ} {i : Fin t}
    (hi : 1 ≤ n' i) :
    seqPowIdeal x (n' + basisVec i) ⊔ Ideal.span {x i} =
      seqPowIdeal x (replaceCoordOne n' i) := by
  rw [replaceCoordOne_eq_update hi,
    seqPowIdeal_eq_otherGeneratorsIdeal_sup x (n' + basisVec i) i,
    otherGeneratorsIdeal_add_basisVec,
    seqPowIdeal_eq_otherGeneratorsIdeal_sup x (Function.update n' i 1) i]
  have hother : otherGeneratorsIdeal x (Function.update n' i 1) i =
      otherGeneratorsIdeal x n' i := by
    unfold otherGeneratorsIdeal
    congr 1
    refine List.map_congr_left fun j hj ↦ ?_
    have hjne : j ≠ i := ne_of_mem_erase_finRange hj
    simp [Function.update_of_ne hjne]
  rw [hother, Function.update_self, pow_one, sup_assoc]
  congr 1
  rw [sup_eq_right, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  have hni : (n' + basisVec i) i = n' i + 1 := by simp [Pi.add_apply]
  rw [hni, pow_succ']
  exact dvd_mul_right (x i) (x i ^ n' i)

/-- In particular, `seqPowIdeal x (n' + basisVec i) ≤ seqPowIdeal x (replaceCoordOne n' i)`. -/
theorem seqPowIdeal_add_basisVec_le_replaceCoordOne (x : Fin t → R) (n' : Fin t → ℕ) (i : Fin t) :
    seqPowIdeal x (n' + basisVec i) ≤ seqPowIdeal x (replaceCoordOne n' i) := by
  apply seqPowIdeal_anti
  intro j
  unfold replaceCoordOne
  simp only [Pi.add_apply]
  omega

/-- The quotient projection
`\pi : R ⧸ (\underline{x}^{\underline{n}' + e_i}) →ₗ[R]
R ⧸ (\underline{x}^{\underline{n}' - (\underline{n}' \cdot e_i - 1)e_i})` (`Main.tex:224`). -/
def seqPowQuotMap (x : Fin t → R) (n' : Fin t → ℕ) (i : Fin t) :
    (R ⧸ seqPowIdeal x (n' + basisVec i)) →ₗ[R]
      R ⧸ seqPowIdeal x (replaceCoordOne n' i) :=
  Submodule.factor (seqPowIdeal_add_basisVec_le_replaceCoordOne x n' i)

@[simp]
theorem seqPowQuotMap_mk (x : Fin t → R) (n' : Fin t → ℕ) (i : Fin t) (r : R) :
    seqPowQuotMap x n' i (Ideal.Quotient.mk (seqPowIdeal x (n' + basisVec i)) r) =
      Ideal.Quotient.mk (seqPowIdeal x (replaceCoordOne n' i)) r := by
  unfold seqPowQuotMap
  rfl

/-- **Injectivity of `\cdot x_i` in the short exact sequence (`Main.tex:224`).** If `x` is a
permutable weakly regular sequence, then `seqPowMulMap x n' i` is injective. -/
theorem seqPowMulMap_injective {x : Fin t → R} (hx : IsPermutableWeaklyRegular x)
    (n' : Fin t → ℕ) (i : Fin t) :
    Function.Injective (seqPowMulMap x n' i) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [LinearMap.mem_ker, seqPowMulMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hq
  have hmem : r ∈ (seqPowIdeal x (n' + basisVec i)).colon {x i} := by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact hq
  rw [seqPowIdeal_add_basisVec_colon_singleton hx n' i] at hmem
  rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  exact hmem

/-- **Surjectivity of `\pi` in the short exact sequence (`Main.tex:224`).** -/
theorem seqPowQuotMap_surjective (x : Fin t → R) (n' : Fin t → ℕ) (i : Fin t) :
    Function.Surjective (seqPowQuotMap x n' i) :=
  Submodule.factor_surjective (seqPowIdeal_add_basisVec_le_replaceCoordOne x n' i)

/-- **Exactness at the middle term of the short exact sequence (`Main.tex:224`).** When `1 ≤ n' i`,
`Function.Exact (seqPowMulMap x n' i) (seqPowQuotMap x n' i)` holds. -/
theorem exact_seqPowMulMap_seqPowQuotMap (x : Fin t → R) {n' : Fin t → ℕ} {i : Fin t}
    (hi : 1 ≤ n' i) :
    Function.Exact (seqPowMulMap x n' i) (seqPowQuotMap x n' i) := by
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [seqPowQuotMap_mk, Ideal.Quotient.eq_zero_iff_mem, ← seqPowIdeal_add_basisVec_sup_span hi,
    Submodule.mem_sup]
  refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ?_, fun ⟨q₀, hq₀⟩ ↦ ?_⟩
  · rw [Ideal.mem_span_singleton] at hv
    obtain ⟨s, rfl⟩ := hv
    refine ⟨Ideal.Quotient.mk (seqPowIdeal x n') s, ?_⟩
    rw [seqPowMulMap_mk, Ideal.Quotient.eq]
    have hdiff : x i * s - r = -u := by
      rw [← huv]
      ring
    rw [hdiff]
    exact neg_mem hu
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q₀
    rw [seqPowMulMap_mk, Ideal.Quotient.eq] at hq₀
    refine ⟨r - x i * s, ?_, x i * s, Ideal.mem_span_singleton.mpr ⟨s, rfl⟩, sub_add_cancel r _⟩
    have : r - x i * s = -(x i * s - r) := by ring
    rw [this]
    exact neg_mem hq₀

/-- The combined vertical map
`\varphi_{\underline{n}' + e_i} := (\psi_{\underline{n}'}, \varphi_{\underline{n}'[i \mapsto 1]}
\circ \pi)` from `Main.tex:230-235`. -/
def combinedEmbeddingMap {E₁ E₂ : Type*} [AddCommGroup E₁] [Module R E₁]
    [AddCommGroup E₂] [Module R E₂]
    (x : Fin t → R) (n' : Fin t → ℕ) (i : Fin t)
    (psi : (R ⧸ seqPowIdeal x (n' + basisVec i)) →ₗ[R] E₁)
    (phi_rep : (R ⧸ seqPowIdeal x (replaceCoordOne n' i)) →ₗ[R] E₂) :
    (R ⧸ seqPowIdeal x (n' + basisVec i)) →ₗ[R] E₁ × E₂ :=
  psi.prod (phi_rep.comp (seqPowQuotMap x n' i))

/-- **Diagram-chase injectivity (`Main.tex:228-235`).** If `1 ≤ n' i`, `\varphi_{\underline{n}'}`
and `\varphi_{\underline{n}' - (\underline{n}' \cdot e_i - 1)e_i}` are injective, and
`\psi_{\underline{n}'}` makes the left triangle commute
(`\psi_{\underline{n}'} \circ (\cdot x_i) = \varphi_{\underline{n}'}`), then
`combinedEmbeddingMap` is injective. -/
theorem combinedEmbeddingMap_injective {E₁ E₂ : Type*} [AddCommGroup E₁] [Module R E₁]
    [AddCommGroup E₂] [Module R E₂]
    {x : Fin t → R} {n' : Fin t → ℕ} {i : Fin t} (hi : 1 ≤ n' i)
    {phi_n' : (R ⧸ seqPowIdeal x n') →ₗ[R] E₁} (hphi_n' : Function.Injective phi_n')
    {psi : (R ⧸ seqPowIdeal x (n' + basisVec i)) →ₗ[R] E₁}
    (hcomm : psi.comp (seqPowMulMap x n' i) = phi_n')
    {phi_rep : (R ⧸ seqPowIdeal x (replaceCoordOne n' i)) →ₗ[R] E₂}
    (hphi_rep : Function.Injective phi_rep) :
    Function.Injective (combinedEmbeddingMap x n' i psi phi_rep) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  rw [LinearMap.mem_ker] at hq
  have hq1 : psi q = 0 := congrArg Prod.fst hq
  have hq2 : phi_rep (seqPowQuotMap x n' i q) = 0 := congrArg Prod.snd hq
  have hpi : seqPowQuotMap x n' i q = 0 :=
    hphi_rep (hq2.trans phi_rep.map_zero.symm)
  obtain ⟨q₀, rfl⟩ := (exact_seqPowMulMap_seqPowQuotMap x hi q).mp hpi
  have hphi0 : phi_n' q₀ = 0 := by
    rw [← LinearMap.congr_fun hcomm q₀, LinearMap.comp_apply, hq1]
  have hq₀ : q₀ = 0 := hphi_n' (hphi0.trans phi_n'.map_zero.symm)
  rw [hq₀, map_zero, Submodule.mem_bot]

end ShortExactSequence

end Papers.arxiv_2301_02285
