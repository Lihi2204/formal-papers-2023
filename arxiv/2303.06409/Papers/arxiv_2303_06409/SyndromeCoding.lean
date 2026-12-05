module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Valentini, Marco Chiani, "An
   Implementation of the Optimal Scheme for Energy Efficient Bus Encoding", arXiv:2303.06409
   (v1), https://arxiv.org/abs/2303.06409. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2303_06409.Defs
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Hamming

/-!
# Syndrome-Based and Coset-Leader Bus Encoding

Formalizes the general syndrome-based framework of Section III.C (`subsec:syndromeLike`, Figure 2)
of Valentini and Chiani (`arXiv:2303.06409v1`):

1. **General syndrome / coset-leader bus encoding (`eq:Hr`, Fig. 2)**:
   `syndromeBusEncoder`, `syndromeBusDecoder`, recoverability, invertibility, differential
   codebook and average Hamming transition distance, uniqueness below `(d_min - 1) / 2`, and
   existence of surjective parity-check matrices and complete coset-leader decoders.
2. **Perfect-code optimality (sharp repair of `arxiv2024.tex:309`)**:
   any complete coset-leader decoder of a `t`-perfect binary linear `[n, n - k]` code with
   `t ≤ n` outputs words of weight at most `t = dMax k (n - k)` covering the closed `t`-ball and
   achieves `dOpt k (n - k)`. Includes coordinate reindexing bridges.
3. **Counterexample to `arxiv2024.tex:309`**:
   the `[8, 3, 3]` code `nonPerfectExampleCode` has capability `t = 1` and is not `1`-perfect;
   every complete coset-leader decoder against any `5 × 8` parity-check matrix emits a word of
   weight `≥ 3` and strictly exceeds `dOpt 5 3 = 27 / 16`.

## Source correspondence

- `eq:Hr`, Fig. 2 (`arxiv2024.tex:291-308`): `mulVec_add_eq_of_mem_parityCheck`,
  `syndromeBusEncoder`, `syndromeBusDecoder`, `syndromeBusDecoder_syndromeBusEncoder`,
  `isInvertibleBusEncoder_syndromeBusEncoder`, `exists_parityCheckMatrix_surjective`,
  `exists_cosetLeaderDecoder`, `eq_of_mulVec_eq_of_hammingNorm_le`.
- `arxiv2024.tex:309`: `avgHammingDist_syndromeBusEncoder_of_isPerfectCode`,
  `nonPerfectExampleCode`, `nonPerfectExampleCode_syndrome_counterexample`.

## Formalization Notes

- At `arxiv2024.tex:309`, optimality with maximum transition weight `t` requires `t`-perfection:
  `nonPerfectExampleCode_syndrome_counterexample` refutes the unperfected claim on an `[8, 3, 3]`
  code (`t = 1`), while `avgHammingDist_syndromeBusEncoder_of_isPerfectCode` is the sharp repair.
- Figure 2 (`SyndromeBasedCoding.tex`) labels the transition word between `u_j` and `x_j` as
  `d_{j+1}` instead of `d_j`.
-/

public section

namespace Papers.arxiv_2303_06409

open TauCeti Matrix

private lemma zmod2_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (x i)

private lemma zmod2_neg_eq {ι : Type*} (x : ι → ZMod 2) : -x = x :=
  funext fun i ↦ CharTwo.neg_eq (x i)

private lemma zmod2_sub_eq_add {ι : Type*} (x y : ι → ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

/-- Reindexing the rows of a parity-check matrix preserves `IsParityCheckMatrix`. -/
theorem isParityCheckMatrix_submatrix_rows_equiv {k k' : ℕ} {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {H : Matrix (Fin k) ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (e : Fin k' ≃ Fin k) :
    C.IsParityCheckMatrix (H.submatrix e id) := by
  rw [LinearCode.isParityCheckMatrix_def]
  ext x
  simp only [Matrix.mem_checkedBy_iff]
  rw [LinearCode.isParityCheckMatrix_iff_mem] at hH
  rw [hH]
  constructor <;> intro hx
  · ext r
    simpa [Matrix.mulVec, dotProduct] using congrFun hx (e.symm r)
  · ext r
    simpa [Matrix.mulVec, dotProduct] using congrFun hx (e r)

/-- Reindexing the rows of a matrix preserves surjectivity of `mulVecLin`. -/
theorem surjective_submatrix_rows_equiv_mulVecLin {k k' : ℕ} {ι : Type*} [Fintype ι]
    {H : Matrix (Fin k) ι (ZMod 2)} (hsurj : Function.Surjective H.mulVecLin)
    (e : Fin k' ≃ Fin k) :
    Function.Surjective (H.submatrix e id).mulVecLin := by
  intro s
  obtain ⟨x, hx⟩ := hsurj (s ∘ e.symm)
  refine ⟨x, ?_⟩
  ext r
  have hr := congrFun hx (e r)
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hr

section GeneralSyndromeCoding

/-- Any codeword `c ∈ C` has zero syndrome under a parity-check matrix `H` of `C`. -/
theorem parityCheck_mulVec_eq_zero {ι ρ : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {H : Matrix ρ ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) {c : ι → ZMod 2} (hc : c ∈ C) :
    H *ᵥ c = 0 :=
  (LinearCode.isParityCheckMatrix_iff_mem.mp hH c).mp hc

/-- **Syndrome equation (`eq:Hr`, `arxiv2024.tex:291-299`)**: adding any codeword `c ∈ C` leaves
the syndrome under a parity-check matrix `H` of `C` unchanged: `H *ᵥ (c + e) = H *ᵥ e`. -/
theorem mulVec_add_eq_of_mem_parityCheck {ι ρ : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {H : Matrix ρ ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) {c : ι → ZMod 2} (hc : c ∈ C) (e : ι → ZMod 2) :
    H *ᵥ (c + e) = H *ᵥ e := by
  rw [Matrix.mulVec_add, parityCheck_mulVec_eq_zero hH hc, zero_add]

/-- Differential syndrome-based bus encoder (`subsec:syndromeLike`, Fig. 2): maps the
information word `u` to `xPrev + dec u`. -/
def syndromeBusEncoder {k n : ℕ} (dec : (Fin k → ZMod 2) → (Fin n → ZMod 2))
    (u : Fin k → ZMod 2) (xPrev : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  xPrev + dec u

/-- Definitional expansion of `syndromeBusEncoder`. -/
theorem syndromeBusEncoder_def {k n : ℕ} (dec : (Fin k → ZMod 2) → (Fin n → ZMod 2)) :
    syndromeBusEncoder dec = fun u xPrev ↦ xPrev + dec u := by rfl

/-- Pointwise evaluation of `syndromeBusEncoder`. -/
@[simp]
theorem syndromeBusEncoder_apply {k n : ℕ} (dec : (Fin k → ZMod 2) → (Fin n → ZMod 2))
    (u : Fin k → ZMod 2) (xPrev : Fin n → ZMod 2) :
    syndromeBusEncoder dec u xPrev = xPrev + dec u := by rfl

/-- Line decoder for `syndromeBusEncoder` using the parity-check matrix `H`: computes the
syndrome `H *ᵥ (x + xPrev)` of the observed transition vector `x + xPrev`. -/
def syndromeBusDecoder {k n : ℕ} (H : Matrix (Fin k) (Fin n) (ZMod 2))
    (x xPrev : Fin n → ZMod 2) : Fin k → ZMod 2 :=
  H *ᵥ (x + xPrev)

/-- Definitional expansion of `syndromeBusDecoder`. -/
theorem syndromeBusDecoder_def {k n : ℕ} (H : Matrix (Fin k) (Fin n) (ZMod 2)) :
    syndromeBusDecoder H = fun x xPrev ↦ H *ᵥ (x + xPrev) := by rfl

/-- Pointwise evaluation of `syndromeBusDecoder`. -/
@[simp]
theorem syndromeBusDecoder_apply {k n : ℕ} (H : Matrix (Fin k) (Fin n) (ZMod 2))
    (x xPrev : Fin n → ZMod 2) :
    syndromeBusDecoder H x xPrev = H *ᵥ (x + xPrev) := by rfl

/-- Recoverability (`eq:Hr`, Fig. 2): if `H *ᵥ dec s = s` for every syndrome `s`, then
`syndromeBusDecoder H` recovers `u` from `(syndromeBusEncoder dec u xPrev, xPrev)`. -/
theorem syndromeBusDecoder_syndromeBusEncoder {k n : ℕ}
    {H : Matrix (Fin k) (Fin n) (ZMod 2)} {dec : (Fin k → ZMod 2) → (Fin n → ZMod 2)}
    (hdec : ∀ s, H *ᵥ dec s = s) (u : Fin k → ZMod 2) (xPrev : Fin n → ZMod 2) :
    syndromeBusDecoder H (syndromeBusEncoder dec u xPrev) xPrev = u := by
  rw [syndromeBusDecoder_apply, syndromeBusEncoder_apply]
  have hcancel : xPrev + dec u + xPrev = dec u := by
    rw [add_right_comm, zmod2_add_self, zero_add]
  rw [hcancel, hdec u]

/-- Any injective syndrome decoder `dec` produces an invertible bus encoder. -/
theorem isInvertibleBusEncoder_syndromeBusEncoder_of_injective {k n : ℕ}
    {dec : (Fin k → ZMod 2) → (Fin n → ZMod 2)} (hdec : Function.Injective dec) :
    IsInvertibleBusEncoder (syndromeBusEncoder dec) := by
  rw [isInvertibleBusEncoder_iff]
  intro xPrev u₁ u₂ h
  exact hdec (add_left_cancel h)

/-- Any right-inverse syndrome decoder `dec` for `H` (`∀ s, H *ᵥ dec s = s`) yields an
invertible bus encoder. -/
theorem isInvertibleBusEncoder_syndromeBusEncoder {k n : ℕ}
    {H : Matrix (Fin k) (Fin n) (ZMod 2)} {dec : (Fin k → ZMod 2) → (Fin n → ZMod 2)}
    (hdec : ∀ s, H *ᵥ dec s = s) :
    IsInvertibleBusEncoder (syndromeBusEncoder dec) :=
  (isInvertibleBusEncoder_iff_exists_decoder _).mpr
    ⟨syndromeBusDecoder H, syndromeBusDecoder_syndromeBusEncoder hdec⟩

/-- The differential codebook of `syndromeBusEncoder dec` is independent of `xPrev` and equals
the image of `dec`. -/
theorem diffCodebook_syndromeBusEncoder {k n : ℕ}
    (dec : (Fin k → ZMod 2) → (Fin n → ZMod 2)) (xPrev : Fin n → ZMod 2) :
    diffCodebook (syndromeBusEncoder dec) xPrev = Finset.univ.image dec := by
  ext d
  simp only [mem_diffCodebook, syndromeBusEncoder_apply, Finset.mem_image, Finset.mem_univ,
    true_and]
  refine exists_congr fun u ↦ ?_
  rw [add_right_comm, zmod2_add_self, zero_add]

/-- Average Hamming transition distance of `syndromeBusEncoder dec` for any fixed `xPrev`. -/
theorem avgHammingDist_syndromeBusEncoder {k n : ℕ}
    (dec : (Fin k → ZMod 2) → (Fin n → ZMod 2)) (xPrev : Fin n → ZMod 2) :
    avgHammingDist (syndromeBusEncoder dec) xPrev =
      (∑ s : Fin k → ZMod 2, (hammingNorm (dec s) : ℝ)) / (2 ^ k : ℝ) := by
  rw [avgHammingDist_eq_sum_hammingNorm_add]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [syndromeBusEncoder_apply, add_right_comm, zmod2_add_self, zero_add]

/-- Uniform average Hamming transition distance of `syndromeBusEncoder dec`. -/
theorem uniformAvgHammingDist_syndromeBusEncoder {k n : ℕ}
    (dec : (Fin k → ZMod 2) → (Fin n → ZMod 2)) :
    uniformAvgHammingDist (syndromeBusEncoder dec) =
      (∑ s : Fin k → ZMod 2, (hammingNorm (dec s) : ℝ)) / (2 ^ k : ℝ) := by
  rw [uniformAvgHammingDist_def]
  have hsum : ∑ xPrev : Fin n → ZMod 2, avgHammingDist (syndromeBusEncoder dec) xPrev =
      (2 ^ n : ℝ) * ((∑ s : Fin k → ZMod 2, (hammingNorm (dec s) : ℝ)) / (2 ^ k : ℝ)) := by
    simp_rw [avgHammingDist_syndromeBusEncoder]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul]
    push_cast
    rfl
  rw [hsum]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- Linear independence of the rows of a matrix `H : Matrix ρ ι F` implies surjectivity of
`H.mulVecLin`. -/
theorem surjective_mulVecLin_of_linearIndependent_row {F ι ρ : Type*} [Field F]
    [Fintype ι] [Finite ρ] {H : Matrix ρ ι F} (hli : LinearIndependent F H.row) :
    Function.Surjective H.mulVecLin := by
  have := Fintype.ofFinite ρ
  rw [← LinearMap.range_eq_top]
  refine Submodule.eq_top_of_finrank_eq ?_
  have hrank : H.rank = Fintype.card ρ := hli.rank_matrix
  rw [Matrix.rank] at hrank
  rw [hrank, Module.finrank_fintype_fun_eq_card]

/-- Every binary linear code `C ≤ ι → ZMod 2` admits a parity-check matrix of size
`(Fintype.card ι - Module.finrank (ZMod 2) C) × ι` whose `mulVecLin` is surjective. -/
theorem exists_parityCheckMatrix_surjective {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) :
    ∃ H : Matrix (Fin (Fintype.card ι - Module.finrank (ZMod 2) C)) ι (ZMod 2),
      C.IsParityCheckMatrix H ∧ Function.Surjective H.mulVecLin := by
  obtain ⟨H, hH, hli⟩ := LinearCode.exists_isParityCheckMatrix C
  exact ⟨H, hH, surjective_mulVecLin_of_linearIndependent_row hli⟩

/-- **Existence of a complete minimum-weight coset-leader decoder**: for any linear code
`C ≤ ι → ZMod 2` checked by a surjective matrix `H : Matrix ρ ι (ZMod 2)`, there is a map
`dec : (ρ → ZMod 2) → (ι → ZMod 2)` producing a coset leader of syndrome `s` for every `s`. -/
theorem exists_cosetLeaderDecoder {ι ρ : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {H : Matrix ρ ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    ∃ dec : (ρ → ZMod 2) → (ι → ZMod 2),
      ∀ s, H *ᵥ dec s = s ∧ C.IsCosetLeader (dec s) := by
  classical
  have hex : ∀ s : ρ → ZMod 2,
      ∃ e : ι → ZMod 2, H *ᵥ e = s ∧ C.IsCosetLeader e := by
    intro s
    let u : (ι → ZMod 2) ⧸ C := hH.syndromeQuotientEquiv.symm ⟨s, hsurj s⟩
    obtain ⟨e, he_mk, he_lead⟩ := LinearCode.exists_isCosetLeader_mk_eq C u
    refine ⟨e, ?_, he_lead⟩
    have h1 : hH.syndromeQuotientEquiv (Submodule.Quotient.mk e) = ⟨s, hsurj s⟩ := by
      rw [he_mk]
      exact hH.syndromeQuotientEquiv.apply_symm_apply ⟨s, hsurj s⟩
    have h2 := congrArg Subtype.val h1
    rw [hH.coe_syndromeQuotientEquiv_mk e] at h2
    exact h2
  exact ⟨fun s ↦ (hex s).choose, fun s ↦ (hex s).choose_spec⟩

/-- Uniqueness of low-weight error patterns (`arxiv2024.tex:302-304`): for a linear code `C` of
minimum Hamming distance at least `2 * t + 1` checked by `H`, any two words of weight at most `t`
with the same syndrome coincide. -/
theorem eq_of_mulVec_eq_of_hammingNorm_le {ι ρ : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {H : Matrix ρ ι (ZMod 2)} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (ι → ZMod 2)).hammingMinDist)
    (hH : C.IsParityCheckMatrix H) {e d : ι → ZMod 2}
    (hs : H *ᵥ e = H *ᵥ d) (he : hammingNorm e ≤ t) (hd' : hammingNorm d ≤ t) :
    e = d := by
  by_contra hne
  have hc : e - d ∈ C := (hH.sub_mem_iff_mulVec_eq e d).mpr hs
  have hle : (C : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm (e - d) :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem hc (sub_ne_zero.mpr hne)
  have htri : hammingNorm (e - d) ≤ hammingNorm e + hammingNorm d := by
    rw [zmod2_sub_eq_add]
    exact hammingNorm_add_le e d
  omega

/-- Contrapositive (`arxiv2024.tex:302-303`): if two distinct error patterns `e ≠ d` of equal
Hamming weight yield the same syndrome `H *ᵥ e = H *ᵥ d`, then their weight exceeds
`(d_min - 1) / 2` (i.e., `d_min ≤ 2 * hammingNorm e`). -/
theorem lt_two_mul_hammingNorm_of_mulVec_eq_of_ne {ι ρ : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {H : Matrix ρ ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) {e d : ι → ZMod 2}
    (hs : H *ᵥ e = H *ᵥ d) (hne : e ≠ d) (hwt : hammingNorm e = hammingNorm d) :
    (C : Set (ι → ZMod 2)).hammingMinDist ≤ 2 * hammingNorm e := by
  have hc : e - d ∈ C := (hH.sub_mem_iff_mulVec_eq e d).mpr hs
  have hle : (C : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm (e - d) :=
    Set.hammingMinDist_le_hammingNorm C.zero_mem hc (sub_ne_zero.mpr hne)
  have htri : hammingNorm (e - d) ≤ hammingNorm e + hammingNorm d := by
    rw [zmod2_sub_eq_add]
    exact hammingNorm_add_le e d
  omega

end GeneralSyndromeCoding

section PerfectCodeOptimality

/-- Dimension identity for a surjective parity-check matrix `H : Matrix (Fin k) ι (ZMod 2)` of
a linear code `C`: `k + Module.finrank (ZMod 2) C = Fintype.card ι`. -/
theorem finrank_add_eq_card_of_isParityCheckMatrix_surjective {k : ℕ} {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {H : Matrix (Fin k) ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    k + Module.finrank (ZMod 2) C = Fintype.card ι := by
  have hker : LinearMap.ker H.mulVecLin = C := by
    rw [← Matrix.checkedBy_def, ← LinearCode.isParityCheckMatrix_def]
    exact hH
  have hrk := H.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, hker, Module.finrank_fintype_fun_eq_card] at hrk
  exact hrk

/-- For a `t`-perfect binary linear code `C` checked by a surjective `k × n` matrix `H`,
`Nat.card C * hammingBallVolume 2 n t = 2 ^ n` and `2 ^ k = hammingBallVolume 2 n t`. -/
theorem two_pow_eq_hammingBallVolume_of_isPerfectCode {k n t : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hperf : IsPerfectCode (C : Set (Fin n → ZMod 2)) t)
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    Nat.card C * hammingBallVolume 2 n t = 2 ^ n ∧ 2 ^ k = hammingBallVolume 2 n t := by
  have hsp := (isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mp hperf).2
  simp only [SetLike.coe_sort_coe, Fintype.card_fin, ZMod.card] at hsp
  have hdim := finrank_add_eq_card_of_isParityCheckMatrix_surjective hH hsurj
  rw [Fintype.card_fin] at hdim
  have hcard : Nat.card C = 2 ^ (Module.finrank (ZMod 2) C) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
  have hpow : 2 ^ n = 2 ^ (k + Module.finrank (ZMod 2) C) := by rw [hdim]
  rw [pow_add] at hpow
  refine ⟨hsp, ?_⟩
  have hmul : hammingBallVolume 2 n t * 2 ^ Module.finrank (ZMod 2) C =
      2 ^ k * 2 ^ Module.finrank (ZMod 2) C := by
    calc hammingBallVolume 2 n t * 2 ^ Module.finrank (ZMod 2) C
        = Nat.card C * hammingBallVolume 2 n t := by rw [hcard, mul_comm]
      _ = 2 ^ n := hsp
      _ = 2 ^ k * 2 ^ Module.finrank (ZMod 2) C := hpow
  have hpos : 0 < 2 ^ Module.finrank (ZMod 2) C := by positivity
  exact (Nat.eq_of_mul_eq_mul_right hpos hmul).symm

/-- For a `t`-perfect binary linear code `C` of length `n` checked surjectively by `k × n` matrix
`H`, if `t ≤ n`, then `dMax k (n - k) = t`. -/
theorem dMax_eq_of_isPerfectCode {k n t : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hperf : IsPerfectCode (C : Set (Fin n → ZMod 2)) t) (ht : t ≤ n)
    (hH : C.IsParityCheckMatrix H) (hsurj : Function.Surjective H.mulVecLin) :
    dMax k (n - k) = t := by
  have hdim := finrank_add_eq_card_of_isParityCheckMatrix_surjective hH hsurj
  rw [Fintype.card_fin] at hdim
  have hkn : k ≤ n := by omega
  have hvol : 2 ^ k = hammingBallVolume 2 n t :=
    (two_pow_eq_hammingBallVolume_of_isPerfectCode hperf hH hsurj).2
  have hadd : k + (n - k) = n := Nat.add_sub_of_le hkn
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · rw [hammingBallVolume_zero_right] at hvol
    have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rfl
      · have h2 : 2 ≤ 2 ^ k := Nat.le_self_pow hkpos.ne' 2
        omega
    subst hk0
    simp
  · refine dMax_eq_iff.mpr ⟨?_, Or.inr ?_⟩
    · rw [hadd, ← hvol]
    · rw [hadd]
      have hsucc := hammingBallVolume_succ 2 n (t - 1)
      rw [Nat.sub_add_cancel htpos, hammingSphereVolume_def] at hsucc
      have hpos : 0 < n.choose t * (2 - 1) ^ t := by
        simpa using Nat.choose_pos ht
      omega

/-- Every coset leader `e` of a `t`-perfect binary linear code `C` has weight at most `t`. -/
theorem hammingNorm_le_of_isCosetLeader_of_isPerfectCode {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {t : ℕ}
    (hperf : IsPerfectCode (C : Set (ι → ZMod 2)) t)
    {e : ι → ZMod 2} (hle : C.IsCosetLeader e) :
    hammingNorm e ≤ t := by
  obtain ⟨c, hc, he_ball⟩ := (isPerfectCode_iff.mp hperf).2 e
  rw [mem_hammingBall, hammingDist_eq_hammingNorm_sub, zmod2_sub_eq_add, add_comm] at he_ball
  exact ((LinearCode.isCosetLeader_iff.mp hle) c hc).trans he_ball

/-- In a `t`-perfect binary linear code `C` checked by `H`, any two words `e, d` of weight at
most `t` with the same syndrome `H *ᵥ e = H *ᵥ d` are equal. -/
theorem eq_of_mulVec_eq_of_hammingNorm_le_of_isPerfectCode {ι ρ : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {H : Matrix ρ ι (ZMod 2)} {t : ℕ}
    (hperf : IsPerfectCode (C : Set (ι → ZMod 2)) t)
    (hH : C.IsParityCheckMatrix H) {e d : ι → ZMod 2}
    (hs : H *ᵥ e = H *ᵥ d) (he : hammingNorm e ≤ t) (hd : hammingNorm d ≤ t) :
    e = d := by
  have hc : e - d ∈ C := (hH.sub_mem_iff_mulVec_eq e d).mpr hs
  have he0 : e ∈ hammingBall (0 : ι → ZMod 2) t := by
    rwa [mem_hammingBall, hammingDist_zero_left]
  have hec : e ∈ hammingBall (e - d) t := by
    rw [mem_hammingBall, hammingDist_eq_hammingNorm_sub, sub_sub_cancel_left, hammingNorm_neg]
    exact hd
  have huniq := (isPerfectCode_iff_existsUnique.mp hperf e).unique
    ⟨C.zero_mem, he0⟩ ⟨hc, hec⟩
  exact sub_eq_zero.mp huniq.symm

/-- For any complete coset-leader decoder `dec` of a `t`-perfect binary linear code `C`, the
differential codebook of `syndromeBusEncoder dec` equals the entire closed `t`-ball. -/
theorem diffCodebook_syndromeBusEncoder_of_isPerfectCode {k n t : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin k) (Fin n) (ZMod 2)}
    {dec : (Fin k → ZMod 2) → (Fin n → ZMod 2)}
    (hperf : IsPerfectCode (C : Set (Fin n → ZMod 2)) t)
    (hH : C.IsParityCheckMatrix H)
    (hdec : ∀ s, H *ᵥ dec s = s ∧ C.IsCosetLeader (dec s))
    (xPrev d : Fin n → ZMod 2) :
    d ∈ diffCodebook (syndromeBusEncoder dec) xPrev ↔ hammingNorm d ≤ t := by
  rw [diffCodebook_syndromeBusEncoder, Finset.mem_image]
  constructor
  · rintro ⟨s, -, rfl⟩
    exact hammingNorm_le_of_isCosetLeader_of_isPerfectCode hperf (hdec s).2
  · intro hd
    refine ⟨H *ᵥ d, Finset.mem_univ _, ?_⟩
    exact eq_of_mulVec_eq_of_hammingNorm_le_of_isPerfectCode hperf hH (hdec (H *ᵥ d)).1
      (hammingNorm_le_of_isCosetLeader_of_isPerfectCode hperf (hdec (H *ᵥ d)).2) hd

/-- **Sharp repair of `arxiv2024.tex:309` (Perfect Code Optimality Theorem)**: any complete
coset-leader syndrome decoder `dec` of a `t`-perfect binary linear code `C` (with `t ≤ n`)
implements an optimal `(k, n)` bus encoder of maximum transition weight `t = dMax k (n - k)`,
achieving `avgHammingDist (syndromeBusEncoder dec) xPrev = dOpt k (n - k)`. -/
theorem avgHammingDist_syndromeBusEncoder_of_isPerfectCode {k n t : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin k) (Fin n) (ZMod 2)}
    {dec : (Fin k → ZMod 2) → (Fin n → ZMod 2)}
    (hperf : IsPerfectCode (C : Set (Fin n → ZMod 2)) t) (ht : t ≤ n)
    (hH : C.IsParityCheckMatrix H)
    (hdec : ∀ s, H *ᵥ dec s = s ∧ C.IsCosetLeader (dec s))
    (xPrev : Fin n → ZMod 2) :
    avgHammingDist (syndromeBusEncoder dec) xPrev = dOpt k (n - k) := by
  have hsurj : Function.Surjective H.mulVecLin := fun s ↦ ⟨dec s, (hdec s).1⟩
  have hdim := finrank_add_eq_card_of_isParityCheckMatrix_surjective hH hsurj
  rw [Fintype.card_fin] at hdim
  have hkn : k ≤ n := by omega
  have hdmax : dMax k (n - k) = t := dMax_eq_of_isPerfectCode hperf ht hH hsurj
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hkn
  simp only [Nat.add_sub_cancel_left] at hdmax ⊢
  have hinv : IsInvertibleBusEncoder (syndromeBusEncoder dec) :=
    isInvertibleBusEncoder_syndromeBusEncoder (fun s ↦ (hdec s).1)
  refine (avgHammingDist_eq_dOpt_iff hinv xPrev).mpr ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · exact (diffCodebook_syndromeBusEncoder_of_isPerfectCode hperf hH hdec xPrev d).mpr
      (by omega)
  · exact ((diffCodebook_syndromeBusEncoder_of_isPerfectCode hperf hH hdec xPrev d).mp hd).trans
      hdmax.symm.le

/-- Uniform-input average transition distance corollary of
`avgHammingDist_syndromeBusEncoder_of_isPerfectCode`. -/
theorem uniformAvgHammingDist_syndromeBusEncoder_of_isPerfectCode {k n t : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {H : Matrix (Fin k) (Fin n) (ZMod 2)}
    {dec : (Fin k → ZMod 2) → (Fin n → ZMod 2)}
    (hperf : IsPerfectCode (C : Set (Fin n → ZMod 2)) t) (ht : t ≤ n)
    (hH : C.IsParityCheckMatrix H)
    (hdec : ∀ s, H *ᵥ dec s = s ∧ C.IsCosetLeader (dec s)) :
    uniformAvgHammingDist (syndromeBusEncoder dec) = dOpt k (n - k) := by
  rw [uniformAvgHammingDist_def]
  have havg : ∀ xPrev, avgHammingDist (syndromeBusEncoder dec) xPrev = dOpt k (n - k) :=
    avgHammingDist_syndromeBusEncoder_of_isPerfectCode hperf ht hH hdec
  simp_rw [havg]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul]
  push_cast
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

private lemma isPerfectCode_reindex_of {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι]
    [Fintype κ] [DecidableEq F] (C : LinearCode F ι) (e : κ ≃ ι) (t : ℕ)
    (h : IsPerfectCode (C : Set (ι → F)) t) :
    IsPerfectCode (reindex C e : Set (κ → F)) t := by
  rw [isPerfectCode_iff] at h ⊢
  refine ⟨fun c₁' hc₁' c₂' hc₂' hne' ↦ Finset.disjoint_left.mpr fun y' hy₁' hy₂' ↦ ?_,
    fun y' ↦ ?_⟩
  · obtain ⟨c₁, hc₁, h1⟩ := mem_reindex.mp hc₁'
    obtain ⟨c₂, hc₂, h2⟩ := mem_reindex.mp hc₂'
    have h1eq : c₁' = c₁ ∘ e := funext fun j ↦ (h1 j).symm
    have h2eq : c₂' = c₂ ∘ e := funext fun j ↦ (h2 j).symm
    have hne : c₁ ≠ c₂ := fun heq ↦ hne' (by rw [h1eq, h2eq, heq])
    rw [h1eq, mem_hammingBall, ← Equiv.hammingDist_comp e.symm] at hy₁'
    rw [h2eq, mem_hammingBall, ← Equiv.hammingDist_comp e.symm] at hy₂'
    have hs : ∀ c : ι → F, (c ∘ e) ∘ e.symm = c :=
      fun c ↦ funext fun i ↦ congrArg c (e.apply_symm_apply i)
    rw [hs c₁] at hy₁'
    rw [hs c₂] at hy₂'
    exact Finset.disjoint_left.mp (h.1 hc₁ hc₂ hne)
      (mem_hammingBall.mpr hy₁') (mem_hammingBall.mpr hy₂')
  · obtain ⟨c, hc, hy⟩ := h.2 (y' ∘ e.symm)
    refine ⟨c ∘ e, mem_reindex.mpr ⟨c, hc, fun _ ↦ rfl⟩, mem_hammingBall.mpr ?_⟩
    rw [← Equiv.hammingDist_comp e.symm,
      show (c ∘ e) ∘ e.symm = c from funext fun i ↦ congrArg c (e.apply_symm_apply i)]
    exact mem_hammingBall.mp hy

/-- Coordinate reindexing preserves `t`-perfection of a code. -/
theorem isPerfectCode_reindex_iff {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype κ]
    [DecidableEq F] (C : LinearCode F ι) (e : κ ≃ ι) (t : ℕ) :
    IsPerfectCode (reindex C e : Set (κ → F)) t ↔ IsPerfectCode (C : Set (ι → F)) t :=
  ⟨fun h ↦ by
    have h' := isPerfectCode_reindex_of (reindex C e) e.symm t h
    rwa [reindex_reindex, Equiv.symm_trans_self, reindex_refl] at h',
   isPerfectCode_reindex_of C e t⟩

/-- Reindexing the columns of a parity-check matrix `H` along `e : κ ≃ ι` gives a parity-check
matrix for `reindex C e`. -/
theorem isParityCheckMatrix_submatrix_equiv {F ι κ ρ : Type*} [Field F] [Fintype ι] [Fintype κ]
    {C : LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H) (e : κ ≃ ι) :
    (reindex C e).IsParityCheckMatrix (H.submatrix id e) := by
  rw [LinearCode.isParityCheckMatrix_def, Matrix.checkedBy_submatrix_equiv,
    (LinearCode.isParityCheckMatrix_def C H).mp hH, TauCeti.reindex_def]

/-- Reindexing the columns of a matrix along `e : κ ≃ ι` preserves surjectivity of `mulVecLin`. -/
theorem surjective_submatrix_equiv_mulVecLin {F ι κ ρ : Type*} [Field F] [Fintype ι] [Fintype κ]
    {H : Matrix ρ ι F} (hsurj : Function.Surjective H.mulVecLin) (e : κ ≃ ι) :
    Function.Surjective (H.submatrix id e).mulVecLin := by
  intro s
  obtain ⟨x, hx⟩ := hsurj s
  refine ⟨x ∘ e, ?_⟩
  have hid : (x ∘ e) ∘ e.symm = x := by ext i; simp
  rw [Matrix.mulVecLin_apply, Matrix.submatrix_mulVec_equiv, Function.comp_id, hid]
  exact hx

/-- Existence of an optimal syndrome-based bus encoder from any `t`-perfect binary linear code
over an arbitrary finite coordinate type `ι` (with `t ≤ Fintype.card ι`). -/
theorem exists_syndromeBusEncoder_of_isPerfectCode {ι : Type*} [Fintype ι]
    {C : LinearCode (ZMod 2) ι} {t : ℕ}
    (hperf : IsPerfectCode (C : Set (ι → ZMod 2)) t) (ht : t ≤ Fintype.card ι) :
    ∃ (H : Matrix (Fin (Fintype.card ι - Module.finrank (ZMod 2) C))
        (Fin (Fintype.card ι)) (ZMod 2))
      (dec : (Fin (Fintype.card ι - Module.finrank (ZMod 2) C) → ZMod 2) →
        (Fin (Fintype.card ι) → ZMod 2)),
      (reindex C (Fintype.equivFin ι).symm).IsParityCheckMatrix H ∧
        Function.Surjective H.mulVecLin ∧
        (∀ s, H *ᵥ dec s = s ∧ (reindex C (Fintype.equivFin ι).symm).IsCosetLeader (dec s) ∧
          hammingNorm (dec s) ≤ t) ∧
        IsInvertibleBusEncoder (syndromeBusEncoder dec) ∧
        (∀ xPrev, avgHammingDist (syndromeBusEncoder dec) xPrev =
          dOpt (Fintype.card ι - Module.finrank (ZMod 2) C) (Module.finrank (ZMod 2) C)) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let C' := reindex C e
  have hperf' : IsPerfectCode (C' : Set (Fin (Fintype.card ι) → ZMod 2)) t :=
    (isPerfectCode_reindex_iff C e t).mpr hperf
  have hdim : Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C := finrank_reindex C e
  have hdim_le : Module.finrank (ZMod 2) C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  obtain ⟨H', hH', hsurj'⟩ := exists_parityCheckMatrix_surjective C'
  let k := Fintype.card ι - Module.finrank (ZMod 2) C
  have hk_eq : k = Fintype.card (Fin (Fintype.card ι)) - Module.finrank (ZMod 2) C' := by
    rw [Fintype.card_fin, hdim]
  let H : Matrix (Fin k) (Fin (Fintype.card ι)) (ZMod 2) := H'.submatrix (finCongr hk_eq) id
  have hH : C'.IsParityCheckMatrix H :=
    isParityCheckMatrix_submatrix_rows_equiv hH' (finCongr hk_eq)
  have hsurj : Function.Surjective H.mulVecLin :=
    surjective_submatrix_rows_equiv_mulVecLin hsurj' (finCongr hk_eq)
  obtain ⟨dec, hdec⟩ := exists_cosetLeaderDecoder hH hsurj
  have hnorm : ∀ s, hammingNorm (dec s) ≤ t := fun s ↦
    hammingNorm_le_of_isCosetLeader_of_isPerfectCode hperf' (hdec s).2
  have hinv : IsInvertibleBusEncoder (syndromeBusEncoder dec) :=
    isInvertibleBusEncoder_syndromeBusEncoder (fun s ↦ (hdec s).1)
  have havg : ∀ xPrev, avgHammingDist (syndromeBusEncoder dec) xPrev =
      dOpt k (Module.finrank (ZMod 2) C) := by
    intro xPrev
    have h := avgHammingDist_syndromeBusEncoder_of_isPerfectCode hperf' ht hH hdec xPrev
    have hsub : Fintype.card ι - k = Module.finrank (ZMod 2) C := by omega
    rwa [hsub] at h
  exact ⟨H, dec, hH, hsurj, fun s ↦ ⟨(hdec s).1, (hdec s).2, hnorm s⟩, hinv, havg⟩

end PerfectCodeOptimality

section NonPerfectCounterexample

/-- Generator matrix of the `[8, 3, 3]` binary linear code `nonPerfectExampleCode` used to
refute the unperfected claim at `arxiv2024.tex:309`. -/
def nonPerfectExampleMatrix : Matrix (Fin 3) (Fin 8) (ZMod 2) :=
  Matrix.of fun r c ↦
    if r = 0 then (if c.1 < 3 then 1 else 0)
    else if r = 1 then (if 3 ≤ c.1 ∧ c.1 ≤ 5 then 1 else 0)
    else (if 5 ≤ c.1 then 1 else 0)

/-- Definitional expansion of `nonPerfectExampleMatrix`. -/
theorem nonPerfectExampleMatrix_def :
    nonPerfectExampleMatrix =
      Matrix.of fun r c ↦
        if r = 0 then (if c.1 < 3 then 1 else 0)
        else if r = 1 then (if 3 ≤ c.1 ∧ c.1 ≤ 5 then 1 else 0)
        else (if 5 ≤ c.1 then 1 else 0) := by rfl

/-- The `[8, 3, 3]` binary linear code generated by `nonPerfectExampleMatrix`. -/
noncomputable def nonPerfectExampleCode : LinearCode (ZMod 2) (Fin 8) :=
  nonPerfectExampleMatrix.generatedBy

/-- Definitional expansion of `nonPerfectExampleCode`. -/
theorem nonPerfectExampleCode_def :
    nonPerfectExampleCode = nonPerfectExampleMatrix.generatedBy := by rfl

/-- Membership characterization for `nonPerfectExampleCode`. -/
@[simp]
theorem mem_nonPerfectExampleCode_iff {x : Fin 8 → ZMod 2} :
    x ∈ nonPerfectExampleCode ↔ ∃ a : Fin 3 → ZMod 2, a ᵥ* nonPerfectExampleMatrix = x :=
  Matrix.mem_generatedBy_iff

/-- Linear independence of the three generator rows of `nonPerfectExampleMatrix`. -/
theorem linearIndependent_nonPerfectExampleMatrix_row :
    LinearIndependent (ZMod 2) nonPerfectExampleMatrix.row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 = 0 := by
    have := congrFun hc 0
    simpa [nonPerfectExampleMatrix_def, Fin.sum_univ_three] using this
  have h1 : c 1 = 0 := by
    have := congrFun hc 3
    simpa [nonPerfectExampleMatrix_def, Fin.sum_univ_three] using this
  have h2 : c 2 = 0 := by
    have := congrFun hc 7
    simpa [nonPerfectExampleMatrix_def, Fin.sum_univ_three] using this
  intro r
  fin_cases r <;> assumption

/-- `nonPerfectExampleCode` has dimension `3` (so `N = 8, K = 3, k = 5, b = 3`). -/
@[simp]
theorem finrank_nonPerfectExampleCode :
    Module.finrank (ZMod 2) nonPerfectExampleCode = 3 := by
  rw [nonPerfectExampleCode_def, Matrix.finrank_generatedBy,
    linearIndependent_nonPerfectExampleMatrix_row.rank_matrix, Fintype.card_fin]

private lemma vecMul_nonPerfectExampleMatrix_wt {a : Fin 3 → ZMod 2} (ha : a ≠ 0) :
    3 ≤ hammingNorm (a ᵥ* nonPerfectExampleMatrix) :=
  (by decide :
    ∀ v : Fin 3 → ZMod 2, v ≠ 0 → 3 ≤ hammingNorm (v ᵥ* nonPerfectExampleMatrix)) a ha

/-- `nonPerfectExampleCode` has minimum Hamming distance `3`, hence exact error-correction
capability `t = 1`. -/
@[simp]
theorem hammingMinDist_nonPerfectExampleCode :
    (nonPerfectExampleCode : Set (Fin 8 → ZMod 2)).hammingMinDist = 3 := by
  have hrow0 : nonPerfectExampleMatrix.row 0 ∈ nonPerfectExampleCode := by
    rw [nonPerfectExampleCode_def]; exact nonPerfectExampleMatrix.row_mem_generatedBy 0
  have hrow0_ne : nonPerfectExampleMatrix.row 0 ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp [nonPerfectExampleMatrix_def] at this
  have hwt0 : hammingNorm (nonPerfectExampleMatrix.row 0) = 3 := by
    rw [nonPerfectExampleMatrix_def]; decide
  have hle : (nonPerfectExampleCode : Set (Fin 8 → ZMod 2)).hammingMinDist ≤ 3 :=
    (Set.hammingMinDist_le_hammingNorm nonPerfectExampleCode.zero_mem hrow0 hrow0_ne).trans_eq
      hwt0
  have hne_bot : nonPerfectExampleCode.toAddSubgroup ≠ ⊥ := fun hbot ↦ hrow0_ne <| by
    have hm : nonPerfectExampleMatrix.row 0 ∈ nonPerfectExampleCode.toAddSubgroup := hrow0
    rwa [hbot, AddSubgroup.mem_bot] at hm
  have hge : 3 ≤ (nonPerfectExampleCode : Set (Fin 8 → ZMod 2)).hammingMinDist := by
    change 3 ≤ (nonPerfectExampleCode.toAddSubgroup : Set (Fin 8 → ZMod 2)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
    intro x hx hx0
    obtain ⟨a, rfl⟩ := mem_nonPerfectExampleCode_iff.mp hx
    exact vecMul_nonPerfectExampleMatrix_wt fun h ↦ hx0 (by simp [h])
  omega

/-- Exact error-correction capability of `nonPerfectExampleCode` is `t = 1`. -/
theorem errorCorrectionCapability_nonPerfectExampleCode :
    2 * 1 + 1 ≤ (nonPerfectExampleCode : Set (Fin 8 → ZMod 2)).hammingMinDist ∧
      ¬ (2 * 2 + 1 ≤ (nonPerfectExampleCode : Set (Fin 8 → ZMod 2)).hammingMinDist) := by
  rw [hammingMinDist_nonPerfectExampleCode]; omega

/-- `nonPerfectExampleCode` is not `1`-perfect (`|C| * V_2(8, 1) = 8 * 9 = 72 ≠ 256`). -/
theorem not_isPerfectCode_nonPerfectExampleCode :
    ¬ IsPerfectCode (nonPerfectExampleCode : Set (Fin 8 → ZMod 2)) 1 := by
  rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
  rintro ⟨-, heq⟩
  have hcard : Nat.card (nonPerfectExampleCode : Set (Fin 8 → ZMod 2)) = 8 := by
    change Nat.card nonPerfectExampleCode = 8
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_nonPerfectExampleCode,
      Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  rw [hcard, Fintype.card_fin, ZMod.card, hammingBallVolume_def] at heq
  norm_num [Finset.sum_range_succ] at heq

/-- Exact maximum weight parameter `dMax 5 3 = 2`. -/
theorem dMax_five_three : dMax 5 3 = 2 := by
  refine dMax_eq_iff.mpr ⟨?_, Or.inr ?_⟩ <;> · rw [hammingBallVolume_def]; decide

/-- Exact optimal average distance `dOpt 5 3 = 27 / 16`. -/
theorem dOpt_five_three : dOpt 5 3 = 27 / 16 := by
  rw [dOpt_def, dMax_five_three]; norm_num [Finset.sum_range_succ]

/-- Deep hole witness `![0, 0, 1, 1, 0, 1, 0, 1]` whose coset modulo `nonPerfectExampleCode` has
minimum Hamming weight `3 > 1 = t` and `3 > 2 = dMax 5 3`. -/
def nonPerfectExampleWitness : Fin 8 → ZMod 2 := ![0, 0, 1, 1, 0, 1, 0, 1]

/-- Definitional expansion of `nonPerfectExampleWitness`. -/
theorem nonPerfectExampleWitness_def :
    nonPerfectExampleWitness = ![0, 0, 1, 1, 0, 1, 0, 1] := by rfl

/-- Every word in the coset `nonPerfectExampleWitness + nonPerfectExampleCode` has Hamming weight
at least `3`. -/
theorem three_le_hammingNorm_add_of_mem_nonPerfectExampleCode {c : Fin 8 → ZMod 2}
    (hc : c ∈ nonPerfectExampleCode) :
    3 ≤ hammingNorm (nonPerfectExampleWitness + c) := by
  obtain ⟨a, rfl⟩ := mem_nonPerfectExampleCode_iff.mp hc
  exact (by decide : ∀ v : Fin 3 → ZMod 2,
    3 ≤ hammingNorm (nonPerfectExampleWitness + v ᵥ* nonPerfectExampleMatrix)) a

/-- Existence of a surjective `5 × 8` parity-check matrix for `nonPerfectExampleCode`. -/
theorem exists_parityCheckMatrix_nonPerfectExampleCode :
    ∃ H : Matrix (Fin 5) (Fin 8) (ZMod 2),
      nonPerfectExampleCode.IsParityCheckMatrix H ∧ Function.Surjective H.mulVecLin := by
  obtain ⟨H0, hH0, hsurj0⟩ := exists_parityCheckMatrix_surjective nonPerfectExampleCode
  have hdim : 5 = Fintype.card (Fin 8) - Module.finrank (ZMod 2) nonPerfectExampleCode := by
    rw [Fintype.card_fin, finrank_nonPerfectExampleCode]
  exact ⟨H0.submatrix (finCongr hdim) id,
    isParityCheckMatrix_submatrix_rows_equiv hH0 (finCongr hdim),
    surjective_submatrix_rows_equiv_mulVecLin hsurj0 (finCongr hdim)⟩

/-- **Case-1 Disproof of `arxiv2024.tex:309`**: for EVERY `5 × 8` parity-check matrix `H`
checking `nonPerfectExampleCode` (in particular every surjective one witnessed by
`exists_parityCheckMatrix_nonPerfectExampleCode`) and EVERY complete coset-leader syndrome decoder
`dec`, (1) `dec` emits a word of weight `≥ 3 > 1 = t`, and (2) the resulting `(5, 8)` bus encoder
is strictly suboptimal (`dOpt 5 3 < avgHammingDist` and `dOpt 5 3 < uniformAvgHammingDist`). -/
theorem nonPerfectExampleCode_syndrome_counterexample
    {H : Matrix (Fin 5) (Fin 8) (ZMod 2)}
    (hH : nonPerfectExampleCode.IsParityCheckMatrix H)
    {dec : (Fin 5 → ZMod 2) → (Fin 8 → ZMod 2)}
    (hdec : ∀ s, H *ᵥ dec s = s ∧ nonPerfectExampleCode.IsCosetLeader (dec s)) :
    (∃ s : Fin 5 → ZMod 2, 1 < hammingNorm (dec s)) ∧
      (∃ s : Fin 5 → ZMod 2, 3 ≤ hammingNorm (dec s)) ∧
      (∀ xPrev : Fin 8 → ZMod 2,
        dOpt 5 3 < avgHammingDist (syndromeBusEncoder dec) xPrev) ∧
      dOpt 5 3 < uniformAvgHammingDist (syndromeBusEncoder dec) := by
  let s₀ : Fin 5 → ZMod 2 := H *ᵥ nonPerfectExampleWitness
  have hsub : dec s₀ - nonPerfectExampleWitness ∈ nonPerfectExampleCode :=
    (hH.sub_mem_iff_mulVec_eq (dec s₀) nonPerfectExampleWitness).mpr (hdec s₀).1
  have hwt : 3 ≤ hammingNorm (dec s₀) := by
    have hadd : nonPerfectExampleWitness + (dec s₀ - nonPerfectExampleWitness) = dec s₀ := by
      abel
    rw [← hadd]
    exact three_le_hammingNorm_add_of_mem_nonPerfectExampleCode hsub
  have hinv : IsInvertibleBusEncoder (syndromeBusEncoder dec) :=
    isInvertibleBusEncoder_syndromeBusEncoder (fun s ↦ (hdec s).1)
  have havg : ∀ xPrev : Fin 8 → ZMod 2,
      dOpt 5 3 < avgHammingDist (syndromeBusEncoder dec) xPrev := by
    intro xPrev
    have hle : dOpt 5 3 ≤ avgHammingDist (syndromeBusEncoder dec) xPrev :=
      dOpt_le_avgHammingDist (k := 5) (b := 3) hinv xPrev
    have hne : avgHammingDist (syndromeBusEncoder dec) xPrev ≠ dOpt 5 3 := by
      intro heq
      have hbound := ((avgHammingDist_eq_dOpt_iff (k := 5) (b := 3) hinv xPrev).mp heq).2
        (dec s₀) ((diffCodebook_syndromeBusEncoder dec xPrev).symm ▸
          Finset.mem_image_of_mem dec (Finset.mem_univ s₀))
      rw [dMax_five_three] at hbound
      omega
    exact lt_of_le_of_ne hle hne.symm
  refine ⟨⟨s₀, by omega⟩, ⟨s₀, hwt⟩, havg, ?_⟩
  have hpos := havg 0
  have hunif : uniformAvgHammingDist (syndromeBusEncoder dec) =
      avgHammingDist (syndromeBusEncoder dec) 0 := by
    rw [uniformAvgHammingDist_syndromeBusEncoder, avgHammingDist_syndromeBusEncoder]
  rwa [hunif]

/-- Concrete existential non-vacuity witness for `nonPerfectExampleCode_syndrome_counterexample`:
there exist a surjective `5 × 8` parity-check matrix `H` and a complete coset-leader syndrome
decoder `dec` for `nonPerfectExampleCode` satisfying all counterexample conclusions. -/
theorem exists_nonPerfectExampleCode_syndrome_counterexample :
    ∃ (H : Matrix (Fin 5) (Fin 8) (ZMod 2))
      (dec : (Fin 5 → ZMod 2) → (Fin 8 → ZMod 2)),
      nonPerfectExampleCode.IsParityCheckMatrix H ∧
        Function.Surjective H.mulVecLin ∧
        (∀ s, H *ᵥ dec s = s ∧ nonPerfectExampleCode.IsCosetLeader (dec s)) ∧
        (∃ s : Fin 5 → ZMod 2, 1 < hammingNorm (dec s)) ∧
        (∃ s : Fin 5 → ZMod 2, 3 ≤ hammingNorm (dec s)) ∧
        (∀ xPrev : Fin 8 → ZMod 2,
          dOpt 5 3 < avgHammingDist (syndromeBusEncoder dec) xPrev) ∧
        dOpt 5 3 < uniformAvgHammingDist (syndromeBusEncoder dec) := by
  obtain ⟨H, hH, hsurj⟩ := exists_parityCheckMatrix_nonPerfectExampleCode
  obtain ⟨dec, hdec⟩ := exists_cosetLeaderDecoder hH hsurj
  obtain ⟨h1, h3, havg, hunif⟩ := nonPerfectExampleCode_syndrome_counterexample hH hdec
  exact ⟨H, dec, hH, hsurj, hdec, h1, h3, havg, hunif⟩

end NonPerfectCounterexample

end Papers.arxiv_2303_06409
