module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13203.LeibnizVarieties
public import Papers.arxiv_2301_13203.LevelOneLeibniz

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2301_13203.CriticalPoints
import Papers.arxiv_2301_13203.EigenvaluePositivity
import Papers.arxiv_2301_13203.NessMinimization
import Papers.arxiv_2301_13203.SemisimpleCritical

/-!
# Extrema of the Moment Norm Functional on the Variety of Leibniz Algebras

Formalization of Section 4.2 (Theorem 4.6 `\label{x}`, Remark 4.6.1 `\label{negativeDefinite}`,
and Theorem 4.7 `\label{max}`) of Zhiqi Chen, Saiyu Wang, and Hui Zhang,
*The moment map for the variety of Leibniz algebras* (`arXiv:2301.13203v3`), proved under standard
Lean axioms.

## Main declarations

- `isSemisimple_of_momentOp_negDef`, `isSemisimple_of_exists_gl_smul_momentOp_negDef`:
  a Leibniz algebra with negative-definite moment operator (or admitting such a point in its
  `GL(n, ℂ)`-orbit) is a semisimple Lie algebra.
- `momentNormSq_eq_four_div_and_isSemisimple_of_isMinOn_projLeibnizVariety`,
  `momentNormSq_isMinOn_projLeibnizVariety_iff_isSemisimple`:
  when a complex semisimple Lie algebra of dimension `n` exists, `F_n` attains its minimum on
  `projLeibnizVariety n` at a point in `GL(n) · [μ]` if and only if `μ` is a semisimple Lie
  algebra, with minimum value `4 / n`.
- `continuous_momentNormSq`, `exists_isMaxOn_momentNormSq_projLeibnizVariety`,
  `momentNormSq_le_twenty_of_isLeibnizAlg`, `momentNormSq_isMaxOn_projLeibnizVariety_iff`,
  `momentNormSq_eq_twenty_of_isMaxOn_projLeibnizVariety`:
  for `n ≥ 2`, `F_n` attains its maximum on `projLeibnizVariety n` at `[μ]` if and only if `μ` is
  isomorphic to `muSymNonLie n hn`, with maximum value `20`.

## Source correspondence

- `main.tex` (Remark 4.6.1 `\label{negativeDefinite}`, lines
  511–514; proof inside lines 473–502): `isSemisimple_of_momentOp_negDef`,
  `isSemisimple_of_exists_gl_smul_momentOp_negDef`.
- `main.tex` (Theorem 4.6 `\label{x}`, lines 464–502):
  `momentNormSq_eq_four_div_and_isSemisimple_of_isMinOn_projLeibnizVariety`,
  `momentNormSq_isMinOn_projLeibnizVariety_iff_isSemisimple`.
- `main.tex` (Theorem 4.7 `\label{max}`, lines 521–542):
  `continuous_momentNormSq`, `exists_isMaxOn_momentNormSq_projLeibnizVariety`,
  `momentNormSq_le_twenty_of_isLeibnizAlg`, `momentNormSq_isMaxOn_projLeibnizVariety_iff`,
  `momentNormSq_eq_twenty_of_isMaxOn_projLeibnizVariety`.

## Formalization Notes

None.
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2301_13203

noncomputable section

public section

/-! ### 1. Negative-Definite Moment Operator and Semisimplicity -/

section NegativeDefinite

variable {n : ℕ}

/-- Every subspace `I` of `Cn n` admits an orthonormal basis of `Cn n` whose first `finrank ℂ I`
vectors lie in `I` and whose remaining vectors lie in `Iᗮ`. -/
private theorem exists_orthonormalBasis_adapted (I : Submodule ℂ (Cn n)) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (Cn n),
      (∀ k : Fin n, k.1 < Module.finrank ℂ I → b k ∈ I) ∧
      (∀ k : Fin n, Module.finrank ℂ I ≤ k.1 → b k ∈ Iᗮ) := by
  let m := Module.finrank ℂ I
  let p := Module.finrank ℂ (Iᗮ)
  have hmp : m + p = n := by
    have hsum := Submodule.finrank_add_finrank_orthogonal I
    rwa [finrank_euclideanSpace_fin] at hsum
  let bI := stdOrthonormalBasis ℂ I
  let bOrth := stdOrthonormalBasis ℂ (Iᗮ)
  let w' : Fin (m + p) → Cn n :=
    Fin.append (fun i : Fin m ↦ (bI i : Cn n)) (fun j : Fin p ↦ (bOrth j : Cn n))
  have hw'_on : Orthonormal ℂ w' := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · simp only [w', Fin.append_left]
      change ⟪bI i₁, bI j₁⟫_ℂ = _
      rw [orthonormal_iff_ite.mp bI.orthonormal]; simp [Fin.castAdd_inj]
    · simp only [w', Fin.append_left, Fin.append_right]
      rw [ite_eq_right_iff.mpr fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
      exact (Submodule.mem_orthogonal I _).mp (bOrth j₂).2 (bI i₁) (bI i₁).2
    · simp only [w', Fin.append_left, Fin.append_right]
      rw [ite_eq_right_iff.mpr fun h ↦ by have := congrArg Fin.val h; simp at this; omega,
        ← inner_conj_symm,
        (Submodule.mem_orthogonal I _).mp (bOrth i₂).2 (bI j₁) (bI j₁).2, map_zero]
    · simp only [w', Fin.append_right]
      change ⟪bOrth i₂, bOrth j₂⟫_ℂ = _
      rw [orthonormal_iff_ite.mp bOrth.orthonormal]; simp [Fin.natAdd_inj]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range w') := le_of_eq (Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hw'_on.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin, hmp]).symm
  let b := (OrthonormalBasis.mk hw'_on hspan).reindex (finCongr hmp)
  refine ⟨b, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [b, OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk]
    have heq : (finCongr hmp).symm k = Fin.castAdd p ⟨k.1, hk⟩ := Fin.ext rfl
    rw [heq]
    dsimp only [w']
    rw [Fin.append_left]
    exact (bI ⟨k.1, hk⟩).2
  · simp only [b, OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk]
    have hlt : k.1 - m < p := by omega
    have heq : (finCongr hmp).symm k = Fin.natAdd m ⟨k.1 - m, hlt⟩ := Fin.ext (by simp; omega)
    rw [heq]
    dsimp only [w']
    rw [Fin.append_right]
    exact (bOrth ⟨k.1 - m, hlt⟩).2

/-- Real part of the diagonal matrix element `⟪momentOp μ x, x⟫_ℂ` in any orthonormal basis `b`. -/
private theorem re_inner_momentOp_self (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (μ : AlgSpace n) (x : Cn n) :
    (⟪momentOp μ x, x⟫_ℂ).re =
      2 * ∑ i : Fin n, ∑ j : Fin n, ‖⟪μ (b i) (b j), x⟫_ℂ‖ ^ 2 -
        2 * ∑ i : Fin n, ∑ j : Fin n, ‖⟪μ (b i) x, b j⟫_ℂ‖ ^ 2 -
        2 * ∑ i : Fin n, ∑ j : Fin n, ‖⟪μ x (b i), b j⟫_ℂ‖ ^ 2 := by
  have hconj (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.conj_mul']; norm_cast
  have hmulc (z : ℂ) : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
    rw [Complex.mul_conj']; norm_cast
  rw [inner_momentOp_apply b μ x x]
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.re_sum, hconj, hmulc]

/-- For any abelian ideal `I` of `μ : AlgSpace n`, summing `(⟪momentOp μ (b k), b k⟫_ℂ).re` over
an orthonormal basis of `I` yields a nonnegative real number. -/
private theorem sum_re_inner_momentOp_nonneg_of_abelian_ideal {μ : AlgSpace n}
    (I : Submodule ℂ (Cn n))
    (hI_ideal : ∀ x : Cn n, ∀ z ∈ I, μ x z ∈ I ∧ μ z x ∈ I)
    (hI_abel : ∀ z₁ ∈ I, ∀ z₂ ∈ I, μ z₁ z₂ = 0) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (S : Finset (Fin n)),
      S.card = Module.finrank ℂ I ∧
      (∀ k ∈ S, b k ∈ I) ∧
      0 ≤ ∑ k ∈ S, (⟪momentOp μ (b k), b k⟫_ℂ).re := by
  classical
  obtain ⟨b, hbI, hbO⟩ := exists_orthonormalBasis_adapted I
  let m := Module.finrank ℂ I
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.1 < m)
  let T : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ m ≤ k.1)
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro k hkS hkT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hkS hkT
    omega
  have hST_union : S ∪ T = Finset.univ := by
    ext k
    simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge k.1 m
  have hS_mem : ∀ k ∈ S, b k ∈ I := fun k hk ↦
    hbI k (Finset.mem_filter.mp hk).2
  have hT_mem : ∀ k ∈ T, b k ∈ Iᗮ := fun k hk ↦
    hbO k (Finset.mem_filter.mp hk).2
  have hS_card : S.card = m := by
    have hm_le : m ≤ n := by
      have := Submodule.finrank_le I
      rwa [finrank_euclideanSpace_fin] at this
    have hbi : S = (Finset.univ : Finset (Fin m)).map
        ⟨fun i : Fin m ↦ ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩,
         fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hk; exact ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.2
    rw [hbi, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let f : Fin n → Fin n → Fin n → ℝ := fun i j k ↦ ‖⟪μ (b i) (b j), b k⟫_ℂ‖ ^ 2
  have hf_zero_of_S_S {i j k : Fin n} (hi : i ∈ S) (hj : j ∈ S) : f i j k = 0 := by
    simp [f, hI_abel (b i) (hS_mem i hi) (b j) (hS_mem j hj)]
  have hf_zero_of_S_T {i j k : Fin n} (hi : i ∈ S) (hk : k ∈ T) : f i j k = 0 := by
    have hmem : μ (b i) (b j) ∈ I := (hI_ideal (b j) (b i) (hS_mem i hi)).2
    have horth : ⟪μ (b i) (b j), b k⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal I (b k)).mp (hT_mem k hk) (μ (b i) (b j)) hmem
    simp [f, horth]
  have hf_zero_of_T_S_T {i j k : Fin n} (hj : j ∈ S) (hk : k ∈ T) : f i j k = 0 := by
    have hmem : μ (b i) (b j) ∈ I := (hI_ideal (b i) (b j) (hS_mem j hj)).1
    have horth : ⟪μ (b i) (b j), b k⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal I (b k)).mp (hT_mem k hk) (μ (b i) (b j)) hmem
    simp [f, horth]
  have hsplit (g : Fin n → ℝ) : ∑ i : Fin n, g i = ∑ i ∈ S, g i + ∑ i ∈ T, g i := by
    rw [← Finset.sum_union hST_disj, hST_union]
  -- Evaluate the three triple sums over `k ∈ S`
  have hsum2 : ∑ k ∈ S, ∑ i : Fin n, ∑ j : Fin n, f i k j =
      ∑ k ∈ S, ∑ i ∈ T, ∑ j ∈ S, f i j k := by
    have hstep1 : ∑ k ∈ S, ∑ i : Fin n, ∑ j : Fin n, f i k j =
        ∑ k ∈ S, ∑ i ∈ T, ∑ j ∈ S, f i k j := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hsplit]
      have hS0 : ∑ i ∈ S, ∑ j : Fin n, f i k j = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ hf_zero_of_S_S hi hk
      rw [hS0, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsplit]
      have hT0 : ∑ j ∈ T, f i k j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hf_zero_of_T_S_T hk hj
      rw [hT0, add_zero]
    rw [hstep1]
    calc
      ∑ k ∈ S, ∑ i ∈ T, ∑ j ∈ S, f i k j
          = ∑ i ∈ T, ∑ k ∈ S, ∑ j ∈ S, f i k j := Finset.sum_comm
      _ = ∑ i ∈ T, ∑ j ∈ S, ∑ k ∈ S, f i k j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ j ∈ S, ∑ i ∈ T, ∑ k ∈ S, f i k j := Finset.sum_comm
  have hsum3 : ∑ k ∈ S, ∑ i : Fin n, ∑ j : Fin n, f k i j =
      ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ T, f i j k := by
    have hstep1 : ∑ k ∈ S, ∑ i : Fin n, ∑ j : Fin n, f k i j =
        ∑ k ∈ S, ∑ i ∈ T, ∑ j ∈ S, f k i j := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hsplit]
      have hS0 : ∑ i ∈ S, ∑ j : Fin n, f k i j = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ hf_zero_of_S_S hk hi
      rw [hS0, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsplit]
      have hT0 : ∑ j ∈ T, f k i j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hf_zero_of_S_T hk hj
      rw [hT0, add_zero]
    rw [hstep1]
    calc
      ∑ k ∈ S, ∑ i ∈ T, ∑ j ∈ S, f k i j
          = ∑ i ∈ T, ∑ k ∈ S, ∑ j ∈ S, f k i j := Finset.sum_comm
      _ = ∑ i ∈ T, ∑ j ∈ S, ∑ k ∈ S, f k i j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ j ∈ S, ∑ i ∈ T, ∑ k ∈ S, f k i j := Finset.sum_comm
      _ = ∑ j ∈ S, ∑ k ∈ S, ∑ i ∈ T, f k i j :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  have hsum1 : ∑ k ∈ S, ∑ i : Fin n, ∑ j : Fin n, f i j k =
      (∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ T, f i j k) +
      (∑ k ∈ S, ∑ i ∈ T, ∑ j ∈ S, f i j k) +
      (∑ k ∈ S, ∑ i ∈ T, ∑ j ∈ T, f i j k) := by
    have hinner (k : Fin n) :
        ∑ i : Fin n, ∑ j : Fin n, f i j k =
          (∑ i ∈ S, ∑ j ∈ T, f i j k) +
          (∑ i ∈ T, ∑ j ∈ S, f i j k) +
          (∑ i ∈ T, ∑ j ∈ T, f i j k) := by
      rw [hsplit]
      have h1 : ∑ i ∈ S, ∑ j : Fin n, f i j k = ∑ i ∈ S, ∑ j ∈ T, f i j k := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hsplit, Finset.sum_eq_zero (fun j hj ↦ hf_zero_of_S_S hi hj), zero_add]
      have h2 : ∑ i ∈ T, ∑ j : Fin n, f i j k =
          (∑ i ∈ T, ∑ j ∈ S, f i j k) + (∑ i ∈ T, ∑ j ∈ T, f i j k) := by
        simp_rw [hsplit, Finset.sum_add_distrib]
      rw [h1, h2, add_assoc]
    simp_rw [hinner, Finset.sum_add_distrib]
  have htotal : ∑ k ∈ S, (⟪momentOp μ (b k), b k⟫_ℂ).re =
      2 * ∑ k ∈ S, ∑ i ∈ T, ∑ j ∈ T, f i j k := by
    simp_rw [re_inner_momentOp_self b μ]
    change ∑ k ∈ S, (2 * ∑ i, ∑ j, f i j k - 2 * ∑ i, ∑ j, f i k j - 2 * ∑ i, ∑ j, f k i j) = _
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum1, hsum2, hsum3]
    ring
  refine ⟨b, S, hS_card, hS_mem, ?_⟩
  rw [htotal]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- If `momentOp μ` is negative definite on `Cn n`, then every abelian ideal of `μ` is trivial. -/
private theorem abelian_ideal_eq_bot_of_momentOp_negDef {μ : AlgSpace n}
    (hneg : ∀ x : Cn n, x ≠ 0 → (⟪momentOp μ x, x⟫_ℂ).re < 0)
    (I : Submodule ℂ (Cn n))
    (hI_ideal : ∀ x : Cn n, ∀ z ∈ I, μ x z ∈ I ∧ μ z x ∈ I)
    (hI_abel : ∀ z₁ ∈ I, ∀ z₂ ∈ I, μ z₁ z₂ = 0) :
    I = ⊥ := by
  by_contra hne
  obtain ⟨b, S, hScard, _, hnonneg⟩ :=
    sum_re_inner_momentOp_nonneg_of_abelian_ideal I hI_ideal hI_abel
  obtain ⟨v, hvI, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have _ : Nontrivial I := ⟨⟨⟨v, hvI⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
  have hfin_pos : 0 < Module.finrank ℂ I := Module.finrank_pos
  have hSne : S.Nonempty := Finset.card_pos.mp (hScard.symm ▸ hfin_pos)
  have hlt : ∑ k ∈ S, (⟪momentOp μ (b k), b k⟫_ℂ).re < 0 := by
    have hlt' : ∑ k ∈ S, (⟪momentOp μ (b k), b k⟫_ℂ).re < ∑ _k ∈ S, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hSne fun k _ ↦ hneg (b k) (b.orthonormal.ne_zero k)
    simpa using hlt'
  linarith

/-- Transporting triviality of `leibnizRadical` across the `GL(n, ℂ)`-action on `AlgSpace n`. -/
private theorem leibnizRadical_eq_bot_of_gl_smul {μ : AlgSpace n} (hleib : IsLeibnizAlg μ)
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n))
    (hss :
      let _ := BracketAlg.toLeftLeibnizRing (hleib.gl_smul g)
      let _ := BracketAlg.toLeftLeibnizAlgebra (hleib.gl_smul g)
      leibnizRadical ℂ (BracketAlg (g • μ)) = ⊥) :
    let _ := BracketAlg.toLeftLeibnizRing hleib
    let _ := BracketAlg.toLeftLeibnizAlgebra hleib
    leibnizRadical ℂ (BracketAlg μ) = ⊥ := by
  let _inst1 := BracketAlg.toLeftLeibnizRing hleib
  let _inst2 := BracketAlg.toLeftLeibnizAlgebra hleib
  let _inst3 := BracketAlg.toLeftLeibnizRing (hleib.gl_smul g)
  let _inst4 := BracketAlg.toLeftLeibnizAlgebra (hleib.gl_smul g)
  dsimp only at hss ⊢
  let φ : BracketAlg μ ≃ₗ[ℂ] BracketAlg (g • μ) :=
    (BracketAlg.linearEquiv (μ := μ)).trans
      (g.toLinearEquiv.trans (BracketAlg.linearEquiv (μ := g • μ)).symm)
  have hφ_apply (x : BracketAlg μ) : (φ x).val = g.toLinearEquiv x.val := by
    simp [φ, BracketAlg.linearEquiv_apply, BracketAlg.linearEquiv_symm_apply]
  have hφ_bracket (x y : BracketAlg μ) : φ ⁅x, y⁆ = ⁅φ x, φ y⁆ := by
    apply BracketAlg.ext
    rw [hφ_apply, BracketAlg.bracket_val, BracketAlg.bracket_val, gl_smul_algSpace_apply,
      hφ_apply, hφ_apply, gl_inv_apply_apply, gl_inv_apply_apply]
  let R := leibnizRadical ℂ (BracketAlg μ)
  let R' : Submodule ℂ (BracketAlg (g • μ)) := R.map φ.toLinearMap
  have hR'_id : IsLeibnizIdeal ℂ R' := by
    rw [isLeibnizIdeal_iff]
    intro x y hy
    rcases Submodule.mem_map.mp hy with ⟨z, hz, rfl⟩
    have hx : x = φ (φ.symm x) := (φ.apply_symm_apply x).symm
    simp only [LinearEquiv.coe_coe]
    rw [hx, ← hφ_bracket, ← hφ_bracket]
    exact ⟨Submodule.mem_map_of_mem (isLeibnizIdeal_leibnizRadical.lie_mem_right (φ.symm x) hz),
      Submodule.mem_map_of_mem (isLeibnizIdeal_leibnizRadical.lie_mem_left hz (φ.symm x))⟩
  have hR'_ds : ∀ k : ℕ,
      idealDerivedSeries ℂ R' k ≤ (idealDerivedSeries ℂ R k).map φ.toLinearMap := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [idealDerivedSeries_succ, idealDerivedSeries_succ, leibnizProduct_le_iff]
      intro a ha b hb
      rcases Submodule.mem_map.mp (ih ha) with ⟨a₀, ha₀, rfl⟩
      rcases Submodule.mem_map.mp (ih hb) with ⟨b₀, hb₀, rfl⟩
      simp only [LinearEquiv.coe_coe]
      rw [← hφ_bracket]
      exact Submodule.mem_map_of_mem (lie_mem_leibnizProduct ha₀ hb₀)
  have hR'_solv : IsSolvableIdeal ℂ R' := by
    obtain ⟨r, hr⟩ := isSolvableIdeal_leibnizRadical (K := ℂ) (L := BracketAlg μ)
    refine ⟨r, le_bot_iff.mp ?_⟩
    calc
      idealDerivedSeries ℂ R' r ≤ (idealDerivedSeries ℂ R r).map φ.toLinearMap := hR'_ds r
      _ = ⊥ := by rw [hr, Submodule.map_bot]
  have hR'_bot : R' = ⊥ := le_bot_iff.mp ((le_leibnizRadical hR'_id hR'_solv).trans_eq hss)
  rw [eq_bot_iff]
  intro x hx
  have hx' : φ x ∈ R' := Submodule.mem_map_of_mem hx
  rw [hR'_bot, Submodule.mem_bot] at hx'
  rw [Submodule.mem_bot]
  exact φ.injective (hx'.trans (map_zero φ).symm)

/-- A complex left Leibniz algebra `μ : AlgSpace n` with negative-definite moment operator
`momentOp μ` is a semisimple Lie algebra (`IsLieAlg μ` and trivial `leibnizRadical`). -/
theorem isSemisimple_of_momentOp_negDef {μ : AlgSpace n} (hleib : IsLeibnizAlg μ)
    (hneg : ∀ x : Cn n, x ≠ 0 → (⟪momentOp μ x, x⟫_ℂ).re < 0) :
    IsLieAlg μ ∧
      (let _ := BracketAlg.toLeftLeibnizRing hleib
       let _ := BracketAlg.toLeftLeibnizAlgebra hleib
       leibnizRadical ℂ (BracketAlg μ) = ⊥) := by
  let _instR := BracketAlg.toLeftLeibnizRing hleib
  let _instA := BracketAlg.toLeftLeibnizAlgebra hleib
  let s : Submodule ℂ (BracketAlg μ) := leibnizRadical ℂ (BracketAlg μ)
  let nlam : Submodule ℂ (BracketAlg μ) := leibnizProduct ℂ s s
  have hs_id : IsLeibnizIdeal ℂ s := isLeibnizIdeal_leibnizRadical
  have hnlam_id : IsLeibnizIdeal ℂ nlam := isLeibnizIdeal_leibnizProduct_self hs_id
  have hnlam_nil : IsNilpotentIdeal ℂ nlam := by
    rw [isNilpotentIdeal_iff_le_leibnizNilradical ℂ (BracketAlg μ) hnlam_id]
    exact (leibnizProduct_mono le_rfl le_top).trans
      (leibnizProduct_leibnizRadical_top_le_leibnizNilradical (K := ℂ) (L := BracketAlg μ))
  -- Define the center `zlam` of `nlam`
  let zlam : Submodule ℂ (BracketAlg μ) :=
    { carrier := { z : BracketAlg μ | z ∈ nlam ∧ ∀ w ∈ nlam, ⁅z, w⁆ = 0 ∧ ⁅w, z⁆ = 0 }
      zero_mem' := ⟨nlam.zero_mem, fun w _ ↦
        ⟨LeftLeibnizRing.zero_lie w, LeftLeibnizRing.lie_zero w⟩⟩
      add_mem' := fun {a b} ha hb ↦ ⟨nlam.add_mem ha.1 hb.1, fun w hw ↦
        ⟨by rw [LeftLeibnizRing.add_lie, (ha.2 w hw).1, (hb.2 w hw).1, add_zero],
         by rw [LeftLeibnizRing.lie_add, (ha.2 w hw).2, (hb.2 w hw).2, add_zero]⟩⟩
      smul_mem' := fun c {a} ha ↦ ⟨nlam.smul_mem c ha.1, fun w hw ↦
        ⟨by rw [LeftLeibnizAlgebra.smul_lie, (ha.2 w hw).1, smul_zero],
         by rw [LeftLeibnizAlgebra.lie_smul, (ha.2 w hw).2, smul_zero]⟩⟩ }
  have hzlam_id : IsLeibnizIdeal ℂ zlam := by
    rw [isLeibnizIdeal_iff]
    intro x z hz
    refine ⟨⟨hnlam_id.lie_mem_right x hz.1, fun w hw ↦ ?_⟩,
      ⟨hnlam_id.lie_mem_left hz.1 x, fun w hw ↦ ?_⟩⟩
    · have hxw : ⁅x, w⁆ ∈ nlam := hnlam_id.lie_mem_right x hw
      have hwx : ⁅w, x⁆ ∈ nlam := hnlam_id.lie_mem_left hw x
      refine ⟨?_, ?_⟩
      · have h1 := LeftLeibnizRing.leibniz_lie x z w
        rw [(hz.2 w hw).1, LeftLeibnizRing.lie_zero, (hz.2 ⁅x, w⁆ hxw).1, add_zero] at h1
        exact h1.symm
      · rw [LeftLeibnizRing.leibniz_lie w x z, (hz.2 ⁅w, x⁆ hwx).2, (hz.2 w hw).2,
          LeftLeibnizRing.lie_zero, add_zero]
    · have hxw : ⁅x, w⁆ ∈ nlam := hnlam_id.lie_mem_right x hw
      have hwx : ⁅w, x⁆ ∈ nlam := hnlam_id.lie_mem_left hw x
      refine ⟨?_, ?_⟩
      · have h1 := LeftLeibnizRing.leibniz_lie z x w
        rw [(hz.2 ⁅x, w⁆ hxw).1, (hz.2 w hw).1, LeftLeibnizRing.lie_zero, add_zero] at h1
        exact h1.symm
      · rw [LeftLeibnizRing.leibniz_lie w z x, (hz.2 w hw).2, LeftLeibnizRing.zero_lie,
          (hz.2 ⁅w, x⁆ hwx).1, zero_add]
  -- Pull back any abelian Leibniz ideal to `Cn n` via `BracketAlg.linearEquiv`
  have hab_bot (J : Submodule ℂ (BracketAlg μ)) (hJ_id : IsLeibnizIdeal ℂ J)
      (hJ_ab : ∀ a ∈ J, ∀ b ∈ J, ⁅a, b⁆ = 0) : J = ⊥ := by
    let Jc : Submodule ℂ (Cn n) := J.map (BracketAlg.linearEquiv (μ := μ)).toLinearMap
    have hJc_bot : Jc = ⊥ := abelian_ideal_eq_bot_of_momentOp_negDef hneg Jc
      (fun x z hz ↦ by
        rcases Submodule.mem_map.mp hz with ⟨z₀, hz₀, rfl⟩
        exact ⟨Submodule.mem_map.mpr ⟨⁅(⟨x⟩ : BracketAlg μ), z₀⁆, hJ_id.lie_mem_right ⟨x⟩ hz₀,
            by simp [BracketAlg.linearEquiv_apply, BracketAlg.bracket_val]⟩,
          Submodule.mem_map.mpr ⟨⁅z₀, (⟨x⟩ : BracketAlg μ)⁆, hJ_id.lie_mem_left hz₀ ⟨x⟩,
            by simp [BracketAlg.linearEquiv_apply, BracketAlg.bracket_val]⟩⟩)
      (fun z₁ hz₁ z₂ hz₂ ↦ by
        rcases Submodule.mem_map.mp hz₁ with ⟨a, ha, rfl⟩
        rcases Submodule.mem_map.mp hz₂ with ⟨b, hb, rfl⟩
        simpa [BracketAlg.linearEquiv_apply, BracketAlg.bracket_val] using
          congrArg BracketAlg.val (hJ_ab a ha b hb))
    rw [eq_bot_iff]
    intro x hx
    have hx' : BracketAlg.linearEquiv x ∈ Jc := Submodule.mem_map_of_mem hx
    rw [hJc_bot, Submodule.mem_bot] at hx'
    rw [Submodule.mem_bot]
    exact BracketAlg.linearEquiv.injective (hx'.trans (map_zero _).symm)
  -- Step 1: `zlam = ⊥`, hence `nlam = ⊥`
  have hzlam_bot : zlam = ⊥ := hab_bot zlam hzlam_id fun a ha b hb ↦ (ha.2 b hb.1).1
  have hnlam_bot : nlam = ⊥ := by
    by_contra hne
    obtain ⟨z, hz_mem, hz_ne, hz_ann⟩ :=
      exists_mem_ideal_ne_zero_annihilate hnlam_id hnlam_nil hne
    have hz_in : z ∈ zlam := ⟨hz_mem, hz_ann⟩
    rw [hzlam_bot, Submodule.mem_bot] at hz_in
    exact hz_ne hz_in
  -- Step 2: `s` is now an abelian ideal, hence `s = ⊥`
  have hs_ab : ∀ a ∈ s, ∀ b ∈ s, ⁅a, b⁆ = 0 := fun a ha b hb ↦ by
    have hmem : ⁅a, b⁆ ∈ nlam := lie_mem_leibnizProduct ha hb
    rwa [hnlam_bot, Submodule.mem_bot] at hmem
  have hs_bot : s = ⊥ := hab_bot s hs_id hs_ab
  -- Step 3: `leibnizKernel ≤ leibnizRadical = ⊥` forces `IsLieAlg μ`
  have hlie : IsLieAlg μ := by
    rw [isLieAlg_def]
    refine ⟨fun x ↦ ?_, hleib⟩
    have hmem :
        ⁅(⟨x⟩ : BracketAlg μ), ⟨x⟩⁆ ∈ LeftLeibnizAlgebra.leibnizKernel ℂ (BracketAlg μ) := by
      rw [LeftLeibnizAlgebra.leibnizKernel_def]
      exact Submodule.subset_span ⟨⟨x⟩, rfl⟩
    have hbot : ⁅(⟨x⟩ : BracketAlg μ), ⟨x⟩⁆ ∈ (⊥ : Submodule ℂ (BracketAlg μ)) :=
      hs_bot ▸ leibnizKernel_le_leibnizRadical hmem
    exact congrArg BracketAlg.val ((Submodule.mem_bot ℂ).mp hbot)
  exact ⟨hlie, hs_bot⟩

/-- If a complex left Leibniz algebra `μ : AlgSpace n` admits a point `g • μ` in its
`GL(n, ℂ)`-orbit whose moment operator is negative definite, then `μ` is a semisimple Lie
algebra. -/
theorem isSemisimple_of_exists_gl_smul_momentOp_negDef {μ : AlgSpace n} (hleib : IsLeibnizAlg μ)
    (hneg : ∃ g : LinearMap.GeneralLinearGroup ℂ (Cn n),
      ∀ x : Cn n, x ≠ 0 → (⟪momentOp (g • μ) x, x⟫_ℂ).re < 0) :
    IsLieAlg μ ∧
      (let _ := BracketAlg.toLeftLeibnizRing hleib
       let _ := BracketAlg.toLeftLeibnizAlgebra hleib
       leibnizRadical ℂ (BracketAlg μ) = ⊥) := by
  obtain ⟨g, hg⟩ := hneg
  obtain ⟨hlie_g, hss_g⟩ := isSemisimple_of_momentOp_negDef (hleib.gl_smul g) hg
  exact ⟨(isLieAlg_gl_smul_iff g μ).mp hlie_g, leibnizRadical_eq_bot_of_gl_smul hleib g hss_g⟩

end NegativeDefinite

/-! ### 2. Minima of `F_n` on `L_n` -/

section Minima

variable {n : ℕ}

/-- If there exists a nonzero complex semisimple Lie algebra of dimension `n` and `F_n` attains its
minimum on `projLeibnizVariety n` at `[g • μ]` for a nonzero Leibniz algebra `μ`, then
`F_n([g • μ]) = 4 / n` and `μ` is a semisimple Lie algebra. -/
theorem momentNormSq_eq_four_div_and_isSemisimple_of_isMinOn_projLeibnizVariety
    (hex : ∃ (ν : AlgSpace n) (_ : ν ≠ 0) (hν : IsLieAlg ν),
      let _ := BracketAlg.toLeftLeibnizRing hν.isLeibnizAlg
      let _ := BracketAlg.toLeftLeibnizAlgebra hν.isLeibnizAlg
      leibnizRadical ℂ (BracketAlg ν) = ⊥)
    {μ : AlgSpace n} (hμ : μ ≠ 0) (hleib : IsLeibnizAlg μ)
    {g : LinearMap.GeneralLinearGroup ℂ (Cn n)}
    (hmin : IsMinOn (momentNormSq n) (projLeibnizVariety n)
      (Projectivization.mk ℂ (g • μ) ((smul_ne_zero_iff_ne g).mpr hμ))) :
    momentNormSq n (Projectivization.mk ℂ (g • μ) ((smul_ne_zero_iff_ne g).mpr hμ)) =
        4 / (n : ℝ) ∧
      IsLieAlg μ ∧
      (let _ := BracketAlg.toLeftLeibnizRing hleib
       let _ := BracketAlg.toLeftLeibnizAlgebra hleib
       leibnizRadical ℂ (BracketAlg μ) = ⊥) := by
  obtain ⟨ν, hν0, hν_lie, hν_ss⟩ := hex
  have hn : 0 < n := pos_of_algSpace_ne_zero hν0
  obtain ⟨g₀, hg₀, _, hval₀⟩ :=
    exists_gl_smul_momentNormSq_eq_four_div_of_isSemisimple hn hν_lie hν_ss
  have hg₀_mem : Projectivization.mk ℂ (g₀ • ν) hg₀ ∈ projLeibnizVariety n :=
    (mk_mem_projLeibnizVariety_iff hg₀).mpr (hν_lie.isLeibnizAlg.gl_smul g₀)
  have hgμ : g • μ ≠ 0 := (smul_ne_zero_iff_ne g).mpr hμ
  have hle : momentNormSq n (Projectivization.mk ℂ (g • μ) hgμ) ≤ 4 / (n : ℝ) :=
    hval₀ ▸ hmin hg₀_mem
  have hge : 4 / (n : ℝ) ≤ momentNormSq n (Projectivization.mk ℂ (g • μ) hgμ) :=
    four_div_le_momentNormSq _
  have hval : momentNormSq n (Projectivization.mk ℂ (g • μ) hgμ) = 4 / (n : ℝ) :=
    le_antisymm hle hge
  have htype0 : HasCriticalType (g • μ) 1 (fun _ ↦ 0) (fun _ ↦ n) :=
    (hasCriticalType_zero_iff_momentNormSq_eq_four_div hgμ).mpr hval
  have hmom : momentOp (g • μ) = (critScalar (g • μ) : ℂ) • (1 : Module.End ℂ (Cn n)) :=
    (hasCriticalType_zero_iff_momentOp_eq hgμ).mp htype0
  have hneg : ∀ x : Cn n, x ≠ 0 → (⟪momentOp (g • μ) x, x⟫_ℂ).re < 0 := by
    intro x hx
    rw [hmom, LinearMap.smul_apply, one_apply_eq_self, inner_smul_left]
    simp only [Complex.conj_ofReal, Complex.re_ofReal_mul]
    change critScalar (g • μ) * RCLike.re ⟪x, x⟫_ℂ < 0
    rw [inner_self_eq_norm_sq]
    exact mul_neg_of_neg_of_pos (critScalar_neg hgμ) (sq_pos_of_pos (norm_pos_iff.mpr hx))
  obtain ⟨hlie, hss⟩ := isSemisimple_of_exists_gl_smul_momentOp_negDef hleib ⟨g, hneg⟩
  exact ⟨hval, hlie, hss⟩

/-- Assuming there exists a complex semisimple Lie algebra of dimension `n`, the functional
`momentNormSq n` attains its minimum on `projLeibnizVariety n` at a point in the `GL(n, ℂ)`-orbit
of `[μ]` if and only if `μ` is a semisimple Lie algebra. -/
theorem momentNormSq_isMinOn_projLeibnizVariety_iff_isSemisimple
    (hex : ∃ (ν : AlgSpace n) (_ : ν ≠ 0) (hν : IsLieAlg ν),
      let _ := BracketAlg.toLeftLeibnizRing hν.isLeibnizAlg
      let _ := BracketAlg.toLeftLeibnizAlgebra hν.isLeibnizAlg
      leibnizRadical ℂ (BracketAlg ν) = ⊥)
    {μ : AlgSpace n} (hμ : μ ≠ 0) (hleib : IsLeibnizAlg μ) :
    (∃ g : LinearMap.GeneralLinearGroup ℂ (Cn n),
        IsMinOn (momentNormSq n) (projLeibnizVariety n)
          (Projectivization.mk ℂ (g • μ) ((smul_ne_zero_iff_ne g).mpr hμ))) ↔
      IsLieAlg μ ∧
        (let _ := BracketAlg.toLeftLeibnizRing hleib
         let _ := BracketAlg.toLeftLeibnizAlgebra hleib
         leibnizRadical ℂ (BracketAlg μ) = ⊥) := by
  constructor
  · rintro ⟨g, hmin⟩
    exact (momentNormSq_eq_four_div_and_isSemisimple_of_isMinOn_projLeibnizVariety
      hex hμ hleib hmin).2
  · rintro ⟨hlie, hss⟩
    have hn : 0 < n := pos_of_algSpace_ne_zero hμ
    obtain ⟨g, hg, _, hval⟩ :=
      exists_gl_smul_momentNormSq_eq_four_div_of_isSemisimple hn hlie hss
    refine ⟨g, fun p _ ↦ ?_⟩
    rw [hval]
    exact four_div_le_momentNormSq p

end Minima

/-! ### 3. Continuity and Maxima of `F_n` on `L_n` -/

section Maxima

variable {n : ℕ}

/-- Coordinate evaluation `μ ↦ ⟪μ x y, z⟫_ℂ` is continuous on `AlgSpace n`. -/
private theorem continuous_inner_algSpace_apply (x y z : Cn n) :
    Continuous (fun μ : AlgSpace n ↦ ⟪μ x y, z⟫_ℂ) := by
  let L : AlgSpace n →ₗ[ℂ] ℂ :=
    { toFun := fun μ ↦ ⟪z, μ x y⟫_ℂ
      map_add' := fun μ ν ↦ by simp [AlgSpace.add_apply, inner_add_right]
      map_smul' := fun c μ ↦ by simp [AlgSpace.smul_complex_apply, inner_smul_right] }
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have heq : (fun μ : AlgSpace n ↦ ⟪μ x y, z⟫_ℂ) = fun μ ↦ starRingEnd ℂ (L μ) := by
    funext μ
    exact (inner_conj_symm (μ x y) z).symm
  rw [heq]
  exact Complex.continuous_conj.comp hL

/-- Finite sums of continuous functions into a topological additive monoid are continuous. -/
private theorem continuous_finset_sum' {ι X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

/-- Matrix elements `μ ↦ ⟪momentOp μ x, y⟫_ℂ` are continuous on `AlgSpace n`. -/
private theorem continuous_inner_momentOp_apply (x y : Cn n) :
    Continuous (fun μ : AlgSpace n ↦ ⟪momentOp μ x, y⟫_ℂ) := by
  have heq : (fun μ : AlgSpace n ↦ ⟪momentOp μ x, y⟫_ℂ) = fun μ ↦
      2 * ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ ⟪μ (stdBasis n i) (stdBasis n j), x⟫_ℂ *
            ⟪μ (stdBasis n i) (stdBasis n j), y⟫_ℂ -
        2 * ∑ i : Fin n, ∑ j : Fin n,
          ⟪μ (stdBasis n i) x, stdBasis n j⟫_ℂ *
            starRingEnd ℂ ⟪μ (stdBasis n i) y, stdBasis n j⟫_ℂ -
        2 * ∑ i : Fin n, ∑ j : Fin n,
          ⟪μ x (stdBasis n i), stdBasis n j⟫_ℂ *
            starRingEnd ℂ ⟪μ y (stdBasis n i), stdBasis n j⟫_ℂ := by
    funext μ
    exact inner_momentOp_apply (stdBasis n) μ x y
  rw [heq]
  refine ((continuous_const.mul (continuous_finset_sum' _ fun i _ ↦
    continuous_finset_sum' _ fun j _ ↦
      (Complex.continuous_conj.comp (continuous_inner_algSpace_apply _ _ _)).mul
        (continuous_inner_algSpace_apply _ _ _))).sub
    (continuous_const.mul (continuous_finset_sum' _ fun i _ ↦
      continuous_finset_sum' _ fun j _ ↦
        (continuous_inner_algSpace_apply _ _ _).mul
          (Complex.continuous_conj.comp (continuous_inner_algSpace_apply _ _ _))))).sub
    (continuous_const.mul (continuous_finset_sum' _ fun i _ ↦
      continuous_finset_sum' _ fun j _ ↦
        (continuous_inner_algSpace_apply _ _ _).mul
          (Complex.continuous_conj.comp (continuous_inner_algSpace_apply _ _ _))))

/-- The squared Hilbert-Schmidt norm `μ ↦ ‖momentOpHerm μ‖ ^ 2` is continuous on `AlgSpace n`. -/
private theorem continuous_norm_sq_momentOpHerm (n : ℕ) :
    Continuous (fun μ : AlgSpace n ↦ ‖momentOpHerm μ‖ ^ 2) := by
  have heq : (fun μ : AlgSpace n ↦ ‖momentOpHerm μ‖ ^ 2) = fun μ ↦
      ∑ a : Fin n, ∑ c : Fin n, ‖⟪momentOp μ (stdBasis n a), stdBasis n c⟫_ℂ‖ ^ 2 := by
    funext μ
    rw [← real_inner_self_eq_norm_sq, hermitianEnd_inner_eq_endInner_re, momentOpHerm_val,
      endInner_eq_sum_orthonormalBasis (stdBasis n), Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change RCLike.re ⟪momentOp μ (stdBasis n a), momentOp μ (stdBasis n a)⟫_ℂ = _
    rw [inner_self_eq_norm_sq, ← (stdBasis n).sum_sq_norm_inner_right (momentOp μ (stdBasis n a))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [norm_inner_symm]
  rw [heq]
  exact continuous_finset_sum' _ fun a _ ↦ continuous_finset_sum' _ fun c _ ↦
    ((continuous_inner_momentOp_apply (stdBasis n a) (stdBasis n c)).norm).pow 2

/-- The squared moment norm functional `momentNormSq n : ℙ ℂ (AlgSpace n) → ℝ` is continuous. -/
theorem continuous_momentNormSq (n : ℕ) : Continuous (momentNormSq n) := by
  rw [Projectivization.isQuotientMap_mk'.continuous_iff]
  have heq : (momentNormSq n ∘ Projectivization.mk' ℂ) =
      fun x : { μ : AlgSpace n // μ ≠ 0 } ↦ ‖momentOpHerm x.1‖ ^ 2 / ‖x.1‖ ^ 4 := by
    funext ⟨μ, hμ⟩
    change momentNormSq n (Projectivization.mk ℂ μ hμ) = _
    rw [← rawMomentNormSq_eq_momentNormSq hμ, rawMomentNormSq_def]
  rw [heq]
  exact ((continuous_norm_sq_momentOpHerm n).comp continuous_subtype_val).div
    ((continuous_subtype_val.norm).pow 4)
    (fun ⟨_, hμ⟩ ↦ pow_ne_zero 4 (norm_ne_zero_iff.mpr hμ))

/-- For `n ≥ 2`, `momentNormSq n` attains its maximum on the compact projective variety
`projLeibnizVariety n`. -/
theorem exists_isMaxOn_momentNormSq_projLeibnizVariety {n : ℕ} (hn : 2 ≤ n) :
    ∃ p ∈ projLeibnizVariety n, IsMaxOn (momentNormSq n) (projLeibnizVariety n) p := by
  have hne : (projLeibnizVariety n).Nonempty :=
    ⟨Projectivization.mk ℂ (muSymNonLie n hn) (muSymNonLie_ne_zero n hn),
      (mk_mem_projLeibnizVariety_iff _).mpr (isLeibnizAlg_muSymNonLie n hn)⟩
  exact (isCompact_projLeibnizVariety n).exists_isMaxOn hne
    (continuous_momentNormSq n).continuousOn

/-- Any point `[μ] ∈ projLeibnizVariety n` (`n ≥ 2`) maximizing `momentNormSq n` on
`projLeibnizVariety n` is isomorphic to `muSymNonLie n hn` and satisfies `F_n([μ]) = 20`. -/
private theorem areIsomorphic_muSymNonLie_and_eq_twenty_of_isMaxOn {n : ℕ} (hn : 2 ≤ n)
    {μ : AlgSpace n} (hμ : μ ≠ 0) (hleib : IsLeibnizAlg μ)
    (hmax : IsMaxOn (momentNormSq n) (projLeibnizVariety n) (Projectivization.mk ℂ μ hμ)) :
    AreIsomorphic μ (muSymNonLie n hn) ∧
      momentNormSq n (Projectivization.mk ℂ μ hμ) = 20 := by
  have hmax_gl (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) :
      momentNormSq n (Projectivization.mk ℂ (g • μ) ((smul_ne_zero_iff_ne g).mpr hμ)) ≤
        momentNormSq n (Projectivization.mk ℂ μ hμ) :=
    hmax ((mk_mem_projLeibnizVariety_iff _).mpr (hleib.gl_smul g))
  have hcrit_orbit : IsCriticalPointOnOrbit (Projectivization.mk ℂ μ hμ) := by
    rw [isCriticalPointOnOrbit_mk_iff hμ]
    intro A
    have hloc : IsLocalMax (fun t : ℝ ↦ rawMomentNormSq (expGL (t • A) • μ)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        dsimp only
        rw [zero_smul, expGL_zero, one_smul, rawMomentNormSq_eq_momentNormSq hμ,
          rawMomentNormSq_eq_momentNormSq ((smul_ne_zero_iff_ne _).mpr hμ)]
        exact hmax_gl (expGL (t • A))
    exact hloc.deriv_eq_zero
  have hcrit : IsCriticalPoint (Projectivization.mk ℂ μ hμ) :=
    (isCriticalPoint_iff_isCriticalPointOnOrbit _).mpr hcrit_orbit
  have horb := gl_orbit_eq_unitary_orbit_of_max hμ hcrit hmax_gl
  have h1 : HasLevelOne μ := hasLevelOne_of_gl_orbit_eq_unitary_orbit hμ horb
  have hval_of_iso {ν : AlgSpace n} (hν : ν ≠ 0) (hiso : AreIsomorphic μ ν) :
      momentNormSq n (Projectivization.mk ℂ μ hμ) =
        momentNormSq n (Projectivization.mk ℂ ν hν) := by
    obtain ⟨g, rfl⟩ := areIsomorphic_iff_exists_gl_smul.mp hiso
    obtain ⟨u, hu, c, hgu⟩ := horb g
    rw [← rawMomentNormSq_eq_momentNormSq hμ, ← rawMomentNormSq_eq_momentNormSq hν, hgu,
      rawMomentNormSq_smul c.ne_zero, rawMomentNormSq_gl_smul_of_mem_unitarySubgroup hu]
  have hge20 : 20 ≤ momentNormSq n (Projectivization.mk ℂ μ hμ) := by
    rw [← momentNormSq_muSymNonLie n hn]
    exact hmax ((mk_mem_projLeibnizVariety_iff _).mpr (isLeibnizAlg_muSymNonLie n hn))
  rcases levelOne_leibniz_classification hn hleib h1 with hhy | ⟨h3, hhe⟩ | hsy
  · have h4 : momentNormSq n (Projectivization.mk ℂ μ hμ) = 4 := by
      rw [hval_of_iso (muHyperbolic_ne_zero n hn) hhy, momentNormSq_muHyperbolic n hn]
    linarith
  · have h12 : momentNormSq n (Projectivization.mk ℂ μ hμ) = 12 := by
      rw [hval_of_iso (muHeisenberg_ne_zero n h3) hhe, momentNormSq_muHeisenberg n h3]
    linarith
  · exact ⟨hsy, momentNormSq_eq_twenty_of_areIsomorphic_muSymNonLie hn hμ hsy⟩

/-- For `n ≥ 2`, every point in the projective variety `projLeibnizVariety n` satisfies
`momentNormSq n p ≤ 20`. -/
theorem momentNormSq_le_twenty_of_isLeibnizAlg {n : ℕ} (hn : 2 ≤ n)
    {p : ℙ ℂ (AlgSpace n)} (hp : p ∈ projLeibnizVariety n) :
    momentNormSq n p ≤ 20 := by
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := exists_isMaxOn_momentNormSq_projLeibnizVariety hn
  have hval : momentNormSq n p₀ = 20 := by
    induction p₀ using Projectivization.ind with
    | _ μ hμ =>
      exact (areIsomorphic_muSymNonLie_and_eq_twenty_of_isMaxOn hn hμ
        ((mk_mem_projLeibnizVariety_iff hμ).mp hp₀_mem) hp₀_max).2
  exact hval ▸ hp₀_max hp

/-- For `n ≥ 2`, a nonzero left Leibniz algebra `μ : AlgSpace n` maximizes `momentNormSq n` on
`projLeibnizVariety n` if and only if `μ` is isomorphic to `muSymNonLie n hn`. -/
theorem momentNormSq_isMaxOn_projLeibnizVariety_iff {n : ℕ} (hn : 2 ≤ n)
    {μ : AlgSpace n} (hμ : μ ≠ 0) (hleib : IsLeibnizAlg μ) :
    IsMaxOn (momentNormSq n) (projLeibnizVariety n) (Projectivization.mk ℂ μ hμ) ↔
      AreIsomorphic μ (muSymNonLie n hn) := by
  constructor
  · intro hmax
    exact (areIsomorphic_muSymNonLie_and_eq_twenty_of_isMaxOn hn hμ hleib hmax).1
  · intro hiso p hp
    rw [momentNormSq_eq_twenty_of_areIsomorphic_muSymNonLie hn hμ hiso]
    exact momentNormSq_le_twenty_of_isLeibnizAlg hn hp

/-- If a nonzero left Leibniz algebra `μ : AlgSpace n` (`n ≥ 2`) maximizes `momentNormSq n` on
`projLeibnizVariety n`, then `momentNormSq n [μ] = 20`. -/
theorem momentNormSq_eq_twenty_of_isMaxOn_projLeibnizVariety {n : ℕ} (hn : 2 ≤ n)
    {μ : AlgSpace n} (hμ : μ ≠ 0) (hleib : IsLeibnizAlg μ)
    (hmax : IsMaxOn (momentNormSq n) (projLeibnizVariety n) (Projectivization.mk ℂ μ hμ)) :
    momentNormSq n (Projectivization.mk ℂ μ hμ) = 20 :=
  (areIsomorphic_muSymNonLie_and_eq_twenty_of_isMaxOn hn hμ hleib hmax).2

end Maxima

end

end

end Papers.arxiv_2301_13203
