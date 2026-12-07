module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimasa Matsuno, "Multiphase solutions
   and their reductions for a nonlocal nonlinear Schr\"odinger equation with focusing
   nonlinearity", arXiv:2302.05108 (v2), https://arxiv.org/abs/2302.05108v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05108.SolitonBilinear
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Dubrovin Representation and Eigenvalue Problem for the Rational `N`-Soliton

Formalizes Sections 4.4 and 4.5 of Matsuno (`arXiv:2302.05108v2`):
- **Proposition 4.3 (`(4.22)`–`(4.24)`)**: auxiliary variables `solitonAuxPhi`,
  Dubrovin-type polynomial roots `IsSolitonDubrovinRoots`, squared-modulus formula `(4.22)`,
  nonlinear algebraic system `(4.23)` (with cleared-denominator form), and Dubrovin PDEs `(4.24)`.
- **Proposition 4.4 (`(4.25)`–`(4.28)`)**: exact eigenfunctions `nSolitonEigenPhi` and
  `nSolitonEigenPsiPlus` solving `(4.25a)`–`(4.25b)`, and the eigenvalue PDEs `(4.26)`–`(4.28)`
  with eigenvalues `\lambda_j = -v_j / 2` (Remark 4.5 and unconditional Hilbert bridges are in
  `ReductionHilbertBridge.lean`).
-/

namespace Papers.arxiv_2302_05108

open Matrix Finset Complex Polynomial Filter Topology

public section

noncomputable section

/-! ### Section 4.4: Dubrovin representation for the `N`-soliton (Proposition 4.3) -/

/-- Auxiliary Dubrovin variables `\tilde\Phi_j(x, t) = -{\rm i}\sum_{l=1}^N \tilde F_{lj}/\tilde f`
solving `{\rm i}\sum_{k=1}^N \tilde f_{jk}\tilde\Phi_k = 1`. -/
def solitonAuxPhi {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ) (j : Fin N) : ℂ :=
  -Complex.I * (∑ l : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j l) /
    solitonTauF S (x : ℂ) (t : ℂ)

theorem solitonAuxPhi_def {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ) (j : Fin N) :
    solitonAuxPhi S x t j =
      -Complex.I * (∑ l : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j l) /
        solitonTauF S (x : ℂ) (t : ℂ) := by
  unfold solitonAuxPhi; rfl

@[simp]
theorem solitonAuxPhi_apply {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ) (j : Fin N) :
    solitonAuxPhi S x t j =
      -Complex.I * (∑ l : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j l) /
        solitonTauF S (x : ℂ) (t : ℂ) := by
  unfold solitonAuxPhi; rfl

/-- Linear algebraic system `{\rm i}\sum_{k=1}^N \tilde f_{jk}\tilde\Phi_k = 1` satisfied by
`solitonAuxPhi`. -/
theorem solitonAuxPhi_linear_system {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    Complex.I *
        ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * solitonAuxPhi S x t k = 1 := by
  have hf_ne : solitonTauF S (x : ℂ) (t : ℂ) ≠ 0 := solitonTauF_ne_zero hS x t
  simp only [solitonAuxPhi_def]
  have hsum :
      (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k *
        (-Complex.I * (∑ l : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate k l) /
          solitonTauF S (x : ℂ) (t : ℂ))) =
      (-Complex.I / solitonTauF S (x : ℂ) (t : ℂ)) *
        ∑ l : Fin N, ∑ k : Fin N,
          solitonMatrixF S (x : ℂ) (t : ℂ) j k *
            (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate k l := by
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hlap :
      (∑ l : Fin N, ∑ k : Fin N,
        solitonMatrixF S (x : ℂ) (t : ℂ) j k *
          (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate k l) =
      (solitonMatrixF S (x : ℂ) (t : ℂ)).det := by
    simp_rw [sum_mul_adjugate_apply (solitonMatrixF S (x : ℂ) (t : ℂ)) j]
    simp
  rw [hsum, hlap, ← solitonTauF_def]
  field_simp [hf_ne]
  simp [Complex.I_sq]

/-- Sum identity expressing `|u|^2` in terms of `solitonAuxPhi`:
`|u|^2 = -\sum_{j=1}^N (\tilde\Phi_j + \tilde\Phi_j^*)`. -/
theorem nSolitonSol_normSq_eq_solitonAuxPhi {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    (Complex.normSq (nSolitonSol S (x : ℂ) (t : ℂ)) : ℂ) =
      -∑ j : Fin N, (solitonAuxPhi S x t j + star (solitonAuxPhi S x t j)) := by
  have hfx : deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x =
      ∑ j : Fin N, ∑ l : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j l := by
    rw [(hasDerivAt_solitonTauF_x hS x t).deriv, det_borderedMatrix, Finset.sum_comm]
    simp
  have hsum_phi :
      ∑ j : Fin N, solitonAuxPhi S x t j =
        -Complex.I * deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x /
          solitonTauF S (x : ℂ) (t : ℂ) := by
    simp only [solitonAuxPhi_def, hfx, ← Finset.sum_div, ← Finset.mul_sum]
  have hsum_star :
      ∑ j : Fin N, star (solitonAuxPhi S x t j) =
        Complex.I * deriv (fun y : ℝ ↦ star (solitonTauF S (y : ℂ) (t : ℂ))) x /
          star (solitonTauF S (x : ℂ) (t : ℂ)) := by
    have hconj := congr_arg star hsum_phi
    have hderiv_star :
        star (deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x) =
          deriv (fun y : ℝ ↦ star (solitonTauF S (y : ℂ) (t : ℂ))) x := by
      have h1 := (hasDerivAt_solitonTauF_x hS x t).star
      rw [← (hasDerivAt_solitonTauF_x hS x t).deriv] at h1
      exact h1.deriv.symm
    rw [Complex.star_def, map_sum, map_div₀, map_mul, map_neg, Complex.conj_I, neg_neg,
      ← Complex.star_def, hderiv_star] at hconj
    exact hconj
  rw [nSolitonSol_normSq_eq hS x t, Finset.sum_add_distrib, hsum_phi, hsum_star]
  ring

/-- Polynomial factorization defining the soliton Dubrovin variables `\tilde\mu_1, \dots,
\tilde\mu_N` at `(x, t)`:
`\prod_{j=1}^N (\lambda - v_j / 2) - \sum_{j=1}^N \tilde\Phi_j \prod_{l \ne j}(\lambda - v_l / 2)
  = \prod_{j=1}^N (\lambda - {\rm i}\tilde\mu_j)`. -/
def IsSolitonDubrovinRoots {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ)
    (μ : Fin N → ℂ) : Prop :=
  (∏ j : Fin N, (X - C ((S.v j / 2 : ℝ) : ℂ))) -
    ∑ j : Fin N, C (solitonAuxPhi S x t j) *
      ∏ l ∈ Finset.univ.erase j, (X - C ((S.v l / 2 : ℝ) : ℂ)) =
  ∏ j : Fin N, (X - C (Complex.I * μ j))

theorem IsSolitonDubrovinRoots_def {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ)
    (μ : Fin N → ℂ) :
    IsSolitonDubrovinRoots S x t μ ↔
      (∏ j : Fin N, (X - C ((S.v j / 2 : ℝ) : ℂ))) -
        ∑ j : Fin N, C (solitonAuxPhi S x t j) *
          ∏ l ∈ Finset.univ.erase j, (X - C ((S.v l / 2 : ℝ) : ℂ)) =
      ∏ j : Fin N, (X - C (Complex.I * μ j)) :=
  Iff.rfl

private lemma complex_poly_roots_card_eq_natDegree :
    ∀ (n : ℕ) (P : ℂ[X]), P.natDegree = n → P.roots.card = n
  | 0, P, hP => by have hle := Polynomial.card_roots' P; omega
  | n + 1, P, hP => by
    have hdeg_pos : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hP), hP]
      exact Nat.cast_pos.mpr (Nat.succ_pos n)
    obtain ⟨w₀, hw₀⟩ := Complex.exists_root hdeg_pos
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hw₀
    have hP0 : (X - C w₀) * Q ≠ 0 := by intro h0; simp [h0] at hP
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w₀) (right_ne_zero_of_mul hP0),
      Polynomial.natDegree_X_sub_C] at hP
    rw [Polynomial.roots_mul hP0, Polynomial.roots_X_sub_C, Multiset.card_add,
      Multiset.card_singleton, complex_poly_roots_card_eq_natDegree n Q (by omega)]
    omega

/-- Existence of soliton Dubrovin variables `\tilde\mu_1, \dots, \tilde\mu_N` for real `(x, t)`:
the monic degree-`N` polynomial in `IsSolitonDubrovinRoots` splits completely over `\mathbb{C}`. -/
theorem exists_isSolitonDubrovinRoots {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ) :
    ∃ μ : Fin N → ℂ, IsSolitonDubrovinRoots S x t μ := by
  let Q₀ : ℂ[X] := ∏ j : Fin N, (X - C ((S.v j / 2 : ℝ) : ℂ))
  let Q₁ : ℂ[X] := ∑ j : Fin N,
    C (solitonAuxPhi S x t j) * ∏ l ∈ Finset.univ.erase j, (X - C ((S.v l / 2 : ℝ) : ℂ))
  let Q : ℂ[X] := Q₀ - Q₁
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hQ₀_monic : Q₀.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hQ₀_deg : Q₀.natDegree = N := by
    dsimp only [Q₀]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hdeg_C_mul (a : ℂ) (p : ℂ[X]) : (C a * p).degree ≤ p.degree :=
    (Polynomial.degree_mul_le _ _).trans
      ((add_le_add Polynomial.degree_C_le le_rfl).trans_eq (zero_add _))
  have hQ₁_deg : Q₁.degree < Q₀.degree := by
    rw [Polynomial.degree_eq_natDegree hQ₀_monic.ne_zero, hQ₀_deg]
    dsimp only [Q₁]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (by simp)).mpr fun j _ ↦ ?_
    refine (hdeg_C_mul _ _).trans_lt ?_
    have hm : (∏ l ∈ Finset.univ.erase j, (X - C ((S.v l / 2 : ℝ) : ℂ))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    exact Nat.cast_lt.mpr (Nat.sub_lt hN_pos zero_lt_one)
  have hQ_monic : Q.Monic := by
    dsimp only [Q]; rw [sub_eq_add_neg]; exact hQ₀_monic.add_of_left (by simpa using hQ₁_deg)
  have hQ_deg : Q.natDegree = N := by
    dsimp only [Q]
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hQ₁_deg),
      hQ₀_deg]
  have hcard : Q.roots.card = N := complex_poly_roots_card_eq_natDegree N Q hQ_deg
  let e : Fin N ≃ Fin Q.roots.card := finCongr hcard.symm
  let μ : Fin N → ℂ := fun j ↦ -Complex.I * Q.roots.toList[e j]
  refine ⟨μ, ?_⟩
  rw [IsSolitonDubrovinRoots_def]
  have hprod_eq :
      (Multiset.map (fun a ↦ X - C a) Q.roots).prod =
        ∏ j : Fin N, (X - C (Complex.I * μ j)) := by
    have hlist : Q.roots = ↑Q.roots.toList := (Multiset.coe_toList Q.roots).symm
    conv_lhs => rw [hlist, Multiset.map_coe, Multiset.prod_coe]
    have hofFn :
        List.map (fun a ↦ X - C a) Q.roots.toList =
          List.ofFn fun i : Fin Q.roots.toList.length ↦ X - C Q.roots.toList[i] := by
      refine List.ext_getElem (by simp) fun i _ _ ↦ by simp
    have hlen : Q.roots.toList.length = Q.roots.card := Multiset.length_toList _
    rw [hofFn, List.prod_ofFn, ← (e.trans (finCongr hlen.symm)).prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [μ]
    have hI : Complex.I * (-Complex.I * Q.roots.toList[e j]) = Q.roots.toList[e j] := by
      calc Complex.I * (-Complex.I * Q.roots.toList[e j])
          = -(Complex.I ^ 2) * Q.roots.toList[e j] := by ring
        _ = Q.roots.toList[e j] := by simp [Complex.I_sq]
    rw [hI]; rfl
  have hQ_fac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans hQ_deg.symm)
  rw [hQ_monic, map_one, one_mul, hprod_eq] at hQ_fac
  exact hQ_fac.symm

/-- Representation of `solitonAuxPhi` in terms of the soliton Dubrovin variables `\tilde\mu_k`. -/
theorem prop4_3_auxPhi_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {x t : ℝ} {μ : Fin N → ℂ}
    (hμ : IsSolitonDubrovinRoots S x t μ) (j : Fin N) :
    solitonAuxPhi S x t j =
      -(∏ k : Fin N, (((S.v j / 2 : ℝ) : ℂ) - Complex.I * μ k)) /
        (∏ l ∈ Finset.univ.erase j, (((S.v j - S.v l) / 2 : ℝ) : ℂ)) := by
  rw [IsSolitonDubrovinRoots_def] at hμ
  have heval := congr_arg (Polynomial.eval ((S.v j / 2 : ℝ) : ℂ)) hμ
  simp only [Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_finsetSum] at heval
  have hzero1 : (∏ i : Fin N, (((S.v j / 2 : ℝ) : ℂ) - ((S.v i / 2 : ℝ) : ℂ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  have hsum :
      (∑ i : Fin N, solitonAuxPhi S x t i *
        ∏ l ∈ Finset.univ.erase i, (((S.v j / 2 : ℝ) : ℂ) - ((S.v l / 2 : ℝ) : ℂ))) =
      solitonAuxPhi S x t j *
        ∏ l ∈ Finset.univ.erase j, (((S.v j / 2 : ℝ) : ℂ) - ((S.v l / 2 : ℝ) : ℂ)) := by
    rw [Finset.sum_eq_single j]
    · intro i _ hij
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) (sub_self _),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hden_ne : (∏ l ∈ Finset.univ.erase j, (((S.v j - S.v l) / 2 : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ Complex.ofReal_ne_zero.mpr
      (div_ne_zero (hS.v_sub_v_ne_zero (Finset.ne_of_mem_erase hl).symm) two_ne_zero)
  have hden_eq :
      (∏ l ∈ Finset.univ.erase j, (((S.v j / 2 : ℝ) : ℂ) - ((S.v l / 2 : ℝ) : ℂ))) =
        ∏ l ∈ Finset.univ.erase j, (((S.v j - S.v l) / 2 : ℝ) : ℂ) :=
    Finset.prod_congr rfl fun l _ ↦ by push_cast; ring
  rw [hzero1, hsum, zero_sub, hden_eq] at heval
  field_simp [hden_ne]; linear_combination -heval

/-- Squared-modulus formula `(4.22)` of Proposition 4.3:
`|u|^2 = \sum_{j=1}^N v_j - {\rm i}\sum_{j=1}^N (\tilde\mu_j - \tilde\mu_j^*)`. -/
theorem prop4_3_normSq_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {x t : ℝ} {μ : Fin N → ℂ}
    (hμ : IsSolitonDubrovinRoots S x t μ) :
    (Complex.normSq (nSolitonSol S (x : ℂ) (t : ℂ)) : ℂ) =
      (∑ j : Fin N, (S.v j : ℂ)) - Complex.I * ∑ j : Fin N, (μ j - star (μ j)) := by
  rw [IsSolitonDubrovinRoots_def] at hμ
  have hcoeff := congr_arg (fun Q : ℂ[X] ↦ Q.coeff (N - 1)) hμ
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hprod_aux : ∀ (s : Finset (Fin N)) (a : Fin N → ℂ),
      (∏ j ∈ s, (X - C (a j))).coeff (s.card - 1) =
        if s.card = 0 then 1 else -∑ j ∈ s, a j := by
    intro s a
    induction s using Finset.induction_on with
    | empty => simp
    | @insert y s hy ih =>
      rw [Finset.prod_insert hy, Finset.card_insert_of_notMem hy]
      by_cases hs : s.card = 0
      · have hs_eq : s = ∅ := Finset.card_eq_zero.mp hs; subst hs_eq; simp
      · have hcard : s.card + 1 - 1 = (s.card - 1) + 1 := by omega
        rw [hcard, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, ih, ite_eq_right_iff.mpr fun h ↦ absurd h hs,
          Finset.sum_insert hy]
        have hmonic : (∏ j ∈ s, (X - C (a j))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
        have hdeg : (∏ j ∈ s, (X - C (a j))).natDegree = s.card := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]; simp
        have htop : (∏ j ∈ s, (X - C (a j))).coeff (s.card - 1 + 1) = 1 := by
          rw [show s.card - 1 + 1 = s.card by omega, ← hdeg, hmonic.coeff_natDegree]
        rw [htop]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; ring
  have hprod_coeff (a : Fin N → ℂ) :
      (∏ j : Fin N, (X - C (a j))).coeff (N - 1) = -∑ j : Fin N, a j := by
    have h := hprod_aux Finset.univ a
    simp only [Finset.card_univ, Fintype.card_fin, Nat.ne_of_gt hN_pos, ↓reduceIte] at h; exact h
  have hsub_term (j : Fin N) :
      (C (solitonAuxPhi S x t j) *
        ∏ l ∈ Finset.univ.erase j, (X - C ((S.v l / 2 : ℝ) : ℂ))).coeff (N - 1) =
        solitonAuxPhi S x t j := by
    have hmonic : (∏ l ∈ Finset.univ.erase j, (X - C ((S.v l / 2 : ℝ) : ℂ))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _
    have hdeg :
        (∏ l ∈ Finset.univ.erase j, (X - C ((S.v l / 2 : ℝ) : ℂ))).natDegree = N - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C _]
      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    rw [Polynomial.coeff_C_mul, ← hdeg, hmonic.coeff_natDegree, mul_one]
  have hsum_coeff :
      (∑ j : Fin N, C (solitonAuxPhi S x t j) *
        ∏ l ∈ Finset.univ.erase j, (X - C ((S.v l / 2 : ℝ) : ℂ))).coeff (N - 1) =
        ∑ j : Fin N, solitonAuxPhi S x t j := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.lcoeff_apply]; exact hsub_term j
  simp only [Polynomial.coeff_sub, hprod_coeff, hsum_coeff] at hcoeff
  have hsum_phi :
      (∑ j : Fin N, solitonAuxPhi S x t j) =
        Complex.I * ∑ j : Fin N, μ j - ∑ j : Fin N, ((S.v j / 2 : ℝ) : ℂ) := by
    have hsum_mu : Complex.I * ∑ j : Fin N, μ j = ∑ j : Fin N, Complex.I * μ j :=
      Finset.mul_sum _ _ _
    linear_combination -hcoeff - hsum_mu
  have hsum_phi_star :
      (∑ j : Fin N, star (solitonAuxPhi S x t j)) =
        -Complex.I * ∑ j : Fin N, star (μ j) - ∑ j : Fin N, ((S.v j / 2 : ℝ) : ℂ) := by
    have hconj := congr_arg star hsum_phi
    rw [Complex.star_def, map_sum, map_sub, map_mul, Complex.conj_I, map_sum, map_sum] at hconj
    simpa only [Complex.conj_ofReal, ← Complex.star_def] using hconj
  rw [nSolitonSol_normSq_eq_solitonAuxPhi hS x t, Finset.sum_add_distrib, hsum_phi, hsum_phi_star]
  have hv_half :
      ∑ j : Fin N, ((S.v j / 2 : ℝ) : ℂ) + ∑ j : Fin N, ((S.v j / 2 : ℝ) : ℂ) =
        ∑ j : Fin N, (S.v j : ℂ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have hmu_sub :
      Complex.I * ∑ j : Fin N, (μ j - star (μ j)) =
        Complex.I * ∑ j : Fin N, μ j - Complex.I * ∑ j : Fin N, star (μ j) := by
    rw [Finset.sum_sub_distrib, mul_sub]
  linear_combination hv_half + hmu_sub

private lemma derivative_finset_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℂ) :
    Polynomial.derivative (∏ j ∈ s, (X - C (a j))) =
      ∑ j ∈ s, ∏ l ∈ s.erase j, (X - C (a l)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
      Finset.sum_insert hb, Finset.erase_insert hb, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjb : j ≠ b := fun h ↦ hb (h ▸ hj)
    rw [Finset.erase_insert_of_ne hjb.symm, Finset.prod_insert (fun h ↦ hb (mem_of_mem_erase h))]

/-- Cleared-denominator nonlinear algebraic system `(4.23)` without side conditions on `\mu`:
`2{\rm i}\sum_{k=1}^N \prod_{l \ne k} (v_j - 2{\rm i}\tilde\mu_l) =
  (\xi_j + {\rm i}\rho \delta_{j1} + \sum_{k \ne j} \frac{2{\rm i}}{v_j - v_k})
  \prod_{k=1}^N (v_j - 2{\rm i}\tilde\mu_k)`. -/
theorem prop4_3_cleared_algebraic_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {x t : ℝ} {μ : Fin N → ℂ}
    (hμ : IsSolitonDubrovinRoots S x t μ) (j : Fin N) :
    2 * Complex.I * ∑ k : Fin N, ∏ l ∈ Finset.univ.erase k, ((S.v j : ℂ) - 2 * Complex.I * μ l) =
      (solitonXi S j (x : ℂ) (t : ℂ) + (if j = 0 then Complex.I * (S.ρ : ℂ) else 0) +
        ∑ k ∈ Finset.univ.erase j, (2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ)) *
        ∏ k : Fin N, ((S.v j : ℂ) - 2 * Complex.I * μ k) := by
  let vh : Fin N → ℂ := fun k ↦ ((S.v k / 2 : ℝ) : ℂ)
  let D : ℂ := ∏ l ∈ Finset.univ.erase j, (vh j - vh l)
  have hvh_ne {a b : Fin N} (hab : a ≠ b) : vh a - vh b ≠ 0 := by
    rw [show vh a - vh b = ((S.v a - S.v b : ℝ) : ℂ) / 2 by dsimp only [vh]; push_cast; ring]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (hS.v_sub_v_ne_zero hab)) two_ne_zero
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ hvh_ne (Finset.ne_of_mem_erase hl).symm
  have hD_phi : -D * solitonAuxPhi S x t j = ∏ k : Fin N, (vh j - Complex.I * μ k) := by
    have hDeq : D = ∏ l ∈ Finset.univ.erase j, (((S.v j - S.v l) / 2 : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun l _ ↦ by dsimp only [vh]; push_cast; ring
    have hne' : (∏ l ∈ Finset.univ.erase j, (((S.v j - S.v l) / 2 : ℝ) : ℂ)) ≠ 0 := hDeq ▸ hD_ne
    rw [prop4_3_auxPhi_eq hS hμ j, hDeq]; dsimp only [vh]; field_simp [hne']
  have hderiv := congr_arg (fun p : ℂ[X] ↦ (Polynomial.derivative p).eval (vh j))
    ((IsSolitonDubrovinRoots_def S x t μ).mp hμ)
  have hP₀ : (Polynomial.derivative (∏ k : Fin N, (X - C (vh k)))).eval (vh j) = D := by
    rw [derivative_finset_prod_X_sub_C, eval_finsetSum, Finset.sum_eq_single j]
    · simp [D, eval_prod]
    · intro k _ hkj; simp only [eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩) (sub_self _)
    · intro h; exact absurd (Finset.mem_univ j) h
  have hP₁ :
      (Polynomial.derivative (∑ k : Fin N, C (solitonAuxPhi S x t k) *
        ∏ l ∈ Finset.univ.erase k, (X - C (vh l)))).eval (vh j) =
      D * (solitonAuxPhi S x t j * ∑ m ∈ Finset.univ.erase j, (vh j - vh m)⁻¹ +
        ∑ k ∈ Finset.univ.erase j, solitonAuxPhi S x t k / (vh j - vh k)) := by
    rw [Polynomial.derivative_sum]
    simp_rw [Polynomial.derivative_C_mul, derivative_finset_prod_X_sub_C]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag :
        (∑ m ∈ Finset.univ.erase j, ∏ l ∈ (Finset.univ.erase j).erase m, (vh j - vh l)) =
          D * ∑ m ∈ Finset.univ.erase j, (vh j - vh m)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hfac := Finset.mul_prod_erase (Finset.univ.erase j) (fun l ↦ vh j - vh l) hm
      rw [show D = ∏ l ∈ Finset.univ.erase j, (vh j - vh l) from rfl, ← hfac]
      field_simp [hvh_ne (Finset.ne_of_mem_erase hm).symm]
    have hoff :
        (∑ k ∈ Finset.univ.erase j, solitonAuxPhi S x t k *
          ∑ m ∈ Finset.univ.erase k, ∏ l ∈ (Finset.univ.erase k).erase m, (vh j - vh l)) =
          D * ∑ k ∈ Finset.univ.erase j, solitonAuxPhi S x t k / (vh j - vh k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
      rw [Finset.sum_eq_single j]
      · have hfac := Finset.mul_prod_erase (Finset.univ.erase j) (fun l ↦ vh j - vh l) hk
        rw [Finset.erase_right_comm, show D = ∏ l ∈ Finset.univ.erase j, (vh j - vh l) from rfl,
          ← hfac]
        field_simp [hvh_ne hjk]
      · intro m _ hmj
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj.symm, hj_mem⟩) (sub_self _)
      · intro h; exact absurd hj_mem h
    rw [hdiag, hoff]; ring
  have hRHS :
      (Polynomial.derivative (∏ k : Fin N, (X - C (Complex.I * μ k)))).eval (vh j) =
        ∑ k : Fin N, ∏ l ∈ Finset.univ.erase k, (vh j - Complex.I * μ l) := by
    rw [derivative_finset_prod_X_sub_C]
    simp only [eval_finsetSum, eval_prod, eval_sub, eval_X, eval_C]
  rw [Polynomial.derivative_sub, eval_sub, hP₀, hP₁, hRHS] at hderiv
  have hlin :
      1 - ∑ k ∈ Finset.univ.erase j, solitonAuxPhi S x t k / (vh j - vh k) =
        Complex.I * (solitonXi S j (x : ℂ) (t : ℂ) +
          (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)) * solitonAuxPhi S x t j := by
    have hs := solitonAuxPhi_linear_system hS x t j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), mul_add, Finset.mul_sum] at hs
    simp only [solitonMatrixF_apply, ↓reduceIte] at hs
    have hoff_eq :
        (∑ k ∈ Finset.univ.erase j, Complex.I *
          ((if j = k then solitonXi S j (x : ℂ) (t : ℂ) +
              if j = 0 then Complex.I * (S.ρ : ℂ) else 0
            else -(2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ)) * solitonAuxPhi S x t k)) =
          ∑ k ∈ Finset.univ.erase j, solitonAuxPhi S x t k / (vh j - vh k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      have hv_ne : ((S.v j - S.v k : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hS.v_sub_v_ne_zero hjk)
      simp only [hjk, ↓reduceIte, vh]; push_cast at hv_ne ⊢; field_simp [hv_ne]
      rw [Complex.I_sq]; ring
    rw [hoff_eq] at hs; linear_combination -hs
  have hsmall :
      ∑ k : Fin N, ∏ l ∈ Finset.univ.erase k, (vh j - Complex.I * μ l) =
        (∏ k : Fin N, (vh j - Complex.I * μ k)) *
          (-Complex.I * (solitonXi S j (x : ℂ) (t : ℂ) +
            (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)) +
            ∑ m ∈ Finset.univ.erase j, (vh j - vh m)⁻¹) := by
    have hlhs :
        D - D * (solitonAuxPhi S x t j * ∑ m ∈ Finset.univ.erase j, (vh j - vh m)⁻¹ +
          ∑ k ∈ Finset.univ.erase j, solitonAuxPhi S x t k / (vh j - vh k)) =
        D * (1 - ∑ k ∈ Finset.univ.erase j, solitonAuxPhi S x t k / (vh j - vh k)) -
          D * solitonAuxPhi S x t j * ∑ m ∈ Finset.univ.erase j, (vh j - vh m)⁻¹ := by ring
    rw [hlhs, hlin] at hderiv; rw [← hderiv, ← hD_phi]; ring
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  have hL :
      ∑ k : Fin N, ∏ l ∈ Finset.univ.erase k, ((S.v j : ℂ) - 2 * Complex.I * μ l) =
        (2 : ℂ) ^ (N - 1) * ∑ k : Fin N, ∏ l ∈ Finset.univ.erase k, (vh j - Complex.I * μ l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (∏ l ∈ Finset.univ.erase k, ((S.v j : ℂ) - 2 * Complex.I * μ l)) =
        ∏ l ∈ Finset.univ.erase k, (2 : ℂ) * (vh j - Complex.I * μ l) from
      Finset.prod_congr rfl fun l _ ↦ by dsimp only [vh]; push_cast; ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  have hR :
      ∏ k : Fin N, ((S.v j : ℂ) - 2 * Complex.I * μ k) =
        (2 : ℂ) ^ N * ∏ k : Fin N, (vh j - Complex.I * μ k) := by
    rw [show (∏ k : Fin N, ((S.v j : ℂ) - 2 * Complex.I * μ k)) =
        ∏ k : Fin N, (2 : ℂ) * (vh j - Complex.I * μ k) from
      Finset.prod_congr rfl fun k _ ↦ by dsimp only [vh]; push_cast; ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (2 : ℂ) * (2 : ℂ) ^ (N - 1) = (2 : ℂ) ^ N := by rw [hn]; simp [pow_succ']
  have hsum_v :
      Complex.I * ∑ m ∈ Finset.univ.erase j, (vh j - vh m)⁻¹ =
        ∑ k ∈ Finset.univ.erase j, (2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hvn : ((S.v j - S.v m : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hS.v_sub_v_ne_zero (Finset.ne_of_mem_erase hm).symm)
    dsimp only [vh]; push_cast at hvn ⊢; field_simp [hvn]
  rw [hL, hR, hsmall]
  calc 2 * Complex.I * ((2 : ℂ) ^ (N - 1) * ((∏ k : Fin N, (vh j - Complex.I * μ k)) *
          (-Complex.I * (solitonXi S j (x : ℂ) (t : ℂ) +
              (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)) +
            ∑ m ∈ Finset.univ.erase j, (vh j - vh m)⁻¹)))
      = ((2 : ℂ) * (2 : ℂ) ^ (N - 1)) * (∏ k : Fin N, (vh j - Complex.I * μ k)) *
          (-(Complex.I ^ 2) * (solitonXi S j (x : ℂ) (t : ℂ) +
              (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)) +
            Complex.I * ∑ m ∈ Finset.univ.erase j, (vh j - vh m)⁻¹) := by ring
    _ = _ := by rw [hpow, Complex.I_sq, hsum_v]; ring

/-- Nonlinear algebraic system `(4.23)` of Proposition 4.3:
`\sum_{k=1}^N \frac{2{\rm i}}{v_j - 2{\rm i}\tilde\mu_k} =
  \xi_j + {\rm i}\rho \delta_{j1} + \sum_{k \ne j} \frac{2{\rm i}}{v_j - v_k}`. -/
theorem prop4_3_algebraic_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {x t : ℝ} {μ : Fin N → ℂ}
    (hμ : IsSolitonDubrovinRoots S x t μ) (j : Fin N)
    (hμ_ne : ∀ k : Fin N, (S.v j : ℂ) - 2 * Complex.I * μ k ≠ 0) :
    ∑ k : Fin N, (2 * Complex.I) / ((S.v j : ℂ) - 2 * Complex.I * μ k) =
      solitonXi S j (x : ℂ) (t : ℂ) + (if j = 0 then Complex.I * (S.ρ : ℂ) else 0) +
        ∑ k ∈ Finset.univ.erase j, (2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ) := by
  have hcl := prop4_3_cleared_algebraic_eq hS hμ j
  have hP_ne : (∏ k : Fin N, ((S.v j : ℂ) - 2 * Complex.I * μ k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hμ_ne k
  have hsum :
      2 * Complex.I * ∑ k : Fin N, ∏ l ∈ Finset.univ.erase k, ((S.v j : ℂ) - 2 * Complex.I * μ l) =
        (∑ k : Fin N, (2 * Complex.I) / ((S.v j : ℂ) - 2 * Complex.I * μ k)) *
          ∏ k : Fin N, ((S.v j : ℂ) - 2 * Complex.I * μ k) := by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(Finset.mul_prod_erase Finset.univ (fun l ↦ (S.v j : ℂ) - 2 * Complex.I * μ l)
      (Finset.mem_univ k)).symm]
    field_simp [hμ_ne k]
  rw [hsum] at hcl; exact mul_right_cancel₀ hP_ne hcl

private theorem prop4_3_pde_eq_of_algebraic {N : ℕ} [NeZero N] (S : SolitonParams N)
    {μ : Fin N → ℝ → ℝ → ℂ} {x t : ℝ} {j : Fin N}
    (hμx : ∀ k : Fin N, DifferentiableAt ℝ (fun y : ℝ ↦ μ k y t) x)
    (hμt : ∀ k : Fin N, DifferentiableAt ℝ (fun s : ℝ ↦ μ k x s) t)
    (h_alg_x : ∀ᶠ y in nhds x,
      ∑ k : Fin N, (2 * Complex.I) / ((S.v j : ℂ) - 2 * Complex.I * μ k y t) =
        solitonXi S j (y : ℂ) (t : ℂ) + (if j = 0 then Complex.I * (S.ρ : ℂ) else 0) +
          ∑ k ∈ Finset.univ.erase j, (2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ))
    (h_alg_t : ∀ᶠ s in nhds t,
      ∑ k : Fin N, (2 * Complex.I) / ((S.v j : ℂ) - 2 * Complex.I * μ k x s) =
        solitonXi S j (x : ℂ) (s : ℂ) + (if j = 0 then Complex.I * (S.ρ : ℂ) else 0) +
          ∑ k ∈ Finset.univ.erase j, (2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ))
    (hμ_ne : ∀ k : Fin N, (S.v j : ℂ) - 2 * Complex.I * μ k x t ≠ 0) :
    (∑ k : Fin N, deriv (fun y : ℝ ↦ μ k y t) x /
        ((S.v j : ℂ) - 2 * Complex.I * μ k x t) ^ 2) = -(1 / 4 : ℂ) ∧
    (∑ k : Fin N, deriv (fun s : ℝ ↦ μ k x s) t /
        ((S.v j : ℂ) - 2 * Complex.I * μ k x t) ^ 2) = (S.v j : ℂ) / 4 := by
  have h_sum_deriv {ν : Fin N → ℝ → ℂ} {s₀ : ℝ}
      (hν : ∀ k : Fin N, DifferentiableAt ℝ (ν k) s₀)
      (hν_ne : ∀ k : Fin N, (S.v j : ℂ) - 2 * Complex.I * ν k s₀ ≠ 0) :
      HasDerivAt
        (fun s : ℝ ↦ ∑ k : Fin N, (2 * Complex.I) / ((S.v j : ℂ) - 2 * Complex.I * ν k s))
        (-4 * ∑ k : Fin N, deriv (ν k) s₀ / ((S.v j : ℂ) - 2 * Complex.I * ν k s₀) ^ 2) s₀ := by
    rw [Finset.mul_sum]; refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hd := (hasDerivAt_const s₀ (2 * Complex.I)).fun_div
      ((hasDerivAt_const s₀ (S.v j : ℂ)).fun_sub ((hν k).hasDerivAt.const_mul (2 * Complex.I)))
      (hν_ne k)
    refine hd.congr_deriv ?_
    field_simp [hν_ne k]; ring_nf; simp [Complex.I_sq]
  constructor
  · have hd1 := h_sum_deriv (ν := fun k y ↦ μ k y t) (s₀ := x) hμx hμ_ne
    have hd2 :
        HasDerivAt
          (fun y : ℝ ↦ solitonXi S j (y : ℂ) (t : ℂ) +
            (if j = 0 then Complex.I * (S.ρ : ℂ) else 0) +
            ∑ k ∈ Finset.univ.erase j, (2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ)) 1 x := by
      simpa [solitonXi_apply] using
        (((((hasDerivAt_id' x).ofReal_comp.sub_const ((S.v j : ℂ) * (t : ℂ))).sub_const
          (S.x0 j : ℂ)).add_const (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)).add_const
          (∑ k ∈ Finset.univ.erase j, (2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ)))
    have hder := (hd2.congr_of_eventuallyEq h_alg_x).unique hd1
    linear_combination hder / 4
  · have hd1 := h_sum_deriv (ν := fun k s ↦ μ k x s) (s₀ := t) hμt hμ_ne
    have hd2 :
        HasDerivAt
          (fun s : ℝ ↦ solitonXi S j (x : ℂ) (s : ℂ) +
            (if j = 0 then Complex.I * (S.ρ : ℂ) else 0) +
            ∑ k ∈ Finset.univ.erase j, (2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ))
          (-(S.v j : ℂ)) t := by
      simpa [solitonXi_apply] using
        (((((hasDerivAt_const t (x : ℂ)).sub ((hasDerivAt_id' t).ofReal_comp.const_mul
          (S.v j : ℂ))).sub_const (S.x0 j : ℂ)).add_const
          (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)).add_const
          (∑ k ∈ Finset.univ.erase j, (2 * Complex.I) / ((S.v j - S.v k : ℝ) : ℂ)))
    have hder := (hd2.congr_of_eventuallyEq h_alg_t).unique hd1
    linear_combination hder / 4

/-- Nonlinear PDE system `(4.24)` of Proposition 4.3 obtained by differentiating `(4.23)` with
respect to `x` and `t`:
`\sum_{k=1}^N \frac{\tilde\mu_{k,x}}{(v_j - 2{\rm i}\tilde\mu_k)^2} = -\frac{1}{4}` and
`\sum_{k=1}^N \frac{\tilde\mu_{k,t}}{(v_j - 2{\rm i}\tilde\mu_k)^2} = \frac{v_j}{4}`. -/
theorem prop4_3_pde_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {μ : Fin N → ℝ → ℝ → ℂ} {x t : ℝ}
    (hμx : ∀ k : Fin N, DifferentiableAt ℝ (fun y : ℝ ↦ μ k y t) x)
    (hμt : ∀ k : Fin N, DifferentiableAt ℝ (fun s : ℝ ↦ μ k x s) t)
    (h_roots_x : ∀ᶠ y in nhds x, IsSolitonDubrovinRoots S y t (fun k ↦ μ k y t))
    (h_roots_t : ∀ᶠ s in nhds t, IsSolitonDubrovinRoots S x s (fun k ↦ μ k x s))
    (hμ_ne : ∀ j k : Fin N, (S.v j : ℂ) - 2 * Complex.I * μ k x t ≠ 0) (j : Fin N) :
    (∑ k : Fin N, deriv (fun y : ℝ ↦ μ k y t) x /
        ((S.v j : ℂ) - 2 * Complex.I * μ k x t) ^ 2) = -(1 / 4 : ℂ) ∧
    (∑ k : Fin N, deriv (fun s : ℝ ↦ μ k x s) t /
        ((S.v j : ℂ) - 2 * Complex.I * μ k x t) ^ 2) = (S.v j : ℂ) / 4 := by
  have hx_ne : ∀ᶠ y in nhds x, ∀ k : Fin N, (S.v j : ℂ) - 2 * Complex.I * μ k y t ≠ 0 := by
    rw [eventually_all]; intro k
    have hc : ContinuousAt (fun y : ℝ ↦ (S.v j : ℂ) - 2 * Complex.I * μ k y t) x :=
      continuousAt_const.sub (continuousAt_const.mul (hμx k).continuousAt)
    exact hc.eventually_ne (hμ_ne j k)
  have ht_ne : ∀ᶠ s in nhds t, ∀ k : Fin N, (S.v j : ℂ) - 2 * Complex.I * μ k x s ≠ 0 := by
    rw [eventually_all]; intro k
    have hc : ContinuousAt (fun s : ℝ ↦ (S.v j : ℂ) - 2 * Complex.I * μ k x s) t :=
      continuousAt_const.sub (continuousAt_const.mul (hμt k).continuousAt)
    exact hc.eventually_ne (hμ_ne j k)
  exact prop4_3_pde_eq_of_algebraic S hμx hμt
    ((h_roots_x.and hx_ne).mono fun y ⟨hr, hne⟩ ↦ prop4_3_algebraic_eq hS hr j hne)
    ((h_roots_t.and ht_ne).mono fun s ⟨hr, hne⟩ ↦ prop4_3_algebraic_eq hS hr j hne)
    (hμ_ne j)

/-! ### Section 4.5: Eigenvalue problem for the `N`-soliton (Proposition 4.4 & Remark 4.5) -/

/-- Eigenfunction `\phi_j(x, t) = \tilde g_0 \tilde F_{1j} / |\tilde F|` solving `(4.25a)`:
`\sum_{k=1}^N \tilde f_{jk} \phi_k = \tilde g_0 \delta_{j1}`. -/
def nSolitonEigenPhi {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ) (j : Fin N) : ℂ :=
  solitonG0 S * (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j 0 / solitonTauF S (x : ℂ) (t : ℂ)

theorem nSolitonEigenPhi_def {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ) (j : Fin N) :
    nSolitonEigenPhi S x t j =
      solitonG0 S * (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j 0 /
        solitonTauF S (x : ℂ) (t : ℂ) := by
  unfold nSolitonEigenPhi; rfl

@[simp]
theorem nSolitonEigenPhi_apply {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ) (j : Fin N) :
    nSolitonEigenPhi S x t j =
      solitonG0 S * (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j 0 /
        solitonTauF S (x : ℂ) (t : ℂ) := by
  unfold nSolitonEigenPhi; rfl

/-- Eigenfunction `\psi_j^+(x, t) = {\rm i} \sum_{l=1}^N \tilde F_{lj} / |\tilde F|` solving
`(4.25b)`: `\sum_{k=1}^N \tilde f_{jk} \psi_k^+ = {\rm i}`. -/
def nSolitonEigenPsiPlus {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ) (j : Fin N) : ℂ :=
  Complex.I * (∑ l : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j l) /
    solitonTauF S (x : ℂ) (t : ℂ)

theorem nSolitonEigenPsiPlus_def {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ) (j : Fin N) :
    nSolitonEigenPsiPlus S x t j =
      Complex.I * (∑ l : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j l) /
        solitonTauF S (x : ℂ) (t : ℂ) := by
  unfold nSolitonEigenPsiPlus; rfl

@[simp]
theorem nSolitonEigenPsiPlus_apply {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ)
    (j : Fin N) :
    nSolitonEigenPsiPlus S x t j =
      Complex.I * (∑ l : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j l) /
        solitonTauF S (x : ℂ) (t : ℂ) := by
  unfold nSolitonEigenPsiPlus; rfl

/-- Linear algebraic system `(4.25a)`:
`\sum_{k=1}^N \tilde f_{jk} \phi_k = \tilde g_0 \delta_{j1}`. -/
theorem nSolitonEigenPhi_linear_system {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * nSolitonEigenPhi S x t k =
      if j = 0 then solitonG0 S else 0 := by
  have hdet_ne : (solitonMatrixF S (x : ℂ) (t : ℂ)).det ≠ 0 := by
    rw [← solitonTauF_def]; exact solitonTauF_ne_zero hS x t
  simp only [nSolitonEigenPhi_def]
  have hsum :
      (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k *
        (solitonG0 S * (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate k 0 /
          solitonTauF S (x : ℂ) (t : ℂ))) =
      (solitonG0 S / solitonTauF S (x : ℂ) (t : ℂ)) *
        ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k *
          (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate k 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, sum_mul_adjugate_apply (solitonMatrixF S (x : ℂ) (t : ℂ)) j 0, ← solitonTauF_def]
  split_ifs <;> simp [hdet_ne]

/-- Linear algebraic system `(4.25b)`:
`\sum_{k=1}^N \tilde f_{jk} \psi_k^+ = {\rm i}`. -/
theorem nSolitonEigenPsiPlus_linear_system {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * nSolitonEigenPsiPlus S x t k =
      Complex.I := by
  have h1 := congr_arg (Complex.I * ·) (solitonAuxPhi_linear_system hS x t j)
  simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul, mul_one] at h1
  have hneg : ∀ k : Fin N, nSolitonEigenPsiPlus S x t k = -solitonAuxPhi S x t k := fun k ↦ by
    simp only [nSolitonEigenPsiPlus_def, solitonAuxPhi_def]; ring
  simp_rw [hneg, mul_neg, Finset.sum_neg_distrib]
  exact h1

/-- Sum relation `\sum_{j=1}^N \phi_j = \tilde g / \tilde f = u`. -/
theorem sum_nSolitonEigenPhi_eq {N : ℕ} [NeZero N] (S : SolitonParams N) (x t : ℝ) :
    ∑ j : Fin N, nSolitonEigenPhi S x t j = nSolitonSol S (x : ℂ) (t : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  simp only [nSolitonEigenPhi_def, nSolitonSol_def, solitonTauG_def, solitonMatrixG_def]
  have hdetG :
      ((solitonMatrixF S (x : ℂ) (t : ℂ)).updateRow 0 (fun _ ↦ (1 : ℂ))).det =
        ∑ j : Fin (m + 1), (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j 0 := by
    rw [det_updateRow_zero_eq_neg_det_borderedMatrix, det_borderedMatrix]
    simp [Pi.single_apply, mul_comm]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← hdetG]

/-- Sum relation `\sum_{j=1}^N \psi_j^+ = {\rm i}\tilde f_x / \tilde f`. -/
theorem sum_nSolitonEigenPsiPlus_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    ∑ j : Fin N, nSolitonEigenPsiPlus S x t j =
      Complex.I * deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x /
        solitonTauF S (x : ℂ) (t : ℂ) := by
  have hfx : deriv (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) x =
      ∑ j : Fin N, ∑ l : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j l := by
    rw [(hasDerivAt_solitonTauF_x hS x t).deriv, det_borderedMatrix, Finset.sum_comm]
    simp
  simp only [nSolitonEigenPsiPlus_def, hfx, ← Finset.sum_div, ← Finset.mul_sum]

private lemma contDiff_solitonMatrixF_x {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ)
    (j k : Fin N) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ solitonMatrixF S (x : ℂ) (t : ℂ) j k) := by
  by_cases hjk : j = k
  · simp only [solitonMatrixF_apply, solitonXi_apply, hjk, ↓reduceIte]
    exact ((Complex.ofRealCLM.contDiff.sub contDiff_const).sub contDiff_const).add contDiff_const
  · simp only [solitonMatrixF_apply, hjk, ↓reduceIte]; exact contDiff_const

private lemma contDiff_solitonMatrixF_t {N : ℕ} [NeZero N] (S : SolitonParams N) (x : ℝ)
    (j k : Fin N) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ solitonMatrixF S (x : ℂ) (t : ℂ) j k) := by
  by_cases hjk : j = k
  · simp only [solitonMatrixF_apply, solitonXi_apply, hjk, ↓reduceIte]
    exact ((contDiff_const.sub (contDiff_const.mul Complex.ofRealCLM.contDiff)).sub
      contDiff_const).add contDiff_const
  · simp only [solitonMatrixF_apply, hjk, ↓reduceIte]; exact contDiff_const

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    rw [show (fun x : ℝ ↦ ∏ i ∈ insert a s, f i x) = fun x : ℝ ↦ f a x * ∏ i ∈ s, f i x from
      funext fun x ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_det_of_entries {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ j k : Fin n, ContDiff ℝ ⊤ (fun s ↦ M s j k)) :
    ContDiff ℝ ⊤ (fun s ↦ (M s).det) := by
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ ↦ ContDiff.const_smul _ ?_
  exact contDiff_finset_prod Finset.univ (fun i s ↦ M s (σ i) i) fun i _ ↦ hM (σ i) i

private lemma contDiff_adjugate_of_entries {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ j k : Fin n, ContDiff ℝ ⊤ (fun s ↦ M s j k)) (j k : Fin n) :
    ContDiff ℝ ⊤ (fun s ↦ (M s).adjugate j k) := by
  simp only [Matrix.adjugate_apply]
  refine contDiff_det_of_entries _ fun r c ↦ ?_
  by_cases hr : r = k
  · subst hr; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne hr]; exact hM r c

private lemma contDiff_solitonTauF_x {N : ℕ} [NeZero N] (S : SolitonParams N) (t : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ solitonTauF S (x : ℂ) (t : ℂ)) := by
  simp only [solitonTauF_def]; exact contDiff_det_of_entries _ (contDiff_solitonMatrixF_x S t)

private lemma contDiff_solitonTauF_t {N : ℕ} [NeZero N] (S : SolitonParams N) (x : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ solitonTauF S (x : ℂ) (t : ℂ)) := by
  simp only [solitonTauF_def]; exact contDiff_det_of_entries _ (contDiff_solitonMatrixF_t S x)

private lemma contDiff_nSolitonEigenPhi_x {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t : ℝ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ nSolitonEigenPhi S x t j) := by
  rw [show (fun x : ℝ ↦ nSolitonEigenPhi S x t j) =
      fun x : ℝ ↦ (solitonG0 S * (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j 0) *
        (solitonTauF S (x : ℂ) (t : ℂ))⁻¹ by ext x; simp [div_eq_mul_inv]]
  exact ((contDiff_adjugate_of_entries _ (contDiff_solitonMatrixF_x S t) j 0).const_smul
    (solitonG0 S)).mul ((contDiff_solitonTauF_x S t).inv fun x ↦ solitonTauF_ne_zero hS x t)

private lemma contDiff_nSolitonEigenPhi_t {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x : ℝ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ nSolitonEigenPhi S x t j) := by
  rw [show (fun t : ℝ ↦ nSolitonEigenPhi S x t j) =
      fun t : ℝ ↦ (solitonG0 S * (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j 0) *
        (solitonTauF S (x : ℂ) (t : ℂ))⁻¹ by ext t; simp [div_eq_mul_inv]]
  exact ((contDiff_adjugate_of_entries _ (contDiff_solitonMatrixF_t S x) j 0).const_smul
    (solitonG0 S)).mul ((contDiff_solitonTauF_t S x).inv fun t ↦ solitonTauF_ne_zero hS x t)

private lemma contDiff_nSolitonEigenPsiPlus_x {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t : ℝ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ nSolitonEigenPsiPlus S x t j) := by
  rw [show (fun x : ℝ ↦ nSolitonEigenPsiPlus S x t j) =
      fun x : ℝ ↦ (Complex.I * ∑ l : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j l) *
        (solitonTauF S (x : ℂ) (t : ℂ))⁻¹ by ext x; simp [div_eq_mul_inv]]
  exact ((ContDiff.sum fun l _ ↦
    contDiff_adjugate_of_entries _ (contDiff_solitonMatrixF_x S t) j l).const_smul
    Complex.I).mul ((contDiff_solitonTauF_x S t).inv fun x ↦ solitonTauF_ne_zero hS x t)

private lemma contDiff_nSolitonEigenPsiPlus_t {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x : ℝ) (j : Fin N) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ nSolitonEigenPsiPlus S x t j) := by
  rw [show (fun t : ℝ ↦ nSolitonEigenPsiPlus S x t j) =
      fun t : ℝ ↦ (Complex.I * ∑ l : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate j l) *
        (solitonTauF S (x : ℂ) (t : ℂ))⁻¹ by ext t; simp [div_eq_mul_inv]]
  exact ((ContDiff.sum fun l _ ↦
    contDiff_adjugate_of_entries _ (contDiff_solitonMatrixF_t S x) j l).const_smul
    Complex.I).mul ((contDiff_solitonTauF_t S x).inv fun t ↦ solitonTauF_ne_zero hS x t)

private lemma contDiff_nSolitonSol_x {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (t : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ nSolitonSol S (x : ℂ) (t : ℂ)) := by
  rw [show (fun x : ℝ ↦ nSolitonSol S (x : ℂ) (t : ℂ)) =
      fun x : ℝ ↦ ∑ j : Fin N, nSolitonEigenPhi S x t j from
    funext fun x ↦ (sum_nSolitonEigenPhi_eq S x t).symm]
  exact ContDiff.sum fun j _ ↦ contDiff_nSolitonEigenPhi_x hS t j

private lemma mulVec_eq_zero_of_solitonMatrixF {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (v : Fin N → ℂ)
    (hv : ∀ j : Fin N, ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * v k = 0)
    (k : Fin N) : v k = 0 := by
  have hf_ne : (solitonMatrixF S (x : ℂ) (t : ℂ)).det ≠ 0 := by
    rw [← solitonTauF_def]; exact solitonTauF_ne_zero hS x t
  have hsum :
      ∑ j : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate k j *
        (∑ l : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j l * v l) = 0 := by
    simp only [hv, mul_zero, Finset.sum_const_zero]
  have hswap :
      (∑ j : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate k j *
        (∑ l : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j l * v l)) =
      ∑ l : Fin N, (∑ j : Fin N, (solitonMatrixF S (x : ℂ) (t : ℂ)).adjugate k j *
        solitonMatrixF S (x : ℂ) (t : ℂ) j l) * v l := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap] at hsum
  simp_rw [sum_adjugate_mul_apply (solitonMatrixF S (x : ℂ) (t : ℂ)) k] at hsum
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hf_ne

private lemma hasDerivAt_solitonMatrixF_entry_x {N : ℕ} [NeZero N] (S : SolitonParams N)
    (j k : Fin N) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ solitonMatrixF S (y : ℂ) (t : ℂ) j k)
      (if j = k then 1 else 0) x := by
  by_cases hjk : j = k
  · subst hjk
    simpa [solitonMatrixF_apply, solitonXi_apply] using
      ((((hasDerivAt_id' x).ofReal_comp.sub_const ((S.v j : ℂ) * (t : ℂ))).sub_const
        (S.x0 j : ℂ)).add_const (if j = 0 then Complex.I * (S.ρ : ℂ) else 0))
  · simpa [solitonMatrixF_apply, hjk] using hasDerivAt_const x _

private lemma hasDerivAt_solitonMatrixF_entry_t {N : ℕ} [NeZero N] (S : SolitonParams N)
    (j k : Fin N) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ solitonMatrixF S (x : ℂ) (s : ℂ) j k)
      (if j = k then -(S.v j : ℂ) else 0) t := by
  by_cases hjk : j = k
  · subst hjk
    simpa [solitonMatrixF_apply, solitonXi_apply] using
      (((hasDerivAt_const t (x : ℂ)).sub ((hasDerivAt_id' t).ofReal_comp.const_mul
        (S.v j : ℂ))).sub_const (S.x0 j : ℂ)).add_const
        (if j = 0 then Complex.I * (S.ρ : ℂ) else 0)
  · simpa [solitonMatrixF_apply, hjk] using hasDerivAt_const t _

private lemma soliton_delta_split {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j k : Fin N) :
    (if j = k then (1 : ℂ) else 0) =
      1 - (Complex.I / 2) * ((S.v j : ℂ) - (S.v k : ℂ)) *
        solitonMatrixF S (x : ℂ) (t : ℂ) j k := by
  by_cases hjk : j = k
  · subst hjk; simp
  · have hvn : ((S.v j - S.v k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hS.v_sub_v_ne_zero hjk)
    simp only [hjk, ↓reduceIte, solitonMatrixF_apply]; push_cast at hvn ⊢
    field_simp [hvn]; rw [Complex.I_sq]; ring

private lemma soliton_neg_v_delta_split {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j k : Fin N) :
    (if j = k then -(S.v j : ℂ) else 0) =
      -((S.v j : ℂ) + (S.v k : ℂ)) / 2 +
        (Complex.I / 4) * ((S.v j : ℂ) ^ 2 - (S.v k : ℂ) ^ 2) *
          solitonMatrixF S (x : ℂ) (t : ℂ) j k := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, sub_self, mul_zero, zero_mul, add_zero]; ring
  · have hvn : ((S.v j - S.v k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hS.v_sub_v_ne_zero hjk)
    simp only [hjk, ↓reduceIte, solitonMatrixF_apply]; push_cast at hvn ⊢
    field_simp [hvn]; rw [Complex.I_sq]; ring

private lemma sum_solitonMatrixF_mul_deriv_x_of_const {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {x t : ℝ} {j : Fin N} {v : ℝ → Fin N → ℂ} {c : ℂ}
    (hv : ∀ k : Fin N, DifferentiableAt ℝ (fun y : ℝ ↦ v y k) x)
    (hconst : ∀ y : ℝ, ∑ k : Fin N, solitonMatrixF S (y : ℂ) (t : ℂ) j k * v y k = c) :
    ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * deriv (fun y : ℝ ↦ v y k) x =
      (Complex.I / 2) * (S.v j : ℂ) * c -
        (Complex.I / 2) * ∑ k : Fin N,
          (S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) j k * v x k -
        ∑ k : Fin N, v x k := by
  have hd :
      HasDerivAt (fun y : ℝ ↦ ∑ k : Fin N, solitonMatrixF S (y : ℂ) (t : ℂ) j k * v y k)
        (∑ k : Fin N,
          ((1 - (Complex.I / 2) * ((S.v j : ℂ) - (S.v k : ℂ)) *
              solitonMatrixF S (x : ℂ) (t : ℂ) j k) * v x k +
            solitonMatrixF S (x : ℂ) (t : ℂ) j k * deriv (fun y : ℝ ↦ v y k) x)) x :=
    HasDerivAt.fun_sum fun k _ ↦
      ((hasDerivAt_solitonMatrixF_entry_x S j k x t).congr_deriv
        (soliton_delta_split hS x t j k)).mul (hv k).hasDerivAt
  have hzero := (hd.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext hconst).symm)).unique (hasDerivAt_const x c)
  have hsplit :
      (∑ k : Fin N,
        ((1 - (Complex.I / 2) * ((S.v j : ℂ) - (S.v k : ℂ)) *
            solitonMatrixF S (x : ℂ) (t : ℂ) j k) * v x k +
          solitonMatrixF S (x : ℂ) (t : ℂ) j k * deriv (fun y : ℝ ↦ v y k) x)) =
      (∑ k : Fin N, v x k) - (Complex.I / 2) * (S.v j : ℂ) * c +
        (Complex.I / 2) *
          (∑ k : Fin N, (S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) j k * v x k) +
        ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * deriv (fun y : ℝ ↦ v y k) x := by
    rw [← hconst x, Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit] at hzero; linear_combination hzero

private lemma sum_solitonMatrixF_mul_deriv_t_of_const {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {x t : ℝ} {j : Fin N} {v : ℝ → Fin N → ℂ} {c : ℂ}
    (hv : ∀ k : Fin N, DifferentiableAt ℝ (fun s : ℝ ↦ v s k) t)
    (hconst : ∀ s : ℝ, ∑ k : Fin N, solitonMatrixF S (x : ℂ) (s : ℂ) j k * v s k = c) :
    ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * deriv (fun s : ℝ ↦ v s k) t =
      (Complex.I / 4) * ∑ k : Fin N,
          (S.v k : ℂ) ^ 2 * solitonMatrixF S (x : ℂ) (t : ℂ) j k * v t k -
        (Complex.I / 4) * (S.v j : ℂ) ^ 2 * c +
        ((S.v j : ℂ) / 2) * ∑ k : Fin N, v t k +
        (1 / 2 : ℂ) * ∑ k : Fin N, (S.v k : ℂ) * v t k := by
  have hd :
      HasDerivAt (fun s : ℝ ↦ ∑ k : Fin N, solitonMatrixF S (x : ℂ) (s : ℂ) j k * v s k)
        (∑ k : Fin N,
          ((-((S.v j : ℂ) + (S.v k : ℂ)) / 2 +
              (Complex.I / 4) * ((S.v j : ℂ) ^ 2 - (S.v k : ℂ) ^ 2) *
                solitonMatrixF S (x : ℂ) (t : ℂ) j k) * v t k +
            solitonMatrixF S (x : ℂ) (t : ℂ) j k * deriv (fun s : ℝ ↦ v s k) t)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      ((hasDerivAt_solitonMatrixF_entry_t S j k x t).congr_deriv
        (soliton_neg_v_delta_split hS x t j k)).mul (hv k).hasDerivAt
  have hzero := (hd.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (funext hconst).symm)).unique (hasDerivAt_const t c)
  have hsplit :
      (∑ k : Fin N,
        ((-((S.v j : ℂ) + (S.v k : ℂ)) / 2 +
            (Complex.I / 4) * ((S.v j : ℂ) ^ 2 - (S.v k : ℂ) ^ 2) *
              solitonMatrixF S (x : ℂ) (t : ℂ) j k) * v t k +
          solitonMatrixF S (x : ℂ) (t : ℂ) j k * deriv (fun s : ℝ ↦ v s k) t)) =
      -((S.v j : ℂ) / 2) * ∑ k : Fin N, v t k -
        (1 / 2 : ℂ) * ∑ k : Fin N, (S.v k : ℂ) * v t k +
        (Complex.I / 4) * (S.v j : ℂ) ^ 2 * c -
        (Complex.I / 4) *
          (∑ k : Fin N, (S.v k : ℂ) ^ 2 * solitonMatrixF S (x : ℂ) (t : ℂ) j k * v t k) +
        ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k * deriv (fun s : ℝ ↦ v s k) t := by
    rw [← hconst t, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit] at hzero; linear_combination hzero

private lemma sum_solitonMatrixF_mul_deriv_phi_x {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N,
      solitonMatrixF S (x : ℂ) (t : ℂ) j k * deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x =
      -(Complex.I / 2) * ∑ k : Fin N,
          (S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) j k * nSolitonEigenPhi S x t k -
        nSolitonSol S (x : ℂ) (t : ℂ) := by
  have h := sum_solitonMatrixF_mul_deriv_x_of_const hS
    (v := fun y k ↦ nSolitonEigenPhi S y t k) (c := if j = 0 then solitonG0 S else 0)
    (fun k ↦ (contDiff_nSolitonEigenPhi_x hS t k).differentiable (by decide) x)
    (fun y ↦ nSolitonEigenPhi_linear_system hS y t j)
  have hv0 : (S.v j : ℂ) * (if j = 0 then solitonG0 S else 0) = 0 := by
    by_cases hj : j = 0 <;> simp [hj, hS.v_zero]
  rw [h, mul_assoc (Complex.I / 2), hv0, mul_zero, zero_sub, sum_nSolitonEigenPhi_eq]; ring

private lemma sum_solitonMatrixF_mul_deriv_phi_t {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N,
      solitonMatrixF S (x : ℂ) (t : ℂ) j k * deriv (fun s : ℝ ↦ nSolitonEigenPhi S x s k) t =
      (Complex.I / 4) * ∑ k : Fin N,
          (S.v k : ℂ) ^ 2 * solitonMatrixF S (x : ℂ) (t : ℂ) j k * nSolitonEigenPhi S x t k +
        ((S.v j : ℂ) / 2) * nSolitonSol S (x : ℂ) (t : ℂ) +
        (1 / 2 : ℂ) * ∑ k : Fin N, (S.v k : ℂ) * nSolitonEigenPhi S x t k := by
  have h := sum_solitonMatrixF_mul_deriv_t_of_const hS
    (v := fun s k ↦ nSolitonEigenPhi S x s k) (c := if j = 0 then solitonG0 S else 0)
    (fun k ↦ (contDiff_nSolitonEigenPhi_t hS x k).differentiable (by decide) t)
    (fun s ↦ nSolitonEigenPhi_linear_system hS x s j)
  have hv0 : (S.v j : ℂ) ^ 2 * (if j = 0 then solitonG0 S else 0) = 0 := by
    by_cases hj : j = 0 <;> simp [hj, hS.v_zero]
  rw [h, mul_assoc (Complex.I / 4), hv0, mul_zero, sub_zero, sum_nSolitonEigenPhi_eq]

private lemma sum_solitonMatrixF_mul_deriv_psi_x {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k *
        deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x =
      -((S.v j : ℂ) / 2) -
        (Complex.I / 2) * ∑ k : Fin N,
          (S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) j k * nSolitonEigenPsiPlus S x t k -
        ∑ k : Fin N, nSolitonEigenPsiPlus S x t k := by
  have h := sum_solitonMatrixF_mul_deriv_x_of_const hS
    (v := fun y k ↦ nSolitonEigenPsiPlus S y t k) (c := Complex.I)
    (fun k ↦ (contDiff_nSolitonEigenPsiPlus_x hS t k).differentiable (by decide) x)
    (fun y ↦ nSolitonEigenPsiPlus_linear_system hS y t j)
  rw [h]; linear_combination (1 / 2 : ℂ) * (S.v j : ℂ) * Complex.I_sq

private lemma sum_solitonMatrixF_mul_deriv_psi_t {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k *
        deriv (fun s : ℝ ↦ nSolitonEigenPsiPlus S x s k) t =
      (S.v j : ℂ) ^ 2 / 4 +
        (Complex.I / 4) * ∑ k : Fin N,
          (S.v k : ℂ) ^ 2 * solitonMatrixF S (x : ℂ) (t : ℂ) j k *
            nSolitonEigenPsiPlus S x t k +
        ((S.v j : ℂ) / 2) * ∑ k : Fin N, nSolitonEigenPsiPlus S x t k +
        (1 / 2 : ℂ) * ∑ k : Fin N, (S.v k : ℂ) * nSolitonEigenPsiPlus S x t k := by
  have h := sum_solitonMatrixF_mul_deriv_t_of_const hS
    (v := fun s k ↦ nSolitonEigenPsiPlus S x s k) (c := Complex.I)
    (fun k ↦ (contDiff_nSolitonEigenPsiPlus_t hS x k).differentiable (by decide) t)
    (fun s ↦ nSolitonEigenPsiPlus_linear_system hS x s j)
  rw [h]; linear_combination -(1 / 4 : ℂ) * (S.v j : ℂ) ^ 2 * Complex.I_sq

/-- First eigenvalue PDE `(4.26)` of Proposition 4.4:
`{\rm i}\phi_{j,x} + \lambda_j \phi_j + u \psi_j^+ = 0` with `\lambda_j = -v_j / 2`. -/
theorem prop4_4_eq_4_26 {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    linearEq13 (-(S.v j : ℂ) / 2) (nSolitonSol S (x : ℂ) (t : ℂ))
      (nSolitonEigenPsiPlus S x t j) (nSolitonEigenPhi S x t j)
      (deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t j) x) = 0 := by
  refine mulVec_eq_zero_of_solitonMatrixF hS x t
    (fun k ↦ linearEq13 (-(S.v k : ℂ) / 2) (nSolitonSol S (x : ℂ) (t : ℂ))
      (nSolitonEigenPsiPlus S x t k) (nSolitonEigenPhi S x t k)
      (deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x)) (fun i ↦ ?_) j
  simp only [linearEq13_apply, mul_add, Finset.sum_add_distrib]
  have h1 :
      (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k *
        (Complex.I * deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x)) =
      Complex.I * ∑ k : Fin N,
        solitonMatrixF S (x : ℂ) (t : ℂ) i k * deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 :
      (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k *
        (-(S.v k : ℂ) / 2 * nSolitonEigenPhi S x t k)) =
      -(1 / 2 : ℂ) * ∑ k : Fin N,
        (S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) i k * nSolitonEigenPhi S x t k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 :
      (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k *
        (nSolitonSol S (x : ℂ) (t : ℂ) * nSolitonEigenPsiPlus S x t k)) =
      nSolitonSol S (x : ℂ) (t : ℂ) *
        ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k * nSolitonEigenPsiPlus S x t k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h3, sum_solitonMatrixF_mul_deriv_phi_x hS x t i,
    nSolitonEigenPsiPlus_linear_system hS x t i]
  ring_nf; simp only [Complex.I_sq]; ring

private lemma deriv_nSolitonEigenPhi_x_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (k : Fin N) :
    deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x =
      Complex.I * (-((S.v k : ℂ) / 2) * nSolitonEigenPhi S x t k +
        nSolitonSol S (x : ℂ) (t : ℂ) * nSolitonEigenPsiPlus S x t k) := by
  have h := prop4_4_eq_4_26 hS x t k
  simp only [linearEq13_apply] at h
  have hmul :
      Complex.I * (Complex.I * deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x +
        -(S.v k : ℂ) / 2 * nSolitonEigenPhi S x t k +
        nSolitonSol S (x : ℂ) (t : ℂ) * nSolitonEigenPsiPlus S x t k) = 0 := by rw [h, mul_zero]
  linear_combination -hmul + deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x * Complex.I_sq

private lemma deriv_nSolitonEigenPhi_xx_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (k : Fin N) :
    deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPhi S z t k) y) x =
      -((S.v k : ℂ) ^ 2 / 4) * nSolitonEigenPhi S x t k +
        Complex.I * nSolitonSol S (x : ℂ) (t : ℂ) *
          deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x +
        (Complex.I * deriv (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x +
          ((S.v k : ℂ) / 2) * nSolitonSol S (x : ℂ) (t : ℂ)) * nSolitonEigenPsiPlus S x t k := by
  rw [show (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPhi S z t k) y) =
      fun y : ℝ ↦ Complex.I * (-((S.v k : ℂ) / 2) * nSolitonEigenPhi S y t k +
        nSolitonSol S (y : ℂ) (t : ℂ) * nSolitonEigenPsiPlus S y t k) from
    funext fun y ↦ deriv_nSolitonEigenPhi_x_eq hS y t k]
  have hd_phi := ((contDiff_nSolitonEigenPhi_x hS t k).differentiable (by decide) x).hasDerivAt
  have hd_u := ((contDiff_nSolitonSol_x hS t).differentiable (by decide) x).hasDerivAt
  have hd_psi :=
    ((contDiff_nSolitonEigenPsiPlus_x hS t k).differentiable (by decide) x).hasDerivAt
  have hd := (((hd_phi.const_mul (-((S.v k : ℂ) / 2))).add (hd_u.mul hd_psi)).const_mul
    Complex.I)
  have hdd :
      deriv (fun y : ℝ ↦ Complex.I * (-((S.v k : ℂ) / 2) * nSolitonEigenPhi S y t k +
        nSolitonSol S (y : ℂ) (t : ℂ) * nSolitonEigenPsiPlus S y t k)) x =
      Complex.I * (-((S.v k : ℂ) / 2) * deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x +
        (deriv (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x * nSolitonEigenPsiPlus S x t k +
          nSolitonSol S (x : ℂ) (t : ℂ) *
            deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x)) := by
    simpa only [Pi.add_apply, Pi.mul_apply] using hd.deriv
  rw [hdd, deriv_nSolitonEigenPhi_x_eq hS x t k]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Second eigenvalue PDE `(4.27)` of Proposition 4.4:
`{\rm i}\phi_{j,t} - 2{\rm i}\lambda_j \phi_{j,x} + \phi_{j,xx} - 2{\rm i} u_x \psi_j^+ = 0`
with `\lambda_j = -v_j / 2`. -/
theorem prop4_4_eq_4_27 {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    linearEq15 (-(S.v j : ℂ) / 2) 0 (deriv (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x)
      (nSolitonEigenPsiPlus S x t j) (nSolitonEigenPhi S x t j)
      (deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t j) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPhi S z t j) y) x)
      (deriv (fun s : ℝ ↦ nSolitonEigenPhi S x s j) t) = 0 := by
  have hu_deriv :
      deriv (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x =
        ∑ k : Fin N, deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x := by
    have hd :
        HasDerivAt (fun y : ℝ ↦ ∑ k : Fin N, nSolitonEigenPhi S y t k)
          (∑ k : Fin N, deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x) x :=
      HasDerivAt.fun_sum fun k _ ↦
        ((contDiff_nSolitonEigenPhi_x hS t k).differentiable (by decide) x).hasDerivAt
    rw [show (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) =
        fun y : ℝ ↦ ∑ k : Fin N, nSolitonEigenPhi S y t k from
      funext fun y ↦ (sum_nSolitonEigenPhi_eq S y t).symm, hd.deriv]
  refine mulVec_eq_zero_of_solitonMatrixF hS x t
    (fun k ↦ linearEq15 (-(S.v k : ℂ) / 2) 0
      (deriv (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x)
      (nSolitonEigenPsiPlus S x t k) (nSolitonEigenPhi S x t k)
      (deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPhi S z t k) y) x)
      (deriv (fun s : ℝ ↦ nSolitonEigenPhi S x s k) t)) (fun i ↦ ?_) j
  have hterm (k : Fin N) :
      linearEq15 (-(S.v k : ℂ) / 2) 0 (deriv (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x)
        (nSolitonEigenPsiPlus S x t k) (nSolitonEigenPhi S x t k)
        (deriv (fun y : ℝ ↦ nSolitonEigenPhi S y t k) x)
        (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPhi S z t k) y) x)
        (deriv (fun s : ℝ ↦ nSolitonEigenPhi S x s k) t) =
      Complex.I * deriv (fun s : ℝ ↦ nSolitonEigenPhi S x s k) t +
        ((S.v k : ℂ) ^ 2 / 4) * nSolitonEigenPhi S x t k +
        Complex.I * nSolitonSol S (x : ℂ) (t : ℂ) *
          deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x -
        (Complex.I * deriv (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x +
          ((S.v k : ℂ) / 2) * nSolitonSol S (x : ℂ) (t : ℂ)) * nSolitonEigenPsiPlus S x t k := by
    simp only [linearEq15_apply, deriv_nSolitonEigenPhi_x_eq hS x t k,
      deriv_nSolitonEigenPhi_xx_eq hS x t k]
    ring_nf; simp only [Complex.I_sq]; ring
  simp_rw [hterm]
  have hsum_expand :
      (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k *
        (Complex.I * deriv (fun s : ℝ ↦ nSolitonEigenPhi S x s k) t +
          ((S.v k : ℂ) ^ 2 / 4) * nSolitonEigenPhi S x t k +
          Complex.I * nSolitonSol S (x : ℂ) (t : ℂ) *
            deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x -
          (Complex.I * deriv (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x +
            ((S.v k : ℂ) / 2) * nSolitonSol S (x : ℂ) (t : ℂ)) * nSolitonEigenPsiPlus S x t k)) =
      Complex.I * (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k *
          deriv (fun s : ℝ ↦ nSolitonEigenPhi S x s k) t) +
        (1 / 4 : ℂ) * (∑ k : Fin N, (S.v k : ℂ) ^ 2 *
          solitonMatrixF S (x : ℂ) (t : ℂ) i k * nSolitonEigenPhi S x t k) +
        Complex.I * nSolitonSol S (x : ℂ) (t : ℂ) *
          (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k *
            deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x) -
        Complex.I * deriv (fun y : ℝ ↦ nSolitonSol S (y : ℂ) (t : ℂ)) x *
          (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k * nSolitonEigenPsiPlus S x t k) -
        (1 / 2 : ℂ) * nSolitonSol S (x : ℂ) (t : ℂ) *
          (∑ k : Fin N, (S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) i k *
            nSolitonEigenPsiPlus S x t k) := by
    simp only [mul_add, mul_sub, add_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_expand, sum_solitonMatrixF_mul_deriv_phi_t hS x t i,
    sum_solitonMatrixF_mul_deriv_psi_x hS x t i, nSolitonEigenPsiPlus_linear_system hS x t i,
    hu_deriv]
  simp_rw [deriv_nSolitonEigenPhi_x_eq hS x t]
  have hux_clean :
      (∑ k : Fin N, Complex.I * (-((S.v k : ℂ) / 2) * nSolitonEigenPhi S x t k +
        nSolitonSol S (x : ℂ) (t : ℂ) * nSolitonEigenPsiPlus S x t k)) =
      -(Complex.I / 2) * ∑ k : Fin N, (S.v k : ℂ) * nSolitonEigenPhi S x t k +
        Complex.I * nSolitonSol S (x : ℂ) (t : ℂ) * ∑ k : Fin N, nSolitonEigenPsiPlus S x t k := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  rw [hux_clean]; ring_nf
  simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

private lemma sum_solitonMatrixF_mul_deriv_psi_xx {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) (j : Fin N) :
    ∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k *
        deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t k) y) x =
      -2 * ∑ k : Fin N, deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x +
        Complex.I * (S.v j : ℂ) *
          (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k *
            deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x) -
        Complex.I * ∑ k : Fin N, (S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) j k *
          deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x := by
  have hd_term (k : Fin N) :
      HasDerivAt
        (fun y : ℝ ↦
          (if j = k then (1 : ℂ) else 0) * nSolitonEigenPsiPlus S y t k +
            solitonMatrixF S (y : ℂ) (t : ℂ) j k *
              deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t k) y)
        (2 * (if j = k then (1 : ℂ) else 0) *
            deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x +
          solitonMatrixF S (x : ℂ) (t : ℂ) j k *
            deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t k) y) x) x := by
    have hpsi1 :=
      ((contDiff_nSolitonEigenPsiPlus_x hS t k).differentiable (by decide) x).hasDerivAt
    have hcd2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1)
        (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) :=
      (contDiff_nSolitonEigenPsiPlus_x hS t k).of_le le_top
    have hpsi2 :
        HasDerivAt (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t k) y)
          (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t k) y) x) x :=
      (hcd2.deriv'.differentiable one_ne_zero x).hasDerivAt
    convert (hpsi1.const_mul (if j = k then (1 : ℂ) else 0)).add
      ((hasDerivAt_solitonMatrixF_entry_x S j k x t).mul hpsi2) using 1
    ring
  have hfn_zero :
      (fun y : ℝ ↦ ∑ k : Fin N,
        ((if j = k then (1 : ℂ) else 0) * nSolitonEigenPsiPlus S y t k +
          solitonMatrixF S (y : ℂ) (t : ℂ) j k *
            deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t k) y)) = fun _ : ℝ ↦ (0 : ℂ) := by
    ext y
    have hdy :
        HasDerivAt (fun z : ℝ ↦ ∑ k : Fin N,
            solitonMatrixF S (z : ℂ) (t : ℂ) j k * nSolitonEigenPsiPlus S z t k)
          (∑ k : Fin N, ((if j = k then (1 : ℂ) else 0) * nSolitonEigenPsiPlus S y t k +
            solitonMatrixF S (y : ℂ) (t : ℂ) j k *
              deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t k) y)) y :=
      HasDerivAt.fun_sum fun k _ ↦
        (hasDerivAt_solitonMatrixF_entry_x S j k y t).mul
          ((contDiff_nSolitonEigenPsiPlus_x hS t k).differentiable (by decide) y).hasDerivAt
    exact (hdy.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq
      (funext fun z ↦ nSolitonEigenPsiPlus_linear_system hS z t j).symm)).unique
      (hasDerivAt_const y Complex.I)
  have hsum_zero := ((HasDerivAt.fun_sum fun k _ ↦ hd_term k).congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq hfn_zero.symm)).unique (hasDerivAt_const x (0 : ℂ))
  simp only [Finset.sum_add_distrib] at hsum_zero
  have hdelta :
      (∑ k : Fin N, 2 * (if j = k then (1 : ℂ) else 0) *
        deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x) =
      2 * ∑ k : Fin N, deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x -
        Complex.I * (S.v j : ℂ) *
          (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) j k *
            deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x) +
        Complex.I * ∑ k : Fin N, (S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) j k *
          deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x := by
    calc ∑ k : Fin N, 2 * (if j = k then (1 : ℂ) else 0) *
            deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x
        = ∑ k : Fin N, (2 * deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x -
            Complex.I * (S.v j : ℂ) * (solitonMatrixF S (x : ℂ) (t : ℂ) j k *
              deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x) +
            Complex.I * ((S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) j k *
              deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [soliton_delta_split hS x t j k]; ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hdelta] at hsum_zero; linear_combination hsum_zero

private lemma sum_deriv_nSolitonEigenPsiPlus_x_eq {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) (x t : ℝ) :
    ∑ k : Fin N, deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x =
      Complex.I * deriv (fun y : ℝ ↦
        deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)) x := by
  have hfn :
      (fun y : ℝ ↦ ∑ k : Fin N, nSolitonEigenPsiPlus S y t k) =
        fun y : ℝ ↦ Complex.I * (deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)) :=
    funext fun y ↦ by rw [sum_nSolitonEigenPsiPlus_eq hS y t, mul_div_assoc]
  have hd_lhs :
      HasDerivAt (fun y : ℝ ↦ ∑ k : Fin N, nSolitonEigenPsiPlus S y t k)
        (∑ k : Fin N, deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x) x :=
    HasDerivAt.fun_sum fun k _ ↦
      ((contDiff_nSolitonEigenPsiPlus_x hS t k).differentiable (by decide) x).hasDerivAt
  have hd_rhs :
      HasDerivAt
        (fun y : ℝ ↦ Complex.I * (deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)))
        (Complex.I * deriv (fun y : ℝ ↦
          deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
            solitonTauF S (y : ℂ) (t : ℂ)) x) x := by
    have hcd2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1)
        (fun y : ℝ ↦ solitonTauF S (y : ℂ) (t : ℂ)) :=
      (contDiff_solitonTauF_x S t).of_le le_top
    have hcd_q : ContDiff ℝ 1 (fun y : ℝ ↦
        deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)) := by
      simpa [div_eq_mul_inv] using hcd2.deriv'.mul
        (((contDiff_solitonTauF_x S t).of_le le_top).inv fun y ↦ solitonTauF_ne_zero hS y t)
    exact (hcd_q.differentiable one_ne_zero x).hasDerivAt.const_mul Complex.I
  exact (hd_lhs.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfn.symm)).unique hd_rhs

/-- Third eigenvalue PDE `(4.28)` of Proposition 4.4:
`{\rm i}\psi^+_{j,t} - 2{\rm i}\lambda_j \psi^+_{j,x} + \psi^+_{j,xx}
  - {\rm i}[(1 - {\rm i}H)(|u|^2)_x]\psi_j^+ = 0` with `\lambda_j = -v_j / 2`, given the
analyticity Hilbert identity for `(1 - {\rm i}H)(|u|^2)_x`. -/
theorem prop4_4_eq_4_28_of_hilbert {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {hPlus : ℂ} {x t : ℝ}
    (hhPlus : hPlus = 2 * Complex.I * deriv (fun y : ℝ ↦
      deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
        solitonTauF S (y : ℂ) (t : ℂ)) x)
    (j : Fin N) :
    linearEq16Plus (-(S.v j : ℂ) / 2) 0 hPlus (nSolitonEigenPsiPlus S x t j)
      (deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t j) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t j) y) x)
      (deriv (fun s : ℝ ↦ nSolitonEigenPsiPlus S x s j) t) = 0 := by
  refine mulVec_eq_zero_of_solitonMatrixF hS x t
    (fun k ↦ linearEq16Plus (-(S.v k : ℂ) / 2) 0 hPlus (nSolitonEigenPsiPlus S x t k)
      (deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t k) y) x)
      (deriv (fun s : ℝ ↦ nSolitonEigenPsiPlus S x s k) t)) (fun i ↦ ?_) j
  simp only [linearEq16Plus_apply, mul_zero, sub_zero]
  have hsplit :
      (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k *
        (Complex.I * deriv (fun s : ℝ ↦ nSolitonEigenPsiPlus S x s k) t -
          2 * Complex.I * (-(S.v k : ℂ) / 2) *
            deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x +
          deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t k) y) x -
          Complex.I * hPlus * nSolitonEigenPsiPlus S x t k)) =
      Complex.I * (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k *
          deriv (fun s : ℝ ↦ nSolitonEigenPsiPlus S x s k) t) +
        Complex.I * (∑ k : Fin N, (S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) i k *
          deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t k) x) +
        (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k *
          deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t k) y) x) -
        Complex.I * hPlus *
          (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k * nSolitonEigenPsiPlus S x t k) := by
    simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsq_id :
      ∑ k : Fin N, ((S.v i : ℂ) - (S.v k : ℂ)) ^ 2 * solitonMatrixF S (x : ℂ) (t : ℂ) i k *
          nSolitonEigenPsiPlus S x t k =
        -2 * Complex.I * ∑ k : Fin N, ((S.v i : ℂ) - (S.v k : ℂ)) *
          nSolitonEigenPsiPlus S x t k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp
    · have hvn : ((S.v i - S.v k : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hS.v_sub_v_ne_zero hik)
      simp only [solitonMatrixF_apply, hik, ↓reduceIte]; push_cast at hvn ⊢; field_simp [hvn]
  have hsq_exp :
      ∑ k : Fin N, ((S.v i : ℂ) - (S.v k : ℂ)) ^ 2 * solitonMatrixF S (x : ℂ) (t : ℂ) i k *
          nSolitonEigenPsiPlus S x t k =
        (S.v i : ℂ) ^ 2 * (∑ k : Fin N, solitonMatrixF S (x : ℂ) (t : ℂ) i k *
            nSolitonEigenPsiPlus S x t k) -
          2 * (S.v i : ℂ) * (∑ k : Fin N, (S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) i k *
            nSolitonEigenPsiPlus S x t k) +
          ∑ k : Fin N, (S.v k : ℂ) ^ 2 * solitonMatrixF S (x : ℂ) (t : ℂ) i k *
            nSolitonEigenPsiPlus S x t k := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hdiff_id :
      -2 * Complex.I * ∑ k : Fin N, ((S.v i : ℂ) - (S.v k : ℂ)) *
          nSolitonEigenPsiPlus S x t k =
        -2 * Complex.I * (S.v i : ℂ) * ∑ k : Fin N, nSolitonEigenPsiPlus S x t k +
          2 * Complex.I * ∑ k : Fin N, (S.v k : ℂ) * nSolitonEigenPsiPlus S x t k := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlin := nSolitonEigenPsiPlus_linear_system hS x t i
  rw [hsq_exp, hlin, hdiff_id] at hsq_id
  have hS2 :
      ∑ k : Fin N, (S.v k : ℂ) ^ 2 * solitonMatrixF S (x : ℂ) (t : ℂ) i k *
          nSolitonEigenPsiPlus S x t k =
        -(S.v i : ℂ) ^ 2 * Complex.I +
          2 * (S.v i : ℂ) * ∑ k : Fin N, (S.v k : ℂ) * solitonMatrixF S (x : ℂ) (t : ℂ) i k *
            nSolitonEigenPsiPlus S x t k -
          2 * Complex.I * (S.v i : ℂ) * ∑ k : Fin N, nSolitonEigenPsiPlus S x t k +
          2 * Complex.I * ∑ k : Fin N, (S.v k : ℂ) * nSolitonEigenPsiPlus S x t k := by
    linear_combination hsq_id
  rw [hsplit, sum_solitonMatrixF_mul_deriv_psi_t hS x t i,
    sum_solitonMatrixF_mul_deriv_psi_xx hS x t i, hlin,
    sum_solitonMatrixF_mul_deriv_psi_x hS x t i, sum_deriv_nSolitonEigenPsiPlus_x_eq hS x t,
    hhPlus, hS2]
  ring_nf; simp only [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]; ring

/-- Operator-form Hilbert-transform eigenvalue PDE `(4.28)` with `(1 - {\rm i}H)(|u|^2)_x`. -/
theorem prop4_4_eq_4_28_of_hilbert_operator {N : ℕ} [NeZero N] {S : SolitonParams N}
    (hS : IsAdmissibleSolitonParams S) {H : (ℝ → ℂ) → (ℝ → ℂ)} {x t : ℝ}
    (hH : deriv (fun y : ℝ ↦ (Complex.normSq (nSolitonSol S (y : ℂ) (t : ℂ)) : ℂ)) x -
        Complex.I * H (fun y ↦ deriv (fun z : ℝ ↦
          (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y) x =
      2 * Complex.I * deriv (fun y : ℝ ↦
        deriv (fun z : ℝ ↦ solitonTauF S (z : ℂ) (t : ℂ)) y /
          solitonTauF S (y : ℂ) (t : ℂ)) x)
    (j : Fin N) :
    linearEq16Plus (-(S.v j : ℂ) / 2) 0
      (deriv (fun y : ℝ ↦ (Complex.normSq (nSolitonSol S (y : ℂ) (t : ℂ)) : ℂ)) x -
        Complex.I * H (fun y ↦ deriv (fun z : ℝ ↦
          (Complex.normSq (nSolitonSol S (z : ℂ) (t : ℂ)) : ℂ)) y) x)
      (nSolitonEigenPsiPlus S x t j)
      (deriv (fun y : ℝ ↦ nSolitonEigenPsiPlus S y t j) x)
      (deriv (fun y : ℝ ↦ deriv (fun z : ℝ ↦ nSolitonEigenPsiPlus S z t j) y) x)
      (deriv (fun s : ℝ ↦ nSolitonEigenPsiPlus S x s j) t) = 0 :=
  prop4_4_eq_4_28_of_hilbert hS hH j

end

end

end Papers.arxiv_2302_05108
