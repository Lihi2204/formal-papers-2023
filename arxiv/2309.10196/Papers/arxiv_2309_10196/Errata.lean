module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir R. Ghorpade, Rati Ludhani, "On the
   Minimum Distance, Minimum Weight Codewords, and the Dimension of Projective Reed-Muller
   Codes", arXiv:2309.10196 (v2), https://arxiv.org/abs/2309.10196, DOI:
   https://doi.org/10.3934/amc.2023035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10196.Enumeration
public import Papers.arxiv_2309_10196.Dimension

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples and Joint Non-Vacuity Benchmark

Formalizes genuine-carrier counterexamples to statement/formula discrepancies in Sudhir R.
Ghorpade and Rati Ludhani, *"On the Minimum Distance, Minimum Weight Codewords, and the Dimension
of Projective Reed-Muller Codes"* (`arXiv:2309.10196v2`), together with a concrete joint
non-vacuity benchmark on $\mathrm{PRM}_3(4, 2)$ over $\mathbb{Z}/3\mathbb{Z}$, under standard Lean
axioms.

## Main declarations

- **Counterexamples to Lemma 3.1 (`lem:newlem3`)**:
  `Papers.«arxiv-2309.10196».erratum_lem_newlem3_zmod3` ($\mathbb{F}_3$, $m = 2$, $d = 4$),
  `Papers.«arxiv-2309.10196».erratum_lem_newlem3_zmod2_three` ($\mathbb{F}_2$, $m = 3$, $d = 3$),
  `Papers.«arxiv-2309.10196».erratum_lem_newlem3_zmod2_two` ($\mathbb{F}_2$, $m = 2$, $d = 3$).
- **Counterexample to $|\Gamma| \le d$ in Theorem 3.2 (`maxzero`)**:
  `Papers.«arxiv-2309.10196».erratum_thm_maxzero_gamma_gt_d_zmod3` ($\mathbb{F}_3$, $m = 2$,
  $d = 4$, exhibiting $6 > 4$ hyperplanes contained in $V(G)$ and $|V(G)| = 11$).
- **Counterexamples to fixed-lower-index binomial sums (`main.tex:255, 1601, 1743, 1759, 1854`)**:
  `Papers.«arxiv-2309.10196».erratum_rmDim_fixed_lower_eq_pow`,
  `Papers.«arxiv-2309.10196».erratum_rmDim_fixed_lower_ne_finrank_zmod3`,
  `Papers.«arxiv-2309.10196».erratum_prop65_neg_param_zmod3`,
  `Papers.«arxiv-2309.10196».erratum_rtDim_fixed_lower_eq_projCard`,
  `Papers.«arxiv-2309.10196».erratum_rtDim_fixed_lower_ne_finrank_zmod3`.
- **Joint non-vacuity benchmark**:
  `Papers.«arxiv-2309.10196».joint_nonvacuity_benchmark_zmod3` ($\mathrm{PRM}_3(4, 2)$).
-/

public section

namespace Papers.arxiv_2309_10196

open Finset MvPolynomial ReedMuller TauCeti
open scoped BigOperators LinearAlgebra.Projectivization

/-! ### 1. Counterexamples to Lemma 3.1 (`lem:newlem3`): $V(L) \subseteq V(F)$ without $L \mid F$ -/

private lemma X_eq_monomial' {K : Type*} [CommSemiring K] {k : ℕ} (i : Fin k) :
    (MvPolynomial.X i : MvPolynomial (Fin k) K) =
      MvPolynomial.monomial (Finsupp.single i 1) 1 := by
  rw [← pow_one (MvPolynomial.X i : MvPolynomial (Fin k) K), MvPolynomial.X_pow_eq_monomial]

private lemma X_mul_X_pow_eq_monomial {K : Type*} [CommSemiring K] {k : ℕ}
    (x y : Fin k) (n : ℕ) :
    (MvPolynomial.X x : MvPolynomial (Fin k) K) * MvPolynomial.X y ^ n =
      MvPolynomial.monomial (Finsupp.single x 1 + Finsupp.single y n) 1 := by
  rw [X_eq_monomial', MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

private lemma erratum_lem_newlem3_general (K : Type*) [Field K] [Fintype K] {m : ℕ}
    {a b c : Fin (m + 1)} (hab : a < b) (hbc : b < c) :
    let q := Fintype.card K
    let F : MvPolynomial (Fin (m + 1)) K :=
      MvPolynomial.X b * MvPolynomial.X c ^ q + MvPolynomial.X a * MvPolynomial.X b ^ q
    let L : MvPolynomial (Fin (m + 1)) K := MvPolynomial.X a + MvPolynomial.X c
    F ∈ projReducedSubmodule K (q + 1) m ∧ F ≠ 0 ∧ L.IsHomogeneous 1 ∧ L ≠ 0 ∧
      projZeroFinset L ⊆ projZeroFinset F ∧ ¬ (L ∣ F) := by
  intro q F L
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hac : a < c := lt_trans hab hbc
  let m₁ : Fin (m + 1) →₀ ℕ := Finsupp.single b 1 + Finsupp.single c q
  let m₂ : Fin (m + 1) →₀ ℕ := Finsupp.single a 1 + Finsupp.single b q
  have hF_mon : F = MvPolynomial.monomial m₁ 1 + MvPolynomial.monomial m₂ 1 := by
    simp only [F, X_mul_X_pow_eq_monomial, m₁, m₂]
  have hF_hom : F.IsHomogeneous (q + 1) := by
    have h1 : (MvPolynomial.X (R := K) b * MvPolynomial.X c ^ q).IsHomogeneous (q + 1) := by
      have hcp : (MvPolynomial.X (R := K) c ^ q).IsHomogeneous q := by
        simpa using (MvPolynomial.isHomogeneous_X K c).pow q
      simpa [add_comm] using (MvPolynomial.isHomogeneous_X K b).mul hcp
    have h2 : (MvPolynomial.X (R := K) a * MvPolynomial.X b ^ q).IsHomogeneous (q + 1) := by
      have hbp : (MvPolynomial.X (R := K) b ^ q).IsHomogeneous q := by
        simpa using (MvPolynomial.isHomogeneous_X K b).pow q
      simpa [add_comm] using (MvPolynomial.isHomogeneous_X K a).mul hbp
    exact h1.add h2
  have hF_red : IsProjectivelyReduced F := by
    rw [isProjectivelyReduced_iff]
    intro e he i j hij hej
    rw [hF_mon] at he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h₁ | h₂
    · obtain rfl : e = m₁ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h₁)
      simp only [m₁, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hej ⊢
      have hj : j = b ∨ j = c := by
        by_contra h
        push Not at h
        simp [Ne.symm h.1, Ne.symm h.2] at hej
      rcases hj with hjb | hjc
      · have h1 : b ≠ i := hjb ▸ ne_of_gt hij
        have h2 : c ≠ i := ne_of_gt (lt_trans hij (hjb ▸ hbc))
        simp [h1, h2]
        omega
      · have h2 : c ≠ i := hjc ▸ ne_of_gt hij
        simp [h2]
        split_ifs <;> omega
    · obtain rfl : e = m₂ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h₂)
      simp only [m₂, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hej ⊢
      have hj : j = a ∨ j = b := by
        by_contra h
        push Not at h
        simp [Ne.symm h.1, Ne.symm h.2] at hej
      rcases hj with hja | hjb
      · have h1 : a ≠ i := hja ▸ ne_of_gt hij
        have h2 : b ≠ i := ne_of_gt (lt_trans hij (hja ▸ hab))
        simp [h1, h2]
        omega
      · have h2 : b ≠ i := hjb ▸ ne_of_gt hij
        simp [h2]
        split_ifs <;> omega
  have hm₂₁ : m₂ ≠ m₁ := fun h ↦ by
    have hc := congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f c) h
    simp [m₁, m₂, ne_of_lt hac, ne_of_lt hbc] at hc
    omega
  have hF_ne : F ≠ 0 := fun h0 ↦ by
    have hc : F.coeff m₁ = 1 := by
      change (MvPolynomial.lcoeff K m₁) F = 1
      rw [hF_mon, map_add]
      change (MvPolynomial.monomial m₁ (1 : K)).coeff m₁ +
        (MvPolynomial.monomial m₂ (1 : K)).coeff m₁ = 1
      simp [hm₂₁]
    have hc0 : F.coeff m₁ = 0 := by rw [h0]; exact (MvPolynomial.lcoeff K m₁).map_zero
    exact zero_ne_one (hc0.symm.trans hc)
  have hL_hom : L.IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X K a).add (MvPolynomial.isHomogeneous_X K c)
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hev := congr_arg (MvPolynomial.eval (Pi.single a (1 : K))) h0
    simp [L, ne_of_lt hac] at hev
  have hsub : projZeroFinset L ⊆ projZeroFinset F := by
    intro P hP
    rw [mem_projZeroFinset_iff_eval_normRep hL_hom] at hP
    rw [mem_projZeroFinset_iff_eval_normRep hF_hom]
    simp only [L, map_add, MvPolynomial.eval_X] at hP
    have ha_eq : normRep P a = -normRep P c := eq_neg_of_add_eq_zero_left hP
    simp only [F, map_add, map_mul, map_pow, MvPolynomial.eval_X]
    rw [ha_eq, FiniteField.pow_card, FiniteField.pow_card]
    ring
  have hndvd : ¬ (L ∣ F) := by
    rintro ⟨Q, hQ⟩
    let φ : MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
      MvPolynomial.aeval fun i ↦ if i = a then -MvPolynomial.X c else MvPolynomial.X i
    have hφL : φ L = 0 := by
      simp [φ, L, ne_of_gt hac]
    have hφF : φ F = 0 := by
      rw [hQ, map_mul, hφL, zero_mul]
    have hφF_eq : φ F =
        MvPolynomial.monomial m₁ 1 -
          MvPolynomial.monomial (Finsupp.single c 1 + Finsupp.single b q) 1 := by
      simp only [φ, F, map_add, map_mul, map_pow, MvPolynomial.aeval_X, ↓reduceIte,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hab)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_gt hac))]
      rw [neg_mul, sub_eq_add_neg, X_mul_X_pow_eq_monomial, X_mul_X_pow_eq_monomial]
    have hm₃₁ : Finsupp.single c 1 + Finsupp.single b q ≠ m₁ := fun h ↦ by
      have hc := congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f c) h
      simp [m₁, ne_of_lt hbc] at hc
      omega
    have hc : (φ F).coeff m₁ = 1 := by
      change (MvPolynomial.lcoeff K m₁) (φ F) = 1
      rw [hφF_eq, map_sub]
      change (MvPolynomial.monomial m₁ (1 : K)).coeff m₁ -
        (MvPolynomial.monomial (Finsupp.single c 1 + Finsupp.single b q) (1 : K)).coeff m₁ = 1
      simp [hm₃₁]
    have hc0 : (φ F).coeff m₁ = 0 := by rw [hφF]; exact (MvPolynomial.lcoeff K m₁).map_zero
    exact zero_ne_one (hc0.symm.trans hc)
  exact ⟨mem_projReducedSubmodule_iff.mpr ⟨hF_hom, hF_red⟩, hF_ne, hL_hom, hL_ne, hsub, hndvd⟩

/-- Counterexample to Lemma 3.1 (`lem:newlem3`) over $\mathbb{F}_3$ with $m = 2$, $d = 4$:
$F = X_1 X_2^3 + X_0 X_1^3 \in C_3(4, 2) \setminus \{0\}$ vanishes identically on $V(X_0 + X_2)$,
yet $X_0 + X_2$ does not divide $F$. -/
theorem erratum_lem_newlem3_zmod3 :
    let F : MvPolynomial (Fin 3) (ZMod 3) :=
      MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3
    let L : MvPolynomial (Fin 3) (ZMod 3) := MvPolynomial.X 0 + MvPolynomial.X 2
    F ∈ projReducedSubmodule (ZMod 3) 4 2 ∧ F ≠ 0 ∧ L.IsHomogeneous 1 ∧ L ≠ 0 ∧
      projZeroFinset L ⊆ projZeroFinset F ∧ ¬ (L ∣ F) := by
  simpa [ZMod.card] using
    erratum_lem_newlem3_general (ZMod 3) (m := 2) (a := 0) (b := 1) (c := 2)
      (by decide) (by decide)

/-- Counterexample to Lemma 3.1 (`lem:newlem3`) over $\mathbb{F}_2$ with $m = 3$, $d = 3$:
$F = X_2 X_3^2 + X_1 X_2^2 \in C_2(3, 3) \setminus \{0\}$ vanishes identically on $V(X_1 + X_3)$,
yet $X_1 + X_3$ does not divide $F$. -/
theorem erratum_lem_newlem3_zmod2_three :
    let F : MvPolynomial (Fin 4) (ZMod 2) :=
      MvPolynomial.X 2 * MvPolynomial.X 3 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2
    let L : MvPolynomial (Fin 4) (ZMod 2) := MvPolynomial.X 1 + MvPolynomial.X 3
    F ∈ projReducedSubmodule (ZMod 2) 3 3 ∧ F ≠ 0 ∧ L.IsHomogeneous 1 ∧ L ≠ 0 ∧
      projZeroFinset L ⊆ projZeroFinset F ∧ ¬ (L ∣ F) := by
  simpa [ZMod.card] using
    erratum_lem_newlem3_general (ZMod 2) (m := 3) (a := 1) (b := 2) (c := 3)
      (by decide) (by decide)

/-- Counterexample to Lemma 3.1 (`lem:newlem3`) over $\mathbb{F}_2$ with $m = 2$, $d = 3$:
$F = X_1 X_2^2 + X_0 X_1^2 \in C_2(3, 2) \setminus \{0\}$ vanishes identically on $V(X_0 + X_2)$,
yet $X_0 + X_2$ does not divide $F$. -/
theorem erratum_lem_newlem3_zmod2_two :
    let F : MvPolynomial (Fin 3) (ZMod 2) :=
      MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2
    let L : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 0 + MvPolynomial.X 2
    F ∈ projReducedSubmodule (ZMod 2) 3 2 ∧ F ≠ 0 ∧ L.IsHomogeneous 1 ∧ L ≠ 0 ∧
      projZeroFinset L ⊆ projZeroFinset F ∧ ¬ (L ∣ F) := by
  simpa [ZMod.card] using
    erratum_lem_newlem3_general (ZMod 2) (m := 2) (a := 0) (b := 1) (c := 2)
      (by decide) (by decide)

/-! ### 2. Counterexample to $|\Gamma| \le d$ in Theorem 3.2 (`maxzero`) -/

private noncomputable def erratumForm6 (i : Fin 6) : MvPolynomial (Fin 3) (ZMod 3) :=
  match i.1 with
  | 0 => MvPolynomial.X 2
  | 1 => MvPolynomial.X 1
  | 2 => MvPolynomial.X 0 + MvPolynomial.X 2
  | 3 => MvPolynomial.X 0 + MvPolynomial.X 1
  | 4 => MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 2
  | _ => MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1

private def erratumTestVec (k : Fin 5) : Fin 3 → ZMod 3 :=
  match k.1 with
  | 0 => fun i ↦ if i = 0 then 1 else 0
  | 1 => fun i ↦ if i = 1 then 1 else 0
  | 2 => fun i ↦ if i = 2 then 1 else 0
  | 3 => fun i ↦ if i = 0 then 2 else if i = 2 then 1 else 0
  | _ => fun i ↦ if i = 0 then 2 else if i = 1 then 1 else 0

private lemma erratumTestVec_ne_zero (k : Fin 5) : erratumTestVec k ≠ 0 := by
  fin_cases k <;> intro h0
  · exact one_ne_zero (α := ZMod 3) (by simpa [erratumTestVec] using congr_fun h0 0)
  · exact one_ne_zero (α := ZMod 3) (by simpa [erratumTestVec] using congr_fun h0 1)
  · exact one_ne_zero (α := ZMod 3) (by simpa [erratumTestVec] using congr_fun h0 2)
  · exact one_ne_zero (α := ZMod 3) (by simpa [erratumTestVec] using congr_fun h0 2)
  · exact one_ne_zero (α := ZMod 3) (by simpa [erratumTestVec] using congr_fun h0 1)

private lemma erratumForm6_hom (i : Fin 6) : (erratumForm6 i).IsHomogeneous 1 := by
  fin_cases i <;> simp only [erratumForm6]
  · exact MvPolynomial.isHomogeneous_X _ _
  · exact MvPolynomial.isHomogeneous_X _ _
  · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)
  · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)
  · exact (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_X _ _)
  · exact (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_X _ _)

private lemma erratumForm6_ne_zero (i : Fin 6) : erratumForm6 i ≠ 0 := by
  intro h0
  have hev := congr_arg (MvPolynomial.eval (fun j : Fin 3 ↦ if j = 0 then 0 else (1 : ZMod 3))) h0
  rw [map_zero] at hev
  fin_cases i <;> simp [erratumForm6] at hev

private lemma eval_erratumForm6 (v : Fin 3 → ZMod 3) (i : Fin 6) :
    MvPolynomial.eval v (erratumForm6 i) =
      match i.1 with
      | 0 => v 2
      | 1 => v 1
      | 2 => v 0 + v 2
      | 3 => v 0 + v 1
      | 4 => 2 * v 0 + v 2
      | _ => 2 * v 0 + v 1 := by
  fin_cases i <;> simp [erratumForm6]

/-- Counterexample to the $|\Gamma| \le d$ bound claimed in the proof of Theorem 3.2 (`maxzero`):
over $\mathbb{F}_3$ with $m = 2$, $d = 4$, the polynomial $G = X_0^2 X_1 X_2 - X_1 X_2^3$ belongs to
$C_3(4, 2) \setminus \{0\}$, yet $V(G)$ contains $6 > 4$ distinct hyperplanes of
$\mathbb{P}^2(\mathbb{F}_3)$, namely $V(X_2)$, $V(X_1)$, $V(X_0 + X_2)$, $V(X_0 + X_1)$,
$V(2X_0 + X_2)$, and $V(2X_0 + X_1)$. -/
theorem erratum_thm_maxzero_gamma_gt_d_zmod3 :
    let G : MvPolynomial (Fin 3) (ZMod 3) :=
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2 -
        MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3
    G ∈ projReducedSubmodule (ZMod 3) 4 2 ∧ G ≠ 0 ∧
      #(projZeroFinset G) = 11 ∧
      Nat.card {H : Finset (ℙ (ZMod 3) (Fin 3 → ZMod 3)) //
        H ∈ projHyperplaneFinset (ZMod 3) 2 ∧ H ⊆ projZeroFinset G} = 6 ∧
      4 < Nat.card {H : Finset (ℙ (ZMod 3) (Fin 3 → ZMod 3)) //
        H ∈ projHyperplaneFinset (ZMod 3) 2 ∧ H ⊆ projZeroFinset G} ∧
      ∀ H : Finset (ℙ (ZMod 3) (Fin 3 → ZMod 3)),
        (H ∈ projHyperplaneFinset (ZMod 3) 2 ∧ H ⊆ projZeroFinset G) ↔
          (H = projZeroFinset (MvPolynomial.X 2) ∨
           H = projZeroFinset (MvPolynomial.X 1) ∨
           H = projZeroFinset (MvPolynomial.X 0 + MvPolynomial.X 2) ∨
           H = projZeroFinset (MvPolynomial.X 0 + MvPolynomial.X 1) ∨
           H = projZeroFinset (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 2) ∨
           H = projZeroFinset (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1)) := by
  classical
  intro G
  let Γ := (projHyperplaneFinset (ZMod 3) 2).filter (· ⊆ projZeroFinset G)
  let m₁ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1
  let m₂ : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 3
  have hG_mon : G = MvPolynomial.monomial m₁ 1 - MvPolynomial.monomial m₂ 1 := by
    dsimp only [G, m₁, m₂]
    have ht1 : (MvPolynomial.X (R := ZMod 3) (0 : Fin 3) ^ 2 * MvPolynomial.X 1 *
        MvPolynomial.X 2) =
        MvPolynomial.monomial
          (Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, X_eq_monomial', X_eq_monomial',
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
    rw [ht1, X_mul_X_pow_eq_monomial]
  have hG_hom : G.IsHomogeneous 4 := by
    have h1 : (MvPolynomial.X (R := ZMod 3) (0 : Fin 3) ^ 2 * MvPolynomial.X 1 *
        MvPolynomial.X 2).IsHomogeneous 4 := by
      have h02 : (MvPolynomial.X (R := ZMod 3) (0 : Fin 3) ^ 2).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_X (ZMod 3) 0).pow 2
      exact (h02.mul (MvPolynomial.isHomogeneous_X (ZMod 3) 1)).mul
        (MvPolynomial.isHomogeneous_X (ZMod 3) 2)
    have h2 : (MvPolynomial.X (R := ZMod 3) (1 : Fin 3) * MvPolynomial.X 2 ^ 3).IsHomogeneous
        4 := by
      have h23 : (MvPolynomial.X (R := ZMod 3) (2 : Fin 3) ^ 3).IsHomogeneous 3 := by
        simpa using (MvPolynomial.isHomogeneous_X (ZMod 3) 2).pow 3
      exact (MvPolynomial.isHomogeneous_X (ZMod 3) 1).mul h23
    exact h1.sub h2
  have hG_red : IsProjectivelyReduced G := by
    rw [isProjectivelyReduced_iff]
    intro e he i j hij hej
    rw [hG_mon, sub_eq_add_neg, ← map_neg (MvPolynomial.monomial m₂)] at he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h₁ | h₂
    · obtain rfl : e = m₁ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h₁)
      rw [ZMod.card]
      fin_cases i <;> fin_cases j <;> simp_all [m₁]
    · obtain rfl : e = m₂ := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h₂)
      rw [ZMod.card]
      fin_cases i <;> fin_cases j <;> simp_all [m₂]
  have hm₂₁ : m₂ ≠ m₁ := fun h ↦ by
    have hc := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
    simp [m₁, m₂] at hc
  have hG_ne : G ≠ 0 := fun h0 ↦ by
    have hc : G.coeff m₁ = 1 := by
      change (MvPolynomial.lcoeff (ZMod 3) m₁) G = 1
      rw [hG_mon, map_sub]
      change (MvPolynomial.monomial m₁ (1 : ZMod 3)).coeff m₁ -
        (MvPolynomial.monomial m₂ (1 : ZMod 3)).coeff m₁ = 1
      simp [hm₂₁]
    have hc0 : G.coeff m₁ = 0 := by rw [h0]; exact (MvPolynomial.lcoeff (ZMod 3) m₁).map_zero
    exact zero_ne_one (hc0.symm.trans hc)
  let v₁ : Fin 3 → ZMod 3 := fun i ↦ if i = 0 then 0 else 1
  let v₂ : Fin 3 → ZMod 3 := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 1
  have hv₁ : v₁ ≠ 0 :=
    fun h0 ↦ one_ne_zero (α := ZMod 3) (by simpa [v₁] using congr_fun h0 2)
  have hv₂ : v₂ ≠ 0 :=
    fun h0 ↦ one_ne_zero (α := ZMod 3) (by simpa [v₂] using congr_fun h0 2)
  let P₁ : ℙ (ZMod 3) (Fin 3 → ZMod 3) := Projectivization.mk (ZMod 3) v₁ hv₁
  let P₂ : ℙ (ZMod 3) (Fin 3 → ZMod 3) := Projectivization.mk (ZMod 3) v₂ hv₂
  have hP₁₂ : P₁ ≠ P₂ := fun h ↦ by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) v₁ v₂ hv₁ hv₂).mp h
    have hu2 : (u : ZMod 3) = 1 := by simpa [v₁, v₂] using congr_fun hu 2
    have hu1 : (u : ZMod 3) * 2 = 1 := by simpa [v₁, v₂] using congr_fun hu 1
    rw [hu2, one_mul] at hu1
    exact absurd hu1 (by decide)
  have hVG_iff : ∀ P : ℙ (ZMod 3) (Fin 3 → ZMod 3),
      P ∉ projZeroFinset G ↔ P = P₁ ∨ P = P₂ := by
    intro P
    constructor
    · intro hP
      induction P using Projectivization.ind with | h v hv =>
      rw [mem_projZeroFinset_mk_iff hG_hom hv] at hP
      have hev : v 0 ^ 2 * v 1 * v 2 - v 1 * v 2 ^ 3 ≠ 0 := by
        simpa [G] using hP
      have hpow2 : v 2 ^ 3 = v 2 := by
        simp
      have hfac : v 1 * v 2 * (v 0 ^ 2 - 1) ≠ 0 := by
        have hrew : v 1 * v 2 * (v 0 ^ 2 - 1) = v 0 ^ 2 * v 1 * v 2 - v 1 * v 2 ^ 3 := by
          rw [hpow2]; ring
        rwa [hrew]
      have hv1 : v 1 ≠ 0 := fun h0 ↦ hfac (by simp [h0])
      have hv2 : v 2 ≠ 0 := fun h0 ↦ hfac (by simp [h0])
      have hv0sq : v 0 ^ 2 - 1 ≠ 0 := fun h0 ↦ hfac (by simp [h0])
      have hz3 : ∀ x : ZMod 3, x ^ 2 - 1 ≠ 0 → x = 0 := fun x hx ↦ by
        fin_cases x
        · rfl
        · exact False.elim (hx (by decide))
        · exact False.elim (hx (by decide))
      have hv0 : v 0 = 0 := hz3 (v 0) hv0sq
      let y : ZMod 3 := (v 2)⁻¹ * v 1
      have hy0 : y ≠ 0 := mul_ne_zero (inv_ne_zero hv2) hv1
      let u : (ZMod 3)ˣ := Units.mk0 (v 2) hv2
      have hz3' : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = 2 := fun z hz ↦ by
        fin_cases z
        · exact False.elim (hz rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h_or : y = 1 ∨ y = 2 := hz3' y hy0
      rcases h_or with hy1 | hy2
      · refine Or.inl ((Projectivization.mk_eq_mk_iff' (ZMod 3) v v₁ hv hv₁).mpr ⟨u, ?_⟩)
        have hv12 : v 1 = v 2 := by
          have := congr_arg (v 2 * ·) hy1
          simpa [y, mul_inv_cancel_left₀ hv2] using this
        ext i
        fin_cases i <;> simp [u, v₁, hv0, hv12]
      · refine Or.inr ((Projectivization.mk_eq_mk_iff' (ZMod 3) v v₂ hv hv₂).mpr ⟨u, ?_⟩)
        have hv12 : v 1 = 2 * v 2 := by
          have := congr_arg (v 2 * ·) hy2
          simpa [y, mul_inv_cancel_left₀ hv2, mul_comm (v 2) 2] using this
        ext i
        fin_cases i <;> simp [u, v₂, hv0, hv12]
        ring
    · rintro (rfl | rfl)
      · rw [mem_projZeroFinset_mk_iff hG_hom hv₁]
        simp [G, v₁]
      · rw [mem_projZeroFinset_mk_iff hG_hom hv₂]
        have hev₂ : MvPolynomial.eval v₂ G = v₂ 0 ^ 2 * v₂ 1 * v₂ 2 - v₂ 1 * v₂ 2 ^ 3 := by
          simp [G]
        rw [hev₂]
        dsimp only [v₂]
        decide
  let U := projHyperplaneFinset (ZMod 3) 2
  let A := U.filter (P₁ ∈ ·)
  let B := U.filter (P₂ ∈ ·)
  have hΓ_eq : Γ = U \ (A ∪ B) := by
    ext H
    simp only [Γ, U, A, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hHU, hHsub⟩
      exact ⟨hHU, fun hmem ↦ hmem.elim (fun h1 ↦ (hVG_iff P₁).mpr (Or.inl rfl) (hHsub h1.2))
        (fun h2 ↦ (hVG_iff P₂).mpr (Or.inr rfl) (hHsub h2.2))⟩
    · rintro ⟨hHU, hnot⟩
      refine ⟨hHU, fun P hPH ↦ ?_⟩
      by_contra hPG
      rcases (hVG_iff P).mp hPG with rfl | rfl
      · exact hnot (Or.inl ⟨hHU, hPH⟩)
      · exact hnot (Or.inr ⟨hHU, hPH⟩)
  have hAB_sub : A ∪ B ⊆ U :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hAB_inter : A ∩ B = U.filter (fun H ↦ P₁ ∈ H ∧ P₂ ∈ H) := by
    ext H
    simp only [A, B, Finset.mem_inter, Finset.mem_filter]
    tauto
  have hU_card : #U = 13 := by
    rw [card_projHyperplaneFinset, ZMod.card, projCard_natCast]
    norm_num [Finset.sum_range_succ]
  have hA_card : #A = 4 := by
    rw [card_projHyperplaneFinset_mem (ZMod 3) P₁, ZMod.card,
      show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) from rfl, projCard_natCast]
    norm_num [Finset.sum_range_succ]
  have hB_card : #B = 4 := by
    rw [card_projHyperplaneFinset_mem (ZMod 3) P₂, ZMod.card,
      show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) from rfl, projCard_natCast]
    norm_num [Finset.sum_range_succ]
  have hAB_inter_card : #(A ∩ B) = 1 := by
    rw [hAB_inter, card_projHyperplaneFinset_mem_pair (ZMod 3) hP₁₂, ZMod.card,
      show ((2 : ℕ) : ℤ) - 2 = 0 from rfl, projCard_zero]
  have hAB_card : #(A ∪ B) = 7 := by
    have h1 := Finset.card_union_add_card_inter A B
    have h2 : #(A ∩ B) ≤ #A := Finset.card_le_card Finset.inter_subset_left
    omega
  have hΓ_card : #Γ = 6 := by
    rw [hΓ_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hAB_sub]
    have hle : #(A ∪ B) ≤ #U := Finset.card_le_card hAB_sub
    omega
  let Hvec : Fin 6 → Finset (ℙ (ZMod 3) (Fin 3 → ZMod 3)) := fun i ↦ projZeroFinset (erratumForm6 i)
  have hH_mem : ∀ i : Fin 6, Hvec i ∈ Γ := fun i ↦ by
    have hU : Hvec i ∈ U := mem_projHyperplaneFinset_iff.mpr
      ⟨erratumForm6 i, erratumForm6_ne_zero i, erratumForm6_hom i, rfl⟩
    have hP₁ : P₁ ∉ Hvec i := by
      change P₁ ∉ projZeroFinset (erratumForm6 i)
      rw [mem_projZeroFinset_mk_iff (erratumForm6_hom i) hv₁, eval_erratumForm6]
      dsimp only [v₁]
      fin_cases i <;> decide
    have hP₂ : P₂ ∉ Hvec i := by
      change P₂ ∉ projZeroFinset (erratumForm6 i)
      rw [mem_projZeroFinset_mk_iff (erratumForm6_hom i) hv₂, eval_erratumForm6]
      dsimp only [v₂]
      fin_cases i <;> decide
    rw [hΓ_eq, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨hU, fun h ↦ h.elim (fun h1 ↦ hP₁ (Finset.mem_filter.mp h1).2)
      (fun h2 ↦ hP₂ (Finset.mem_filter.mp h2).2)⟩
  have hH_inj : Function.Injective Hvec := fun i j hij ↦ by
    have hev : ∀ k : Fin 5,
        MvPolynomial.eval (erratumTestVec k) (erratumForm6 i) = 0 ↔
          MvPolynomial.eval (erratumTestVec k) (erratumForm6 j) = 0 := fun k ↦ by
      let Q := Projectivization.mk (ZMod 3) (erratumTestVec k) (erratumTestVec_ne_zero k)
      have hQ : Q ∈ Hvec i ↔ Q ∈ Hvec j := by rw [hij]
      dsimp only [Hvec] at hQ
      rw [mem_projZeroFinset_mk_iff (erratumForm6_hom i) (erratumTestVec_ne_zero k),
        mem_projZeroFinset_mk_iff (erratumForm6_hom j) (erratumTestVec_ne_zero k)] at hQ
      exact hQ
    have h0 := hev 0
    have h1 := hev 1
    have h2 := hev 2
    have h3 := hev 3
    have h4 := hev 4
    rw [eval_erratumForm6, eval_erratumForm6] at h0 h1 h2 h3 h4
    clear hij hev
    revert i j h0 h1 h2 h3 h4
    decide
  have hIm_eq : (Finset.univ : Finset (Fin 6)).image Hvec = Γ := by
    apply Finset.eq_of_subset_of_card_le
    · intro H hH
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
      exact hH_mem i
    · rw [Finset.card_image_of_injective _ hH_inj, Finset.card_univ, Fintype.card_fin, hΓ_card]
  have hΓ_list :
      Γ = {projZeroFinset (MvPolynomial.X 2),
           projZeroFinset (MvPolynomial.X 1),
           projZeroFinset (MvPolynomial.X 0 + MvPolynomial.X 2),
           projZeroFinset (MvPolynomial.X 0 + MvPolynomial.X 1),
           projZeroFinset (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 2),
           projZeroFinset (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 1)} := by
    rw [← hIm_eq, show (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} from by decide]
    simp only [Finset.image_insert, Finset.image_singleton, Hvec, erratumForm6]
    rfl
  have hNatCard :
      Nat.card {H : Finset (ℙ (ZMod 3) (Fin 3 → ZMod 3)) //
        H ∈ projHyperplaneFinset (ZMod 3) 2 ∧ H ⊆ projZeroFinset G} = 6 := by
    let e :
        {H : Finset (ℙ (ZMod 3) (Fin 3 → ZMod 3)) //
          H ∈ projHyperplaneFinset (ZMod 3) 2 ∧ H ⊆ projZeroFinset G} ≃ Γ :=
      ⟨fun H ↦ ⟨H.1, Finset.mem_filter.mpr H.2⟩,
        fun H ↦ ⟨H.1, Finset.mem_filter.mp H.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hΓ_card]
  have hV_eq :
      projZeroFinset G = Finset.univ \ ({P₁, P₂} : Finset (ℙ (ZMod 3) (Fin 3 → ZMod 3))) := by
    ext P
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, ← hVG_iff, not_not]
  have hV_card : #(projZeroFinset G) = 11 := by
    rw [hV_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, fintypeCard_projectivization, ZMod.card, Finset.card_pair hP₁₂,
      projCard_natCast]
    norm_num [Finset.sum_range_succ]
  refine ⟨mem_projReducedSubmodule_iff.mpr ⟨hG_hom, hG_red⟩, hG_ne, hV_card, hNatCard, by omega,
    fun H ↦ ?_⟩
  have hmem : H ∈ Γ ↔ H ∈ projHyperplaneFinset (ZMod 3) 2 ∧ H ⊆ projZeroFinset G :=
    Finset.mem_filter
  rw [← hmem, hΓ_list]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-! ### 3. Counterexamples to fixed-lower-index binomial sums (`main.tex:255, 1601, 1743–1854`) -/

/-- Under the paper's polynomial binomial convention (`main.tex:206-213`), fixing the lower
binomial index to $m$ in the right-hand side of `\eqref{eq:dimRM}` (`main.tex:255`) and in
$\rho_q(\nu, m)$ (`main.tex:1743`) makes the sum equal $q^m$ for all $q, m \in \mathbb{N}$ and
all $\nu \in \mathbb{Z}$. -/
theorem erratum_rmDim_fixed_lower_eq_pow (q m : ℕ) (ν : ℤ) :
    ∑ j ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ j * (m.choose j : ℤ) *
        Combinatorics.intChoose ((m : ℤ) + ν - (j : ℤ) * (q : ℤ)) (m : ℤ) =
      (q : ℤ) ^ m :=
  Combinatorics.sum_alternating_choose_intChoose_eq_pow m q ν

/-- Finite-field counterexamples to the literal fixed-lower-index sums in `\eqref{eq:dimRM}` RHS
(`main.tex:255`) and $\rho_q(\nu, m)$ (`main.tex:1743`) over $\mathbb{F}_3$ within the standing
bounds $1 \le m$ and $0 \le \nu \le m(q - 1)$: at $(m, \nu) = (1, 1)$ the literal expression gives
$3 \ne 2 = \dim \mathrm{RM}_3(1, 1)$, and at $(m, \nu) = (2, 1)$ it gives
$9 \ne 3 = \dim \mathrm{RM}_3(1, 2)$. -/
theorem erratum_rmDim_fixed_lower_ne_finrank_zmod3 :
    (∑ i ∈ Finset.range (1 + 1), (-1 : ℤ) ^ i * ((1 : ℕ).choose i : ℤ) *
      Combinatorics.intChoose ((1 : ℤ) + 1 - (i : ℤ) * 3) (1 : ℤ) = 3 ∧
     rmDimFormula 3 1 1 = 2 ∧
     (Module.finrank (ZMod 3) (TauCeti.reedMullerCode (ZMod 3) 1 1) : ℤ) = 2 ∧
     (3 : ℤ) ≠ 2) ∧
    (∑ i ∈ Finset.range (2 + 1), (-1 : ℤ) ^ i * ((2 : ℕ).choose i : ℤ) *
      Combinatorics.intChoose ((2 : ℤ) + 1 - (i : ℤ) * 3) (2 : ℤ) = 9 ∧
     rmDimFormula 3 1 2 = 3 ∧
     (Module.finrank (ZMod 3) (TauCeti.reedMullerCode (ZMod 3) 1 2) : ℤ) = 3 ∧
     (9 : ℤ) ≠ 3) := by
  have hsum1 :
      ∑ i ∈ Finset.range (1 + 1), (-1 : ℤ) ^ i * ((1 : ℕ).choose i : ℤ) *
        Combinatorics.intChoose ((1 : ℤ) + 1 - (i : ℤ) * 3) (1 : ℤ) = 3 := by
    simpa using erratum_rmDim_fixed_lower_eq_pow 3 1 1
  have hsum2 :
      ∑ i ∈ Finset.range (2 + 1), (-1 : ℤ) ^ i * ((2 : ℕ).choose i : ℤ) *
        Combinatorics.intChoose ((2 : ℤ) + 1 - (i : ℤ) * 3) (2 : ℤ) = 9 := by
    simpa using erratum_rmDim_fixed_lower_eq_pow 3 2 1
  have hdim1 : (Module.finrank (ZMod 3) (TauCeti.reedMullerCode (ZMod 3) 1 1) : ℤ) = 2 := by
    have h := ReedMuller.finrank_reedMullerCode_of_lt_card (ZMod 3) 1
      (r := 1) (by rw [ZMod.card]; decide)
    simpa using congrArg (Nat.cast (R := ℤ)) h
  have hdim2 : (Module.finrank (ZMod 3) (TauCeti.reedMullerCode (ZMod 3) 1 2) : ℤ) = 3 := by
    have h := ReedMuller.finrank_reedMullerCode_of_lt_card (ZMod 3) 2
      (r := 1) (by rw [ZMod.card]; decide)
    simpa using congrArg (Nat.cast (R := ℤ)) h
  have hrho1 : rmDimFormula 3 1 1 = 2 := by
    rw [← ZMod.card 3, rmDimFormula_eq_finrank_reedMullerCode (ZMod 3) 1 1, hdim1]
  have hrho2 : rmDimFormula 3 1 2 = 3 := by
    rw [← ZMod.card 3, rmDimFormula_eq_finrank_reedMullerCode (ZMod 3) 1 2, hdim2]
  exact ⟨⟨hsum1, hrho1, hdim1, by decide⟩, ⟨hsum2, hrho2, hdim2, by decide⟩⟩

/-- Counterexample to the telescoping claim $A(-1, i) = \rho_q(s - q + 1, i) = 0$ in the proof
of Proposition 6.5 (`main.tex:1854`) when $\rho_q$ is read literally as `main.tex:1743`: for
$q = 3$, $s = 0$, $i = 1$ ($\nu = -2$), the literal `main.tex:1743` sum equals $3 \ne 0$, whereas
the signed-lower-index formula `rmDimFormula` satisfies $A(-1, 1) = \rho_3(-2, 1) = 0$. -/
theorem erratum_prop65_neg_param_zmod3 :
    let ν : ℤ := (-1 : ℤ) * ((3 : ℕ) - 1) + 0
    ∑ j ∈ Finset.range (1 + 1), (-1 : ℤ) ^ j * ((1 : ℕ).choose j : ℤ) *
      Combinatorics.intChoose ((1 : ℤ) + ν - (j : ℤ) * 3) (1 : ℤ) = 3 ∧
      (3 : ℤ) ≠ 0 ∧ rmDimFormula 3 ν 1 = 0 := by
  intro ν
  have hsum :
      ∑ j ∈ Finset.range (1 + 1), (-1 : ℤ) ^ j * ((1 : ℕ).choose j : ℤ) *
        Combinatorics.intChoose ((1 : ℤ) + ν - (j : ℤ) * 3) (1 : ℤ) = 3 := by
    simpa using erratum_rmDim_fixed_lower_eq_pow 3 1 ν
  exact ⟨hsum, by decide, rmDimFormula_of_neg 3 (by decide : ν < 0) 1⟩

/-- Under the paper's polynomial binomial convention (`main.tex:206-213`), fixing the lower
binomial index to $i$ in `\eqref{eq:RTdimPRM}` (`main.tex:1601`) and in the middle sum of
`\eqref{eq:deltaq}` (`main.tex:1759`) makes the double sum equal $p_m$ for all $q, m \in \mathbb{N}$
and all $d \in \mathbb{Z}$. -/
theorem erratum_rtDim_fixed_lower_eq_projCard (q m : ℕ) (d : ℤ) :
    ∑ i ∈ Finset.range (m + 1),
      ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ j * (i.choose j : ℤ) *
          Combinatorics.intChoose ((i : ℤ) + d - 1 - (j : ℤ) * (q : ℤ)) (i : ℤ) =
      (projCard q (m : ℤ) : ℤ) := by
  rw [Finset.sum_congr rfl fun i _ ↦ ?_, projCard_natCast]
  · push_cast; rfl
  · have h := Combinatorics.sum_alternating_choose_intChoose_eq_pow i q (d - 1)
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
    congr 2; ring

/-- Finite-field counterexamples to the literal fixed-lower-index sums in `\eqref{eq:RTdimPRM}`
(`main.tex:1601`) and the middle of `\eqref{eq:deltaq}` (`main.tex:1759`) over $\mathbb{F}_3$ within
the standing bounds $1 \le m$ and $1 \le d \le m(q - 1) + 1$: at $(d, m) = (2, 1)$ the literal
expression evaluates to $4 \ne 3 = \dim \mathrm{PRM}_3(2, 1)$, and at $(d, m) = (2, 2)$ it
evaluates to $13 \ne 6 = \dim \mathrm{PRM}_3(2, 2)$. -/
theorem erratum_rtDim_fixed_lower_ne_finrank_zmod3 :
    (∑ i ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ j * (i.choose j : ℤ) *
        Combinatorics.intChoose ((i : ℤ) + 2 - 1 - (j : ℤ) * 3) (i : ℤ) = 4 ∧
     renteriaTapiaGamma 3 2 1 = 3 ∧
     (Module.finrank (ZMod 3) (projectiveReedMullerCode (ZMod 3) 2 1) : ℤ) = 3 ∧
     (4 : ℤ) ≠ 3) ∧
    (∑ i ∈ Finset.range (2 + 1), ∑ j ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ j * (i.choose j : ℤ) *
        Combinatorics.intChoose ((i : ℤ) + 2 - 1 - (j : ℤ) * 3) (i : ℤ) = 13 ∧
     renteriaTapiaGamma 3 2 2 = 6 ∧
     (Module.finrank (ZMod 3) (projectiveReedMullerCode (ZMod 3) 2 2) : ℤ) = 6 ∧
     (13 : ℤ) ≠ 6) := by
  have hsum1 :
      ∑ i ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ j * (i.choose j : ℤ) *
          Combinatorics.intChoose ((i : ℤ) + 2 - 1 - (j : ℤ) * 3) (i : ℤ) = 4 := by
    refine (erratum_rtDim_fixed_lower_eq_projCard 3 1 2).trans ?_
    rw [projCard_natCast]
    norm_num [Finset.sum_range_succ]
  have hsum2 :
      ∑ i ∈ Finset.range (2 + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ j * (i.choose j : ℤ) *
          Combinatorics.intChoose ((i : ℤ) + 2 - 1 - (j : ℤ) * 3) (i : ℤ) = 13 := by
    refine (erratum_rtDim_fixed_lower_eq_projCard 3 2 2).trans ?_
    rw [projCard_natCast]
    norm_num [Finset.sum_range_succ]
  have hgam1 : renteriaTapiaGamma 3 2 1 = 3 := by
    rw [renteriaTapiaGamma_eq_truncated (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [min_eq_right]
  have hgam2 : renteriaTapiaGamma 3 2 2 = 6 := by
    rw [renteriaTapiaGamma_eq_truncated (by decide : 1 ≤ 3) (by decide : 1 ≤ 2) 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [min_eq_right]
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      Combinatorics.intChoose_natCast]
    decide
  have hdim1 : (Module.finrank (ZMod 3) (projectiveReedMullerCode (ZMod 3) 2 1) : ℤ) = 3 := by
    rw [finrank_projectiveReedMullerCode_eq_renteriaTapiaGamma (ZMod 3) (by decide : 1 ≤ 2) 1,
      ZMod.card, hgam1]
  have hdim2 : (Module.finrank (ZMod 3) (projectiveReedMullerCode (ZMod 3) 2 2) : ℤ) = 6 := by
    rw [finrank_projectiveReedMullerCode_eq_renteriaTapiaGamma (ZMod 3) (by decide : 1 ≤ 2) 2,
      ZMod.card, hgam2]
  exact ⟨⟨hsum1, hgam1, hdim1, by decide⟩, ⟨hsum2, hgam2, hdim2, by decide⟩⟩

/-! ### 4. Joint non-vacuity benchmark on $\mathrm{PRM}_3(4, 2)$ -/

/-- Joint non-vacuity benchmark on $\mathrm{PRM}_3(4, 2)$ over $\mathbb{Z}/3\mathbb{Z}$
($m = 2$, $d = 4$, $t = 1$, $s = 1$): simultaneously verifies the ambient length $p_2 = 13$,
dimension $12$, minimum Hamming distance $2$, minimum-weight codeword count $156$, and an
explicit canonical minimum-weight polynomial realizing a minimum-weight codeword. -/
theorem joint_nonvacuity_benchmark_zmod3 :
    projCard (Fintype.card (ZMod 3)) 2 = 13 ∧
      (Module.finrank (ZMod 3) (projectiveReedMullerCode (ZMod 3) 4 2) : ℤ) = 12 ∧
      (projectiveReedMullerCode (ZMod 3) 4 2 :
        Set (ℙ (ZMod 3) (Fin 3 → ZMod 3) → ZMod 3)).hammingMinDist = 2 ∧
      #(minWeightCodewords (ZMod 3) 4 2) = 156 ∧
      ∃ Q : MvPolynomial (Fin 3) (ZMod 3),
        Q.IsHomogeneous 4 ∧
          IsPrmMinWeightPoly (ZMod 3) 2 1 1 Q ∧
          IsMinWeightCodeword (projectiveReedMullerCode (ZMod 3) 4 2) (codeword (ZMod 3) Q) := by
  have hp2 : projCard (Fintype.card (ZMod 3)) 2 = 13 := by
    rw [ZMod.card, projCard_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    norm_num [Finset.sum_range_succ]
  have hdim : (Module.finrank (ZMod 3) (projectiveReedMullerCode (ZMod 3) 4 2) : ℤ) = 12 := by
    rw [finrank_projectiveReedMullerCode_eq_renteriaTapiaGamma (ZMod 3) (by decide : 1 ≤ 4) 2,
      ZMod.card, renteriaTapiaGamma_eq_truncated (by decide : 1 ≤ 3) (by decide : 1 ≤ 4) 2]
    have h0 : min 0 ((4 - 1) / 3) + 1 = 1 := rfl
    have h1 : min 1 ((4 - 1) / 3) + 1 = 1 + 1 := rfl
    have h2 : min 2 ((4 - 1) / 3) + 1 = 1 + 1 := rfl
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, h0, h1, h2]
    simp only [Finset.sum_range_succ]
    have hc : ∀ a b : ℕ, Combinatorics.intChoose (a : ℤ) (b : ℤ) = (a.choose b : ℤ) :=
      Combinatorics.intChoose_natCast
    norm_num
    rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, hc, hc]
    decide
  have hdist :
      (projectiveReedMullerCode (ZMod 3) 4 2 :
        Set (ℙ (ZMod 3) (Fin 3 → ZMod 3) → ZMod 3)).hammingMinDist = 2 := by
    rw [hammingMinDist_projectiveReedMullerCode_eq_minDistFormula (ZMod 3)
      (m := 2) (d := 4) (t := 1) (s := 1) (by decide) (by decide) (by decide) (by decide),
      ZMod.card, ReedMuller.minDistFormula_of_lt (by decide : 1 < 2)]
    norm_num
  have hcnt : #(minWeightCodewords (ZMod 3) 4 2) = 156 := by
    rw [card_minWeightCodewords_eq (ZMod 3) (m := 2) (d := 4) (t := 1) (s := 1)
      (by decide) (by decide) (by decide) (by decide),
      ZMod.card, prmMinWeightCount_pos_eq_div (by decide : 2 ≤ 3) (by decide : 1 < 2)
        (by decide : 0 < 1),
      qBinom_one_right]
    norm_num [Finset.sum_range_succ]
    decide
  let L : Fin 1 → MvPolynomial (Fin 3) (ZMod 3) := fun _ ↦ MvPolynomial.X 0
  let Lt : MvPolynomial (Fin 3) (ZMod 3) := MvPolynomial.X 1
  let Lnext : MvPolynomial (Fin 3) (ZMod 3) := MvPolynomial.X 2
  let ω : Fin 1 → ZMod 3 := fun _ ↦ 0
  let Q := prmMinWeightPoly (ZMod 3) 3 L Lt Lnext ω
  have hX_lin : LinearIndependent (ZMod 3) (Fin.snoc (Fin.snoc L Lt) Lnext) := by
    have hsn : Fin.snoc (Fin.snoc L Lt) Lnext =
        fun i : Fin 3 ↦ (MvPolynomial.X i : MvPolynomial (Fin 3) (ZMod 3)) := by
      ext i
      fin_cases i <;> rfl
    rw [hsn, Fintype.linearIndependent_iff]
    intro α hsum i
    have hev := congr_arg (MvPolynomial.eval (Pi.single i (1 : ZMod 3))) hsum
    simpa [Pi.single_apply] using hev
  have hQ_prm : IsPrmMinWeightPoly (ZMod 3) 2 1 1 Q := by
    rw [isPrmMinWeightPoly_pos_iff (ZMod 3) (by decide : 0 < 1)]
    refine ⟨L, Lt, Lnext, ω, fun _ ↦ MvPolynomial.isHomogeneous_X _ _,
      MvPolynomial.isHomogeneous_X _ _, MvPolynomial.isHomogeneous_X _ _, hX_lin,
      fun _ _ _ ↦ Subsingleton.elim _ _, ?_⟩
    simp only [Q, ZMod.card]
  obtain ⟨hQ_hom, hQ_cw⟩ := isMinWeightCodeword_of_isPrmMinWeightPoly (F := ZMod 3)
    (m := 2) (d := 4) (t := 1) (s := 1) (by decide) (by decide) (by decide) (by decide) hQ_prm
  exact ⟨hp2, hdim, hdist, hcnt, Q, hQ_hom, hQ_prm, hQ_cw⟩

end Papers.arxiv_2309_10196
