module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juemin Lin, Jianchun Wu, "Deciding whether
   a mapping torus is of full rank", arXiv:2306.07602, https://arxiv.org/abs/2306.07602.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SemidirectProduct.LevittMetaftsisPillar
public import Mathlib.Computability.RE
public import Papers.arxiv_2306_07602.Conjugation
public import Papers.arxiv_2306_07602.MinorReduction
public import Papers.arxiv_2306_07602.Preliminaries

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Main Results: Full-Rank Criterion and Decidability of Mapping Torus Rank

This module formalizes the main theorems and corollaries of Juemin Lin and Jianchun Wu,
*Deciding whether a mapping torus is of full rank* (`arXiv:2306.07602`):
- `cor_3_7_minOrbitGen_lt_of_typeH` (Corollary 3.7).
- `thm_3_8_minOrbitGen_eq_dim_iff` and `thm_3_8_rank_eq_full_iff` (Theorem 3.8).
- `thm_1_1_decidable_rank_eq_two` and `thm_1_1_decidable_rank_eq_two_fixed` (Theorem 1.1).
- `thm_1_3_decidable_full_rank_of_three_le`,
  `thm_1_3_exists_computable_decide_full_rank_of_three_le`, `thm_1_3_decidable_full_rank`, and
  `thm_1_3_decidable_full_rank_fixed` (Theorem 1.3).
- `cor_1_4_exists_computable_rank_dim_three` and `cor_1_4_decidable_rank_dim_three`
  (Corollary 1.4).
- Concrete non-degenerate witnesses `witness_thm_3_8_full_and_nonfull`, `witness_cor_3_7`, and
  `witness_lemma_3_6_all_cases`.

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Theorem 1.1, the all-$n$ forms of Theorem 1.3 (via $n = 2$), and Corollary 1.4
use the Levitt–Metaftsis rank-$2$ decidability theorem proved in
`PaperLib.GroupTheory.SemidirectProduct.LevittMetaftsisPillar` (via
`PaperLib.GroupTheory.SemidirectProduct.CompanionDecidability`).
-/

public section

namespace Papers.arxiv_2306_07602

open PaperLib
open scoped Matrix

/-! ### Private helpers for Corollary 3.7 and computability combinators -/

private lemma conj_sub_smul_one {n : ℕ} (X : GL (Fin n) ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (c : ℤ) :
    (X : Matrix (Fin n) (Fin n) ℤ) * (A - c • 1) * (↑X⁻¹ : Matrix (Fin n) (Fin n) ℤ) =
      (X : Matrix (Fin n) (Fin n) ℤ) * A * (↑X⁻¹ : Matrix (Fin n) (Fin n) ℤ) - c • 1 := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma det_dvd_corner_prod {n : ℕ} (hn : 3 ≤ n) (M : Matrix (Fin n) (Fin n) ℤ)
    (hcol0 : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → M i ⟨0, by omega⟩ = 0)
    (hcolLast : ∀ i : Fin n, 1 ≤ i.val → i.val < n - 1 → M i ⟨n - 1, by omega⟩ = 0) :
    M ⟨0, by omega⟩ ⟨0, by omega⟩ * M ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ∣ M.det := by
  let i0 : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hne : i0 ≠ ilast := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [i0, ilast] at hv; omega
  rw [Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  have hprod : M i0 i0 * M ilast ilast ∣ ∏ i : Fin n, M (σ i) i := by
    by_cases h0 : σ i0 = i0
    · by_cases hL : σ ilast = ilast
      · have hmemL : ilast ∈ (Finset.univ : Finset (Fin n)).erase i0 :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ilast⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
          ← Finset.mul_prod_erase _ _ hmemL, ← mul_assoc, h0, hL]
        exact dvd_mul_right _ _
      · have hL0 : σ ilast ≠ i0 := fun heq ↦ hne.symm (σ.injective (heq.trans h0.symm))
        have h1 : 1 ≤ (σ ilast).val := by
          by_contra hlt; exact hL0 (Fin.ext (by simp only [i0]; omega))
        have h2 : (σ ilast).val < n - 1 := by
          by_contra hge; exact hL (Fin.ext (show (σ ilast).val = n - 1 by omega))
        have hz : (∏ i : Fin n, M (σ i) i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ilast) (hcolLast (σ ilast) h1 h2)
        rw [hz]; exact dvd_zero _
    · have hz : (∏ i : Fin n, M (σ i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) (hcol0 (σ i0) h0)
      rw [hz]; exact dvd_zero _
  rw [Units.smul_def, zsmul_eq_mul]; exact dvd_mul_of_dvd_right hprod _

private lemma gcd_top_bottom_eq_one {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ)
    (hgcd : typeHnGcd hn A = 1) (h21 : A ⟨1, by omega⟩ ⟨0, by omega⟩ = 0)
    (hmid : ∀ i : Fin n, 1 ≤ i.val → i.val < n - 1 → A i ⟨n - 1, by omega⟩ = 0) :
    Nat.gcd (A ⟨0, by omega⟩ ⟨n - 1, by omega⟩).natAbs
      (A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩).natAbs = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hdiv : Nat.gcd (A i0 ilast).natAbs (A ilast ilast).natAbs ∣ typeHnGcd hn A := by
    rw [typeHnGcd_def, h21, Int.natAbs_zero, Nat.gcd_zero_left]
    refine Matrix.dvd_vecGcd_iff.mpr fun i ↦ ?_
    by_cases hi0 : i.val = 0
    · rw [show i = i0 from Fin.ext hi0]; exact Nat.gcd_dvd_left _ _
    · by_cases hiL : i.val = n - 1
      · rw [show i = ilast from Fin.ext hiL]; exact Nat.gcd_dvd_right _ _
      · rw [hmid i (by omega) (by omega), Int.natAbs_zero]; exact dvd_zero _
  rw [hgcd] at hdiv; exact Nat.dvd_one.mp hdiv

private lemma modEq_pm_one_of_gcd_eq_one {a b : ℤ}
    (hb : b = 0 ∨ b = 2 ∨ b = -2) (hgcd : Nat.gcd a.natAbs b.natAbs = 1) :
    a ≡ 1 [ZMOD b] ∨ a ≡ -1 [ZMOD b] := by
  rcases hb with rfl | rfl | rfl
  · simp only [Int.natAbs_zero, Nat.gcd_zero_right] at hgcd
    rcases Int.natAbs_eq_iff.mp hgcd with rfl | rfl
    · exact Or.inl Int.ModEq.rfl
    · exact Or.inr Int.ModEq.rfl
  · left; rw [Int.modEq_iff_dvd]
    have hnot : ¬ ((2 : ℤ) ∣ a) := fun h ↦ by
      have h21 : 2 ∣ 1 := hgcd ▸ Nat.dvd_gcd (Int.natCast_dvd.mp h) (dvd_refl 2)
      omega
    omega
  · left; rw [Int.modEq_iff_dvd]
    have hnot : ¬ ((2 : ℤ) ∣ a) := fun h ↦ by
      have h21 : 2 ∣ 1 := hgcd ▸ Nat.dvd_gcd (Int.natCast_dvd.mp h) (by decide)
      omega
    exact ⟨-(1 - a) / 2, by omega⟩

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a ∧ q a := by
  obtain ⟨f, hf, hpf⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, hqg⟩ := ComputablePred.computable_iff.mp hq
  refine ComputablePred.computable_iff.mpr ⟨fun a ↦ f a && g a, Primrec.and.to_comp.comp hf hg, ?_⟩
  funext a; simp only [← congrFun hpf a, ← congrFun hqg a, Bool.and_eq_true]

private lemma computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a ∨ q a := by
  obtain ⟨f, hf, hpf⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, hqg⟩ := ComputablePred.computable_iff.mp hq
  refine ComputablePred.computable_iff.mpr ⟨fun a ↦ f a || g a, Primrec.or.to_comp.comp hf hg, ?_⟩
  funext a; simp only [← congrFun hpf a, ← congrFun hqg a, Bool.or_eq_true]

private lemma getD_zero_toListList {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℤ) :
    ((Matrix.toListList A).getD 0 []).getD 0 0 = A ⟨0, hn⟩ ⟨0, hn⟩ := by
  simp [Matrix.toListList_def, List.getD_eq_getElem?_getD, hn]

/-! ### Section 3: Corollary 3.7 and Theorem 3.8 -/

/-- **Corollary 3.7**: If $H \in GL_n(\mathbb{Z})$ ($n \ge 3$) is of type
$\mathcal{H}$ with $\gcd(H - h_{11} I) = 1$, then $m_H < n$. -/
theorem cor_3_7_minOrbitGen_lt_of_typeH {n : ℕ} (hn : 3 ≤ n) (H : GL (Fin n) ℤ)
    (hH : IsTypeH (H : Matrix (Fin n) (Fin n) ℤ))
    (hgcd : entryGcd ((H : Matrix (Fin n) (Fin n) ℤ) -
      (H : Matrix (Fin n) (Fin n) ℤ) ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) = 1) :
    minOrbitGen (H : Matrix (Fin n) (Fin n) ℤ) < n := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  let Hmat : Matrix (Fin n) (Fin n) ℤ := (H : Matrix (Fin n) (Fin n) ℤ)
  let c : ℤ := Hmat i0 i0
  have hH0 : IsTypeH0 (Hmat - c • 1) := by
    rw [isTypeH0_def, isTypeH_def]
    refine ⟨⟨hn, fun i j hi2 hj0 ↦ ?_⟩, fun i j hi0 hj0 ↦ ?_⟩
    · have hij : i ≠ j := fun h ↦ by subst h; omega
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte,
        smul_zero, sub_zero]
      exact ((isTypeH_def Hmat).mp hH).2 i j hi2 hj0
    · rw [show i = i0 from Fin.ext hi0, show j = i0 from Fin.ext hj0]
      simp only [c, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, sub_self]
  obtain ⟨H'', hconj, hHn⟩ := prop_3_5_exists_conj_typeHn (Hmat - c • 1) hH0 hgcd
  rw [← lemma_2_2_minOrbitGen_sub_smul_one Hmat c, lemma_2_4_minOrbitGen_conj hconj]
  obtain ⟨X, hH''_eq⟩ := (isIntegrallyConjugate_def (Hmat - c • 1) H'').mp hconj
  let H' : Matrix (Fin n) (Fin n) ℤ :=
    (X : Matrix (Fin n) (Fin n) ℤ) * Hmat * (↑X⁻¹ : Matrix (Fin n) (Fin n) ℤ)
  have hH''_sub : H'' = H' - c • 1 := by rw [hH''_eq, conj_sub_smul_one]
  by_cases h21 : H'' i1 i0 ≠ 0
  · exact lemma_3_6_minOrbitGen_lt_of_typeHn hn H'' hHn
      (Or.inr (Or.inr ((isTypeHnCondIII_def hn H'').mpr h21)))
  · push Not at h21
    by_cases hmid : ∃ i : Fin n, 1 ≤ i.val ∧ i.val < n - 1 ∧ H'' i ilast ≠ 0
    · exact lemma_3_6_minOrbitGen_lt_of_typeHn hn H'' hHn
        (Or.inr (Or.inl ((isTypeHnCondII_def hn H'').mpr ⟨h21, hmid⟩)))
    · push Not at hmid
      obtain ⟨hH''0, hH''_gcd⟩ := (isTypeHn_iff hn H'').mp hHn
      have hcol0' : ∀ i : Fin n, i ≠ i0 → H' i i0 = 0 := fun i hi ↦ by
        have hH''i0 : H'' i i0 = 0 := by
          rcases Nat.lt_trichotomy i.val 1 with hlt | heq | hgt
          · exact absurd (Fin.ext (by simp only [i0]; omega)) hi
          · rw [show i = i1 from Fin.ext heq]; exact h21
          · exact ((isTypeH_def H'').mp ((isTypeH0_def H'').mp hH''0).1).2 i i0 hgt rfl
        have hsub := congrFun (congrFun hH''_sub i) i0
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hi, ↓reduceIte,
          smul_zero, sub_zero] at hsub
        exact hsub.symm.trans hH''i0
      have hcolLast' : ∀ i : Fin n, 1 ≤ i.val → i.val < n - 1 → H' i ilast = 0 := fun i h1 h2 ↦ by
        have hne : i ≠ ilast := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [ilast] at hv; omega
        have hsub := congrFun (congrFun hH''_sub i) ilast
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte,
          smul_zero, sub_zero] at hsub
        exact hsub.symm.trans (hmid i h1 h2)
      have hdet_unit : IsUnit H'.det := by
        have hdet_eq : H'.det = Hmat.det := by
          dsimp only [H']
          rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul,
            mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
        rw [hdet_eq]; exact (Matrix.isUnit_iff_isUnit_det Hmat).mp H.isUnit
      have hprod_unit : IsUnit (H' i0 i0 * H' ilast ilast) :=
        isUnit_of_dvd_unit (det_dvd_corner_prod hn H' hcol0' hcolLast') hdet_unit
      have h00_pm : H' i0 i0 = 1 ∨ H' i0 i0 = -1 :=
        Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left hprod_unit)
      have hnn_pm : H' ilast ilast = 1 ∨ H' ilast ilast = -1 :=
        Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right hprod_unit)
      have hc_eq : c = H' i0 i0 := by
        have h00_zero : H'' i0 i0 = 0 := ((isTypeH0_def H'').mp hH''0).2 i0 i0 rfl rfl
        have hsub := congrFun (congrFun hH''_sub i0) i0
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one] at hsub
        omega
      have hnn_val : H'' ilast ilast = 0 ∨ H'' ilast ilast = 2 ∨ H'' ilast ilast = -2 := by
        have hsub := congrFun (congrFun hH''_sub ilast) ilast
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one] at hsub
        rcases h00_pm with h1 | h1 <;> rcases hnn_pm with h2 | h2 <;> omega
      have hcondI : IsTypeHnCondI hn H'' := (isTypeHnCondI_def hn H'').mpr
        ⟨h21, hmid, modEq_pm_one_of_gcd_eq_one hnn_val
          (gcd_top_bottom_eq_one hn H'' hH''_gcd h21 hmid)⟩
      exact lemma_3_6_minOrbitGen_lt_of_typeHn hn H'' hHn (Or.inl hcondI)

/-- **Theorem 3.8 (`\label{mthm2}`, orbit-generator form)**: For $A \in GL_n(\mathbb{Z})$ with
$n \ge 3$, $m_A = n$ if and only if $\gcd(A - a_{11} I) \neq 1$. -/
theorem thm_3_8_minOrbitGen_eq_dim_iff {n : ℕ} (hn : 3 ≤ n) (A : GL (Fin n) ℤ) :
    minOrbitGen (A : Matrix (Fin n) (Fin n) ℤ) = n ↔
      entryGcd ((A : Matrix (Fin n) (Fin n) ℤ) -
        (A : Matrix (Fin n) (Fin n) ℤ) ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) ≠ 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let Amat : Matrix (Fin n) (Fin n) ℤ := (A : Matrix (Fin n) (Fin n) ℤ)
  constructor
  · intro hm hgcd
    obtain ⟨Hmat, hconj, hTypeH, h00⟩ := prop_3_2_exists_conj_typeH hn Amat
    obtain ⟨X, hHmat⟩ := (isIntegrallyConjugate_def Amat Hmat).mp hconj
    let H : GL (Fin n) ℤ := X * A * X⁻¹
    have hHval : (H : Matrix (Fin n) (Fin n) ℤ) = Hmat := by simp [H, hHmat, Amat]
    have hgcdH : entryGcd ((H : Matrix (Fin n) (Fin n) ℤ) -
        (H : Matrix (Fin n) (Fin n) ℤ) i0 i0 • 1) = 1 := by
      rw [hHval, h00, hHmat, ← conj_sub_smul_one X Amat (Amat i0 i0),
        lemma_2_6_entryGcd_mul (Amat - Amat i0 i0 • 1) X X⁻¹, hgcd]
    have hlt : minOrbitGen Hmat < n := by
      rw [← hHval]; exact cor_3_7_minOrbitGen_lt_of_typeH hn H (hHval ▸ hTypeH) hgcdH
    rw [← lemma_2_4_minOrbitGen_conj hconj] at hlt
    exact (Nat.ne_of_lt hlt) hm
  · intro hgcd
    rw [← lemma_2_2_minOrbitGen_sub_smul_one Amat (Amat i0 i0)]
    exact lemma_2_5_minOrbitGen_eq_dim_of_entryGcd_ne_one _ hgcd

/-- **Theorem 3.8 (`\label{mthm2}`, mapping-torus rank form)**: For $A \in GL_n(\mathbb{Z})$ with
$n \ge 3$, $\mathrm{rank}(\mathbb{Z}^n \rtimes_A \mathbb{Z}) = n + 1$ if and only if
$\gcd(A - a_{11} I) \neq 1$. -/
theorem thm_3_8_rank_eq_full_iff {n : ℕ} (hn : 3 ≤ n) (A : GL (Fin n) ℤ) :
    Group.rank (mappingTorus A) = n + 1 ↔
      entryGcd ((A : Matrix (Fin n) (Fin n) ℤ) -
        (A : Matrix (Fin n) (Fin n) ℤ) ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) ≠ 1 := by
  rw [lemma_2_3_rank_mappingTorus, Nat.add_right_cancel_iff,
    thm_3_8_minOrbitGen_eq_dim_iff hn A]

/-! ### Section 1: Theorem 1.1, Theorem 1.3, and Corollary 1.4 -/

/-- **Theorem 1.1 (`\label{rk2}`, Levitt–Metaftsis Theorem 1.1, uniform version)**: Deciding
whether a list-encoded matrix belongs to $GL_n(\mathbb{Z})$ with mapping torus rank $2$. -/
theorem thm_1_1_decidable_rank_eq_two :
    ComputablePred fun L : List (List ℤ) ↦
      ∃ (n : ℕ) (g : GL (Fin n) ℤ),
        Matrix.toListList (g : Matrix (Fin n) (Fin n) ℤ) = L ∧
        Group.rank (mappingTorus g) = 2 :=
  FreeByCyclic.levittMetaftsis_computablePred_rank_eq_two

/-- **Theorem 1.1 (`\label{rk2}`, Levitt–Metaftsis Theorem 1.1, fixed-dimension version)**: For
every fixed $n \in \mathbb{N}$, recognizing matrices in $GL_n(\mathbb{Z})$ of mapping torus
rank $2$ is decidable. -/
theorem thm_1_1_decidable_rank_eq_two_fixed (n : ℕ) :
    ComputablePred fun A : Matrix (Fin n) (Fin n) ℤ ↦
      ∃ g : GL (Fin n) ℤ,
        (g : Matrix (Fin n) (Fin n) ℤ) = A ∧
        Group.rank (mappingTorus g) = 2 :=
  FreeByCyclic.computablePred_rank_eq_two_fixed n

/-- **Theorem 1.3 (`\label{mthm}`, dimensions $n \ge 3$)**: For every fixed $n \ge 3$, deciding
whether an $n \times n$ integer matrix belongs to $GL_n(\mathbb{Z})$ and induces a mapping torus
of full rank $n + 1$ is computable (standard Lean axioms only). -/
theorem thm_1_3_decidable_full_rank_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ComputablePred fun A : Matrix (Fin n) (Fin n) ℤ ↦
      ∃ g : GL (Fin n) ℤ, (g : Matrix (Fin n) (Fin n) ℤ) = A ∧
        Group.rank (mappingTorus g) = n + 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  have hEntry00 : Primrec fun A : Matrix (Fin n) (Fin n) ℤ ↦ A i0 i0 :=
    Primrec.fin_app.comp (Primrec.fin_app.comp Primrec.id (Primrec.const i0)) (Primrec.const i0)
  have hGcd : Primrec fun A : Matrix (Fin n) (Fin n) ℤ ↦
      Matrix.listEntryGcd (Matrix.listShiftDiag (Matrix.toListList A) (A i0 i0)) :=
    Matrix.primrec_listEntryGcd.comp
      (Matrix.primrec_listShiftDiag.comp (Matrix.primrec_toListList n n) hEntry00)
  have hPred : PrimrecPred fun A : Matrix (Fin n) (Fin n) ℤ ↦
      IsUnit A.det ∧
        Matrix.listEntryGcd (Matrix.listShiftDiag (Matrix.toListList A) (A i0 i0)) ≠ 1 :=
    (Matrix.primrecPred_isUnit_det n).and (Primrec.eq.comp hGcd (Primrec.const 1)).not
  refine hPred.computablePred.of_eq fun A ↦ ?_
  rw [Matrix.listShiftDiag_toListList, Matrix.listEntryGcd_toListList]
  constructor
  · rintro ⟨hdet, hgcd⟩
    obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
    exact ⟨g, hg, (thm_3_8_rank_eq_full_iff hn g).mpr (by simpa [hg] using hgcd)⟩
  · rintro ⟨g, rfl, hr⟩
    exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp g.isUnit, (thm_3_8_rank_eq_full_iff hn g).mp hr⟩

/-- **Theorem 1.3 (`\label{mthm}`, explicit Boolean decision algorithm for $n \ge 3$)**: For every
fixed $n \ge 3$, there exists a computable Boolean function deciding on $GL_n(\mathbb{Z})$
whether $\mathrm{rank}(\mathbb{Z}^n \rtimes_g \mathbb{Z}) = n + 1$ (standard Lean axioms only). -/
theorem thm_1_3_exists_computable_decide_full_rank_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ f : Matrix (Fin n) (Fin n) ℤ → Bool,
      Computable f ∧
      ∀ g : GL (Fin n) ℤ,
        f (g : Matrix (Fin n) (Fin n) ℤ) = true ↔
          Group.rank (mappingTorus g) = n + 1 := by
  obtain ⟨f, hf, hpf⟩ :=
    ComputablePred.computable_iff.mp (thm_1_3_decidable_full_rank_of_three_le hn)
  refine ⟨f, hf, fun g ↦ ?_⟩
  rw [← congrFun hpf (g : Matrix (Fin n) (Fin n) ℤ)]
  exact ⟨fun ⟨g', hg', hr⟩ ↦ by rwa [← Units.ext hg'], fun hr ↦ ⟨g, rfl, hr⟩⟩

/-- **Theorem 1.3 (`\label{mthm}`, uniform across all dimensions $n$)**: Given a list-encoded
integer matrix $L$, it is decidable whether $L$ encodes $g \in GL_n(\mathbb{Z})$ whose mapping
torus $\mathbb{Z}^n \rtimes_g \mathbb{Z}$ has full rank $n + 1$. -/
theorem thm_1_3_decidable_full_rank :
    ComputablePred fun L : List (List ℤ) ↦
      ∃ (n : ℕ) (g : GL (Fin n) ℤ),
        Matrix.toListList (g : Matrix (Fin n) (Fin n) ℤ) = L ∧
        Group.rank (mappingTorus g) = n + 1 := by
  have hLe1 : ComputablePred fun L : List (List ℤ) ↦ L.length ≤ 1 :=
    (Primrec.nat_le.comp Primrec.list_length (Primrec.const 1)).computablePred
  have hEq2 : ComputablePred fun L : List (List ℤ) ↦ L.length = 2 :=
    (Primrec.eq.comp Primrec.list_length (Primrec.const 2)).computablePred
  have hGe3 : ComputablePred fun L : List (List ℤ) ↦ 3 ≤ L.length :=
    (Primrec.nat_le.comp (Primrec.const 3) Primrec.list_length).computablePred
  have hTopLeft : Primrec fun L : List (List ℤ) ↦ (L.getD 0 []).getD 0 0 :=
    (Primrec.list_getD (0 : ℤ)).comp
      ((Primrec.list_getD ([] : List ℤ)).comp Primrec.id (Primrec.const 0)) (Primrec.const 0)
  have hGcdNe1 : ComputablePred fun L : List (List ℤ) ↦
      Matrix.listEntryGcd (Matrix.listShiftDiag L ((L.getD 0 []).getD 0 0)) ≠ 1 :=
    (Primrec.eq.comp
      (Matrix.primrec_listEntryGcd.comp (Matrix.primrec_listShiftDiag.comp Primrec.id hTopLeft))
      (Primrec.const 1)).not.computablePred
  have hComb := computablePred_and Matrix.primrecPred_isUnimodularList.computablePred
    (computablePred_or hLe1 (computablePred_or
      (computablePred_and hEq2 FreeByCyclic.levittMetaftsis_computablePred_rank_eq_two.not)
      (computablePred_and hGe3 hGcdNe1)))
  refine hComb.of_eq fun L ↦ ⟨?_, ?_⟩
  · rintro ⟨hunim, hcases⟩
    obtain ⟨n, g, rfl⟩ := (Matrix.isUnimodularList_def L).mp hunim
    refine ⟨n, g, rfl, ?_⟩
    rw [Matrix.length_toListList] at hcases
    rcases hcases with h1 | ⟨h2, hne2⟩ | ⟨h3, hgcd⟩
    · interval_cases n
      · exact FreeByCyclic.rank_freeAbelianMappingTorus_finZero g
      · exact FreeByCyclic.rank_freeAbelianMappingTorus_finOne g
    · subst h2
      have hge : 2 ≤ Group.rank (mappingTorus g) :=
        FreeByCyclic.two_le_rank_freeAbelianMappingTorus (by omega) g
      have hle : Group.rank (mappingTorus g) ≤ 3 := FreeByCyclic.rank_freeAbelianMappingTorus_le g
      have hne : Group.rank (mappingTorus g) ≠ 2 := fun h ↦ hne2 ⟨2, g, rfl, h⟩
      omega
    · rw [getD_zero_toListList (by omega), Matrix.listShiftDiag_toListList,
        Matrix.listEntryGcd_toListList] at hgcd
      exact (thm_3_8_rank_eq_full_iff h3 g).mpr hgcd
  · rintro ⟨n, g, rfl, hr⟩
    refine ⟨(Matrix.isUnimodularList_def _).mpr ⟨n, g, rfl⟩, ?_⟩
    rw [Matrix.length_toListList]
    by_cases h1 : n ≤ 1
    · exact Or.inl h1
    · by_cases h2 : n = 2
      · refine Or.inr (Or.inl ⟨h2, ?_⟩)
        rintro ⟨m, h, hL, hr2⟩
        obtain ⟨hm, hheq⟩ := Matrix.toListList_eq_iff_square.mp hL
        subst hm
        have hgh : h = g := Units.ext (eq_of_heq hheq)
        subst hgh; rw [hr] at hr2; omega
      · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
        rw [getD_zero_toListList (by omega), Matrix.listShiftDiag_toListList,
          Matrix.listEntryGcd_toListList]
        exact (thm_3_8_rank_eq_full_iff (by omega) g).mp hr

/-- **Theorem 1.3 (`\label{mthm}`, fixed-dimension version for all $n$)**: For every $n \in
\mathbb{N}$, recognizing matrices in $GL_n(\mathbb{Z})$ whose mapping torus has full rank $n + 1$
is decidable. -/
theorem thm_1_3_decidable_full_rank_fixed (n : ℕ) :
    ComputablePred fun A : Matrix (Fin n) (Fin n) ℤ ↦
      ∃ g : GL (Fin n) ℤ, (g : Matrix (Fin n) (Fin n) ℤ) = A ∧
        Group.rank (mappingTorus g) = n + 1 := by
  obtain ⟨f, hf, hpf⟩ := ComputablePred.computable_iff.mp thm_1_3_decidable_full_rank
  refine ComputablePred.computable_iff.mpr
    ⟨fun A ↦ f (Matrix.toListList A), hf.comp (Matrix.primrec_toListList n n).to_comp, ?_⟩
  funext A
  rw [← congrFun hpf (Matrix.toListList A)]
  refine propext ⟨by rintro ⟨g, rfl, hr⟩; exact ⟨n, g, rfl, hr⟩, ?_⟩
  rintro ⟨m, g, hL, hr⟩
  obtain ⟨hm, hheq⟩ := Matrix.toListList_eq_iff_square.mp hL
  subst hm; exact ⟨g, eq_of_heq hheq, hr⟩

/-- **Corollary 1.4 (computable rank function in dimension $3$)**: There exists a computable
function $f : M_3(\mathbb{Z}) \to \mathbb{N}$ computing $\mathrm{rank}(\mathbb{Z}^3 \rtimes_g
\mathbb{Z})$ for every $g \in GL_3(\mathbb{Z})$. -/
theorem cor_1_4_exists_computable_rank_dim_three :
    ∃ f : Matrix (Fin 3) (Fin 3) ℤ → ℕ, Computable f ∧
      ∀ g : GL (Fin 3) ℤ, f (g : Matrix (Fin 3) (Fin 3) ℤ) = Group.rank (mappingTorus g) := by
  obtain ⟨f₂, hf₂, hspec₂⟩ := FreeByCyclic.exists_computable_decide_rank_eq_two 3
  obtain ⟨f₄, hf₄, hspec₄⟩ :=
    thm_1_3_exists_computable_decide_full_rank_of_three_le (n := 3) (by omega)
  let f : Matrix (Fin 3) (Fin 3) ℤ → ℕ := fun A ↦ cond (f₂ A) 2 (cond (f₄ A) 4 3)
  have hf : Computable f :=
    Computable.cond hf₂ (Computable.const 2)
      (Computable.cond hf₄ (Computable.const 4) (Computable.const 3))
  refine ⟨f, hf, fun g ↦ ?_⟩
  have hge : 2 ≤ Group.rank (mappingTorus g) :=
    FreeByCyclic.two_le_rank_freeAbelianMappingTorus (by omega) g
  have hle : Group.rank (mappingTorus g) ≤ 4 := FreeByCyclic.rank_freeAbelianMappingTorus_le g
  dsimp only [f]
  cases h2 : f₂ (g : Matrix (Fin 3) (Fin 3) ℤ)
  · cases h4 : f₄ (g : Matrix (Fin 3) (Fin 3) ℤ)
    · have hne2 : Group.rank (mappingTorus g) ≠ 2 := fun h ↦ by
        have := (hspec₂ g).mpr h; simp [h2] at this
      have hne4 : Group.rank (mappingTorus g) ≠ 4 := fun h ↦ by
        have := (hspec₄ g).mpr h; simp [h4] at this
      simp only [Bool.cond_false]; omega
    · simp only [Bool.cond_false, Bool.cond_true]; exact ((hspec₄ g).mp h4).symm
  · simp only [Bool.cond_true]; exact ((hspec₂ g).mp h2).symm

/-- **Corollary 1.4 (decidable rank graph in dimension $3$)**: Recognizing pairs $(A, r) \in
M_3(\mathbb{Z}) \times \mathbb{N}$ such that $A \in GL_3(\mathbb{Z})$ and
$\mathrm{rank}(\mathbb{Z}^3 \rtimes_A \mathbb{Z}) = r$ is decidable. -/
theorem cor_1_4_decidable_rank_dim_three :
    ComputablePred fun p : Matrix (Fin 3) (Fin 3) ℤ × ℕ ↦
      ∃ g : GL (Fin 3) ℤ, (g : Matrix (Fin 3) (Fin 3) ℤ) = p.1 ∧
        Group.rank (mappingTorus g) = p.2 := by
  obtain ⟨f, hf, hspec⟩ := cor_1_4_exists_computable_rank_dim_three
  have hDet : ComputablePred fun p : Matrix (Fin 3) (Fin 3) ℤ × ℕ ↦ IsUnit p.1.det :=
    ((Matrix.primrecPred_isUnit_det 3).comp Primrec.fst).computablePred
  have hEq : ComputablePred fun p : Matrix (Fin 3) (Fin 3) ℤ × ℕ ↦ f p.1 = p.2 := by
    refine ComputablePred.computable_iff.mpr
      ⟨fun p ↦ (f p.1 == p.2), Primrec.beq.to_comp.comp (hf.comp Computable.fst) Computable.snd,
        by funext p; simp⟩
  refine (computablePred_and hDet hEq).of_eq fun p ↦ ⟨?_, ?_⟩
  · rintro ⟨hdet, hfeq⟩
    obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det p.1).mpr hdet
    exact ⟨g, hg, by rw [← hspec g, hg, hfeq]⟩
  · rintro ⟨g, hg, hr⟩
    rw [← hg]
    exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp g.isUnit, by rw [hspec g, hr]⟩

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate witnesses for Theorem 3.8 in $GL_3(\mathbb{Z})$: a non-scalar unipotent matrix
achieving full rank ($m_g = 3$, $\mathrm{rank} = 4$) and a cyclic permutation matrix with strictly
smaller rank ($m_g < 3$, $\mathrm{rank} < 4$). -/
theorem witness_thm_3_8_full_and_nonfull :
    (∃ g : GL (Fin 3) ℤ,
      (∀ c : ℤ, (g : Matrix (Fin 3) (Fin 3) ℤ) ≠ c • 1) ∧
      minOrbitGen (g : Matrix (Fin 3) (Fin 3) ℤ) = 3 ∧
      Group.rank (mappingTorus g) = 4) ∧
    (∃ g : GL (Fin 3) ℤ,
      minOrbitGen (g : Matrix (Fin 3) (Fin 3) ℤ) < 3 ∧
      Group.rank (mappingTorus g) < 4) := by
  let A₁ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 0; 0, 1, 0; 0, 0, 1]
  let g₁ : GL (Fin 3) ℤ := ⟨A₁, !![1, -2, 0; 0, 1, 0; 0, 0, 1], by decide, by decide⟩
  let A₂ : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  let g₂ : GL (Fin 3) ℤ := ⟨A₂, !![0, 1, 0; 0, 0, 1; 1, 0, 0], by decide, by decide⟩
  constructor
  · have hgcd₁ : entryGcd (A₁ - A₁ ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) ≠ 1 := fun h1 ↦ by
      have h2 : 2 ∣ entryGcd (A₁ - A₁ ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) :=
        Matrix.dvd_entryGcd_iff.mpr (by decide)
      rw [h1] at h2; omega
    refine ⟨g₁, fun c hc ↦ ?_, (thm_3_8_minOrbitGen_eq_dim_iff (by omega) g₁).mpr hgcd₁,
      (thm_3_8_rank_eq_full_iff (by omega) g₁).mpr hgcd₁⟩
    have h01 := congrFun (congrFun hc 0) 1; simp [g₁, A₁] at h01
  · have h : entryGcd (A₂ - A₂ ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) ∣ 1 := by
      have hd := Matrix.entryGcd_dvd_natAbs (A₂ - A₂ ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) 1 0
      simpa [A₂] using hd
    have hgcd₂ : entryGcd (A₂ - A₂ ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) = 1 := Nat.dvd_one.mp h
    have hne3 : minOrbitGen (g₂ : Matrix (Fin 3) (Fin 3) ℤ) ≠ 3 := fun h3 ↦
      (thm_3_8_minOrbitGen_eq_dim_iff (by omega) g₂).mp h3 hgcd₂
    have hle3 : minOrbitGen (g₂ : Matrix (Fin 3) (Fin 3) ℤ) ≤ 3 := Matrix.minOrbitGen_le _
    refine ⟨g₂, by omega, ?_⟩; rw [lemma_2_3_rank_mappingTorus]; omega

/-- Non-degenerate witness for Corollary 3.7: a concrete unimodular matrix $H \in GL_3(\mathbb{Z})$
of type $\mathcal{H}$ with $\gcd(H - h_{11} I) = 1$ and $m_H < 3$. -/
theorem witness_cor_3_7 :
    ∃ H : GL (Fin 3) ℤ,
      IsTypeH (H : Matrix (Fin 3) (Fin 3) ℤ) ∧
      entryGcd ((H : Matrix (Fin 3) (Fin 3) ℤ) -
        (H : Matrix (Fin 3) (Fin 3) ℤ) ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) = 1 ∧
      minOrbitGen (H : Matrix (Fin 3) (Fin 3) ℤ) < 3 := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 1; 1, 1, 0; 0, 0, 1]
  let H : GL (Fin 3) ℤ := ⟨A, !![1, 0, -1; -1, 1, 1; 0, 0, 1], by decide, by decide⟩
  have hTypeH : IsTypeH (H : Matrix (Fin 3) (Fin 3) ℤ) := (isTypeH_def _).mpr
    ⟨by omega, fun i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp_all [H, A]⟩
  have hgcd : entryGcd ((H : Matrix (Fin 3) (Fin 3) ℤ) -
      (H : Matrix (Fin 3) (Fin 3) ℤ) ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) = 1 :=
    Nat.dvd_one.mp (by
      have hd := Matrix.entryGcd_dvd_natAbs (A - A ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) 1 0
      simpa [H, A] using hd)
  exact ⟨H, hTypeH, hgcd, cor_3_7_minOrbitGen_lt_of_typeH (by omega) H hTypeH hgcd⟩

/-- Non-degenerate witnesses for all three branches of Lemma 3.6 in $M_3(\mathbb{Z})$: concrete
type $\mathcal{H}_3$ matrices satisfying Conditions (I), (II), and (III) respectively, each
with $m_A < 3$. -/
theorem witness_lemma_3_6_all_cases :
    (∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      IsTypeHn A ∧ IsTypeHnCondI (by omega) A ∧ minOrbitGen A < 3) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      IsTypeHn A ∧ IsTypeHnCondII (by omega) A ∧ minOrbitGen A < 3) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      IsTypeHn A ∧ IsTypeHnCondIII (by omega) A ∧ minOrbitGen A < 3) := by
  let M₁ : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 0, 0; 0, 0, 2]
  let M₂ : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
  let M₃ : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  have hHn₁ : IsTypeHn M₁ := (isTypeHn_iff (by omega) M₁).mpr
    ⟨(isTypeH0_def M₁).mpr ⟨(isTypeH_def M₁).mpr
      ⟨by omega, fun i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp_all [M₁]⟩,
      fun i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp_all [M₁]⟩,
      by rw [typeHnGcd_def]; exact Nat.dvd_one.mp ((Nat.gcd_dvd_right _ _).trans (by
        simpa [M₁] using Matrix.vecGcd_dvd_natAbs (fun i : Fin 3 ↦ M₁ i ⟨2, by omega⟩) 0))⟩
  have hC₁ : IsTypeHnCondI (by omega) M₁ := (isTypeHnCondI_def (by omega) M₁).mpr
    ⟨by decide, fun i h1 h2 ↦ by fin_cases i <;> simp_all [M₁], Or.inl (by decide)⟩
  have hHn₂ : IsTypeHn M₂ := (isTypeHn_iff (by omega) M₂).mpr
    ⟨(isTypeH0_def M₂).mpr ⟨(isTypeH_def M₂).mpr
      ⟨by omega, fun i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp_all [M₂]⟩,
      fun i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp_all [M₂]⟩,
      by rw [typeHnGcd_def]; exact Nat.dvd_one.mp ((Nat.gcd_dvd_right _ _).trans (by
        simpa [M₂] using Matrix.vecGcd_dvd_natAbs (fun i : Fin 3 ↦ M₂ i ⟨2, by omega⟩) 1))⟩
  have hC₂ : IsTypeHnCondII (by omega) M₂ := (isTypeHnCondII_def (by omega) M₂).mpr
    ⟨by decide, ⟨1, by omega, by omega, by decide⟩⟩
  have hHn₃ : IsTypeHn M₃ := (isTypeHn_iff (by omega) M₃).mpr
    ⟨(isTypeH0_def M₃).mpr ⟨(isTypeH_def M₃).mpr
      ⟨by omega, fun i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp_all [M₃]⟩,
      fun i j hi hj ↦ by fin_cases i <;> fin_cases j <;> simp_all [M₃]⟩,
      by rw [typeHnGcd_def]; simp [M₃]⟩
  have hC₃ : IsTypeHnCondIII (by omega) M₃ := (isTypeHnCondIII_def (by omega) M₃).mpr (by decide)
  exact ⟨⟨M₁, hHn₁, hC₁, lemma_3_6_minOrbitGen_lt_of_typeHn (by omega) M₁ hHn₁ (Or.inl hC₁)⟩,
    ⟨M₂, hHn₂, hC₂, lemma_3_6_minOrbitGen_lt_of_typeHn (by omega) M₂ hHn₂ (Or.inr (Or.inl hC₂))⟩,
    ⟨M₃, hHn₃, hC₃, lemma_3_6_minOrbitGen_lt_of_typeHn (by omega) M₃ hHn₃ (Or.inr (Or.inr hC₃))⟩⟩

end Papers.arxiv_2306_07602
