module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Embeddings and hyperplanes
   of the Lie incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$", arXiv:2306.17079 (v2),
   https://arxiv.org/abs/2306.17079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17079.MatrixCore
public import Papers.arxiv_2306_17079.MatrixSkeleton

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Column Proportionality on Matrix Skeletons and Twisted Hyperplane Rigidity

This file formalizes Subsection 4.2.2 (`\label{sec riciclo}`, Lemmas 4.5–4.8, where at most one
column of the skeleton $R$ is null) and completes Proposition 4.1 for all
$n \ge 2$ and all fields $\mathbb{F}$ in Antonio Pasini, *Embeddings and hyperplanes of the Lie
incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$* (`arXiv:2306.17079v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_17079.MatrixSkeleton.scaleCols`: right diagonal rescaling $R D$ of a
  `MatrixSkeleton` along scalars nonvanishing on nonzero columns of $R$.
* `Papers.arxiv_2306_17079.rank_eq_one_of_two_cols_colProp`,
  `Papers.arxiv_2306_17079.rank_eq_one_of_three_cols_colProp`, and
  `Papers.arxiv_2306_17079.rank_eq_one_of_cols_colProp`: rank-one rigidity from proportional
  columns of $N$.
* `Papers.arxiv_2306_17079.not_colProp_col_zero_one_iff` and
  `Papers.arxiv_2306_17079.not_colProp_col_zero_one_iff_exists_normSkeleton`: characterization of
  $\mathbf{n}_0 \not\equiv \mathbf{n}_1$ over arbitrary fields (including characteristic-`2`
  Frobenius automorphisms).
* `Papers.arxiv_2306_17079.colProp_col_zero_one_of_col_two_zero`,
  `Papers.arxiv_2306_17079.colProp_col_zero_one_of_norm_col_two_zero`,
  `Papers.arxiv_2306_17079.colProp_col_zero_one`, and
  `Papers.arxiv_2306_17079.colProp_of_cols_ne_zero`: unconditional proportionality of columns of
  $N$ indexed by nonzero skeleton columns.
* `Papers.arxiv_2306_17079.rank_eq_one_of_twisted_perp_equiv_two` and
  `Papers.arxiv_2306_17079.rank_eq_one_of_twisted_perp_equiv`: full twisted rigidity theorem
  $\mathrm{rank}(N) = 1$ for all $n \ge 2$.

## Source correspondence

* Subsection 4.2, lines 473–474 and 520–525: `MatrixSkeleton.scaleCols`.
* Subsection 4.2.2, Lemma 4.5 (`\label{nuovo}`, lines 498–503): `rank_eq_one_of_two_cols_colProp`,
  `rank_eq_one_of_three_cols_colProp`, `rank_eq_one_of_cols_colProp`.
* Subsection 4.2.2, Lemma 4.6 (`\label{prov1}`, eqs. `\label{eq-two-1}` and `\label{eq-two-1 bis}`,
  lines 505–551): `skeleton_plane_relations_refl`, `skeleton_plane_relations_of_ne_refl`,
  `not_colProp_col_zero_one_iff`, `not_colProp_col_zero_one_iff_exists_normSkeleton`.
* Subsection 4.2.2, Lemma 4.7 (`\label{prov2}`, lines 553–572):
  `colProp_col_zero_one_of_col_two_zero`, `colProp_col_zero_one_of_norm_col_two_zero`.
* Subsection 4.2.2, Lemma 4.8 (`\label{prov3}`, lines 574–579): `colProp_col_zero_one`,
  `colProp_of_cols_ne_zero`.
* Section 4, Proposition 4.1 (`\label{Main3}`, lines 384–397 and 579):
  `rank_eq_one_of_span_eq_two`, `rank_eq_one_of_twisted_perp_equiv_two`,
  `rank_eq_one_of_twisted_perp_equiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_17079

open Matrix Submodule

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) : P x :=
  match x with | 0 => h0 | 1 => h1 | 2 => h2

private lemma permSkeleton_col_ne_zero {F : Type*} [Field F] (π : Equiv.Perm (Fin 3))
    {M N : Matrix (Fin 3) (Fin 3) F} (sk : MatrixSkeleton M N) {k : Fin 3}
    (hk : ∃ i : Fin 3, sk.R i (π k) ≠ 0) :
    ∃ i : Fin 3, (permSkeleton π sk).R i k ≠ 0 :=
  let ⟨i, hi⟩ := hk; ⟨π.symm i, by simpa using hi⟩

private lemma q2_injective_of_lt {F : Type*} [Field F] {m : ℕ}
    {X : Fin m → Fin 2 → AutQuotMonoid F}
    (hlt : ∀ u v : Fin m, u < v → X u 0 ≠ X v 0 ∨ X u 1 ≠ X v 1) :
    Function.Injective X := by
  have haux {u v : Fin m} (h : u < v) (huv : X u = X v) : False :=
    (hlt u v h).elim (fun h0 ↦ h0 (congr_fun huv 0)) fun h1 ↦ h1 (congr_fun huv 1)
  intro u v huv
  rcases lt_trichotomy u v with h | h | h
  · exact False.elim (haux h huv)
  · exact h
  · exact False.elim (haux h huv.symm)

/-! ### Column rescaling and normalization of `MatrixSkeleton` -/

section SkeletonScaling

variable {F : Type*} [Field F] {M N : Matrix (Fin 3) (Fin 3) F}

private lemma scaleCols_entry (R : Matrix (Fin 3) (Fin 3) F) (d γ diag : Fin 3 → F)
    (hd : ∀ k : Fin 3, (∃ i : Fin 3, R i k ≠ 0) → d k ≠ 0) (i k : Fin 3)
    [DecidablePred fun k ↦ ∃ r : Fin 3, R r k ≠ 0] :
    (if i = k then diag i else R i k * γ k) =
      if i = k then diag i
      else (R i k * d k) * (if ∃ r : Fin 3, R r k ≠ 0 then γ k / d k else 0) := by
  split_ifs with hik hex
  · rfl
  · have hdk : d k ≠ 0 := hd k hex; field_simp [hdk]
  · push Not at hex; simp [hex i]

private lemma scaleCols_col_iff (R : Matrix (Fin 3) (Fin 3) F) (d γ : Fin 3 → F)
    (hd : ∀ k : Fin 3, (∃ i : Fin 3, R i k ≠ 0) → d k ≠ 0)
    (hγ : ∀ k : Fin 3, (∃ i : Fin 3, R i k ≠ 0) ↔ γ k ≠ 0)
    [DecidablePred fun k ↦ ∃ i : Fin 3, R i k ≠ 0] (k : Fin 3) :
    (∃ i : Fin 3, (Matrix.of fun i k ↦ R i k * d k) i k ≠ 0) ↔
      (if ∃ i : Fin 3, R i k ≠ 0 then γ k / d k else 0) ≠ 0 := by
  split_ifs with hex
  · obtain ⟨i₀, hi₀⟩ := hex
    exact ⟨fun _ ↦ div_ne_zero ((hγ k).mp ⟨i₀, hi₀⟩) (hd k ⟨i₀, hi₀⟩),
      fun _ ↦ ⟨i₀, mul_ne_zero hi₀ (hd k ⟨i₀, hi₀⟩)⟩⟩
  · push Not at hex; simp [hex]

/-- Right diagonal rescaling of a `MatrixSkeleton` by scalars `d : Fin 3 → F` that are nonzero on
every nonzero column of `sk.R`. -/
noncomputable def MatrixSkeleton.scaleCols (sk : MatrixSkeleton M N) (d : Fin 3 → F)
    (hd : ∀ k : Fin 3, (∃ i : Fin 3, sk.R i k ≠ 0) → d k ≠ 0) : MatrixSkeleton M N := by
  classical
  exact
    { R := Matrix.of fun i k ↦ sk.R i k * d k
      μ := fun k ↦ if ∃ i : Fin 3, sk.R i k ≠ 0 then sk.μ k / d k else 0
      ν := fun k ↦ if ∃ i : Fin 3, sk.R i k ≠ 0 then sk.ν k / d k else 0
      m := sk.m, n := sk.n, diag_zero := fun i ↦ by simp [sk.diag_zero i]
      eq_M := fun i k ↦ (sk.eq_M i k).trans (scaleCols_entry sk.R d sk.μ sk.m hd i k)
      eq_N := fun i k ↦ (sk.eq_N i k).trans (scaleCols_entry sk.R d sk.ν sk.n hd i k)
      col_ne_zero_iff_μ := scaleCols_col_iff sk.R d sk.μ hd sk.col_ne_zero_iff_μ
      col_ne_zero_iff_ν := scaleCols_col_iff sk.R d sk.ν hd sk.col_ne_zero_iff_ν }

@[simp, grind =] lemma MatrixSkeleton.scaleCols_R_apply (sk : MatrixSkeleton M N) (d : Fin 3 → F)
    (hd : ∀ k : Fin 3, (∃ i : Fin 3, sk.R i k ≠ 0) → d k ≠ 0) (i k : Fin 3) :
    (sk.scaleCols d hd).R i k = sk.R i k * d k := by simp [MatrixSkeleton.scaleCols]

@[simp, grind =] lemma MatrixSkeleton.scaleCols_m (sk : MatrixSkeleton M N) (d : Fin 3 → F)
    (hd : ∀ k : Fin 3, (∃ i : Fin 3, sk.R i k ≠ 0) → d k ≠ 0) :
    (sk.scaleCols d hd).m = sk.m := by simp [MatrixSkeleton.scaleCols]

@[simp, grind =] lemma MatrixSkeleton.scaleCols_n (sk : MatrixSkeleton M N) (d : Fin 3 → F)
    (hd : ∀ k : Fin 3, (∃ i : Fin 3, sk.R i k ≠ 0) → d k ≠ 0) :
    (sk.scaleCols d hd).n = sk.n := by simp [MatrixSkeleton.scaleCols]

@[simp, grind =] lemma MatrixSkeleton.scaleCols_μ_of_col_ne_zero (sk : MatrixSkeleton M N)
    (d : Fin 3 → F) (hd : ∀ k : Fin 3, (∃ i : Fin 3, sk.R i k ≠ 0) → d k ≠ 0) {k : Fin 3}
    (hk : ∃ i : Fin 3, sk.R i k ≠ 0) :
    (sk.scaleCols d hd).μ k = sk.μ k / d k := by classical simp [MatrixSkeleton.scaleCols, hk]

@[simp, grind =] lemma MatrixSkeleton.scaleCols_ν_of_col_ne_zero (sk : MatrixSkeleton M N)
    (d : Fin 3 → F) (hd : ∀ k : Fin 3, (∃ i : Fin 3, sk.R i k ≠ 0) → d k ≠ 0) {k : Fin 3}
    (hk : ∃ i : Fin 3, sk.R i k ≠ 0) :
    (sk.scaleCols d hd).ν k = sk.ν k / d k := by classical simp [MatrixSkeleton.scaleCols, hk]

/-- If column `k` of `sk.R` is nonzero, then column `k` of `N` is nonzero. -/
lemma MatrixSkeleton.col_N_ne_zero (sk : MatrixSkeleton M N) {k : Fin 3}
    (hk : ∃ i : Fin 3, sk.R i k ≠ 0) : (fun i ↦ N i k) ≠ 0 := by
  obtain ⟨i, hi⟩ := hk
  have hik : i ≠ k := fun h ↦ by subst h; exact hi (sk.diag_zero i)
  intro h0; have hi0 := congr_fun h0 i
  simp only [sk.eq_N i k, hik, ↓reduceIte, Pi.zero_apply] at hi0
  exact mul_ne_zero hi ((sk.col_ne_zero_iff_ν k).mp ⟨i, hi⟩) hi0

/-- If `sk.R` has at least one nonzero entry, then `N ≠ 0`. -/
lemma MatrixSkeleton.N_ne_zero_of_col_ne_zero (sk : MatrixSkeleton M N) {k : Fin 3}
    (hk : ∃ i : Fin 3, sk.R i k ≠ 0) : N ≠ 0 :=
  fun hN ↦ sk.col_N_ne_zero hk (by ext i; simp [hN])

/-- If column `0` of `sk.R` is nonzero and `sk.R 2 0 = 0`, then `sk.R 1 0 ≠ 0`. -/
lemma MatrixSkeleton.R_one_zero_ne_zero_of_R_two_zero (sk : MatrixSkeleton M N)
    (hr0 : ∃ i : Fin 3, sk.R i 0 ≠ 0) (hr20 : sk.R 2 0 = 0) : sk.R 1 0 ≠ 0 := by
  obtain ⟨i, hi⟩ := hr0; induction i using fin3_cases <;>
    first | exact absurd (sk.diag_zero 0) hi | exact hi | exact absurd hr20 hi

/-- If column `1` of `sk.R` is nonzero and `sk.R 2 1 = 0`, then `sk.R 0 1 ≠ 0`. -/
lemma MatrixSkeleton.R_zero_one_ne_zero_of_R_two_zero (sk : MatrixSkeleton M N)
    (hr1 : ∃ i : Fin 3, sk.R i 1 ≠ 0) (hr21 : sk.R 2 1 = 0) : sk.R 0 1 ≠ 0 := by
  obtain ⟨i, hi⟩ := hr1; induction i using fin3_cases <;>
    first | exact hi | exact absurd (sk.diag_zero 1) hi | exact absurd hr21 hi

/-- When `sk.R 2 0 = 0` and `sk.R 2 1 = 0`, columns `0` and `1` of `N` are proportional if and
only if `sk.n 0 * sk.n 1 = (sk.R 1 0 * sk.ν 0) * (sk.R 0 1 * sk.ν 1)`. -/
lemma colProp_col_zero_one_iff_of_R_two_zero (sk : MatrixSkeleton M N)
    (hr20 : sk.R 2 0 = 0) (hr21 : sk.R 2 1 = 0) :
    ColProp (fun i ↦ N i 0) (fun i ↦ N i 1) ↔
      sk.n 0 * sk.n 1 = (sk.R 1 0 * sk.ν 0) * (sk.R 0 1 * sk.ν 1) := by
  rw [colProp_iff_det_two]; refine ⟨fun h ↦ ?_, fun h i j ↦ ?_⟩
  · have h01 := h 0 1; simp only [sk.eq_N, ↓reduceIte, Fin.isValue, Fin.reduceEq] at h01; exact h01
  · induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp only [sk.eq_N, ↓reduceIte, Fin.isValue, Fin.reduceEq, hr20, hr21, zero_mul, mul_zero] <;>
      first | exact h | exact h.symm

end SkeletonScaling

/-! ### Lemma 4.5: rank-one conclusion from proportional columns -/

section ProportionalColumnsRank

variable {F : Type*} [Field F] {ρ σ : F ≃+* F} {M N : Matrix (Fin 3) (Fin 3) F}

private lemma mul_n_two_eq_zero_of_col_two_zero (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (hcol2 : ∀ i : Fin 3, sk.R i 2 = 0) :
    sk.R 1 0 * sk.μ 0 * sk.n 2 = 0 ∧
      (ρ ≠ RingEquiv.refl F → sk.R 1 0 * sk.m 2 * sk.ν 0 = 0) := by
  let X : Fin 3 → Fin 2 → AutQuotMonoid F := fun r ↦ match r with
    | 0 => q2 (qAut (RingEquiv.refl F) + qAut ρ) (qAut σ)
    | 1 => q2 (qAut (RingEquiv.refl F) + qAut σ) (qAut ρ)
    | 2 => q2 (qAut ρ + qAut σ) (qAut (RingEquiv.refl F))
  let a : Fin 3 → F := fun r ↦ match r with
    | 0 => sk.R 1 0 * sk.μ 0 * sk.n 2 | 1 => -(sk.R 1 0 * sk.m 2 * sk.ν 0)
    | 2 => sk.R 1 0 * (sk.m 0 * sk.ν 0 - sk.μ 0 * sk.n 0)
  have heval : ∀ c : Fin 2 → F,
      ∑ r : Fin 3, a r * (∏ s : Fin 2, autQuotEval (X r s) (c s)) = 0 := fun c ↦ by
    have hd := det_cols_eq_zero_of_span_eq hspan (v3 (c 0) 0 (c 1)); rw [det_of_rows] at hd
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v3_zero, v3_one, v3_two, sk.eq_M,
      sk.eq_N, hcol2, ↓reduceIte, zero_ne_one, Fin.isValue, Fin.reduceEq, map_zero, mul_zero,
      zero_mul, add_zero] at hd
    rw [Fin.sum_univ_three]
    simp only [Fin.prod_univ_two, X, a, q2_zero, q2_one, autQuotEval_add, autQuotEval_qAut,
      RingEquiv.refl_apply]
    linear_combination hd
  refine ⟨eq_zero_of_sum_autQuotEval_eq_zero_at_unique_type X a (i₀ := 0) (fun j hj heq ↦ by
      have h1 := congr_fun heq 1; induction j using fin3_cases
      · exact absurd rfl hj
      · simp [X, q2_one, qAut_eq_iff, hρσ] at h1
      · simp [X, q2_one, qAut_eq_iff, hσ.symm] at h1) heval,
    fun hρ ↦ neg_eq_zero.mp <|
      eq_zero_of_sum_autQuotEval_eq_zero_at_unique_type X a (i₀ := 1) (fun j hj heq ↦ by
        have h1 := congr_fun heq 1; induction j using fin3_cases
        · simp [X, q2_one, qAut_eq_iff, hρσ.symm] at h1
        · exact absurd rfl hj
        · simp [X, q2_one, qAut_eq_iff, hρ.symm] at h1) heval⟩

/-- If columns `0` and `1` of `sk.R` are nonzero, column `2` of `sk.R` vanishes, and columns `0`
and `1` of `N` are proportional, then `N.rank = 1`. -/
theorem rank_eq_one_of_two_cols_colProp (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (hr0 : ∃ i : Fin 3, sk.R i 0 ≠ 0)
    (hr1 : ∃ i : Fin 3, sk.R i 1 ≠ 0) (hcol2 : ∀ i : Fin 3, sk.R i 2 = 0)
    (hprop : ColProp (fun i ↦ N i 0) (fun i ↦ N i 1)) : N.rank = 1 := by
  have hN0 : N ≠ 0 := sk.N_ne_zero_of_col_ne_zero hr0
  have hμ0 := (sk.col_ne_zero_iff_μ 0).mp hr0; have hν0 := (sk.col_ne_zero_iff_ν 0).mp hr0
  have hμ1 := (sk.col_ne_zero_iff_μ 1).mp hr1; have hν1 := (sk.col_ne_zero_iff_ν 1).mp hr1
  have hr10_n2 : sk.R 1 0 * sk.n 2 = 0 :=
    (mul_eq_zero.mp (by
      linear_combination (mul_n_two_eq_zero_of_col_two_zero hρσ hσ hspan sk hcol2).1 :
        sk.μ 0 * (sk.R 1 0 * sk.n 2) = 0)).resolve_left hμ0
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hr01_n2 : sk.R 0 1 * sk.n 2 = 0 := by
    have h := (mul_n_two_eq_zero_of_col_two_zero hρσ hσ (permMat_span_eq hspan π)
      (permSkeleton π sk) fun i ↦ by simpa [show π 2 = 2 by decide] using hcol2 (π i)).1
    change sk.R (π 1) (π 0) * sk.μ (π 0) * sk.n (π 2) = 0 at h
    rw [show π 0 = 1 by decide, show π 1 = 0 by decide, show π 2 = 2 by decide] at h
    exact (mul_eq_zero.mp (by linear_combination h : sk.μ 1 * (sk.R 0 1 * sk.n 2) = 0)).resolve_left
      hμ1
  by_cases hn2 : sk.n 2 = 0
  · refine rank_eq_one_of_cols_mem_span hN0 (v := fun i ↦ N i 0) fun j ↦ ?_
    induction j using fin3_cases
    · exact Submodule.mem_span_singleton_self _
    · exact mem_span_of_colProp (sk.col_N_ne_zero hr0) hprop
    · exact Submodule.mem_span_singleton.mpr
        ⟨0, by ext i; induction i using fin3_cases <;> simp [sk.eq_N, hcol2, hn2]⟩
  · have hr10 : sk.R 1 0 = 0 := (mul_eq_zero.mp hr10_n2).resolve_right hn2
    have hr01 : sk.R 0 1 = 0 := (mul_eq_zero.mp hr01_n2).resolve_right hn2
    have hr20 : sk.R 2 0 ≠ 0 := by
      obtain ⟨i, hi⟩ := hr0; induction i using fin3_cases <;>
        first | exact absurd (sk.diag_zero 0) hi | exact absurd hr10 hi | exact hi
    have hr21 : sk.R 2 1 ≠ 0 := by
      obtain ⟨i, hi⟩ := hr1; induction i using fin3_cases <;>
        first | exact absurd hr01 hi | exact absurd (sk.diag_zero 1) hi | exact hi
    have hdet2 := (colProp_iff_det_two _ _).mp hprop
    have hn0 : sk.n 0 = 0 := by
      have h02 := hdet2 0 2
      simp only [sk.eq_N, ↓reduceIte, Fin.isValue, Fin.reduceEq, hr01, zero_mul, mul_zero] at h02
      exact (mul_eq_zero.mp h02).resolve_right (mul_ne_zero hr21 hν1)
    have hn1 : sk.n 1 = 0 := by
      have h12 := (hdet2 1 2).symm
      simp only [sk.eq_N, ↓reduceIte, Fin.isValue, Fin.reduceEq, hr10, zero_mul] at h12
      exact (mul_eq_zero.mp h12).resolve_left (mul_ne_zero hr20 hν0)
    exact rank_eq_one_of_cols_mem_span hN0 (v := Pi.single 2 1) fun j ↦
      Submodule.mem_span_singleton.mpr ⟨N 2 j, by
        ext i; induction i using fin3_cases <;> induction j using fin3_cases <;>
          simp [sk.eq_N, hn0, hn1, hr10, hr01, hcol2]⟩

/-- If columns `0` and `1` of `sk.R` are nonzero and columns `0, 1` and `1, 2` of `N` are
proportional, then `N.rank = 1`. -/
theorem rank_eq_one_of_three_cols_colProp (sk : MatrixSkeleton M N)
    (hr0 : ∃ i : Fin 3, sk.R i 0 ≠ 0) (hr1 : ∃ i : Fin 3, sk.R i 1 ≠ 0)
    (h01 : ColProp (fun i ↦ N i 0) (fun i ↦ N i 1))
    (h12 : ColProp (fun i ↦ N i 1) (fun i ↦ N i 2)) : N.rank = 1 := by
  have hm1 := mem_span_of_colProp (sk.col_N_ne_zero hr0) h01
  obtain ⟨c, hc⟩ :=
    Submodule.mem_span_singleton.mp (mem_span_of_colProp (sk.col_N_ne_zero hr1) h12)
  refine rank_eq_one_of_cols_mem_span (sk.N_ne_zero_of_col_ne_zero hr0)
    (v := fun i ↦ N i 0) fun j ↦ ?_
  induction j using fin3_cases
  · exact Submodule.mem_span_singleton_self _
  · exact hm1
  · rw [← hc]; exact Submodule.smul_mem _ c hm1

/-- Unified statement for `s ∈ {1, 2}`: if `sk.R` is nonzero in columns `≤ s` (and zero in column
`2` when `s = 1`), and all columns `i < j ≤ s` of `N` are proportional, then `N.rank = 1`. -/
theorem rank_eq_one_of_cols_colProp (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) {s : Fin 3} (hs : s = 1 ∨ s = 2)
    (hr : ∀ k : Fin 3, k ≤ s → ∃ i : Fin 3, sk.R i k ≠ 0)
    (hr2 : s = 1 → ∀ i : Fin 3, sk.R i 2 = 0)
    (hprop : ∀ i j : Fin 3, i < j → j ≤ s → ColProp (fun r ↦ N r i) (fun r ↦ N r j)) :
    N.rank = 1 := by
  rcases hs with rfl | rfl
  · exact rank_eq_one_of_two_cols_colProp hρσ hσ hspan sk (hr 0 (by decide)) (hr 1 (by decide))
      (hr2 rfl) (hprop 0 1 (by decide) (by decide))
  · exact rank_eq_one_of_three_cols_colProp sk (hr 0 (by decide)) (hr 1 (by decide))
      (hprop 0 1 (by decide) (by decide)) (hprop 1 2 (by decide) (by decide))

end ProportionalColumnsRank

/-! ### Lemma 4.6: characterization of $\mathbf{n}_0 \not\equiv \mathbf{n}_1$ -/

section NonProportionalCharacterization

variable {F : Type*} [Field F] {ρ σ : F ≃+* F} {M N : Matrix (Fin 3) (Fin 3) F}

private lemma det_v3_plane_eq_zero
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (u v : F) :
    sk.μ 0 * (sk.R 2 1 * sk.R 1 0 * sk.ν 1 - sk.R 2 0 * sk.n 1) * (u * ρ u) * σ v +
      sk.ν 0 * (sk.R 2 0 * sk.m 1 - sk.R 2 1 * sk.R 1 0 * sk.μ 1) * (u * σ u) * ρ v +
      sk.R 2 0 * (sk.μ 0 * sk.n 0 - sk.m 0 * sk.ν 0) * (ρ u * σ u) * v +
      sk.R 2 1 * (sk.m 1 * sk.ν 1 - sk.μ 1 * sk.n 1) * u * (ρ v * σ v) +
      sk.ν 1 * (sk.R 2 0 * sk.R 0 1 * sk.μ 0 - sk.R 2 1 * sk.m 0) * ρ u * (v * σ v) +
      sk.μ 1 * (sk.R 2 1 * sk.n 0 - sk.R 2 0 * sk.R 0 1 * sk.ν 0) * σ u * (v * ρ v) = 0 := by
  have hd := det_cols_eq_zero_of_span_eq hspan (v3 u v 0); rw [det_of_rows] at hd
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v3_zero, v3_one, v3_two, sk.eq_M,
    sk.eq_N, ↓reduceIte, zero_ne_one, Fin.isValue, Fin.reduceEq, map_zero, mul_zero, add_zero] at hd
  linear_combination hd

/-- Coordinate-plane skeleton relations when `ρ = RingEquiv.refl F` (including the
characteristic-`2` Frobenius case where `qAut id + qAut id = qAut σ`). -/
theorem skeleton_plane_relations_refl (hσ : σ ≠ RingEquiv.refl F)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec x} = Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (hr0 : ∃ i : Fin 3, sk.R i 0 ≠ 0)
    (hr1 : ∃ i : Fin 3, sk.R i 1 ≠ 0) :
    sk.R 2 1 * sk.R 1 0 * sk.ν 1 = sk.R 2 0 * sk.n 1 ∧
      sk.R 2 0 * (sk.ν 0 * (sk.m 1 - sk.m 0) + sk.μ 0 * sk.n 0) =
        sk.R 2 1 * sk.R 1 0 * sk.μ 1 * sk.ν 0 ∧
      sk.R 2 1 * (sk.ν 1 * (sk.m 0 - sk.m 1) + sk.μ 1 * sk.n 1) =
        sk.R 2 0 * sk.R 0 1 * sk.μ 0 * sk.ν 1 ∧
      sk.R 2 0 * sk.R 0 1 * sk.ν 0 = sk.R 2 1 * sk.n 0 := by
  have hspan' : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ RingEquiv.refl F (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))} := hspan
  have hμ0 := (sk.col_ne_zero_iff_μ 0).mp hr0; have hν0 := (sk.col_ne_zero_iff_ν 0).mp hr0
  have hμ1 := (sk.col_ne_zero_iff_μ 1).mp hr1; have hν1 := (sk.col_ne_zero_iff_ν 1).mp hr1
  let E₁ : F := sk.R 2 1 * sk.R 1 0 * sk.ν 1 - sk.R 2 0 * sk.n 1
  let E₂ : F := sk.R 2 0 * (sk.ν 0 * (sk.m 1 - sk.m 0) + sk.μ 0 * sk.n 0) -
    sk.R 2 1 * sk.R 1 0 * sk.μ 1 * sk.ν 0
  let E₃ : F := sk.R 2 0 * sk.R 0 1 * sk.μ 0 * sk.ν 1 -
    sk.R 2 1 * (sk.ν 1 * (sk.m 0 - sk.m 1) + sk.μ 1 * sk.n 1)
  let E₄ : F := sk.R 2 1 * sk.n 0 - sk.R 2 0 * sk.R 0 1 * sk.ν 0
  by_cases hFrob : qAut (RingEquiv.refl F) + qAut (RingEquiv.refl F) = qAut σ
  · have hsq : ∀ t : F, σ t = t ^ 2 := qAut_id_add_id_eq_qAut_iff.mp hFrob
    have htwo : (2 : F) = 0 := two_eq_zero_of_forall_eq_sq hsq
    let Y : Fin 3 → Fin 2 → AutQuotMonoid F := fun r ↦ match r with
      | 0 => q2 (qAut σ) (qAut σ)
      | 1 => q2 (qAut (RingEquiv.refl F) + qAut σ) (qAut (RingEquiv.refl F))
      | 2 => q2 (qAut (RingEquiv.refl F)) (qAut (RingEquiv.refl F) + qAut σ)
    let b : Fin 3 → F := fun r ↦ match r with
      | 0 => sk.μ 0 * E₁ + sk.μ 1 * E₄ | 1 => E₂ | 2 => E₃
    have hYinj : Function.Injective Y := q2_injective_of_lt fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp at huv <;> simp only [Y, q2_zero, q2_one] <;> first
        | exact Or.inr (qAut_eq_iff.not.mpr hσ) | exact Or.inl (qAut_eq_iff.not.mpr hσ)
        | exact Or.inl (qAut_add_ne_qAut_self hσ (RingEquiv.refl F) σ)
    have heval : ∀ c : Fin 2 → F,
        ∑ r : Fin 3, b r * (∏ s : Fin 2, autQuotEval (Y r s) (c s)) = 0 := fun c ↦ by
      have hd := det_v3_plane_eq_zero hspan' sk (c 0) (c 1)
      simp only [RingEquiv.refl_apply, hsq] at hd; rw [Fin.sum_univ_three]
      simp only [Fin.prod_univ_two, Y, b, E₁, E₂, E₃, E₄, q2_zero, q2_one, autQuotEval_add,
        autQuotEval_qAut, RingEquiv.refl_apply, hsq]
      linear_combination hd
    have hb0 := (fin_sum_autQuotEval_eq_zero_iff hYinj).mp heval
    have hsum : sk.μ 0 * E₁ + sk.μ 1 * E₄ = 0 := hb0 0
    have hE2 : E₂ = 0 := hb0 1; have hE3 : E₃ = 0 := hb0 2
    have hE14 : E₁ = 0 ∧ E₄ = 0 := by
      by_cases hr20 : sk.R 2 0 = 0
      · have h2 := hE2; dsimp only [E₂] at h2; rw [hr20] at h2
        have hr21_10 : sk.R 2 1 * sk.R 1 0 = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h2 :
            sk.R 2 1 * sk.R 1 0 * sk.μ 1 * sk.ν 0 = 0)).resolve_right hν0)).resolve_right hμ1
        have hE1 : E₁ = 0 := by dsimp only [E₁]; rw [hr21_10, hr20]; ring
        rw [hE1, mul_zero, zero_add] at hsum; exact ⟨hE1, (mul_eq_zero.mp hsum).resolve_left hμ1⟩
      · by_cases hr21 : sk.R 2 1 = 0
        · have h3 := hE3; dsimp only [E₃] at h3; rw [hr21] at h3
          have hr20_01 : sk.R 2 0 * sk.R 0 1 = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h3 :
              sk.R 2 0 * sk.R 0 1 * sk.μ 0 * sk.ν 1 = 0)).resolve_right hν1)).resolve_right hμ0
          have hE4 : E₄ = 0 := by dsimp only [E₄]; rw [hr20_01, hr21]; ring
          rw [hE4, mul_zero, add_zero] at hsum; exact ⟨(mul_eq_zero.mp hsum).resolve_left hμ0, hE4⟩
        · let x₀ : Fin 3 → F := v3 (sk.R 2 1 * sk.μ 1) (sk.R 2 0 * sk.μ 0) 0
          have hx₀0 : x₀ 0 ≠ 0 := mul_ne_zero hr21 hμ1
          have hMx₀_two : (M.mulVec x₀) 2 = 0 := by
            simp only [x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v3_zero, v3_one, v3_two,
              sk.eq_M, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, add_zero]
            linear_combination sk.R 2 0 * sk.R 2 1 * sk.μ 0 * sk.μ 1 * htwo
          have hNx₀_two : (N.mulVec (fun i ↦ σ (x₀ i))) 2 = 0 := by
            obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp
              (hspan x₀ ▸ Submodule.subset_span (by simp) :
                N.mulVec (fun i ↦ σ (x₀ i)) ∈ Submodule.span F {x₀, M.mulVec x₀})
            have h2 := congr_fun hαβ 2; simp [x₀, hMx₀_two] at h2; exact h2.symm
          have hrel : sk.ν 0 * sk.R 2 1 * sk.μ 1 ^ 2 + sk.ν 1 * sk.R 2 0 * sk.μ 0 ^ 2 = 0 := by
            have hN2 := hNx₀_two
            simp only [x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v3_zero, v3_one, v3_two,
              sk.eq_N, ↓reduceIte, Fin.isValue, Fin.reduceEq, hsq] at hN2
            exact (mul_eq_zero.mp (by
              linear_combination hN2 : (sk.R 2 0 * sk.R 2 1) *
                (sk.ν 0 * sk.R 2 1 * sk.μ 1 ^ 2 + sk.ν 1 * sk.R 2 0 * sk.μ 0 ^ 2) = 0)).resolve_left
              (mul_ne_zero hr20 hr21)
          have hDN : x₀ 1 * (N.mulVec (fun i ↦ σ (x₀ i))) 0 -
              x₀ 0 * (N.mulVec (fun i ↦ σ (x₀ i))) 1 = 0 := by
            simp only [x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v3_zero, v3_one, v3_two,
              sk.eq_N, ↓reduceIte, Fin.isValue, Fin.reduceEq, hsq]
            dsimp only [E₁, E₄] at hsum
            linear_combination sk.R 2 0 * sk.R 2 1 * sk.μ 0 * sk.μ 1 * hsum +
              (sk.R 0 1 * sk.R 2 0 ^ 2 * sk.μ 0 - sk.R 1 0 * sk.R 2 1 ^ 2 * sk.μ 1) * hrel
          have hM_span : M.mulVec x₀ ∈ F ∙ x₀ :=
            (mulVec_mem_span_singleton_iff_of_span_eq hspan' x₀).mpr <|
              Submodule.mem_span_singleton.mpr ⟨(N.mulVec (fun i ↦ σ (x₀ i))) 0 / x₀ 0, by
                ext i; induction i using fin3_cases
                · exact div_mul_cancel₀ _ hx₀0
                · change (N.mulVec (fun i ↦ σ (x₀ i))) 0 / x₀ 0 * x₀ 1 =
                    (N.mulVec (fun i ↦ σ (x₀ i))) 1
                  rw [div_mul_eq_mul_div, div_eq_iff hx₀0]; linear_combination hDN
                · simp [x₀, hNx₀_two]⟩
          have hDM : x₀ 1 * (M.mulVec x₀) 0 - x₀ 0 * (M.mulVec x₀) 1 = 0 := by
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hM_span
            have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
            simp only [Pi.smul_apply, smul_eq_mul] at h0 h1; rw [← h0, ← h1]; ring
          have hM_rel : sk.R 2 0 * sk.R 2 1 * (sk.m 0 - sk.m 1) +
              sk.R 2 0 ^ 2 * sk.R 0 1 * sk.μ 0 - sk.R 2 1 ^ 2 * sk.R 1 0 * sk.μ 1 = 0 := by
            simp only [x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v3_zero, v3_one, v3_two,
              sk.eq_M, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, add_zero] at hDM
            exact (mul_eq_zero.mp (by
              linear_combination hDM : (sk.μ 0 * sk.μ 1) *
                (sk.R 2 0 * sk.R 2 1 * (sk.m 0 - sk.m 1) + sk.R 2 0 ^ 2 * sk.R 0 1 * sk.μ 0 -
                  sk.R 2 1 ^ 2 * sk.R 1 0 * sk.μ 1) = 0)).resolve_left (mul_ne_zero hμ0 hμ1)
          have hE4 : E₄ = 0 := (mul_eq_zero.mp (by
            dsimp only [E₂] at hE2; dsimp only [E₄]
            linear_combination sk.R 2 1 * hE2 + sk.ν 0 * hM_rel +
              (sk.R 2 1 ^ 2 * sk.R 1 0 * sk.μ 1 * sk.ν 0 -
                sk.R 2 0 ^ 2 * sk.R 0 1 * sk.μ 0 * sk.ν 0) * htwo :
              (sk.R 2 0 * sk.μ 0) * E₄ = 0)).resolve_left (mul_ne_zero hr20 hμ0)
          rw [hE4, mul_zero, add_zero] at hsum
          exact ⟨(mul_eq_zero.mp hsum).resolve_left hμ0, hE4⟩
    exact ⟨sub_eq_zero.mp hE14.1, sub_eq_zero.mp hE2, (sub_eq_zero.mp hE3).symm,
      (sub_eq_zero.mp hE14.2).symm⟩
  · let X : Fin 4 → Fin 2 → AutQuotMonoid F := fun r ↦ match r with
      | 0 => q2 (qAut (RingEquiv.refl F) + qAut (RingEquiv.refl F)) (qAut σ)
      | 1 => q2 (qAut (RingEquiv.refl F) + qAut σ) (qAut (RingEquiv.refl F))
      | 2 => q2 (qAut (RingEquiv.refl F)) (qAut (RingEquiv.refl F) + qAut σ)
      | 3 => q2 (qAut σ) (qAut (RingEquiv.refl F) + qAut (RingEquiv.refl F))
    let a : Fin 4 → F := fun r ↦ match r with
      | 0 => sk.μ 0 * E₁ | 1 => E₂ | 2 => E₃ | 3 => sk.μ 1 * E₄
    have hXinj : Function.Injective X := q2_injective_of_lt fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp at huv <;> simp only [X, q2_zero, q2_one] <;> first
        | exact Or.inr (qAut_eq_iff.not.mpr hσ) | exact Or.inl hFrob
        | exact Or.inl (qAut_eq_iff.not.mpr hσ.symm)
        | exact Or.inl (qAut_add_ne_qAut_self hσ (RingEquiv.refl F) (RingEquiv.refl F))
        | exact Or.inr (qAut_add_ne_qAut_self hσ (RingEquiv.refl F) (RingEquiv.refl F)).symm
        | exact Or.inl (qAut_add_ne_qAut_self hσ (RingEquiv.refl F) σ)
    have heval : ∀ c : Fin 2 → F,
        ∑ r : Fin 4, a r * (∏ s : Fin 2, autQuotEval (X r s) (c s)) = 0 := fun c ↦ by
      have hd := det_v3_plane_eq_zero hspan' sk (c 0) (c 1)
      simp only [RingEquiv.refl_apply] at hd; rw [Fin.sum_univ_four]
      simp only [Fin.prod_univ_two, X, a, E₁, E₂, E₃, E₄, q2_zero, q2_one, autQuotEval_add,
        autQuotEval_qAut, RingEquiv.refl_apply]
      linear_combination hd
    have ha0 := (fin_sum_autQuotEval_eq_zero_iff hXinj).mp heval
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (ha0 0)).resolve_left hμ0), sub_eq_zero.mp (ha0 1),
      (sub_eq_zero.mp (ha0 2)).symm,
      (sub_eq_zero.mp ((mul_eq_zero.mp (ha0 3)).resolve_left hμ1)).symm⟩

/-- Coordinate-plane skeleton relations when `ρ ≠ RingEquiv.refl F`. -/
theorem skeleton_plane_relations_of_ne_refl (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F)
    (hρ : ρ ≠ RingEquiv.refl F)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (hr0 : ∃ i : Fin 3, sk.R i 0 ≠ 0)
    (hr1 : ∃ i : Fin 3, sk.R i 1 ≠ 0) :
    sk.R 2 1 * sk.R 1 0 * sk.ν 1 = sk.R 2 0 * sk.n 1 ∧
      sk.R 2 1 * sk.R 1 0 * sk.μ 1 = sk.R 2 0 * sk.m 1 ∧
      sk.R 2 0 * sk.R 0 1 * sk.ν 0 = sk.R 2 1 * sk.n 0 ∧
      sk.R 2 0 * sk.R 0 1 * sk.μ 0 = sk.R 2 1 * sk.m 0 ∧
      sk.R 2 0 * sk.ν 0 * sk.m 0 = sk.R 2 0 * sk.μ 0 * sk.n 0 ∧
      sk.R 2 1 * sk.ν 1 * sk.m 1 = sk.R 2 1 * sk.μ 1 * sk.n 1 := by
  have hμ0 := (sk.col_ne_zero_iff_μ 0).mp hr0; have hν0 := (sk.col_ne_zero_iff_ν 0).mp hr0
  have hμ1 := (sk.col_ne_zero_iff_μ 1).mp hr1; have hν1 := (sk.col_ne_zero_iff_ν 1).mp hr1
  let X : Fin 6 → Fin 2 → AutQuotMonoid F := fun r ↦ match r with
    | 0 => q2 (qAut (RingEquiv.refl F) + qAut ρ) (qAut σ)
    | 1 => q2 (qAut (RingEquiv.refl F) + qAut σ) (qAut ρ)
    | 2 => q2 (qAut ρ + qAut σ) (qAut (RingEquiv.refl F))
    | 3 => q2 (qAut (RingEquiv.refl F)) (qAut ρ + qAut σ)
    | 4 => q2 (qAut ρ) (qAut (RingEquiv.refl F) + qAut σ)
    | 5 => q2 (qAut σ) (qAut (RingEquiv.refl F) + qAut ρ)
  let a : Fin 6 → F := fun r ↦ match r with
    | 0 => sk.μ 0 * (sk.R 2 1 * sk.R 1 0 * sk.ν 1 - sk.R 2 0 * sk.n 1)
    | 1 => sk.ν 0 * (sk.R 2 0 * sk.m 1 - sk.R 2 1 * sk.R 1 0 * sk.μ 1)
    | 2 => sk.R 2 0 * (sk.μ 0 * sk.n 0 - sk.m 0 * sk.ν 0)
    | 3 => sk.R 2 1 * (sk.m 1 * sk.ν 1 - sk.μ 1 * sk.n 1)
    | 4 => sk.ν 1 * (sk.R 2 0 * sk.R 0 1 * sk.μ 0 - sk.R 2 1 * sk.m 0)
    | 5 => sk.μ 1 * (sk.R 2 1 * sk.n 0 - sk.R 2 0 * sk.R 0 1 * sk.ν 0)
  have hXinj : Function.Injective X := q2_injective_of_lt fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp at huv <;> simp only [X, q2_zero, q2_one] <;> first
      | exact Or.inr (qAut_eq_iff.not.mpr hρσ.symm) | exact Or.inr (qAut_eq_iff.not.mpr hσ)
      | exact Or.inr (qAut_eq_iff.not.mpr hρ) | exact Or.inl (qAut_eq_iff.not.mpr hρ.symm)
      | exact Or.inl (qAut_eq_iff.not.mpr hσ.symm) | exact Or.inl (qAut_eq_iff.not.mpr hρσ)
      | exact Or.inl (qAut_ne_add_of_ne _ hρ.symm).symm
      | exact Or.inl (qAut_ne_add_of_ne _ hσ.symm).symm
      | exact Or.inl (qAut_ne_add_of_ne _ hρσ).symm
  have heval : ∀ c : Fin 2 → F,
      ∑ r : Fin 6, a r * (∏ s : Fin 2, autQuotEval (X r s) (c s)) = 0 := fun c ↦ by
    have hd := det_v3_plane_eq_zero hspan sk (c 0) (c 1); rw [Fin.sum_univ_six]
    simp only [Fin.prod_univ_two, X, a, q2_zero, q2_one, autQuotEval_add, autQuotEval_qAut,
      RingEquiv.refl_apply]
    linear_combination hd
  have ha0 := (fin_sum_autQuotEval_eq_zero_iff hXinj).mp heval
  have h2 : sk.R 2 0 * (sk.μ 0 * sk.n 0 - sk.m 0 * sk.ν 0) = 0 := ha0 2
  have h3 : sk.R 2 1 * (sk.m 1 * sk.ν 1 - sk.μ 1 * sk.n 1) = 0 := ha0 3
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (ha0 0)).resolve_left hμ0),
    (sub_eq_zero.mp ((mul_eq_zero.mp (ha0 1)).resolve_left hν0)).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp (ha0 5)).resolve_left hμ1)).symm,
    sub_eq_zero.mp ((mul_eq_zero.mp (ha0 4)).resolve_left hν1),
    by linear_combination -h2, by linear_combination h3⟩

/-- Characterization of non-proportional columns `0` and `1` of `N` for an arbitrary skeleton
`sk : MatrixSkeleton M N` with nonzero columns `0` and `1`. -/
theorem not_colProp_col_zero_one_iff (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (hr0 : ∃ i : Fin 3, sk.R i 0 ≠ 0)
    (hr1 : ∃ i : Fin 3, sk.R i 1 ≠ 0) :
    ¬ ColProp (fun i ↦ N i 0) (fun i ↦ N i 1) ↔
      sk.R 2 0 = 0 ∧ sk.R 2 1 = 0 ∧
        sk.n 0 * sk.n 1 ≠ (sk.R 1 0 * sk.ν 0) * (sk.R 0 1 * sk.ν 1) := by
  have hν0 := (sk.col_ne_zero_iff_ν 0).mp hr0; have hν1 := (sk.col_ne_zero_iff_ν 1).mp hr1
  have heq14 : sk.R 2 1 * sk.R 1 0 * sk.ν 1 = sk.R 2 0 * sk.n 1 ∧
      sk.R 2 0 * sk.R 0 1 * sk.ν 0 = sk.R 2 1 * sk.n 0 := by
    by_cases hρ : ρ = RingEquiv.refl F
    · subst hρ; obtain ⟨h1, _, _, h4⟩ := skeleton_plane_relations_refl hσ hspan sk hr0 hr1
      exact ⟨h1, h4⟩
    · obtain ⟨h1, _, h4, _, _, _⟩ :=
        skeleton_plane_relations_of_ne_refl hρσ hσ hρ hspan sk hr0 hr1
      exact ⟨h1, h4⟩
  rcases heq14 with ⟨heq1, heq4⟩
  constructor
  · intro hnot
    have hr20 : sk.R 2 0 = 0 := by
      by_contra hr20
      have hr21 : sk.R 2 1 ≠ 0 := fun hr21_0 ↦ by
        have h4 := heq4; rw [hr21_0, zero_mul] at h4
        exact mul_ne_zero (mul_ne_zero hr20 (sk.R_zero_one_ne_zero_of_R_two_zero hr1 hr21_0)) hν0 h4
      have hdet01 : sk.n 0 * sk.n 1 = (sk.R 1 0 * sk.ν 0) * (sk.R 0 1 * sk.ν 1) :=
        sub_eq_zero.mp <| (mul_eq_zero.mp (by
          linear_combination -(sk.R 2 1 * sk.n 0) * heq1 - (sk.R 2 1 * sk.R 1 0 * sk.ν 1) * heq4 :
            (sk.R 2 0 * sk.R 2 1) *
              (sk.n 0 * sk.n 1 - (sk.R 1 0 * sk.ν 0) * (sk.R 0 1 * sk.ν 1)) = 0)).resolve_left
          (mul_ne_zero hr20 hr21)
      apply hnot; rw [colProp_iff_det_two]; intro i j
      induction i using fin3_cases <;> induction j using fin3_cases <;>
        simp only [sk.eq_N, ↓reduceIte, Fin.isValue, Fin.reduceEq] <;> first
          | exact hdet01 | exact hdet01.symm
          | linear_combination -sk.ν 1 * heq4 | linear_combination sk.ν 1 * heq4
          | linear_combination sk.ν 0 * heq1 | linear_combination -sk.ν 0 * heq1
    have hr21 : sk.R 2 1 = 0 := by
      have h1 := heq1; rw [hr20, zero_mul] at h1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hν1)).resolve_right
        (sk.R_one_zero_ne_zero_of_R_two_zero hr0 hr20)
    exact ⟨hr20, hr21, (colProp_col_zero_one_iff_of_R_two_zero sk hr20 hr21).not.mp hnot⟩
  · rintro ⟨hr20, hr21, hne⟩
    exact (colProp_col_zero_one_iff_of_R_two_zero sk hr20 hr21).not.mpr hne

/-- Normalized-skeleton version: when columns `0` and `1` of `sk.R` are nonzero, columns `0` and
`1` of `N` fail to be proportional if and only if `(M, N)` admits a skeleton `sk'` with
`r'_0 = Pi.single 1 1`, `r'_1 = Pi.single 0 1`, and `sk'.n 0 * sk'.n 1 ≠ sk'.ν 0 * sk'.ν 1`. -/
theorem not_colProp_col_zero_one_iff_exists_normSkeleton (hρσ : ρ ≠ σ)
    (hσ : σ ≠ RingEquiv.refl F)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (hr0 : ∃ i : Fin 3, sk.R i 0 ≠ 0)
    (hr1 : ∃ i : Fin 3, sk.R i 1 ≠ 0) :
    ¬ ColProp (fun i ↦ N i 0) (fun i ↦ N i 1) ↔
      ∃ sk' : MatrixSkeleton M N,
        (fun i ↦ sk'.R i 0) = Pi.single 1 1 ∧
          (fun i ↦ sk'.R i 1) = Pi.single 0 1 ∧
          sk'.n 0 * sk'.n 1 ≠ sk'.ν 0 * sk'.ν 1 := by
  constructor
  · intro hnot
    obtain ⟨hr20, hr21, hne⟩ := (not_colProp_col_zero_one_iff hρσ hσ hspan sk hr0 hr1).mp hnot
    have hr10 := sk.R_one_zero_ne_zero_of_R_two_zero hr0 hr20
    have hr01 := sk.R_zero_one_ne_zero_of_R_two_zero hr1 hr21
    refine ⟨sk.scaleCols (v3 (sk.R 1 0)⁻¹ (sk.R 0 1)⁻¹ 1) fun k _ ↦ by
        induction k using fin3_cases <;>
          first | exact inv_ne_zero hr10 | exact inv_ne_zero hr01 | exact one_ne_zero,
      by ext i; induction i using fin3_cases <;>
          simp [sk.diag_zero 0, hr20, mul_inv_cancel₀ hr10],
      by ext i; induction i using fin3_cases <;>
          simp [sk.diag_zero 1, hr21, mul_inv_cancel₀ hr01],
      by simpa [hr0, hr1, div_inv_eq_mul, mul_comm] using hne⟩
  · rintro ⟨sk', hr0', hr1', hne'⟩
    have hr20' : sk'.R 2 0 = 0 := by simpa using congr_fun hr0' 2
    have hr21' : sk'.R 2 1 = 0 := by simpa using congr_fun hr1' 2
    have hr10' : sk'.R 1 0 = 1 := by simpa using congr_fun hr0' 1
    have hr01' : sk'.R 0 1 = 1 := by simpa using congr_fun hr1' 0
    exact (colProp_col_zero_one_iff_of_R_two_zero sk' hr20' hr21').not.mpr
      (by simpa [hr10', hr01'] using hne')

end NonProportionalCharacterization

/-! ### Lemmas 4.7–4.8: unconditional column proportionality -/

section UnconditionalProportionality

variable {F : Type*} [Field F] {ρ σ : F ≃+* F} {M N : Matrix (Fin 3) (Fin 3) F}

/-- If column `0` of `sk.R` is nonzero, columns `0` and `1` vanish in row `2`, and column `2` of
`sk.R` is identically zero, then columns `0` and `1` of `N` are proportional. -/
theorem colProp_col_zero_one_of_col_two_zero (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (hr0 : ∃ i : Fin 3, sk.R i 0 ≠ 0)
    (hr20 : sk.R 2 0 = 0) (hr21 : sk.R 2 1 = 0) (hcol2 : ∀ i : Fin 3, sk.R i 2 = 0) :
    ColProp (fun i ↦ N i 0) (fun i ↦ N i 1) := by
  have hr10 : sk.R 1 0 ≠ 0 := sk.R_one_zero_ne_zero_of_R_two_zero hr0 hr20
  have hμ0 := (sk.col_ne_zero_iff_μ 0).mp hr0; have hν0 := (sk.col_ne_zero_iff_ν 0).mp hr0
  have h2rel := mul_n_two_eq_zero_of_col_two_zero hρσ hσ hspan sk hcol2
  have hn2 : sk.n 2 = 0 := (mul_eq_zero.mp h2rel.1).resolve_left (mul_ne_zero hr10 hμ0)
  let X : Fin 4 → Fin 2 → AutQuotMonoid F := fun r ↦ match r with
    | 0 => q2 (qAut ρ + qAut σ) 0 | 1 => q2 0 (qAut ρ + qAut σ)
    | 2 => q2 (qAut ρ) (qAut σ) | 3 => q2 (qAut σ) (qAut ρ)
  let a : Fin 4 → F := fun r ↦ match r with
    | 0 => sk.R 1 0 * ((sk.m 0 - sk.m 2) * sk.ν 0 - sk.μ 0 * sk.n 0)
    | 1 => sk.R 0 1 * (sk.μ 1 * sk.n 1 - (sk.m 1 - sk.m 2) * sk.ν 1)
    | 2 => (sk.m 0 - sk.m 2) * sk.n 1 - sk.R 1 0 * sk.μ 0 * sk.R 0 1 * sk.ν 1
    | 3 => sk.R 0 1 * sk.μ 1 * sk.R 1 0 * sk.ν 0 - (sk.m 1 - sk.m 2) * sk.n 0
  have hXinj : Function.Injective X := q2_injective_of_lt fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp at huv <;> simp only [X, q2_zero, q2_one] <;> first
      | exact Or.inr (qAut_add_ne_zero _ _).symm | exact Or.inr (qAut_ne_zero _).symm
      | exact Or.inl (qAut_ne_zero _).symm | exact Or.inl (qAut_eq_iff.not.mpr hρσ)
  have heval : ∀ c : Fin 2 → F,
      ∑ r : Fin 4, a r * (∏ s : Fin 2, autQuotEval (X r s) (c s)) = 0 := fun c ↦ by
    have hd := det_cols_eq_zero_of_span_eq hspan (v3 (c 0) (c 1) 1); rw [det_of_rows] at hd
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v3_zero, v3_one, v3_two,
      sk.eq_M, sk.eq_N, hr20, hr21, hcol2, hn2, ↓reduceIte, zero_ne_one, Fin.isValue,
      Fin.reduceEq, map_one, mul_one, zero_mul, mul_zero, add_zero] at hd
    rw [Fin.sum_univ_four]
    simp only [Fin.prod_univ_two, X, a, q2_zero, q2_one, autQuotEval_add, autQuotEval_qAut,
      autQuotEval_zero, mul_one]
    by_cases hρ : ρ = RingEquiv.refl F
    · subst hρ; simp only [RingEquiv.refl_apply] at hd ⊢; linear_combination hd
    · have hm2 : sk.m 2 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp (h2rel.2 hρ)).resolve_right hν0)).resolve_left hr10
      rw [hm2] at hd ⊢; linear_combination hd
  have ha0 := (fin_sum_autQuotEval_eq_zero_iff hXinj).mp heval
  have heq0 : (sk.m 0 - sk.m 2) * sk.ν 0 - sk.μ 0 * sk.n 0 = 0 :=
    (mul_eq_zero.mp (ha0 0)).resolve_left hr10
  have heq2 : (sk.m 0 - sk.m 2) * sk.n 1 - sk.R 1 0 * sk.μ 0 * sk.R 0 1 * sk.ν 1 = 0 := ha0 2
  exact (colProp_col_zero_one_iff_of_R_two_zero sk hr20 hr21).mpr <|
    sub_eq_zero.mp <| (mul_eq_zero.mp (by
      linear_combination -sk.n 1 * heq0 + sk.ν 0 * heq2 :
        sk.μ 0 * (sk.n 0 * sk.n 1 - (sk.R 1 0 * sk.ν 0) * (sk.R 0 1 * sk.ν 1)) = 0)).resolve_left
      hμ0

/-- Normalized-skeleton version: if `r_0 = Pi.single 1 1`, `r_1 = Pi.single 0 1`, and `r_2 = 0`,
then columns `0` and `1` of `N` are proportional. -/
theorem colProp_col_zero_one_of_norm_col_two_zero (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (hr0 : (fun i ↦ sk.R i 0) = Pi.single 1 1)
    (hr1 : (fun i ↦ sk.R i 1) = Pi.single 0 1) (hr2 : (fun i ↦ sk.R i 2) = 0) :
    ColProp (fun i ↦ N i 0) (fun i ↦ N i 1) :=
  colProp_col_zero_one_of_col_two_zero hρσ hσ hspan sk
    ⟨1, by rw [congr_fun hr0 1]; simp⟩ (by simpa using congr_fun hr0 2)
    (by simpa using congr_fun hr1 2) (fun i ↦ congr_fun hr2 i)

/-- Whenever columns `0` and `1` of `sk.R` are nonzero, columns `0` and `1` of `N` are
proportional. -/
theorem colProp_col_zero_one (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (hr0 : ∃ i : Fin 3, sk.R i 0 ≠ 0)
    (hr1 : ∃ i : Fin 3, sk.R i 1 ≠ 0) :
    ColProp (fun i ↦ N i 0) (fun i ↦ N i 1) := by
  by_contra hnot
  obtain ⟨hr20, hr21, _⟩ := (not_colProp_col_zero_one_iff hρσ hσ hspan sk hr0 hr1).mp hnot
  have hr10 := sk.R_one_zero_ne_zero_of_R_two_zero hr0 hr20
  have hr01 := sk.R_zero_one_ne_zero_of_R_two_zero hr1 hr21
  have hr2 : ∃ i : Fin 3, sk.R i 2 ≠ 0 := by
    by_contra! hcol2
    exact hnot (colProp_col_zero_one_of_col_two_zero hρσ hσ hspan sk hr0 hr20 hr21 hcol2)
  have hperm (π : Equiv.Perm (Fin 3)) (h0' : ∃ i, sk.R i (π 0) ≠ 0)
      (h1' : ∃ i, sk.R i (π 1) ≠ 0)
      (hn' : ¬ ColProp (fun i ↦ N i (π 0)) (fun i ↦ N i (π 1))) :
      sk.R (π 2) (π 0) = 0 ∧ sk.R (π 2) (π 1) = 0 := by
    have h := (not_colProp_col_zero_one_iff hρσ hσ (permMat_span_eq hspan π) (permSkeleton π sk)
      (permSkeleton_col_ne_zero π sk h0') (permSkeleton_col_ne_zero π sk h1')).mp
      ((permMat_colProp_iff π N 0 1).not.mpr hn')
    exact ⟨h.1, h.2.1⟩
  by_cases h02 : ColProp (fun i ↦ N i 0) (fun i ↦ N i 2)
  · have hnot21 : ¬ ColProp (fun i ↦ N i 2) (fun i ↦ N i 1) := fun h21 ↦
      hnot (colProp_trans (sk.col_N_ne_zero hr2) h02 h21)
    exact hr01 (hperm (Equiv.swap 0 2) hr2
      (by simpa [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using hr1)
      (by simpa [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using hnot21)).2
  · exact hr10 (hperm (Equiv.swap 1 2)
      (by simpa [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] using hr0) hr2
      (by simpa [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] using h02)).1

/-- Permutation-invariant form: for any two indices `a b : Fin 3` whose skeleton columns in `sk.R`
are nonzero, columns `a` and `b` of `N` are proportional. -/
theorem colProp_of_cols_ne_zero (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) {a b : Fin 3}
    (ha : ∃ i : Fin 3, sk.R i a ≠ 0) (hb : ∃ i : Fin 3, sk.R i b ≠ 0) :
    ColProp (fun i ↦ N i a) (fun i ↦ N i b) := by
  have hrefl (k : Fin 3) : ColProp (fun i ↦ N i k) (fun i ↦ N i k) :=
    (colProp_iff_det_two _ _).mpr fun _ _ ↦ mul_comm _ _
  have hperm (π : Equiv.Perm (Fin 3)) (h0 : ∃ i, sk.R i (π 0) ≠ 0)
      (h1 : ∃ i, sk.R i (π 1) ≠ 0) :
      ColProp (fun i ↦ N i (π 0)) (fun i ↦ N i (π 1)) :=
    (permMat_colProp_iff π N 0 1).mp <| colProp_col_zero_one hρσ hσ (permMat_span_eq hspan π)
      (permSkeleton π sk) (permSkeleton_col_ne_zero π sk h0) (permSkeleton_col_ne_zero π sk h1)
  have h02 (h0 : ∃ i, sk.R i 0 ≠ 0) (h2 : ∃ i, sk.R i 2 ≠ 0) := hperm (Equiv.swap 1 2)
    (by simpa [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] using h0) h2
  have h21 (h2 : ∃ i, sk.R i 2 ≠ 0) (h1 : ∃ i, sk.R i 1 ≠ 0) := hperm (Equiv.swap 0 2) h2
    (by simpa [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using h1)
  induction a using fin3_cases <;> induction b using fin3_cases
  · exact hrefl 0
  · exact colProp_col_zero_one hρσ hσ hspan sk ha hb
  · exact h02 ha hb
  · exact colProp_symm (colProp_col_zero_one hρσ hσ hspan sk hb ha)
  · exact hrefl 1
  · exact colProp_symm (h21 hb ha)
  · exact colProp_symm (h02 hb ha)
  · exact h21 ha hb
  · exact hrefl 2

end UnconditionalProportionality

/-! ### Proposition 4.1: full twisted hyperplane rigidity for all $n \ge 2$ -/

section MainRigidity

private lemma rank_eq_one_of_perm_two_cols {F : Type*} [Field F] {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ)
    (hσ : σ ≠ RingEquiv.refl F) {M N : Matrix (Fin 3) (Fin 3) F}
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))})
    (sk : MatrixSkeleton M N) (π : Equiv.Perm (Fin 3))
    (h0 : ∃ i : Fin 3, sk.R i (π 0) ≠ 0) (h1 : ∃ i : Fin 3, sk.R i (π 1) ≠ 0)
    (h2 : ∀ i : Fin 3, sk.R i (π 2) = 0) : N.rank = 1 := by
  rw [← permMat_rank π N]
  have hp0 := permSkeleton_col_ne_zero π sk h0; have hp1 := permSkeleton_col_ne_zero π sk h1
  have hspan' := permMat_span_eq hspan π
  exact rank_eq_one_of_two_cols_colProp hρσ hσ hspan' (permSkeleton π sk) hp0 hp1
    (fun i ↦ h2 (π i)) (colProp_col_zero_one hρσ hσ hspan' (permSkeleton π sk) hp0 hp1)

/-- Two-dimensional span-equality rigidity ($n = 2$): if $\rho \neq \sigma$, $\sigma \neq
\mathrm{id}_F$, and nonzero $3 \times 3$ matrices $M, N$ satisfy
$\langle \mathbf{x}, M \mathbf{x}^\rho \rangle = \langle \mathbf{x}, N \mathbf{x}^\sigma \rangle$
for every $\mathbf{x} \in F^3$, then `N.rank = 1`. -/
theorem rank_eq_one_of_span_eq_two {F : Type*} [Field F] {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ)
    (hσ : σ ≠ RingEquiv.refl F) {M N : Matrix (Fin 3) (Fin 3) F} (hM0 : M ≠ 0) (hN0 : N ≠ 0)
    (hspan : ∀ x : Fin 3 → F,
      Submodule.span F {x, M.mulVec (fun i ↦ ρ (x i))} =
        Submodule.span F {x, N.mulVec (fun i ↦ σ (x i))}) : N.rank = 1 := by
  obtain ⟨sk⟩ := exists_matrixSkeleton hspan
  by_cases hp0 : ∃ i : Fin 3, sk.R i 0 ≠ 0
  · by_cases hp1 : ∃ i : Fin 3, sk.R i 1 ≠ 0
    · by_cases hp2 : ∃ i : Fin 3, sk.R i 2 ≠ 0
      · exact rank_eq_one_of_three_cols_colProp sk hp0 hp1
          (colProp_of_cols_ne_zero hρσ hσ hspan sk hp0 hp1)
          (colProp_of_cols_ne_zero hρσ hσ hspan sk hp1 hp2)
      · push Not at hp2
        exact rank_eq_one_of_perm_two_cols hρσ hσ hspan sk (Equiv.refl _) hp0 hp1 hp2
    · push Not at hp1
      by_cases hp2 : ∃ i : Fin 3, sk.R i 2 ≠ 0
      · exact rank_eq_one_of_perm_two_cols hρσ hσ hspan sk (Equiv.swap 1 2)
          (by simpa [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] using hp0)
          (by simpa using hp2) (by simpa using hp1)
      · push Not at hp2
        refine rank_eq_one_of_two_cols_zero hρσ hσ hN0 hspan sk hp0 fun j hj ↦ ?_
        induction j using fin3_cases <;> first | exact absurd rfl hj | exact hp1 | exact hp2
  · push Not at hp0
    by_cases hp1 : ∃ i : Fin 3, sk.R i 1 ≠ 0
    · by_cases hp2 : ∃ i : Fin 3, sk.R i 2 ≠ 0
      · exact rank_eq_one_of_perm_two_cols hρσ hσ hspan sk (Equiv.swap 0 2)
          (by simpa using hp2) (by simpa [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using hp1)
          (by simpa using hp0)
      · push Not at hp2
        refine rank_eq_one_of_two_cols_zero hρσ hσ hN0 hspan sk hp1 fun j hj ↦ ?_
        induction j using fin3_cases <;> first | exact absurd rfl hj | exact hp0 | exact hp2
    · push Not at hp1
      by_cases hp2 : ∃ i : Fin 3, sk.R i 2 ≠ 0
      · refine rank_eq_one_of_two_cols_zero hρσ hσ hN0 hspan sk hp2 fun j hj ↦ ?_
        induction j using fin3_cases <;> first | exact absurd rfl hj | exact hp0 | exact hp1
      · push Not at hp2
        refine rank_eq_one_of_skeleton_zero hρσ hσ hM0 hN0 hspan sk ?_
        ext i j; induction j using fin3_cases <;> first | exact hp0 i | exact hp1 i | exact hp2 i

/-- Case `n = 2` of twisted pure-tensor orthogonality rigidity: if `ρ ≠ σ`,
`σ ≠ RingEquiv.refl F`, and nonzero `3 × 3` matrices `M, N` have equivalent twisted orthogonality
on all null-traced pure tensors, then `N.rank = 1`. -/
theorem rank_eq_one_of_twisted_perp_equiv_two {F : Type*} [Field F] {ρ σ : F ≃+* F}
    (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F) {M N : Matrix (Fin 3) (Fin 3) F}
    (hM0 : M ≠ 0) (hN0 : N ≠ 0)
    (hequiv : ∀ x ξ : Fin 3 → F, x ≠ 0 → ξ ≠ 0 → dotProduct ξ x = 0 →
      (dotProduct ξ (M.mulVec (vecMap ρ.toRingHom x)) = 0 ↔
        dotProduct ξ (N.mulVec (vecMap σ.toRingHom x)) = 0)) :
    N.rank = 1 :=
  rank_eq_one_of_span_eq_two hρσ hσ hM0 hN0
    ((forall_dotProduct_mulVec_iff_span_eq (n := 2) ρ σ M N).mp hequiv)

/-- Full twisted pure-tensor orthogonality rigidity for all `n ≥ 2` and all fields `F`: if
`ρ ≠ σ`, `σ ≠ RingEquiv.refl F`, and nonzero `(n + 1) × (n + 1)` matrices `M, N` satisfy
`ξ · (M *ᵥ x^ρ) = 0 ↔ ξ · (N *ᵥ x^σ) = 0` for every null-traced pure tensor `x ⊗ ξ`, then
`N.rank = 1`. -/
theorem rank_eq_one_of_twisted_perp_equiv {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F)
    {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hM0 : M ≠ 0) (hN0 : N ≠ 0)
    (hequiv : ∀ x ξ : Fin (n + 1) → F, x ≠ 0 → ξ ≠ 0 → dotProduct ξ x = 0 →
      (dotProduct ξ (M.mulVec (vecMap ρ.toRingHom x)) = 0 ↔
        dotProduct ξ (N.mulVec (vecMap σ.toRingHom x)) = 0)) :
    N.rank = 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact rank_eq_one_of_twisted_perp_equiv_two hρσ hσ hM0 hN0 hequiv
  · exact rank_eq_one_of_twisted_perp_equiv_ge_three hn3 hρσ hσ hN0 hequiv

end MainRigidity

end Papers.arxiv_2306_17079
