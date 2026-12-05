module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham Roy, "Generalized Mahler measures of
   Laurent polynomials", arXiv:2308.04601, https://arxiv.org/abs/2308.04601, DOI:
   https://doi.org/10.1007/s11139-023-00814-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04601.ArgumentPrinciple
public import Papers.arxiv_2308_04601.Defs
public import Papers.arxiv_2308_04601.EtaAndJensen

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded Component Theorems (Theorems 7.3 and 1.3), Counterexamples, and Cassaigne–Maillot

This module formalizes the bounded-component Mahler measure identities for Laurent polynomial
families $P_k = k - P$ in $n = m + 1$ variables and in $2$ variables:

- **Theorem 7.3**: `theorem_nvarconstant_inside` (Case (I), all roots
  of the slice polynomial lie strictly inside $|x_j| < a_j$) and `theorem_nvarconstant_outside`
  (Case (II), all roots lie outside $|x_j| \le a_j$).
- **Theorem 1.3**: 2-variable specializations `theorem_constant_y_inside`,
  `theorem_constant_y_outside`, `theorem_constant_x_inside`, and `theorem_constant_x_outside`.
- **Sharpness counterexamples**: `theorem_constant_inside_counterexample` (vanishing leading
  coefficient at the reference slice point) and `theorem_constant_negPow_counterexample` (degree
  jump at $r_0 = 0$ when $v_j > d_j$).
- **Cassaigne–Maillot application (§1)**: `torusImage_varX_add_varY`, `cassaigne_maillot_outside`,
  and `cassaigne_maillot_inside`.

All proofs use standard Lean axioms only.

## Source correspondence

* `Main_Article_Subham_Roy.tex`:
  - Theorem 7.3 (`\label{nvarconstant}`, L983–996): `theorem_nvarconstant_inside`,
    `theorem_nvarconstant_outside`.
  - Theorem 1.3 (`\label{constant}`, L197–215; §4, L487–572): `theorem_constant_y_inside`,
    `theorem_constant_y_outside`, `theorem_constant_x_inside`, `theorem_constant_x_outside`,
    `theorem_constant_inside_counterexample`, `theorem_constant_negPow_counterexample`.
  - §1 Cassaigne–Maillot discussion (L218): `torusImage_varX_add_varY`,
    `cassaigne_maillot_outside`, `cassaigne_maillot_inside`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_04601

open MeasureTheory AddCircle Real UnitAddTorus Complex Polynomial

/-! ### Private Algebraic and Measure-Theoretic Helpers -/

private lemma omitRadius_pos {m : ℕ} (j : Fin (m + 1)) {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) : ∀ l : Fin m, 0 < omitRadius j a l := fun l ↦ by
  rw [omitRadius_apply]
  exact ha (j.succAbove l)

private lemma pairRadii_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ i : Fin 2, 0 < pairRadii a b i := by
  intro i
  fin_cases i
  · simpa only [Fin.zero_eta, pairRadii_zero] using ha
  · simpa only [Fin.mk_one, pairRadii_one] using hb

private lemma omitRadius_one_pairRadii (a b : ℝ) : omitRadius 1 (pairRadii a b) = ![a] := by
  ext i
  fin_cases i
  simp [omitRadius_apply]

private lemma omitRadius_zero_pairRadii (a b : ℝ) : omitRadius 0 (pairRadii a b) = ![b] := by
  ext i
  fin_cases i
  simp [omitRadius_apply]

private lemma insertNth_one_fin2 {α : Type*} (y : α) (u : Fin 1 → α) :
    (1 : Fin 2).insertNth y u = ![u 0, y] := by
  ext i
  fin_cases i
  · exact Fin.insertNth_apply_succAbove (α := fun _ ↦ α) (1 : Fin 2) y u 0
  · exact Fin.insertNth_apply_same (α := fun _ ↦ α) (1 : Fin 2) y u

private lemma torusParam_insertNth_eq {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ)
    (φ : UnitAddCircle) (θ : UnitAddTorus (Fin m)) :
    torusParam a
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) j).symm (φ, θ)) =
      j.insertNth ((a j : ℂ) * fourier 1 φ) (torusParam (omitRadius j a) θ) := by
  ext i
  by_cases hi : i = j
  · subst hi
    simp [torusParam_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [torusParam_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, omitRadius_apply]

private lemma generalizedMahlerMeasure_eq_integral_circleAverage {m : ℕ} (j : Fin (m + 1))
    {a : Fin (m + 1) → ℝ} (ha : ∀ i, 0 < a i) {Q : LaurentPoly (m + 1)} (hQ : Q ≠ 0) :
    generalizedMahlerMeasure a Q =
      ∫ θ : UnitAddTorus (Fin m),
        circleAverage
          (fun z ↦ Real.log ‖evalLaurent Q (j.insertNth z (torusParam (omitRadius j a) θ))‖)
          0 (a j) := by
  have hint := integrable_log_norm_evalLaurent ha hQ
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) j).symm
  have hmp : MeasurePreserving e
      ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin m))))
      (volume : Measure (UnitAddTorus (Fin (m + 1)))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) j).symm
  have hint_prod : Integrable
      (fun p : UnitAddCircle × UnitAddTorus (Fin m) ↦
        Real.log ‖evalLaurent Q (torusParam a (e p))‖)
      ((volume : Measure UnitAddCircle).prod (volume : Measure (UnitAddTorus (Fin m)))) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [generalizedMahlerMeasure_def,
    ← hmp.integral_comp' (fun θ ↦ Real.log ‖evalLaurent Q (torusParam a θ)‖),
    integral_prod_symm _ hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [← integral_unitAddCircle_eq_circleAverage]
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
  dsimp only [e]
  rw [torusParam_insertNth_eq]

private lemma circleAverage_log_norm_evalLaurent_eq_slice {m : ℕ} (j : Fin (m + 1))
    {R : ℝ} (hR : 0 < R) (u : Fin m → ℂ) (Q : LaurentPoly (m + 1))
    (hno : ∀ z : ℂ, ‖z‖ = R → (slicePoly j u Q).eval z ≠ 0) :
    circleAverage (fun z ↦ Real.log ‖evalLaurent Q (j.insertNth z u)‖) 0 R =
      circleAverage (fun z ↦ Real.log ‖(slicePoly j u Q).eval z‖) 0 R -
        (poleOrderVar j Q : ℝ) * Real.log R := by
  have hcongr : Set.EqOn
      (fun z : ℂ ↦ Real.log ‖evalLaurent Q (j.insertNth z u)‖)
      (fun z : ℂ ↦ Real.log ‖(slicePoly j u Q).eval z‖ - (poleOrderVar j Q : ℝ) * Real.log R)
      (Metric.sphere 0 |R|) := by
    intro z hz
    have hz_norm : ‖z‖ = R := by
      simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hR] using hz
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz_norm; linarith
    have heval := eval_slicePoly j u Q hz_ne
    have hslice_ne : (slicePoly j u Q).eval z ≠ 0 := hno z hz_norm
    have hQ_ne : evalLaurent Q (j.insertNth z u) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at heval; exact hslice_ne heval
    have hpow_ne : ‖z ^ (poleOrderVar j Q)‖ ≠ 0 := by
      rw [norm_pow, hz_norm]; exact pow_ne_zero _ hR.ne'
    have hlog := congrArg (fun w : ℂ ↦ Real.log ‖w‖) heval
    rw [norm_mul, Real.log_mul hpow_ne (norm_ne_zero_iff.mpr hQ_ne), norm_pow, hz_norm,
      Real.log_pow] at hlog
    linarith
  rw [Real.circleAverage_congr_sphere hcongr]
  have hint1 : CircleIntegrable (fun z ↦ Real.log ‖(slicePoly j u Q).eval z‖) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    intro z hz
    have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hcont : ContinuousAt (fun w : ℂ ↦ Real.log ‖(slicePoly j u Q).eval w‖) z :=
      (Real.continuousAt_log (norm_ne_zero_iff.mpr (hno z hz_norm))).comp
        (f := fun w : ℂ ↦ ‖(slicePoly j u Q).eval w‖)
        (continuous_norm.comp (slicePoly j u Q).continuous).continuousAt
    exact hcont.continuousWithinAt
  have hint2 : CircleIntegrable (fun _ : ℂ ↦ (poleOrderVar j Q : ℝ) * Real.log R) 0 R :=
    circleIntegrable_const _ _ _
  rw [Real.circleAverage_fun_sub hint1 hint2, Real.circleAverage_const]

private lemma eval_slicePoly_ne_zero_on_sphere {m : ℕ} (j : Fin (m + 1)) {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) {k : ℂ} (hk : k ∉ torusImage a P)
    (θ : UnitAddTorus (Fin m)) {z : ℂ} (hz : ‖z‖ = a j) :
    (slicePoly j (torusParam (omitRadius j a) θ) (familyPoly P k)).eval z ≠ 0 := by
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz; linarith [ha j]
  rw [eval_slicePoly j _ _ hz_ne, evalLaurent_familyPoly]
  refine mul_ne_zero (pow_ne_zero _ hz_ne) ?_
  intro hsub
  apply hk
  rw [mem_torusImage_iff]
  have hunit : ‖z / (a j : ℂ)‖ = 1 := by
    rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg (ha j).le, div_self (ne_of_gt (ha j))]
  let w : Circle := ⟨z / (a j : ℂ), mem_sphere_zero_iff_norm.mpr hunit⟩
  let φ₀ : UnitAddCircle := (AddCircle.homeomorphCircle one_ne_zero).symm w
  have hφ₀ : (fourier 1 φ₀ : ℂ) = z / (a j : ℂ) := by
    have h1 : AddCircle.toCircle φ₀ = w := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
      exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply w
    have h2 : (fourier 1 φ₀ : ℂ) = (AddCircle.toCircle φ₀ : ℂ) := by
      simp [fourier_apply, one_smul]
    rw [h2, h1]
  refine ⟨j.insertNth φ₀ θ, ?_⟩
  have hpar : torusParam a (j.insertNth φ₀ θ) = j.insertNth z (torusParam (omitRadius j a) θ) := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp only [torusParam_apply, Fin.insertNth_apply_same, hφ₀]
      exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (ne_of_gt (ha i)))
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [torusParam_apply, Fin.insertNth_apply_succAbove, omitRadius_apply]
  rw [hpar]
  exact (sub_eq_zero.mp hsub).symm

private lemma familyPoly_ne_zero_of_not_mem_torusImage {n : ℕ} {a : Fin n → ℝ}
    (P : LaurentPoly n) {k : ℂ} (hk : k ∉ torusImage a P) : familyPoly P k ≠ 0 := by
  intro h0
  apply hk
  rw [mem_torusImage_iff]
  refine ⟨0, ?_⟩
  have hev := congrArg (fun Q : LaurentPoly n ↦ evalLaurent Q (torusParam a 0)) h0
  simp only [evalLaurent_familyPoly, evalLaurent_zero] at hev
  exact (sub_eq_zero.mp hev).symm

private lemma coeff_coeffVar {m : ℕ} (j : Fin (m + 1)) (e : ℤ) (Q : LaurentPoly (m + 1))
    (β : Fin m → ℤ) :
    (coeffVar j e Q).coeff β = Q.coeff (j.insertNth e β) := by
  classical
  rw [coeffVar_def, Finsupp.sum, AddMonoidAlgebra.coeff_sum, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply]
  let α₀ : Fin (m + 1) → ℤ := j.insertNth e β
  have hiff : ∀ α : Fin (m + 1) → ℤ, (α j = e ∧ α ∘ j.succAbove = β) ↔ α = α₀ := by
    intro α
    constructor
    · rintro ⟨hj, hcomp⟩
      ext i
      by_cases hi : i = j
      · subst hi; simp [α₀, hj]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
        have := congr_fun hcomp l
        simpa [α₀, Function.comp_def] using this
    · rintro rfl
      refine ⟨by simp [α₀], ?_⟩
      ext l
      simp [α₀]
  by_cases hmem : α₀ ∈ Q.coeff.support
  · rw [Finset.sum_eq_single α₀]
    · have h0 := (hiff α₀).mpr rfl
      simp [α₀, h0.2, AddMonoidAlgebra.coeff_single]
    · intro α _ hne
      by_cases hj : α j = e
      · simp only [hj, ↓reduceIte, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun hcomp ↦ absurd ((hiff α).mp ⟨hj, hcomp⟩) hne
      · simp [hj]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro α hα
      have hne : α ≠ α₀ := fun h ↦ hmem (h ▸ hα)
      by_cases hj : α j = e
      · simp only [hj, ↓reduceIte, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun hcomp ↦ absurd ((hiff α).mp ⟨hj, hcomp⟩) hne
      · simp [hj]

private lemma leadingCoeffVar_ne_zero {m : ℕ} (j : Fin (m + 1)) {Q : LaurentPoly (m + 1)}
    (hQ : Q ≠ 0) : leadingCoeffVar j Q ≠ 0 := by
  classical
  have hcoeff_ne : Q.coeff ≠ 0 := fun h0 ↦ hQ (by ext α; simp [h0])
  have hne : Q.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hcoeff_ne
  obtain ⟨α₀, hα₀, hsup⟩ :=
    Finset.exists_mem_eq_sup Q.coeff.support hne fun α ↦ (α j + (poleOrderVar j Q : ℤ)).toNat
  have hdeg : degVar j Q = (α₀ j + (poleOrderVar j Q : ℤ)).toNat := by
    rw [degVar_def]; exact hsup
  have hle : (-α₀ j).toNat ≤ poleOrderVar j Q := by
    rw [poleOrderVar_def]
    exact Finset.le_sup (f := fun α : Fin (m + 1) → ℤ ↦ (-α j).toNat) hα₀
  have hnonneg : 0 ≤ α₀ j + (poleOrderVar j Q : ℤ) := by
    have h1 : ((-α₀ j).toNat : ℤ) ≤ (poleOrderVar j Q : ℤ) := Int.ofNat_le.mpr hle
    have h2 : -α₀ j ≤ ((-α₀ j).toNat : ℤ) := Int.self_le_toNat _
    linarith
  have hαj : α₀ j = (degVar j Q : ℤ) - (poleOrderVar j Q : ℤ) := by
    have h1 : (degVar j Q : ℤ) = α₀ j + (poleOrderVar j Q : ℤ) := by
      rw [hdeg, Int.toNat_of_nonneg hnonneg]
    linarith
  intro hzero
  have hc0 : (leadingCoeffVar j Q).coeff (α₀ ∘ j.succAbove) = 0 := by simp [hzero]
  rw [leadingCoeffVar_def, coeff_coeffVar] at hc0
  have hins : j.insertNth ((degVar j Q : ℤ) - (poleOrderVar j Q : ℤ)) (α₀ ∘ j.succAbove) = α₀ := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [hαj]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [Function.comp_def]
  rw [hins] at hc0
  exact Finsupp.mem_support_iff.mp hα₀ hc0

private lemma degVar_familyPoly_zero {n : ℕ} (j : Fin n) (P : LaurentPoly n) :
    degVar j (familyPoly P 0) = degVar j P := by
  classical
  have hfam : familyPoly P 0 = -P := by
    rw [familyPoly_def, laurentC_def]
    simp
  rw [degVar_def, degVar_def, poleOrderVar_familyPoly, hfam]
  have hsupp : (-P).coeff.support = P.coeff.support := by
    ext α
    simp [Finsupp.mem_support_iff]
  rw [hsupp]

private lemma degVar_familyPoly_ne_zero {n : ℕ} (j : Fin n) {P : LaurentPoly n}
    (hP_nc : HasNoConstTerm P) {k : ℂ} (hk : k ≠ 0) :
    degVar j (familyPoly P k) = max (degVar j P) (poleOrderVar j P) := by
  classical
  rw [degVar_def, degVar_def, poleOrderVar_familyPoly]
  have hP0 : P.coeff 0 = 0 := by simpa [hasNoConstTerm_iff, constTerm_def] using hP_nc
  have hsupp : (familyPoly P k).coeff.support = insert 0 P.coeff.support := by
    ext α
    simp only [Finset.mem_insert, Finsupp.mem_support_iff, familyPoly_def, laurentC_def,
      AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single]
    by_cases hα : α = 0
    · subst hα
      simp [hP0, hk]
    · simp [hα]
  rw [hsupp, Finset.sup_insert]
  simp [max_comm]

private lemma degVar_familyPoly_le {n : ℕ} (j : Fin n) {P : LaurentPoly n}
    (hP_nc : HasNoConstTerm P) (k : ℂ) :
    degVar j (familyPoly P k) ≤ max (degVar j P) (poleOrderVar j P) := by
  by_cases hk : k = 0
  · subst hk
    rw [degVar_familyPoly_zero]
    exact le_max_left _ _
  · rw [degVar_familyPoly_ne_zero j hP_nc hk]

private lemma rootsInsideCount_le_degVar {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) → ℝ)
    (u : Fin m → ℂ) (Q : LaurentPoly (m + 1)) :
    rootsInsideCount j a u Q ≤ degVar j Q := by
  rw [rootsInsideCount_def]
  exact ((Multiset.card_le_card (Multiset.filter_le _ _)).trans
    (Polynomial.card_roots' (slicePoly j u Q))).trans (natDegree_slicePoly_le j u Q)

private lemma multiset_norm_prod (s : Multiset ℂ) :
    ‖(s.map fun r : ℂ ↦ -r).prod‖ = (s.map fun r : ℂ ↦ ‖r‖).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_neg, ih,
      Multiset.map_cons, Multiset.prod_cons]

private lemma real_log_multiset_prod (s : Multiset ℝ) (hs : ∀ x ∈ s, x ≠ 0) :
    Real.log s.prod = (s.map Real.log).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    have hx : x ≠ 0 := hs x (Multiset.mem_cons_self x s)
    have hs' : ∀ y ∈ s, y ≠ 0 := fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ hs' 0 h0 rfl
    rw [Multiset.prod_cons, Real.log_mul hx hprod, ih hs', Multiset.map_cons, Multiset.sum_cons]

/-! ### Theorem 7.3: Several-Variable Bounded Component Theorem -/

/-- **Theorem 7.3, Case (I)**: Let $\mathfrak{a} \in \mathbb{R}_{>0}^{m+1}$
and $P \in \mathbb{C}[x_1^{\pm 1}, \dots, x_{m+1}^{\pm 1}]$ with no constant term. Let
$V \subseteq \mathbb{C} \setminus \mathcal{K}_{\mathfrak{a}}$ be connected, $k_0, k \in V$, and
assume $v_j \le d_j$ or $k_0 \neq 0$. If all $d_j$ roots of the slice polynomial
$x_j^{v_j} P_{k_0}(a_1, \dots, x_j, \dots, a_{m+1})$ lie strictly inside $|x_j| < a_j$
(i.e. $\varrho_{\mathfrak{a}, k_0}^j = d_j(P_{k_0})$), then
$$\mathrm{m}_{\mathfrak{a}}(P_k) = \nu_{\mathfrak{a}, k}^j \log a_j +
\mathrm{m}_{\widehat{\mathfrak{a}}_j}(P_{F, k}^j).$$ -/
theorem theorem_nvarconstant_inside {m : ℕ} (j : Fin (m + 1)) {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1)) (hP_nc : HasNoConstTerm P)
    {V : Set ℂ} (hV_conn : IsConnected V) (hV_sub : V ⊆ (torusImage a P)ᶜ)
    {k₀ k : ℂ} (hk₀ : k₀ ∈ V) (hk : k ∈ V)
    (hdeg : poleOrderVar j P ≤ degVar j P ∨ k₀ ≠ 0)
    (hinside : rootsInsideCount j a (realSlicePoint j a) (familyPoly P k₀) =
      degVar j (familyPoly P k₀)) :
    generalizedMahlerMeasure a (familyPoly P k) =
      (laurentOrder j a (realSlicePoint j a) (familyPoly P k) : ℝ) * Real.log (a j) +
        generalizedMahlerMeasure (omitRadius j a) (leadingCoeffVar j (familyPoly P k)) := by
  have hk_not : k ∉ torusImage a P := hV_sub hk
  have hQ_ne : familyPoly P k ≠ 0 := familyPoly_ne_zero_of_not_mem_torusImage P hk_not
  have hlc_ne : leadingCoeffVar j (familyPoly P k) ≠ 0 := leadingCoeffVar_ne_zero j hQ_ne
  have ha' : ∀ l, 0 < omitRadius j a l := omitRadius_pos j ha
  have hroots_eq : ∀ θ : UnitAddTorus (Fin m),
      rootsInsideCount j a (torusParam (omitRadius j a) θ) (familyPoly P k) =
        degVar j (familyPoly P k₀) := by
    intro θ
    rw [← hinside, realSlicePoint_eq_torusParam_zero]
    exact rootsInsideCount_const_on_connected j ha P hV_conn hV_sub hk hk₀
  have hdeg_eq : degVar j (familyPoly P k) = degVar j (familyPoly P k₀) := by
    rcases hdeg with hle | hk₀_ne
    · have h1 : ∀ c : ℂ, degVar j (familyPoly P c) = degVar j P := by
        intro c
        by_cases hc : c = 0
        · subst hc; exact degVar_familyPoly_zero j P
        · rw [degVar_familyPoly_ne_zero j hP_nc hc, max_eq_left hle]
      rw [h1 k, h1 k₀]
    · have hk₀_deg : degVar j (familyPoly P k₀) = max (degVar j P) (poleOrderVar j P) :=
        degVar_familyPoly_ne_zero j hP_nc hk₀_ne
      have hge : degVar j (familyPoly P k₀) ≤ degVar j (familyPoly P k) := by
        rw [← hroots_eq 0]
        exact rootsInsideCount_le_degVar j a _ _
      exact le_antisymm ((degVar_familyPoly_le j hP_nc k).trans_eq hk₀_deg.symm) hge
  have hnu : (laurentOrder j a (realSlicePoint j a) (familyPoly P k) : ℝ) =
      (degVar j (familyPoly P k) : ℝ) - (poleOrderVar j (familyPoly P k) : ℝ) := by
    rw [laurentOrder_def, realSlicePoint_eq_torusParam_zero, hroots_eq 0, ← hdeg_eq]
    push_cast
    ring
  rw [generalizedMahlerMeasure_eq_integral_circleAverage j ha hQ_ne,
    generalizedMahlerMeasure_def]
  have hae_lc : ∀ᵐ θ : UnitAddTorus (Fin m),
      evalLaurent (leadingCoeffVar j (familyPoly P k)) (torusParam (omitRadius j a) θ) ≠ 0 :=
    compl_mem_ae_iff.mpr (volume_evalLaurent_eq_zero ha' hlc_ne)
  have hae_eq :
      (fun θ : UnitAddTorus (Fin m) ↦
        circleAverage
          (fun z ↦ Real.log ‖evalLaurent (familyPoly P k)
            (j.insertNth z (torusParam (omitRadius j a) θ))‖) 0 (a j)) =ᵐ[volume]
      fun θ : UnitAddTorus (Fin m) ↦
        (laurentOrder j a (realSlicePoint j a) (familyPoly P k) : ℝ) * Real.log (a j) +
          Real.log ‖evalLaurent (leadingCoeffVar j (familyPoly P k))
            (torusParam (omitRadius j a) θ)‖ := by
    filter_upwards [hae_lc] with θ hlc_θ
    let p : Polynomial ℂ := slicePoly j (torusParam (omitRadius j a) θ) (familyPoly P k)
    have hno : ∀ z : ℂ, ‖z‖ = a j → p.eval z ≠ 0 := fun z hz ↦
      eval_slicePoly_ne_zero_on_sphere j ha P hk_not θ hz
    rw [circleAverage_log_norm_evalLaurent_eq_slice j (ha j) _ (familyPoly P k) hno,
      circleAverage_log_norm_eval_poly (ha j) p]
    have hcoeff_ne : p.coeff (degVar j (familyPoly P k)) ≠ 0 := by
      rwa [coeff_degVar_slicePoly]
    have hp_deg : p.natDegree = degVar j (familyPoly P k) :=
      le_antisymm (natDegree_slicePoly_le j _ _) (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
    have hp_lc : p.leadingCoeff =
        evalLaurent (leadingCoeffVar j (familyPoly P k)) (torusParam (omitRadius j a) θ) := by
      rw [Polynomial.leadingCoeff, hp_deg, coeff_degVar_slicePoly]
    have hp_roots_card : p.roots.card = degVar j (familyPoly P k) := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hp_deg]
    have hfilt_card : (p.roots.filter fun z ↦ ‖z‖ < a j).card = p.roots.card := by
      rw [hp_roots_card, hdeg_eq, ← hroots_eq θ, rootsInsideCount_def]
    have hfilt_eq : p.roots.filter (fun z ↦ ‖z‖ < a j) = p.roots :=
      Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hfilt_card.ge
    have hall_lt : ∀ r ∈ p.roots, ‖r‖ < a j := by
      intro r hr
      rw [← hfilt_eq, Multiset.mem_filter] at hr
      exact hr.2
    have hsum : (p.roots.map fun r ↦ Real.log (max ‖r‖ (a j))).sum =
        (degVar j (familyPoly P k) : ℝ) * Real.log (a j) := by
      have hmap : p.roots.map (fun r ↦ Real.log (max ‖r‖ (a j))) =
          p.roots.map (fun _ ↦ Real.log (a j)) :=
        Multiset.map_congr rfl fun r hr ↦ by rw [max_eq_right (hall_lt r hr).le]
      rw [hmap, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hp_roots_card]
    rw [hp_lc, hsum, hnu]
    ring
  rw [integral_congr_ae hae_eq,
    integral_add (integrable_const _) (integrable_log_norm_evalLaurent ha' hlc_ne)]
  simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]

/-- **Theorem 7.3, Case (II)**: Let
$\mathfrak{a} \in \mathbb{R}_{>0}^{m+1}$ and
$P \in \mathbb{C}[x_1^{\pm 1}, \dots, x_{m+1}^{\pm 1}]$. Let
$V \subseteq \mathbb{C} \setminus \mathcal{K}_{\mathfrak{a}}$ be connected and $k_0, k \in V$.
If all roots of the slice polynomial $x_j^{v_j} P_{k_0}(a_1, \dots, x_j, \dots, a_{m+1})$ lie
outside $|x_j| < a_j$ (i.e. $\varrho_{\mathfrak{a}, k_0}^j = 0$), then
$$\mathrm{m}_{\mathfrak{a}}(P_k) = \nu_{\mathfrak{a}, k}^j \log a_j +
\mathrm{m}_{\widehat{\mathfrak{a}}_j}(P_{f, k}^j).$$ -/
theorem theorem_nvarconstant_outside {m : ℕ} (j : Fin (m + 1)) {a : Fin (m + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (P : LaurentPoly (m + 1))
    {V : Set ℂ} (hV_conn : IsConnected V) (hV_sub : V ⊆ (torusImage a P)ᶜ)
    {k₀ k : ℂ} (hk₀ : k₀ ∈ V) (hk : k ∈ V)
    (houtside : rootsInsideCount j a (realSlicePoint j a) (familyPoly P k₀) = 0) :
    generalizedMahlerMeasure a (familyPoly P k) =
      (laurentOrder j a (realSlicePoint j a) (familyPoly P k) : ℝ) * Real.log (a j) +
        generalizedMahlerMeasure (omitRadius j a) (constCoeffVar j (familyPoly P k)) := by
  have hk_not : k ∉ torusImage a P := hV_sub hk
  have hQ_ne : familyPoly P k ≠ 0 := familyPoly_ne_zero_of_not_mem_torusImage P hk_not
  have ha' : ∀ l, 0 < omitRadius j a l := omitRadius_pos j ha
  have hroots_zero : ∀ θ : UnitAddTorus (Fin m),
      rootsInsideCount j a (torusParam (omitRadius j a) θ) (familyPoly P k) = 0 := by
    intro θ
    rw [← houtside, realSlicePoint_eq_torusParam_zero]
    exact rootsInsideCount_const_on_connected j ha P hV_conn hV_sub hk hk₀
  have hcc_ne : constCoeffVar j (familyPoly P k) ≠ 0 := by
    intro h0
    let p := slicePoly j (torusParam (omitRadius j a) 0) (familyPoly P k)
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hno := eval_slicePoly_ne_zero_on_sphere j ha P hk_not 0
        (z := (a j : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg (ha j).le])
      exact hno (by simp [p, hp0])
    have hev0 : p.eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_slicePoly, h0, evalLaurent_zero]
    have hmem : (0 : ℂ) ∈ p.roots.filter (fun z ↦ ‖z‖ < a j) := by
      rw [Multiset.mem_filter]
      exact ⟨(Polynomial.mem_roots hp_ne).mpr hev0, by simpa using ha j⟩
    have hpos : 0 < (p.roots.filter (fun z ↦ ‖z‖ < a j)).card :=
      Multiset.card_pos.mpr fun h ↦ by simp [h] at hmem
    have hcard0 : (p.roots.filter (fun z ↦ ‖z‖ < a j)).card = 0 := by
      rw [← rootsInsideCount_def]
      exact hroots_zero 0
    omega
  have hnu : (laurentOrder j a (realSlicePoint j a) (familyPoly P k) : ℝ) =
      -(poleOrderVar j (familyPoly P k) : ℝ) := by
    rw [laurentOrder_def, realSlicePoint_eq_torusParam_zero, hroots_zero 0]
    simp
  rw [generalizedMahlerMeasure_eq_integral_circleAverage j ha hQ_ne,
    generalizedMahlerMeasure_def]
  have hae_cc : ∀ᵐ θ : UnitAddTorus (Fin m),
      evalLaurent (constCoeffVar j (familyPoly P k)) (torusParam (omitRadius j a) θ) ≠ 0 :=
    compl_mem_ae_iff.mpr (volume_evalLaurent_eq_zero ha' hcc_ne)
  have hae_eq :
      (fun θ : UnitAddTorus (Fin m) ↦
        circleAverage
          (fun z ↦ Real.log ‖evalLaurent (familyPoly P k)
            (j.insertNth z (torusParam (omitRadius j a) θ))‖) 0 (a j)) =ᵐ[volume]
      fun θ : UnitAddTorus (Fin m) ↦
        (laurentOrder j a (realSlicePoint j a) (familyPoly P k) : ℝ) * Real.log (a j) +
          Real.log ‖evalLaurent (constCoeffVar j (familyPoly P k))
            (torusParam (omitRadius j a) θ)‖ := by
    filter_upwards [hae_cc] with θ hcc_θ
    let p : Polynomial ℂ := slicePoly j (torusParam (omitRadius j a) θ) (familyPoly P k)
    have hno : ∀ z : ℂ, ‖z‖ = a j → p.eval z ≠ 0 := fun z hz ↦
      eval_slicePoly_ne_zero_on_sphere j ha P hk_not θ hz
    have hp_ne : p ≠ 0 := by
      intro hp0
      exact hno (a j : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (ha j).le])
        (by simp [hp0])
    rw [circleAverage_log_norm_evalLaurent_eq_slice j (ha j) _ (familyPoly P k) hno,
      circleAverage_log_norm_eval_poly (ha j) p]
    have hfilt_zero : p.roots.filter (fun z ↦ ‖z‖ < a j) = 0 :=
      Multiset.card_eq_zero.mp (by rw [← rootsInsideCount_def]; exact hroots_zero θ)
    have hall_ge : ∀ r ∈ p.roots, a j ≤ ‖r‖ := by
      intro r hr
      by_contra hlt
      push Not at hlt
      have hmem : r ∈ p.roots.filter (fun z ↦ ‖z‖ < a j) :=
        Multiset.mem_filter.mpr ⟨hr, hlt⟩
      rw [hfilt_zero] at hmem
      exact Multiset.notMem_zero r hmem
    have hsplit : p = Polynomial.C p.leadingCoeff *
        (p.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
      (IsAlgClosed.splits p).eq_prod_roots
    have hev0_eq : p.eval 0 = p.leadingCoeff * (p.roots.map fun r ↦ -r).prod := by
      conv_lhs => rw [hsplit]
      simp [Polynomial.eval_multiset_prod, Multiset.map_map]
    have hnorm0 : ‖p.eval 0‖ = ‖p.leadingCoeff‖ * (p.roots.map fun r ↦ ‖r‖).prod := by
      rw [hev0_eq, norm_mul, multiset_norm_prod]
    have hlc_pos : ‖p.leadingCoeff‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
    have hroots_pos : ∀ x ∈ p.roots.map (fun r ↦ ‖r‖), x ≠ 0 := by
      intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      linarith [ha j, hall_ge r hr]
    have hprod_ne : (p.roots.map fun r ↦ ‖r‖).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 ↦ hroots_pos 0 h0 rfl
    have hlog0 : Real.log ‖p.eval 0‖ =
        Real.log ‖p.leadingCoeff‖ + (p.roots.map fun r ↦ Real.log ‖r‖).sum := by
      rw [hnorm0, Real.log_mul hlc_pos hprod_ne, real_log_multiset_prod _ hroots_pos,
        Multiset.map_map]
      rfl
    have hmap : p.roots.map (fun r ↦ Real.log (max ‖r‖ (a j))) =
        p.roots.map (fun r ↦ Real.log ‖r‖) :=
      Multiset.map_congr rfl fun r hr ↦ by rw [max_eq_left (hall_ge r hr)]
    have hp0 : p.eval 0 =
        evalLaurent (constCoeffVar j (familyPoly P k)) (torusParam (omitRadius j a) θ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_slicePoly]
    rw [hmap, ← hlog0, hp0, hnu]
    ring
  rw [integral_congr_ae hae_eq,
    integral_add (integrable_const _) (integrable_log_norm_evalLaurent ha' hcc_ne)]
  simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]

/-! ### Theorem 1.3: Two-Variable Specialization -/

/-- **Theorem 1.3, item (i), inside case**: for $a, b > 0$,
$Q \in \mathbb{C}[x^{\pm 1}, y^{\pm 1}]$ with no constant term, connected
$V \subseteq \mathbb{C} \setminus \mathcal{R}_{a, b}$ with $r_0, r \in V$, assuming
$v_2 \le d_y$ or $r_0 \neq 0$, if all $d_y$ roots of $y^{v_2} Q_{r_0}(a, y)$ lie inside $|y| < b$,
then $\mathrm{m}_{a, b}(Q_r) - \nu_{a, b, r}^2 \log b = \mathrm{m}_a(Q_{F, r}^y)$. -/
theorem theorem_constant_y_inside {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Q : LaurentPoly 2)
    (hQ_nc : HasNoConstTerm Q) {V : Set ℂ} (hV_conn : IsConnected V)
    (hV_sub : V ⊆ (torusImage (pairRadii a b) Q)ᶜ) {r₀ r : ℂ} (hr₀ : r₀ ∈ V) (hr : r ∈ V)
    (hdeg : poleOrderVar 1 Q ≤ degVar 1 Q ∨ r₀ ≠ 0)
    (hinside : rootsInsideCount 1 (pairRadii a b) (realSlicePoint 1 (pairRadii a b))
      (familyPoly Q r₀) = degVar 1 (familyPoly Q r₀)) :
    generalizedMahlerMeasure2 a b (familyPoly Q r) -
        (laurentOrder 1 (pairRadii a b) (realSlicePoint 1 (pairRadii a b))
          (familyPoly Q r) : ℝ) * Real.log b =
      generalizedMahlerMeasure ![a] (leadingCoeffVar 1 (familyPoly Q r)) := by
  have h := theorem_nvarconstant_inside 1 (pairRadii_pos ha hb) Q hQ_nc hV_conn hV_sub
    hr₀ hr hdeg hinside
  rw [← generalizedMahlerMeasure2_def, pairRadii_one, omitRadius_one_pairRadii] at h
  linarith

/-- **Theorem 1.3, item (i), outside case**: for $a, b > 0$,
$Q \in \mathbb{C}[x^{\pm 1}, y^{\pm 1}]$, connected
$V \subseteq \mathbb{C} \setminus \mathcal{R}_{a, b}$ with $r_0, r \in V$, if all roots of
$y^{v_2} Q_{r_0}(a, y)$ lie outside $|y| < b$, then
$\mathrm{m}_{a, b}(Q_r) - \nu_{a, b, r}^2 \log b = \mathrm{m}_a(Q_{f, r}^y)$. -/
theorem theorem_constant_y_outside {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Q : LaurentPoly 2)
    {V : Set ℂ} (hV_conn : IsConnected V) (hV_sub : V ⊆ (torusImage (pairRadii a b) Q)ᶜ)
    {r₀ r : ℂ} (hr₀ : r₀ ∈ V) (hr : r ∈ V)
    (houtside : rootsInsideCount 1 (pairRadii a b) (realSlicePoint 1 (pairRadii a b))
      (familyPoly Q r₀) = 0) :
    generalizedMahlerMeasure2 a b (familyPoly Q r) -
        (laurentOrder 1 (pairRadii a b) (realSlicePoint 1 (pairRadii a b))
          (familyPoly Q r) : ℝ) * Real.log b =
      generalizedMahlerMeasure ![a] (constCoeffVar 1 (familyPoly Q r)) := by
  have h := theorem_nvarconstant_outside 1 (pairRadii_pos ha hb) Q hV_conn hV_sub
    hr₀ hr houtside
  rw [← generalizedMahlerMeasure2_def, pairRadii_one, omitRadius_one_pairRadii] at h
  linarith

/-- **Theorem 1.3, item (ii), inside case**: for $a, b > 0$,
$Q \in \mathbb{C}[x^{\pm 1}, y^{\pm 1}]$ with no constant term, connected
$V \subseteq \mathbb{C} \setminus \mathcal{R}_{a, b}$ with $r_0, r \in V$, assuming
$v_1 \le d_x$ or $r_0 \neq 0$, if all $d_x$ roots of $x^{v_1} Q_{r_0}(x, b)$ lie inside $|x| < a$,
then $\mathrm{m}_{a, b}(Q_r) - \nu_{a, b, r}^1 \log a = \mathrm{m}_b(Q_{F, r}^x)$. -/
theorem theorem_constant_x_inside {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Q : LaurentPoly 2)
    (hQ_nc : HasNoConstTerm Q) {V : Set ℂ} (hV_conn : IsConnected V)
    (hV_sub : V ⊆ (torusImage (pairRadii a b) Q)ᶜ) {r₀ r : ℂ} (hr₀ : r₀ ∈ V) (hr : r ∈ V)
    (hdeg : poleOrderVar 0 Q ≤ degVar 0 Q ∨ r₀ ≠ 0)
    (hinside : rootsInsideCount 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
      (familyPoly Q r₀) = degVar 0 (familyPoly Q r₀)) :
    generalizedMahlerMeasure2 a b (familyPoly Q r) -
        (laurentOrder 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
          (familyPoly Q r) : ℝ) * Real.log a =
      generalizedMahlerMeasure ![b] (leadingCoeffVar 0 (familyPoly Q r)) := by
  have h := theorem_nvarconstant_inside 0 (pairRadii_pos ha hb) Q hQ_nc hV_conn hV_sub
    hr₀ hr hdeg hinside
  rw [← generalizedMahlerMeasure2_def, pairRadii_zero, omitRadius_zero_pairRadii] at h
  linarith

/-- **Theorem 1.3, item (ii), outside case**: for $a, b > 0$,
$Q \in \mathbb{C}[x^{\pm 1}, y^{\pm 1}]$, connected
$V \subseteq \mathbb{C} \setminus \mathcal{R}_{a, b}$ with $r_0, r \in V$, if all roots of
$x^{v_1} Q_{r_0}(x, b)$ lie outside $|x| < a$, then
$\mathrm{m}_{a, b}(Q_r) - \nu_{a, b, r}^1 \log a = \mathrm{m}_b(Q_{f, r}^x)$. -/
theorem theorem_constant_x_outside {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (Q : LaurentPoly 2)
    {V : Set ℂ} (hV_conn : IsConnected V) (hV_sub : V ⊆ (torusImage (pairRadii a b) Q)ᶜ)
    {r₀ r : ℂ} (hr₀ : r₀ ∈ V) (hr : r ∈ V)
    (houtside : rootsInsideCount 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
      (familyPoly Q r₀) = 0) :
    generalizedMahlerMeasure2 a b (familyPoly Q r) -
        (laurentOrder 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
          (familyPoly Q r) : ℝ) * Real.log a =
      generalizedMahlerMeasure ![b] (constCoeffVar 0 (familyPoly Q r)) := by
  have h := theorem_nvarconstant_outside 0 (pairRadii_pos ha hb) Q hV_conn hV_sub
    hr₀ hr houtside
  rw [← generalizedMahlerMeasure2_def, pairRadii_zero, omitRadius_zero_pairRadii] at h
  linarith

/-! ### Case-1 Sharpness Counterexamples for Theorem 1.3 / Theorem 7.3 -/

private lemma generalizedMahlerMeasure_fin1_eq_circleAverage (a : ℝ) (Q : LaurentPoly 1) :
    generalizedMahlerMeasure ![a] Q =
      circleAverage (fun x ↦ Real.log ‖evalLaurent Q ![x]‖) 0 a := by
  rw [generalizedMahlerMeasure_def]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle)
      (volume : Measure (UnitAddTorus (Fin 1))) (volume : Measure UnitAddCircle) :=
    volume_preserving_funUnique (Fin 1) UnitAddCircle
  rw [← integral_unitAddCircle_eq_circleAverage,
    ← hmp.integral_comp' (fun θ₀ ↦ Real.log ‖evalLaurent Q ![(a : ℂ) * fourier 1 θ₀]‖)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hpar : torusParam ![a] θ =
      ![(a : ℂ) * fourier 1 ((MeasurableEquiv.funUnique (Fin 1) UnitAddCircle) θ)] := by
    ext i; fin_cases i; simp [torusParam_apply, MeasurableEquiv.funUnique_apply]
  dsimp only [Function.comp_def]
  rw [hpar]

private lemma exists_unitAddCircle_fourier_eq {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ φ : UnitAddCircle, (fourier 1 φ : ℂ) = u := by
  let w : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  refine ⟨(AddCircle.homeomorphCircle one_ne_zero).symm w, ?_⟩
  have h1 : AddCircle.toCircle ((AddCircle.homeomorphCircle one_ne_zero).symm w) = w := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply w
  have h2 : (fourier 1 ((AddCircle.homeomorphCircle one_ne_zero).symm w) : ℂ) =
      (AddCircle.toCircle ((AddCircle.homeomorphCircle one_ne_zero).symm w) : ℂ) := by
    simp [fourier_apply, one_smul]
  rw [h2, h1]

private lemma connectedComponentIn_subset_ball_of_sphere_subset {S : Set ℂ} {c x : ℂ} {r : ℝ}
    (hsphere : Metric.sphere c r ⊆ S) (hx_ball : x ∈ Metric.ball c r) (hx_not : x ∉ S) :
    connectedComponentIn Sᶜ x ⊆ Metric.ball c r := by
  have hsub : connectedComponentIn Sᶜ x ⊆ Metric.ball c r ∪ (Metric.closedBall c r)ᶜ := by
    intro z hz
    have hzS : z ∉ S := connectedComponentIn_subset Sᶜ x hz
    have hz_ne : dist z c ≠ r := fun h ↦ hzS (hsphere h)
    rcases lt_or_gt_of_ne hz_ne with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr (by simp [Metric.mem_closedBall, not_le.mpr hgt])
  have hdisj : Disjoint (Metric.ball c r) (Metric.closedBall c r)ᶜ :=
    Set.disjoint_compl_right_iff_subset.mpr Metric.ball_subset_closedBall
  have hne : (connectedComponentIn Sᶜ x ∩ Metric.ball c r).Nonempty :=
    ⟨x, mem_connectedComponentIn hx_not, hx_ball⟩
  have hnot_out : ¬ (connectedComponentIn Sᶜ x ∩ (Metric.closedBall c r)ᶜ).Nonempty := by
    intro hout
    have hsplit := isPreconnected_connectedComponentIn (F := Sᶜ) (x := x)
      (Metric.ball c r) (Metric.closedBall c r)ᶜ
      Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl hsub hne hout
    obtain ⟨w, _, hw1, hw2⟩ := hsplit
    exact Set.disjoint_left.mp hdisj hw1 hw2
  intro z hz
  rcases hsub hz with h1 | h2
  · exact h1
  · exact absurd ⟨z, hz, h2⟩ hnot_out

/-- **Counterexample 1 (vanishing leading coefficient at the reference slice)**: for
$Q(x, y) = (x - 1) y^2 + 10 x y + x$ (no constant term), $a = b = 1$, and $r_0 = 0$:
- $0 \notin \mathcal{R}_{1, 1}$ and the component of $\mathbb{C} \setminus \mathcal{R}_{1, 1}$
  containing $0$ is bounded (since $\{|z - 1| = 10\} \subseteq \mathcal{R}_{1, 1}$),
- the slice polynomial $Q_0(1, y) = -10 y - 1$ has all of its finite roots strictly inside
  $|y| < 1$ (its unique finite root is $y = -1/10$),
- yet $\varrho_{1, 1, 0}^2(1) = 1 \neq 2 = d_y(Q_0)$ because $Q_{F, 0}^y(1) = 0$,
- and $\mathrm{m}_{1, 1}(Q_0) \neq \nu_{1, 1, 0}^2 \log 1 + \mathrm{m}_1(Q_{F, 0}^y)$
  (the left-hand side is at least $\log 7 > 0$ whereas the right-hand side is $0$). -/
theorem theorem_constant_inside_counterexample :
    ∃ Q : LaurentPoly 2,
      HasNoConstTerm Q ∧
      (0 : ℂ) ∉ torusImage (pairRadii 1 1) Q ∧
      Bornology.IsBounded (connectedComponentIn (torusImage (pairRadii 1 1) Q)ᶜ 0) ∧
      (∀ z ∈ (slicePoly 1 (realSlicePoint 1 (pairRadii 1 1)) (familyPoly Q 0)).roots, ‖z‖ < 1) ∧
      rootsInsideCount 1 (pairRadii 1 1) (realSlicePoint 1 (pairRadii 1 1)) (familyPoly Q 0) = 1 ∧
      degVar 1 (familyPoly Q 0) = 2 ∧
      generalizedMahlerMeasure2 1 1 (familyPoly Q 0) ≠
        (laurentOrder 1 (pairRadii 1 1) (realSlicePoint 1 (pairRadii 1 1))
            (familyPoly Q 0) : ℝ) * Real.log 1 +
          generalizedMahlerMeasure (omitRadius 1 (pairRadii 1 1))
            (leadingCoeffVar 1 (familyPoly Q 0)) := by
  classical
  let m₁ : Fin 2 → ℤ := ![1, 2]
  let m₂ : Fin 2 → ℤ := ![0, 2]
  let m₃ : Fin 2 → ℤ := ![1, 1]
  let m₄ : Fin 2 → ℤ := ![1, 0]
  let Q : LaurentPoly 2 :=
    laurentMonomial m₁ 1 + laurentMonomial m₂ (-1) +
      laurentMonomial m₃ 10 + laurentMonomial m₄ 1
  have hm_ne : m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₁ ≠ m₄ ∧ m₂ ≠ m₃ ∧ m₂ ≠ m₄ ∧ m₃ ≠ m₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h
      have h0 := congr_fun h 0
      have h1 := congr_fun h 1
      simp [m₁, m₂, m₃, m₄] at h0 h1
  have hm_ne0 : m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₃ ≠ 0 ∧ m₄ ≠ 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · intro h
      have h0 := congr_fun h 0
      have h1 := congr_fun h 1
      simp [m₁, m₂, m₃, m₄] at h0 h1
  have hQ_coeff : ∀ α : Fin 2 → ℤ,
      Q.coeff α =
        (if α = m₁ then 1 else 0) + (if α = m₂ then -1 else 0) +
        (if α = m₃ then 10 else 0) + (if α = m₄ then 1 else 0) := by
    intro α
    simp only [Q, laurentMonomial_def, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have hQ_nc : HasNoConstTerm Q := by
    rw [hasNoConstTerm_iff, constTerm_def, hQ_coeff]
    simp [hm_ne0.1.symm, hm_ne0.2.1.symm, hm_ne0.2.2.1.symm, hm_ne0.2.2.2.symm]
  have hQ_eval : ∀ x y : ℂ,
      evalLaurent Q ![x, y] = (x - 1) * y ^ 2 + 10 * x * y + x := by
    intro x y
    simp only [Q, evalLaurent_add, evalLaurent_laurentMonomial, Fin.prod_univ_two,
      m₁, m₂, m₃, m₄, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_one, zpow_zero, zpow_two]
    ring
  have hnorm_ge : ∀ θ : UnitAddTorus (Fin 2),
      (7 : ℝ) ≤ ‖evalLaurent Q (torusParam (pairRadii 1 1) θ)‖ := by
    intro θ
    have hab := pairRadii_pos zero_lt_one zero_lt_one
    have hx_norm : ‖torusParam (pairRadii 1 1) θ 0‖ = 1 := by
      rw [norm_torusParam hab θ 0, pairRadii_zero]
    have hy_norm : ‖torusParam (pairRadii 1 1) θ 1‖ = 1 := by
      rw [norm_torusParam hab θ 1, pairRadii_one]
    have hvec : torusParam (pairRadii 1 1) θ =
        ![torusParam (pairRadii 1 1) θ 0, torusParam (pairRadii 1 1) θ 1] := by
      ext i; fin_cases i <;> rfl
    rw [hvec, hQ_eval]
    set x := torusParam (pairRadii 1 1) θ 0
    set y := torusParam (pairRadii 1 1) θ 1
    have h1 : ‖10 * x * y‖ = 10 := by
      rw [norm_mul, norm_mul, hx_norm, hy_norm]; norm_num
    have h2 : ‖(x - 1) * y ^ 2 + x‖ ≤ 3 := by
      calc ‖(x - 1) * y ^ 2 + x‖
          ≤ ‖(x - 1) * y ^ 2‖ + ‖x‖ := norm_add_le _ _
        _ = ‖x - 1‖ * ‖y‖ ^ 2 + ‖x‖ := by rw [norm_mul, norm_pow]
        _ ≤ (‖x‖ + ‖(1 : ℂ)‖) * ‖y‖ ^ 2 + ‖x‖ := by
          gcongr; exact norm_sub_le x 1
        _ = 3 := by rw [hx_norm, hy_norm, norm_one]; norm_num
    have h3 : ‖10 * x * y‖ - ‖(x - 1) * y ^ 2 + x‖ ≤
        ‖10 * x * y + ((x - 1) * y ^ 2 + x)‖ := by
      have htri := norm_add_le (10 * x * y + ((x - 1) * y ^ 2 + x)) (-((x - 1) * y ^ 2 + x))
      rw [add_neg_cancel_right, norm_neg] at htri
      linarith
    have heq : (x - 1) * y ^ 2 + 10 * x * y + x = 10 * x * y + ((x - 1) * y ^ 2 + x) := by ring
    rw [heq]
    linarith
  have h0_not : (0 : ℂ) ∉ torusImage (pairRadii 1 1) Q := by
    rw [mem_torusImage_iff]
    rintro ⟨θ, hθ⟩
    have h7 := hnorm_ge θ
    rw [hθ, norm_zero] at h7
    linarith
  have hQ_supp : Q.coeff.support = {m₁, m₂, m₃, m₄} := by
    ext α
    simp only [Finsupp.mem_support_iff, hQ_coeff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : α = m₁
    · subst h1; simp [hm_ne.1, hm_ne.2.1, hm_ne.2.2.1]
    · by_cases h2 : α = m₂
      · subst h2; simp [hm_ne.1.symm, hm_ne.2.2.2.1, hm_ne.2.2.2.2.1]
      · by_cases h3 : α = m₃
        · subst h3; simp [hm_ne.2.1.symm, hm_ne.2.2.2.1.symm, hm_ne.2.2.2.2.2]
        · by_cases h4 : α = m₄
          · subst h4
            simp [hm_ne.2.2.1.symm, hm_ne.2.2.2.2.1.symm, hm_ne.2.2.2.2.2.symm]
          · simp [h1, h2, h3, h4]
  have hpole : poleOrderVar 1 Q = 0 := by
    rw [poleOrderVar_def, hQ_supp]
    simp [m₁, m₂, m₃, m₄]
  have hdegQ : degVar 1 Q = 2 := by
    rw [degVar_def, hpole, hQ_supp]
    simp [m₁, m₂, m₃, m₄]
  have hdeg0 : degVar 1 (familyPoly Q 0) = 2 := by
    rw [degVar_familyPoly_zero, hdegQ]
  have hslice_eq : slicePoly 1 (realSlicePoint 1 (pairRadii 1 1)) (familyPoly Q 0) =
      Polynomial.C (-10 : ℂ) * (Polynomial.X - Polynomial.C (-1 / 10 : ℂ)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : ({0}ᶜ : Set ℂ).Infinite := (Set.finite_singleton (0 : ℂ)).infinite_compl
    refine hinf.mono fun y hy ↦ ?_
    have hy0 : y ≠ 0 := hy
    have hins : (1 : Fin 2).insertNth y (realSlicePoint 1 (pairRadii 1 1)) = ![1, y] := by
      rw [insertNth_one_fin2]
      simp [realSlicePoint_apply]
    simp only [Set.mem_ofPred_eq, eval_slicePoly 1 _ _ hy0, poleOrderVar_familyPoly, hpole,
      pow_zero, one_mul, evalLaurent_familyPoly, hins, hQ_eval, eval_mul, eval_sub, eval_X, eval_C]
    ring
  have hroots : (slicePoly 1 (realSlicePoint 1 (pairRadii 1 1)) (familyPoly Q 0)).roots =
      {(-1 / 10 : ℂ)} := by
    rw [hslice_eq, Polynomial.roots_C_mul _ (by norm_num), Polynomial.roots_X_sub_C]
  have hall_lt :
      ∀ z ∈ (slicePoly 1 (realSlicePoint 1 (pairRadii 1 1)) (familyPoly Q 0)).roots, ‖z‖ < 1 := by
    intro z hz
    rw [hroots, Multiset.mem_singleton] at hz
    subst hz
    rw [norm_div, norm_neg, norm_one]
    norm_num
  have hcount :
      rootsInsideCount 1 (pairRadii 1 1) (realSlicePoint 1 (pairRadii 1 1)) (familyPoly Q 0) =
        1 := by
    have hlt1 : ‖(-1 / 10 : ℂ)‖ < pairRadii 1 1 1 := by
      rw [pairRadii_one, norm_div, norm_neg, norm_one]; norm_num
    rw [rootsInsideCount_def, hroots, Multiset.filter_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h]
    simp
  have hlc_eq : leadingCoeffVar 1 (familyPoly Q 0) =
      laurentMonomial ![0] 1 + laurentMonomial ![1] (-1) := by
    ext β
    rw [leadingCoeffVar_def, hdeg0, poleOrderVar_familyPoly, hpole]
    simp only [Nat.cast_ofNat, Nat.cast_zero, sub_zero, coeff_coeffVar, familyPoly_def,
      laurentC_def, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
      laurentMonomial_def, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.single_apply, ite_self, zero_sub]
    rw [hQ_coeff]
    have hins_eq : (1 : Fin 2).insertNth 2 β = ![β 0, 2] := by
      ext i; fin_cases i <;> rfl
    rw [hins_eq]
    have hβ_eq : ∀ c : ℤ, (![β 0, 2] : Fin 2 → ℤ) = ![c, 2] ↔ β = ![c] := by
      intro c
      constructor
      · intro h; ext i; fin_cases i; simpa using congr_fun h 0
      · intro h; subst h; rfl
    have hne3 : (![β 0, 2] : Fin 2 → ℤ) ≠ m₃ := by
      intro h; have := congr_fun h 1; simp [m₃] at this
    have hne4 : (![β 0, 2] : Fin 2 → ℤ) ≠ m₄ := by
      intro h; have := congr_fun h 1; simp [m₄] at this
    simp only [m₁, m₂, hne3, hne4, ↓reduceIte, add_zero, hβ_eq, eq_comm (a := β)]
    by_cases h0 : ![0] = β
    · subst h0
      have h10 : (![1] : Fin 1 → ℤ) ≠ ![0] := by
        intro h; have := congr_fun h 0; simp at this
      simp [h10]
    · by_cases h1 : ![1] = β
      · subst h1; simp [h0]
      · simp [h0, h1]
  have hlc_mm : generalizedMahlerMeasure (omitRadius 1 (pairRadii 1 1))
      (leadingCoeffVar 1 (familyPoly Q 0)) = 0 := by
    rw [omitRadius_one_pairRadii, hlc_eq, generalizedMahlerMeasure_fin1_eq_circleAverage]
    have hev : (fun x : ℂ ↦ Real.log ‖evalLaurent
        (laurentMonomial ![0] 1 + laurentMonomial ![1] (-1)) ![x]‖) =
        fun x : ℂ ↦ Real.log ‖x - 1‖ := by
      ext x
      simp only [evalLaurent_add, evalLaurent_laurentMonomial, Fin.prod_univ_one,
        Matrix.cons_val_zero, zpow_zero, zpow_one]
      rw [show (1 : ℂ) * 1 + -1 * x = -(x - 1) by ring, norm_neg]
    rw [hev, jensen_circleAverage_sub 1]
    simp
  have hLHS_ge : Real.log 7 ≤ generalizedMahlerMeasure2 1 1 (familyPoly Q 0) := by
    rw [generalizedMahlerMeasure2_def, generalizedMahlerMeasure_def]
    have hconst : Real.log 7 = ∫ _ : UnitAddTorus (Fin 2), Real.log 7 := by
      simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
    rw [hconst]
    refine integral_mono (integrable_const _)
      (integrable_log_norm_evalLaurent (pairRadii_pos zero_lt_one zero_lt_one)
        (familyPoly_ne_zero_of_not_mem_torusImage Q h0_not)) fun θ ↦ ?_
    simp only [evalLaurent_familyPoly, zero_sub, norm_neg]
    exact Real.log_le_log (by norm_num) (hnorm_ge θ)
  have hbdd0 : Bornology.IsBounded (connectedComponentIn (torusImage (pairRadii 1 1) Q)ᶜ 0) := by
    have hsphere : Metric.sphere (1 : ℂ) 10 ⊆ torusImage (pairRadii 1 1) Q := by
      intro z hz
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      have hu : ‖(z - 1) / (10 : ℂ)‖ = 1 := by
        rw [norm_div, hz, Complex.norm_ofNat]; norm_num
      obtain ⟨φ, hφ⟩ := exists_unitAddCircle_fourier_eq hu
      rw [mem_torusImage_iff]
      refine ⟨![0, φ], ?_⟩
      have hpar : torusParam (pairRadii 1 1) ![0, φ] = ![1, (z - 1) / 10] := by
        ext i; fin_cases i
        · simp [torusParam_apply, pairRadii_zero]
        · simp [torusParam_apply, pairRadii_one, hφ]
      rw [hpar, hQ_eval]
      ring
    have h0_ball : (0 : ℂ) ∈ Metric.ball (1 : ℂ) 10 := by
      rw [Metric.mem_ball, dist_eq_norm]
      norm_num
    exact Metric.isBounded_ball.subset
      (connectedComponentIn_subset_ball_of_sphere_subset hsphere h0_ball h0_not)
  refine ⟨Q, hQ_nc, h0_not, hbdd0, hall_lt, hcount, hdeg0, ?_⟩
  rw [Real.log_one, mul_zero, zero_add, hlc_mm]
  have hlog7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  linarith

/-- **Counterexample 2 (degree jump at $r_0 = 0$ when $v_j > d_j$)**: for $Q(x, y) = y^{-1}$
(no constant term), $a = 1$, $b = 2$, $r_0 = 0$, $r = 1/4$:
- $V = \{z \in \mathbb{C} : |z| < 1/2\}$ is the bounded connected component of
  $\mathbb{C} \setminus \mathcal{R}_{1, 2}$ containing $0$ (and $1/4$),
- at $r_0 = 0$, $\varrho_{1, 2, 0}^2(1) = 0 = d_y(Q_0)$ (all roots lie inside $|y| < 2$),
- yet at $r = 1/4$, $\mathrm{m}_{1, 2}(Q_{1/4}) = -\log 2 \neq -\log 2 + \log(1/4) =
  \nu_{1, 2, 1/4}^2 \log 2 + \mathrm{m}_1(Q_{F, 1/4}^y)$, demonstrating the necessity of the
  sharp hypothesis $v_j \le d_j \lor k_0 \neq 0$ in Case (I). -/
theorem theorem_constant_negPow_counterexample :
    ∃ (Q : LaurentPoly 2) (V : Set ℂ),
      HasNoConstTerm Q ∧
      V = connectedComponentIn (torusImage (pairRadii 1 2) Q)ᶜ 0 ∧
      Bornology.IsBounded V ∧
      IsConnected V ∧
      V ⊆ (torusImage (pairRadii 1 2) Q)ᶜ ∧
      (0 : ℂ) ∈ V ∧
      ((1 / 4 : ℂ) ∈ V) ∧
      rootsInsideCount 1 (pairRadii 1 2) (realSlicePoint 1 (pairRadii 1 2)) (familyPoly Q 0) =
        degVar 1 (familyPoly Q 0) ∧
      generalizedMahlerMeasure2 1 2 (familyPoly Q (1 / 4 : ℂ)) ≠
        (laurentOrder 1 (pairRadii 1 2) (realSlicePoint 1 (pairRadii 1 2))
            (familyPoly Q (1 / 4 : ℂ)) : ℝ) * Real.log 2 +
          generalizedMahlerMeasure (omitRadius 1 (pairRadii 1 2))
            (leadingCoeffVar 1 (familyPoly Q (1 / 4 : ℂ))) := by
  classical
  let Q : LaurentPoly 2 := laurentVarPow 1 (-1)
  let V : Set ℂ := Metric.ball 0 (1 / 2)
  have hab : ∀ i : Fin 2, 0 < pairRadii 1 2 i := pairRadii_pos zero_lt_one (by norm_num)
  have hQ_nc : HasNoConstTerm Q := by
    rw [hasNoConstTerm_iff, constTerm_def, show Q = laurentVarPow 1 (-1) from rfl,
      laurentVarPow_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hne : (Pi.single (1 : Fin 2) (-1 : ℤ) : Fin 2 → ℤ) ≠ 0 := by
      intro h; have := congr_fun h 1; simp at this
    simp [hne]
  have hV_conn : IsConnected V :=
    (convex_ball (0 : ℂ) (1 / 2)).isConnected (Metric.nonempty_ball.mpr (by norm_num))
  have hV_sub : V ⊆ (torusImage (pairRadii 1 2) Q)ᶜ := by
    intro z hz hmem
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [mem_torusImage_iff] at hmem
    obtain ⟨θ, hθ⟩ := hmem
    have hnorm : ‖evalLaurent Q (torusParam (pairRadii 1 2) θ)‖ = 1 / 2 := by
      simp only [Q, laurentVarPow_def, evalLaurent_single, one_mul, Fin.prod_univ_two,
        Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), zpow_zero, one_mul,
        zpow_neg_one, norm_inv, norm_torusParam hab θ 1, pairRadii_one]
      norm_num
    rw [hθ] at hnorm
    linarith
  have h0_mem : (0 : ℂ) ∈ V := by simp [V]
  have hV_bdd : Bornology.IsBounded V := Metric.isBounded_ball
  have hV_eq_cc : V = connectedComponentIn (torusImage (pairRadii 1 2) Q)ᶜ 0 := by
    have hsphere : Metric.sphere (0 : ℂ) (1 / 2) ⊆ torusImage (pairRadii 1 2) Q := by
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hu : ‖(2 * z)⁻¹‖ = 1 := by
        rw [norm_inv, norm_mul, Complex.norm_ofNat, hz]; norm_num
      obtain ⟨φ, hφ⟩ := exists_unitAddCircle_fourier_eq hu
      rw [mem_torusImage_iff]
      refine ⟨![0, φ], ?_⟩
      simp only [Q, laurentVarPow_def, evalLaurent_single, one_mul, Fin.prod_univ_two,
        Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), zpow_zero, one_mul,
        zpow_neg_one, torusParam_apply, pairRadii_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        hφ, Complex.ofReal_ofNat]
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hz; norm_num at hz
      field_simp [hz0]
    exact Set.Subset.antisymm
      (hV_conn.isPreconnected.subset_connectedComponentIn h0_mem hV_sub)
      (connectedComponentIn_subset_ball_of_sphere_subset hsphere h0_mem (hV_sub h0_mem))
  have hq_mem : (1 / 4 : ℂ) ∈ V := by
    rw [Metric.mem_ball, dist_zero_right, norm_div, norm_one]
    norm_num
  have hpole : poleOrderVar 1 Q = 1 := by
    rw [poleOrderVar_def]
    have hsupp : Q.coeff.support = {Pi.single (1 : Fin 2) (-1 : ℤ)} := by
      ext α
      simp [Q, laurentVarPow_def, AddMonoidAlgebra.coeff_single, eq_comm]
    rw [hsupp]
    simp
  have hdegQ : degVar 1 Q = 0 := by
    rw [degVar_def, hpole]
    have hsupp : Q.coeff.support = {Pi.single (1 : Fin 2) (-1 : ℤ)} := by
      ext α
      simp [Q, laurentVarPow_def, AddMonoidAlgebra.coeff_single, eq_comm]
    rw [hsupp]
    simp
  have hdeg0 : degVar 1 (familyPoly Q 0) = 0 := by
    rw [degVar_familyPoly_zero, hdegQ]
  have hroots0 : rootsInsideCount 1 (pairRadii 1 2) (realSlicePoint 1 (pairRadii 1 2))
      (familyPoly Q 0) = 0 := by
    have hle := rootsInsideCount_le_degVar 1 (pairRadii 1 2)
      (realSlicePoint 1 (pairRadii 1 2)) (familyPoly Q 0)
    rw [hdeg0] at hle
    exact Nat.le_zero.mp hle
  have hdegq : degVar 1 (familyPoly Q (1 / 4 : ℂ)) = 1 := by
    rw [degVar_familyPoly_ne_zero 1 hQ_nc (by norm_num), hdegQ, hpole]
    norm_num
  have hlc_eq : leadingCoeffVar 1 (familyPoly Q (1 / 4 : ℂ)) = laurentC (1 / 4 : ℂ) := by
    ext β
    rw [leadingCoeffVar_def, hdegq, poleOrderVar_familyPoly, hpole, sub_self, coeff_coeffVar,
      familyPoly_def, laurentC_def, laurentC_def, show Q = laurentVarPow 1 (-1) from rfl,
      laurentVarPow_def, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, insertNth_one_fin2]
    have hne : (Pi.single (1 : Fin 2) (-1 : ℤ) : Fin 2 → ℤ) ≠ ![β 0, 0] := by
      intro h; have := congr_fun h 1; simp at this
    have h0iff : (0 : Fin 2 → ℤ) = ![β 0, 0] ↔ (0 : Fin 1 → ℤ) = β := by
      constructor
      · intro h; ext i; fin_cases i; simpa using congr_fun h 0
      · intro h; subst h; ext i; fin_cases i <;> rfl
    simp [hne, h0iff]
  have hcc_eq : constCoeffVar 1 (familyPoly Q (1 / 4 : ℂ)) = laurentC (-1 : ℂ) := by
    ext β
    rw [constCoeffVar_def, poleOrderVar_familyPoly, hpole, Nat.cast_one, coeff_coeffVar,
      familyPoly_def, laurentC_def, laurentC_def, show Q = laurentVarPow 1 (-1) from rfl,
      laurentVarPow_def, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, insertNth_one_fin2]
    have hne0 : (0 : Fin 2 → ℤ) ≠ ![β 0, -1] := by
      intro h; have := congr_fun h 1; simp at this
    have hiff : (Pi.single (1 : Fin 2) (-1 : ℤ) : Fin 2 → ℤ) = ![β 0, -1] ↔
        (0 : Fin 1 → ℤ) = β := by
      constructor
      · intro h; ext i; fin_cases i; simpa using congr_fun h 0
      · intro h; subst h; ext i; fin_cases i <;> simp
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0, zero_sub]
    by_cases hβ : (0 : Fin 1 → ℤ) = β
    · simp [hβ, hiff.mpr hβ]
    · simp [hβ, mt hiff.mp hβ]
  have hout := theorem_nvarconstant_outside 1 hab Q hV_conn hV_sub h0_mem hq_mem hroots0
  rw [← generalizedMahlerMeasure2_def, pairRadii_one, hcc_eq,
    generalizedMahlerMeasure_laurentC (omitRadius_pos 1 hab)] at hout
  simp only [norm_neg, norm_one, Real.log_one, add_zero] at hout
  refine ⟨Q, V, hQ_nc, hV_eq_cc, hV_bdd, hV_conn, hV_sub, h0_mem, hq_mem,
    by rw [hroots0, hdeg0], ?_⟩
  rw [hout, hlc_eq, generalizedMahlerMeasure_laurentC (omitRadius_pos 1 hab)]
  intro heq
  have hlog0 : Real.log ‖(1 / 4 : ℂ)‖ = 0 := by linarith
  have hnorm_q : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by
    rw [norm_div, norm_one]; norm_num
  rw [hnorm_q] at hlog0
  have hneg : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-! ### §1 Cassaigne–Maillot Application ($Q_c(x, y) = c - x - y$) -/

private lemma evalLaurent_varX_add_varY (x y : ℂ) :
    evalLaurent (varX + varY) ![x, y] = x + y := by
  simp [varX_def, varY_def, laurentVarPow_def, Fin.prod_univ_two]

/-- **Torus image of $x + y$ (§1, L218)**: for $a, b > 0$,
$\mathcal{R}_{a, b}(x + y) = \{z \in \mathbb{C} : |a - b| \le |z| \le a + b\}$. -/
theorem torusImage_varX_add_varY {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    torusImage (pairRadii a b) (varX + varY) = {z : ℂ | |a - b| ≤ ‖z‖ ∧ ‖z‖ ≤ a + b} := by
  have hab := pairRadii_pos ha hb
  ext z
  simp only [mem_torusImage_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨θ, rfl⟩
    have hvec : torusParam (pairRadii a b) θ =
        ![torusParam (pairRadii a b) θ 0, torusParam (pairRadii a b) θ 1] := by
      ext i; fin_cases i <;> rfl
    rw [hvec, evalLaurent_varX_add_varY]
    have hx : ‖torusParam (pairRadii a b) θ 0‖ = a := by
      simpa only [pairRadii_zero] using norm_torusParam hab θ 0
    have hy : ‖torusParam (pairRadii a b) θ 1‖ = b := by
      simpa only [pairRadii_one] using norm_torusParam hab θ 1
    refine ⟨?_, ?_⟩
    · have h := abs_norm_sub_norm_le (torusParam (pairRadii a b) θ 0)
        (-(torusParam (pairRadii a b) θ 1))
      rw [norm_neg, hx, hy, sub_neg_eq_add] at h
      exact h
    · calc ‖torusParam (pairRadii a b) θ 0 + torusParam (pairRadii a b) θ 1‖
          ≤ ‖torusParam (pairRadii a b) θ 0‖ + ‖torusParam (pairRadii a b) θ 1‖ :=
            norm_add_le _ _
        _ = a + b := by rw [hx, hy]
  · rintro ⟨hlo, hhi⟩
    suffices h : ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (a : ℂ) * u + (b : ℂ) * v = z by
      obtain ⟨u, v, hu, hv, huv⟩ := h
      obtain ⟨φ₀, hφ₀⟩ := exists_unitAddCircle_fourier_eq hu
      obtain ⟨φ₁, hφ₁⟩ := exists_unitAddCircle_fourier_eq hv
      refine ⟨![φ₀, φ₁], ?_⟩
      have hpar : torusParam (pairRadii a b) ![φ₀, φ₁] = ![(a : ℂ) * u, (b : ℂ) * v] := by
        ext i; fin_cases i <;> simp [torusParam_apply, hφ₀, hφ₁]
      rw [hpar, evalLaurent_varX_add_varY, huv]
    by_cases hz : z = 0
    · subst hz
      rw [norm_zero] at hlo
      have hab_eq : a = b := sub_eq_zero.mp (abs_nonpos_iff.mp hlo)
      refine ⟨1, -1, by simp, by simp, ?_⟩
      rw [hab_eq]
      ring
    · set r : ℝ := ‖z‖
      have hr : 0 < r := norm_pos_iff.mpr hz
      have hab1 : a - b ≤ r := le_trans (le_abs_self _) hlo
      have hab2 : b - a ≤ r := by
        have := neg_le_abs (a - b)
        linarith
      let c₁ : ℝ := (r ^ 2 + a ^ 2 - b ^ 2) / (2 * r * a)
      have hc₁_sq : c₁ ^ 2 ≤ 1 := by
        have hden : 0 < 2 * r * a := by positivity
        have h1 : 0 ≤ 1 - c₁ := by
          have : 1 - c₁ = (b - (r - a)) * (b + (r - a)) / (2 * r * a) := by
            dsimp only [c₁]; field_simp [hden.ne']; ring
          rw [this]
          exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
        have h2 : 0 ≤ 1 + c₁ := by
          have : 1 + c₁ = (r + a - b) * (r + a + b) / (2 * r * a) := by
            dsimp only [c₁]; field_simp [hden.ne']; ring
          rw [this]
          exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le
        nlinarith
      let s₁ : ℝ := Real.sqrt (1 - c₁ ^ 2)
      have hs₁_sq : c₁ ^ 2 + s₁ ^ 2 = 1 := by
        rw [Real.sq_sqrt (by linarith)]; ring
      let u₀ : ℂ := ⟨c₁, s₁⟩
      have hu₀_ns : Complex.normSq u₀ = 1 := by
        simp [Complex.normSq_apply, u₀, ← sq, hs₁_sq]
      have hu₀ : ‖u₀‖ = 1 := by
        rw [Complex.norm_def, hu₀_ns, Real.sqrt_one]
      let v₀ : ℂ := ((r : ℂ) - (a : ℂ) * u₀) / (b : ℂ)
      have hv₀_num : Complex.normSq ((r : ℂ) - (a : ℂ) * u₀) = b ^ 2 := by
        have h2ra : 2 * r * a * c₁ = r ^ 2 + a ^ 2 - b ^ 2 := by
          dsimp only [c₁]; field_simp [hr.ne', ha.ne']
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, add_zero,
          zero_sub, u₀, mul_neg, neg_mul, neg_neg]
        nlinarith [hs₁_sq, h2ra]
      have hv₀ : ‖v₀‖ = 1 := by
        rw [norm_div, Complex.norm_def, hv₀_num, Real.sqrt_sq hb.le, Complex.norm_real,
          Real.norm_of_nonneg hb.le, div_self hb.ne']
      let w : ℂ := z / (r : ℂ)
      have hw : ‖w‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
      refine ⟨w * u₀, w * v₀, by rw [norm_mul, hw, hu₀, mul_one],
        by rw [norm_mul, hw, hv₀, mul_one], ?_⟩
      have hcomb : (a : ℂ) * u₀ + (b : ℂ) * v₀ = (r : ℂ) := by
        dsimp only [v₀]
        have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
        field_simp [hbC]
        ring
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      calc (a : ℂ) * (w * u₀) + (b : ℂ) * (w * v₀)
          = w * ((a : ℂ) * u₀ + (b : ℂ) * v₀) := by ring
        _ = (z / (r : ℂ)) * (r : ℂ) := by rw [hcomb]
        _ = z := div_mul_cancel₀ z hrC

/-- **Cassaigne–Maillot, exterior regime (§1, L218)**: for $a, b > 0$ and $|c| > a + b$,
$\mathrm{m}_{a, b}(c - x - y) = \log |c|$. -/
theorem cassaigne_maillot_outside {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c : ℂ}
    (hc : a + b < ‖c‖) :
    generalizedMahlerMeasure2 a b (familyPoly (varX + varY) c) = Real.log ‖c‖ := by
  have hab := pairRadii_pos ha hb
  have hc_not : c ∉ torusImage (pairRadii a b) (varX + varY) := by
    rw [torusImage_varX_add_varY ha hb]
    rintro ⟨_, hle⟩
    linarith
  have hQ_ne : familyPoly (varX + varY) c ≠ 0 :=
    familyPoly_ne_zero_of_not_mem_torusImage (varX + varY) hc_not
  rw [generalizedMahlerMeasure2_def, generalizedMahlerMeasure_eq_integral_circleAverage 1 hab hQ_ne,
    pairRadii_one, omitRadius_one_pairRadii]
  have hinner : ∀ θ : UnitAddTorus (Fin 1),
      circleAverage
        (fun z ↦ Real.log ‖evalLaurent (familyPoly (varX + varY) c)
          ((1 : Fin 2).insertNth z (torusParam ![a] θ))‖) 0 b =
        Real.log ‖c - (a : ℂ) * fourier 1 (θ 0)‖ := by
    intro θ
    have hev : (fun z : ℂ ↦ Real.log ‖evalLaurent (familyPoly (varX + varY) c)
        ((1 : Fin 2).insertNth z (torusParam ![a] θ))‖) =
        fun z : ℂ ↦ Real.log ‖z - (c - (a : ℂ) * fourier 1 (θ 0))‖ := by
      ext z
      have hins : (1 : Fin 2).insertNth z (torusParam ![a] θ) =
          ![(a : ℂ) * fourier 1 (θ 0), z] := by
        rw [insertNth_one_fin2]
        simp [torusParam_apply]
      rw [evalLaurent_familyPoly, hins, evalLaurent_varX_add_varY,
        show c - ((a : ℂ) * fourier 1 (θ 0) + z) = -(z - (c - (a : ℂ) * fourier 1 (θ 0))) by ring,
        norm_neg]
    rw [hev, jensen_circleAverage_sub_radius hb]
    have hxa : ‖(a : ℂ) * fourier 1 (θ 0)‖ = a := by
      simpa [torusParam_apply] using norm_torusParam (omitRadius_pos 1 hab) θ 0
    have hge : b ≤ ‖c - (a : ℂ) * fourier 1 (θ 0)‖ := by
      have htri := norm_sub_norm_le c ((a : ℂ) * fourier 1 (θ 0))
      rw [hxa] at htri
      linarith
    rw [max_eq_left hge]
  simp_rw [hinner]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle)
      (volume : Measure (UnitAddTorus (Fin 1))) (volume : Measure UnitAddCircle) :=
    volume_preserving_funUnique (Fin 1) UnitAddCircle
  have hrew : (∫ θ : UnitAddTorus (Fin 1), Real.log ‖c - (a : ℂ) * fourier 1 (θ 0)‖) =
      ∫ φ : UnitAddCircle, Real.log ‖(a : ℂ) * fourier 1 φ - c‖ := by
    rw [← hmp.integral_comp' (fun φ ↦ Real.log ‖(a : ℂ) * fourier 1 φ - c‖)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, norm_sub_rev]
  rw [hrew, integral_unitAddCircle_eq_circleAverage (f := fun z ↦ Real.log ‖z - c‖),
    jensen_circleAverage_sub_radius ha c, max_eq_left (by linarith)]

/-- **Cassaigne–Maillot, interior regime (§1, L218)**: for $a, b > 0$ and $|c| < |a - b|$,
$\mathrm{m}_{a, b}(c - x - y) = \log \max(a, b)$. -/
theorem cassaigne_maillot_inside {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {c : ℂ}
    (hc : ‖c‖ < |a - b|) :
    generalizedMahlerMeasure2 a b (familyPoly (varX + varY) c) = Real.log (max a b) := by
  classical
  have hab_pos : 0 < |a - b| := lt_of_le_of_lt (norm_nonneg c) hc
  let V : Set ℂ := Metric.ball 0 |a - b|
  have hV_conn : IsConnected V :=
    (convex_ball (0 : ℂ) |a - b|).isConnected (Metric.nonempty_ball.mpr hab_pos)
  have hV_sub : V ⊆ (torusImage (pairRadii a b) (varX + varY))ᶜ := by
    intro z hz hmem
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [torusImage_varX_add_varY ha hb] at hmem
    linarith [hmem.1]
  have h0_mem : (0 : ℂ) ∈ V := by simpa [V] using hab_pos
  have hc_mem : c ∈ V := by rwa [Metric.mem_ball, dist_zero_right]
  have hQ_supp : (varX + varY).coeff.support =
      {Pi.single (0 : Fin 2) (1 : ℤ), Pi.single (1 : Fin 2) (1 : ℤ)} := by
    ext α
    have h01 : (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) ≠ Pi.single (1 : Fin 2) (1 : ℤ) := by
      intro h; have := congr_fun h 0; simp at this
    simp only [Finsupp.mem_support_iff, varX_def, varY_def, laurentVarPow_def,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : α = Pi.single (0 : Fin 2) (1 : ℤ)
    · subst h0; simp [h01.symm]
    · by_cases h1 : α = Pi.single (1 : Fin 2) (1 : ℤ)
      · subst h1; simp [h01]
      · simp [h0, h1]
  have hQ_nc : HasNoConstTerm (varX + varY) := by
    rw [hasNoConstTerm_iff, constTerm_def]
    by_contra hne
    have hmem : (0 : Fin 2 → ℤ) ∈ (varX + varY).coeff.support :=
      Finsupp.mem_support_iff.mpr hne
    rw [hQ_supp, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · have := congr_fun h 0; simp at this
    · have := congr_fun h 1; simp at this
  have hne : a ≠ b := fun h ↦ by simp [h] at hab_pos
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpole : poleOrderVar 1 (varX + varY) = 0 := by
      rw [poleOrderVar_def, hQ_supp]; simp
    have hdegQ : degVar 1 (varX + varY) = 1 := by
      rw [degVar_def, hpole, hQ_supp]; simp
    have hdeg0 : degVar 1 (familyPoly (varX + varY) 0) = 1 := by
      rw [degVar_familyPoly_zero, hdegQ]
    have hdegc : degVar 1 (familyPoly (varX + varY) c) = 1 := by
      by_cases hc0 : c = 0
      · subst hc0; exact hdeg0
      · rw [degVar_familyPoly_ne_zero 1 hQ_nc hc0, hdegQ, hpole]; simp
    have hslice0 : slicePoly 1 (realSlicePoint 1 (pairRadii a b)) (familyPoly (varX + varY) 0) =
        Polynomial.C (-1 : ℂ) * (Polynomial.X - Polynomial.C (-(a : ℂ))) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun y hy ↦ ?_
      have hins : (1 : Fin 2).insertNth y (realSlicePoint 1 (pairRadii a b)) = ![(a : ℂ), y] := by
        rw [insertNth_one_fin2]
        simp
      simp only [Set.mem_ofPred_eq, eval_slicePoly 1 _ _ hy, poleOrderVar_familyPoly, hpole,
        pow_zero, one_mul, evalLaurent_familyPoly, hins, evalLaurent_varX_add_varY,
        eval_mul, eval_sub, eval_X, eval_C]
      ring
    have hroots0 : rootsInsideCount 1 (pairRadii a b) (realSlicePoint 1 (pairRadii a b))
        (familyPoly (varX + varY) 0) = 1 := by
      rw [rootsInsideCount_def, hslice0, Polynomial.roots_C_mul _ (by norm_num),
        Polynomial.roots_X_sub_C, Multiset.filter_singleton]
      simp [abs_of_pos ha, hlt]
    have hthm := theorem_constant_y_inside ha hb (varX + varY) hQ_nc hV_conn hV_sub
      h0_mem hc_mem (Or.inl (by omega)) (by rw [hroots0, hdeg0])
    have hlc_eq : leadingCoeffVar 1 (familyPoly (varX + varY) c) = laurentC (-1 : ℂ) := by
      ext β
      rw [leadingCoeffVar_def, hdegc, poleOrderVar_familyPoly, hpole, Nat.cast_one,
        Nat.cast_zero, sub_zero, coeff_coeffVar, familyPoly_def, laurentC_def, laurentC_def,
        varX_def, varY_def, laurentVarPow_def, laurentVarPow_def, AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
      have hne0 : (0 : Fin 2 → ℤ) ≠ (1 : Fin 2).insertNth 1 β := by
        intro h; have := congr_fun h 1; simp at this
      have hneX : (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) ≠ (1 : Fin 2).insertNth 1 β := by
        intro h; have := congr_fun h 1; simp at this
      have hiffY : (Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) = (1 : Fin 2).insertNth 1 β ↔
          (0 : Fin 1 → ℤ) = β := by
        constructor
        · intro h; ext i; fin_cases i; simpa [insertNth_one_fin2] using congr_fun h 0
        · intro h; subst h; ext i; fin_cases i <;> simp
      simp only [hne0, hneX, hiffY, ↓reduceIte, zero_add, zero_sub]
      split_ifs <;> simp
    have hnu : laurentOrder 1 (pairRadii a b) (realSlicePoint 1 (pairRadii a b))
        (familyPoly (varX + varY) c) = 1 := by
      rw [laurentOrder_def, poleOrderVar_familyPoly, hpole, realSlicePoint_eq_torusParam_zero,
        rootsInsideCount_const_on_connected 1 (pairRadii_pos ha hb) (varX + varY)
          hV_conn hV_sub hc_mem h0_mem, ← realSlicePoint_eq_torusParam_zero, hroots0]
      norm_num
    rw [hnu, hlc_eq, generalizedMahlerMeasure_laurentC (fun i ↦ by fin_cases i; exact ha)] at hthm
    simp only [Int.cast_one, one_mul, norm_neg, norm_one, Real.log_one] at hthm
    rw [max_eq_right hlt.le]
    linarith
  · have hpole : poleOrderVar 0 (varX + varY) = 0 := by
      rw [poleOrderVar_def, hQ_supp]; simp
    have hdegQ : degVar 0 (varX + varY) = 1 := by
      rw [degVar_def, hpole, hQ_supp]; simp
    have hdeg0 : degVar 0 (familyPoly (varX + varY) 0) = 1 := by
      rw [degVar_familyPoly_zero, hdegQ]
    have hdegc : degVar 0 (familyPoly (varX + varY) c) = 1 := by
      by_cases hc0 : c = 0
      · subst hc0; exact hdeg0
      · rw [degVar_familyPoly_ne_zero 0 hQ_nc hc0, hdegQ, hpole]; simp
    have hslice0 : slicePoly 0 (realSlicePoint 0 (pairRadii a b)) (familyPoly (varX + varY) 0) =
        Polynomial.C (-1 : ℂ) * (Polynomial.X - Polynomial.C (-(b : ℂ))) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun x hx ↦ ?_
      have hins : (0 : Fin 2).insertNth x (realSlicePoint 0 (pairRadii a b)) = ![x, (b : ℂ)] := by
        ext i; fin_cases i <;> simp
      simp only [Set.mem_ofPred_eq, eval_slicePoly 0 _ _ hx, poleOrderVar_familyPoly, hpole,
        pow_zero, one_mul, evalLaurent_familyPoly, hins, evalLaurent_varX_add_varY,
        eval_mul, eval_sub, eval_X, eval_C]
      ring
    have hroots0 : rootsInsideCount 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
        (familyPoly (varX + varY) 0) = 1 := by
      rw [rootsInsideCount_def, hslice0, Polynomial.roots_C_mul _ (by norm_num),
        Polynomial.roots_X_sub_C, Multiset.filter_singleton]
      simp [abs_of_pos hb, hgt]
    have hthm := theorem_constant_x_inside ha hb (varX + varY) hQ_nc hV_conn hV_sub
      h0_mem hc_mem (Or.inl (by omega)) (by rw [hroots0, hdeg0])
    have hlc_eq : leadingCoeffVar 0 (familyPoly (varX + varY) c) = laurentC (-1 : ℂ) := by
      ext β
      rw [leadingCoeffVar_def, hdegc, poleOrderVar_familyPoly, hpole, Nat.cast_one,
        Nat.cast_zero, sub_zero, coeff_coeffVar, familyPoly_def, laurentC_def, laurentC_def,
        varX_def, varY_def, laurentVarPow_def, laurentVarPow_def, AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
      have hne0 : (0 : Fin 2 → ℤ) ≠ (0 : Fin 2).insertNth 1 β := by
        intro h; have := congr_fun h 0; simp at this
      have hneY : (Pi.single (1 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) ≠ (0 : Fin 2).insertNth 1 β := by
        intro h; have := congr_fun h 0; simp at this
      have hiffX : (Pi.single (0 : Fin 2) (1 : ℤ) : Fin 2 → ℤ) = (0 : Fin 2).insertNth 1 β ↔
          (0 : Fin 1 → ℤ) = β := by
        constructor
        · intro h; ext i; fin_cases i; simpa using congr_fun h 1
        · intro h; subst h; ext i; fin_cases i <;> simp
      simp only [hne0, hneY, hiffX, ↓reduceIte, add_zero, zero_sub]
      split_ifs <;> simp
    have hnu : laurentOrder 0 (pairRadii a b) (realSlicePoint 0 (pairRadii a b))
        (familyPoly (varX + varY) c) = 1 := by
      rw [laurentOrder_def, poleOrderVar_familyPoly, hpole, realSlicePoint_eq_torusParam_zero,
        rootsInsideCount_const_on_connected 0 (pairRadii_pos ha hb) (varX + varY)
          hV_conn hV_sub hc_mem h0_mem, ← realSlicePoint_eq_torusParam_zero, hroots0]
      norm_num
    rw [hnu, hlc_eq, generalizedMahlerMeasure_laurentC (fun i ↦ by fin_cases i; exact hb)] at hthm
    simp only [Int.cast_one, one_mul, norm_neg, norm_one, Real.log_one] at hthm
    rw [max_eq_left hgt.le]
    linarith

end Papers.arxiv_2308_04601
