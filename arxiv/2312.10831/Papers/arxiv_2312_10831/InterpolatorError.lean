module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2312_10831.InterpolatorApprox

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Derivative Approximation, Interpolation Error, Polynomial Reproduction, and Metric Comparison

Formalization of the lattice-point derivative approximation (`\label{lem:Dapprox}`),
multivariate spline interpolation error (`\label{prop:interperror}`, `\label{eq:afapprox}`),
exact reproduction of multivariate polynomials of degree at most three
(`\label{cor:polynomials}`), and continuous-to-discrete smooth metric comparison
(`\label{lem:convdet}`, `\label{eq:mdisc}`) for the degree-7 Hermite spline interpolator
(`arXiv:2312.10831v1`, `Prelimit_WF.tex`), proved entirely under
standard Lean axioms.

## Main declarations

- **Algebraic `multiPartDeriv` composition**: `iterate_partDeriv_multiPartDeriv_of_gt_zero`,
  `partDeriv_multiPartDeriv_of_gt_zero`.
- **Derivative approximation** (`\label{lem:Dapprox}`):
  `exists_multiPartDeriv_interpOp_sub_le`, `exists_multiPartDeriv_interpOp_sub_sSup`,
  `exists_multiPartDeriv_interpOp_decomp`.
- **Interpolation error** (`\label{prop:interperror}`, `\label{eq:afapprox}`):
  `abs_multiTaylor_sub_le_of_boxLipschitzClass`, `exists_interpOp_sub_self_le`,
  `exists_interpOp_sub_self_sSup`, `exists_interpOp_sub_self_le_of_contDiff`,
  `exists_interpOp_multiPartDeriv_interpOp_sub_le`.
- **Polynomial reproduction** (`\label{cor:polynomials}`): `interpOp_mvPolynomial_eq`.
- **Continuous-to-discrete metric comparison** (`\label{lem:convdet}`, `\label{eq:mdisc}`):
  `exists_smoothMetric_le_discreteSmoothClass`, `exists_smoothDist_le_discreteSmoothClass`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`): Section 2.3
  (`\label{lem:convdet}`, `\label{eq:mdisc}`) and Appendix A (`\label{prop:interperror}`,
  `\label{eq:afapprox}`, `\label{cor:polynomials}`, `\label{lem:Dapprox}`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2312_10831

/-! ### Algebraic `multiPartDeriv` helpers and automatic `BddAbove` -/

private lemma foldl_iterate_eq_of_zero {α : Type*} :
    ∀ (n : ℕ) (op : Fin n → α → α) (a : Fin n → ℕ) (f : α), (∀ i, a i = 0) →
      Fin.foldl n (fun g i ↦ (op i)^[a i] g) f = f
  | 0, _, _, _, _ => rfl
  | n + 1, op, a, f, ha => by
    rw [Fin.foldl_succ, ha 0, Function.iterate_zero_apply]
    exact foldl_iterate_eq_of_zero n (fun i ↦ op i.succ) (fun i ↦ a i.succ) f fun i ↦ ha i.succ

private lemma iterate_foldl_eq_add_single {α : Type*} :
    ∀ (n : ℕ) (op : Fin n → α → α) (a : Fin n → ℕ) (r : Fin n) (m : ℕ) (f : α),
      (∀ l : Fin n, r < l → a l = 0) →
      (op r)^[m] (Fin.foldl n (fun g i ↦ (op i)^[a i] g) f) =
        Fin.foldl n (fun g i ↦ (op i)^[(a + Pi.single (M := fun _ ↦ ℕ) r m) i] g) f
  | 0, _, _, r, _, _, _ => Fin.elim0 r
  | n + 1, op, a, r, m, f, hgt => by
    classical
    revert hgt; refine Fin.cases ?_ (fun r' ↦ ?_) r
    · intro hgt
      rw [Fin.foldl_succ, Fin.foldl_succ, Pi.add_apply, Pi.single_eq_same]
      have h0 : ∀ i : Fin n, a i.succ = 0 := fun i ↦ hgt i.succ (Fin.succ_pos i)
      rw [foldl_iterate_eq_of_zero n _ _ _ h0,
        foldl_iterate_eq_of_zero n _ _ _ fun i ↦ by simp [h0 i],
        ← Function.iterate_add_apply, Nat.add_comm m (a 0)]
    · intro hgt
      rw [Fin.foldl_succ, Fin.foldl_succ, Pi.add_apply,
        Pi.single_eq_of_ne (Fin.succ_ne_zero r').symm, add_zero]
      have htail : ∀ i : Fin n, (a + Pi.single (M := fun _ ↦ ℕ) r'.succ m) i.succ =
          ((fun j : Fin n ↦ a j.succ) + Pi.single (M := fun _ ↦ ℕ) r' m) i := fun i ↦ by
        by_cases hir : i = r' <;> simp [hir, Fin.succ_inj]
      simpa only [htail] using iterate_foldl_eq_add_single n (fun i ↦ op i.succ)
        (fun i ↦ a i.succ) r' m ((op 0)^[a 0] f) fun l hl ↦ hgt l.succ (Fin.succ_lt_succ_iff.mpr hl)

/-- Purely algebraic composition of `(partDeriv r)^[m]` on the largest nonzero coordinate of
`multiPartDeriv` (requiring no `ContDiff` hypothesis). -/
theorem iterate_partDeriv_multiPartDeriv_of_gt_zero {d : ℕ} {a' : Fin d → ℕ} {r : Fin d}
    (hgt : ∀ l : Fin d, r < l → a' l = 0) (m : ℕ) (f : (Fin d → ℝ) → ℝ) :
    (partDeriv r)^[m] (multiPartDeriv a' f) = multiPartDeriv (a' + Pi.single r m) f := by
  have hm : ∀ b, multiPartDeriv b f = Fin.foldl d (fun g i ↦ (partDeriv i)^[b i] g) f :=
    fun b ↦ funext (multiPartDeriv_def b f)
  rw [hm, hm]; exact iterate_foldl_eq_add_single d partDeriv a' r m f hgt

/-- Purely algebraic application of `partDeriv r` on the largest nonzero coordinate of
`multiPartDeriv` (requiring no `ContDiff` hypothesis). -/
theorem partDeriv_multiPartDeriv_of_gt_zero {d : ℕ} {a' : Fin d → ℕ} {r : Fin d}
    (hgt : ∀ l : Fin d, r < l → a' l = 0) (f : (Fin d → ℝ) → ℝ) :
    partDeriv r (multiPartDeriv a' f) = multiPartDeriv (a' + Pi.single r 1) f := by
  simpa using iterate_partDeriv_multiPartDeriv_of_gt_zero hgt 1 f

private lemma exists_largest_decompose {d : ℕ} {a : Fin d → ℕ} (ha : 1 ≤ multiIdxOrder a) :
    ∃ (r : Fin d) (a' : Fin d → ℕ), a = a' + Pi.single r 1 ∧
      multiIdxOrder a' = multiIdxOrder a - 1 ∧ ∀ l : Fin d, r < l → a' l = 0 := by
  classical
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ 0 < a i
  have hS : S.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : a = 0 := funext fun i ↦ by
      have hi : i ∉ S := hne ▸ Finset.notMem_empty i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
      exact hi
    rw [h0, multiIdxOrder_zero] at ha; omega
  let r := S.max' hS
  have hr : 0 < a r := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  let a' : Fin d → ℕ := fun l ↦ if l = r then a l - 1 else a l
  have ha_eq : a = a' + Pi.single r 1 := by
    ext l; by_cases hlr : l = r
    · subst hlr; simp only [a', Pi.add_apply, ↓reduceIte, Pi.single_eq_same]; omega
    · simp [a', hlr]
  refine ⟨r, a', ha_eq, ?_, fun l hrl ↦ ?_⟩
  · have := multiIdxOrder_add a' (Pi.single r 1); rw [← ha_eq] at this; simp at this; omega
  have hl0 : a l = 0 := by
    by_contra hpos
    exact not_lt_of_ge (Finset.le_max' S l
      (Finset.mem_filter.mpr ⟨Finset.mem_univ l, Nat.pos_of_ne_zero hpos⟩)) hrl
  simp [a', hrl.ne', hl0]

private lemma bddAbove_multiPartDeriv_box {d s : ℕ} (hs : 1 ≤ s) {f : (Fin d → ℝ) → ℝ}
    (hbl : ∀ b : Fin d → ℕ, multiIdxOrder b = s - 1 → multiPartDeriv b f ∈ boxLipschitzClass d)
    {δ : ℝ} (hδ : 0 < δ) (x : Fin d → ℝ) :
    BddAbove ({0} ∪ {|multiPartDeriv a f (x + z)| | (a : Fin d → ℕ) (z : Fin d → ℝ)
      (_ : multiIdxOrder a = s) (_ : (∀ j, 0 ≤ z j) ∧ (∀ j, z j ≤ 4 * δ))}) := by
  classical
  let y : Fin d → ℝ := x + fun _ ↦ 4 * δ
  let term : (Fin d → Fin s) → ℝ := fun b ↦
    if multiIdxOrder (fun j ↦ (b j).1) = s - 1 then
      sSup ({0} ∪ {|partDeriv i (multiPartDeriv (fun j ↦ (b j).1) f) w| |
        (i : Fin d) (w : Fin d → ℝ) (_ : x ⊓ y ≤ w ∧ w ≤ x ⊔ y)})
    else 0
  have hterm : ∀ b, 0 ≤ term b := fun b ↦ by
    dsimp only [term]; split_ifs with hb
    · exact le_csSup ((mem_boxLipschitzClass_iff.mp (hbl _ hb)).1 x y) (Or.inl rfl)
    · exact le_rfl
  refine ⟨∑ b : Fin d → Fin s, term b, ?_⟩
  rintro r (rfl | ⟨a, z, ha, ⟨hz0, hz4⟩, rfl⟩)
  · exact Finset.sum_nonneg fun b _ ↦ hterm b
  · obtain ⟨i, a', ha_eq, ha'_ord, hgt⟩ := exists_largest_decompose (by omega : 1 ≤ multiIdxOrder a)
    have ha's : multiIdxOrder a' = s - 1 := by omega
    let b : Fin d → Fin s := fun j ↦
      ⟨a' j, by have := (apply_le_multiIdxOrder a' j).trans_eq ha's; omega⟩
    have hbox : x ⊓ y ≤ x + z ∧ x + z ≤ x ⊔ y :=
      ⟨fun j ↦ by
          simp only [Pi.inf_apply, y, Pi.add_apply, min_eq_left (by linarith : x j ≤ x j + 4 * δ)]
          linarith [hz0 j],
       fun j ↦ by
          simp only [Pi.sup_apply, y, Pi.add_apply, max_eq_right (by linarith : x j ≤ x j + 4 * δ)]
          linarith [hz4 j]⟩
    have hle : |multiPartDeriv a f (x + z)| ≤ term b := by
      rw [ha_eq, ← partDeriv_multiPartDeriv_of_gt_zero hgt f]
      dsimp only [term]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ha's h]
      exact le_csSup ((mem_boxLipschitzClass_iff.mp (hbl a' ha's)).1 x y)
        (Or.inr ⟨i, x + z, hbox, rfl⟩)
    exact hle.trans (Finset.single_le_sum (fun b' _ ↦ hterm b') (Finset.mem_univ b))

/-! ### Derivative approximation (`\label{lem:Dapprox}`) -/

private lemma stepFwdDiff_update_expand {d : ℕ} (δ : ℝ) (i : Fin d) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) :
    let v : ℕ → ℝ := fun k ↦ f (Function.update x i (x i + (k : ℝ) * δ))
    stepFwdDiff δ i f x = v 1 - v 0 ∧
    (stepFwdDiff δ i)^[2] f x = v 2 - 2 * v 1 + v 0 ∧
    (stepFwdDiff δ i)^[3] f x = v 3 - 3 * v 2 + 3 * v 1 - v 0 := by
  classical
  have hadd : ∀ (k : ℕ), Function.update x i (x i + (k : ℝ) * δ) + δ • Pi.single i 1 =
      Function.update x i (x i + ((k + 1 : ℕ) : ℝ) * δ) := fun k ↦ by
    ext l; by_cases hli : l = i
    · subst hli; simp only [Pi.add_apply, Function.update_self, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]; ring
    · simp [hli]
  have h1 : ∀ k : ℕ, stepFwdDiff δ i f (Function.update x i (x i + (k : ℝ) * δ)) =
      f (Function.update x i (x i + ((k + 1 : ℕ) : ℝ) * δ)) -
        f (Function.update x i (x i + (k : ℝ) * δ)) := fun k ↦ by rw [stepFwdDiff_def, hadd]
  have h2 : ∀ k : ℕ, (stepFwdDiff δ i)^[2] f (Function.update x i (x i + (k : ℝ) * δ)) =
      f (Function.update x i (x i + ((k + 2 : ℕ) : ℝ) * δ)) -
        2 * f (Function.update x i (x i + ((k + 1 : ℕ) : ℝ) * δ)) +
        f (Function.update x i (x i + (k : ℝ) * δ)) := fun k ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_one, stepFwdDiff_def,
      hadd, h1 (k + 1), h1 k]; ring
  have hx0 : Function.update x i (x i + ((0 : ℕ) : ℝ) * δ) = x := by simp
  refine ⟨by simpa [hx0] using h1 0, by simpa [hx0] using h2 0, ?_⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', stepFwdDiff_def,
    show x + δ • Pi.single i 1 = Function.update x i (x i + ((1 : ℕ) : ℝ) * δ) from by
      simpa [hx0] using hadd 0, h2 1, ← hx0, h2 0]; norm_num; ring

private lemma abs_tildeFwdDiff_sub_deriv_le {d s m : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4)
    (hm1 : 1 ≤ m) (hms : m ≤ s - 1) {δ : ℝ} (hδ : 0 < δ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (s - 1 : ℕ) f) (i : Fin d)
    (hbl : (partDeriv i)^[s - 1] f ∈ boxLipschitzClass d) (x : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ t ∈ Set.Icc (x i) (x i + 3 * δ), |(partDeriv i)^[s] f (Function.update x i t)| ≤ M) :
    |tildeFwdDiff δ i m f x - δ ^ m * (partDeriv i)^[m] f x| ≤ 200 * δ ^ s * M := by
  let v : ℕ → ℝ := fun k ↦ f (Function.update x i (x i + (k : ℝ) * δ))
  let D : ℕ → ℝ := fun r ↦ (partDeriv i)^[r] f x
  let R : ℕ → ℝ := fun k ↦ v k - ∑ r ∈ Finset.range s, (((k : ℝ) * δ) ^ r / (r.factorial : ℝ)) * D r
  have hR : ∀ k : ℕ, k ≤ 3 → |R k| ≤ 14 * δ ^ s * M := fun k hk ↦ by
    have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    have hsub : Set.uIcc (x i) (x i + (k : ℝ) * δ) ⊆ Set.Icc (x i) (x i + 3 * δ) := by
      have hkδ : 0 ≤ (k : ℝ) * δ := by positivity
      rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc_right (by nlinarith)
    have h1 := (abs_taylor_sub_le_of_boxLipschitzClass hs1 hf i hbl x hM fun t ht ↦
      hbd t (hsub ht)).trans_eq (by rw [abs_of_nonneg (by positivity), mul_pow, mul_div_right_comm])
    have hfac : (k : ℝ) ^ s / ((s - 1).factorial : ℝ) ≤ 14 := by
      have hks : (k : ℝ) ^ s ≤ 3 ^ s := pow_le_pow_left₀ (Nat.cast_nonneg k) hk3 s
      interval_cases s <;> norm_num [Nat.factorial] at hks ⊢ <;> linarith
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfac (pow_nonneg hδ.le s)) hM)
  have hR1 := hR 1 (by omega); have hR2 := hR 2 (by omega); have hR3 := hR 3 (by omega)
  have hv0 : v 0 = D 0 := by simp [v, D]
  have ⟨hΔ1, hΔ2, hΔ3⟩ := stepFwdDiff_update_expand δ i f x
  have hvk : ∀ k, v k = R k + ∑ r ∈ Finset.range s, (((k : ℝ) * δ) ^ r / (r.factorial : ℝ)) * D r :=
    fun k ↦ by dsimp only [R]; ring
  have hlin : ∀ a b c : ℝ, |a * R 1 + b * R 2 + c * R 3| ≤
      (|a| + |b| + |c|) * (14 * δ ^ s * M) := fun a b c ↦ by
    have h1 := abs_add_le (a * R 1 + b * R 2) (c * R 3)
    have h2 := abs_add_le (a * R 1) (b * R 2)
    rw [abs_mul c] at h1; rw [abs_mul a, abs_mul b] at h2
    have := mul_le_mul_of_nonneg_left hR1 (abs_nonneg a)
    have := mul_le_mul_of_nonneg_left hR2 (abs_nonneg b)
    have := mul_le_mul_of_nonneg_left hR3 (abs_nonneg c)
    linarith
  have hm3 : m ≤ 3 := by omega
  have hMδ : 0 ≤ δ ^ s * M := by positivity
  interval_cases m
  · have hdiff : tildeFwdDiff δ i 1 f x - δ ^ 1 * D 1 =
        3 * R 1 + (-(3 / 2 : ℝ)) * R 2 + (1 / 3 : ℝ) * R 3 := by
      rw [tildeFwdDiff_one, hΔ1, hΔ2, hΔ3]; dsimp only [v] at *
      rw [hv0, hvk 1, hvk 2, hvk 3]
      interval_cases s <;> first | omega | (simp [Finset.sum_range_succ, Nat.factorial]; ring)
    rw [hdiff]; refine (hlin 3 (-(3 / 2)) (1 / 3)).trans ?_; norm_num; linarith
  · have hdiff : tildeFwdDiff δ i 2 f x - δ ^ 2 * D 2 = (-5) * R 1 + 4 * R 2 + (-1) * R 3 := by
      rw [tildeFwdDiff_two, hΔ2, hΔ3]; dsimp only [v] at *
      rw [hv0, hvk 1, hvk 2, hvk 3]
      interval_cases s <;> first | omega | (simp [Finset.sum_range_succ, Nat.factorial]; ring)
    rw [hdiff]; refine (hlin (-5) 4 (-1)).trans ?_; norm_num; linarith
  · have hdiff : tildeFwdDiff δ i 3 f x - δ ^ 3 * D 3 = 3 * R 1 + (-3) * R 2 + 1 * R 3 := by
      rw [tildeFwdDiff_three, hΔ3]; dsimp only [v] at *
      rw [hv0, hvk 1, hvk 2, hvk 3]
      have hs_eq : s = 4 := by omega
      subst hs_eq; simp [Finset.sum_range_succ, Nat.factorial]; ring
    rw [hdiff]; refine (hlin 3 (-3) 1).trans ?_; norm_num; linarith

private lemma multiTildeFwdDiff_comm_tildeFwdDiff {d : ℕ} (δ : ℝ) (c : Fin d → ℕ) (r : Fin d)
    (m : ℕ) (f : (Fin d → ℝ) → ℝ) :
    multiTildeFwdDiff δ c (tildeFwdDiff δ r m f) =
      tildeFwdDiff δ r m (multiTildeFwdDiff δ c f) := by
  have hfold : ∀ (n : ℕ) (op : Fin n → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ))
      (T : ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)), (∀ i g, op i (T g) = T (op i g)) → ∀ g,
      Fin.foldl n (fun ψ i ↦ op i ψ) (T g) = T (Fin.foldl n (fun ψ i ↦ op i ψ) g) := fun n ↦ by
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro op T hcm g; rw [Fin.foldl_succ, Fin.foldl_succ, hcm 0 g]
      exact ih (fun i ↦ op i.succ) T (fun i ↦ hcm i.succ) (op 0 g)
  have hm : ∀ g, multiTildeFwdDiff δ c g = Fin.foldl d (fun ψ i ↦ tildeFwdDiff δ i (c i) ψ) g :=
    fun g ↦ funext (multiTildeFwdDiff_def δ c g)
  rw [hm, hm]
  exact hfold d (fun i g ↦ tildeFwdDiff δ i (c i) g) (tildeFwdDiff δ r m)
    (fun i g ↦ tildeFwdDiff_comm δ i r (c i) m g) f

private lemma multiTildeFwdDiff_congr_update {d : ℕ} (δ : ℝ) {c : Fin d → ℕ} {r : Fin d}
    (hcr : c r = 0) (u : ℝ) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    multiTildeFwdDiff δ c (fun z ↦ f (Function.update z r u)) y =
      multiTildeFwdDiff δ c f (Function.update y r u) := by
  classical
  have hstep : ∀ (j : Fin d) (hj : j ≠ r) (k : ℕ) (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
      (stepFwdDiff δ j)^[k] (fun w ↦ g (Function.update w r u)) z =
        (stepFwdDiff δ j)^[k] g (Function.update z r u) := fun j hj k ↦ by
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro g z
      have hupd : Function.update (z + δ • Pi.single j 1) r u =
          Function.update z r u + δ • Pi.single j 1 := by
        ext l; by_cases hlr : l = r
        · subst hlr; simp [hj.symm]
        · simp [hlr]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', stepFwdDiff_def,
        stepFwdDiff_def, ih, ih, hupd]
  have htilde : ∀ (j : Fin d) (g : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ),
      tildeFwdDiff δ j (c j) (fun w ↦ g (Function.update w r u)) z =
        tildeFwdDiff δ j (c j) g (Function.update z r u) := fun j g z ↦ by
    by_cases hjr : j = r
    · subst hjr; simp [hcr]
    · match c j with
      | 0 => simp
      | _ + 4 => simp
      | 1 =>
        rw [tildeFwdDiff_one, tildeFwdDiff_one]
        have h1 := hstep j hjr 1 g z; simp only [Function.iterate_one] at h1
        rw [h1, hstep j hjr 2 g z, hstep j hjr 3 g z]
      | 2 => rw [tildeFwdDiff_two, tildeFwdDiff_two, hstep j hjr 2 g z, hstep j hjr 3 g z]
      | 3 => rw [tildeFwdDiff_three, tildeFwdDiff_three, hstep j hjr 3 g z]
  have hfold : ∀ (n : ℕ) (op : Fin n → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)),
      (∀ i g z, op i (fun w ↦ g (Function.update w r u)) z = op i g (Function.update z r u)) →
      ∀ g z, Fin.foldl n (fun ψ i ↦ op i ψ) (fun w ↦ g (Function.update w r u)) z =
        Fin.foldl n (fun ψ i ↦ op i ψ) g (Function.update z r u) := fun n ↦ by
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro op hop g z; rw [Fin.foldl_succ, Fin.foldl_succ]
      rw [show op 0 (fun w ↦ g (Function.update w r u)) = fun w ↦ op 0 g (Function.update w r u)
        from funext (hop 0 g)]
      exact ih (fun i ↦ op i.succ) (fun i ↦ hop i.succ) (op 0 g) z
  rw [multiTildeFwdDiff_def, multiTildeFwdDiff_def]
  exact hfold d (fun i g ↦ tildeFwdDiff δ i (c i) g) htilde f y

private lemma abs_multiTildeFwdDiff_sub_le {d s : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) {δ : ℝ}
    (hδ : 0 < δ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ (s - 1 : ℕ) f)
    (hbl : ∀ b, multiIdxOrder b = s - 1 → multiPartDeriv b f ∈ boxLipschitzClass d)
    {a : Fin d → ℕ} (has : multiIdxOrder a ≤ s - 1) (x : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ b : Fin d → ℕ, multiIdxOrder b = s → ∀ z : Fin d → ℝ,
      (∀ j, 0 ≤ z j) → (∀ j, z j ≤ 4 * δ) → |multiPartDeriv b f (x + z)| ≤ M) :
    |multiTildeFwdDiff δ a f x - δ ^ multiIdxOrder a * multiPartDeriv a f x| ≤
      200 * (d : ℝ) * 12 ^ d * δ ^ s * M := by
  classical
  let aLt : ℕ → Fin d → ℕ := fun k j ↦ if j.1 < k then a j else 0
  let aGe : ℕ → Fin d → ℕ := fun k j ↦ if k ≤ j.1 then a j else 0
  let H : ℕ → ℝ := fun k ↦
    δ ^ multiIdxOrder (aLt k) * multiTildeFwdDiff δ (aGe k) (multiPartDeriv (aLt k) f) x
  have hH0 : H 0 = multiTildeFwdDiff δ a f x := by
    have hlt : aLt 0 = 0 := funext fun j ↦ by simp [aLt]
    have hge : aGe 0 = a := funext fun j ↦ by simp [aGe]
    have hm : multiPartDeriv 0 f = f := funext (multiPartDeriv_zero f)
    simp [H, hlt, hge, hm]
  have hHd : H d = δ ^ multiIdxOrder a * multiPartDeriv a f x := by
    have hlt : aLt d = a := funext fun j ↦ by simp [aLt, j.2]
    have hge : aGe d = 0 := funext fun j ↦ by simp [aGe, not_le.mpr j.2]
    simp [H, hlt, hge]
  have htel := abs_hybrid_telescope (id : ℝ → ℝ) H (fun _ ↦ 200 * 12 ^ d * δ ^ s * M) fun k hk ↦ by
    let r : Fin d := ⟨k, hk⟩
    let g : (Fin d → ℝ) → ℝ := multiPartDeriv (aLt k) f
    have hgt : ∀ l : Fin d, r < l → aLt k l = 0 := fun l hrl ↦ by
      have : ¬ l.1 < k := by change k < l.1 at hrl; omega
      simp [aLt, this]
    have hlt_succ : aLt (k + 1) = aLt k + Pi.single r (a r) := by
      ext j; by_cases hjr : j = r
      · subst hjr; simp [aLt, r]
      · have hjne : j.1 ≠ k := fun h' ↦ hjr (Fin.ext h')
        have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
        simp [aLt, hjr, hiff]
    have hge_upd : Function.update (aGe k) r 0 = aGe (k + 1) := by
      ext j; by_cases hjr : j = r
      · subst hjr; simp [aGe, r]
      · have hjne : j.1 ≠ k := fun h' ↦ hjr (Fin.ext h')
        have hiff : k ≤ j.1 ↔ k + 1 ≤ j.1 := by omega
        simp [aGe, hjr, hiff]
    have hge_split : multiTildeFwdDiff δ (aGe k) g =
        multiTildeFwdDiff δ (aGe (k + 1)) (tildeFwdDiff δ r (a r) g) := by
      rw [multiTildeFwdDiff_update_zero δ (aGe k) r g, hge_upd,
        show aGe k r = a r by simp [aGe, r], ← multiTildeFwdDiff_comm_tildeFwdDiff]
    have hstep_eq : H (k + 1) - H k =
        δ ^ multiIdxOrder (aLt k) * multiTildeFwdDiff δ (aGe (k + 1))
          (fun y ↦ δ ^ a r * (partDeriv r)^[a r] g y - tildeFwdDiff δ r (a r) g y) x := by
      dsimp only [H]
      rw [hlt_succ, multiIdxOrder_add, multiIdxOrder_single, pow_add,
        ← iterate_partDeriv_multiPartDeriv_of_gt_zero hgt (a r) f,
        hge_split, multiTildeFwdDiff_fun_sub, multiTildeFwdDiff_const_mul]; ring
    rw [id_eq, id_eq, hstep_eq, abs_mul, abs_of_nonneg (by positivity)]
    by_cases har : a r = 0
    · have hz : (fun y ↦ δ ^ a r * (partDeriv r)^[a r] g y - tildeFwdDiff δ r (a r) g y) =
          fun _ ↦ 0 := funext fun y ↦ by simp [har]
      rw [hz, multiTildeFwdDiff_zero_fun, abs_zero, mul_zero]; positivity
    · have hord_lt : multiIdxOrder (aLt k) + a r ≤ multiIdxOrder a := by
        rw [← multiIdxOrder_single r (a r), ← multiIdxOrder_add, ← hlt_succ, multiIdxOrder_def,
          multiIdxOrder_def]
        exact Finset.sum_le_sum fun j _ ↦ by dsimp [aLt]; split_ifs <;> omega
      let sk : ℕ := s - multiIdxOrder (aLt k)
      have hg_cd : ContDiff ℝ (sk - 1 : ℕ) g := contDiff_multiPartDeriv_of_le
        (by exact_mod_cast (by omega : (sk - 1) + multiIdxOrder (aLt k) ≤ s - 1)) hf
      have hg_bl : (partDeriv r)^[sk - 1] g ∈ boxLipschitzClass d := by
        rw [iterate_partDeriv_multiPartDeriv_of_gt_zero hgt (sk - 1) f]
        exact hbl _ (by rw [multiIdxOrder_add, multiIdxOrder_single]; omega)
      let E : (Fin d → ℝ) → ℝ :=
        fun y ↦ δ ^ a r * (partDeriv r)^[a r] g y - tildeFwdDiff δ r (a r) g y
      rw [show multiTildeFwdDiff δ (aGe (k + 1)) E x =
          multiTildeFwdDiff δ (aGe (k + 1)) (fun y ↦ E (Function.update y r (x r))) x from by
        rw [multiTildeFwdDiff_congr_update δ (by simp [aGe, r]) (x r) E x, Function.update_eq_self]]
      have hE_bd : |multiTildeFwdDiff δ (aGe (k + 1)) (fun y ↦ E (Function.update y r (x r))) x| ≤
          12 ^ d * (200 * δ ^ sk * M) := by
        refine abs_multiTildeFwdDiff_le (by positivity) fun b hb ↦ ?_
        let y : Fin d → ℝ := Function.update (x + fun j ↦ δ * (b j : ℝ)) r (x r)
        simpa only [E, abs_sub_comm] using abs_tildeFwdDiff_sub_deriv_le (by omega) (by omega)
          (Nat.pos_of_ne_zero har) (by omega) hδ hg_cd r hg_bl y hM fun t ht ↦ by
            rw [iterate_partDeriv_multiPartDeriv_of_gt_zero hgt sk f]
            let z : Fin d → ℝ := fun j ↦ if j = r then t - x r else δ * (b j : ℝ)
            have hpt : Function.update y r t = x + z := by
              ext j; by_cases hjr : j = r <;> simp [y, z, hjr]
            rw [hpt]
            refine hbd (aLt k + Pi.single r sk)
              (by rw [multiIdxOrder_add, multiIdxOrder_single]; omega) z
              (fun j ↦ by
                dsimp only [z]; split_ifs
                · have h1 := ht.1; simp only [y, Function.update_self] at h1; linarith
                · positivity)
              (fun j ↦ by
                dsimp only [z]; split_ifs
                · have h2 := ht.2; simp only [y, Function.update_self] at h2; linarith
                · have hbj : (b j : ℝ) ≤ 3 := by exact_mod_cast hb j
                  nlinarith)
      calc δ ^ multiIdxOrder (aLt k) *
              |multiTildeFwdDiff δ (aGe (k + 1)) (fun y ↦ E (Function.update y r (x r))) x|
          ≤ δ ^ multiIdxOrder (aLt k) * (12 ^ d * (200 * δ ^ sk * M)) :=
            mul_le_mul_of_nonneg_left hE_bd (by positivity)
        _ = 200 * 12 ^ d * (δ ^ multiIdxOrder (aLt k) * δ ^ sk) * M := by ring
        _ = 200 * 12 ^ d * δ ^ s * M := by
            rw [← pow_add, show multiIdxOrder (aLt k) + sk = s by omega]
  rw [id_eq, id_eq, hHd, hH0, abs_sub_comm] at htel
  exact htel.trans_eq (by simp [Finset.sum_const, Fintype.card_fin]; ring)

/-- **Lemma~\ref{lem:Dapprox}** (uniform bound form): at lattice floor points
$\delta \bm{k}(\bm{x})$, the partial derivatives $D^{\bm{a}} Af$ of order
$1 \le |\bm{a}|_1 \le s - 1$ approximate $D^{\bm{a}} f$ up to $C(d) \delta^{s - |\bm{a}|_1} M$. -/
theorem exists_multiPartDeriv_interpOp_sub_le (d : ℕ) :
    ∃ C > 0, ∀ {s : ℕ}, 1 ≤ s → s ≤ 4 → ∀ {δ : ℝ}, 0 < δ →
      ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ (s - 1 : ℕ) f →
      (∀ b, multiIdxOrder b = s - 1 → multiPartDeriv b f ∈ boxLipschitzClass d) →
      ∀ {a : Fin d → ℕ}, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ s - 1 →
      ∀ (x : Fin d → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ b : Fin d → ℕ, multiIdxOrder b = s → ∀ z : Fin d → ℝ,
        (∀ j, 0 ≤ z j) → (∀ j, z j ≤ 4 * δ) →
        |multiPartDeriv b f (gridPoint δ (gridFloor δ x) + z)| ≤ M) →
      |multiPartDeriv a (interpOp δ f) (gridPoint δ (gridFloor δ x)) -
          multiPartDeriv a f (gridPoint δ (gridFloor δ x))| ≤
        C * δ ^ (s - multiIdxOrder a) * M := by
  refine ⟨200 * ((d : ℝ) + 1) * 12 ^ d, by positivity,
    fun {s} hs1 hs4 {δ} hδ {f} hf hbl {a} _ has x {M} hM hbd ↦ ?_⟩
  let y := gridPoint δ (gridFloor δ x)
  rw [multiPartDeriv_interpOp_gridFloor hδ f (by omega) x]
  have h1 := abs_multiTildeFwdDiff_sub_le hs1 hs4 hδ hf hbl has y hM hbd
  have hfact : δ⁻¹ ^ multiIdxOrder a * multiTildeFwdDiff δ a f y - multiPartDeriv a f y =
      δ⁻¹ ^ multiIdxOrder a *
        (multiTildeFwdDiff δ a f y - δ ^ multiIdxOrder a * multiPartDeriv a f y) := by
    rw [mul_sub, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
  have hpow : δ⁻¹ ^ multiIdxOrder a * δ ^ s = δ ^ (s - multiIdxOrder a) := by
    conv_lhs => rw [show s = multiIdxOrder a + (s - multiIdxOrder a) by omega]
    rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
  rw [hfact, abs_mul, abs_of_nonneg (by positivity)]
  calc δ⁻¹ ^ multiIdxOrder a *
          |multiTildeFwdDiff δ a f y - δ ^ multiIdxOrder a * multiPartDeriv a f y|
      ≤ δ⁻¹ ^ multiIdxOrder a * (200 * (d : ℝ) * 12 ^ d * δ ^ s * M) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 200 * (d : ℝ) * 12 ^ d * (δ⁻¹ ^ multiIdxOrder a * δ ^ s) * M := by ring
    _ = 200 * (d : ℝ) * 12 ^ d * δ ^ (s - multiIdxOrder a) * M := by rw [hpow]
    _ ≤ 200 * ((d : ℝ) + 1) * 12 ^ d * δ ^ (s - multiIdxOrder a) * M := by
        have : 0 ≤ 200 * 12 ^ d * δ ^ (s - multiIdxOrder a) * M := by positivity
        nlinarith

/-- **Lemma~\ref{lem:Dapprox}** (supremum form): lattice-point derivative approximation bounded
by the local box supremum of $s$-th partial derivatives. -/
theorem exists_multiPartDeriv_interpOp_sub_sSup (d : ℕ) :
    ∃ C > 0, ∀ {s : ℕ}, 1 ≤ s → s ≤ 4 → ∀ {δ : ℝ}, 0 < δ →
      ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ (s - 1 : ℕ) f →
      (∀ b, multiIdxOrder b = s - 1 → multiPartDeriv b f ∈ boxLipschitzClass d) →
      ∀ {a : Fin d → ℕ}, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ s - 1 →
      ∀ (x : Fin d → ℝ),
      |multiPartDeriv a (interpOp δ f) (gridPoint δ (gridFloor δ x)) -
          multiPartDeriv a f (gridPoint δ (gridFloor δ x))| ≤
        C * δ ^ (s - multiIdxOrder a) *
          sSup ({0} ∪ {|multiPartDeriv b f (gridPoint δ (gridFloor δ x) + z)| |
            (b : Fin d → ℕ) (z : Fin d → ℝ) (_ : multiIdxOrder b = s)
            (_ : (∀ j, 0 ≤ z j) ∧ (∀ j, z j ≤ 4 * δ))}) := by
  obtain ⟨C, hC, hbd⟩ := exists_multiPartDeriv_interpOp_sub_le d
  refine ⟨C, hC, fun {s} hs1 hs4 {δ} hδ {f} hf hbl {a} ha1 has x ↦ ?_⟩
  have hbdd := bddAbove_multiPartDeriv_box hs1 hbl hδ (gridPoint δ (gridFloor δ x))
  exact hbd hs1 hs4 hδ hf hbl ha1 has x (le_csSup hbdd (Or.inl rfl))
    fun b hb z hz0 hz4 ↦ le_csSup hbdd (Or.inr ⟨b, z, hb, ⟨hz0, hz4⟩, rfl⟩)

/-- **Lemma~\ref{lem:Dapprox}** (existential decomposition form): for $1 \le |\bm{a}|_1 \le s - 1$,
there exists $E : \mathbb{R}^d \to \mathbb{R}$ with
$D^{\bm{a}} Af(\delta \bm{k}(\bm{x})) = D^{\bm{a}} f(\delta \bm{k}(\bm{x})) +
\delta^{s - |\bm{a}|_1} E(\delta \bm{k}(\bm{x}))$ and $|E(\bm{x})|$ controlled by the local
supremum of $s$-th partial derivatives on $[\bm{x}, \bm{x} + 4\delta\bm{e}]$. -/
theorem exists_multiPartDeriv_interpOp_decomp (d : ℕ) :
    ∃ C > 0, ∀ {s : ℕ}, 1 ≤ s → s ≤ 4 → ∀ {δ : ℝ}, 0 < δ →
      ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ (s - 1 : ℕ) f →
      (∀ b, multiIdxOrder b = s - 1 → multiPartDeriv b f ∈ boxLipschitzClass d) →
      ∀ {a : Fin d → ℕ}, 1 ≤ multiIdxOrder a → multiIdxOrder a ≤ s - 1 →
      ∃ E : (Fin d → ℝ) → ℝ,
        (∀ x : Fin d → ℝ,
          multiPartDeriv a (interpOp δ f) (gridPoint δ (gridFloor δ x)) =
            multiPartDeriv a f (gridPoint δ (gridFloor δ x)) +
              δ ^ (s - multiIdxOrder a) * E (gridPoint δ (gridFloor δ x))) ∧
        ∀ x : Fin d → ℝ,
          |E x| ≤ C * sSup ({0} ∪ {|multiPartDeriv b f (x + z)| |
            (b : Fin d → ℕ) (z : Fin d → ℝ) (_ : multiIdxOrder b = s)
            (_ : (∀ j, 0 ≤ z j) ∧ (∀ j, z j ≤ 4 * δ))}) := by
  refine ⟨200 * ((d : ℝ) + 1) * 12 ^ d, by positivity,
    fun {s} hs1 hs4 {δ} hδ {f} hf hbl {a} _ has ↦ ?_⟩
  refine ⟨fun x ↦ δ⁻¹ ^ (s - multiIdxOrder a) *
      (δ⁻¹ ^ multiIdxOrder a * multiTildeFwdDiff δ a f x - multiPartDeriv a f x),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [multiPartDeriv_interpOp_gridFloor hδ f (by omega) x, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hδ.ne', one_pow, one_mul]; ring
  · have hbdd := bddAbove_multiPartDeriv_box hs1 hbl hδ x
    let M := sSup ({0} ∪ {|multiPartDeriv b f (x + z)| |
      (b : Fin d → ℕ) (z : Fin d → ℝ) (_ : multiIdxOrder b = s)
      (_ : (∀ j, 0 ≤ z j) ∧ (∀ j, z j ≤ 4 * δ))})
    have hM : 0 ≤ M := le_csSup hbdd (Or.inl rfl)
    have h1 := abs_multiTildeFwdDiff_sub_le hs1 hs4 hδ hf hbl has x hM
      fun b hb z hz0 hz4 ↦ le_csSup hbdd (Or.inr ⟨b, z, hb, ⟨hz0, hz4⟩, rfl⟩)
    have hpow_s : δ⁻¹ ^ s = δ⁻¹ ^ (s - multiIdxOrder a) * δ⁻¹ ^ multiIdxOrder a := by
      rw [← pow_add, show s - multiIdxOrder a + multiIdxOrder a = s by omega]
    have hrew : δ⁻¹ ^ (s - multiIdxOrder a) *
          (δ⁻¹ ^ multiIdxOrder a * multiTildeFwdDiff δ a f x - multiPartDeriv a f x) =
        δ⁻¹ ^ s * (multiTildeFwdDiff δ a f x - δ ^ multiIdxOrder a * multiPartDeriv a f x) := by
      rw [hpow_s, mul_sub, mul_sub, mul_assoc (δ⁻¹ ^ (s - multiIdxOrder a)),
        mul_assoc (δ⁻¹ ^ (s - multiIdxOrder a)), ← mul_assoc (δ⁻¹ ^ multiIdxOrder a),
        ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
    have hinv : δ⁻¹ ^ s * δ ^ s = 1 := by rw [← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow]
    dsimp only; rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    calc δ⁻¹ ^ s * |multiTildeFwdDiff δ a f x - δ ^ multiIdxOrder a * multiPartDeriv a f x|
        ≤ δ⁻¹ ^ s * (200 * (d : ℝ) * 12 ^ d * δ ^ s * M) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 200 * (d : ℝ) * 12 ^ d * (δ⁻¹ ^ s * δ ^ s) * M := by ring
      _ = 200 * (d : ℝ) * 12 ^ d * M := by rw [hinv, mul_one]
      _ ≤ 200 * ((d : ℝ) + 1) * 12 ^ d * M := by
          have : 0 ≤ 200 * 12 ^ d * M := by positivity
          nlinarith

/-! ### Multivariate Taylor expansion and interpolation error (`\label{prop:interperror}`) -/

private lemma partDeriv_cons {d : ℕ} (j : Fin d) (u : ℝ) (f : (Fin (d + 1) → ℝ) → ℝ)
    (z : Fin d → ℝ) :
    partDeriv j (fun w ↦ f (Fin.cons u w)) z = partDeriv j.succ f (Fin.cons u z) := by
  rw [partDeriv_def, partDeriv_def]; simp only [Fin.cons_succ]
  congr 1; ext t; congr 1; ext l
  refine Fin.cases ?_ (fun k ↦ ?_) l
  · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
  · by_cases hkj : k = j <;> simp [hkj, Fin.succ_inj]

private lemma multiPartDeriv_cons {d : ℕ} (m : ℕ) (b : Fin d → ℕ) (u : ℝ)
    (f : (Fin (d + 1) → ℝ) → ℝ) (z : Fin d → ℝ) :
    multiPartDeriv b (fun w ↦ (partDeriv 0)^[m] f (Fin.cons u w)) z =
      multiPartDeriv (Fin.cons m b) f (Fin.cons u z) := by
  have hiter : ∀ (j : Fin d) (k : ℕ) (h : (Fin (d + 1) → ℝ) → ℝ) (w : Fin d → ℝ),
      (partDeriv j.succ)^[k] h (Fin.cons u w) =
        (partDeriv j)^[k] (fun v ↦ h (Fin.cons u v)) w := fun j k ↦ by
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro h w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← partDeriv_cons]
      exact congrArg (fun φ ↦ partDeriv j φ w) (funext (ih h))
  rw [multiPartDeriv_def, multiPartDeriv_def, Fin.foldl_succ, Fin.cons_zero]
  exact (foldl_cons_comm u (fun j g ↦ (partDeriv j.succ)^[b j] g)
    (fun j g ↦ (partDeriv j)^[b j] g) (fun j h w ↦ hiter j (b j) h w)
    ((partDeriv 0)^[m] f) z).symm

private lemma comp_cons_mem_boxLipschitzClass {d : ℕ} (u : ℝ) {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : f ∈ boxLipschitzClass (d + 1)) :
    (fun w : Fin d → ℝ ↦ f (Fin.cons u w)) ∈ boxLipschitzClass d := by
  let g : (Fin d → ℝ) → ℝ := fun w ↦ f (Fin.cons u w)
  have hbdd : ∀ x y : Fin d → ℝ, BddAbove ({0} ∪ {|partDeriv i g z| |
      (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)}) := fun x y ↦ by
    refine ((mem_boxLipschitzClass_iff.mp hf).1 (Fin.cons u x) (Fin.cons u y)).mono ?_
    rintro r (rfl | ⟨i, z, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨i.succ, Fin.cons u z,
        ⟨fun l ↦ Fin.cases (by simp) (fun k ↦ by simpa using h1 k) l,
         fun l ↦ Fin.cases (by simp) (fun k ↦ by simpa using h2 k) l⟩,
        congrArg abs (partDeriv_cons i u f z).symm⟩
  refine mem_boxLipschitzClass_iff.mpr ⟨hbdd, fun x y ↦ ?_⟩
  let M : ℝ := sSup ({0} ∪ {|partDeriv i g z| |
    (i : Fin d) (z : Fin d → ℝ) (_ : x ⊓ y ≤ z ∧ z ≤ x ⊔ y)})
  let hybrid : ℕ → Fin d → ℝ := fun k j ↦ if j.1 < k then x j else y j
  have htel := abs_hybrid_telescope g hybrid (fun j ↦ M * |x j - y j|) fun k hk ↦ by
    let i : Fin d := ⟨k, hk⟩
    let w : Fin d → ℝ := hybrid k
    have hsucc : hybrid (k + 1) = Function.update w i (x i) := by
      ext j; by_cases hji : j = i
      · subst hji; simp [hybrid, w, i]
      · have hjne : j.1 ≠ k := fun h' ↦ hji (Fin.ext h')
        have hiff : j.1 < k + 1 ↔ j.1 < k := by omega
        simp [hybrid, w, hji, hiff]
    have hcur : hybrid k = Function.update w i (y i) := by
      ext j; by_cases hji : j = i <;> simp [hybrid, w, i, hji]
    have hupd_cons : ∀ t : ℝ, Fin.cons u (Function.update w i t) =
        Function.update (Fin.cons (α := fun _ ↦ ℝ) u w) i.succ t := fun t ↦ by
      ext l; refine Fin.cases (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm])
        (fun j ↦ by by_cases hji : j = i <;> simp [hji, Fin.succ_inj]) l
    rw [hsucc, hcur]; dsimp only [g]; rw [hupd_cons, hupd_cons]
    refine abs_update_sub_le_of_mem_boxLipschitzClass hf i.succ (Fin.cons u w) fun t ht ↦ ?_
    rw [← hupd_cons, ← partDeriv_cons]
    refine le_csSup (hbdd x y) (Or.inr ⟨i, Function.update w i t, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, rfl⟩)
    · by_cases hji : j = i
      · subst hji; rw [Function.update_self, Pi.inf_apply]; exact ht.1.trans_eq' (min_comm _ _)
      · rw [Function.update_of_ne hji, Pi.inf_apply]; dsimp [w, hybrid]; split_ifs <;> simp
    · by_cases hji : j = i
      · subst hji; rw [Function.update_self, Pi.sup_apply]; exact ht.2.trans_eq (max_comm _ _)
      · rw [Function.update_of_ne hji, Pi.sup_apply]; dsimp [w, hybrid]; split_ifs <;> simp
  rw [show hybrid d = x from funext fun j ↦ by simp [hybrid, j.2],
    show hybrid 0 = y from funext fun j ↦ by simp [hybrid]] at htel
  exact htel.trans_eq (by rw [← Finset.mul_sum, vecL1Norm_def, mul_comm]; rfl)

/-- Multivariate coordinate-by-coordinate Taylor expansion remainder bound for $f \in C^{s-1}$ with
all $(s-1)$-th partial derivatives in `boxLipschitzClass d`. -/
theorem abs_multiTaylor_sub_le_of_boxLipschitzClass :
    ∀ {d s : ℕ}, 1 ≤ s → ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ (s - 1 : ℕ) f →
      (∀ b, multiIdxOrder b = s - 1 → multiPartDeriv b f ∈ boxLipschitzClass d) →
      ∀ {y x : Fin d → ℝ} {δ M : ℝ}, 0 ≤ δ → y ≤ x → (∀ j, x j - y j ≤ δ) → 0 ≤ M →
      (∀ a, multiIdxOrder a = s → ∀ z, y ≤ z → z ≤ x → |multiPartDeriv a f z| ≤ M) →
      |f x - ∑ a ∈ Finset.univ.filter (fun a : Fin d → Fin s ↦
          multiIdxOrder (fun j ↦ (a j).1) ≤ s - 1),
          (∏ j : Fin d, (x j - y j) ^ (a j).1 / ((a j).1.factorial : ℝ)) *
            multiPartDeriv (fun j ↦ (a j).1) f y| ≤
        (s + 1 : ℝ) ^ d * δ ^ s * M
  | 0, s, hs, f, _, _, y, x, δ, M, hδ, _, _, hM, _ => by
    have hxy : x = y := funext fun j ↦ Fin.elim0 j
    let a₀ : Fin 0 → Fin s := Fin.elim0
    have hfilt : Finset.univ.filter (fun a : Fin 0 → Fin s ↦
        multiIdxOrder (fun j ↦ (a j).1) ≤ s - 1) = {a₀} := by
      ext a; simp [a₀, funext_iff, multiIdxOrder_def]
    rw [hxy, hfilt, Finset.sum_singleton]
    have h0 : (fun j : Fin 0 ↦ (a₀ j).1) = 0 := funext fun j ↦ Fin.elim0 j
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, h0, multiPartDeriv_zero, sub_self,
      abs_zero, pow_zero]
    positivity
  | d + 1, s, hs, f, hf, hbl, y, x, δ, M, hδ, hyx, hstep, hM, hbd => by
    let y' : Fin d → ℝ := Fin.tail y
    let x' : Fin d → ℝ := Fin.tail x
    let z₀ : Fin (d + 1) → ℝ := Fin.cons (y 0) x'
    have hupd_x : Function.update z₀ 0 (z₀ 0 + (x 0 - y 0)) = x := by
      ext l; refine Fin.cases (by simp [z₀]) (fun j ↦ by simp [z₀, x', Fin.tail]) l
    have hbl0 : (partDeriv 0)^[s - 1] f ∈ boxLipschitzClass (d + 1) := by
      have h1 : (partDeriv 0)^[s - 1] f = multiPartDeriv (Pi.single 0 (s - 1)) f :=
        funext fun u ↦ (multiPartDeriv_single 0 (s - 1) f u).symm
      rw [h1]; exact hbl _ (by simp)
    have h0_rem : |f x - ∑ m ∈ Finset.range s,
        ((x 0 - y 0) ^ m / (m.factorial : ℝ)) * (partDeriv 0)^[m] f z₀| ≤ δ ^ s * M := by
      have h1 := abs_taylor_sub_le_of_boxLipschitzClass hs hf 0 hbl0 z₀ (h := x 0 - y 0) hM
        fun t ht ↦ by
          rw [show (partDeriv 0)^[s] f = multiPartDeriv (Pi.single 0 s) f from
            funext fun u ↦ (multiPartDeriv_single 0 s f u).symm]
          have ht' : t ∈ Set.Icc (y 0) (x 0) := by simpa [z₀, Set.uIcc_of_le (hyx 0)] using ht
          refine hbd (Pi.single 0 s) (by simp) (Function.update z₀ 0 t)
            (fun l ↦ Fin.cases (by simpa using ht'.1)
              (fun j ↦ by simpa [z₀, x', Fin.tail] using hyx j.succ) l)
            (fun l ↦ Fin.cases (by simpa using ht'.2) (fun j ↦ by simp [z₀, x', Fin.tail]) l)
      rw [hupd_x, abs_of_nonneg (sub_nonneg.mpr (hyx 0))] at h1
      have hpow : (x 0 - y 0) ^ s / ((s - 1).factorial : ℝ) ≤ δ ^ s := by
        have hfac : (1 : ℝ) ≤ ((s - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (s - 1)
        exact (div_le_self (pow_nonneg (sub_nonneg.mpr (hyx 0)) s) hfac).trans
          (pow_le_pow_left₀ (sub_nonneg.mpr (hyx 0)) (hstep 0) s)
      exact h1.trans (mul_le_mul_of_nonneg_right hpow hM)
    have hcons_cd : ContDiff ℝ (s - 1 : ℕ)
        (fun w : Fin d → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) (y 0) w) := by
      refine contDiff_pi.mpr fun l ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) l
      · simpa only [Fin.cons_zero] using
          (contDiff_const : ContDiff ℝ (s - 1 : ℕ) fun _ : Fin d → ℝ ↦ y 0)
      · simpa only [Fin.cons_succ] using contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j
    have h_ih : ∀ m : Fin s,
        |(partDeriv 0)^[m.1] f z₀ -
          ∑ b ∈ Finset.univ.filter (fun b : Fin d → Fin (s - m.1) ↦
              multiIdxOrder (fun j ↦ (b j).1) ≤ s - m.1 - 1),
            (∏ j : Fin d, (x' j - y' j) ^ (b j).1 / ((b j).1.factorial : ℝ)) *
              multiPartDeriv (Fin.cons m.1 (fun j ↦ (b j).1)) f y| ≤
          ((s - m.1 + 1 : ℕ) : ℝ) ^ d * δ ^ (s - m.1) * M := fun m ↦ by
      let gm : (Fin d → ℝ) → ℝ := fun w ↦ (partDeriv 0)^[m.1] f (Fin.cons (y 0) w)
      have hgm_cd : ContDiff ℝ (s - m.1 - 1 : ℕ) gm := by
        have hpd : ContDiff ℝ (s - m.1 - 1 : ℕ) ((partDeriv 0)^[m.1] f) := by
          rw [show (partDeriv 0)^[m.1] f = multiPartDeriv (Pi.single 0 m.1) f from
            funext fun u ↦ (multiPartDeriv_single 0 m.1 f u).symm]
          exact contDiff_multiPartDeriv_of_le (by rw [multiIdxOrder_single]; exact_mod_cast
            (by have := m.2; omega : s - m.1 - 1 + m.1 ≤ s - 1)) hf
        exact hpd.comp (hcons_cd.of_le (by exact_mod_cast (by omega : s - m.1 - 1 ≤ s - 1)))
      have hgm_bl : ∀ b, multiIdxOrder b = s - m.1 - 1 →
          multiPartDeriv b gm ∈ boxLipschitzClass d := fun b hb ↦ by
        rw [show multiPartDeriv b gm = fun w ↦ multiPartDeriv (Fin.cons m.1 b) f (Fin.cons (y 0) w)
          from funext (multiPartDeriv_cons m.1 b (y 0) f)]
        refine comp_cons_mem_boxLipschitzClass (y 0) (hbl (Fin.cons m.1 b) ?_)
        rw [multiIdxOrder_def, Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        have := m.2; rw [← multiIdxOrder_def]; omega
      have hres := abs_multiTaylor_sub_le_of_boxLipschitzClass (d := d) (s := s - m.1)
        (by have := m.2; omega) hgm_cd hgm_bl hδ (fun j ↦ hyx j.succ) (fun j ↦ hstep j.succ) hM
        fun b hb w hw1 hw2 ↦ by
          rw [multiPartDeriv_cons]
          refine hbd (Fin.cons m.1 b) ?_ (Fin.cons (y 0) w)
            (fun l ↦ Fin.cases (by simp) (fun j ↦ by simpa [y'] using hw1 j) l)
            (fun l ↦ Fin.cases (by simpa using hyx 0) (fun j ↦ by simpa [x'] using hw2 j) l)
          rw [multiIdxOrder_def, Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          rw [← multiIdxOrder_def]; have := m.2; omega
      have hy_cons : Fin.cons (y 0) (fun j : Fin d ↦ y j.succ) = y := Fin.cons_self_tail y
      have hx_tail : Fin.tail x = fun j : Fin d ↦ x j.succ := rfl
      simpa only [gm, z₀, multiPartDeriv_cons, hy_cons, x', y', hx_tail, Fin.tail,
        Nat.cast_add, Nat.cast_one] using hres
    have hsum_eq : ∑ a ∈ Finset.univ.filter (fun a : Fin (d + 1) → Fin s ↦
          multiIdxOrder (fun j ↦ (a j).1) ≤ s - 1),
          (∏ j : Fin (d + 1), (x j - y j) ^ (a j).1 / ((a j).1.factorial : ℝ)) *
            multiPartDeriv (fun j ↦ (a j).1) f y =
        ∑ m : Fin s, ((x 0 - y 0) ^ m.1 / (m.1.factorial : ℝ)) *
          ∑ b ∈ Finset.univ.filter (fun b : Fin d → Fin (s - m.1) ↦
              multiIdxOrder (fun j ↦ (b j).1) ≤ s - m.1 - 1),
            (∏ j : Fin d, (x' j - y' j) ^ (b j).1 / ((b j).1.factorial : ℝ)) *
              multiPartDeriv (Fin.cons m.1 (fun j ↦ (b j).1)) f y := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sigma (s := Finset.univ)
        (t := fun m : Fin s ↦ Finset.univ.filter (fun b : Fin d → Fin (s - m.1) ↦
          multiIdxOrder (fun j ↦ (b j).1) ≤ s - m.1 - 1))
        (f := fun p ↦ ((x 0 - y 0) ^ p.1.1 / (p.1.1.factorial : ℝ)) *
          ((∏ j : Fin d, (x' j - y' j) ^ (p.2 j).1 / ((p.2 j).1.factorial : ℝ)) *
            multiPartDeriv (Fin.cons p.1.1 (fun j ↦ (p.2 j).1)) f y))]
      refine (Finset.sum_bij (fun p _ ↦
        Fin.cons p.1 (fun j ↦ Fin.castLE (Nat.sub_le s p.1.1) (p.2 j)))
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun a ha ↦ ?_) (fun p _ ↦ ?_)).symm
      · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
        rw [multiIdxOrder_def, Fin.sum_univ_succ, Fin.cons_zero]
        have := p.1.2; rw [multiIdxOrder_def] at hp
        simp only [Fin.cons_succ, Fin.val_castLE]; omega
      · have h0 : p₁.1 = p₂.1 := by simpa using congrFun heq 0
        rcases p₁ with ⟨m₁, b₁⟩; rcases p₂ with ⟨m₂, b₂⟩; dsimp only at h0; subst h0
        congr 1; ext j; simpa using congrArg Fin.val (congrFun heq j.succ)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [multiIdxOrder_def, Fin.sum_univ_succ] at ha
        let b : Fin d → Fin (s - (a 0).1) := fun j ↦ ⟨(a j.succ).1, by
          have hj : (a j.succ).1 ≤ ∑ k : Fin d, (a k.succ).1 :=
            Finset.single_le_sum (f := fun k : Fin d ↦ (a k.succ).1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega⟩
        refine ⟨⟨a 0, b⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
            multiIdxOrder_def, b]; omega
        · ext l; refine Fin.cases (by simp) (fun j ↦ by simp [b]) l
      · simp only [Fin.prod_univ_succ, mul_assoc, Fin.cons_zero, Fin.cons_succ, Fin.val_castLE,
          x', y', Fin.tail]
        congr 3
        ext l; refine Fin.cases (by simp) (fun j ↦ by simp) l
    rw [hsum_eq]
    let T0 : ℝ := ∑ m ∈ Finset.range s,
      ((x 0 - y 0) ^ m / (m.factorial : ℝ)) * (partDeriv 0)^[m] f z₀
    have hdiff_tail : |T0 - ∑ m : Fin s, ((x 0 - y 0) ^ m.1 / (m.1.factorial : ℝ)) *
          ∑ b ∈ Finset.univ.filter (fun b : Fin d → Fin (s - m.1) ↦
              multiIdxOrder (fun j ↦ (b j).1) ≤ s - m.1 - 1),
            (∏ j : Fin d, (x' j - y' j) ^ (b j).1 / ((b j).1.factorial : ℝ)) *
              multiPartDeriv (Fin.cons m.1 (fun j ↦ (b j).1)) f y| ≤
        (s : ℝ) * (s + 1 : ℝ) ^ d * δ ^ s * M := by
      have hT0_fin : T0 = ∑ m : Fin s,
          ((x 0 - y 0) ^ m.1 / (m.1.factorial : ℝ)) * (partDeriv 0)^[m.1] f z₀ := by
        dsimp only [T0]; rw [← Fin.sum_univ_eq_sum_range]
      rw [hT0_fin, ← Finset.sum_sub_distrib]
      calc |∑ m : Fin s, _|
          ≤ ∑ m : Fin s, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m : Fin s, ((s + 1 : ℝ) ^ d * δ ^ s * M) := Finset.sum_le_sum fun m _ ↦ by
            rw [← mul_sub, abs_mul,
              abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr (hyx 0)) _)
                (Nat.cast_nonneg _))]
            have hcoef : (x 0 - y 0) ^ m.1 / (m.1.factorial : ℝ) ≤ δ ^ m.1 :=
              (div_le_self (pow_nonneg (sub_nonneg.mpr (hyx 0)) _)
                (by exact_mod_cast Nat.factorial_pos m.1)).trans
                (pow_le_pow_left₀ (sub_nonneg.mpr (hyx 0)) (hstep 0) m.1)
            have hbase : ((s - m.1 + 1 : ℕ) : ℝ) ^ d ≤ (s + 1 : ℝ) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg _)
                (by exact_mod_cast (by omega : s - m.1 + 1 ≤ s + 1)) d
            calc ((x 0 - y 0) ^ m.1 / (m.1.factorial : ℝ)) * |_|
                ≤ δ ^ m.1 * (((s - m.1 + 1 : ℕ) : ℝ) ^ d * δ ^ (s - m.1) * M) :=
                  mul_le_mul hcoef (h_ih m) (abs_nonneg _) (by positivity)
              _ ≤ δ ^ m.1 * ((s + 1 : ℝ) ^ d * δ ^ (s - m.1) * M) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hbase (by positivity)) hM)
                    (by positivity)
              _ = (s + 1 : ℝ) ^ d * (δ ^ m.1 * δ ^ (s - m.1)) * M := by ring
              _ = (s + 1 : ℝ) ^ d * δ ^ s * M := by
                  rw [← pow_add, show m.1 + (s - m.1) = s by have := m.2; omega]
        _ = (s : ℝ) * (s + 1 : ℝ) ^ d * δ ^ s * M := by
            simp [Finset.sum_const, Fintype.card_fin]; ring
    have hone : (1 : ℝ) ≤ (s + 1 : ℝ) ^ d := one_le_pow₀ (by linarith)
    have hMδ : 0 ≤ δ ^ s * M := by positivity
    have htri := abs_sub_le (f x) T0 (∑ m : Fin s, ((x 0 - y 0) ^ m.1 / (m.1.factorial : ℝ)) *
      ∑ b ∈ Finset.univ.filter (fun b : Fin d → Fin (s - m.1) ↦
          multiIdxOrder (fun j ↦ (b j).1) ≤ s - m.1 - 1),
        (∏ j : Fin d, (x' j - y' j) ^ (b j).1 / ((b j).1.factorial : ℝ)) *
          multiPartDeriv (Fin.cons m.1 (fun j ↦ (b j).1)) f y)
    have hfin : (1 + (s : ℝ) * (s + 1 : ℝ) ^ d) * (δ ^ s * M) ≤
        (s + 1 : ℝ) ^ (d + 1) * δ ^ s * M := by
      rw [pow_succ', mul_assoc ((s + 1 : ℝ) * (s + 1 : ℝ) ^ d)]
      exact mul_le_mul_of_nonneg_right (by linarith) hMδ
    linarith

private lemma abs_multiFwdDiff_le_box_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ (n : ℕ) (a : Fin d → ℕ), multiIdxOrder a = n →
      ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ n f → ∀ (u : Fin d → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ z : Fin d → ℝ, (∀ j, 0 ≤ z j) → (∀ j, z j ≤ δ * (a j : ℝ)) →
        |multiPartDeriv a f (u + z)| ≤ M) →
      |multiFwdDiff δ a f u| ≤ M * δ ^ n
  | 0, a, ha, f, _, u, M, _, hbd => by
    obtain rfl : a = 0 := multiIdxOrder_eq_zero_iff.mp ha
    simpa using hbd 0 (fun _ ↦ le_rfl) (fun _ ↦ by simp)
  | n + 1, a, ha, f, hf, u, M, hM, hbd => by
    obtain ⟨i, a', ha_eq, ha'_ord⟩ := exists_decompose_of_multiIdxOrder_succ ha
    let g : (Fin d → ℝ) → ℝ := stepFwdDiff δ i f
    have hfa' : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hshift : ContDiff ℝ n (fun y ↦ f (y + δ • Pi.single i 1)) :=
      hfa'.comp (contDiff_id.add contDiff_const)
    have hg_fun : g = fun y ↦ f (y + δ • Pi.single i 1) - f y := funext (stepFwdDiff_def δ i f)
    have hg_cd : ContDiff ℝ n g := hg_fun ▸ hshift.sub hfa'
    have hg_bd : ∀ z : Fin d → ℝ, (∀ j, 0 ≤ z j) → (∀ j, z j ≤ δ * (a' j : ℝ)) →
        |multiPartDeriv a' g (u + z)| ≤ M * δ := fun z hz0 hza' ↦ by
      rw [hg_fun, multiPartDeriv_fun_sub (ha'_ord ▸ hshift) (ha'_ord ▸ hfa'),
        multiPartDeriv_comp_add_const]
      have hF_diff : Differentiable ℝ (multiPartDeriv a' f) :=
        (contDiff_multiPartDeriv_of_le (by rw [ha'_ord]; exact_mod_cast (by omega : 1 + n ≤ n + 1))
          hf).differentiable one_ne_zero
      have hupd : u + z + δ • Pi.single i 1 = Function.update (u + z) i ((u + z) i + δ) := by
        classical
        ext l; by_cases hli : l = i <;> simp [hli]
      have hpart : partDeriv i (multiPartDeriv a' f) = multiPartDeriv a f := by
        rw [ha_eq]; exact partDeriv_multiPartDeriv_of_contDiff
          (by rw [ha'_ord]; exact_mod_cast hf)
      rw [hupd]
      simpa only [Function.update_eq_self, add_sub_cancel_left, abs_of_nonneg hδ] using
        abs_update_sub_le hF_diff (u + z) i (Set.Icc ((u + z) i) ((u + z) i + δ)) (convex_Icc _ _)
        (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) fun t ht ↦ by
          classical
          rw [hpart]
          let z' : Fin d → ℝ := Function.update z i (t - u i)
          have hpt : Function.update (u + z) i t = u + z' := by
            ext l; by_cases hli : l = i <;> simp [z', hli]
          rw [hpt]
          refine hbd z' (fun l ↦ by
              by_cases hli : l = i
              · subst hli; have h1 := ht.1; simp only [Pi.add_apply] at h1
                simp only [z', Function.update_self]; linarith [hz0 l]
              · simp [z', hli, hz0 l])
            (fun l ↦ by
              by_cases hli : l = i
              · subst hli; have h2 := ht.2; simp only [Pi.add_apply] at h2
                simp only [z', Function.update_self, ha_eq, Pi.add_apply, Pi.single_eq_same,
                  Nat.cast_add, Nat.cast_one]
                linarith [hza' l]
              · simp only [z', Function.update_of_ne hli, ha_eq, Pi.add_apply,
                  Pi.single_eq_of_ne hli, add_zero]; exact hza' l)
    have ih := abs_multiFwdDiff_le_box_contDiff hδ n a' ha'_ord hg_cd u (mul_nonneg hM hδ) hg_bd
    have hg_eq : multiFwdDiff δ (Pi.single i 1) f = g := funext fun y ↦ by
      rw [multiFwdDiff_single, Function.iterate_one]
    conv_lhs => rw [ha_eq, multiFwdDiff_add, hg_eq]
    exact ih.trans_eq (by rw [pow_succ]; ring)

private lemma abs_multiFwdDiff_le_box_of_boxLipschitzClass {d s : ℕ} (hs : 1 ≤ s) {δ : ℝ}
    (hδ : 0 < δ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ (s - 1 : ℕ) f)
    (hbl : ∀ b, multiIdxOrder b = s - 1 → multiPartDeriv b f ∈ boxLipschitzClass d)
    {a : Fin d → ℕ} (ha : multiIdxOrder a = s) (u : Fin d → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ z : Fin d → ℝ, (∀ j, 0 ≤ z j) → (∀ j, z j ≤ δ * (a j : ℝ)) →
      |multiPartDeriv a f (u + z)| ≤ M) :
    |multiFwdDiff δ a f u| ≤ δ ^ s * M := by
  classical
  obtain ⟨r, a', ha_eq, ha'_ord, hgt⟩ := exists_largest_decompose (by omega : 1 ≤ multiIdxOrder a)
  have ha's : multiIdxOrder a' = s - 1 := by omega
  let g : (Fin d → ℝ) → ℝ := stepFwdDiff δ r f
  have hshift : ContDiff ℝ (s - 1 : ℕ) (fun y ↦ f (y + δ • Pi.single r 1)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have hg_fun : g = fun y ↦ f (y + δ • Pi.single r 1) - f y := funext (stepFwdDiff_def δ r f)
  have hg_cd : ContDiff ℝ (s - 1 : ℕ) g := hg_fun ▸ hshift.sub hf
  have hres := abs_multiFwdDiff_le_box_contDiff hδ.le (s - 1) a' ha's hg_cd u (mul_nonneg hM hδ.le)
    fun z hz0 hza' ↦ by
      rw [hg_fun, multiPartDeriv_fun_sub (ha's ▸ hshift) (ha's ▸ hf), multiPartDeriv_comp_add_const]
      have hupd : u + z + δ • Pi.single r 1 = Function.update (u + z) r ((u + z) r + δ) := by
        ext l; by_cases hlr : l = r <;> simp [hlr]
      rw [hupd]
      have h1 := abs_update_sub_le_of_mem_boxLipschitzClass (hbl a' ha's) r (u + z) (M := M)
        fun t ht ↦ by
          rw [partDeriv_multiPartDeriv_of_gt_zero hgt f, ← ha_eq]
          rw [Set.uIcc_of_le (by linarith : (u + z) r ≤ (u + z) r + δ)] at ht
          let z' : Fin d → ℝ := Function.update z r (t - u r)
          have hpt : Function.update (u + z) r t = u + z' := by
            ext l; by_cases hlr : l = r <;> simp [z', hlr]
          rw [hpt]
          refine hbd z' (fun l ↦ by
              by_cases hlr : l = r
              · subst hlr; have h1 := ht.1; simp only [Pi.add_apply] at h1
                simp only [z', Function.update_self]; linarith [hz0 l]
              · simp [z', hlr, hz0 l])
            (fun l ↦ by
              by_cases hlr : l = r
              · subst hlr; have h2 := ht.2; simp only [Pi.add_apply] at h2
                simp only [z', Function.update_self, ha_eq, Pi.add_apply, Pi.single_eq_same,
                  Nat.cast_add, Nat.cast_one]; linarith [hza' l]
              · simp only [z', Function.update_of_ne hlr, ha_eq, Pi.add_apply,
                  Pi.single_eq_of_ne hlr, add_zero]; exact hza' l)
      simpa only [Function.update_eq_self, add_sub_cancel_left, abs_of_pos hδ] using h1
  have hg_eq : multiFwdDiff δ (Pi.single r 1) f = g := funext fun y ↦ by
    rw [multiFwdDiff_single, Function.iterate_one]
  conv_lhs => rw [ha_eq, multiFwdDiff_add, hg_eq]
  exact hres.trans_eq (by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hs, mul_comm])

private lemma gridFloor_eq_of_mem_cell {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {x z : Fin d → ℝ}
    (h1 : gridPoint δ (gridFloor δ x) ≤ z) (h2 : z ≤ x) : gridFloor δ z = gridFloor δ x := by
  ext j
  have hlo : δ * (gridFloor δ x j : ℝ) ≤ z j := by simpa [gridPoint_apply] using h1 j
  have hhi : z j < δ * ((gridFloor δ x j : ℝ) + 1) :=
    (h2 j).trans_lt (lt_mul_gridFloor_add_one hδ x j)
  rw [gridFloor_apply]
  exact Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hδ).mpr (by linarith), (div_lt_iff₀ hδ).mpr (by linarith)⟩

/-- **Proposition~\ref{prop:interperror}** (uniform bound form): for $s \in \{1,2,3,4\}$,
$f \in C^{s-1}$ with $D^{\bm{b}} f \in \mathcal{D}^d$ for $|\bm{b}|_1 = s - 1$,
$|Af(\bm{x}) - f(\bm{x})| \le C(d) \delta^s M$. -/
theorem exists_interpOp_sub_self_le (d : ℕ) :
    ∃ C > 0, ∀ {s : ℕ}, 1 ≤ s → s ≤ 4 → ∀ {δ : ℝ}, 0 < δ →
      ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ (s - 1 : ℕ) f →
      (∀ b, multiIdxOrder b = s - 1 → multiPartDeriv b f ∈ boxLipschitzClass d) →
      ∀ (x : Fin d → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ a : Fin d → ℕ, multiIdxOrder a = s → ∀ z : Fin d → ℝ,
        (∀ j, 0 ≤ z j) → (∀ j, z j ≤ 4 * δ) →
        |multiPartDeriv a f (gridPoint δ (gridFloor δ x) + z)| ≤ M) →
      |interpOp δ f x - f x| ≤ C * δ ^ s * M := by
  obtain ⟨C₁, hC₁, hbd1⟩ := exists_bound_multiPartDeriv_interpOp d
  obtain ⟨C₂, hC₂, hbd2⟩ := exists_multiPartDeriv_interpOp_sub_le d
  refine ⟨5 ^ d * (1 + C₁) + 4 ^ d * C₂, by positivity,
    fun {s} hs1 hs4 {δ} hδ {f} hf hbl x {M} hM hbd ↦ ?_⟩
  let y := gridPoint δ (gridFloor δ x)
  have hyx : y ≤ x := fun j ↦ by simpa [y, gridPoint_apply] using mul_gridFloor_le hδ x j
  have hstep : ∀ j, x j - y j ≤ δ := fun j ↦ by
    simpa [y, gridPoint_apply] using (sub_mul_gridFloor_lt hδ x j).le
  have hTf := abs_multiTaylor_sub_le_of_boxLipschitzClass hs1 hf hbl hδ.le hyx hstep hM
    fun a ha z hz1 hz2 ↦ by
      have hpt : z = y + (z - y) := by ext j; simp
      rw [hpt]
      exact hbd a ha (z - y) (fun j ↦ sub_nonneg.mpr (hz1 j))
        (fun j ↦ by have := hz2 j; have := hstep j; simp only [Pi.sub_apply]; linarith)
  have hAf_cd : ContDiff ℝ (s - 1 : ℕ) (interpOp δ f) :=
    (contDiff_three_interpOp hδ f).of_le (by exact_mod_cast (by omega : s - 1 ≤ 3))
  have hAf_bl : ∀ b, multiIdxOrder b = s - 1 →
      multiPartDeriv b (interpOp δ f) ∈ boxLipschitzClass d :=
    fun b hb ↦ by
      by_cases hs4' : s = 4
      · exact multiPartDeriv_interpOp_mem_boxLipschitzClass hδ f (by omega)
      · exact mem_boxLipschitzClass_of_contDiff_one (contDiff_multiPartDeriv_of_le
          (by rw [hb]; exact_mod_cast (by omega : 1 + (s - 1) ≤ 3)) (contDiff_three_interpOp hδ f))
  have hTAf := abs_multiTaylor_sub_le_of_boxLipschitzClass hs1 hAf_cd hAf_bl hδ.le hyx hstep
    (mul_nonneg hC₁.le hM) fun a ha z hz1 hz2 ↦ by
      have hfl : gridFloor δ z = gridFloor δ x := gridFloor_eq_of_mem_cell hδ hz1 hz2
      have hA_bd := hbd1 hδ f a (by omega) z (by positivity : 0 ≤ δ ^ s * M) fun idx hidx ↦ by
        rw [hfl]
        refine abs_multiFwdDiff_le_box_of_boxLipschitzClass hs1 hδ hf hbl ha _ hM fun w hw0 hwa ↦ ?_
        have hpt : gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)) + w =
            y + (fun j ↦ δ * (idx j : ℝ) + w j) := by
          ext j; simp [y, gridPoint_apply, mul_add]; ring
        rw [hpt]
        exact hbd a ha _ (fun j ↦ by have := hw0 j; positivity) fun j ↦ by
          have hia : (idx j : ℝ) + (a j : ℝ) ≤ 4 := by exact_mod_cast hidx j
          have := hwa j; nlinarith
      rw [ha] at hA_bd
      exact hA_bd.trans_eq (by
        rw [mul_assoc, ← mul_assoc (δ⁻¹ ^ s), ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul])
  let I : Finset (Fin d → Fin s) :=
    Finset.univ.filter fun a ↦ multiIdxOrder (fun j ↦ (a j).1) ≤ s - 1
  have hTdiff : |∑ a ∈ I, (∏ j : Fin d, (x j - y j) ^ (a j).1 / ((a j).1.factorial : ℝ)) *
          multiPartDeriv (fun j ↦ (a j).1) (interpOp δ f) y -
        ∑ a ∈ I, (∏ j : Fin d, (x j - y j) ^ (a j).1 / ((a j).1.factorial : ℝ)) *
          multiPartDeriv (fun j ↦ (a j).1) f y| ≤ 4 ^ d * C₂ * δ ^ s * M := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ a ∈ I, _|
        ≤ ∑ a ∈ I, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ I, (C₂ * δ ^ s * M) := Finset.sum_le_sum fun a ha ↦ by
          rw [← mul_sub, abs_mul]
          let av : Fin d → ℕ := fun j ↦ (a j).1
          have hav : multiIdxOrder av ≤ s - 1 := (Finset.mem_filter.mp ha).2
          by_cases ha0 : multiIdxOrder av = 0
          · obtain h0 := multiIdxOrder_eq_zero_iff.mp ha0
            change |_| * |multiPartDeriv av (interpOp δ f) y - multiPartDeriv av f y| ≤ _
            rw [h0, multiPartDeriv_zero, multiPartDeriv_zero, interpOp_gridPoint hδ f, sub_self,
              abs_zero, mul_zero]; positivity
          · have hprod : |∏ j : Fin d, (x j - y j) ^ av j / ((av j).factorial : ℝ)| ≤
                δ ^ multiIdxOrder av := by
              rw [Finset.abs_prod, multiIdxOrder_def, ← Finset.prod_pow_eq_pow_sum]
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
              rw [abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr (hyx j)) _)
                (Nat.cast_nonneg _))]
              exact (div_le_self (pow_nonneg (sub_nonneg.mpr (hyx j)) _)
                (by exact_mod_cast Nat.factorial_pos (av j))).trans
                (pow_le_pow_left₀ (sub_nonneg.mpr (hyx j)) (hstep j) (av j))
            have hD := hbd2 hs1 hs4 hδ hf hbl (Nat.pos_of_ne_zero ha0) hav x hM hbd
            calc |_| * |multiPartDeriv av (interpOp δ f) y - multiPartDeriv av f y|
                ≤ δ ^ multiIdxOrder av * (C₂ * δ ^ (s - multiIdxOrder av) * M) :=
                  mul_le_mul hprod hD (abs_nonneg _) (by positivity)
              _ = C₂ * (δ ^ multiIdxOrder av * δ ^ (s - multiIdxOrder av)) * M := by ring
              _ = C₂ * δ ^ s * M := by
                  rw [← pow_add, show multiIdxOrder av + (s - multiIdxOrder av) = s by omega]
      _ = (I.card : ℝ) * (C₂ * δ ^ s * M) := by simp
      _ ≤ 4 ^ d * C₂ * δ ^ s * M := by
          have hcard : (I.card : ℝ) ≤ 4 ^ d := by
            have h1 : I.card ≤ s ^ d := (Finset.card_le_univ I).trans_eq (by simp)
            exact (by exact_mod_cast h1 : (I.card : ℝ) ≤ (s : ℝ) ^ d).trans
              (pow_le_pow_left₀ (Nat.cast_nonneg s) (by exact_mod_cast hs4) d)
          have : 0 ≤ C₂ * δ ^ s * M := by positivity
          nlinarith
  have hs5 : (s + 1 : ℝ) ^ d ≤ 5 ^ d :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : s + 1 ≤ 5)) d
  have hMδ : 0 ≤ δ ^ s * M := by positivity
  let SA := ∑ a ∈ I, (∏ j : Fin d, (x j - y j) ^ (a j).1 / ((a j).1.factorial : ℝ)) *
      multiPartDeriv (fun j ↦ (a j).1) (interpOp δ f) y
  let Sf := ∑ a ∈ I, (∏ j : Fin d, (x j - y j) ^ (a j).1 / ((a j).1.factorial : ℝ)) *
      multiPartDeriv (fun j ↦ (a j).1) f y
  have h1 : |interpOp δ f x - f x| ≤ |interpOp δ f x - SA| + |SA - Sf| + |f x - Sf| := by
    have ha := abs_sub_le (interpOp δ f x) SA (f x)
    have hb := abs_sub_le SA Sf (f x); rw [abs_sub_comm Sf (f x)] at hb; linarith
  have hAf_le : |interpOp δ f x - SA| ≤ 5 ^ d * C₁ * δ ^ s * M :=
    hTAf.trans (by
      have := mul_le_mul_of_nonneg_right hs5 (by positivity : 0 ≤ C₁ * (δ ^ s * M))
      linarith)
  have hf_le : |f x - Sf| ≤ 5 ^ d * δ ^ s * M := hTf.trans (by nlinarith)
  have hT_le : |SA - Sf| ≤ 4 ^ d * C₂ * δ ^ s * M := hTdiff
  nlinarith

/-- **Proposition~\ref{prop:interperror}** (`\label{eq:afapprox}`, supremum form): interpolation
error $|Af(\bm{x}) - f(\bm{x})|$ bounded by $C(d)\,\delta^s$ times the local box supremum of
$s$-th partial derivatives. -/
theorem exists_interpOp_sub_self_sSup (d : ℕ) :
    ∃ C > 0, ∀ {s : ℕ}, 1 ≤ s → s ≤ 4 → ∀ {δ : ℝ}, 0 < δ →
      ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ (s - 1 : ℕ) f →
      (∀ b, multiIdxOrder b = s - 1 → multiPartDeriv b f ∈ boxLipschitzClass d) →
      ∀ (x : Fin d → ℝ),
      |interpOp δ f x - f x| ≤
        C * δ ^ s * sSup ({0} ∪ {|multiPartDeriv a f (gridPoint δ (gridFloor δ x) + z)| |
          (a : Fin d → ℕ) (z : Fin d → ℝ) (_ : multiIdxOrder a = s)
          (_ : (∀ j, 0 ≤ z j) ∧ (∀ j, z j ≤ 4 * δ))}) := by
  obtain ⟨C, hC, hbd⟩ := exists_interpOp_sub_self_le d
  refine ⟨C, hC, fun {s} hs1 hs4 {δ} hδ {f} hf hbl x ↦ ?_⟩
  have hbdd := bddAbove_multiPartDeriv_box hs1 hbl hδ (gridPoint δ (gridFloor δ x))
  exact hbd hs1 hs4 hδ hf hbl x (le_csSup hbdd (Or.inl rfl))
    fun a ha z hz0 hz4 ↦ le_csSup hbdd (Or.inr ⟨a, z, ha, ⟨hz0, hz4⟩, rfl⟩)

/-- Smooth-function corollary of Proposition~\ref{prop:interperror}: when $f \in C^s(\mathbb{R}^d)$
($1 \le s \le 4$), the top-order `boxLipschitzClass` hypothesis holds automatically. -/
theorem exists_interpOp_sub_self_le_of_contDiff (d : ℕ) :
    ∃ C > 0, ∀ {s : ℕ}, 1 ≤ s → s ≤ 4 → ∀ {δ : ℝ}, 0 < δ →
      ∀ {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ (s : ℕ) f →
      ∀ (x : Fin d → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ a : Fin d → ℕ, multiIdxOrder a = s → ∀ z : Fin d → ℝ,
        (∀ j, 0 ≤ z j) → (∀ j, z j ≤ 4 * δ) →
        |multiPartDeriv a f (gridPoint δ (gridFloor δ x) + z)| ≤ M) →
      |interpOp δ f x - f x| ≤ C * δ ^ s * M := by
  obtain ⟨C, hC, hbd⟩ := exists_interpOp_sub_self_le d
  refine ⟨C, hC, fun {s} hs1 hs4 {δ} hδ {f} hf x {M} hM hMbd ↦
    hbd hs1 hs4 hδ (hf.of_le (by exact_mod_cast Nat.sub_le s 1))
      (fun b hb ↦ mem_boxLipschitzClass_of_contDiff_one
        (contDiff_multiPartDeriv_of_le
          (by rw [hb]; exact_mod_cast (by omega : 1 + (s - 1) ≤ s)) hf))
      x hM hMbd⟩

private lemma exists_bound_partDeriv_multiPartDeriv_three (d : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (F : (Fin d → ℝ) → ℝ) {cb : Fin d → ℕ},
      multiIdxOrder cb = 3 → ∀ (r : Fin d) (w : Fin d → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ idx : Fin d → ℕ, (∀ j, idx j + (cb + Pi.single (M := fun _ ↦ ℕ) r 1) j ≤ 4) →
        |multiFwdDiff δ (cb + Pi.single r 1) F
          (gridPoint δ (gridFloor δ w + fun j ↦ (idx j : ℤ)))| ≤ M) →
      |partDeriv r (multiPartDeriv cb (interpOp δ F)) w| ≤ C * δ⁻¹ ^ 4 * M := by
  classical
  obtain ⟨C₁, hC₁, hbd1⟩ := exists_bound_multiPartDeriv_interpOp d
  obtain ⟨C₂, hC₂, hbd2⟩ := exists_bound_deriv_interp1D
  obtain ⟨Cw0, _, hCw0⟩ := abs_interpWeight_le
  let Cw : ℝ := max Cw0 1
  refine ⟨max C₁ (C₂ * (5 * Cw) ^ d), by positivity,
    fun {δ} hδ F {cb} hcb r w {M} hM hidx ↦ ?_⟩
  have hcb_le : ∀ l, cb l ≤ 3 := fun l ↦ (apply_le_multiIdxOrder cb l).trans_eq hcb
  let a1 : Fin d → ℕ := cb + Pi.single r 1
  have ha1_ord : multiIdxOrder a1 = 4 := by rw [multiIdxOrder_add, hcb, multiIdxOrder_single]
  by_cases hcr : cb r ≤ 2
  · have ha1_le : ∀ l, a1 l ≤ 3 := fun l ↦ by
      by_cases hlr : l = r
      · subst hlr; simp only [a1, Pi.add_apply, Pi.single_eq_same]; omega
      · simp only [a1, Pi.add_apply, Pi.single_eq_of_ne hlr, add_zero]; exact hcb_le l
    rw [partDeriv_multiPartDeriv_interpOp_of_le_two hδ F hcb_le hcr w,
      ← multiPartDeriv_interpOp_eq_sum_of_le_three hδ F ha1_le w]
    have h1 := hbd1 hδ F a1 (by omega) w hM hidx; rw [ha1_ord] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hM)
  · have hcr3 : cb r = 3 := by have := hcb_le r; omega
    have ha1_eq : a1 = Pi.single r 4 := by
      ext l; by_cases hlr : l = r
      · subst hlr; simp [a1, hcr3]
      · have hsum : cb r + cb l ≤ multiIdxOrder cb := by
          rw [multiIdxOrder_def, ← Finset.sum_pair (Ne.symm hlr)]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        simp [a1, hlr]; omega
    let base : ({l : Fin d // l ≠ r} → Fin 5) → Fin d → ℝ := fun idx' ↦
      gridPoint δ fun l ↦ gridFloor δ w l + if h : l = r then 0 else (idx' ⟨l, h⟩ : ℤ)
    let W : ({l : Fin d // l ≠ r} → Fin 5) → ℝ := fun idx' ↦
      ∏ l : {l : Fin d // l ≠ r}, interpWeight δ (gridFloor δ w l.1) (idx' l) (w l.1)
    let g : ℝ → ℝ := fun u ↦
      ∑ idx' : {l : Fin d // l ≠ r} → Fin 5, W idx' * F (Function.update (base idx') r u)
    rw [partDeriv_multiPartDeriv_interpOp_of_eq_three hδ F hcb hcr3 w]
    have hiter_sum : ∀ (n : ℕ) (u : ℝ), (fun h s ↦ h (s + δ) - h s)^[n] g u =
        ∑ idx' : {l : Fin d // l ≠ r} → Fin 5,
          W idx' * (stepFwdDiff δ r)^[n] F (Function.update (base idx') r u) := fun n ↦ by
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro u; rw [Function.iterate_succ_apply', ih (u + δ), ih u, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun idx' _ ↦ ?_
        rw [← mul_sub, Function.iterate_succ_apply', stepFwdDiff_def,
          show Function.update (base idx') r u + δ • Pi.single r 1 =
            Function.update (base idx') r (u + δ) from by
              ext l; by_cases hlr : l = r <;> simp [hlr]]
    have h1d := hbd2 hδ g le_rfl (w r) (by positivity : 0 ≤ (5 * Cw) ^ d * M) fun j hj ↦ by
      rw [hiter_sum]
      calc |∑ idx' : {l : Fin d // l ≠ r} → Fin 5, _|
          ≤ ∑ idx' : {l : Fin d // l ≠ r} → Fin 5, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _idx' : {l : Fin d // l ≠ r} → Fin 5,
              (Cw ^ Fintype.card {l : Fin d // l ≠ r} * M) := Finset.sum_le_sum fun idx' _ ↦ by
            rw [abs_mul, Finset.abs_prod]
            have hW : ∏ l : {l : Fin d // l ≠ r},
                |interpWeight δ (gridFloor δ w l.1) (idx' l) (w l.1)| ≤
                Cw ^ Fintype.card {l : Fin d // l ≠ r} :=
              (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦
                (gridFloor_apply δ w l.1 ▸ hCw0 hδ (w l.1) (idx' l)).trans
                  (le_max_left Cw0 1 : Cw0 ≤ Cw)).trans_eq
                (by rw [Finset.prod_const, Finset.card_univ])
            let idx : Fin d → ℕ := fun l ↦ if h : l = r then j else (idx' ⟨l, h⟩).1
            have hpt : Function.update (base idx') r (δ * ((⌊w r / δ⌋ + (j : ℤ)) : ℝ)) =
                gridPoint δ (gridFloor δ w + fun l ↦ (idx l : ℤ)) := by
              ext l; by_cases hlr : l = r <;>
                simp [hlr, base, idx, gridPoint_apply, gridFloor_apply]
            have hd_le : |(stepFwdDiff δ r)^[4] F
                (Function.update (base idx') r (δ * ((⌊w r / δ⌋ + (j : ℤ)) : ℝ)))| ≤ M := by
              rw [hpt, ← multiFwdDiff_single, ← ha1_eq]
              exact hidx idx fun l ↦ by
                change idx l + a1 l ≤ 4; rw [ha1_eq]
                by_cases hlr : l = r
                · subst hlr; simp [idx]; omega
                · simp [idx, hlr, Nat.le_of_lt_succ (idx' ⟨l, hlr⟩).2]
            exact mul_le_mul hW hd_le (abs_nonneg _) (by positivity)
        _ = (5 * Cw) ^ Fintype.card {l : Fin d // l ≠ r} * M := by
            simp [Finset.sum_const, Fintype.card_fin, mul_pow, mul_assoc]
        _ ≤ (5 * Cw) ^ d * M := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by have : 1 ≤ Cw := le_max_right _ _; linarith) (by simp)) hM
    exact h1d.trans (by
      have : C₂ * δ⁻¹ ^ 4 * ((5 * Cw) ^ d * M) = (C₂ * (5 * Cw) ^ d) * δ⁻¹ ^ 4 * M := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hM)

/-- Specialized interpolation error bound for $A(D^{\bm{b}} AF) - D^{\bm{b}} AF$ when
$1 \le |\bm{b}|_1 \le 3$, bounded by $C(d) \delta^{-|\bm{b}|_1}$ times local fourth-order forward
differences of $F$. -/
theorem exists_interpOp_multiPartDeriv_interpOp_sub_le (d : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ (F : (Fin d → ℝ) → ℝ) {b : Fin d → ℕ},
      1 ≤ multiIdxOrder b → multiIdxOrder b ≤ 3 → ∀ (x : Fin d → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ (a : Fin d → ℕ) (idx : Fin d → ℕ), multiIdxOrder a = 4 →
        (∀ j, idx j + a j ≤ 8) →
        |multiFwdDiff δ a F (gridPoint δ (gridFloor δ x + fun j ↦ (idx j : ℤ)))| ≤ M) →
      |interpOp δ (multiPartDeriv b (interpOp δ F)) x -
          multiPartDeriv b (interpOp δ F) x| ≤
        C * δ⁻¹ ^ multiIdxOrder b * M := by
  obtain ⟨C₀, hC₀, hbd0⟩ := exists_interpOp_sub_self_le d
  obtain ⟨C₁, hC₁, hbd1⟩ := exists_bound_partDeriv_multiPartDeriv_three d
  refine ⟨C₀ * C₁, by positivity, fun {δ} hδ F {b} hb1 hb3 x {M} hM hF ↦ ?_⟩
  let s : ℕ := 4 - multiIdxOrder b
  let f : (Fin d → ℝ) → ℝ := multiPartDeriv b (interpOp δ F)
  have hf_cd : ContDiff ℝ (s - 1 : ℕ) f := contDiff_multiPartDeriv_of_le
    (by exact_mod_cast (by omega : s - 1 + multiIdxOrder b ≤ 3)) (contDiff_three_interpOp hδ F)
  have hf_comp : ∀ c : Fin d → ℕ, multiIdxOrder c = s - 1 →
      multiPartDeriv c f = multiPartDeriv (c + b) (interpOp δ F) := fun c hc ↦
    (multiPartDeriv_add_of_contDiff
      ((contDiff_three_interpOp hδ F).of_le
        (by rw [multiIdxOrder_add, hc]; exact_mod_cast
          (by omega : s - 1 + multiIdxOrder b ≤ 3)))).symm
  have hf_bl : ∀ c, multiIdxOrder c = s - 1 → multiPartDeriv c f ∈ boxLipschitzClass d :=
    fun c hc ↦ by
      rw [hf_comp c hc]
      exact multiPartDeriv_interpOp_mem_boxLipschitzClass hδ F (by rw [multiIdxOrder_add]; omega)
  have hres := hbd0 (s := s) (by omega) (by omega) hδ hf_cd hf_bl x
    (by positivity : 0 ≤ C₁ * δ⁻¹ ^ 4 * M)
    fun a' ha' z hz0 hz4 ↦ by
      obtain ⟨r, c, ha'_eq, hc_ord, hgt⟩ :=
        exists_largest_decompose (by omega : 1 ≤ multiIdxOrder a')
      have hcs : multiIdxOrder c = s - 1 := by omega
      rw [ha'_eq, ← partDeriv_multiPartDeriv_of_gt_zero hgt f, hf_comp c hcs]
      let w := gridPoint δ (gridFloor δ x) + z
      have hfl_ge : ∀ j, gridFloor δ x j ≤ gridFloor δ w j := fun j ↦ by
        rw [gridFloor_apply δ w, Int.le_floor]
        have : δ * (gridFloor δ x j : ℝ) ≤ w j := by simp [w, gridPoint_apply]; linarith [hz0 j]
        rwa [le_div_iff₀ hδ, mul_comm]
      have hfl_le : ∀ j, gridFloor δ w j ≤ gridFloor δ x j + 4 := fun j ↦ by
        rw [gridFloor_apply δ w]; refine Int.floor_le_iff.mpr ?_
        have : w j ≤ δ * ((gridFloor δ x j : ℝ) + 4) := by
          simp [w, gridPoint_apply]; linarith [hz4 j]
        rw [div_lt_iff₀ hδ]; push_cast; linarith
      refine hbd1 hδ F (by rw [multiIdxOrder_add]; omega) r w hM fun idx hidx ↦ ?_
      let m : Fin d → ℕ := fun j ↦ (gridFloor δ w j - gridFloor δ x j).toNat
      have hm_le : ∀ j, m j ≤ 4 := fun j ↦ by
        have := hfl_ge j; have := hfl_le j; dsimp only [m]; omega
      have hgrid : gridFloor δ w + (fun j ↦ (idx j : ℤ)) =
          gridFloor δ x + fun j ↦ ((m j + idx j : ℕ) : ℤ) := by
        ext j; have := hfl_ge j; simp only [Pi.add_apply, m]; omega
      rw [hgrid]
      exact hF (c + b + Pi.single r 1) (fun j ↦ m j + idx j)
        (by rw [multiIdxOrder_add, multiIdxOrder_add, multiIdxOrder_single]; omega)
        fun j ↦ by have := hm_le j; have := hidx j; omega
  have hpow : δ ^ s * δ⁻¹ ^ 4 = δ⁻¹ ^ multiIdxOrder b := by
    have h4 : s + multiIdxOrder b = 4 := by omega
    rw [← h4, pow_add δ⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hδ.ne', one_pow, one_mul]
  exact hres.trans_eq (by rw [show C₀ * δ ^ s * (C₁ * δ⁻¹ ^ 4 * M) =
    C₀ * C₁ * (δ ^ s * δ⁻¹ ^ 4) * M by ring, hpow])

/-! ### Polynomial reproduction (`\label{cor:polynomials}`) -/

private lemma contDiff_mvPolynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun y : Fin d → ℝ ↦ MvPolynomial.eval y P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X] using
      hp.mul (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin d ↦ ℝ) i)

private lemma partDeriv_mvPolynomial_eval {d : ℕ} (i : Fin d) (P : MvPolynomial (Fin d) ℝ)
    (x : Fin d → ℝ) :
    partDeriv i (fun y ↦ MvPolynomial.eval y P) x =
      MvPolynomial.eval x (MvPolynomial.pderiv i P) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (Function.update x i s) P)
      (MvPolynomial.eval (Function.update x i t) (MvPolynomial.pderiv i P)) t := fun t ↦ by
    induction P using MvPolynomial.induction_on with
    | C r => simpa using hasDerivAt_const t r
    | add p q hp hq =>
      simpa only [map_add] using hp.fun_add hq
    | mul_X p j hp =>
      classical
      have hj : HasDerivAt (fun s : ℝ ↦ Function.update x i s j)
          (MvPolynomial.eval (Function.update x i t)
            (MvPolynomial.pderiv i (MvPolynomial.X j))) t := by
        by_cases hji : j = i
        · subst hji; simpa [MvPolynomial.pderiv_X] using (hasDerivAt_id' t)
        · simp only [Function.update_of_ne hji, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hji,
            map_zero]
          exact hasDerivAt_const t (x j)
      simpa only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.eval_X, map_add] using
        hp.fun_mul hj
  rw [partDeriv_def, (hd (x i)).deriv, Function.update_eq_self]

private lemma multiPartDeriv_mvPolynomial_eq_zero {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    {a : Fin d → ℕ} (hdeg : P.totalDegree < multiIdxOrder a) (x : Fin d → ℝ) :
    multiPartDeriv a (fun y ↦ MvPolynomial.eval y P) x = 0 := by
  have hiter_eval : ∀ (i : Fin d) (k : ℕ) (Q : MvPolynomial (Fin d) ℝ),
      (partDeriv i)^[k] (fun y ↦ MvPolynomial.eval y Q) =
        fun y ↦ MvPolynomial.eval y ((MvPolynomial.pderiv i)^[k] Q) := fun i k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro Q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact funext (partDeriv_mvPolynomial_eval i _)
  have hpderiv_lt : ∀ (i : Fin d) (k : ℕ) (Q : MvPolynomial (Fin d) ℝ),
      Q.totalDegree < k → (MvPolynomial.pderiv i)^[k] Q = 0 := fun i k Q hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Function.iterate_succ_apply']
    have h0 : ((MvPolynomial.pderiv i)^[m] Q).totalDegree = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.totalDegree_iterate_pderiv_le i m Q).trans (by omega))
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0, MvPolynomial.pderiv_C]
  have hfold : ∀ (n : ℕ) (idx : Fin n → Fin d) (b : Fin n → ℕ) (Q : MvPolynomial (Fin d) ℝ),
      Fin.foldl n (fun g l ↦ (partDeriv (idx l))^[b l] g) (fun y ↦ MvPolynomial.eval y Q) =
        fun y ↦ MvPolynomial.eval y
          (Fin.foldl n (fun R l ↦ (MvPolynomial.pderiv (idx l))^[b l] R) Q) :=
    fun n ↦ by
      induction n with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro idx b Q; rw [Fin.foldl_succ, Fin.foldl_succ, hiter_eval]
        exact ih (fun l ↦ idx l.succ) (fun l ↦ b l.succ) _
  have hdeg_fold : ∀ (n : ℕ) (idx : Fin n → Fin d) (b : Fin n → ℕ) (Q : MvPolynomial (Fin d) ℝ),
      Q.totalDegree < ∑ l : Fin n, b l →
      Fin.foldl n (fun R l ↦ (MvPolynomial.pderiv (idx l))^[b l] R) Q = 0 := fun n ↦ by
    induction n with
    | zero => intro _ _ _ h; simp at h
    | succ n ih =>
      intro idx b Q h; rw [Fin.foldl_succ]; rw [Fin.sum_univ_succ] at h
      by_cases h0 : Q.totalDegree < b 0
      · rw [hpderiv_lt (idx 0) (b 0) Q h0]
        have hzero : ∀ (m : ℕ) (idx' : Fin m → Fin d) (b' : Fin m → ℕ),
            Fin.foldl m (fun R l ↦ (MvPolynomial.pderiv (idx' l))^[b' l] R) 0 = 0 := fun m ↦ by
          induction m with
          | zero => intro _ _; rfl
          | succ m ihm =>
            intro idx' b'; rw [Fin.foldl_succ]
            have hz : ∀ k, (MvPolynomial.pderiv (idx' 0))^[k] (0 : MvPolynomial (Fin d) ℝ) = 0 :=
              fun k ↦ by
                induction k with
                | zero => rfl
                | succ k ihk => simp [Function.iterate_succ_apply', ihk]
            rw [hz]; exact ihm _ _
        exact hzero n _ _
      · exact ih (fun l ↦ idx l.succ) (fun l ↦ b l.succ) _
          ((MvPolynomial.totalDegree_iterate_pderiv_le (idx 0) (b 0) Q).trans_lt (by omega))
  rw [multiPartDeriv_def, congrFun (hfold d (fun i ↦ i) a P) x,
    hdeg_fold d (fun i ↦ i) a P (by simpa [multiIdxOrder_def] using hdeg), map_zero]

/-- **Corollary~\ref{cor:polynomials}**: the degree-7 Hermite spline interpolator $A$ reproduces
every multivariate polynomial of total degree at most three identically on $\mathbb{R}^d$. -/
theorem interpOp_mvPolynomial_eq {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (P : MvPolynomial (Fin d) ℝ) (hdeg : P.totalDegree ≤ 3) (x : Fin d → ℝ) :
    interpOp δ (fun y ↦ MvPolynomial.eval y P) x = MvPolynomial.eval x P := by
  obtain ⟨C, _, hbd⟩ := exists_interpOp_sub_self_le_of_contDiff d
  have h0 := hbd (s := 4) (by omega) le_rfl hδ (contDiff_mvPolynomial_eval P 4) x le_rfl
    fun a ha z _ _ ↦ by
      rw [multiPartDeriv_mvPolynomial_eq_zero (by omega), abs_zero]
  rw [mul_zero] at h0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-! ### Continuous-to-discrete metric comparison (`\label{lem:convdet}`, `\label{eq:mdisc}`) -/

private lemma measurableSet_scaledGrid (d : ℕ) (δ : ℝ) : MeasurableSet (scaledGrid d δ) := by
  rw [scaledGrid_def]; exact (Set.countable_range _).measurableSet

private lemma aestronglyMeasurable_of_support_scaledGrid {d : ℕ} {δ : ℝ}
    {μ : Measure (Fin d → ℝ)} (hμ : μ (scaledGrid d δ)ᶜ = 0) (h : (Fin d → ℝ) → ℝ) :
    AEStronglyMeasurable h μ := by
  classical
  have hmeas : Measurable (Set.indicator (scaledGrid d δ) h) := fun s _ ↦ by
    have hpre : Set.indicator (scaledGrid d δ) h ⁻¹' s =
        (scaledGrid d δ ∩ h ⁻¹' s) ∪ ((scaledGrid d δ)ᶜ ∩ if (0 : ℝ) ∈ s then Set.univ else ∅) := by
      ext x; by_cases hx : x ∈ scaledGrid d δ <;> simp [Set.indicator, hx]
    rw [hpre]
    have hcount : (scaledGrid d δ ∩ h ⁻¹' s).Countable := by
      rw [scaledGrid_def]; exact (Set.countable_range _).mono Set.inter_subset_left
    exact hcount.measurableSet.union
      ((measurableSet_scaledGrid d δ).compl.inter (by split_ifs <;> simp))
  have hae : h =ᵐ[μ] Set.indicator (scaledGrid d δ) h := by
    filter_upwards [ae_iff.mpr hμ] with x hx
    exact (Set.indicator_of_mem hx h).symm
  exact hmeas.aestronglyMeasurable.congr hae.symm

private lemma exists_abs_interpOp_sub_zero_le_discreteSmoothClass (d : ℕ) :
    ∃ C₁ > 0, ∀ {δ : ℝ}, 0 < δ → ∀ {h : (Fin d → ℝ) → ℝ},
      h ∈ discreteSmoothClass d δ 4 1 → ∀ x : Fin d → ℝ,
      |interpOp δ h x - h 0| ≤ C₁ * vecL1Norm x := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_bound_multiPartDeriv_interpOp d
  refine ⟨C₁, hC₁, fun {δ} hδ {h} hh x ↦ ?_⟩
  have hpd : ∀ (i : Fin d) (z : Fin d → ℝ), x ⊓ 0 ≤ z → z ≤ x ⊔ 0 →
      |partDeriv i (interpOp δ h) z| ≤ C₁ := fun i z _ _ ↦ by
    rw [show partDeriv i (interpOp δ h) z = multiPartDeriv (Pi.single i 1) (interpOp δ h) z by
      rw [multiPartDeriv_single, Function.iterate_one]]
    have h1 := hbd hδ h (Pi.single i 1) (by rw [multiIdxOrder_single]; norm_num) z hδ.le
      fun idx _ ↦ by
      simpa [multiIdxOrder_single] using
        (mem_discreteSmoothClass_iff.mp hh) (Pi.single i 1) (by simp) (by simp) _
    simpa [multiIdxOrder_single, mul_assoc, inv_mul_cancel₀ hδ.ne'] using h1
  have hmv := abs_sub_le_of_partDeriv_le
    ((contDiff_three_interpOp hδ h).differentiable (by norm_num)) x 0 hpd
  have h0 : interpOp δ h 0 = h 0 := by simpa [gridPoint_zero] using interpOp_gridPoint hδ h 0
  simpa [h0, sub_zero] using hmv

/-- **Lemma~\ref{lem:convdet}** (`\label{eq:mdisc}`, measure form): for probability measures $\mu$
supported on $\delta\mathbb{Z}^d$ and $\nu$ on $\mathbb{R}^d$ with finite first moment,
$d_{\mathcal{M}_4}(\mu, \nu) \le
\sup_{h \in \mathcal{M}_{\mathrm{disc}, 4}(C)} |\int h\,d\mu - \int Ah\,d\nu| + C'(d)\delta^4$. -/
theorem exists_smoothMetric_le_discreteSmoothClass :
    ∃ C > 0, ∀ (d : ℕ), ∃ C' > 0, ∀ {δ : ℝ}, 0 < δ → ∀ {μ ν : Measure (Fin d → ℝ)},
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ (scaledGrid d δ)ᶜ = 0 →
      Integrable vecL1Norm μ → Integrable vecL1Norm ν →
      smoothMetric 4 μ ν ≤
        sSup {|∫ x, h x ∂μ - ∫ x, interpOp δ h x ∂ν| | h ∈ discreteSmoothClass d δ 4 C} +
          C' * δ ^ 4 := by
  refine ⟨1, one_pos, fun d ↦ ?_⟩
  obtain ⟨C₁, hC₁, hLipA⟩ := exists_abs_interpOp_sub_zero_le_discreteSmoothClass d
  obtain ⟨C', hC', hApp⟩ := exists_interpOp_sub_self_le_of_contDiff d
  refine ⟨C', hC', fun {δ} hδ {μ ν} hμ_prob hν_prob hsupp hIntμ hIntν ↦ ?_⟩
  have hInt_disc : ∀ {h : (Fin d → ℝ) → ℝ}, h ∈ discreteSmoothClass d δ 4 1 →
      Integrable h μ ∧ Integrable (interpOp δ h) ν ∧
        |∫ x, h x ∂μ - ∫ x, interpOp δ h x ∂ν| ≤
          ∫ x, vecL1Norm x ∂μ + C₁ * ∫ x, vecL1Norm x ∂ν := fun {h} hh ↦ by
    have hμ_meas : AEStronglyMeasurable h μ := aestronglyMeasurable_of_support_scaledGrid hsupp h
    have hν_meas : AEStronglyMeasurable (interpOp δ h) ν :=
      (contDiff_three_interpOp hδ h).continuous.aestronglyMeasurable
    have h_ae_sub : ∀ᵐ x ∂μ, |h x - h 0| ≤ vecL1Norm x := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      rw [scaledGrid_def, Set.mem_range] at hx
      obtain ⟨k, rfl⟩ := hx
      simpa using abs_sub_zero_le_of_mem_discreteSmoothClass hδ (by omega) hh k
    have hInt_h : Integrable h μ :=
      ((integrable_const |h 0|).add hIntμ).mono' hμ_meas <| by
        filter_upwards [h_ae_sub] with x hx
        rw [Real.norm_eq_abs]; change |h x| ≤ |h 0| + vecL1Norm x
        linarith [abs_sub_abs_le_abs_sub (h x) (h 0)]
    have hInt_Ah : Integrable (interpOp δ h) ν :=
      ((integrable_const |h 0|).add (hIntν.const_mul C₁)).mono' hν_meas <|
        Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; change |interpOp δ h x| ≤ |h 0| + C₁ * vecL1Norm x
          linarith [abs_sub_abs_le_abs_sub (interpOp δ h x) (h 0), hLipA hδ hh x]
    have hshift : ∫ x, h x ∂μ - ∫ x, interpOp δ h x ∂ν =
        ∫ x, (h x - h 0) ∂μ - ∫ x, (interpOp δ h x - h 0) ∂ν := by
      rw [integral_sub hInt_h (integrable_const (h 0)),
        integral_sub hInt_Ah (integrable_const (h 0)), integral_const, integral_const]; simp
    have hb1 : |∫ x, (h x - h 0) ∂μ| ≤ ∫ x, vecL1Norm x ∂μ :=
      (abs_integral_le_integral_abs).trans (integral_mono_ae
        (hInt_h.sub (integrable_const (h 0))).abs hIntμ h_ae_sub)
    have hb2 : |∫ x, (interpOp δ h x - h 0) ∂ν| ≤ C₁ * ∫ x, vecL1Norm x ∂ν :=
      (abs_integral_le_integral_abs).trans <|
        (integral_mono (hInt_Ah.sub (integrable_const (h 0))).abs (hIntν.const_mul C₁)
          (hLipA hδ hh)).trans_eq (integral_const_mul C₁ _)
    exact ⟨hInt_h, hInt_Ah, hshift ▸ (abs_sub _ _).trans (add_le_add hb1 hb2)⟩
  have hbdd : BddAbove {|∫ x, h x ∂μ - ∫ x, interpOp δ h x ∂ν| |
      h ∈ discreteSmoothClass d δ 4 1} :=
    ⟨∫ x, vecL1Norm x ∂μ + C₁ * ∫ x, vecL1Norm x ∂ν,
      by rintro _ ⟨h, hh, rfl⟩; exact (hInt_disc hh).2.2⟩
  have hsSup_nonneg : 0 ≤ sSup {|∫ x, h x ∂μ - ∫ x, interpOp δ h x ∂ν| |
      h ∈ discreteSmoothClass d δ 4 1} :=
    Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)
  refine smoothMetric_le_of_forall (by positivity) fun h hh ↦ ?_
  obtain ⟨hh_cd, hh_bd⟩ := mem_smoothTestClass_iff.mp hh
  have hh_disc : h ∈ discreteSmoothClass d δ 4 1 := smoothTestClass_subset_discreteSmoothClass hδ hh
  have hInt_hν : Integrable h ν :=
    ((integrable_const |h 0|).add hIntν).mono' hh_cd.continuous.aestronglyMeasurable <|
      Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; change |h x| ≤ |h 0| + vecL1Norm x
        have h1 := abs_sub_le_vecL1Norm_of_mem_smoothTestClass (by omega) hh x 0
        rw [sub_zero] at h1; linarith [abs_sub_abs_le_abs_sub (h x) (h 0)]
  have hInt_Ahν : Integrable (interpOp δ h) ν := (hInt_disc hh_disc).2.1
  have hpt : ∀ x, |interpOp δ h x - h x| ≤ C' * δ ^ 4 := fun x ↦ by
    simpa using hApp (s := 4) (by omega) le_rfl hδ hh_cd x zero_le_one fun a ha z _ _ ↦
      hh_bd a (by omega) (by omega) _
  have hdiff_ν : |∫ x, interpOp δ h x ∂ν - ∫ x, h x ∂ν| ≤ C' * δ ^ 4 := by
    rw [← integral_sub hInt_Ahν hInt_hν]
    calc |∫ x, (interpOp δ h x - h x) ∂ν|
        ≤ ∫ x, |interpOp δ h x - h x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _, (C' * δ ^ 4) ∂ν :=
          integral_mono (hInt_Ahν.sub hInt_hν).abs (integrable_const _) hpt
      _ = C' * δ ^ 4 := by simp
  have hterm1 : |∫ x, h x ∂μ - ∫ x, interpOp δ h x ∂ν| ≤
      sSup {|∫ x, h x ∂μ - ∫ x, interpOp δ h x ∂ν| | h ∈ discreteSmoothClass d δ 4 1} :=
    le_csSup hbdd ⟨h, hh_disc, rfl⟩
  have htri := abs_sub_le (∫ x, h x ∂μ) (∫ x, interpOp δ h x ∂ν) (∫ x, h x ∂ν)
  linarith

/-- **Lemma~\ref{lem:convdet}** (`\label{eq:mdisc}`, random-vector form): for random vectors
$\bm{V}$ valued a.s. in $\delta\mathbb{Z}^d$ and $\bm{V}'$ in $\mathbb{R}^d$ with integrable
$\ell_1$-norms,
$d_{\mathcal{M}_4}(\bm{V}, \bm{V}') \le
\sup_{h \in \mathcal{M}_{\mathrm{disc}, 4}(C)} |\mathbb{E} h(\bm{V}) - \mathbb{E} Ah(\bm{V}')| +
C'(d)\delta^4$. -/
theorem exists_smoothDist_le_discreteSmoothClass :
    ∃ C > 0, ∀ (d : ℕ), ∃ C' > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ}, 0 < δ →
      ∀ {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {V V' : Ω → Fin d → ℝ},
      AEMeasurable V ℙ → AEMeasurable V' ℙ →
      (∀ᵐ ω ∂ℙ, V ω ∈ scaledGrid d δ) →
      Integrable (fun ω ↦ vecL1Norm (V ω)) ℙ → Integrable (fun ω ↦ vecL1Norm (V' ω)) ℙ →
      smoothDist 4 V V' ℙ ≤
        sSup {|∫ ω, h (V ω) ∂ℙ - ∫ ω, interpOp δ h (V' ω) ∂ℙ| |
          h ∈ discreteSmoothClass d δ 4 C} +
          C' * δ ^ 4 := by
  obtain ⟨C, hC, hall⟩ := exists_smoothMetric_le_discreteSmoothClass
  refine ⟨C, hC, fun d ↦ ?_⟩
  obtain ⟨C', hC', hmet⟩ := hall d
  refine ⟨C', hC', fun {Ω} _ {δ} hδ {ℙ} _ {V V'} hV hV' hgrid hIntV hIntV' ↦ ?_⟩
  have hsupp : (ℙ.map V) (scaledGrid d δ)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hV (measurableSet_scaledGrid d δ).compl]
    exact ae_iff.mp hgrid
  have hnorm_cont : Continuous (vecL1Norm (d := d)) := by
    have : (vecL1Norm (d := d)) = fun x ↦ ∑ i : Fin d, |x i| := funext vecL1Norm_def
    rw [this]; fun_prop
  have hres := hmet hδ ((Measure.isProbabilityMeasure_map_iff hV).mpr inferInstance)
    ((Measure.isProbabilityMeasure_map_iff hV').mpr inferInstance) hsupp
    ((integrable_map_measure hnorm_cont.aestronglyMeasurable hV).mpr hIntV)
    ((integrable_map_measure hnorm_cont.aestronglyMeasurable hV').mpr hIntV')
  rw [smoothDist_eq_smoothMetric_map 4 hV hV']
  refine hres.trans_eq ?_; congr 2; ext r
  constructor <;> rintro ⟨h, hh, rfl⟩ <;> refine ⟨h, hh, ?_⟩ <;>
    rw [integral_map hV (aestronglyMeasurable_of_support_scaledGrid hsupp h),
      integral_map hV' (contDiff_three_interpOp hδ h).continuous.aestronglyMeasurable]

end Papers.arxiv_2312_10831
